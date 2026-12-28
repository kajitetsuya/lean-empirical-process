/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLTRectangles
import EmpiricalProcess.Probability.Nazarov
import EmpiricalProcess.GaussianApproximation.BootstrapMaximal

/-!
# High-dimensional CLT for simple and sparsely convex sets ([CCK17], §3) and the multiplier
bootstrap for sparse polytopes ([CCK17], §4.1)

Continuation of `EmpiricalProcess.GaussianApproximation.CLTRectangles` (Proposition 2.1) and
`EmpiricalProcess.GaussianApproximation.BootstrapMaximal` (Corollary 4.2). Continued in
`EmpiricalProcess.GaussianApproximation.BootstrapConvex` (Proposition 4.1 in the paper's form).
Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: standing assumption `n ≥ 4`, `p ≥ 3`, p. 2312;
(M.1), (M.2), (E.1), (E.2), `D_n^{(1)}`, `D_{n,q}^{(2)}` (9) and Proposition 2.1, p. 2314; §3.1:
support function, `m`-generated sets, `A^{m,ε}`, condition (C), `A^{si}(a, d)`, (M.1'), (M.2'),
(E.1'), (E.2'), p. 2315; Proposition 3.1, (10)–(11), Corollary 3.1, p. 2316; Definition 3.1,
p. 2316; Example 3.1, sparse (M.1) and Proposition 3.2, (12)–(13), p. 2317; §4.1: `S^{eX}`,
`ρ^{MB}_n`, `Σ̂`, `Σ`, `Δₙ(𝒜)`, Theorem 4.1, p. 2318; Remark 4.1, condition (S),
`D_n^{(1)}(α)`, `D_{n,q}^{(2)}(α)`, Proposition 4.1, p. 2319; Corollary 4.1, p. 2320;
Proposition 4.2, p. 2321; Appendix D: proof of Proposition 3.1, pp. 2334–2335; proof of
Corollary 3.1, p. 2335; proof of Proposition 3.2 (truncation `R = pn^{5/2}`, Lemma D.1, Steps 1
and 2), pp. 2335–2338; proof of Lemma D.1, pp. 2338–2339.

## Main results

1. **The polytope sandwich** (`abs_sub_le_of_polySet_sandwich`): if
   `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + ε}`, then `|P(S ∈ A) − Q(T ∈ A)|` is at most the rectangle error
   of `(vS, vT)` plus the `T`-probability of the `ε`-shell of the orthant `{vT ≤ c}`. The
   one-sided orthants are reached from the library's finite-endpoint rectangles by continuity of
   measure (`tendsto_measureReal_orthant`).
2. **Transfer to `X̃ᵢ = v Xᵢ`** (`linData_hypotheses`): independence of the `3n` vectors,
   Gaussianity, `W̃ᵢ =ᵈ Ỹᵢ`, centring and equality of second moments pass to the linear images.
3. **Proposition 3.1, explicit form** (`abs_polySet_sandwich_sub_le_of_expMoment`,
   `_of_polyMoment`): for every `v` (`log m ≥ 1`) and `A` with `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + ε}`,
   under (M.1'), (M.2') (`k = 1`), (E.1') (resp. (E.2'), `q ≥ 3`),
   `|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C₁(b) (B² log⁷(mn)/n)^{1/6} + (ε/√b)(√(2 log m) + 2)`
   (resp. with `C₂(b, q)(D₁ + D₂)` in dimension `m`). The second term is Lemma A.1 (Nazarov's
   inequality, proved in `EmpiricalProcess.Probability.Nazarov`).
4. **Proposition 3.1, paper form** (`simpleConvex_sub_le_of_expMoment`,
   `simpleConvex_sub_le_of_polyMoment`): condition (C) (`1 ≤ m ≤ (pn)^d`, `ε = a/n`) gives
   `C(a, b, d) D_n^{(1)}` and `C(a, b, d, q)(D_n^{(1)} + D_{n,q}^{(2)})`, with the explicit
   constants `simpleConvexConstExp`, `simpleConvexConstPoly`.
5. **Proposition 3.2 for sets with a sparse polytope approximation**
   (`sparsePolytope_sub_le_of_expMoment`, `_of_polyMoment`; Step 1 of [CCK17]'s proof): if the facet
   normals have at most `s` nonzero entries of modulus `≤ 1`, (M.2) and (E.1) (resp. (E.2)) on the
   coordinates of `Xᵢ` pass to `X̃ᵢ` with `Bₙ` replaced by `s³Bₙ`
   (`thirdMoment_linData_le_of_sparse`, `sparse_of_expMoment`, `sparse_of_polyMoment`), and the
   bounds become `C(a, b, d) s D_n^{(1)}` and `C(a, b, d, q) s² (D_n^{(1)} + D_{n,q}^{(2)})`.
6. **Theorem 4.1 for polytope sandwiches** (`multStat_polySet_sub_le_of_cov`, deterministic in
   the data, no sparsity): if `∑ₗ (vB)ₖₗ² ≥ b` and `|vₖᵀ(Σ̂ − BBᵀ)vₗ| ≤ Δ` for all facets `k, l`,
   then `|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ compRate b Δ (log 2m) + (ε/√b)(√(2 log m) + 2)`
   (`compRate b Δ ℓ ≍ Δ^{1/3} ℓ^{2/3}`); `multStat_polySet_sub_le_of_cov_pad` covers every
   `m ≥ 1` (half-spaces included) with `m + 3` in the logarithms. With sparse facets as in
   item 5 and `max_{j,k} |Σ̂ⱼₖ − (BBᵀ)ⱼₖ| ≤ Δ`, the facet error is `s²Δ`
   (`multStat_polySet_sub_le`).
7. **Proposition 4.1 for sparse polytopes, explicit form**
   (`multiplierBootstrap_polySet_of_expMoment`, `_of_polyMoment`): with probability at least
   `1 − α`, simultaneously for all `A` sandwiched by a polytope with sparse facets (any `m ≥ 1`),
   the bound of item 6 holds with `Δ = Δₙ(α)` the library's level under (E.1) or (E.2)
   (`covDevLevelExp`, `covDevLevelPoly`) and `m + 3` in the logarithms.
8. **Non-vacuity** (`radGaussCopy_simpleConvex_of_expMoment`, `_of_polyMoment`,
   `radGaussCopy_sparsePolytope_of_expMoment`, `_of_polyMoment`,
   `radGaussCopy_multiplierBootstrap_polySet_of_expMoment`, `_of_polyMoment`): Rademacher data
   against standard Gaussian vectors, with the identity matrix as facet matrix (`m = p`, `d = 1`,
   `s = 1`; `Bₙ = 2`, `q = 3` in §3 and `q = 4` in §4), satisfy every hypothesis, for every `A` with
   `{w ≤ c} ⊆ A ⊆ {w ≤ c + ε}`.

## Deviations and conventions (the library's own)

* **Facets.** A polytope is `{w : v w ≤ c}` for a matrix `v ∈ ℝ^{m×p}`; [CCK17] use the unit
  outward normals `V(Aᵐ)` and support values `S_{Aᵐ}(v)`. Rows need not be unit vectors, so
  `{v w ≤ c + ε}` is [CCK17]'s `A^{m,ε}` when they are. Condition (C) is stated per set
  (hypotheses `polySet v c ⊆ A ⊆ polySet v (c + a/n)`, `1 ≤ m ≤ (pn)^d`); a per-set bound with
  constants depending only on `(a, b, d)` (and `q`) is equivalent to [CCK17]'s bound on
  `ρₙ(𝒜)` for a class `𝒜 ⊆ A^{si}(a, d)`. `A` need not be convex or Borel (outer measure).
* **Sparsity.** [CCK17]'s (S) and (35) ask `‖v‖₀ ≤ s` for unit `v`; here every row has at most
  `s` nonzero entries, each of modulus `≤ 1` (weaker). (M.1') is assumed on the facets; it
  follows from [CCK17]'s sparse version of (M.1), p. 2317 (`n⁻¹ ∑ᵢ E(vᵀXᵢ)² ≥ b` for unit
  `s`-sparse `v`) when the rows are unit vectors. The covariance error `|vₖᵀ(Σ̂ − Σ)vₗ|` is bounded
  by `s²Δ` through `‖vₖ‖₁ ≤ s` (`abs_mul_mul_transpose_le`).
* **Padding.** Proposition 2.1 is applied in dimension `m + 3` to the facets repeated
  cyclically (`padIdx`), which leaves the polytope unchanged and guarantees `log(m + 3) ≥ 1`;
  then `log((m + 3)n) ≤ (d + 3) log(pn)` (`log_pad_le`), so the constants are
  `C₁(b)(d + 3)^{7/6} + (a/√b)(√(2(d + 2)) + 2)` (and with `C₂(b, q)`).
* **Hypotheses dropped or weakened.** Only the `k = 1` part of (M.2') / (M.2) is used for §3;
  `n ≥ 1` and `d ≥ 0` are derived (`pos_of_le_secondMoment_linData`, `nonneg_of_le_rpow`), and
  `s ≥ 1` in item 5 (`sparsity_pos_of_le_secondMoment_linData`); square integrability of the
  coordinates of `Xᵢ` is assumed in items 3–4 (it is implicit in [CCK17]'s covariance) and derived
  in item 5. As in `HighDimCLT`, (E.2) requires `q ≥ 3` for §3 ([CCK17]: `q > 0`; for `q ≥ 2` see
  `GaussianApproximation.CLTConvexTrunc`) and `q ≥ 2` for item 6;
  rectangles in the inputs have finite endpoints (the extension of the rectangle results to
  endpoints in `[−∞, ∞]` is `EmpiricalProcess.GaussianApproximation.RectExtended`); `Bₙ ≥ 1`,
  `log p ≥ 1` as in [CCK17].
* **Bootstrap.** Theorem 4.1 is stated per set, with [CCK17]'s `Δₙ(𝒜)` replaced by the facet
  covariance error of that set. Item 7 is the explicit (deterministic-level) form; it is uniform
  over all sparse polytopes on one event, as [CCK17]'s Proposition 4.1 is uniform over the
  class. The conversion of `compRate b (s² Δₙ(α)) (log 2(m + 3))` into
  `C(a, b, d, s) D_n^{(1)}(α)` for `m ≤ (pn)^d` ([CCK17]'s paper form) is
  `HighDimBootstrapConvex.multiplierBootstrap_simpleConvex_of_expMoment` (`_of_polyMoment`).
* **Constants** (`simpleConvexConstExp`, `simpleConvexConstPoly`, the factors `s`, `s²`, `s³`)
  are the library's own; [CCK17] assert constants depending only on `a, b, d` (`q`, `s`).

## Not formalized

* **Lemma D.1** of [CCK17] (approximation of an `s`-sparsely convex set containing a ball by a
  polytope with sparse facets, via Barvinok's Corollary 1.5, [CCK17]'s reference [4]), except
  its assembly step (`HighDimFacetBootstrap.polySet_stackMat_subset_iInter_subset`, with the
  component approximations as a hypothesis); hence the passage from Definition 3.1 to item 5:
  Proposition 3.2 is formalized only for sets that already carry a sparse polytope approximation
  (the class `A^1_{sp}(s)` after Lemma D.1) and sets inside a sparse polytope with empty
  `δ`-shrinkage (`HighDimFacetBootstrap.sparsePolytope_thin_sub_le_of_expMoment`).
* **Step 2 of the proof of Proposition 3.2, first case** (a component containing no ball of
  radius `1/n`), which uses Lemma A.2 (Gaussian measure of thin convex sets) and a Berry–Esseen
  bound in dimension `s` ([CCK17]'s reference [24], Theorem 1.3). The truncation to the cube of
  radius `pn^{5/2}` (`HighDimFacetBootstrap.abs_sub_le_cube_of_expMoment`) and the second case of
  Step 2 (`HighDimFacetBootstrap.sparsePolytope_thin_sub_le_of_expMoment`) are formalized under
  (E.1) in `EmpiricalProcess.GaussianApproximation.BootstrapAlmostSure`.
* **Proposition 4.2** (multiplier bootstrap for `A^{sp}(s)`), which needs Lemma D.1, Lemma A.2
  and the truncation for the conditional law (p. 2346); it is not formalized beyond its second
  case (`HighDimFacetBootstrap.multStat_thin_polySet_sub_le`).
* (E.2) with `q < 3` in §3 is not covered by this file; §3 under (E.2) for every `q ≥ 2` (and
  every `q > 0` with `Bₙ ≥ 1`) is `EmpiricalProcess.GaussianApproximation.CLTConvexTrunc`
  (`simpleConvex_sub_le_of_polyMoment_of_two_le`, `sparsePolytope_sub_le_of_polyMoment_of_two_le`,
  and `_of_pos`).

Corollaries 3.1 and 4.1 (log-concave distributions) are in
`EmpiricalProcess.GaussianApproximation.BootstrapAlmostSure` (`simpleConvex_sub_le_logConcave`,
`multiplierBootstrap_logConcave`), with Borell's lemma entering as the hypothesis
`PsiOneL2Bound`; under log-concavity itself (Borell's lemma proved) they are in
`EmpiricalProcess.GaussianApproximation.LogConcave`.
-/

namespace EmpiricalProcess
namespace HighDimCLTConvex

open MeasureTheory ProbabilityTheory Real Set Filter HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal GaussianComparison
  GaussianComparisonMax
open scoped ENNReal NNReal Topology Matrix

section Deterministic

variable {m p : ℕ}

/-- The polytope `{w : (v w)ₖ ≤ cₖ for all k}` generated by the rows of `v`. -/
def polySet (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ) : Set (Fin p → ℝ) :=
  {w | ∀ k, (v *ᵥ w) k ≤ c k}

/-- The linearly transformed data `X̃ᵢ = v Xᵢ`. -/
def linData {n : ℕ} {Ω : Type*} (v : Matrix (Fin m) (Fin p) ℝ) (X : Fin n → Ω → Fin p → ℝ) :
    Fin n → Ω → Fin m → ℝ :=
  fun i ω => v *ᵥ X i ω

lemma normSum_linData {n : ℕ} {Ω : Type*} (v : Matrix (Fin m) (Fin p) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) :
    normSum (linData v X) ω = v *ᵥ normSum X ω := by
  simp [normSum, linData, Matrix.mulVec_smul, Matrix.mulVec_sum]

end Deterministic

section Sandwich

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

lemma tendsto_measureReal_orthant [IsFiniteMeasure P] (U : Ω → Fin m → ℝ) (y : Fin m → ℝ) :
    Tendsto (fun t : ℕ => P.real {ω | ∀ k, -(t : ℝ) ≤ U ω k ∧ U ω k ≤ y k}) atTop
      (𝓝 (P.real {ω | ∀ k, U ω k ≤ y k})) := by
  have hmono : Monotone (fun t : ℕ => {ω | ∀ k, -(t : ℝ) ≤ U ω k ∧ U ω k ≤ y k}) := by
    intro s t hst ω hω k
    have : (s : ℝ) ≤ t := by exact_mod_cast hst
    exact ⟨by linarith [(hω k).1], (hω k).2⟩
  have hU : (⋃ t : ℕ, {ω | ∀ k, -(t : ℝ) ≤ U ω k ∧ U ω k ≤ y k}) = {ω | ∀ k, U ω k ≤ y k} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨t, h⟩ k
      exact (h k).2
    · intro h
      obtain ⟨t, ht⟩ := exists_nat_ge (∑ k, |U ω k|)
      refine ⟨t, fun k => ⟨?_, h k⟩⟩
      have h1 : |U ω k| ≤ ∑ k, |U ω k| :=
        Finset.single_le_sum (f := fun k => |U ω k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ k)
      have h2 := neg_abs_le (U ω k)
      linarith
  have h := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- **The polytope sandwich** (deterministic part of the proof of [CCK17], Proposition 3.1).
If `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + ε}`, the rectangle error of `(v S, v T)` is at most `δ` and the
`ε`-enlargement of the orthant `{v T ≤ c}` has `T`-probability at most `η`, then
`|P(S ∈ A) − Q(T ∈ A)| ≤ δ + η`. `S` and `T` may live on different probability spaces; no
measurability of `A` is needed. -/
theorem abs_sub_le_of_polySet_sandwich {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p : ℕ} {S : Ω → Fin p → ℝ}
    {T : Ω' → Fin p → ℝ}
    (v : Matrix (Fin m) (Fin p) ℝ) {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {ε δ η : ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + ε))
    (hrect : ∀ a c' : Fin m → ℝ,
      |P.real {ω | ∀ k, a k ≤ (v *ᵥ S ω) k ∧ (v *ᵥ S ω) k ≤ c' k}
        - Q.real {ω | ∀ k, a k ≤ (v *ᵥ T ω) k ∧ (v *ᵥ T ω) k ≤ c' k}| ≤ δ)
    (hac : Q.real {ω | ∀ k, (v *ᵥ T ω) k ≤ c k + ε} - Q.real {ω | ∀ k, (v *ᵥ T ω) k ≤ c k}
      ≤ η) :
    |P.real {ω | S ω ∈ A} - Q.real {ω | T ω ∈ A}| ≤ δ + η := by
  have h1 : ∀ y : Fin m → ℝ, |P.real {ω | ∀ k, (v *ᵥ S ω) k ≤ y k}
      - Q.real {ω | ∀ k, (v *ᵥ T ω) k ≤ y k}| ≤ δ := fun y => by
    have hS := tendsto_measureReal_orthant (P := P) (fun ω => v *ᵥ S ω) y
    have hT := tendsto_measureReal_orthant (P := Q) (fun ω => v *ᵥ T ω) y
    exact le_of_tendsto' ((hS.sub hT).abs) fun t => hrect (fun _ => -(t : ℝ)) y
  have hSA : P.real {ω | ∀ k, (v *ᵥ S ω) k ≤ c k} ≤ P.real {ω | S ω ∈ A} :=
    measureReal_mono (fun ω hω => hlow hω)
  have hSA' : P.real {ω | S ω ∈ A} ≤ P.real {ω | ∀ k, (v *ᵥ S ω) k ≤ c k + ε} :=
    measureReal_mono (fun ω hω => hup hω)
  have hTA : Q.real {ω | ∀ k, (v *ᵥ T ω) k ≤ c k} ≤ Q.real {ω | T ω ∈ A} :=
    measureReal_mono (fun ω hω => hlow hω)
  have hTA' : Q.real {ω | T ω ∈ A} ≤ Q.real {ω | ∀ k, (v *ᵥ T ω) k ≤ c k + ε} :=
    measureReal_mono (fun ω hω => hup hω)
  have e1 := abs_sub_le_iff.1 (h1 c)
  have e2 := abs_sub_le_iff.1 (h1 (fun k => c k + ε))
  rw [abs_sub_le_iff]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end Sandwich

/-! ### Transfer of the hypotheses to the transformed data -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m p n : ℕ}

lemma mulVec_apply_eq (v : Matrix (Fin m) (Fin p) ℝ) (x : Fin p → ℝ) (k : Fin m) :
    (v *ᵥ x) k = ∑ j, v k j * x j := rfl

lemma measurable_mulVec (v : Matrix (Fin m) (Fin p) ℝ) :
    Measurable (fun x : Fin p → ℝ => v *ᵥ x) :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable

lemma integral_mulVec_apply {Z : Ω → Fin p → ℝ} (v : Matrix (Fin m) (Fin p) ℝ)
    (hint : ∀ j, Integrable (fun ω => Z ω j) P) (k : Fin m) :
    ∫ ω, (v *ᵥ Z ω) k ∂P = ∑ j, v k j * ∫ ω, Z ω j ∂P := by
  simp_rw [mulVec_apply_eq]
  rw [integral_finsetSum _ (fun j _ => (hint j).const_mul _)]
  simp [integral_const_mul]

lemma integral_mulVec_mul {Z : Ω → Fin p → ℝ} (v : Matrix (Fin m) (Fin p) ℝ)
    (hm : ∀ j, MemLp (fun ω => Z ω j) 2 P) (k l : Fin m) :
    ∫ ω, (v *ᵥ Z ω) k * (v *ᵥ Z ω) l ∂P
      = ∑ j, ∑ j', v k j * v l j' * ∫ ω, Z ω j * Z ω j' ∂P := by
  have e : ∀ ω, (v *ᵥ Z ω) k * (v *ᵥ Z ω) l
      = ∑ j, ∑ j', v k j * v l j' * (Z ω j * Z ω j') := fun ω => by
    rw [mulVec_apply_eq, mulVec_apply_eq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  simp_rw [e]
  have hi : ∀ j j', Integrable (fun ω => v k j * v l j' * (Z ω j * Z ω j')) P := fun j j' =>
    ((hm j).integrable_mul (hm j')).const_mul _
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun j' _ => hi j j')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun j' _ => hi j j')]
  exact Finset.sum_congr rfl fun j' _ => integral_const_mul _ _

variable {X Y W : Fin n → Ω → Fin p → ℝ}

/-- **The structural hypotheses of Proposition 2.1 pass to `X̃ᵢ = v Xᵢ`** ([CCK17], proof of
Proposition 3.1, p. 2334: "application of Proposition 2.1 to `X̃₁, …, X̃ₙ`"): measurability,
independence of the `3n` vectors, Gaussianity of `Ỹᵢ`, `W̃ᵢ =ᵈ Ỹᵢ`, centring and equality of
second moments. Square integrability of the coordinates of `Xᵢ` is assumed (the covariance of
`Xᵢ` is used by [CCK17] throughout). -/
theorem linData_hypotheses (v : Matrix (Fin m) (Fin p) ℝ) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    [IsProbabilityMeasure P] :
    (∀ i, Measurable (linData v X i)) ∧ (∀ i, Measurable (linData v Y i)) ∧
    (∀ i, Measurable (linData v W i)) ∧
    iIndepFun (fun k : Fin 3 × Fin n => ![linData v X, linData v Y, linData v W] k.1 k.2) P ∧
    (∀ i, HasGaussianLaw (linData v Y i) P) ∧
    (∀ i, P.map (linData v W i) = P.map (linData v Y i)) ∧
    (∀ i k, ∫ ω, linData v X i ω k ∂P = 0) ∧ (∀ i k, ∫ ω, linData v Y i ω k ∂P = 0) ∧
    (∀ i k l, ∫ ω, linData v Y i ω k * linData v Y i ω l ∂P
      = ∫ ω, linData v X i ω k * linData v X i ω l ∂P) := by
  have hmv := measurable_mulVec v
  have hmY : ∀ i j, MemLp (fun ω => Y i ω j) 2 P := fun i j =>
    ((hG i).map_fun (ContinuousLinearMap.proj j)).memLp_two
  refine ⟨fun i => hmv.comp (hX i), fun i => hmv.comp (hY i), fun i => hmv.comp (hW i), ?_,
    fun i => (hG i).map_fun (LinearMap.toContinuousLinearMap (Matrix.mulVecLin v)), fun i => ?_,
    fun i k => ?_, fun i k => ?_, fun i k l => ?_⟩
  · have e : (fun k : Fin 3 × Fin n => ![linData v X, linData v Y, linData v W] k.1 k.2)
        = fun k => (fun x => v *ᵥ x) ∘ ![X, Y, W] k.1 k.2 := by
      funext ⟨a, i⟩
      fin_cases a <;> rfl
    rw [e]
    exact hind.comp (fun _ x => v *ᵥ x) (fun _ => hmv)
  · change P.map ((fun x => v *ᵥ x) ∘ W i) = P.map ((fun x => v *ᵥ x) ∘ Y i)
    rw [← Measure.map_map hmv (hW i), ← Measure.map_map hmv (hY i), hlawW]
  · simp only [linData]
    rw [integral_mulVec_apply v (fun j => (hX2 i j).integrable one_le_two)]
    simp [hX1]
  · simp only [linData]
    rw [integral_mulVec_apply v (fun j => (hmY i j).integrable one_le_two)]
    simp [hY1]
  · simp only [linData]
    rw [integral_mulVec_mul v (hmY i), integral_mulVec_mul v (hX2 i)]
    simp_rw [hYY]

end Transfer

/-! ### Proposition 3.1 of [CCK17]: explicit form -/

section Prop31

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

/-- The Gaussian anti-concentration step of the proof of [CCK17], Proposition 3.1, p. 2334
(Lemma A.1, Nazarov's inequality, applied to `(v S^Y)`, whose coordinate variances are
`n⁻¹ ∑ᵢ E (vₖ · Xᵢ)² ≥ b` by (M.1')). -/
lemma polySet_enlarge_sub_le (v : Matrix (Fin m) (Fin p) ℝ)
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![linData v X, linData v Y, linData v W] k.1 k.2)
      P)
    (hG : ∀ i, HasGaussianLaw (linData v Y i) P) (hY1 : ∀ i k, ∫ ω, linData v Y i ω k ∂P = 0)
    (hYY : ∀ i k l, ∫ ω, linData v Y i ω k * linData v Y i ω l ∂P
      = ∫ ω, linData v X i ω k * linData v X i ω l ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    (c : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∀ k, (v *ᵥ normSum Y ω) k ≤ c k + ε} - P.real {ω | ∀ k, (v *ᵥ normSum Y ω) k ≤ c k}
      ≤ ε / √b * (√(2 * Real.log m) + 2) := by
  obtain ⟨hGS, hvar⟩ := hasGaussianLaw_normSum_and_variance hind hG hY1 hYY
  simp only [← normSum_linData]
  exact Nazarov.hasGaussianLaw_rect_sub_le hGS hb (fun k => by rw [hvar k]; exact hM1 k) c hε

/-- **[CCK17], Proposition 3.1, p. 2316, case (E.1), explicit form.** Let
`X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` be independent random vectors in `ℝᵖ`, `Xᵢ` centered with
square-integrable coordinates, `Yᵢ` centered Gaussian with `E YᵢYᵢᵀ = E XᵢXᵢᵀ`, `Wᵢ =ᵈ Yᵢ`. Let
`v ∈ ℝ^{m×p}` (`log m ≥ 1`) and `X̃ᵢ = v Xᵢ`, and assume (M.1') `n⁻¹ ∑ᵢ E X̃ᵢₖ² ≥ b > 0`,
(M.2'), `k = 1`, `n⁻¹ ∑ᵢ E|X̃ᵢₖ|³ ≤ B`, and (E.1') `E e^{|X̃ᵢₖ|/B} ≤ 2`. If a set `A ⊆ ℝᵖ`
satisfies `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + ε}` (`ε ≥ 0`), then
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C₁(b) (B² log⁷(mn)/n)^{1/6} + (ε/√b)(√(2 log m) + 2)`. -/
theorem abs_polySet_sandwich_sub_le_of_expMoment (v : Matrix (Fin m) (Fin p) ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hM2 : ∀ k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i k, Integrable (fun ω => rexp (|linData v X i ω k| / B)) P)
    (hE1 : ∀ i k, ∫ ω, rexp (|linData v X i ω k| / B) ∂P ≤ 2)
    (hm : 1 ≤ Real.log m) {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + ε)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ rectCLTConstExp b * (B ^ 2 * Real.log (m * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + ε / √b * (√(2 * Real.log m) + 2) := by
  have : NeZero m := ⟨by rintro rfl; simp at hm; linarith⟩
  obtain ⟨hX', hY', hW', hind', hG', hlawW', hX1', hY1', hYY'⟩ :=
    linData_hypotheses v hX hY hW hind hG hlawW hX2 hX1 hY1 hYY
  refine abs_sub_le_of_polySet_sandwich v hlow hup (fun a c' => ?_)
    (polySet_enlarge_sub_le v hind' hG' hY1' hYY' hb hM1 c hε)
  simp only [← normSum_linData]
  exact abs_rect_sub_le_of_expMoment hX' hY' hW' hind' hG' hlawW' hX1' hY1' hYY' hb hM1 hB hM2
    hE1i hE1 hm a c'

/-- **[CCK17], Proposition 3.1, p. 2316, case (E.2), explicit form.** As
`abs_polySet_sandwich_sub_le_of_expMoment`, with (E.1') replaced by (E.2')
`E (maxₖ |X̃ᵢₖ|/B)^q ≤ 2`, `q ≥ 3`:
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C₂(b, q) ((B² log⁷(mn)/n)^{1/6} + (B² log³(mn)/n^{1-2/q})^{1/3})
  + (ε/√b)(√(2 log m) + 2)`. -/
theorem abs_polySet_sandwich_sub_le_of_polyMoment (v : Matrix (Fin m) (Fin p) ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hM2 : ∀ k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 3 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖linData v X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖linData v X i ω‖ / B) ^ q ∂P ≤ 2)
    (hm : 1 ≤ Real.log m) {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + ε)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ rectCLTConstPoly b q * ((B ^ 2 * Real.log (m * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (m * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ))
        + ε / √b * (√(2 * Real.log m) + 2) := by
  have : NeZero m := ⟨by rintro rfl; simp at hm; linarith⟩
  obtain ⟨hX', hY', hW', hind', hG', hlawW', hX1', hY1', hYY'⟩ :=
    linData_hypotheses v hX hY hW hind hG hlawW hX2 hX1 hY1 hYY
  refine abs_sub_le_of_polySet_sandwich v hlow hup (fun a c' => ?_)
    (polySet_enlarge_sub_le v hind' hG' hY1' hYY' hb hM1 c hε)
  simp only [← normSum_linData]
  exact abs_rect_sub_le_of_polyMoment hX' hY' hW' hind' hG' hlawW' hX1' hY1' hYY' hb hM1 hB hM2
    hq hE2i hE2 hm a c'

end Prop31

/-! ### Padding the polytope to dimension `m + 3` -/

section Padding

variable {m p : ℕ}

/-- The surjection `Fin (m + 3) → Fin m`, `k ↦ k mod m`, used to repeat the facets of a
polytope so that the dimension `m + 3` satisfies `log(m + 3) ≥ 1` (the library's own device; the
polytope is unchanged). -/
def padIdx (hm : 0 < m) (k : Fin (m + 3)) : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩

lemma padIdx_surjective (hm : 0 < m) : Function.Surjective (padIdx hm) := fun j =>
  ⟨⟨j, by omega⟩, Fin.ext (Nat.mod_eq_of_lt j.2)⟩

lemma polySet_submatrix {M : ℕ} (v : Matrix (Fin m) (Fin p) ℝ) {σ : Fin M → Fin m}
    (hσ : Function.Surjective σ) (c : Fin m → ℝ) :
    polySet (v.submatrix σ id) (c ∘ σ) = polySet v c := by
  ext w
  simp only [polySet, mem_ofPred_eq, Function.comp]
  constructor
  · intro h j
    obtain ⟨k, rfl⟩ := hσ j
    exact h k
  · intro h k
    exact h (σ k)

lemma norm_comp_surjective {M : ℕ} {σ : Fin M → Fin m} (hσ : Function.Surjective σ)
    (x : Fin m → ℝ) : ‖x ∘ σ‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun k => norm_le_pi_norm x (σ k)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    obtain ⟨k, rfl⟩ := hσ j
    exact norm_le_pi_norm (x ∘ σ) k

end Padding

/-! ### Logarithmic bookkeeping for the paper form -/

section LogBounds

lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.add_one_le_exp 2
  have h2 : rexp 2 = rexp 1 * rexp 1 := by rw [← Real.exp_add]; norm_num
  have := Real.add_one_le_exp 1
  nlinarith

/-- With `log p ≥ 1`, `n ≥ 1`, `1 ≤ m ≤ (pn)^d`:
`log((m + 3) n) ≤ (d + 3) log(pn)` and `log(m + 3) ≤ (d + 2) log(pn)`. -/
lemma log_pad_le {m p n : ℕ} {d : ℝ} (hp : 1 ≤ Real.log p) (hn : 0 < n)
    (hm : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) :
    Real.log (((m + 3 : ℕ) : ℝ) * n) ≤ (d + 3) * Real.log ((p : ℝ) * n) ∧
    Real.log ((m + 3 : ℕ) : ℝ) ≤ (d + 2) * Real.log ((p : ℝ) * n) := by
  have hp0 : (0 : ℝ) < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact_mod_cast h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpn : 0 < (p : ℝ) * n := by positivity
  have hL : Real.log p ≤ Real.log ((p : ℝ) * n) := Real.log_le_log hp0 (by nlinarith)
  have hLn : Real.log n ≤ Real.log ((p : ℝ) * n) := by
    rw [Real.log_mul hp0.ne' (by positivity)]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 0 < p by exact_mod_cast hp0)
    linarith [Real.log_nonneg hp1]
  have hlm : Real.log m ≤ d * Real.log ((p : ℝ) * n) := by
    rw [← Real.log_rpow hpn]
    exact Real.log_le_log (by linarith) hmd
  have hM : Real.log ((m + 3 : ℕ) : ℝ) ≤ Real.log 4 + Real.log m := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have h4 := log_four_le_two
  refine ⟨?_, by nlinarith⟩
  rw [Real.log_mul (by positivity) (by positivity)]
  nlinarith

/-- A facet count `1 ≤ m ≤ (pn)^d` with `log p ≥ 1`, `n ≥ 1` forces `d ≥ 0`. -/
lemma nonneg_of_le_rpow {m p n : ℕ} {d : ℝ} (hp : 1 ≤ Real.log p) (hn : 0 < n) (hm : 0 < m)
    (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) : 0 ≤ d := by
  by_contra h0
  have h : d < 0 := lt_of_not_ge h0
  have hp0 : (0 : ℝ) < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · simp [h0] at hp; linarith
    · exact_mod_cast h0
  have hp1 : (1 : ℝ) < p := by
    by_contra h1
    have := Real.log_le_log hp0 (le_of_not_gt h1)
    simp at this
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn : (1 : ℝ) < p * n := by nlinarith
  have h1 := Real.rpow_lt_one_of_one_lt_of_neg hpn h
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- `(B² xᵏ/N)^r ≤ (Kᵏ)^r (B² yᵏ/N)^r` whenever `0 ≤ x ≤ K y`, `y ≥ 0`, `r ≥ 0`, `N > 0`. -/
lemma rate_pow_le (k : ℕ) {x y K B N r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 0 ≤ K)
    (hxy : x ≤ K * y) (hN : 0 < N) (hr : 0 ≤ r) :
    (B ^ 2 * x ^ k / N) ^ r ≤ (K ^ k) ^ r * (B ^ 2 * y ^ k / N) ^ r := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hr
  have h1 : x ^ k ≤ K ^ k * y ^ k := by rw [← mul_pow]; exact pow_le_pow_left₀ hx hxy k
  have h2 : 0 ≤ B ^ 2 / N := by positivity
  calc B ^ 2 * x ^ k / N = B ^ 2 / N * x ^ k := by ring
    _ ≤ B ^ 2 / N * (K ^ k * y ^ k) := mul_le_mul_of_nonneg_left h1 h2
    _ = K ^ k * (B ^ 2 * y ^ k / N) := by ring

/-- The Nazarov term of Proposition 3.1 at `ε = a/n` is of order `D_n^{(1)}`: if `L ≥ 1`,
`0 ≤ ℓ ≤ K L`, `n ≥ 1`, `B ≥ 1`, `a ≥ 0`, `b > 0`, then
`(a/n)/√b (√(2ℓ) + 2) ≤ a/√b (√(2K) + 2) (B² L⁷/n)^{1/6}`. -/
lemma nazTerm_le {a b K L ℓ B n : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hℓ : ℓ ≤ K * L) (hn : 1 ≤ n) (hB : 1 ≤ B) :
    a / n / √b * (√(2 * ℓ) + 2) ≤ a / √b * (√(2 * K) + 2) * (B ^ 2 * L ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have hL0 : 0 ≤ L := by linarith
  have hsL : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have h1 : √(2 * ℓ) + 2 ≤ (√(2 * K) + 2) * √L := by
    have : √(2 * ℓ) ≤ √(2 * K) * √L := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    nlinarith [Real.sqrt_nonneg (2 * K)]
  have h2 : √L / n ≤ (B ^ 2 * L ^ 7 / n) ^ (1 / 6 : ℝ) := by
    have h0 : 0 ≤ √L / n := by positivity
    rw [← pow_six_rpow_sixth h0]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have e : (√L / n) ^ 6 = L ^ 3 / n ^ 6 := by
      rw [div_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hL0]
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have hL3 : L ^ 3 ≤ L ^ 7 := pow_le_pow_right₀ hL (by norm_num)
    have hn6 : n ≤ n ^ 6 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 6 := pow_le_pow_right₀ hn (by norm_num)
    have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
    have hL7 : 0 ≤ L ^ 7 := by positivity
    calc L ^ 3 * n ≤ L ^ 7 * n ^ 6 := mul_le_mul hL3 hn6 (by linarith) hL7
      _ ≤ B ^ 2 * L ^ 7 * n ^ 6 := by
        have : 0 ≤ L ^ 7 * n ^ 6 := by positivity
        nlinarith
  have hc : 0 ≤ a / √b := by positivity
  calc a / n / √b * (√(2 * ℓ) + 2) = a / √b * ((√(2 * ℓ) + 2) / n) := by ring
    _ ≤ a / √b * ((√(2 * K) + 2) * √L / n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by linarith)) hc
    _ = a / √b * (√(2 * K) + 2) * (√L / n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end LogBounds

/-! ### Proposition 3.1 of [CCK17]: the paper's form -/

section Prop31Paper

/-- The constant of [CCK17], Proposition 3.1, (10) (the library's own; depends only on `a`, `b`,
`d`): `C₁(b) (d + 3)^{7/6} + (a/√b)(√(2(d + 2)) + 2)`. -/
noncomputable def simpleConvexConstExp (a b d : ℝ) : ℝ :=
  rectCLTConstExp b * ((d + 3) ^ 7) ^ (1 / 6 : ℝ) + a / √b * (√(2 * (d + 2)) + 2)

/-- The constant of [CCK17], Proposition 3.1, (11) (the library's own; depends only on `a`, `b`,
`d`, `q`): `C₂(b, q) (d + 3)^{7/6} + (a/√b)(√(2(d + 2)) + 2)`. -/
noncomputable def simpleConvexConstPoly (a b d q : ℝ) : ℝ :=
  rectCLTConstPoly b q * ((d + 3) ^ 7) ^ (1 / 6 : ℝ) + a / √b * (√(2 * (d + 2)) + 2)

lemma rectCLTConstExp_nonneg (b : ℝ) : 0 ≤ rectCLTConstExp b := by
  have h := Real.rpow_nonneg (rectCLTSmall_pos b).le (1 / 6 : ℝ)
  unfold rectCLTConstExp
  exact add_nonneg (by positivity) (inv_nonneg.2 h)

lemma rectCLTConstPoly_nonneg (b q : ℝ) : 0 ≤ rectCLTConstPoly b q := by
  have h := Real.rpow_nonneg (rectCLTSmall_pos b).le (1 / 6 : ℝ)
  have hK : 0 ≤ rectCLTKey b := by linarith [eight_le_rectCLTKey b]
  have h2 : 0 ≤ ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) ^ (1 - q / 3) :=
    Real.rpow_nonneg (mul_nonneg (pow_nonneg (div_nonneg hK (by norm_num)) 3) (by positivity)) _
  have hc : 0 < 1 + 12 * √3 := by positivity
  have h3 : 0 ≤ 2 * (1 + 12 * √3)
      + (2 * ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) ^ (1 - q / 3) / (1 + 12 * √3)
      + 192 * rexp 2 / (1 + 12 * √3)) := by
    have e1 : 0 ≤ 2 * ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) ^ (1 - q / 3) / (1 + 12 * √3) :=
      div_nonneg (mul_nonneg (by norm_num) h2) hc.le
    have e2 : 0 ≤ 192 * rexp 2 / (1 + 12 * √3) := by positivity
    linarith
  have h5 : 0 ≤ 5 * rectCLTKey b ^ 2 := by positivity
  have h4 := inv_nonneg.2 h
  unfold rectCLTConstPoly
  nlinarith [mul_nonneg h5 h3]

lemma one_le_log_three : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- (M.1') with `b > 0` for some facet forces `n ≥ 1` (for `n = 0`, `n⁻¹ = 0` in Lean). -/
lemma pos_of_le_secondMoment_linData {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m p n : ℕ}
    {X : Fin n → Ω → Fin p → ℝ} (v : Matrix (Fin m) (Fin p) ℝ) (hm0 : 0 < m) {b : ℝ} (hb : 0 < b)
    (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have := hM1 ⟨0, hm0⟩
    simp at this
    linarith
  · exact h

lemma one_le_log_pad (m : ℕ) : 1 ≤ Real.log ((m + 3 : ℕ) : ℝ) :=
  one_le_log_three.trans (Real.log_le_log (by norm_num)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

/-- **[CCK17], Proposition 3.1, (10), p. 2316 (simple convex sets, case (E.1)).** Let `A` satisfy
condition (C) of [CCK17], p. 2315: `Aᵐ ⊆ A ⊆ A^{m,ε}` with `ε = a/n` for a polytope
`Aᵐ = {w : v w ≤ c}` with `1 ≤ m ≤ (pn)^d` facets, and let (M.1'), (M.2') (`k = 1`) and (E.1')
hold for `X̃ᵢ = v Xᵢ` with `Bₙ ≥ 1`; assume `log p ≥ 1` (`p ≥ 3`). Then
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(a, b, d) D_n^{(1)}`, `C = simpleConvexConstExp a b d`.
(`n ≥ 1` and `d ≥ 0` follow from (M.1') and `1 ≤ m ≤ (pn)^d`; [CCK17] assume `n ≥ 4`.)

Conventions: the rows of `v` need not be unit vectors (for unit rows `{v w ≤ c + ε}` is
[CCK17]'s `A^{m,ε}`); `A` need not be convex or Borel; the per-set bound is equivalent to the
bound on `ρₙ(𝒜)` for any class `𝒜` of such sets. -/
theorem simpleConvex_sub_le_of_expMoment {a d : ℝ} (ha : 0 ≤ a) (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i k, Integrable (fun ω => rexp (|linData v X i ω k| / B)) P)
    (hE1 : ∀ i k, ∫ ω, rexp (|linData v X i ω k| / B) ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexConstExp a b d
        * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have hn := pos_of_le_secondMoment_linData v hm0 hb hM1
  have hd := nonneg_of_le_rpow hp hn hm0 hmd
  have hσ := padIdx_surjective hm0
  set v' : Matrix (Fin (m + 3)) (Fin p) ℝ := v.submatrix (padIdx hm0) id
  have hlow' : polySet v' (c ∘ padIdx hm0) ⊆ A := by
    rw [polySet_submatrix v hσ]; exact hlow
  have hup' : A ⊆ polySet v' (fun k => (c ∘ padIdx hm0) k + a / n) := by
    rw [show (fun k => (c ∘ padIdx hm0) k + a / n) = (fun k => c k + a / n) ∘ padIdx hm0 from rfl,
      polySet_submatrix v hσ]
    exact hup
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ Real.log ((p : ℝ) * n) := by
    have hp0 : (0 : ℝ) < p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · simp [h] at hp; linarith
      · exact_mod_cast h
    exact hp.trans (Real.log_le_log hp0 (by nlinarith))
  have h := abs_polySet_sandwich_sub_le_of_expMoment v' hX hY hW hind hG hlawW hX2 hX1 hY1 hYY hb
    (fun k => hM1 (padIdx hm0 k)) (by linarith) (fun k => hM2 (padIdx hm0 k))
    (fun i k => hE1i i (padIdx hm0 k)) (fun i k => hE1 i (padIdx hm0 k)) (one_le_log_pad m)
    (by positivity) hlow' hup'
  obtain ⟨hl1, hl2⟩ := log_pad_le hp hn hm0 hmd
  have t1 := rate_pow_le 7 (B := B) (x := Real.log (((m + 3 : ℕ) : ℝ) * n))
    (y := Real.log ((p : ℝ) * n)) (K := d + 3) (Real.log_nonneg (by
      have : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by push_cast; linarith [m.cast_nonneg (α := ℝ)]
      nlinarith)) (by linarith) (by linarith) hl1 hn' (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have t2 := nazTerm_le ha hb (by linarith) hL hl2 hn1 hB
  have hC := rectCLTConstExp_nonneg b
  refine h.trans ?_
  calc _ ≤ rectCLTConstExp b * (((d + 3) ^ 7) ^ (1 / 6 : ℝ)
          * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ))
        + a / √b * (√(2 * (d + 2)) + 2) * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left t1 hC) t2
    _ = _ := by unfold simpleConvexConstExp; ring

/-- `((K³)^{1/3}) ≤ (K⁷)^{1/6}` for `K ≥ 1`. -/
lemma cube_root_le_rpow_sixth {K : ℝ} (hK : 1 ≤ K) :
    (K ^ 3) ^ (1 / 3 : ℝ) ≤ (K ^ 7) ^ (1 / 6 : ℝ) := by
  have hK0 : 0 ≤ K := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hK0, ← Real.rpow_natCast, ← Real.rpow_mul hK0]
  exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)

/-- **[CCK17], Proposition 3.1, (11), p. 2316 (simple convex sets, case (E.2)).** As
`simpleConvex_sub_le_of_expMoment`, with (E.1') replaced by (E.2') `E (maxₖ |X̃ᵢₖ|/Bₙ)^q ≤ 2`,
`q ≥ 3`: `|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(a, b, d, q) (D_n^{(1)} + D_{n,q}^{(2)})`,
`C = simpleConvexConstPoly a b d q`. [CCK17] allow `q > 0`; the range `q ≥ 3` is that of
`HighDimCLT.abs_rect_sub_le_of_polyMoment` (see its docstring). For every `q ≥ 2` (and every
`q > 0` with `Bₙ ≥ 1`) see `HighDimCLTConvexTrunc.simpleConvex_sub_le_of_polyMoment_of_two_le`
(`_of_pos`).
-/
theorem simpleConvex_sub_le_of_polyMoment {a d : ℝ} (ha : 0 ≤ a) (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 3 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖linData v X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖linData v X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexConstPoly a b d q
        * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  have hn := pos_of_le_secondMoment_linData v hm0 hb hM1
  have hd := nonneg_of_le_rpow hp hn hm0 hmd
  have hσ := padIdx_surjective hm0
  set v' : Matrix (Fin (m + 3)) (Fin p) ℝ := v.submatrix (padIdx hm0) id
  have hlow' : polySet v' (c ∘ padIdx hm0) ⊆ A := by
    rw [polySet_submatrix v hσ]; exact hlow
  have hup' : A ⊆ polySet v' (fun k => (c ∘ padIdx hm0) k + a / n) := by
    rw [show (fun k => (c ∘ padIdx hm0) k + a / n) = (fun k => c k + a / n) ∘ padIdx hm0 from rfl,
      polySet_submatrix v hσ]
    exact hup
  have hnorm : ∀ i ω, ‖linData v' X i ω‖ = ‖linData v X i ω‖ := fun i ω =>
    norm_comp_surjective hσ (linData v X i ω)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ Real.log ((p : ℝ) * n) := by
    have hp0 : (0 : ℝ) < p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · simp [h] at hp; linarith
      · exact_mod_cast h
    exact hp.trans (Real.log_le_log hp0 (by nlinarith))
  have h := abs_polySet_sandwich_sub_le_of_polyMoment v' hX hY hW hind hG hlawW hX2 hX1 hY1 hYY hb
    (fun k => hM1 (padIdx hm0 k)) (by linarith) (fun k => hM2 (padIdx hm0 k)) hq
    (fun i => by simp only [hnorm]; exact hE2i i) (fun i => by simp only [hnorm]; exact hE2 i)
    (one_le_log_pad m) (by positivity) hlow' hup'
  obtain ⟨hl1, hl2⟩ := log_pad_le hp hn hm0 hmd
  have hx0 : 0 ≤ Real.log (((m + 3 : ℕ) : ℝ) * n) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith)
  have t1 := rate_pow_le 7 (B := B) hx0 (by linarith) (by linarith : (0 : ℝ) ≤ d + 3) hl1 hn'
    (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have t3 := rate_pow_le 3 (B := B) hx0 (by linarith) (by linarith : (0 : ℝ) ≤ d + 3) hl1
    (Real.rpow_pos_of_pos hn' (1 - 2 / q)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hK := cube_root_le_rpow_sixth (by linarith : (1 : ℝ) ≤ d + 3)
  have t2 := nazTerm_le ha hb (by linarith) hL hl2 hn1 hB
  have hC := rectCLTConstPoly_nonneg b q
  have hD1 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by positivity
  have hD2 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) := by
    have : (0 : ℝ) ≤ Real.log (p * n) := by linarith
    positivity
  have t3' := t3.trans (mul_le_mul_of_nonneg_right hK hD2)
  have hN : 0 ≤ a / √b * (√(2 * (d + 2)) + 2) := by positivity
  refine h.trans ?_
  calc _ ≤ rectCLTConstPoly b q * (((d + 3) ^ 7) ^ (1 / 6 : ℝ)
          * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)))
        + a / √b * (√(2 * (d + 2)) + 2)
          * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC) (t2.trans ?_)
        · rw [mul_add]; exact add_le_add t1 t3'
        · exact mul_le_mul_of_nonneg_left (by linarith) hN
    _ = _ := by unfold simpleConvexConstPoly; ring

end Prop31Paper

/-! ### Sparse facets: transfer of (M.2), (E.1), (E.2) ([CCK17], proof of Proposition 3.2) -/

section Sparse

variable {m p : ℕ}

/-- The support `{j : vₖⱼ ≠ 0}` of the `k`-th row of `v` (the "main components"). -/
noncomputable def rowSupp (v : Matrix (Fin m) (Fin p) ℝ) (k : Fin m) : Finset (Fin p) :=
  Finset.univ.filter fun j => v k j ≠ 0

lemma abs_mulVec_le_sum (v : Matrix (Fin m) (Fin p) ℝ) {k : Fin m} (hv1 : ∀ j, |v k j| ≤ 1)
    (x : Fin p → ℝ) : |(v *ᵥ x) k| ≤ ∑ j ∈ rowSupp v k, |x j| := by
  have e : (v *ᵥ x) k = ∑ j ∈ rowSupp v k, v k j * x j := by
    rw [mulVec_apply_eq, rowSupp, Finset.sum_filter_of_ne]
    intro j _ h
    exact left_ne_zero_of_mul h
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hv1 j)

lemma norm_mulVec_le (v : Matrix (Fin m) (Fin p) ℝ) {s : ℕ} (hsupp : ∀ k, (rowSupp v k).card ≤ s)
    (hv1 : ∀ k j, |v k j| ≤ 1) (x : Fin p → ℝ) : ‖v *ᵥ x‖ ≤ s * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Real.norm_eq_abs]
  refine (abs_mulVec_le_sum v (hv1 k) x).trans ?_
  calc ∑ j ∈ rowSupp v k, |x j| ≤ ∑ _j ∈ rowSupp v k, ‖x‖ :=
        Finset.sum_le_sum fun j _ => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x j
    _ = (rowSupp v k).card * ‖x‖ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ s * ‖x‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsupp k) (norm_nonneg x)

/-- Jensen's inequality for cubes: `(∑_{j ∈ J} aⱼ)³ ≤ |J|² ∑_{j ∈ J} aⱼ³` for `a ≥ 0`. -/
lemma sum_pow_three_le_card_sq_mul {ι : Type*} (J : Finset ι) {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (∑ j ∈ J, a j) ^ 3 ≤ (J.card : ℝ) ^ 2 * ∑ j ∈ J, a j ^ 3 := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp
  have hk : (0 : ℝ) < J.card := Nat.cast_pos.2 hne.card_pos
  have h := (convexOn_pow 3).map_sum_le (t := J) (w := fun _ => (J.card : ℝ)⁻¹) (p := a)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun j _ => mem_Ici.2 (ha j))
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  have e : (∑ j ∈ J, a j) ^ 3 = (J.card : ℝ) ^ 3 * ((J.card : ℝ)⁻¹ * ∑ j ∈ J, a j) ^ 3 := by
    field_simp
  rw [e]
  calc (J.card : ℝ) ^ 3 * ((J.card : ℝ)⁻¹ * ∑ j ∈ J, a j) ^ 3
      ≤ (J.card : ℝ) ^ 3 * ((J.card : ℝ)⁻¹ * ∑ j ∈ J, a j ^ 3) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (J.card : ℝ) ^ 2 * ∑ j ∈ J, a j ^ 3 := by field_simp

lemma abs_mulVec_pow_three_le (v : Matrix (Fin m) (Fin p) ℝ) {s : ℕ} {k : Fin m}
    (hsupp : (rowSupp v k).card ≤ s) (hv1 : ∀ j, |v k j| ≤ 1) (x : Fin p → ℝ) :
    |(v *ᵥ x) k| ^ 3 ≤ (s : ℝ) ^ 2 * ∑ j ∈ rowSupp v k, |x j| ^ 3 := by
  calc |(v *ᵥ x) k| ^ 3 ≤ (∑ j ∈ rowSupp v k, |x j|) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_mulVec_le_sum v hv1 x) 3
    _ ≤ ((rowSupp v k).card : ℝ) ^ 2 * ∑ j ∈ rowSupp v k, |x j| ^ 3 :=
        sum_pow_three_le_card_sq_mul _ (fun j => abs_nonneg _)
    _ ≤ (s : ℝ) ^ 2 * ∑ j ∈ rowSupp v k, |x j| ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => by positivity)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsupp) 2

/-- Convexity of `exp` with an `s`-term average padded by zeros: for `|J| ≤ s`, `s ≥ 1`,
`exp((∑_{j ∈ J} yⱼ)/s) ≤ (∑_{j ∈ J} e^{yⱼ})/s + (1 − |J|/s)`. -/
lemma exp_sum_div_le {ι : Type*} (J : Finset ι) {s : ℕ} (hs : 0 < s) (hJ : J.card ≤ s)
    (y : ι → ℝ) :
    rexp ((∑ j ∈ J, y j) / s) ≤ (∑ j ∈ J, rexp (y j)) / s + (1 - J.card / s) := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp
  have hk : (0 : ℝ) < J.card := Nat.cast_pos.2 hne.card_pos
  set u := (∑ j ∈ J, y j) / J.card
  have h1 : rexp u ≤ (∑ j ∈ J, rexp (y j)) / J.card := by
    have := convexOn_exp.map_sum_le (t := J) (w := fun _ => (J.card : ℝ)⁻¹) (p := y)
      (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun _ _ => mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at this
    have e1 : u = (J.card : ℝ)⁻¹ * ∑ j ∈ J, y j := by simp only [u]; ring
    rw [e1, div_eq_inv_mul]
    exact this
  set t := (J.card : ℝ) / s
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one hs']; exact_mod_cast hJ
  have h2 : rexp (t * u) ≤ t * rexp u + (1 - t) := by
    have := convexOn_exp.2 (mem_univ u) (mem_univ 0) ht0 (by linarith : 0 ≤ 1 - t)
      (by ring)
    simpa using this
  have e : (∑ j ∈ J, y j) / s = t * u := by
    simp only [t, u]; field_simp
  rw [e]
  refine h2.trans ?_
  have : t * rexp u ≤ (∑ j ∈ J, rexp (y j)) / s := by
    calc t * rexp u ≤ t * ((∑ j ∈ J, rexp (y j)) / J.card) := mul_le_mul_of_nonneg_left h1 ht0
      _ = (∑ j ∈ J, rexp (y j)) / s := by simp only [t]; field_simp
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {X : Fin n → Ω → Fin p → ℝ}

omit [IsProbabilityMeasure P] in
/-- **(M.2) for sparse facets** ([CCK17], proof of Proposition 3.2, Step 1, p. 2337, `k = 1`):
if every row of `v` has at most `s` nonzero entries, all of modulus `≤ 1`, and
`n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ B` for all `j`, then `n⁻¹ ∑ᵢ E|vₖ · Xᵢ|³ ≤ s³ B` for all `k`. -/
lemma thirdMoment_linData_le_of_sparse (v : Matrix (Fin m) (Fin p) ℝ) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s)
    (hv1 : ∀ k j, |v k j| ≤ 1) (hX : ∀ i, Measurable (X i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P) {B : ℝ} (hB : 0 ≤ B)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B) (k : Fin m) :
    (n : ℝ)⁻¹ * ∑ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P ≤ (s : ℝ) ^ 3 * B := by
  have hint : ∀ i j, Integrable (fun ω => |X i ω j| ^ 3) P := fun i j =>
    (hX3 i).mono (by have := hX i; fun_prop) (ae_of_all _ fun ω => by
      simp only [norm_pow, Real.norm_eq_abs, abs_abs, abs_norm]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (X i ω) j) 3)
  have h1 : ∀ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P
      ≤ (s : ℝ) ^ 2 * ∑ j ∈ rowSupp v k, ∫ ω, |X i ω j| ^ 3 ∂P := fun i => by
    rw [← integral_finsetSum _ (fun j _ => hint i j), ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
      ((integrable_finsetSum _ fun j _ => hint i j).const_mul _)
      (ae_of_all _ fun ω => abs_mulVec_pow_three_le v (hsupp k) (hv1 k) (X i ω))
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  calc (n : ℝ)⁻¹ * ∑ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P
      ≤ (n : ℝ)⁻¹ * ∑ i, (s : ℝ) ^ 2 * ∑ j ∈ rowSupp v k, ∫ ω, |X i ω j| ^ 3 ∂P :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i) hn0
    _ = (s : ℝ) ^ 2 * ∑ j ∈ rowSupp v k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (s : ℝ) ^ 2 * ∑ _j ∈ rowSupp v k, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hM2 j) (by positivity)
    _ = (s : ℝ) ^ 2 * ((rowSupp v k).card * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s : ℝ) ^ 2 * (s * B) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hB) (by positivity)
        exact_mod_cast hsupp k
    _ = (s : ℝ) ^ 3 * B := by ring

/-- **(E.1) for sparse facets** ([CCK17], proof of Proposition 3.2, Step 1, p. 2337): if every
row of `v` has at most `s ≥ 1` nonzero entries, all of modulus `≤ 1`, and `E e^{|Xᵢⱼ|/B} ≤ 2`,
then `E e^{|vₖ · Xᵢ|/B'} ≤ 2` for every `B' ≥ sB` ([CCK17]: `B' = sBₙ`, through the triangle
inequality for `‖·‖_{ψ₁}`; here through the convexity of `exp`). -/
lemma sparse_of_expMoment (v : Matrix (Fin m) (Fin p) ℝ) {s : ℕ} (hs : 0 < s)
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hX : ∀ i, Measurable (X i)) {B B' : ℝ} (hB : 0 < B) (hBB' : s * B ≤ B')
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2) (i : Fin n) (k : Fin m) :
    Integrable (fun ω => rexp (|linData v X i ω k| / B')) P ∧
    ∫ ω, rexp (|linData v X i ω k| / B') ∂P ≤ 2 := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  set J := rowSupp v k
  set g : Ω → ℝ := fun ω => (∑ j ∈ J, rexp (|X i ω j| / B)) / s + (1 - J.card / s)
  have hpt : ∀ ω, rexp (|linData v X i ω k| / B') ≤ g ω := fun ω => by
    refine le_trans (Real.exp_le_exp.2 ?_) (exp_sum_div_le J hs (hsupp k) _)
    have h1 := abs_mulVec_le_sum v (hv1 k) (X i ω)
    have hsB : 0 < s * B := by positivity
    calc |linData v X i ω k| / B' ≤ |linData v X i ω k| / (s * B) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hsB hBB'
      _ ≤ (∑ j ∈ J, |X i ω j|) / (s * B) := div_le_div_of_nonneg_right h1 hsB.le
      _ = (∑ j ∈ J, |X i ω j| / B) / s := by rw [← Finset.sum_div]; field_simp
  have hg : Integrable g P :=
    ((integrable_finsetSum _ fun j _ => hE1i i j).div_const _).add (integrable_const _)
  have hmeas : AEStronglyMeasurable (fun ω => rexp (|linData v X i ω k| / B')) P := by
    have : Measurable (linData v X i) := (measurable_mulVec v).comp (hX i)
    fun_prop
  have hI : Integrable (fun ω => rexp (|linData v X i ω k| / B')) P :=
    hg.mono' hmeas (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  refine ⟨hI, (integral_mono hI hg hpt).trans ?_⟩
  simp only [g]
  rw [integral_add ((integrable_finsetSum _ fun j _ => hE1i i j).div_const _) (integrable_const _),
    integral_div, integral_finsetSum _ fun j _ => hE1i i j, integral_const, probReal_univ,
    one_smul]
  have h2 : ∑ j ∈ J, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2 * J.card := by
    calc _ ≤ ∑ _j ∈ J, (2 : ℝ) := Finset.sum_le_sum fun j _ => hE1 i j
      _ = 2 * J.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hJ : (J.card : ℝ) / s ≤ 1 := by rw [div_le_one hs']; exact_mod_cast hsupp k
  have h3 : (∑ j ∈ J, ∫ ω, rexp (|X i ω j| / B) ∂P) / s ≤ 2 * (J.card / s) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h2 hs'.le
  linarith

omit [IsProbabilityMeasure P] in
/-- **(E.2) for sparse facets** ([CCK17], proof of Proposition 3.2, Step 1, p. 2337):
`‖v x‖_∞ ≤ s ‖x‖_∞`, so `E (‖v Xᵢ‖/B')^q ≤ E (‖Xᵢ‖/B)^q ≤ 2` for every `B' ≥ sB`. -/
lemma sparse_of_polyMoment (v : Matrix (Fin m) (Fin p) ℝ) {s : ℕ} (hs : 0 < s)
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hX : ∀ i, Measurable (X i)) {B B' q : ℝ} (hB : 0 < B) (hBB' : s * B ≤ B') (hq : 0 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2) (i : Fin n) :
    Integrable (fun ω => (‖linData v X i ω‖ / B') ^ q) P ∧
    ∫ ω, (‖linData v X i ω‖ / B') ^ q ∂P ≤ 2 := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hsB : 0 < s * B := by positivity
  have hB' : 0 < B' := hsB.trans_le hBB'
  have hpt : ∀ ω, (‖linData v X i ω‖ / B') ^ q ≤ (‖X i ω‖ / B) ^ q := fun ω => by
    refine Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hB'.le) ?_ hq
    calc ‖linData v X i ω‖ / B' ≤ ‖linData v X i ω‖ / (s * B) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hsB hBB'
      _ ≤ (s * ‖X i ω‖) / (s * B) :=
          div_le_div_of_nonneg_right (norm_mulVec_le v hsupp hv1 (X i ω)) hsB.le
      _ = ‖X i ω‖ / B := by field_simp
  have hmeas : AEStronglyMeasurable (fun ω => (‖linData v X i ω‖ / B') ^ q) P := by
    have : Measurable (linData v X i) := (measurable_mulVec v).comp (hX i)
    fun_prop
  have hI : Integrable (fun ω => (‖linData v X i ω‖ / B') ^ q) P :=
    (hE2i i).mono' hmeas (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hB'.le) _)]
      exact hpt ω)
  exact ⟨hI, (integral_mono hI (hE2i i) hpt).trans (hE2 i)⟩

end Sparse

/-! ### Sets with sparse polytope approximations ([CCK17], Proposition 3.2, Step 1) -/

section SparsePolytope

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

omit [IsProbabilityMeasure P] in
/-- A facet matrix whose first row satisfies (M.1') with `b > 0` has a nonzero entry, so the
sparsity level `s` of `sparsePolytope_sub_le_of_expMoment` is positive. -/
lemma sparsity_pos_of_le_secondMoment_linData {X : Fin n → Ω → Fin p → ℝ}
    (v : Matrix (Fin m) (Fin p) ℝ) (hm0 : 0 < m)
    {s : ℕ} (hsupp : ∀ k, (rowSupp v k).card ≤ s) {b : ℝ} (hb : 0 < b)
    (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P) : 0 < s := by
  by_contra h
  set k0 : Fin m := ⟨0, hm0⟩
  have hv0 : ∀ j, v k0 j = 0 := fun j => by
    by_contra hj
    have hmem : j ∈ rowSupp v k0 := by simp [rowSupp, hj]
    have := Finset.card_pos.2 ⟨j, hmem⟩
    have := hsupp k0
    omega
  have hz : ∀ i ω, linData v X i ω k0 = 0 := fun i ω => by
    simp [linData, mulVec_apply_eq, hv0]
  have := hM1 k0
  simp only [hz] at this
  simp at this
  linarith

omit [IsProbabilityMeasure P] in
/-- Coordinates of a random vector with `E‖Z‖³ < ∞` are square integrable. -/
lemma memLp_two_coord_of_norm_pow_three [IsFiniteMeasure P] {Z : Ω → Fin p → ℝ}
    (hZ : Measurable Z) (h3 : Integrable (fun ω => ‖Z ω‖ ^ 3) P) (j : Fin p) :
    MemLp (fun ω => Z ω j) 2 P := by
  have hm : Measurable fun ω => Z ω j := (measurable_pi_apply j).comp hZ
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ((integrable_const 1).add h3).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 : |Z ω j| ≤ ‖Z ω‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (Z ω) j
  have ht : 0 ≤ ‖Z ω‖ := norm_nonneg _
  have h2 : |Z ω j| ^ 2 ≤ ‖Z ω‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  show |Z ω j| ^ 2 ≤ 1 + ‖Z ω‖ ^ 3
  rcases le_total ‖Z ω‖ 1 with h | h
  · nlinarith
  · nlinarith

lemma ne_zero_of_one_le_log {p : ℕ} (hp : 1 ≤ Real.log p) : NeZero p :=
  ⟨by rintro rfl; simp at hp; linarith⟩

/-- `((s³B)² x/N)^{1/6} = s (B² x/N)^{1/6}` for `s, x ≥ 0`, `N > 0`. -/
lemma sparse_rate_sixth {s B x N : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hN : 0 < N) :
    ((s ^ 3 * B) ^ 2 * x / N) ^ (1 / 6 : ℝ) = s * (B ^ 2 * x / N) ^ (1 / 6 : ℝ) := by
  rw [show (s ^ 3 * B) ^ 2 * x / N = s ^ 6 * (B ^ 2 * x / N) by ring,
    Real.mul_rpow (by positivity) (by positivity), pow_six_rpow_sixth hs]

/-- `((s³B)² x/N)^{1/3} = s² (B² x/N)^{1/3}` for `x ≥ 0`, `N > 0`. -/
lemma sparse_rate_third {s B x N : ℝ} (hx : 0 ≤ x) (hN : 0 < N) :
    ((s ^ 3 * B) ^ 2 * x / N) ^ (1 / 3 : ℝ) = s ^ 2 * (B ^ 2 * x / N) ^ (1 / 3 : ℝ) := by
  rw [show (s ^ 3 * B) ^ 2 * x / N = (s ^ 2) ^ 3 * (B ^ 2 * x / N) by ring,
    Real.mul_rpow (by positivity) (by positivity), pow_three_rpow_third (by positivity)]

/-- **[CCK17], Proposition 3.2, (12), p. 2317, for sets with a sparse polytope approximation
(Step 1 of the proof, pp. 2336–2337, case (E.1)).** Let `A ⊆ ℝᵖ` satisfy
`{v w ≤ c} ⊆ A ⊆ {v w ≤ c + a/n}` for a polytope with `1 ≤ m ≤ (pn)^d` facets whose normals
`vₖ` have at most `s` nonzero entries, each of modulus `≤ 1` (for instance unit vectors with
`‖vₖ‖₀ ≤ s`, the conclusion of [CCK17], Lemma D.1, (35)). Assume, in [CCK17]'s setting
(`log p ≥ 1`), (M.1') on the facets (implied by [CCK17]'s sparse (M.1), p. 2317, when
the `vₖ` are unit vectors), (M.2) (`k = 1`) and (E.1) for the coordinates of `Xᵢ` with
`Bₙ ≥ 1`. Then `|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(a, b, d) s D_n^{(1)}`,
`C = simpleConvexConstExp a b d`.

The proof is [CCK17]'s: (M.2) and (E.1) pass to `X̃ᵢ = v Xᵢ` with `Bₙ` replaced by `s³Bₙ`
(`thirdMoment_linData_le_of_sparse`, `sparse_of_expMoment`), and Proposition 3.1 applies
(`simpleConvex_sub_le_of_expMoment`). -/
theorem sparsePolytope_sub_le_of_expMoment {a d : ℝ} (ha : 0 ≤ a)
    (v : Matrix (Fin m) (Fin p) ℝ) (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d)
    (hp : 1 ≤ Real.log p) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexConstExp a b d * s * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have := ne_zero_of_one_le_log hp
  have hn := pos_of_le_secondMoment_linData v hm0 hb hM1
  have hB0 : 0 < B := by linarith
  have hs := sparsity_pos_of_le_secondMoment_linData v hm0 hsupp hb hM1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P := fun i =>
    integrable_norm_pow_three_of_exp (hX i) hB0 (hE1i i)
  have hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P := fun i j =>
    memLp_two_coord_of_norm_pow_three (hX i) (hX3 i) j
  have hs3 : (s : ℝ) ≤ (s : ℝ) ^ 3 := le_self_pow₀ hs1 (by norm_num)
  have hB' : 1 ≤ (s : ℝ) ^ 3 * B := by nlinarith [one_le_pow₀ (n := 3) hs1]
  have hsB : (s : ℝ) * B ≤ (s : ℝ) ^ 3 * B := mul_le_mul_of_nonneg_right hs3 hB0.le
  have h := simpleConvex_sub_le_of_expMoment ha v hm0 hmd hp hX hY hW hind hG hlawW hX2 hX1 hY1 hYY
    hb hM1 hB' (thirdMoment_linData_le_of_sparse v hsupp hv1 hX hX3 hB0.le hM2)
    (fun i k => (sparse_of_expMoment v hs hsupp hv1 hX hB0 hsB hE1i hE1 i k).1)
    (fun i k => (sparse_of_expMoment v hs hsupp hv1 hX hB0 hsB hE1i hE1 i k).2) hlow hup
  have hL : 0 ≤ Real.log ((p : ℝ) * n) ^ 7 := by
    have : (1 : ℝ) ≤ (p : ℝ) * n := by
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact pow_nonneg (Real.log_nonneg this) 7
  rw [sparse_rate_sixth (by positivity) hL (Nat.cast_pos.2 hn)] at h
  exact h.trans (le_of_eq (by ring))

/-- **[CCK17], Proposition 3.2, (13), p. 2317, for sets with a sparse polytope approximation
(Step 1 of the proof, case (E.2)).** As `sparsePolytope_sub_le_of_expMoment`, with (E.1) replaced by
(E.2) `E (maxⱼ |Xᵢⱼ|/Bₙ)^q ≤ 2`, `q ≥ 3`: `|P(S^X ∈ A) − P(S^Y ∈ A)|
  ≤ C(a, b, d, q) s² (D_n^{(1)} + D_{n,q}^{(2)})`, `C = simpleConvexConstPoly a b d q`. For `q ≥ 2`
see `HighDimCLTConvexTrunc.sparsePolytope_sub_le_of_polyMoment_of_two_le`. -/
theorem sparsePolytope_sub_le_of_polyMoment {a d : ℝ} (ha : 0 ≤ a)
    (v : Matrix (Fin m) (Fin p) ℝ) (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d)
    (hp : 1 ≤ Real.log p) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 3 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexConstPoly a b d q * (s : ℝ) ^ 2
        * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  have := ne_zero_of_one_le_log hp
  have hn := pos_of_le_secondMoment_linData v hm0 hb hM1
  have hB0 : 0 < B := by linarith
  have hs := sparsity_pos_of_le_secondMoment_linData v hm0 hsupp hb hM1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P := fun i =>
    integrable_norm_pow_three_of_rpow (hX i) hB0 hq (hE2i i)
  have hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P := fun i j =>
    memLp_two_coord_of_norm_pow_three (hX i) (hX3 i) j
  have hs3 : (s : ℝ) ≤ (s : ℝ) ^ 3 := le_self_pow₀ hs1 (by norm_num)
  have hB' : 1 ≤ (s : ℝ) ^ 3 * B := by nlinarith [one_le_pow₀ (n := 3) hs1]
  have hsB : (s : ℝ) * B ≤ (s : ℝ) ^ 3 * B := mul_le_mul_of_nonneg_right hs3 hB0.le
  have h := simpleConvex_sub_le_of_polyMoment ha v hm0 hmd hp hX hY hW hind hG hlawW hX2 hX1 hY1 hYY
    hb hM1 hB' (thirdMoment_linData_le_of_sparse v hsupp hv1 hX hX3 hB0.le hM2) hq
    (fun i => (sparse_of_polyMoment v hs hsupp hv1 hX hB0 hsB (by linarith) hE2i hE2 i).1)
    (fun i => (sparse_of_polyMoment v hs hsupp hv1 hX hB0 hsB (by linarith) hE2i hE2 i).2) hlow hup
  have hpn : (1 : ℝ) ≤ (p : ℝ) * n := by
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hl := Real.log_nonneg hpn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [sparse_rate_sixth (by positivity) (by positivity) hn',
    sparse_rate_third (by positivity) (Real.rpow_pos_of_pos hn' _)] at h
  refine h.trans ?_
  have hC := rectCLTConstPoly_nonneg b q
  have hC' : 0 ≤ simpleConvexConstPoly a b d q := by
    have hd := nonneg_of_le_rpow hp hn hm0 hmd
    unfold simpleConvexConstPoly
    have : 0 ≤ ((d + 3) ^ 7) ^ (1 / 6 : ℝ) := by positivity
    positivity
  have hD1 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by positivity
  have hss : (s : ℝ) ≤ (s : ℝ) ^ 2 := le_self_pow₀ hs1 (by norm_num)
  calc simpleConvexConstPoly a b d q * ((s : ℝ) * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (s : ℝ) ^ 2 * (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ))
      ≤ simpleConvexConstPoly a b d q * ((s : ℝ) ^ 2 * (B ^ 2 * Real.log (p * n) ^ 7 / n)
          ^ (1 / 6 : ℝ)
        + (s : ℝ) ^ 2 * (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hC'
    _ = _ := by ring

end SparsePolytope

/-! ### Multiplier bootstrap for sparse polytopes ([CCK17], §4.1) -/

section Bootstrap


variable {m p : ℕ}

/-- `|(v D vᵀ)ₖₗ| ≤ s² Δ` when every row of `v` has at most `s` nonzero entries of modulus `≤ 1`
and `|Dⱼⱼ'| ≤ Δ` ([CCK17], proof of Proposition 4.1, p. 2343, where condition (S)
controls `Δₙ(𝒜)` by `Δ_{n,r}`; here `‖vₖ‖₁ ≤ s` gives the factor `s²`). -/
lemma abs_mul_mul_transpose_le (v : Matrix (Fin m) (Fin p) ℝ) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (D : Matrix (Fin p) (Fin p) ℝ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hD : ∀ j j', |D j j'| ≤ Δ)
    (k l : Fin m) : |(v * D * v.transpose) k l| ≤ (s : ℝ) ^ 2 * Δ := by
  have hrow : ∀ j', |(v * D) k j'| ≤ s * Δ := fun j' => by
    have e : (v * D) k j' = (v *ᵥ fun j => D j j') k := by
      rw [Matrix.mul_apply, mulVec_apply_eq]
    rw [e]
    refine (abs_mulVec_le_sum v (hv1 k) _).trans ?_
    calc ∑ j ∈ rowSupp v k, |D j j'| ≤ ∑ _j ∈ rowSupp v k, Δ := Finset.sum_le_sum fun j _ => hD j j'
      _ = (rowSupp v k).card * Δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ s * Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsupp k) hΔ0
  have e : (v * D * v.transpose) k l = (v *ᵥ fun j' => (v * D) k j') l := by
    rw [Matrix.mul_apply, mulVec_apply_eq]
    exact Finset.sum_congr rfl fun j' _ => by rw [Matrix.transpose_apply, mul_comm]
  rw [e]
  refine (abs_mulVec_le_sum v (hv1 l) _).trans ?_
  calc ∑ j' ∈ rowSupp v l, |(v * D) k j'| ≤ ∑ _j' ∈ rowSupp v l, (s * Δ) :=
        Finset.sum_le_sum fun j' _ => hrow j'
    _ = (rowSupp v l).card * (s * Δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ s * (s * Δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hsupp l) (by positivity)
    _ = (s : ℝ) ^ 2 * Δ := by ring

/-- **[CCK17], Theorem 4.1, p. 2318, for polytope sandwiches** (deterministic in the data).
Let `x₁, …, xₙ ∈ ℝᵖ` be data with empirical covariance `Σ̂`, `B ∈ ℝ^{p×κ}`, and let `A` satisfy
`{v w ≤ c} ⊆ A ⊆ {v w ≤ c + ε}` (`ε ≥ 0`) for `v ∈ ℝ^{m×p}` with `log(2m) ≥ 1`. Assume
`∑ₗ (vB)ₖₗ² ≥ b > 0` (condition (M.1') for the Gaussian target `Bη`) and that the covariance
error on the facets is at most `Δ`: `|vₖᵀ(Σ̂ − BBᵀ)vₗ| ≤ Δ` for all `k, l` ([CCK17]'s
`Δₙ(𝒜) ≤ Δ̄ₙ` for the single set `A`). Then
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ compRate b Δ (log 2m) + (ε/√b)(√(2 log m) + 2)`, with
`compRate b Δ ℓ ≍ Δ^{1/3} ℓ^{2/3}` ([CCK17]: `C (Δ̄ₙ^{1/3} log^{2/3}(pn) + n⁻¹ log^{1/2}(pn))`).
No sparsity is assumed. -/
theorem multStat_polySet_sub_le_of_cov {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ) (v : Matrix (Fin m) (Fin p) ℝ)
    {b : ℝ} (hb : 0 < b) (hvar : ∀ k, b ≤ ∑ l, (v * B) k l ^ 2) {Δ : ℝ}
    (hcov : ∀ k l, |(v * (Matrix.of (empCov x) - B * B.transpose) * v.transpose) k l| ≤ Δ)
    (hlog : 1 ≤ Real.log (2 * m))
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + ε)) :
    |(gaussPi (Fin n)).real {e | multStat x e ∈ A} - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
      ≤ compRate b Δ (Real.log (2 * m)) + ε / √b * (√(2 * Real.log m) + 2) := by
  have : NeZero m := ⟨by rintro rfl; simp at hlog; linarith⟩
  set M := multiplierMatrix (centeredData x)
  have hMM : M * M.transpose = Matrix.of (empCov x) := by
    ext j k
    rw [← empCov_eq_mul_transpose]
    rfl
  have hcov' : ∀ k l, |((v * M) * (v * M).transpose) k l - ((v * B) * (v * B).transpose) k l|
      ≤ Δ := fun k l => by
    have e : ((v * M) * (v * M).transpose) k l - ((v * B) * (v * B).transpose) k l
        = (v * (M * M.transpose - B * B.transpose) * v.transpose) k l := by
      simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.sub_apply]
    rw [e, hMM]
    exact hcov k l
  refine abs_sub_le_of_polySet_sandwich (P := gaussPi (Fin n)) (Q := gaussPi κ)
    (S := fun e => multStat x e) (T := fun y => B *ᵥ y) v hlow hup (fun a c' => ?_) ?_
  · simp only [multStat_eq_mulVec, Matrix.mulVec_mulVec]
    exact abs_gaussian_twoSided_sub_le (v * M) (v * B) hb hvar hcov' hlog a c'
  · simp only [Matrix.mulVec_mulVec]
    have hG : HasGaussianLaw (fun y : κ → ℝ => (v * B) *ᵥ y) (gaussPi κ) :=
      ⟨(continuous_mulVec (v * B)).measurable.aemeasurable, isGaussian_map_mulVec (v * B)⟩
    exact Nazarov.hasGaussianLaw_rect_sub_le hG hb
      (fun k => by rw [variance_mulVec_apply]; exact hvar k) c hε

/-- **`multStat_polySet_sub_le_of_cov` for any number `m ≥ 1` of facets** (for example a
half-space, `m = 1`): the facets are repeated cyclically to `m + 3` (`padIdx`), which leaves the
polytope, (M.1') and the facet covariance errors unchanged, and the bound holds with
`log(2(m + 3))` and `log(m + 3)` in place of `log 2m` and `log m`. -/
theorem multStat_polySet_sub_le_of_cov_pad {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ) (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) {b : ℝ} (hb : 0 < b) (hvar : ∀ k, b ≤ ∑ l, (v * B) k l ^ 2) {Δ : ℝ}
    (hcov : ∀ k l, |(v * (Matrix.of (empCov x) - B * B.transpose) * v.transpose) k l| ≤ Δ)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + ε)) :
    |(gaussPi (Fin n)).real {e | multStat x e ∈ A} - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
      ≤ compRate b Δ (Real.log (2 * ((m + 3 : ℕ) : ℝ)))
        + ε / √b * (√(2 * Real.log ((m + 3 : ℕ) : ℝ)) + 2) := by
  have hσ := padIdx_surjective hm0
  set v' : Matrix (Fin (m + 3)) (Fin p) ℝ := v.submatrix (padIdx hm0) id
  have hlow' : polySet v' (c ∘ padIdx hm0) ⊆ A := by
    rw [polySet_submatrix v hσ]; exact hlow
  have hup' : A ⊆ polySet v' (fun k => (c ∘ padIdx hm0) k + ε) := by
    rw [show (fun k => (c ∘ padIdx hm0) k + ε) = (fun k => c k + ε) ∘ padIdx hm0 from rfl,
      polySet_submatrix v hσ]
    exact hup
  have hlog : 1 ≤ Real.log (2 * ((m + 3 : ℕ) : ℝ)) :=
    (one_le_log_pad m).trans (Real.log_le_log (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) (m + 3)]))
  exact multStat_polySet_sub_le_of_cov x B v' hb (fun k => hvar (padIdx hm0 k))
    (fun k l => hcov (padIdx hm0 k) (padIdx hm0 l)) hlog hε hlow' hup'

/-- **Theorem 4.1 for sparse facets.** Under condition (S) of [CCK17], p. 2319 (here: every
row of `v` has at most `s` nonzero entries of modulus `≤ 1`), the facet covariance error is at
most `s²Δ` whenever `max_{j,j'} |Σ̂ⱼⱼ' − (BBᵀ)ⱼⱼ'| ≤ Δ` (`abs_mul_mul_transpose_le`), so
`multStat_polySet_sub_le_of_cov` gives
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ compRate b (s²Δ) (log 2m) + (ε/√b)(√(2 log m) + 2)`. -/
theorem multStat_polySet_sub_le [NeZero p] {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ) (v : Matrix (Fin m) (Fin p) ℝ) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    {b : ℝ} (hb : 0 < b) (hvar : ∀ k, b ≤ ∑ l, (v * B) k l ^ 2) {Δ : ℝ}
    (hΔ : ∀ j k, |empCov x j k - (B * B.transpose) j k| ≤ Δ) (hlog : 1 ≤ Real.log (2 * m))
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + ε)) :
    |(gaussPi (Fin n)).real {e | multStat x e ∈ A} - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
      ≤ compRate b ((s : ℝ) ^ 2 * Δ) (Real.log (2 * m)) + ε / √b * (√(2 * Real.log m) + 2) :=
  multStat_polySet_sub_le_of_cov x B v hb hvar
    (fun k l => abs_mul_mul_transpose_le v hsupp hv1 _ ((abs_nonneg _).trans (hΔ 0 0))
      (fun j j' => by rw [Matrix.sub_apply, Matrix.of_apply]; exact hΔ j j') k l) hlog hε hlow hup

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [IsProbabilityMeasure P] in
/-- On the covariance event `max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| ≤ Δ`, every polytope sandwich with sparse
facets (any `m ≥ 1`) satisfies the padded bound of `multStat_polySet_sub_le_of_cov_pad` with
facet covariance error `s²Δ`. -/
lemma multStat_polySet_sub_le_sparse_pad [NeZero p] {X : Fin n → Ω → Fin p → ℝ}
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k) {Δ : ℝ}
    {ω : Ω} (hω : ∀ j k, |empCov (fun i => X i ω) j k - popCov P X j k| ≤ Δ)
    (v : Matrix (Fin m) (Fin p) ℝ) {s : ℕ} (hsupp : ∀ k, (rowSupp v k).card ≤ s)
    (hv1 : ∀ k j, |v k j| ≤ 1) {b : ℝ} (hb : 0 < b) (hvar : ∀ k, b ≤ ∑ l, (v * B) k l ^ 2)
    (hm0 : 0 < m) {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + ε)) :
    |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
        - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
      ≤ compRate b ((s : ℝ) ^ 2 * Δ) (Real.log (2 * ((m + 3 : ℕ) : ℝ)))
        + ε / √b * (√(2 * Real.log ((m + 3 : ℕ) : ℝ)) + 2) :=
  multStat_polySet_sub_le_of_cov_pad _ B v hm0 hb hvar
    (fun k l => abs_mul_mul_transpose_le v hsupp hv1 _ ((abs_nonneg _).trans (hω 0 0))
      (fun j j' => by rw [Matrix.sub_apply, Matrix.of_apply, hB]; exact hω j j') k l)
    hε hlow hup

/-- **[CCK17], Proposition 4.1, p. 2319, case (E.1), explicit form, uniformly over sparse
polytope approximations.** Let `X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ` with
(E.1) `E e^{|Xᵢⱼ|/Bₙ} ≤ 2` and the `k = 2` part of (M.2), `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²`, and let `B`
satisfy `BBᵀ = Σ = n⁻¹ ∑ᵢ E XᵢXᵢᵀ`. For `0 < α ≤ 1` there is a measurable event `G` with
`P(G) ≥ 1 − α` (not depending on `A`) on which, for every `m ≥ 1`, every `v ∈ ℝ^{m×p}` whose rows
have at most `s` nonzero entries of modulus `≤ 1` (condition (S)) with `∑ₗ (vB)ₖₗ² ≥ b > 0`
((M.1')), and every `A` with `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + ε}`,
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)|
  ≤ compRate b (s² Δₙ(α)) (log 2(m + 3)) + (ε/√b)(√(2 log(m + 3)) + 2)`,
`Δₙ(α) = covDevLevelExp n p Bₙ α` (`m + 3`: the padding of `multStat_polySet_sub_le_of_cov_pad`,
so that half-spaces `m = 1` are covered). -/
theorem multiplierBootstrap_polySet_of_expMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn : ℝ} (hBn : 0 < Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (m : ℕ)
      (v : Matrix (Fin m) (Fin p) ℝ) (s : ℕ), (∀ k, (rowSupp v k).card ≤ s) →
      (∀ k j, |v k j| ≤ 1) → ∀ b : ℝ, 0 < b → (∀ k, b ≤ ∑ l, (v * B) k l ^ 2) →
      0 < m → ∀ (A : Set (Fin p → ℝ)) (c : Fin m → ℝ) (ε : ℝ), 0 ≤ ε →
      polySet v c ⊆ A → A ⊆ polySet v (fun k => c k + ε) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ compRate b ((s : ℝ) ^ 2 * covDevLevelExp n p Bn α) (Real.log (2 * ((m + 3 : ℕ) : ℝ)))
          + ε / √b * (√(2 * Real.log ((m + 3 : ℕ) : ℝ)) + 2) :=
  ⟨_, measurableSet_empCov_dev_le hX _,
    one_sub_le_measureReal_empCov_dev_of_expMoment hn hX hind h0 hBn hE1i hE1 hM22 hα hα1,
    fun _ hω _ v _ hsupp hv1 _ hb hvar hm0 _ _ _ hε hlow hup =>
      multStat_polySet_sub_le_sparse_pad B hB hω v hsupp hv1 hb hvar hm0 hε hlow hup⟩

/-- **[CCK17], Proposition 4.1, p. 2319, case (E.2), explicit form, uniformly over sparse
polytope approximations.** As `multiplierBootstrap_polySet_of_expMoment`, under (E.2)
`E (maxⱼ |Xᵢⱼ|/Bₙ)^q ≤ 2` with `q ≥ 2` ([CCK17]: `q > 0`) and the `k = 2` part of (M.2) in
lower-integral form, with `Δₙ(α) = covDevLevelPoly n p Bₙ q α`. -/
theorem multiplierBootstrap_polySet_of_polyMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn q : ℝ} (hBn : 0 < Bn) (hq : 2 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (m : ℕ)
      (v : Matrix (Fin m) (Fin p) ℝ) (s : ℕ), (∀ k, (rowSupp v k).card ≤ s) →
      (∀ k j, |v k j| ≤ 1) → ∀ b : ℝ, 0 < b → (∀ k, b ≤ ∑ l, (v * B) k l ^ 2) →
      0 < m → ∀ (A : Set (Fin p → ℝ)) (c : Fin m → ℝ) (ε : ℝ), 0 ≤ ε →
      polySet v c ⊆ A → A ⊆ polySet v (fun k => c k + ε) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ compRate b ((s : ℝ) ^ 2 * covDevLevelPoly n p Bn q α)
            (Real.log (2 * ((m + 3 : ℕ) : ℝ)))
          + ε / √b * (√(2 * Real.log ((m + 3 : ℕ) : ℝ)) + 2) :=
  ⟨_, measurableSet_empCov_dev_le hX _,
    one_sub_le_measureReal_empCov_dev_of_polyMoment hn hX hind h0 hBn hq hE2i hE2 hM22 hα hα1,
    fun _ hω _ v _ hsupp hv1 _ hb hvar hm0 _ _ _ hε hlow hup =>
      multStat_polySet_sub_le_sparse_pad B hB hω v hsupp hv1 hb hvar hm0 hε hlow hup⟩

end Bootstrap

/-! ### Non-vacuity -/

section Example

lemma linData_one {n p : ℕ} {Ω : Type*} (X : Fin n → Ω → Fin p → ℝ) :
    linData (1 : Matrix (Fin p) (Fin p) ℝ) X = X := by
  funext i ω
  simp [linData]

lemma rowSupp_one_card_le {p : ℕ} (k : Fin p) :
    (rowSupp (1 : Matrix (Fin p) (Fin p) ℝ) k).card ≤ 1 := by
  have : rowSupp (1 : Matrix (Fin p) (Fin p) ℝ) k ⊆ {k} := fun j hj => by
    simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_singleton]
    by_contra h
    exact hj (Matrix.one_apply_ne' h)
  simpa using Finset.card_le_card this

lemma abs_one_apply_le {p : ℕ} (k j : Fin p) : |(1 : Matrix (Fin p) (Fin p) ℝ) k j| ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

/-- The identity facet matrix has `m = p ≤ (pn)¹` facets (`n ≥ 1`). -/
lemma radGaussCopy_le_rpow_one (n p : ℕ) (hn : 0 < n) :
    ((p : ℕ) : ℝ) ≤ ((p : ℝ) * n) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

/-- The Rademacher/Gaussian design of `HighDimCLTRateApplications.radGaussCopy_hypotheses`
satisfies, besides those hypotheses, square integrability, (M.2) (`k = 1`) with `B = 2` and
(E.1) with `B = 2`. -/
lemma radGaussCopy_extra (n p : ℕ) :
    (∀ i j, MemLp (fun ω => radGaussCopyVec n p 0 i ω j) 2 (radGaussCopyMeasure n p)) ∧
    (∀ i j, Integrable (fun ω => rexp (|radGaussCopyVec n p 0 i ω j| / 2))
      (radGaussCopyMeasure n p)) ∧
    (∀ i j, ∫ ω, rexp (|radGaussCopyVec n p 0 i ω j| / 2) ∂radGaussCopyMeasure n p ≤ 2) := by
  have hX := fun i => (measurePreserving_radGaussCopyVec n p 0 i).measurable
  have hb : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbd : ∀ i j, ∀ᵐ ω ∂radGaussCopyMeasure n p,
      ‖rexp (|radGaussCopyVec n p 0 i ω j| / 2)‖ ≤ rexp (1 / 2) := fun i j => by
    filter_upwards [hb i] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := norm_le_pi_norm (radGaussCopyVec n p 0 i ω) j
    rw [Real.norm_eq_abs] at this
    linarith
  have hE1i : ∀ i j, Integrable (fun ω => rexp (|radGaussCopyVec n p 0 i ω j| / 2))
      (radGaussCopyMeasure n p) := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i j)
  refine ⟨fun i j => ?_, hE1i, fun i j => ?_⟩
  · refine MemLp.of_bound ((measurable_pi_apply j).comp (hX i)).aestronglyMeasurable 1 ?_
    filter_upwards [hb i] with ω hω
    exact (norm_le_pi_norm (radGaussCopyVec n p 0 i ω) j).trans hω
  · have h := norm_integral_le_of_norm_le_const (hbd i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans exp_half_le_two)

/-- **Non-vacuity of `simpleConvex_sub_le_of_expMoment`.** Rademacher `Xᵢ` against standard Gaussian
`Yᵢ`, `Wᵢ` (all `3n` vectors independent), with the identity matrix as `v` (`m = p ≤ (pn)¹`,
`d = 1`): for `n ≥ 1`, `log p ≥ 1`, `a ≥ 0` and every `A` with
`{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`, the bound `C(a, 1, 1) (4 log⁷(pn)/n)^{1/6}` holds. -/
theorem radGaussCopy_simpleConvex_of_expMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p)
    {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexConstExp a 1 1 * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hX2, hE1i, hE1⟩ := radGaussCopy_extra n p
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmd := radGaussCopy_le_rpow_one n p hn
  rw [← linData_one (radGaussCopyVec n p 0)] at hM1 hL hE1i hE1
  exact simpleConvex_sub_le_of_expMoment ha 1 hp0 hmd hp hX hY hW hind hG hlawW hX2 hX1 hY1
    hYY one_pos hM1 (by norm_num) (fun k => (hL k).trans (by norm_num)) hE1i hE1 hlow hup

/-- **Non-vacuity of `sparsePolytope_sub_le_of_expMoment`.** The design of
`radGaussCopy_simpleConvex_of_expMoment`, with the identity matrix as a `1`-sparse facet matrix
(`s = 1`, `d = 1`). -/
theorem radGaussCopy_sparsePolytope_of_expMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexConstExp a 1 1 * (1 : ℕ) *
        (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmd := radGaussCopy_le_rpow_one n p hn
  rw [← linData_one (radGaussCopyVec n p 0)] at hM1
  exact sparsePolytope_sub_le_of_expMoment ha 1 hp0 hmd hp rowSupp_one_card_le
    abs_one_apply_le hX hY hW hind hG hlawW hX1 hY1 hYY one_pos hM1 (by norm_num)
    (fun k => (hL k).trans (by norm_num)) hE1i hE1 hlow hup

/-- The Rademacher design satisfies (E.2) with `B = 2`, `q = 3` (`‖Xᵢ‖ ≤ 1` a.s.). -/
lemma radGaussCopy_polyMoment_three (n p : ℕ) :
    (∀ i, Integrable (fun ω => (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (3 : ℝ))
      (radGaussCopyMeasure n p)) ∧
    (∀ i, ∫ ω, (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (3 : ℝ) ∂radGaussCopyMeasure n p ≤ 2) := by
  have hX := fun i => (measurePreserving_radGaussCopyVec n p 0 i).measurable
  have hb : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbd : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p,
      ‖(‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (3 : ℝ)‖ ≤ 1 := fun i => by
    filter_upwards [hb i] with ω hω
    have h0 : 0 ≤ ‖radGaussCopyVec n p 0 i ω‖ / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 (by linarith) (by norm_num)
  refine ⟨fun i => Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i), fun i => ?_⟩
  have h := norm_integral_le_of_norm_le_const (hbd i)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (by norm_num))

/-- **Non-vacuity of `simpleConvex_sub_le_of_polyMoment`.** The design of
`radGaussCopy_simpleConvex_of_expMoment` with (E.2'), `B = 2`, `q = 3`: for `n ≥ 1`, `log p ≥ 1`,
`a ≥ 0` and every `A` with `{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`, the bound
`C(a, 1, 1, 3) (D_n^{(1)} + D_{n,3}^{(2)})` holds. -/
theorem radGaussCopy_simpleConvex_of_polyMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p)
    {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexConstPoly a 1 1 3 * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (3 : ℝ))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hX2, -, -⟩ := radGaussCopy_extra n p
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_three n p
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmd := radGaussCopy_le_rpow_one n p hn
  rw [← linData_one (radGaussCopyVec n p 0)] at hM1 hL hE2i hE2
  exact simpleConvex_sub_le_of_polyMoment ha 1 hp0 hmd hp hX hY hW hind hG hlawW hX2 hX1 hY1 hYY
      one_pos
    hM1 (by norm_num) (fun k => (hL k).trans (by norm_num)) le_rfl hE2i hE2 hlow hup

/-- **Non-vacuity of `sparsePolytope_sub_le_of_polyMoment`.** The design of
`radGaussCopy_simpleConvex_of_polyMoment`, with the identity matrix as a `1`-sparse facet matrix
(`s = 1`, `d = 1`). -/
theorem radGaussCopy_sparsePolytope_of_polyMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexConstPoly a 1 1 3 * ((1 : ℕ) : ℝ) ^ 2
        * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (3 : ℝ))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_three n p
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmd := radGaussCopy_le_rpow_one n p hn
  rw [← linData_one (radGaussCopyVec n p 0)] at hM1
  exact sparsePolytope_sub_le_of_polyMoment ha 1 hp0 hmd hp rowSupp_one_card_le
    abs_one_apply_le hX hY hW hind hG hlawW hX1 hY1 hYY one_pos hM1 (by norm_num)
    (fun k => (hL k).trans (by norm_num)) le_rfl hE2i hE2 hlow hup

/-- **Non-vacuity of `multiplierBootstrap_polySet_of_expMoment`.** Rademacher data (`Σ = B = I`,
`b = 1`, `Bₙ = 2`) with the identity as a `1`-sparse facet matrix: for `n ≥ 1`, `log p ≥ 1` and
`0 < α ≤ 1`, on a measurable event of probability at least `1 − α`, for every `A` with
`{w ≤ c} ⊆ A ⊆ {w ≤ c + ε}`, `|P_e(S^{eX} ∈ A) − P(η ∈ A)|
  ≤ compRate 1 Δₙ(α) (log 2(p + 3)) + ε (√(2 log(p + 3)) + 2)`. -/
theorem radGaussCopy_multiplierBootstrap_polySet_of_expMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ) (ε : ℝ), 0 ≤ ε →
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + ε) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈ A}|
        ≤ compRate 1 (((1 : ℕ) : ℝ) ^ 2 * covDevLevelExp n p 2 α)
            (Real.log (2 * ((p + 3 : ℕ) : ℝ)))
          + ε / √1 * (√(2 * Real.log ((p + 3 : ℕ) : ℝ)) + 2) := by
  obtain ⟨hX, hind, hX1, hB, -, hbd, -, hM22⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  set P := radGaussCopyMeasure n p
  set X := radGaussCopyVec n p 0
  have hexp : ∀ i j, ∀ᵐ ω ∂P, ‖rexp (|X i ω j| / 2)‖ ≤ rexp (1 / 2) := fun i j => by
    filter_upwards [hbd i] with ω hω
    have := (norm_le_pi_norm (X i ω) j).trans hω
    rw [Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / 2)) P := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hexp i j)
  have hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / 2) ∂P ≤ 2 := fun i j => by
    have h := norm_integral_le_of_norm_le_const (hexp i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans exp_half_le_two)
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_polySet_of_expMoment hn hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (0 : ℝ) < 2) hE1i hE1 hM22 hα hα1
  have hvar : ∀ k : Fin p, (1 : ℝ)
      ≤ ∑ l, ((1 : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ)) k l ^ 2 :=
    fun k => by simp [Matrix.one_apply]
  exact ⟨G, hGm, hPG, fun ω hω A c ε hε hlow hup =>
    hG ω hω p 1 1 rowSupp_one_card_le abs_one_apply_le 1 one_pos hvar
      (Nat.pos_of_ne_zero (NeZero.ne p)) A c ε hε hlow hup⟩

/-- **Non-vacuity of `multiplierBootstrap_polySet_of_polyMoment`.** Rademacher data with `Bₙ = 2`,
`q = 4`, the identity as a `1`-sparse facet matrix: for `n ≥ 1` and `0 < α ≤ 1`, on a
measurable event of probability at least `1 − α`, for every `A` with
`{w ≤ c} ⊆ A ⊆ {w ≤ c + ε}`, `|P_e(S^{eX} ∈ A) − P(η ∈ A)|
  ≤ compRate 1 Δₙ(α) (log 2(p + 3)) + ε (√(2 log(p + 3)) + 2)`. -/
theorem radGaussCopy_multiplierBootstrap_polySet_of_polyMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ) (ε : ℝ), 0 ≤ ε →
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + ε) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈ A}|
        ≤ compRate 1 (((1 : ℕ) : ℝ) ^ 2 * covDevLevelPoly n p 2 4 α)
            (Real.log (2 * ((p + 3 : ℕ) : ℝ)))
          + ε / √1 * (√(2 * Real.log ((p + 3 : ℕ) : ℝ)) + 2) := by
  obtain ⟨hX, hind, hX1, hB, -, -, hi4, hM22⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_four n p
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_polySet_of_polyMoment hn hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
    hE2i hE2 (lintegral_fourth_le_of_integral hi4 hM22) hα hα1
  have hvar : ∀ k : Fin p, (1 : ℝ)
      ≤ ∑ l, ((1 : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ)) k l ^ 2 :=
    fun k => by simp [Matrix.one_apply]
  exact ⟨G, hGm, hPG, fun ω hω A c ε hε hlow hup =>
    hG ω hω p 1 1 rowSupp_one_card_le abs_one_apply_le 1 one_pos hvar
      (Nat.pos_of_ne_zero (NeZero.ne p)) A c ε hε hlow hup⟩

end Example

end HighDimCLTConvex
end EmpiricalProcess
