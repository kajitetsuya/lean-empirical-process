/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.SparseThin
import EmpiricalProcess.GaussianApproximation.CLTRectanglesTruncated

/-!
# Section 3 of [CCK17] under (E.2) for every `q ≥ 2`, and further almost-sure forms of Remark 4.2

Continuation of `EmpiricalProcess.GaussianApproximation.CLTConvex` (Propositions 3.1 and 3.2, Step
1), `EmpiricalProcess.GaussianApproximation.SparseThin` (Step 2 of the proof of Proposition 3.2) and
`EmpiricalProcess.GaussianApproximation.BootstrapAlmostSure` (Remark 4.2). Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: (M.1), (M.2), (E.1), (E.2), (9) and
Proposition 2.1, p. 2314 (`b, q > 0`, `Bₙ ≥ 1`); §3.1: condition (C), `A^{si}(a, d)`, (M.1'),
(M.2'), (E.1'), (E.2'), p. 2315; Proposition 3.1, (10)–(11), p. 2316; Proposition 3.2,
(12)–(13), p. 2317; Remark 4.1, condition (S), `D_n^{(1)}(α)`, `D_{n,q}^{(2)}(α)`,
Proposition 4.1, Remark 4.2, p. 2319 (continued p. 2320); Corollaries 4.1 and 4.2, p. 2320;
Proposition 4.2, p. 2321; Proposition 4.3, p. 2322; proof of Proposition 2.1, case (E.2),
p. 2334 (the step `E[|Z|³ 1{|Z| > t}] ≤ t^{3-q} E|Z|^q`); proof of Proposition 3.1,
pp. 2334–2335 ("application of Proposition 2.1 to `X̃₁, …, X̃ₙ`"); proof of Proposition 3.2,
Step 1, pp. 2336–2337, Step 2, pp. 2337–2338.

## The (E.2) range in §3

[CCK17] state Propositions 3.1 and 3.2 under (E.2') / (E.2) for every `q > 0`. Their proofs
reduce to Proposition 2.1 for the facet projections `X̃ᵢ = v Xᵢ`, and the proof of Proposition
2.1 under (E.2) uses `E[|Z|³ 1{|Z| > t}] ≤ t^{3-q} E|Z|^q` (p. 2334), valid only for `q ≥ 3`.
The library's earlier §3 results (`HighDimCLTConvex.simpleConvex_sub_le_of_polyMoment`,
`sparsePolytope_sub_le_of_polyMoment`, `HighDimSparseThin.sparsePolytope_thin_sub_le_of_polyMoment`,
`sparseConvex_noBall_sub_le_of_polyMoment`) therefore assume `q ≥ 3`. Proposition 2.1 under (E.2)
for every `q ≥ 2` is proved in `EmpiricalProcess.GaussianApproximation.CLTRectanglesTruncated`
(`abs_rect_sub_le_of_polyMoment_of_two_le`, a truncation argument). Here [CCK17]'s reduction is
rerun with that result, which gives the §3 statements for every `q ≥ 2`, and, with [CCK17]'s
`Bₙ ≥ 1`, for every `q > 0` (for `q < 2` the bounds are trivial because `D_{n,q}^{(2)} ≥ 1`).
No step of [CCK17]'s §3 reduction itself needs `q ≥ 3`.

## Main results

1. **Transfer and anti-concentration without the copy `W`** (`linData_hypotheses_of_iIndepFun`,
   `polySet_enlarge_sub_le_of_iIndepFun`): only independence within `(Xᵢ)` and within `(Yᵢ)`.
2. **Proposition 3.1, (11), explicit form** (`abs_polySet_sandwich_sub_le_of_polyMoment_of_two_le`):
   for `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + ε}` (`log m ≥ 1`) and `q ≥ 2`,
   `|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(b) ((B² log⁷(mn)/n)^{1/6} + (B² log³(mn)/n^{1-2/q})^{1/3})
     + (ε/√b)(√(2 log m) + 2)`, `C = rectCLTTruncConst b`.
3. **Proposition 3.1, (11), paper form** (`simpleConvex_sub_le_of_polyMoment_of_two_le`, and
   `simpleConvex_sub_le_of_polyMoment_of_pos` for every `q > 0`): under condition (C),
   `|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(a, b, d) (D_n^{(1)} + D_{n,q}^{(2)})`,
   `C = simpleConvexTruncConst a b d` (no dependence on `q`).
4. **Proposition 3.2, (13), Step 1** (`sparsePolytope_sub_le_of_polyMoment_of_two_le`, `_of_pos`):
   sets with an `s`-sparse polytope approximation, bound
   `C(a, b, d) s² (D_n^{(1)} + D_{n,q}^{(2)})`.
5. **Proposition 3.2, Step 2, both cases under (E.2)**
   (`sparsePolytope_thin_sub_le_of_polyMoment_of_two_le`,
   `sparseConvex_noBall_sub_le_of_polyMoment_of_two_le`).
6. **Remark 4.2, further almost-sure forms** ("similar conclusions also follow from other
   propositions and corollaries", p. 2320): Corollary 4.2
   (`multiplierBootstrap_rect_ae_of_expMoment`, `_ae_of_polyMoment`), Corollary 4.1
   (`multiplierBootstrap_logConcave_ae`), Proposition 4.2, first case
   (`multiplierBootstrap_noBall_ae_of_expMoment`, `_ae_of_polyMoment`), and Proposition 4.3 under
   (E.2) (`empBootstrap_rect_ae_of_polyMoment`), each by the first Borel–Cantelli lemma
   (`HighDimFacetBootstrap.ae_eventually_of_summable`).
7. **Non-vacuity** with `q = 5/2` (`radGaussCopy_simpleConvex_of_polyMoment_of_two_le`,
   `radGaussCopy_sparsePolytope_of_polyMoment_of_two_le`,
   `radGaussCopy_sparseConvex_noBall_of_polyMoment_of_two_le`) and for the almost-sure forms
   (`radSeq_multiplierBootstrap_rect_ae_of_expMoment`,
   `radSeq_multiplierBootstrap_rect_ae_of_polyMoment`, `radSeq_empBootstrap_rect_ae_of_polyMoment`,
   `radSeq_multiplierBootstrap_logConcave_ae`, `radSeq_multiplierBootstrap_noBall_ae`): Rademacher
   designs (for the almost-sure forms, the first `n` vectors of one infinite Rademacher sequence).
   The `q = 5/2` examples are satisfiability checks of the hypotheses: bounded data satisfy (E.2)
   for every `q`. The almost-sure (E.2) examples use `q = 4`, for which `D_{n,4}^{(2)}(αₙ) → ∞`, so
   their bounds are eventually trivial; non-trivial `q = 8` versions are in
   `EmpiricalProcess.GaussianApproximation.SparseBootstrap`.

## Deviations and conventions (the library's own)

* **Hypotheses.** As in `HighDimCLT`, finiteness of the third moments in (M.2') /
  (M.2) is explicit (`E‖X̃ᵢ‖³ < ∞`, resp. `E‖Xᵢ‖³ < ∞` for sparse facets). This is not an extra
  assumption: (M.2') with `k = 1` makes each `E|X̃ᵢₖ|³` finite, hence `E‖X̃ᵢ‖³ < ∞` in finite
  dimension; it is stated only because a Bochner integral of a non-integrable function is `0`.
  Under it every design satisfies (E.2) with `q = 3` for some `Bₙ`, so the gain for `2 ≤ q < 3`
  is in the rate. Only the `k = 1` part of (M.2') / (M.2) is used; independence is required only
  within `(Xᵢ)` and within `(Yᵢ)` (no copy `W` and no independence between `X` and `Y`).
  Square integrability of the coordinates of `Xᵢ` is assumed in items 2–3 and derived in
  items 4–5. Facets, condition (C), sparsity and padding to dimension `m + 3` are as in
  `GaussianApproximation.CLTConvex`.
* **Constants** (`simpleConvexTruncConst`) are the library's own and depend only on
  `a, b, d` (and the factor `s²`); [CCK17] assert constants depending on `a, b, d, q` (and `s`).
* **Remark 4.2.** As in `HighDimFacetBootstrap`: no relation between the data for different `n`;
  hypotheses for all large `n`; summable levels `αₙ` (for Proposition 4.3, the level
  `αₙ = n⁻¹ (log n)⁻²` with `log(1/αₙ) ≤ 3 log(pₙn)`).

## Not formalized

* Propositions 3.2 ((12), (13)) and 4.2 ((14)) over all of `A^{sp}(s)`, with the case selection,
  the facet count, the conditional-law truncation and the Remark 4.2 almost-sure form of
  Proposition 4.2 under (E.1) (covering both cases of [CCK17]'s proof), are in
  `EmpiricalProcess.GaussianApproximation.SparseAssembly`. Proposition 4.2, (15) (case (E.2)), over
  all of `A^{sp}(s)`, and its almost-sure form, are in
  `EmpiricalProcess.GaussianApproximation.SparseBootstrap`.
* (E.2) with `0 < q < 2` and `Bₙ < 1` (outside [CCK17]'s standing assumption `Bₙ ≥ 1`).
* Almost-sure forms of the §3 results are not meaningful (they are deterministic bounds).
-/

namespace EmpiricalProcess
namespace HighDimCLTConvexTrunc

open MeasureTheory ProbabilityTheory Real Set Filter HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimCLTConvex HighDimSparseThin HighDimFacetBootstrap HighDimBootstrap
  HighDimBootstrapMaximal HighDimBootstrapConvex GaussianComparison
open scoped ENNReal NNReal Topology Matrix

/-! ### Transfer to `X̃ᵢ = v Xᵢ` without the Gaussian copy -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y : Fin n → Ω → Fin p → ℝ}

/-- **The hypotheses of `abs_rect_sub_le_of_polyMoment_of_two_le` pass to `X̃ᵢ = v Xᵢ`**
([CCK17], proof of Proposition 3.1, p. 2335): measurability, independence within `(X̃ᵢ)` and
within `(Ỹᵢ)`, Gaussianity, centring and equality of second moments. -/
theorem linData_hypotheses_of_iIndepFun (v : Matrix (Fin m) (Fin p) ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P) :
    (∀ i, Measurable (linData v X i)) ∧ (∀ i, Measurable (linData v Y i)) ∧
    iIndepFun (linData v X) P ∧ iIndepFun (linData v Y) P ∧
    (∀ i, HasGaussianLaw (linData v Y i) P) ∧
    (∀ i k, ∫ ω, linData v X i ω k ∂P = 0) ∧ (∀ i k, ∫ ω, linData v Y i ω k ∂P = 0) ∧
    (∀ i k l, ∫ ω, linData v Y i ω k * linData v Y i ω l ∂P
      = ∫ ω, linData v X i ω k * linData v X i ω l ∂P) := by
  have hmv := measurable_mulVec v
  have hmY : ∀ i j, MemLp (fun ω => Y i ω j) 2 P := fun i j =>
    ((hG i).map_fun (ContinuousLinearMap.proj j)).memLp_two
  refine ⟨fun i => hmv.comp (hX i), fun i => hmv.comp (hY i),
    hindX.comp (fun _ x => v *ᵥ x) (fun _ => hmv), hindY.comp (fun _ x => v *ᵥ x) (fun _ => hmv),
    fun i => (hG i).map_fun (LinearMap.toContinuousLinearMap (Matrix.mulVecLin v)),
    fun i k => ?_, fun i k => ?_, fun i k l => ?_⟩
  · simp only [linData]
    rw [integral_mulVec_apply v (fun j => (hX2 i j).integrable one_le_two)]
    simp [hX1]
  · simp only [linData]
    rw [integral_mulVec_apply v (fun j => (hmY i j).integrable one_le_two)]
    simp [hY1]
  · simp only [linData]
    rw [integral_mulVec_mul v (hmY i), integral_mulVec_mul v (hX2 i)]
    simp_rw [hYY]

/-- The anti-concentration step of the proof of [CCK17], Proposition 3.1, p. 2334 (Lemma A.1,
Nazarov's inequality, for `v S^Y`), from independence within `(Ỹᵢ)` only. -/
lemma polySet_enlarge_sub_le_of_iIndepFun (v : Matrix (Fin m) (Fin p) ℝ)
    (hindY : iIndepFun (linData v Y) P) (hG : ∀ i, HasGaussianLaw (linData v Y i) P)
    (hY1 : ∀ i k, ∫ ω, linData v Y i ω k ∂P = 0)
    (hYY : ∀ i k l, ∫ ω, linData v Y i ω k * linData v Y i ω l ∂P
      = ∫ ω, linData v X i ω k * linData v X i ω l ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    (c : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∀ k, (v *ᵥ normSum Y ω) k ≤ c k + ε} - P.real {ω | ∀ k, (v *ᵥ normSum Y ω) k ≤ c k}
      ≤ ε / √b * (√(2 * Real.log m) + 2) := by
  obtain ⟨hGS, hvar⟩ := hasGaussianLaw_normSum_and_variance_of_iIndepFun hindY hG hY1 hYY
  simp only [← normSum_linData]
  exact Nazarov.hasGaussianLaw_rect_sub_le hGS hb (fun k => by rw [hvar k]; exact hM1 k) c hε

end Transfer

/-! ### Proposition 3.1 of [CCK17] under (E.2'), `q ≥ 2` -/

section Prop31

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y : Fin n → Ω → Fin p → ℝ}

/-- **[CCK17], Proposition 3.1, (11), p. 2316, explicit form, for every `q ≥ 2`.** Let
`X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ` with square-integrable coordinates,
`Y₁, …, Yₙ` independent centered Gaussian vectors with `E YᵢYᵢᵀ = E XᵢXᵢᵀ`, `v ∈ ℝ^{m×p}`
(`log m ≥ 1`) and `X̃ᵢ = v Xᵢ`. Assume (M.1') `n⁻¹ ∑ᵢ E X̃ᵢₖ² ≥ b > 0`, (M.2'), `k = 1`,
`E‖X̃ᵢ‖³ < ∞` and `n⁻¹ ∑ᵢ E|X̃ᵢₖ|³ ≤ B`, `B > 0`, and (E.2') `E (‖X̃ᵢ‖/B)^q ≤ 2` with
`q ≥ 2`. If `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + ε}` (`ε ≥ 0`), then
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(b) ((B² log⁷(mn)/n)^{1/6} + (B² log³(mn)/n^{1-2/q})^{1/3})
  + (ε/√b)(√(2 log m) + 2)`, `C = rectCLTTruncConst b`.

The proof is [CCK17]'s (the polytope sandwich plus Lemma A.1), with Proposition 2.1 for `X̃ᵢ`
supplied by `HighDimCLT.abs_rect_sub_le_of_polyMoment_of_two_le`. -/
theorem abs_polySet_sandwich_sub_le_of_polyMoment_of_two_le (v : Matrix (Fin m) (Fin p) ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hX3 : ∀ i, Integrable (fun ω => ‖linData v X i ω‖ ^ 3) P)
    (hM2 : ∀ k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖linData v X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖linData v X i ω‖ / B) ^ q ∂P ≤ 2)
    (hm : 1 ≤ Real.log m) {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + ε)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ rectCLTTruncConst b * ((B ^ 2 * Real.log (m * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (m * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ))
        + ε / √b * (√(2 * Real.log m) + 2) := by
  have : NeZero m := ⟨by rintro rfl; simp at hm; linarith⟩
  obtain ⟨hX', hY', hindX', hindY', hG', hX1', hY1', hYY'⟩ :=
    linData_hypotheses_of_iIndepFun v hX hY hindX hindY hG hX2 hX1 hY1 hYY
  refine abs_sub_le_of_polySet_sandwich v hlow hup (fun a c' => ?_)
    (polySet_enlarge_sub_le_of_iIndepFun v hindY' hG' hY1' hYY' hb hM1 c hε)
  simp only [← normSum_linData]
  exact abs_rect_sub_le_of_polyMoment_of_two_le hX' hY' hindX' hindY' hG' hX1' hY1' hYY' hb hM1 hB
    hX3 hM2 hq hE2i hE2 hm a c'

/-- `rectCLTTruncConst b ≥ 1` for `b > 0`. -/
lemma one_le_rectCLTTruncConst {b : ℝ} (hb : 0 < b) : 1 ≤ rectCLTTruncConst b := by
  have := rectCLTTruncMainConst_nonneg hb
  have := inv_nonneg.2 (Real.rpow_pos_of_pos (rectCLTSmall_pos (b / 2)) (1 / 6 : ℝ)).le
  have : 0 ≤ 12 / b := by positivity
  unfold rectCLTTruncConst
  linarith

/-- The constant of [CCK17], Proposition 3.1, (11), for every `q ≥ 2` (the library's own;
depends only on `a`, `b`, `d`): `C(b) (d + 3)^{7/6} + (a/√b)(√(2(d + 2)) + 2)`,
`C = rectCLTTruncConst`. -/
noncomputable def simpleConvexTruncConst (a b d : ℝ) : ℝ :=
  rectCLTTruncConst b * ((d + 3) ^ 7) ^ (1 / 6 : ℝ) + a / √b * (√(2 * (d + 2)) + 2)

lemma one_le_simpleConvexTruncConst {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d) :
    1 ≤ simpleConvexTruncConst a b d := by
  have h1 := one_le_rectCLTTruncConst hb
  have h2 : 1 ≤ ((d + 3) ^ 7) ^ (1 / 6 : ℝ) :=
    Real.one_le_rpow (one_le_pow₀ (by linarith)) (by norm_num)
  have h3 : 0 ≤ a / √b * (√(2 * (d + 2)) + 2) := by positivity
  unfold simpleConvexTruncConst
  nlinarith

/-- **[CCK17], Proposition 3.1, (11), p. 2316 (simple convex sets, case (E.2')), for every
`q ≥ 2`.** Let `A` satisfy condition (C) of [CCK17], p. 2315: `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + a/n}`
for a polytope with `1 ≤ m ≤ (pn)^d` facets, and let (M.1'), (M.2') (`k = 1`, with
`E‖X̃ᵢ‖³ < ∞`) and (E.2') hold for `X̃ᵢ = v Xᵢ` with `Bₙ ≥ 1` and `q ≥ 2`; `log p ≥ 1`. Then
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(a, b, d) (D_n^{(1)} + D_{n,q}^{(2)})`,
`C = simpleConvexTruncConst a b d`. Setting as in
`abs_polySet_sandwich_sub_le_of_polyMoment_of_two_le` (independence within `(Xᵢ)` and within `(Yᵢ)`
only). -/
theorem simpleConvex_sub_le_of_polyMoment_of_two_le {a d : ℝ} (ha : 0 ≤ a)
    (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖linData v X i ω‖ ^ 3) P)
    (hM2 : ∀ k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖linData v X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖linData v X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexTruncConst a b d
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
  have h :=
      abs_polySet_sandwich_sub_le_of_polyMoment_of_two_le v' hX hY hindX hindY hG hX2 hX1 hY1 hYY hb
    (fun k => hM1 (padIdx hm0 k)) (by linarith) (fun i => by simp only [hnorm]; exact hX3 i)
    (fun k => hM2 (padIdx hm0 k)) hq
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
  have hC : 0 ≤ rectCLTTruncConst b := by linarith [one_le_rectCLTTruncConst hb]
  have hD1 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by positivity
  have hD2 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) := by
    have : (0 : ℝ) ≤ Real.log (p * n) := by linarith
    positivity
  have t3' := t3.trans (mul_le_mul_of_nonneg_right hK hD2)
  have hN : 0 ≤ a / √b * (√(2 * (d + 2)) + 2) := by positivity
  refine h.trans ?_
  calc _ ≤ rectCLTTruncConst b * (((d + 3) ^ 7) ^ (1 / 6 : ℝ)
          * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)))
        + a / √b * (√(2 * (d + 2)) + 2)
          * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC) (t2.trans ?_)
        · rw [mul_add]; exact add_le_add t1 t3'
        · exact mul_le_mul_of_nonneg_left (by linarith) hN
    _ = _ := by unfold simpleConvexTruncConst; ring

/-- `D_{n,q}^{(2)} ≥ 1` for `0 < q < 2`, `B ≥ 1`, `log(pn) ≥ 1`, `n ≥ 1`. -/
lemma one_le_rpow_third_of_lt_two {B q : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (hq2 : q < 2)
    (hn : 0 < n) (hΛ : 1 ≤ Real.log (p * n)) :
    1 ≤ (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnq : (n : ℝ) ^ (1 - 2 / q) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos hn1 ?_
    have : 1 < 2 / q := by rw [lt_div_iff₀ hq]; linarith
    linarith
  have hnq0 : 0 < (n : ℝ) ^ (1 - 2 / q) := Real.rpow_pos_of_pos (by linarith) _
  have harg : 1 ≤ B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q) := by
    rw [le_div_iff₀ hnq0, one_mul]
    have : 1 ≤ B ^ 2 * Real.log (p * n) ^ 3 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hB) (one_le_pow₀ hΛ)
    linarith
  exact Real.one_le_rpow harg (by norm_num)

/-- **[CCK17], Proposition 3.1, (11), in the paper's range `q > 0`.** As
`simpleConvex_sub_le_of_polyMoment_of_two_le` with `q > 0`; for `q < 2` the bound is trivial
(`D_{n,q}^{(2)} ≥ 1`, `C ≥ 1`). -/
theorem simpleConvex_sub_le_of_polyMoment_of_pos {a d : ℝ} (ha : 0 ≤ a)
    (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖linData v X i ω‖ ^ 3) P)
    (hM2 : ∀ k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |linData v X i ω k| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 0 < q) (hE2i : ∀ i, Integrable (fun ω => (‖linData v X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖linData v X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexTruncConst a b d
        * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  rcases le_or_gt 2 q with hq2 | hq2
  · exact simpleConvex_sub_le_of_polyMoment_of_two_le ha v hm0 hmd hp hX hY hindX hindY hG hX2 hX1
      hY1 hYY
      hb hM1 hB hX3 hM2 hq2 hE2i hE2 hlow hup
  have hn := pos_of_le_secondMoment_linData v hm0 hb hM1
  have hd := nonneg_of_le_rpow hp hn hm0 hmd
  have hp' : (0 : ℝ) < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact_mod_cast h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΛ : 1 ≤ Real.log (p * n) := hp.trans (Real.log_le_log hp' (by nlinarith))
  have hδ := one_le_rpow_third_of_lt_two hB hq hq2 hn hΛ
  have hD₁ : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  have hC := one_le_simpleConvexTruncConst ha hb hd
  calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
    _ ≤ 1 * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

end Prop31

/-! ### Proposition 3.2 of [CCK17] under (E.2), `q ≥ 2` -/

section Prop32

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y : Fin n → Ω → Fin p → ℝ}

omit [IsProbabilityMeasure P] in
/-- `E‖v Xᵢ‖³ ≤ s³ E‖Xᵢ‖³` for sparse facets: integrability passes to `X̃ᵢ = v Xᵢ`. -/
lemma integrable_linData_norm_pow_three (v : Matrix (Fin m) (Fin p) ℝ) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hX : ∀ i, Measurable (X i)) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P) (i : Fin n) :
    Integrable (fun ω => ‖linData v X i ω‖ ^ 3) P := by
  have hm : Measurable (linData v X i) := (measurable_mulVec v).comp (hX i)
  refine ((hX3 i).const_mul ((s : ℝ) ^ 3)).mono' (hm.norm.pow_const 3).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖linData v X i ω‖ ^ 3 ≤ ((s : ℝ) * ‖X i ω‖) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le v hsupp hv1 (X i ω)) 3
    _ = (s : ℝ) ^ 3 * ‖X i ω‖ ^ 3 := by ring

/-- **[CCK17], Proposition 3.2, (13), p. 2317, for sets with a sparse polytope approximation
(Step 1 of the proof, pp. 2336–2337, case (E.2)), for every `q ≥ 2`.** Let
`{v w ≤ c} ⊆ A ⊆ {v w ≤ c + a/n}` for a polytope with `1 ≤ m ≤ (pn)^d` facets whose normals have
at most `s` nonzero entries, each of modulus `≤ 1`. Assume (M.1') on the facets, (M.2)
(`k = 1`, with `E‖Xᵢ‖³ < ∞`) and (E.2) `E (‖Xᵢ‖/Bₙ)^q ≤ 2` for the coordinates of `Xᵢ`, with
`Bₙ ≥ 1`, `q ≥ 2`, `log p ≥ 1`; independence within `(Xᵢ)` and within `(Yᵢ)`. Then
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(a, b, d) s² (D_n^{(1)} + D_{n,q}^{(2)})`,
`C = simpleConvexTruncConst a b d`. As in [CCK17], (M.2) and (E.2) pass to `X̃ᵢ = v Xᵢ` with
`Bₙ` replaced by `s³Bₙ`. -/
theorem sparsePolytope_sub_le_of_polyMoment_of_two_le {a d : ℝ} (ha : 0 ≤ a)
    (v : Matrix (Fin m) (Fin p) ℝ) (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d)
    (hp : 1 ≤ Real.log p) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexTruncConst a b d * (s : ℝ) ^ 2
        * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  have := ne_zero_of_one_le_log hp
  have hn := pos_of_le_secondMoment_linData v hm0 hb hM1
  have hB0 : 0 < B := by linarith
  have hs := sparsity_pos_of_le_secondMoment_linData v hm0 hsupp hb hM1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P := fun i j =>
    memLp_two_coord_of_norm_pow_three (hX i) (hX3 i) j
  have hs3 : (s : ℝ) ≤ (s : ℝ) ^ 3 := le_self_pow₀ hs1 (by norm_num)
  have hB' : 1 ≤ (s : ℝ) ^ 3 * B := by nlinarith [one_le_pow₀ (n := 3) hs1]
  have hsB : (s : ℝ) * B ≤ (s : ℝ) ^ 3 * B := mul_le_mul_of_nonneg_right hs3 hB0.le
  have h :=
      simpleConvex_sub_le_of_polyMoment_of_two_le ha v hm0 hmd hp hX hY hindX hindY hG hX2 hX1 hY1
    hYY hb hM1 hB' (integrable_linData_norm_pow_three v hsupp hv1 hX hX3)
    (thirdMoment_linData_le_of_sparse v hsupp hv1 hX hX3 hB0.le hM2) hq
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
  have hC' : 0 ≤ simpleConvexTruncConst a b d := by
    linarith [one_le_simpleConvexTruncConst ha hb (nonneg_of_le_rpow hp hn hm0 hmd)]
  have hD1 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by positivity
  have hss : (s : ℝ) ≤ (s : ℝ) ^ 2 := le_self_pow₀ hs1 (by norm_num)
  calc simpleConvexTruncConst a b d * ((s : ℝ) * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (s : ℝ) ^ 2 * (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ))
      ≤ simpleConvexTruncConst a b d * ((s : ℝ) ^ 2 * (B ^ 2 * Real.log (p * n) ^ 7 / n)
          ^ (1 / 6 : ℝ)
        + (s : ℝ) ^ 2 * (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hC'
    _ = _ := by ring

/-- **[CCK17], Proposition 3.2, (13), Step 1, in the paper's range `q > 0`.** As
`sparsePolytope_sub_le_of_polyMoment_of_two_le` with `q > 0`; for `q < 2` the bound is trivial. -/
theorem sparsePolytope_sub_le_of_polyMoment_of_pos {a d : ℝ} (ha : 0 ≤ a)
    (v : Matrix (Fin m) (Fin p) ℝ) (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d)
    (hp : 1 ≤ Real.log p) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 0 < q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexTruncConst a b d * (s : ℝ) ^ 2
        * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  rcases le_or_gt 2 q with hq2 | hq2
  · exact sparsePolytope_sub_le_of_polyMoment_of_two_le ha v hm0 hmd hp hsupp hv1 hX hY hindX hindY
      hG hX1
      hY1 hYY hb hM1 hB hX3 hM2 hq2 hE2i hE2 hlow hup
  have hn := pos_of_le_secondMoment_linData v hm0 hb hM1
  have hd := nonneg_of_le_rpow hp hn hm0 hmd
  have hs1 : (1 : ℝ) ≤
      s := by exact_mod_cast sparsity_pos_of_le_secondMoment_linData v hm0 hsupp hb hM1
  have hp' : (0 : ℝ) < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact_mod_cast h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΛ : 1 ≤ Real.log (p * n) := hp.trans (Real.log_le_log hp' (by nlinarith))
  have hδ := one_le_rpow_third_of_lt_two hB hq hq2 hn hΛ
  have hD₁ : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  have hC := one_le_simpleConvexTruncConst ha hb hd
  have hCs : 1 ≤ simpleConvexTruncConst a b d * (s : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hs1)
  calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
    _ ≤ 1 * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hCs (by positivity)

/-- **[CCK17], Proof of Proposition 3.2, Step 2, second case (pp. 2337–2338), case (E.2), for every
`q ≥ 2`.** In the setting of `sparsePolytope_sub_le_of_polyMoment_of_two_le`, let `U = {v w ≤ c}`
have `1 ≤ m ≤ (pn)^d` sparse facets and empty `δ`-shrinkage `{v w ≤ c − δ}`, `δ ≥ 0`. Then every
`A ⊆ U` satisfies `|P(S^X ∈ A) − P(S^Y ∈ A)|
  ≤ C(0, b, d) s² (D_n^{(1)} + D_{n,q}^{(2)}) + (δ/√b)(√(2 log m) + 2)`. -/
theorem sparsePolytope_thin_sub_le_of_polyMoment_of_two_le {d : ℝ} (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hp : 1 ≤ Real.log p) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hup : A ⊆ polySet v c) (hempty : polySet v (fun k => c k - δ) = ∅) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexTruncConst 0 b d * (s : ℝ) ^ 2
          * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ))
        + δ / √b * (√(2 * Real.log m) + 2) := by
  have hU :=
      sparsePolytope_sub_le_of_polyMoment_of_two_le (le_refl 0) v hm0 hmd hp hsupp hv1 hX hY hindX
    hindY hG hX1 hY1 hYY hb hM1 hB hX3 hM2 hq hE2i hE2 (A := polySet v c) (c := c) subset_rfl
    (fun w hw k => by simpa using hw k)
  have hX2 := fun i j => memLp_two_coord_of_norm_pow_three (hX i) (hX3 i) j
  obtain ⟨-, -, -, hindYt, hGt, -, hY1t, hYYt⟩ :=
    linData_hypotheses_of_iIndepFun v hX hY hindX hindY hG hX2 hX1 hY1 hYY
  have hN := polySet_enlarge_sub_le_of_iIndepFun v hindYt hGt hY1t hYYt hb hM1
    (fun k => c k - δ) hδ
  have e1 : {ω | ∀ k, (v *ᵥ normSum Y ω) k ≤ c k - δ + δ} = {ω | normSum Y ω ∈ polySet v c} := by
    ext ω; simp [polySet]
  have e2 : {ω | ∀ k, (v *ᵥ normSum Y ω) k ≤ c k - δ} = (∅ : Set Ω) := by
    ext ω
    simp only [mem_empty_iff_false, iff_false]
    intro h
    have : normSum Y ω ∈ polySet v (fun k => c k - δ) := h
    rw [hempty] at this
    exact this
  rw [e1, e2, measureReal_empty, sub_zero] at hN
  exact (abs_measureReal_sub_le_of_subset hup).trans (add_le_add hU hN)

/-- **[CCK17], Proof of Proposition 3.2, Step 2, first case (p. 2337), case (E.2), for every
`q ≥ 2`.** As `HighDimSparseThin.sparseConvex_noBall_sub_le_of_polyMoment`, with `q ≥ 2` in place of
`q ≥ 3`, `E‖Xᵢ‖³ < ∞` explicit, and independence within `(Xᵢ)` and within `(Yᵢ)` only: for a
convex `K` depending only on the coordinates in a nonempty `J` with `card J ≤ s` and
containing no closed Euclidean ball of radius `ε > 0`, every bounded `A ⊆ K` satisfies
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(0, b, 1) s² (D_n^{(1)} + D_{n,q}^{(2)})
  + (8sε/√b)(√(2 log 2) + 2)`, `C = simpleConvexTruncConst`. (M.1'') is assumed for unit
vectors with at most `s` nonzero entries. -/
theorem sparseConvex_noBall_sub_le_of_polyMoment_of_two_le (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ}
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {K : Set (Fin p → ℝ)} (hK : Convex ℝ K) {J : Finset (Fin p)} (hJ : J.Nonempty)
    (hJs : J.card ≤ s) (hcyl : IsCylinder J K) {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ y, ¬ euclidBall y ε ⊆ K) {A : Set (Fin p → ℝ)} (hAK : A ⊆ K) {R : ℝ}
    (hA : ∀ z ∈ A, ∀ j, |z j| ≤ R) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexTruncConst 0 b 1 * (s : ℝ) ^ 2
          * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ))
        + 8 * s * ε / √b * (√(2 * Real.log 2) + 2) := by
  obtain ⟨u, hu0, hu1, c, hc⟩ := exists_sparse_slab_of_subset hK hJ hcyl hA hε hball hAK
  have hs : (J.card : ℝ) ≤ s := by exact_mod_cast hJs
  have hJ0 : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hw : 0 < 8 * (s : ℝ) * ε := by
    have : (0 : ℝ) < s := hJ0.trans_le hs
    positivity
  obtain ⟨hus, hsupp, hv1, hslab, hempty⟩ := sparseSlab_facts hu0 hu1 hJs c hw
  have hn := pos_of_le_secondMoment_dotProduct hus hu1 hb hM1
  have hup : A ⊆ polySet (sparseSlabMat u) ![c + 8 * s * ε, -c] := fun z hz =>
    hslab ⟨(hc z hz).1, (hc z hz).2.trans (by gcongr)⟩
  have h := sparsePolytope_thin_sub_le_of_polyMoment_of_two_le (sparseSlabMat u) two_pos
    (two_le_rpow_one hp hn) hp hsupp hv1 hX hY hindX hindY hG hX1 hY1 hYY hb
    (le_secondMoment_linData_sparseSlabMat hus hu1 hM1) hB hX3 hM2 hq hE2i hE2 hw.le hup hempty
  simpa only [Nat.cast_ofNat] using h

end Prop32

/-! ### Non-vacuity with `q = 5/2` -/

section Example

variable (n p : ℕ)

/-- The Rademacher design satisfies (E.2) with `B = 2`, `q = 5/2` (`‖Xᵢ‖ ≤ 1` a.s.). -/
lemma radGaussCopy_polyMoment_five_halves :
    (∀ i, Integrable (fun ω => (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (5 / 2 : ℝ))
      (radGaussCopyMeasure n p)) ∧
    (∀ i, ∫ ω, (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (5 / 2 : ℝ) ∂radGaussCopyMeasure n p
      ≤ 2) := by
  have hX := fun i => (measurePreserving_radGaussCopyVec n p 0 i).measurable
  have hb : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbd : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p,
      ‖(‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (5 / 2 : ℝ)‖ ≤ 1 := fun i => by
    filter_upwards [hb i] with ω hω
    have h0 : 0 ≤ ‖radGaussCopyVec n p 0 i ω‖ / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 (by linarith) (by norm_num)
  refine ⟨fun i => Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i), fun i => ?_⟩
  have h := norm_integral_le_of_norm_le_const (hbd i)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (by norm_num))

variable {n p} in
/-- The independence statements of the Rademacher design used here. -/
lemma radGaussCopy_iIndepFun_XY (hn : 0 < n) :
    iIndepFun (radGaussCopyVec n p 0) (radGaussCopyMeasure n p) ∧
    iIndepFun (radGaussCopyVec n p 1) (radGaussCopyMeasure n p) := by
  obtain ⟨-, -, -, hind, -⟩ := radGaussCopy_hypotheses n p hn
  exact ⟨hind.precomp (g := fun i : Fin n => ((0 : Fin 3), i)) fun _ _ h => (Prod.ext_iff.1 h).2,
    iIndepFun_Y_of_vecXYW hind⟩

/-- **Non-vacuity of `simpleConvex_sub_le_of_polyMoment_of_two_le` with `q = 5/2`.** Rademacher `Xᵢ`
against standard Gaussian `Yᵢ`, the identity matrix as facet matrix (`m = p`, `d = 1`),
`b = 1`, `B = 2`: for `n ≥ 1`, `log p ≥ 1`, `a ≥ 0` and every `A` with
`{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`, the bound `C(a, 1, 1) (D_n^{(1)} + D_{n,5/2}^{(2)})` holds. -/
theorem radGaussCopy_simpleConvex_of_polyMoment_of_two_le [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p)
    {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexTruncConst a 1 1 * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (5 / 2 : ℝ))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hX, hY, -, -, hG, -, hX3, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hindX, hindY⟩ := radGaussCopy_iIndepFun_XY (p := p) hn
  obtain ⟨hX2, -, -⟩ := radGaussCopy_extra n p
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_five_halves n p
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmd := radGaussCopy_le_rpow_one n p hn
  rw [← linData_one (radGaussCopyVec n p 0)] at hM1 hL hE2i hE2 hX3
  exact simpleConvex_sub_le_of_polyMoment_of_two_le ha 1 hp0 hmd hp hX hY hindX hindY hG hX2 hX1 hY1
      hYY
    one_pos hM1 (by norm_num) hX3 (fun k => (hL k).trans (by norm_num)) (by norm_num) hE2i hE2
    hlow hup

/-- **Non-vacuity of `sparsePolytope_sub_le_of_polyMoment_of_two_le` with `q = 5/2`.** The design of
`radGaussCopy_simpleConvex_of_polyMoment_of_two_le`, with the identity matrix as a `1`-sparse facet
matrix (`s = 1`, `d = 1`). -/
theorem radGaussCopy_sparsePolytope_of_polyMoment_of_two_le [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexTruncConst a 1 1 * ((1 : ℕ) : ℝ) ^ 2
        * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (5 / 2 : ℝ))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hX, hY, -, -, hG, -, hX3, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hindX, hindY⟩ := radGaussCopy_iIndepFun_XY (p := p) hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_five_halves n p
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmd := radGaussCopy_le_rpow_one n p hn
  rw [← linData_one (radGaussCopyVec n p 0)] at hM1
  exact sparsePolytope_sub_le_of_polyMoment_of_two_le ha 1 hp0 hmd hp rowSupp_one_card_le
    abs_one_apply_le hX hY hindX hindY hG hX1 hY1 hYY one_pos hM1 (by norm_num) hX3
    (fun k => (hL k).trans (by norm_num)) (by norm_num) hE2i hE2 hlow hup

/-- **Non-vacuity of `sparseConvex_noBall_sub_le_of_polyMoment_of_two_le` with `q = 5/2`.** The
Rademacher design with `s = 1`, `K = {z : |z_{j₀}| ≤ ε/4}` (a slab in the coordinate `j₀`,
containing no ball of radius `ε`) and `A = {z ∈ K : ‖z‖ ≤ 1}`. -/
theorem radGaussCopy_sparseConvex_noBall_of_polyMoment_of_two_le [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {ε : ℝ} (hε : 0 < ε) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    let A : Set (Fin p → ℝ) := {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexTruncConst 0 1 1 * ((1 : ℕ) : ℝ) ^ 2
          * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (5 / 2 : ℝ))) ^ (1 / 3 : ℝ))
        + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2) := by
  intro j₀ A
  obtain ⟨hX, hY, -, -, hG, -, hX3, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hindX, hindY⟩ := radGaussCopy_iIndepFun_XY (p := p) hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_five_halves n p
  obtain ⟨hK, hcyl, hball⟩ := thinCoordSlab_facts j₀ hε
  exact sparseConvex_noBall_sub_le_of_polyMoment_of_two_le hp hX hY hindX hindY hG hX1 hY1 hYY
      one_pos
    (le_secondMoment_dotProduct_of_card_le_one hM1) (by norm_num) hX3
      (fun j => (hL j).trans (by norm_num))
    (by norm_num) hE2i hE2 hK (Finset.singleton_nonempty j₀) (by simp) hcyl hε hball
    (fun z hz => hz.1) (fun z hz j => hz.2 j)

end Example

/-! ### Remark 4.2 of [CCK17]: further almost-sure forms -/

section Remark42

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- **[CCK17], Remark 4.2 ("similar conclusions also follow", p. 2320), for Corollary 4.2,
case (E.1).** On one probability space, let `X^{(n)}₁, …, X^{(n)}ₙ` be data in `ℝ^{pₙ}` (no
relation across `n`) satisfying, for all large `n`, the hypotheses of
`HighDimBootstrapMaximal.multiplierBootstrap_rect_of_expMoment` with a fixed `b > 0` and levels
`αₙ ∈ (0, e⁻¹)`, `∑ αₙ < ∞` (for example `αₙ = n⁻¹ (log n)⁻²`). Then almost surely, for all
large `n`, for all rectangles `[a, c]`,
`|P_e(S^{eX} ∈ [a, c]) − P(B^{(n)}η ∈ [a, c])| ≤ C(b) D_n^{(1)}(αₙ)`, `C = multBootConstExp b`. -/
theorem multiplierBootstrap_rect_ae_of_expMoment {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) (Bn α : ℕ → ℝ) {b : ℝ} (hb : 0 < b)
    (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧
      (∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 2 ∂P) ∧ 1 ≤ Bn n ∧
      (∀ i j, Integrable (fun ω => rexp (|X n i ω j| / Bn n)) P) ∧
      (∀ i j, ∫ ω, rexp (|X n i ω j| / Bn n) ∂P ≤ 2) ∧
      (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 4 ∂P ≤ Bn n ^ 2) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ a c : Fin (p n) → ℝ,
      |(gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat (fun i => X n i ω) e j
          ∧ multStat (fun i => X n i ω) e j ≤ c j}
        - (gaussPi (κ n)).real {y | ∀ j, a j ≤ (B n *ᵥ y) j ∧ (B n *ᵥ y) j ≤ c j}|
        ≤ multBootConstExp b * bootRateExp n (p n) (Bn n) (α n) := by
  refine ae_eventually_of_summable hsum ((h.and (eventually_gt_atTop 0)).mono fun n hn => ?_)
  obtain ⟨⟨hp, hX, hind, h0, hB, hM1, hBn, hE1i, hE1, hM22, hα, hαe⟩, hn0⟩ := hn
  have := ne_zero_of_one_le_log hp
  exact multiplierBootstrap_rect_of_expMoment hn0 hX hind h0 _ hB hb hM1 hBn hE1i hE1 hM22 hp hα hαe

/-- **[CCK17], Remark 4.2, for Corollary 4.2, case (E.2).** As
`multiplierBootstrap_rect_ae_of_expMoment`, under the hypotheses of
`HighDimBootstrapMaximal.multiplierBootstrap_rect_of_polyMoment` with a fixed `q > 0`: almost
surely, for all large `n`, `|P_e(S^{eX} ∈ [a, c]) − P(B^{(n)}η ∈ [a, c])|
  ≤ C(b, q) (D_n^{(1)}(αₙ) + D_{n,q}^{(2)}(αₙ))`, `C = multBootConstPoly b q`. -/
theorem multiplierBootstrap_rect_ae_of_polyMoment {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) (Bn α : ℕ → ℝ) {b q : ℝ} (hb : 0 < b) (hq0 : 0 < q)
    (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧
      (∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 2 ∂P) ∧ 1 ≤ Bn n ∧
      (∀ i, Integrable (fun ω => (‖X n i ω‖ / Bn n) ^ q) P) ∧
      (∀ i, ∫ ω, (‖X n i ω‖ / Bn n) ^ q ∂P ≤ 2) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X n i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn n ^ 2)) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ a c : Fin (p n) → ℝ,
      |(gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat (fun i => X n i ω) e j
          ∧ multStat (fun i => X n i ω) e j ≤ c j}
        - (gaussPi (κ n)).real {y | ∀ j, a j ≤ (B n *ᵥ y) j ∧ (B n *ᵥ y) j ≤ c j}|
        ≤ multBootConstPoly b q *
          (bootRateExp n (p n) (Bn n) (α n) + bootRatePoly n (p n) (Bn n) q (α n)) := by
  refine ae_eventually_of_summable hsum ((h.and (eventually_gt_atTop 0)).mono fun n hn => ?_)
  obtain ⟨⟨hp, hX, hind, h0, hB, hM1, hBn, hE2i, hE2, hM22, hα, hαe⟩, hn0⟩ := hn
  have := ne_zero_of_one_le_log hp
  exact multiplierBootstrap_rect_of_polyMoment hn0 hX hind h0 _ hB hb hM1 hBn hq0 hE2i hE2 hM22 hp
      hα hαe

/-- **[CCK17], Remark 4.2, for Proposition 4.3 (empirical bootstrap on rectangles), case
(E.2).** On one probability space, let `X^{(n)}₁, …, X^{(n)}ₙ` satisfy, for all large `n`, the
hypotheses of `HighDimBootstrap.empBootstrap_rect_of_polyMoment` with fixed `b > 0`, `q > 0`. With
`αₙ = n⁻¹ (log n)⁻²` (`log(1/αₙ) ≤ 3 log(pₙn)`, so `K = 3`), almost surely, for all large `n`,
for all rectangles `[a, c]`, `|P*(S^{X*} ∈ [a, c]) − P(B^{(n)}η ∈ [a, c])|
  ≤ C(b, q, 3) (D_n^{(1)} + D_{n,q}^{(2)}(αₙ))`, `C = empBootConstPoly b q 3`. -/
theorem empBootstrap_rect_ae_of_polyMoment {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) (Bn : ℕ → ℝ) {b q : ℝ} (hb : 0 < b) (hq0 : 0 < q)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧
      (∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 2 ∂P) ∧ 1 ≤ Bn n ∧
      (∀ i, Integrable (fun ω => (‖X n i ω‖ / Bn n) ^ q) P) ∧
      (∀ i, ∫ ω, (‖X n i ω‖ / Bn n) ^ q ∂P ≤ 2) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X n i ω j‖ₑ ^ 3 ∂P ≤ ENNReal.ofReal (Bn n)) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X n i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn n ^ 2))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ a c : Fin (p n) → ℝ,
      |(ebMeasure (fun i => X n i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi (κ n)).real {y | ∀ j, a j ≤ (B n *ᵥ y) j ∧ (B n *ᵥ y) j ≤ c j}|
        ≤ HighDimBootstrap.empBootConstPoly b q 3
          * (HighDimBootstrap.cltRateExp n (p n) (Bn n)
            + bootRatePoly n (p n) (Bn n) q (bootstrapLevel n)) := by
  refine ae_eventually_of_summable summable_bootstrapLevel
    ((h.and (eventually_ge_atTop 3)).mono fun n hn => ?_)
  obtain ⟨⟨hp, hX, hind, h0, hB, hM1, hBn, hE2i, hE2, hM21, hM22⟩, hn3⟩ := hn
  have : NeZero n := ⟨by omega⟩
  have := ne_zero_of_one_le_log hp
  obtain ⟨hα, hαe⟩ := bootstrapLevel_mem hn3
  exact HighDimBootstrap.empBootstrap_rect_of_polyMoment hX hind h0 _ hB hb hM1 hBn hq0 hE2i hE2
      hM21
    hM22 hp hα hαe (log_inv_bootstrapLevel_le_log_mul hn3
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne (p n))))

/-- **[CCK17], Remark 4.2, for Corollary 4.1 (log-concave designs).** On one probability space,
let `X^{(n)}₁, …, X^{(n)}ₙ` satisfy, for all large `n`, the hypotheses of
`HighDimFacetBootstrap.multiplierBootstrap_logConcave` with fixed `c`, `k₁ > 0`, `k₂`, `d` (in
particular `PsiOneL2Bound`; for log-concave laws see
`HighDimLogConcave.multiplierBootstrap_of_isLogConcave_ae`), facet
matrices `V^{(n)}` with `Mₙ ≤ (pₙn)^d` unit rows, and summable levels `αₙ ∈ (0, e⁻¹)`. Then
almost surely, for all large `n`, for every `a ≥ 0`, every selection of `1 ≤ m ≤ (pₙn)^d`
facets and every `A` sandwiched as in Corollary 4.1,
`|P_e(S^{eX} ∈ A) − P(B^{(n)}η ∈ A)| ≤ C (log⁵(pₙn) log²(1/αₙ)/n)^{1/6}`,
`C = logConcaveFacetBootConst a d k₁ k₂ c`. -/
theorem multiplierBootstrap_logConcave_ae {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) {c k₁ k₂ d : ℝ} (hk₁ : 0 < k₁) {M : ℕ → ℕ}
    (V : ∀ n, Matrix (Fin (M n)) (Fin (p n)) ℝ) (α : ℕ → ℝ) (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧
      (∀ i, PsiOneL2Bound P (X n i) c) ∧
      (∀ i (u : Fin (p n) → ℝ), k₁ * ∑ j, u j ^ 2 ≤ ∫ ω, (u ⬝ᵥ X n i ω) ^ 2 ∂P) ∧
      (∀ i (u : Fin (p n) → ℝ), ∫ ω, (u ⬝ᵥ X n i ω) ^ 2 ∂P ≤ k₂ * ∑ j, u j ^ 2) ∧
      (∀ r, ∑ j, V n r j ^ 2 = 1) ∧ (M n : ℝ) ≤ ((p n : ℝ) * n) ^ d ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (a : ℝ) (m : ℕ) (σ : Fin m → Fin (M n)), 0 ≤ a → 0 < m →
      (m : ℝ) ≤ ((p n : ℝ) * n) ^ d →
      ∀ (A : Set (Fin (p n) → ℝ)) (c' : Fin m → ℝ),
      polySet ((V n).submatrix σ id) c' ⊆ A →
      A ⊆ polySet ((V n).submatrix σ id) (fun k => c' k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ logConcaveFacetBootConst a d k₁ k₂ c
          * (Real.log (p n * n) ^ 5 * Real.log (1 / α n) ^ 2 / n) ^ (1 / 6 : ℝ) := by
  refine ae_eventually_of_summable hsum ((h.and (eventually_gt_atTop 0)).mono fun n hn => ?_)
  obtain ⟨⟨hp, hX, hind, h0, hB, hBorell, hlow₁, hup₂, hV, hMd, hα, hαe⟩, hn0⟩ := hn
  exact multiplierBootstrap_logConcave hp hn0 hX hind h0 _ hB hBorell hk₁ hlow₁ hup₂ (V n) hV hMd
    hα hαe

/-- **[CCK17], Remark 4.2, for the first case of Proposition 4.2, case (E.1).** On one
probability space, let `X^{(n)}₁, …, X^{(n)}ₙ` satisfy, for all large `n`, the hypotheses of
`HighDimSparseThin.multiplierBootstrap_noBall_of_expMoment` with summable levels `αₙ ∈ (0, e⁻¹)`.
Then almost surely, for all large `n`, simultaneously for all `b`, `s` with (M.1''), all convex
`s`-sparse cylinders `K` without a Euclidean ball of radius `ε` and all bounded `A ⊆ K`,
`|P_e(S^{eX} ∈ A) − P(B^{(n)}η ∈ A)| ≤ C(0, b, 1, s) D_n^{(1)}(αₙ)
  + (8sε/√b)(√(2 log 2) + 2)`, `C = bootSimpleConvexConstExp`. -/
theorem multiplierBootstrap_noBall_ae_of_expMoment {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) (Bn α : ℕ → ℝ) (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧ 1 ≤ Bn n ∧
      (∀ i j, Integrable (fun ω => rexp (|X n i ω j| / Bn n)) P) ∧
      (∀ i j, ∫ ω, rexp (|X n i ω j| / Bn n) ∂P ≤ 2) ∧
      (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 4 ∂P ≤ Bn n ^ 2) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (b : ℝ) (s : ℕ), 0 < b →
      (∀ u : Fin (p n) → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
        ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', (u ⬝ᵥ X n i ω') ^ 2 ∂P) →
      ∀ (K : Set (Fin (p n) → ℝ)) (J : Finset (Fin (p n))) (ε R : ℝ)
        (A : Set (Fin (p n) → ℝ)),
      Convex ℝ K → J.Nonempty → J.card ≤ s → IsCylinder J K → 0 < ε →
      (∀ y, ¬ euclidBall y ε ⊆ K) → A ⊆ K → (∀ z ∈ A, ∀ j, |z j| ≤ R) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstExp 0 b 1 s * bootRateExp n (p n) (Bn n) (α n)
          + 8 * s * ε / √b * (√(2 * Real.log 2) + 2) :=
  ae_eventually_of_summable hsum (h.mono fun _ ⟨hp, hX, hind, h0, hB, hBn, hE1i, hE1, hM22,
    hα, hαe⟩ => multiplierBootstrap_noBall_of_expMoment hp hX hind h0 _ hB hBn hE1i hE1 hM22 hα hαe)

/-- **[CCK17], Remark 4.2, for the first case of Proposition 4.2, case (E.2).** As
`multiplierBootstrap_noBall_ae_of_expMoment`, under the hypotheses of
`HighDimSparseThin.multiplierBootstrap_noBall_of_polyMoment` with a fixed `q ≥ 2`: almost surely,
for all large `n`, the bound `C(0, b, 1, s, q) (D_n^{(1)}(αₙ) + D_{n,q}^{(2)}(αₙ))
  + (8sε/√b)(√(2 log 2) + 2)` holds, `C = bootSimpleConvexConstPoly`. -/
theorem multiplierBootstrap_noBall_ae_of_polyMoment {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) (Bn α : ℕ → ℝ) {q : ℝ} (hq : 2 ≤ q)
    (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧ 1 ≤ Bn n ∧
      (∀ i, Integrable (fun ω => (‖X n i ω‖ / Bn n) ^ q) P) ∧
      (∀ i, ∫ ω, (‖X n i ω‖ / Bn n) ^ q ∂P ≤ 2) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X n i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn n ^ 2)) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (b : ℝ) (s : ℕ), 0 < b →
      (∀ u : Fin (p n) → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
        ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', (u ⬝ᵥ X n i ω') ^ 2 ∂P) →
      ∀ (K : Set (Fin (p n) → ℝ)) (J : Finset (Fin (p n))) (ε R : ℝ)
        (A : Set (Fin (p n) → ℝ)),
      Convex ℝ K → J.Nonempty → J.card ≤ s → IsCylinder J K → 0 < ε →
      (∀ y, ¬ euclidBall y ε ⊆ K) → A ⊆ K → (∀ z ∈ A, ∀ j, |z j| ≤ R) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstPoly 0 b 1 s q
            * (bootRateExp n (p n) (Bn n) (α n) + bootRatePoly n (p n) (Bn n) q (α n))
          + 8 * s * ε / √b * (√(2 * Real.log 2) + 2) :=
  ae_eventually_of_summable hsum (h.mono fun _ ⟨hp, hX, hind, h0, hB, hBn, hE2i, hE2, hM22,
    hα, hαe⟩ => multiplierBootstrap_noBall_of_polyMoment hp hX hind h0 _ hB hBn hq hE2i hE2 hM22 hα
      hαe)

end Remark42

/-! ### Non-vacuity of the almost-sure forms -/

section Remark42Examples

/-- **Non-vacuity of `multiplierBootstrap_rect_ae_of_expMoment`**: the first `n` vectors of one
infinite Rademacher sequence in `ℝᵖ` (`log p ≥ 1`, `Σ = B = I`, `b = 1`, `Bₙ = 2`,
`αₙ = n⁻¹ (log n)⁻²`): almost surely, for all large `n` and all rectangles,
`|P_e(S^{eX} ∈ [a, c]) − P(η ∈ [a, c])| ≤ C(1) D_n^{(1)}(αₙ)`. -/
theorem radSeq_multiplierBootstrap_rect_ae_of_expMoment (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat (fun i => radSeqVec n p i ω) e j
          ∧ multStat (fun i => radSeqVec n p i ω) e j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
          ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ multBootConstExp 1 * bootRateExp n p 2 (bootstrapLevel n) :=
  multiplierBootstrap_rect_ae_of_expMoment (P := radSeqMeasure p) (κ := fun _ => Fin p)
      (p := fun _ => p)
    (fun n => radSeqVec n p) (fun _ => 1) (fun _ => 2) bootstrapLevel one_pos
    summable_bootstrapLevel (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : 0 < n := by omega
      obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, hE1i, hE1, hM22, hM1⟩ :=
        rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable, iIndepFun_radSeqVec n p,
        h0, hB, hM1, by norm_num, hE1i, hE1, hM22, bootstrapLevel_mem hn⟩)

/-- **Non-vacuity of `multiplierBootstrap_rect_ae_of_polyMoment`**: the design of
`radSeq_multiplierBootstrap_rect_ae_of_expMoment` with (E.2), `Bₙ = 2`, `q = 4`.
With `q = 4` and `αₙ = n⁻¹ (log n)⁻²`, `αₙ^{2/q} n^{1−2/q} = (log n)⁻¹`, so
`D_{n,4}^{(2)}(αₙ) → ∞` and the right-hand side eventually exceeds `1`: this checks that the
hypotheses can be discharged, but the bound is trivial for large `n`. A version with `q = 8`,
whose right-hand side tends to `0`, is
`HighDimSparseBootstrap.radSeq_multiplierBootstrap_rect_ae_eight_of_polyMoment`. -/
theorem radSeq_multiplierBootstrap_rect_ae_of_polyMoment (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat (fun i => radSeqVec n p i ω) e j
          ∧ multStat (fun i => radSeqVec n p i ω) e j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
          ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ multBootConstPoly 1 4 *
          (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 4 (bootstrapLevel n)) :=
  multiplierBootstrap_rect_ae_of_polyMoment (P := radSeqMeasure p) (κ := fun _ => Fin p)
      (p := fun _ => p)
    (fun n => radSeqVec n p) (fun _ => 1) (fun _ => 2) bootstrapLevel one_pos
    (by norm_num : (0 : ℝ) < 4) summable_bootstrapLevel (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : 0 < n := by omega
      obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, -, -, -, hM1⟩ :=
        rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
      obtain ⟨hE2i, hE2, hM22⟩ := radSeq_polyMoment_four (p := p) hn0
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable, iIndepFun_radSeqVec n p,
        h0, hB, hM1, by norm_num, hE2i, hE2, hM22, bootstrapLevel_mem hn⟩)

/-- The Rademacher sequence has integrable `|Xᵢⱼ|³`. -/
lemma radSeq_integrable_abs_cube {n p : ℕ} (i : Fin n) (j : Fin p) :
    Integrable (fun ω => |radSeqVec n p i ω j| ^ 3) (radSeqMeasure p) := by
  obtain ⟨hb, -, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
  have hX := (measurePreserving_radSeqVec n p i).measurable
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hb i] with ω hω
  have := (norm_le_pi_norm (radSeqVec n p i ω) j).trans hω
  rw [Real.norm_eq_abs] at this
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  exact pow_le_one₀ (abs_nonneg _) this

/-- **Non-vacuity of `empBootstrap_rect_ae_of_polyMoment`**: the first `n` vectors of one infinite
Rademacher sequence (`log p ≥ 1`, `Σ = B = I`, `b = 1`, `Bₙ = 2`, `q = 4`): almost surely, for
all large `n` and all rectangles,
`|P*(S^{X*} ∈ [a, c]) − P(η ∈ [a, c])| ≤ C(1, 4, 3) (D_n^{(1)} + D_{n,4}^{(2)}(αₙ))`.
With `q = 4` and `αₙ = n⁻¹ (log n)⁻²`,
`αₙ^{2/q} n^{1−2/q} = (log n)⁻¹`, so `D_{n,4}^{(2)}(αₙ) → ∞` and the right-hand side eventually
exceeds `1`: this checks that the hypotheses can be discharged, but the bound is trivial for
large `n`. A version with `q = 8`, whose right-hand side tends to `0`, is
`HighDimSparseBootstrap.radSeq_empBootstrap_rect_ae_eight_of_polyMoment`. -/
theorem radSeq_empBootstrap_rect_ae_of_polyMoment (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a c : Fin p → ℝ,
      |(ebMeasure (fun i => radSeqVec n p i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
            ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ HighDimBootstrap.empBootConstPoly 1 4 3
          * (HighDimBootstrap.cltRateExp n p 2 + bootRatePoly n p 2 4 (bootstrapLevel n)) :=
  empBootstrap_rect_ae_of_polyMoment (P := radSeqMeasure p) (κ := fun _ => Fin p) (p := fun _ => p)
    (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ => 2) one_pos
    (by norm_num : (0 : ℝ) < 4) (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, -, -, -, hM1⟩ :=
        rademacher_design_moments hn (measurePreserving_radSeqVec n p)
      obtain ⟨hE2i, hE2, hM22⟩ := radSeq_polyMoment_four (p := p) hn
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable, iIndepFun_radSeqVec n p,
        h0, hB, hM1, by norm_num, hE2i, hE2,
        HighDimBootstrap.lintegral_third_le_of_integral radSeq_integrable_abs_cube
          (rademacher_design_third hn (measurePreserving_radSeqVec n p)), hM22⟩)

/-- **Non-vacuity of `multiplierBootstrap_logConcave_ae`**: the Rademacher sequence
(`PsiOneL2Bound` with `c = 2√p`, `k₁ = k₂ = 1`, the identity as facet matrix, `d = 1`,
`αₙ = n⁻¹ (log n)⁻²`): almost surely, for all large `n`, for all `a ≥ 0` and all `A` with
`{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`,
`|P_e(S^{eX} ∈ A) − P(η ∈ A)| ≤ C (log⁵(pn) log²(1/αₙ)/n)^{1/6}`. -/
theorem radSeq_multiplierBootstrap_logConcave_ae (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 ≤ a →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ logConcaveFacetBootConst a 1 1 1 (2 * √p)
          * (Real.log (p * n) ^ 5 * Real.log (1 / bootstrapLevel n) ^ 2 / n) ^ (1 / 6 : ℝ) := by
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact h
  have key := multiplierBootstrap_logConcave_ae (P := radSeqMeasure p) (κ := fun _ => Fin p)
    (p := fun _ => p) (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ))
    (c := 2 * √p) (k₂ := 1) (d := 1) one_pos (M := fun _ => p)
    (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ)) bootstrapLevel summable_bootstrapLevel (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : 0 < n := by omega
      obtain ⟨-, h0, -, -, hdot, hψ⟩ :=
        rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, -, -, -, -⟩ := rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable, iIndepFun_radSeqVec n p,
        h0, hB, hψ, fun i u => by rw [hdot, one_mul], fun i u => by rw [hdot, one_mul],
        sum_one_apply_sq, radGaussCopy_le_rpow_one n p hn0, bootstrapLevel_mem hn⟩)
  filter_upwards [key] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  intro a ha A c hlow hup
  simpa using hn a p id ha hp0 (radGaussCopy_le_rpow_one n p hn1) A c
    (by simpa using hlow) (by simpa using hup)

private theorem radSeq_bound_input1 (p : ℕ) [NeZero p] (hp : 1 ≤ Real.log p) :
    ∀ᶠ n in atTop, 1 ≤ Real.log p ∧ (∀ i, Measurable (radSeqVec n p i)) ∧ iIndepFun (radSeqVec n p) (radSeqMeasure p) ∧
      (∀ i j, ∫ ω, radSeqVec n p i ω j ∂(radSeqMeasure p) = 0) ∧
      (∀ j k, ((1 : Matrix (Fin p) (Fin p) ℝ) * ((1 : Matrix (Fin p) (Fin p) ℝ)).transpose) j k = popCov (radSeqMeasure p) (radSeqVec n p) j k) ∧ 1 ≤ (2 : ℝ) ∧
      (∀ i j, Integrable (fun ω => rexp (|radSeqVec n p i ω j| / (2 : ℝ))) (radSeqMeasure p)) ∧
      (∀ i j, ∫ ω, rexp (|radSeqVec n p i ω j| / (2 : ℝ)) ∂(radSeqMeasure p) ≤ 2) ∧
      (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, radSeqVec n p i ω j ^ 4 ∂(radSeqMeasure p) ≤ (2 : ℝ) ^ 2) ∧
      0 < bootstrapLevel n ∧ bootstrapLevel n < rexp (-1) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : 0 < n := by omega
  obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
  obtain ⟨hB, hE1i, hE1, hM22, -⟩ :=
    rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
  exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable, iIndepFun_radSeqVec n p,
    h0, hB, by norm_num, hE1i, hE1, hM22, bootstrapLevel_mem hn⟩

private theorem radSeq_multiplierBootstrap_noBall_expMoment (p : ℕ) [NeZero p] (hp : 1 ≤ Real.log p)
    :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}|
        ≤ bootSimpleConvexConstExp 0 1 1 (1 : ℕ) * bootRateExp n p 2 (bootstrapLevel n)
          + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2) := by
  intro j₀
  have k1 := multiplierBootstrap_noBall_ae_of_expMoment (P := radSeqMeasure p) (κ := fun _ => Fin p)
    (p := fun _ => p) (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ))
    (fun _ => 2) bootstrapLevel summable_bootstrapLevel (radSeq_bound_input1 p hp)
  filter_upwards [k1] with ω h1
  filter_upwards [h1, eventually_ge_atTop 1] with n hn1 hn
  intro ε hε
  obtain ⟨-, -, -, -, hM1⟩ := rademacher_design_moments hn (measurePreserving_radSeqVec n p)
  obtain ⟨hK, hcyl, hball⟩ := thinCoordSlab_facts j₀ hε
  have hA : ({z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1} : Set (Fin p → ℝ))
      ⊆ {z | |z j₀| ≤ ε / 4} := fun z hz => hz.1
  have hR : ∀ z ∈ ({z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1} : Set (Fin p → ℝ)), ∀ j, |z j| ≤ 1 :=
    fun z hz j => hz.2 j
  exact hn1 1 1 one_pos (le_secondMoment_dotProduct_of_card_le_one hM1)
    {z | |z j₀| ≤ ε / 4} {j₀} ε 1 {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1} hK
    (Finset.singleton_nonempty j₀) (by simp) hcyl hε hball hA hR

private theorem radSeq_bound_input2 (p : ℕ) [NeZero p] (hp : 1 ≤ Real.log p) :
    ∀ᶠ n in atTop, 1 ≤ Real.log p ∧ (∀ i, Measurable (radSeqVec n p i)) ∧ iIndepFun (radSeqVec n p) (radSeqMeasure p) ∧
      (∀ i j, ∫ ω, radSeqVec n p i ω j ∂(radSeqMeasure p) = 0) ∧
      (∀ j k, ((1 : Matrix (Fin p) (Fin p) ℝ) * ((1 : Matrix (Fin p) (Fin p) ℝ)).transpose) j k = popCov (radSeqMeasure p) (radSeqVec n p) j k) ∧ 1 ≤ (2 : ℝ) ∧
      (∀ i, Integrable (fun ω => (‖radSeqVec n p i ω‖ / (2 : ℝ)) ^ (4 : ℝ)) (radSeqMeasure p)) ∧
      (∀ i, ∫ ω, (‖radSeqVec n p i ω‖ / (2 : ℝ)) ^ (4 : ℝ) ∂(radSeqMeasure p) ≤ 2) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖radSeqVec n p i ω j‖ₑ ^ 4 ∂(radSeqMeasure p) ≤ ENNReal.ofReal ((2 : ℝ) ^ 2)) ∧
      0 < bootstrapLevel n ∧ bootstrapLevel n < rexp (-1) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : 0 < n := by omega
  obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
  obtain ⟨hB, -, -, -, -⟩ := rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
  obtain ⟨hE2i, hE2, hM22⟩ := radSeq_polyMoment_four (p := p) hn0
  exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable, iIndepFun_radSeqVec n p,
    h0, hB, by norm_num, hE2i, hE2, hM22, bootstrapLevel_mem hn⟩

private theorem radSeq_multiplierBootstrap_noBall_polyMoment (p : ℕ) [NeZero p]
    (hp : 1 ≤ Real.log p) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}|
        ≤ bootSimpleConvexConstPoly 0 1 1 (1 : ℕ) 4
            * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 4 (bootstrapLevel n))
          + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2) := by
  intro j₀
  have k2 :=
      multiplierBootstrap_noBall_ae_of_polyMoment (P := radSeqMeasure p) (κ := fun _ => Fin p)
    (p := fun _ => p) (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ))
    (fun _ => 2) bootstrapLevel (by norm_num : (2 : ℝ) ≤ 4) summable_bootstrapLevel
      (radSeq_bound_input2 p hp)
  filter_upwards [k2] with ω h2
  filter_upwards [h2, eventually_ge_atTop 1] with n hn2 hn
  intro ε hε
  obtain ⟨-, -, -, -, hM1⟩ := rademacher_design_moments hn (measurePreserving_radSeqVec n p)
  obtain ⟨hK, hcyl, hball⟩ := thinCoordSlab_facts j₀ hε
  have hA : ({z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1} : Set (Fin p → ℝ))
      ⊆ {z | |z j₀| ≤ ε / 4} := fun z hz => hz.1
  have hR : ∀ z ∈ ({z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1} : Set (Fin p → ℝ)), ∀ j, |z j| ≤ 1 :=
    fun z hz j => hz.2 j
  exact hn2 1 1 one_pos (le_secondMoment_dotProduct_of_card_le_one hM1)
    {z | |z j₀| ≤ ε / 4} {j₀} ε 1 {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1} hK
    (Finset.singleton_nonempty j₀) (by simp) hcyl hε hball hA hR

/-- **Non-vacuity of `multiplierBootstrap_noBall_ae_of_expMoment` and `_ae_of_polyMoment`**: the
Rademacher sequence (`Σ = B = I`, `Bₙ = 2`, `b = 1`, `s = 1`, `q = 4` for (E.2),
`αₙ = n⁻¹ (log n)⁻²`) and `A = {z : |z_{j₀}| ≤ ε/4, ‖z‖ ≤ 1}` inside the thin slab
`K = {z : |z_{j₀}| ≤ ε/4}`: almost surely, for all large `n` and all `ε > 0`, both bounds hold. In
the (E.2) bound, with `q = 4`, `D_{n,4}^{(2)}(αₙ) → ∞` (`αₙ^{2/q} n^{1−2/q} = (log n)⁻¹`), so that
bound is eventually trivial; a version with `q = 8`, whose rate term tends to `0`, is
`HighDimSparseBootstrap.radSeq_multiplierBootstrap_noBall_ae_eight_of_polyMoment`. -/
theorem radSeq_multiplierBootstrap_noBall_ae (p : ℕ) [NeZero p] (hp : 1 ≤ Real.log p) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}|
        ≤ bootSimpleConvexConstExp 0 1 1 (1 : ℕ) * bootRateExp n p 2 (bootstrapLevel n)
          + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2) ∧
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}|
        ≤ bootSimpleConvexConstPoly 0 1 1 (1 : ℕ) 4
            * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 4 (bootstrapLevel n))
          + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2) := by
  intro j₀
  filter_upwards [radSeq_multiplierBootstrap_noBall_expMoment p hp,
    radSeq_multiplierBootstrap_noBall_polyMoment p hp] with ω h1 h2
  filter_upwards [h1, h2] with n hn1 hn2
  exact fun ε hε => ⟨hn1 ε hε, hn2 ε hε⟩

end Remark42Examples

end HighDimCLTConvexTrunc
end EmpiricalProcess
