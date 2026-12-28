/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.SparseAssembly

/-!
# Proposition 4.2, (15), of [CCK17] over the whole class of sparsely convex sets

Continuation of `EmpiricalProcess.GaussianApproximation.SparseAssembly`, which proves (14) (case
(E.1)). Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: (M.2) and (E.2), p. 2314;
`D_{n,q}^{(2)}(α)`, p. 2319; Remark 4.2, pp. 2319–2320; Proposition 4.2, (15), p. 2321; proof of
Proposition 4.1, case (E.2), p. 2344; proof of Proposition 4.2, pp. 2345–2347.

## Main results

1. **Proposition 4.2, (15), for every `A ∈ A^{sp}(s)`**:
   `multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le` (`q ≥ 2`) and
   `multiplierBootstrap_sparseConvex_of_polyMoment` (every `q > 0`, with `Bₙ ≥ 1`): on one
   measurable event of probability `≥ 1 − α`, simultaneously for every `s`-sparsely convex `A`,
   `|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C(b, s, q, ε₀) (D_n^{(1)}(α) + D_{n,q}^{(2)}(α))`,
   `C = sparseBootConstPoly`.
2. **Remark 4.2** almost-sure form (`multiplierBootstrap_sparseConvex_ae_of_polyMoment`), with
   summable levels `αₙ`.
3. **Non-vacuity**: Rademacher designs with `Bₙ = 2`, `q = 4`, for `s = 1`
   (`radGaussCopy_multiplierBootstrap_sparseConvex_of_polyMoment`) and for `s = 2` and the disc
   cylinders `{z : z_{j₀}² + z_{j₁}² ≤ r²}`
   (`radGaussCopy_multiplierBootstrap_sparseConvex_disc_of_polyMoment`). Every hypothesis except the
   two cited literature inputs is discharged.
4. **Non-trivial almost-sure examples with `q = 8`.** For one infinite Rademacher sequence,
   `αₙ = n⁻¹(log n)⁻²` and `q = 4`, `αₙ^{2/q} n^{1−2/q} = (log n)⁻¹`, so `D_{n,4}^{(2)}(αₙ) → ∞`
   and a bound with `q = 4` eventually exceeds `1` (Remark 4.2's condition
   `Bₙ² log³(pn) log^{4/q} n = o(n^{1−4/q})` fails at `q = 4`). Rademacher data satisfy (E.2)
   for every `q` (`radSeq_polyMoment_eight` for `q = 8`); with `q = 8` the right-hand sides tend to
   `0` (`tendsto_rate_eight`, `tendsto_rateEB_eight`). The examples are
   `radSeq_multiplierBootstrap_sparseConvex_disc_ae_of_polyMoment` (this file, `s = 2`), and `q = 8`
   versions of earlier almost-sure examples:
   `radSeq_multiplierBootstrap_simpleConvex_ae_eight_of_polyMoment` (Proposition 4.1),
   `radSeq_multiplierBootstrap_rect_ae_eight_of_polyMoment` (Corollary 4.2),
   `radSeq_empBootstrap_rect_ae_eight_of_polyMoment` (Proposition 4.3) and
   `radSeq_multiplierBootstrap_noBall_ae_eight_of_polyMoment` (first case of Proposition 4.2).

## Literature inputs (explicit hypotheses)

As in `GaussianApproximation.SparseAssembly`: `BarvinokAt 1 ε₀` (the conclusion of Barvinok (2014),
Corollary 1.5(2), at a threshold `ε₀ > 0`; derived from `HighDimSparseThin.BarvinokApprox` by
`HighDimSparseAssembly.exists_barvinokAt`), and `HighDimSparseThin.PolytopeFacetCount` (a
full-dimensional polytope `conv V ⊆ ℝ^d` is the intersection of at most `card(V)^d` facet
half-spaces with unit normals; stated as a hypothesis here and proved in
`HighDimSparseFacets.polytopeFacetCount`, where the main results are restated without it).
`GaussianApproximation.SparseGrid` restates the main results with neither `BarvinokAt 1 ε₀` nor
`PolytopeFacetCount`.

## Route and deviations

* The proof is that of `HighDimSparseAssembly.multiplierBootstrap_sparseConvex_of_expMoment` with
  Proposition 4.1 under (E.2)
  (`HighDimBootstrapConvex.multiplierBootstrap_simpleConvex_of_polyMoment`) in place of (E.1): the
  case selection `HighDimSparseAssembly.sparse_cases` after truncation to the cube `{‖w‖ ≤ pn³}`,
  the thin sparse slab plus Lemma A.1 for a component without a ball of radius `1/n`, and
  Proposition 4.1 for the componentwise polytope sandwich otherwise. All applications of Proposition
  4.1 use one event, so the bound is uniform over `A^{sp}(s)`. The second case of Step 2 of
  [CCK17]'s proof of Proposition 3.2 (pp. 2337–2338: approximate every component and use the
  emptiness of `⋂_q A_q^{m,−1/n}`), which [CCK17]'s proof of Proposition 4.2 reuses as its own
  second case (p. 2347; its first case, a component without a ball of radius `1/n`, is on pp.
  2346–2347), is not needed: every component of the truncated set is approximated around its own
  ball (`GaussianApproximation.SparseAssembly`). Barvinok's corollary is applied only to compact
  bases (see `GaussianApproximation.SparseAssembly` for the gap this repairs in [CCK17], p. 2347).
* **Cube radius `pn³`** in the sup norm, in place of [CCK17]'s `R = pn^{5/2}` (p. 2317, in the
  proof of Proposition 3.2 on p. 2335, and in the proof of Proposition 4.2 on p. 2346). This is
  a deviation of the proof, not of the statement; it gives the tail `3Bₙ²/n` below.
* **Conditional-law truncation** ([CCK17], p. 2346, a conditional Gaussian maximal inequality on
  the covariance event): on the same event, Proposition 4.1 for the cube (a polytope with `2p`
  one-sparse facets) bounds `P_e(S^{eX} ∉ cube)` by `P(Bη ∉ cube)` plus the rate, and
  `P(Bη ∉ cube) ≤ ∑ⱼ Σⱼⱼ/(pn³)² ≤ 3Bₙ²/n` by Chebyshev's inequality and `Σⱼⱼ ≤ 3Bₙ²` under (E.2)
  with `q ≥ 2` (`gaussPi_cube_tail_le_of_polyMoment`).
* **Hypotheses** are those of Proposition 4.1 under (E.2) in the library's form plus (M.1'') for
  unit vectors with at most `s ≥ 1` nonzero entries: independent centered `Xᵢ`, `BBᵀ = Σ`
  (`P(Bη ∈ ·)` is the law of `S_n^Y`), (E.2) `E (‖Xᵢ‖_∞/Bₙ)^q ≤ 2` with integrability, the
  `k = 2` part of (M.2) as a lower integral (so it presupposes no integrability), `Bₙ ≥ 1`,
  `log p ≥ 1` (so `p ≥ 3`, [CCK17]'s standing assumption), `α ∈ (0, e⁻¹)`. For `0 < q < 2`,
  `D_{n,q}^{(2)}(α) ≥ 1` and (15) is trivial.
* **Constant** `sparseBootConstPoly b s q ε₀` is the library's own; it depends on `b`, `s`, `q` and
  the universal Barvinok threshold `ε₀`, as [CCK17]'s depends on `b`, `s` and `q`.
* The bootstrap law is the Gaussian multiplier law at fixed data `X(ω)` on an explicit
  multiplier space (`gaussPi (Fin n)`); `A` need not be Borel.

## A misprint in [CCK17]

In the proof of Proposition 4.2 (p. 2345), the (E.2) level reads
`Δ̄ₙ = (Bₙ² log(pn) log²(1/α)/n)^{1/2} + Bₙ² log p/(α^{2/q} n^{1−q/2})`; the exponent should be
`1 − 2/q`, as in the proof of Proposition 4.1, case (E.2) (p. 2344: the expectation bound
`n^{−1+2/q} Bₙ² log p` and the choice `t = C((n⁻¹Bₙ² log(pn) log²(1/α))^{1/2}
+ n^{−1+2/q} α^{−2/q} Bₙ²)`). With `1 − q/2` and `q > 2` the reduction "`C₁Δ̄ₙ ≤ b/2`, since
otherwise the assertions are trivial" would fail. The argument here does not use `Δ̄ₙ`.

## Not formalized

* A proof of `BarvinokApprox` (`PolytopeFacetCount` is proved in
  `HighDimSparseFacets.polytopeFacetCount`; `GaussianApproximation.SparseGrid` restates the main
  results with neither `BarvinokAt 1 ε₀` nor `PolytopeFacetCount`).
* (E.2) with `0 < q < 2` and `Bₙ < 1` (outside [CCK17]'s assumption `Bₙ ≥ 1`).
-/

namespace EmpiricalProcess
namespace HighDimSparseBootstrap

open Set Finset MeasureTheory ProbabilityTheory Real HighDimSparseThin HighDimCLTConvex
  HighDimFacetBootstrap HighDimCLTRate HighDimCLTRateApplications HighDimCLT HighDimBootstrap
  HighDimBootstrapMaximal HighDimBootstrapConvex GaussianComparison GaussianComparisonMax
  HighDimSparseAssembly
open scoped Pointwise Matrix ENNReal

/-! ### Proposition 4.2, (15) -/

section Prop42E2

variable {p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

omit [DecidableEq κ] in
/-- `P(‖Bη‖ > pn³) ≤ 3Bₙ²/n` when `BBᵀ = Σ`, under (E.2) with `q ≥ 2` (which gives
`Σⱼⱼ ≤ 3Bₙ²`). -/
lemma gaussPi_cube_tail_le_of_polyMoment (hp0 : 0 < p) (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ}
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq : 2 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2) :
    (gaussPi κ).real {y | B *ᵥ y ∉ {w : Fin p → ℝ | ‖w‖ ≤ p * n ^ 3}} ≤ 3 * (Bn ^ 2 / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hBn0 : 0 < Bn := by linarith
  set R : ℝ := p * n ^ 3 with hR
  have hR0 : 0 < R := by positivity
  have hpop : ∀ j, ∑ l, B j l ^ 2 ≤ 3 * Bn ^ 2 := fun j => by
    have e : ∑ l, B j l ^ 2 = popCov P X j j := by
      rw [← hB j j, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [Matrix.transpose_apply, sq]
    rw [e]
    exact HighDimBootstrap.popCov_diag_le_of_rpow hn hBn0 hq hE2i hE2 j
  refine (gaussPi_norm_mulVec_gt_le B hR0).trans ?_
  calc ∑ j, (∑ l, B j l ^ 2) / R ^ 2 ≤ ∑ _j : Fin p, 3 * Bn ^ 2 / R ^ 2 :=
        Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hpop j) (by positivity)
    _ = p * (3 * Bn ^ 2 / R ^ 2) := by simp
    _ ≤ 3 * (Bn ^ 2 / n) := by
        rw [hR, mul_div_assoc', div_le_iff₀ (by positivity), mul_div_assoc',
          div_mul_eq_mul_div, le_div_iff₀ hn0]
        have hn6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn1 (by norm_num)
        have hpp : (p : ℝ) ≤ (p : ℝ) ^ 2 := le_self_pow₀ hp1 (by norm_num)
        have hB2 : 0 ≤ 3 * Bn ^ 2 := by positivity
        have h := mul_le_mul (mul_le_mul_of_nonneg_right hpp hB2) hn6 (by positivity)
          (by positivity)
        nlinarith [h]

/-- The constant of (15) (the library's own; depends only on `b`, `s`, `q` and Barvinok's
threshold `ε₀`). -/
noncomputable def sparseBootConstPoly (b : ℝ) (s : ℕ) (q ε₀ : ℝ) : ℝ :=
  bootSimpleConvexConstPoly 0 b 1 s q + 8 * s / √b * (√(2 * Real.log 2) + 2)
    + bootSimpleConvexConstPoly 1 b (sparseFacetExponent s) s q + ε₀⁻¹ +
      bootSimpleConvexConstPoly 0 b 2 1 q
    + 6

lemma one_le_sparseBootConstPoly {b : ℝ} (hb : 0 < b) (s : ℕ) (q : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    1 ≤ sparseBootConstPoly b s q ε₀ := by
  unfold sparseBootConstPoly
  have h1 : 1 ≤ bootSimpleConvexConstPoly 0 b 1 s q := le_max_left _ _
  have h2 : 1 ≤ bootSimpleConvexConstPoly 1 b (sparseFacetExponent s) s q := le_max_left _ _
  have h3 : 1 ≤ bootSimpleConvexConstPoly 0 b 2 1 q := le_max_left _ _
  have h4 : 0 ≤ 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) := by positivity
  have h5 : 0 ≤ ε₀⁻¹ := inv_nonneg.2 hε₀.le
  linarith

lemma bootRatePoly_nonneg (hn : 0 < n) {Bn q α : ℝ} (hα : 0 < α) (hL : 0 ≤ Real.log (p * n)) :
    0 ≤ bootRatePoly n p Bn q α := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : 0 < α ^ (2 / q) := Real.rpow_pos_of_pos hα _
  have : 0 < (n : ℝ) ^ (1 - 2 / q) := Real.rpow_pos_of_pos hn0 _
  exact Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _

/-- `D_{n,q}^{(2)}(α) ≥ 1` when `0 < q < 2`, `Bₙ ≥ 1`, `log(pn) ≥ 1` and `α ≤ 1`. -/
lemma one_le_bootRatePoly_of_lt_two (hn : 0 < n) {Bn q α : ℝ} (hBn : 1 ≤ Bn) (hq0 : 0 < q)
    (hq2 : q < 2) (hα : 0 < α) (hα1 : α ≤ 1) (hL : 1 ≤ Real.log (p * n)) :
    1 ≤ bootRatePoly n p Bn q α := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden1 : α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) ≤ 1 := by
    have h1 : α ^ (2 / q) ≤ 1 := Real.rpow_le_one hα.le hα1 (by positivity)
    have h2 : (n : ℝ) ^ (1 - 2 / q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
      rw [sub_nonpos, le_div_iff₀ hq0]; linarith)
    have h3 : 0 ≤ (n : ℝ) ^ (1 - 2 / q) := Real.rpow_nonneg hn0.le _
    have h4 : 0 ≤ α ^ (2 / q) := Real.rpow_nonneg hα.le _
    nlinarith
  have hden0 : 0 < α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
    mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hn0 _)
  unfold bootRatePoly
  refine Real.one_le_rpow ?_ (by norm_num)
  rw [le_div_iff₀ hden0]
  have : 1 ≤ Bn ^ 2 * Real.log (p * n) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hBn) (one_le_pow₀ hL)
  linarith

/-- **[CCK17], Proposition 4.2, (15), p. 2321, over the whole class `A^{sp}(s)`, for `q ≥ 2`**
(multiplier bootstrap, case (E.2)). Let `X₁, …, Xₙ` be independent centered random vectors in
`ℝᵖ` with (E.2) `E (‖Xᵢ‖/Bₙ)^q ≤ 2` (sup norm), `q ≥ 2`, the `k = 2` part of (M.2)
`n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²` (as a lower integral), `Bₙ ≥ 1`, `log p ≥ 1`, (M.1'') with `b > 0` and
`s ≥ 1`, and `BBᵀ = Σ`. Assume Barvinok's approximation at the threshold `ε₀ > 0` and
`PolytopeFacetCount`. For `α ∈ (0, e⁻¹)` there is a measurable event `G` with `P(G) ≥ 1 − α`
(the event of `HighDimBootstrapConvex.multiplierBootstrap_simpleConvex_of_polyMoment`) on which, for
every `s`-sparsely convex `A`,
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C(b, s, q, ε₀) (D_n^{(1)}(α) + D_{n,q}^{(2)}(α))`,
`C = sparseBootConstPoly`. -/
theorem multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) (hp : 1 ≤ Real.log p)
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
        ≤ sparseBootConstPoly b s q ε₀ * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) := by
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_simpleConvex_of_polyMoment hp hX hind h0 B hB hBn
    (by linarith) hE2i hE2 hM22 hα hαe
  refine ⟨G, hGm, hPG, fun ω hω A hA => ?_⟩
  have hp3 := three_le_of_one_le_log hp
  have hp0 : 0 < p := by omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL := one_le_log_mul hp hn
  have hℓ := HighDimFacetBootstrap.one_le_log_inv_of_lt hα hαe
  have hBn0 : 0 < Bn := by linarith
  set D := bootRateExp n p Bn α with hD
  set E := D + bootRatePoly n p Bn q α with hE
  have hD2 : 0 ≤ bootRatePoly n p Bn q α := bootRatePoly_nonneg hn hα (zero_le_one.trans hL)
  have hDE : D ≤ E := by rw [hE]; linarith
  have hDy : 1 ≤ Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hℓ)
  have hDe : D = (Bn ^ 2 / n * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2)) ^ (1 / 6 : ℝ) := by
    rw [hD, bootRateExp]; congr 1; ring
  have hD0 : 0 ≤ D := by rw [hD, bootRateExp]; exact Real.rpow_nonneg (by positivity) _
  have hE0 : 0 ≤ E := hD0.trans hDE
  have hDn : 1 / (n : ℝ) ≤ D := by
    have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hn1
    have hle : 1 / (n : ℝ) * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2)
        ≤ Bn ^ 2 / n * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) hn0.le)
        (by positivity)
    rw [hDe]
    exact (le_rpow_sixth (by positivity) h1 hDy).trans
      (Real.rpow_le_rpow (by positivity) hle (by norm_num))
  have hEn : 1 / (n : ℝ) ≤ E := hDn.trans hDE
  set x : Fin n → Fin p → ℝ := fun i => X i ω with hx
  set R : ℝ := p * n ^ 3 with hR
  have hR0 : 0 < R := by positivity
  set cube : Set (Fin p → ℝ) := {w | ‖w‖ ≤ R} with hcube
  -- Proposition 4.1 on the cube
  have hM1v : ∀ {m : ℕ} (v : Matrix (Fin m) (Fin p) ℝ), (∀ k, (rowSupp v k).card ≤ s) →
      (∀ k, ∑ j, v k j ^ 2 = 1) →
      ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', HighDimCLTConvex.linData v X i ω' k ^ 2 ∂P :=
    fun v hsupp hv1 k => hM1 (v k) (hsupp k) (hv1 k)
  have hmd2 : ((p * 2 : ℕ) : ℝ) ≤ ((p : ℝ) * n) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ p) hn1
    nlinarith [mul_le_mul h h (by positivity) (by positivity)]
  have hcubeb := hG ω hω 0 b 2 (p * 2) 1 (cubeMat p) le_rfl hb (by omega) hmd2 cubeMat_rowSupp
    (abs_le_one_of_sum_sq cubeMat_sq)
    (hM1v (cubeMat p) (fun r => (cubeMat_rowSupp r).trans hs) cubeMat_sq) cube (fun _ => R)
    (polySet_cubeMat hR0.le).subset (fun w hw r => by
      have := ((polySet_cubeMat (p := p) hR0.le).symm.subset hw) r
      simpa using this)
  -- measurability
  have hSc : Continuous fun e : Fin n → ℝ => multStat x e :=
    by unfold multStat; fun_prop
  have hcl : IsClosed cube := isClosed_le continuous_norm continuous_const
  have hmS : MeasurableSet {e : Fin n → ℝ | multStat x e ∈ cube} :=
    (hcl.preimage hSc).measurableSet
  have hmT : MeasurableSet {y : κ → ℝ | B *ᵥ y ∈ cube} :=
    (hcl.preimage (continuous_mulVec B)).measurableSet
  have hcS : (gaussPi (Fin n)).real {e | multStat x e ∉ cube}
      = 1 - (gaussPi (Fin n)).real {e | multStat x e ∈ cube} := by
    rw [← probReal_compl_eq_one_sub hmS]; rfl
  have hcT : (gaussPi κ).real {y | B *ᵥ y ∉ cube}
      = 1 - (gaussPi κ).real {y | B *ᵥ y ∈ cube} := by
    rw [← probReal_compl_eq_one_sub hmT]; rfl
  have htail : (gaussPi κ).real {y | B *ᵥ y ∉ cube} ≤ 3 * (Bn ^ 2 / n) :=
    gaussPi_cube_tail_le_of_polyMoment hp0 hn B hB hBn hq hE2i hE2
  -- the truncated set
  set A' := A ∩ cube with hA'
  set c0 := bootSimpleConvexConstPoly 0 b 1 s q + 8 * s / √b * (√(2 * Real.log 2) + 2) with hc0
  set c1 := bootSimpleConvexConstPoly 1 b (sparseFacetExponent s) s q with hc1
  set c2 := bootSimpleConvexConstPoly 0 b 2 1 q with hc2
  have hk0 : 0 ≤ 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) := by positivity
  have hb00 : 0 ≤ bootSimpleConvexConstPoly 0 b 1 s q := zero_le_one.trans (le_max_left _ _)
  have hc00 : 0 ≤ c0 := by rw [hc0]; linarith
  have hc10 : 0 ≤ c1 := by rw [hc1]; exact zero_le_one.trans (le_max_left _ _)
  have hc20 : 0 ≤ c2 := by rw [hc2]; exact zero_le_one.trans (le_max_left _ _)
  have hε₀' : 0 ≤ ε₀⁻¹ := inv_nonneg.2 hε₀.le
  have hA'b : |(gaussPi (Fin n)).real {e | multStat x e ∈ A'}
      - (gaussPi κ).real {y | B *ᵥ y ∈ A'}| ≤ (c0 + c1 + ε₀⁻¹) * E := by
    by_cases ht : 1 / (3 * (2 * s * (p * n ^ 3)) * n) < ε₀
    · rcases sparse_cases hBar hFac hp3 hn hs hA ht with
        ⟨K', hK', J', hJ', hJ's, hcyl', hball', hsub'⟩ |
        ⟨m, v, c, hm0, hmd, hv1, hsupp, hlow, hup⟩
      · have hbdd : ∀ z ∈ A', ∀ j, |z j| ≤ R := fun z hz j =>
          (Real.norm_eq_abs (z j) ▸ norm_le_pi_norm z j).trans hz.2
        have hε : (0 : ℝ) < 1 / n := by positivity
        obtain ⟨u, hu0, hu1, c, hc⟩ :=
          exists_sparse_slab_of_subset hK' hJ' hcyl' hbdd hε hball' hsub'
        have hsJ : (J'.card : ℝ) ≤ s := by exact_mod_cast hJ's
        have hJ0 : (0 : ℝ) < J'.card := by exact_mod_cast hJ'.card_pos
        have hw : 0 < 8 * (s : ℝ) * (1 / n) := by
          have : (0 : ℝ) < s := hJ0.trans_le hsJ
          positivity
        obtain ⟨hus, hsupp, hv1, hslab, hempty⟩ := sparseSlab_facts hu0 hu1 hJ's c hw
        have hup : A' ⊆ polySet (sparseSlabMat u) ![c + 8 * s * (1 / n), -c] := fun z hz =>
          hslab ⟨(hc z hz).1, (hc z hz).2.trans (by gcongr)⟩
        have hM1s := le_secondMoment_linData_sparseSlabMat hus hu1 hM1
        have hU := hG ω hω 0 b 1 2 s (sparseSlabMat u) le_rfl hb two_pos (two_le_rpow_one hp hn)
          hsupp hv1 hM1s _ ![c + 8 * s * (1 / n), -c] subset_rfl
          (fun w hw k => by simpa using hw k)
        have hX2 := memLp_two_of_polyMoment hX hBn0 hq hE2i
        have hvar : ∀ k, b ≤ ∑ l, (sparseSlabMat u * B) k l ^ 2 := fun k =>
          (hM1s k).trans_eq (sum_mul_sq_eq_linData B hB hX2 (sparseSlabMat u) k).symm
        have hN := gaussPi_mulVec_mem_polySet_le B (sparseSlabMat u) hb hvar hw.le hempty
        simp only [Nat.cast_ofNat] at hN
        have h := (HighDimFacetBootstrap.abs_measureReal_sub_le_of_subset hup).trans
          (add_le_add hU hN)
        refine h.trans ?_
        have e : 8 * (s : ℝ) * (1 / n) / √b * (√(2 * Real.log 2) + 2)
            = 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) * (1 / n) := by ring
        rw [e]
        have h3 := mul_le_mul_of_nonneg_left hEn hk0
        have h4 : 0 ≤ (c1 + ε₀⁻¹) * E := by positivity
        have e2 : (c0 + c1 + ε₀⁻¹) * E = bootSimpleConvexConstPoly 0 b 1 s q * E
            + 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) * E + (c1 + ε₀⁻¹) * E := by
          rw [hc0]; ring
        rw [e2]
        linarith
      · have h := hG ω hω 1 b (sparseFacetExponent s) m s v zero_le_one hb hm0 hmd hsupp
          (abs_le_one_of_sum_sq hv1) (hM1v v hsupp hv1) A' c hlow hup
        refine h.trans ?_
        have h4 : 0 ≤ (c0 + ε₀⁻¹) * E := by positivity
        have e2 : (c0 + c1 + ε₀⁻¹) * E = c1 * E + (c0 + ε₀⁻¹) * E := by ring
        rw [e2]
        linarith
    · push Not at ht
      have htn := barvinok_t_le hn hp0 hs
      have h1 : 1 ≤ ε₀⁻¹ * E := by
        rw [← inv_mul_cancel₀ hε₀.ne']
        exact mul_le_mul_of_nonneg_left (ht.trans (htn.trans hEn)) hε₀'
      refine (HighDimSparseAssembly.abs_measureReal_sub_measureReal_le_one _ _ _ _).trans
        (h1.trans ?_)
      have : 0 ≤ (c0 + c1) * E := by positivity
      linarith [show (c0 + c1 + ε₀⁻¹) * E = (c0 + c1) * E + ε₀⁻¹ * E by ring]
  have hC : sparseBootConstPoly b s q ε₀ = c0 + c1 + ε₀⁻¹ + c2 + 6 := by
    rw [sparseBootConstPoly, hc0, hc1, hc2]
  rw [hC]
  by_cases hBn2 : Bn ^ 2 ≤ n
  · have hx1 : Bn ^ 2 / n ≤ 1 := by rw [div_le_one hn0]; exact hBn2
    have hxD : Bn ^ 2 / n ≤ D := hDe ▸ le_rpow_sixth (by positivity) hx1 hDy
    have hT := abs_measureReal_sub_le_inter (P := gaussPi (Fin n)) (Q := gaussPi κ)
      (S := multStat x) (T := fun y => B *ᵥ y) A cube
    have hcubeb' : |(gaussPi (Fin n)).real {e | multStat x e ∈ cube}
        - (gaussPi κ).real {y | B *ᵥ y ∈ cube}| ≤ c2 * E := by
      have := hcubeb; rw [Nat.cast_one] at this; exact this
    rw [abs_le] at hcubeb'
    refine hT.trans ?_
    have e3 : (c0 + c1 + ε₀⁻¹ + c2 + 6) * E = (c0 + c1 + ε₀⁻¹) * E + c2 * E + 6 * E := by ring
    rw [e3]
    linarith [hcS, hcT, hcubeb'.1, htail, hxD, hA'b]
  · push Not at hBn2
    have hD1 : 1 ≤ D := by
      rw [hDe]
      refine Real.one_le_rpow ?_ (by norm_num)
      have : 1 ≤ Bn ^ 2 / n := by rw [le_div_iff₀ hn0, one_mul]; exact hBn2.le
      nlinarith
    have hc : 0 ≤ c0 + c1 + ε₀⁻¹ + c2 := by positivity
    calc _ ≤ 1 := HighDimSparseAssembly.abs_measureReal_sub_measureReal_le_one _ _ _ _
      _ ≤ (c0 + c1 + ε₀⁻¹ + c2 + 6) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD1.trans hDE) (by linarith)

/-- **[CCK17], Proposition 4.2, (15), p. 2321, over `A^{sp}(s)`, in the paper's range
`q > 0`** (with `Bₙ ≥ 1`): as `multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le`; for
`q < 2`, `D_{n,q}^{(2)}(α) ≥ 1` and the bound holds on the whole space. -/
theorem multiplierBootstrap_sparseConvex_of_polyMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) (hp : 1 ≤ Real.log p)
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
        ≤ sparseBootConstPoly b s q ε₀ * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) := by
  rcases le_or_gt 2 q with hq2 | hq2
  · exact multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le hε₀ hBar hFac hp hX hind h0 B hB
      hBn hq2
      hE2i hE2 hM22 hb hs hM1 hα hαe
  have hp0 : 0 < p := by have := three_le_of_one_le_log hp; omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL := one_le_log_mul hp hn
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hD2 := one_le_bootRatePoly_of_lt_two hn hBn hq hq2 hα hα1 hL
  have hD1 : 0 ≤ bootRateExp n p Bn α := by
    rw [bootRateExp]; exact Real.rpow_nonneg (by positivity) _
  have hC := one_le_sparseBootConstPoly hb s q hε₀
  refine ⟨univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun ω _ A _ => ?_⟩
  exact (HighDimSparseAssembly.abs_measureReal_sub_measureReal_le_one _ _ _ _).trans
    (one_le_mul_of_one_le_of_one_le hC (by linarith))

end Prop42E2

/-! ### Remark 4.2 for Proposition 4.2, (15) -/

section Remark42

open Filter

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- **[CCK17], Remark 4.2, pp. 2319–2320, for Proposition 4.2 under (E.2), over all of
`A^{sp}(s)`.** On one probability space, let `X^{(n)}₁, …, X^{(n)}ₙ` satisfy, for all large `n`,
the hypotheses of `multiplierBootstrap_sparseConvex_of_polyMoment` (fixed `b`, `s`, `q > 0`,
Barvinok threshold `ε₀`) with summable levels `αₙ ∈ (0, e⁻¹)` (for instance
`HighDimFacetBootstrap.bootstrapLevel`). Then almost surely, for all large `n`, simultaneously for
every `s`-sparsely convex `A`,
`|P_e(S^{eX} ∈ A) − P(B^{(n)}η ∈ A)| ≤ C(b, s, q, ε₀) (D_n^{(1)}(αₙ) + D_{n,q}^{(2)}(αₙ))`. -/
theorem multiplierBootstrap_sparseConvex_ae_of_polyMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀)
    (hFac : PolytopeFacetCount) {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : 0 < q)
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
  HighDimFacetBootstrap.ae_eventually_of_summable hsum (h.mono fun _ ⟨hp, hX, hind, h0, hB, hBn,
    hE2i, hE2, hM22, hM1, hα, hαe⟩ =>
      multiplierBootstrap_sparseConvex_of_polyMoment hε₀ hBar hFac hp hX hind h0 _ hB hBn hq hE2i
        hE2 hM22
        hb hs hM1 hα hαe)

end Remark42

/-! ### Non-vacuity -/

section Examples

variable (n p : ℕ)

/-- **Non-vacuity of `multiplierBootstrap_sparseConvex_of_polyMoment` with `s = 1`.** Rademacher
data (`Σ = B = I`, `b = 1`, `Bₙ = 2`, `q = 4`): on a measurable event of probability at least
`1 − α`, every `1`-sparsely convex set (for instance every rectangle,
`HighDimSparseAssembly.isSparselyConvex_box`) satisfies the bound. -/
theorem radGaussCopy_multiplierBootstrap_sparseConvex_of_polyMoment (hn : 0 < n)
    (hp : 1 ≤ Real.log p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) {α : ℝ}
    (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ A : Set (Fin p → ℝ), IsSparselyConvex 1 A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly 1 1 4 ε₀ * (bootRateExp n p 2 α + bootRatePoly n p 2 4 α) := by
  obtain ⟨hX, hind, hX1, hB, -, -, hi4, hM22⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_four n p
  exact multiplierBootstrap_sparseConvex_of_polyMoment hε₀ hBar hFac hp hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 4)
    hE2i hE2 (lintegral_fourth_le_of_integral hi4 hM22) one_pos le_rfl
    (one_le_secondMoment_dotProduct_radGaussCopyVec n p hn 1) hα hαe

/-- **Non-vacuity of `multiplierBootstrap_sparseConvex_of_polyMoment` with `s = 2`.** The design of
`radGaussCopy_multiplierBootstrap_sparseConvex_of_polyMoment` with (M.1'') for `s = 2`
(`HighDimSparseAssembly.one_le_secondMoment_dotProduct_radGaussCopyVec`): on a measurable event of
probability at least `1 − α`, the bound holds for every disc cylinder `{z : z_{j₀}² + z_{j₁}² ≤ r²}`
(`2`-sparsely convex by `HighDimSparseAssembly.isSparselyConvex_disc`; not a polytope). -/
theorem radGaussCopy_multiplierBootstrap_sparseConvex_disc_of_polyMoment (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀)
    (hFac : PolytopeFacetCount) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ (j₀ j₁ : Fin p) (r : ℝ),
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e
            ∈ {z : Fin p → ℝ | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y
            ∈ {z : Fin p → ℝ | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}|
        ≤ sparseBootConstPoly 1 2 4 ε₀ * (bootRateExp n p 2 α + bootRatePoly n p 2 4 α) := by
  obtain ⟨hX, hind, hX1, hB, -, -, hi4, hM22⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_four n p
  obtain ⟨G, hGm, hPG, hG⟩ :=
      multiplierBootstrap_sparseConvex_of_polyMoment hε₀ hBar hFac hp hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 4)
    hE2i hE2 (lintegral_fourth_le_of_integral hi4 hM22) one_pos (by norm_num : 1 ≤ 2)
    (one_le_secondMoment_dotProduct_radGaussCopyVec n p hn 2) hα hαe
  exact ⟨G, hGm, hPG, fun ω hω j₀ j₁ r => hG ω hω _ (isSparselyConvex_disc j₀ j₁ r)⟩

end Examples

section RadSeqExample

open Filter Topology HighDimCLTConvexTrunc

/-- The Rademacher sequence satisfies (E.2) with `Bₙ = 2`, `q = 8`, and the lower-integral form
of (M.2) with `k = 2`. -/
lemma radSeq_polyMoment_eight {n p : ℕ} (hn : 0 < n) :
    (∀ i, Integrable (fun ω => (‖radSeqVec n p i ω‖ / 2) ^ (8 : ℝ)) (radSeqMeasure p)) ∧
    (∀ i, ∫ ω, (‖radSeqVec n p i ω‖ / 2) ^ (8 : ℝ) ∂radSeqMeasure p ≤ 2) ∧
    (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖radSeqVec n p i ω j‖ₑ ^ 4 ∂radSeqMeasure p
      ≤ ENNReal.ofReal (2 ^ 2)) := by
  have mp := measurePreserving_radSeqVec n p
  obtain ⟨hb, -, -, -, -, -⟩ := rademacher_design_facts mp
  obtain ⟨-, -, hM22⟩ := radSeq_polyMoment_four (p := p) hn
  have hX := fun i => (mp i).measurable
  have hbd : ∀ i, ∀ᵐ ω ∂radSeqMeasure p, ‖(‖radSeqVec n p i ω‖ / 2) ^ (8 : ℝ)‖ ≤ 1 :=
    fun i => by
      filter_upwards [hb i] with ω hω
      have h0 : 0 ≤ ‖radSeqVec n p i ω‖ / 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
      exact Real.rpow_le_one h0 (by linarith) (by norm_num)
  refine ⟨fun i => Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i), fun i => ?_, hM22⟩
  have h := norm_integral_le_of_norm_le_const (hbd i)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (by norm_num))

/-- With `Bₙ = 2`, `q = 8` and `αₙ = n⁻¹ (log n)⁻²`, `C (D_n^{(1)}(αₙ) + D_{n,8}^{(2)}(αₙ)) → 0`
for fixed `p ≥ 1`. -/
theorem tendsto_rate_eight (p : ℕ) (hp : 1 ≤ p) (C : ℝ) :
    Tendsto (fun n => C *
      (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n)))
      atTop (𝓝 0) := by
  have h := ((tendsto_bootRateExp_bootstrapLevel_const p hp).add
    (tendsto_bootRatePoly_bootstrapLevel_const p hp)).const_mul C
  rwa [add_zero, mul_zero] at h

/-- `(Bₙ² log⁷(pn)/n)^{1/6} → 0` for `Bₙ = 2` and fixed `p ≥ 1`. -/
lemma tendsto_cltRateExp_const (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n => HighDimBootstrap.cltRateExp n p 2) atTop (𝓝 0) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 7 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hp0)
  have h2 := h1.const_mul (4 * (p : ℝ))
  rw [mul_zero] at h2
  have h0 : Tendsto (fun n : ℕ => (2 : ℝ) ^ 2 * Real.log (p * n) ^ 7 / n) atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply, one_mul, add_zero]
    field_simp
    ring
  have h := h0.rpow_const (p := (1 / 6 : ℝ)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h
  exact h

/-- The right-hand side of the empirical-bootstrap example: with `Bₙ = 2`, `q = 8`,
`C ((Bₙ² log⁷(pn)/n)^{1/6} + D_{n,8}^{(2)}(αₙ)) → 0` for fixed `p ≥ 1`. -/
theorem tendsto_rateEB_eight (p : ℕ) (hp : 1 ≤ p) (C : ℝ) :
    Tendsto (fun n => C * (HighDimBootstrap.cltRateExp n p 2
      + bootRatePoly n p 2 8 (bootstrapLevel n))) atTop (𝓝 0) := by
  have h :=
      ((tendsto_cltRateExp_const p hp).add
        (tendsto_bootRatePoly_bootstrapLevel_const p hp)).const_mul C
  rwa [add_zero, mul_zero] at h

/-- (M.1'') for every `s` for the first `n` vectors of one infinite Rademacher sequence:
`n⁻¹ ∑ᵢ E (uᵀXᵢ)² = ∑ⱼ uⱼ² = 1` for every unit `u`. -/
lemma one_le_secondMoment_dotProduct_radSeqVec {n p : ℕ} (hn : 0 < n) (s : ℕ) :
    ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s → ∑ j, u j ^ 2 = 1 →
      1 ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ radSeqVec n p i ω) ^ 2 ∂radSeqMeasure p := by
  intro u _ hu
  obtain ⟨-, -, -, -, hq, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [hq, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [inv_mul_cancel₀ hn']

private theorem radSeq_eight_input1 (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᶠ n in atTop, 1 ≤ Real.log p ∧ (∀ i, Measurable (radSeqVec n p i)) ∧ iIndepFun (radSeqVec n p) (radSeqMeasure p) ∧
      (∀ i j, ∫ ω, radSeqVec n p i ω j ∂(radSeqMeasure p) = 0) ∧
      (∀ j k, ((1 : Matrix (Fin p) (Fin p) ℝ) * ((1 : Matrix (Fin p) (Fin p) ℝ)).transpose) j k = popCov (radSeqMeasure p) (radSeqVec n p) j k) ∧ 1 ≤ (2 : ℝ) ∧
      (∀ i, Integrable (fun ω => (‖radSeqVec n p i ω‖ / (2 : ℝ)) ^ (8 : ℝ)) (radSeqMeasure p)) ∧
      (∀ i, ∫ ω, (‖radSeqVec n p i ω‖ / (2 : ℝ)) ^ (8 : ℝ) ∂(radSeqMeasure p) ≤ 2) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖radSeqVec n p i ω j‖ₑ ^ 4 ∂(radSeqMeasure p) ≤ ENNReal.ofReal ((2 : ℝ) ^ 2)) ∧
      (∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ 2 →
        ∑ j, u j ^ 2 = 1 → 1 ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ radSeqVec n p i ω) ^ 2 ∂(radSeqMeasure p)) ∧
      0 < bootstrapLevel n ∧ bootstrapLevel n < rexp (-1) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : 0 < n := by omega
  obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
  obtain ⟨hB, -, -, -, -⟩ :=
    rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
  obtain ⟨hE2i, hE2, hM22⟩ := radSeq_polyMoment_eight (p := p) hn0
  exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable,
    iIndepFun_radSeqVec n p, h0, hB, by norm_num, hE2i, hE2, hM22,
    one_le_secondMoment_dotProduct_radSeqVec hn0 2, bootstrapLevel_mem hn⟩

private theorem radSeq_sparse_all_eight (p : ℕ) (hp : 1 ≤ Real.log p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) :
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ A : Set (Fin p → ℝ), IsSparselyConvex 2 A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly 1 2 8 ε₀ *
          (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n)) :=
  multiplierBootstrap_sparseConvex_ae_of_polyMoment (P := radSeqMeasure p) (κ := fun _ => Fin p)
    (p := fun _ => p) (b := 1) (s := 2) (q := 8) hε₀ hBar hFac one_pos (by decide) (by norm_num)
    (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ))
    (fun _ => 2) bootstrapLevel summable_bootstrapLevel (radSeq_eight_input1 p hp)

/-- **Non-trivial non-vacuity of `multiplierBootstrap_sparseConvex_ae_of_polyMoment` with `s = 2`**:
the first `n` vectors of one infinite Rademacher sequence in `ℝᵖ` (`log p ≥ 1`, `Σ = B = I`,
`b = 1`, `Bₙ = 2`, `q = 8`, `αₙ = n⁻¹ (log n)⁻²`): almost surely, for all large `n` and every
disc cylinder `{z : z_{j₀}² + z_{j₁}² ≤ r²}`, the bound of (15) holds, and the bound tends
to `0`. -/
theorem radSeq_multiplierBootstrap_sparseConvex_disc_ae_of_polyMoment (p : ℕ) (hp : 1 ≤ Real.log p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) :
    (∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ (j₀ j₁ : Fin p) (r : ℝ),
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e
            ∈ {z : Fin p → ℝ | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y
            ∈ {z : Fin p → ℝ | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}|
        ≤ sparseBootConstPoly 1 2 8 ε₀
          * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n))) ∧
    Tendsto (fun n => sparseBootConstPoly 1 2 8 ε₀
      * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n))) atTop
        (𝓝 0) := by
  have hp1 : 1 ≤ p := le_trans (by decide) (three_le_of_one_le_log hp)
  refine And.intro ?_ (tendsto_rate_eight p hp1 (sparseBootConstPoly 1 2 8 ε₀))
  exact (radSeq_sparse_all_eight p hp hε₀ hBar hFac).mono fun ω hω =>
    hω.mono fun n hn j₀ j₁ r => hn _ (isSparselyConvex_disc j₀ j₁ r)

/-- **Non-trivial non-vacuity of
`HighDimFacetBootstrap.multiplierBootstrap_simpleConvex_ae_of_polyMoment` (Proposition 4.1, Remark
4.2)** with `q = 8`: the design of
`HighDimFacetBootstrap.radSeq_multiplierBootstrap_ae_of_polyMoment` with `q = 8` in place of
`q = 4`. The bound holds almost surely for all large `n`, and it tends to `0`. -/
theorem radSeq_multiplierBootstrap_simpleConvex_ae_eight_of_polyMoment (p : ℕ) (hp : 1 ≤ Real.log p)
    :
    (∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 ≤ a →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ bootSimpleConvexConstPoly a 1 1 1 8
          * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n))) ∧
    ∀ a : ℝ, Tendsto (fun n => bootSimpleConvexConstPoly a 1 1 1 8
      * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n))) atTop
        (𝓝 0) := by
  have hp0 : 0 < p := by have := three_le_of_one_le_log hp; omega
  refine ⟨?_, fun a => tendsto_rate_eight p hp0 _⟩
  have key := multiplierBootstrap_simpleConvex_ae_of_polyMoment (P := radSeqMeasure p)
    (κ := fun _ => Fin p) (p := fun _ => p) (fun n => radSeqVec n p)
    (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ => 2) bootstrapLevel
    (by norm_num : (0 : ℝ) < 8) summable_bootstrapLevel (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : 0 < n := by omega
      obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, -, -, -, -⟩ := rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
      obtain ⟨hE2i, hE2, hM22⟩ := radSeq_polyMoment_eight (p := p) hn0
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable,
        iIndepFun_radSeqVec n p, h0, hB, by norm_num, hE2i, hE2, hM22, bootstrapLevel_mem hn⟩)
  filter_upwards [key] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  intro a ha A c hlow hup
  obtain ⟨-, -, -, -, hM1⟩ := rademacher_design_moments hn1 (measurePreserving_radSeqVec n p)
  have hM1' : ∀ k : Fin p, (1 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω',
      linData (1 : Matrix (Fin p) (Fin p) ℝ) (radSeqVec n p) i ω' k ^ 2 ∂radSeqMeasure p := by
    rw [linData_one]; exact hM1
  simpa using hn a 1 1 p 1 1 ha one_pos hp0 (radGaussCopy_le_rpow_one n p hn1)
    rowSupp_one_card_le abs_one_apply_le hM1' A c hlow hup

/-- **Non-trivial non-vacuity of `HighDimCLTConvexTrunc.multiplierBootstrap_rect_ae_of_polyMoment`
(Corollary 4.2, Remark 4.2)** with `q = 8`: the design of
`HighDimCLTConvexTrunc.radSeq_multiplierBootstrap_rect_ae_of_polyMoment` with `q = 8` in place of
`q = 4`. The bound holds almost surely for all large `n`, and it tends to `0`. -/
theorem radSeq_multiplierBootstrap_rect_ae_eight_of_polyMoment (p : ℕ) (hp : 1 ≤ Real.log p) :
    (∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat (fun i => radSeqVec n p i ω) e j
          ∧ multStat (fun i => radSeqVec n p i ω) e j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
          ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ multBootConstPoly 1 8
          * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n))) ∧
    Tendsto (fun n => multBootConstPoly 1 8
      * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n))) atTop
        (𝓝 0) :=
  ⟨multiplierBootstrap_rect_ae_of_polyMoment (P := radSeqMeasure p) (κ := fun _ => Fin p)
      (p := fun _ => p)
    (fun n => radSeqVec n p) (fun _ => 1) (fun _ => 2) bootstrapLevel one_pos
    (by norm_num : (0 : ℝ) < 8) summable_bootstrapLevel (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : 0 < n := by omega
      obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, -, -, -, hM1⟩ :=
        rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
      obtain ⟨hE2i, hE2, hM22⟩ := radSeq_polyMoment_eight (p := p) hn0
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable,
        iIndepFun_radSeqVec n p, h0, hB, hM1, by norm_num, hE2i, hE2, hM22,
        bootstrapLevel_mem hn⟩),
    tendsto_rate_eight p (by have := three_le_of_one_le_log hp; omega) _⟩

/-- **Non-trivial non-vacuity of `HighDimCLTConvexTrunc.empBootstrap_rect_ae_of_polyMoment`
(Proposition 4.3, Remark 4.2)** with `q = 8`: the design of
`HighDimCLTConvexTrunc.radSeq_empBootstrap_rect_ae_of_polyMoment` with `q = 8` in place of `q = 4`.
The bound holds almost surely for all large `n`, and it tends to `0`. -/
theorem radSeq_empBootstrap_rect_ae_eight_of_polyMoment (p : ℕ) (hp : 1 ≤ Real.log p) :
    (∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a c : Fin p → ℝ,
      |(ebMeasure (fun i => radSeqVec n p i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
            ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ HighDimBootstrap.empBootConstPoly 1 8 3
          * (HighDimBootstrap.cltRateExp n p 2 + bootRatePoly n p 2 8 (bootstrapLevel n))) ∧
    Tendsto (fun n => HighDimBootstrap.empBootConstPoly 1 8 3
      * (HighDimBootstrap.cltRateExp n p 2 + bootRatePoly n p 2 8 (bootstrapLevel n))) atTop
      (𝓝 0) :=
  ⟨empBootstrap_rect_ae_of_polyMoment (P := radSeqMeasure p) (κ := fun _ => Fin p) (p := fun _ => p)
    (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ => 2) one_pos
    (by norm_num : (0 : ℝ) < 8) (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, -, -, -, hM1⟩ :=
        rademacher_design_moments hn (measurePreserving_radSeqVec n p)
      obtain ⟨hE2i, hE2, hM22⟩ := radSeq_polyMoment_eight (p := p) hn
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable,
        iIndepFun_radSeqVec n p, h0, hB, hM1, by norm_num, hE2i, hE2,
        HighDimBootstrap.lintegral_third_le_of_integral radSeq_integrable_abs_cube
          (rademacher_design_third hn (measurePreserving_radSeqVec n p)), hM22⟩),
    tendsto_rateEB_eight p (by have := three_le_of_one_le_log hp; omega) _⟩

private theorem radSeq_eight_input2 (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᶠ n in atTop, 1 ≤ Real.log p ∧ (∀ i, Measurable (radSeqVec n p i)) ∧ iIndepFun (radSeqVec n p) (radSeqMeasure p) ∧
      (∀ i j, ∫ ω, radSeqVec n p i ω j ∂(radSeqMeasure p) = 0) ∧
      (∀ j k, ((1 : Matrix (Fin p) (Fin p) ℝ) * ((1 : Matrix (Fin p) (Fin p) ℝ)).transpose) j k = popCov (radSeqMeasure p) (radSeqVec n p) j k) ∧ 1 ≤ (2 : ℝ) ∧
      (∀ i, Integrable (fun ω => (‖radSeqVec n p i ω‖ / (2 : ℝ)) ^ (8 : ℝ)) (radSeqMeasure p)) ∧
      (∀ i, ∫ ω, (‖radSeqVec n p i ω‖ / (2 : ℝ)) ^ (8 : ℝ) ∂(radSeqMeasure p) ≤ 2) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖radSeqVec n p i ω j‖ₑ ^ 4 ∂(radSeqMeasure p) ≤ ENNReal.ofReal ((2 : ℝ) ^ 2)) ∧
      0 < bootstrapLevel n ∧ bootstrapLevel n < rexp (-1) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : 0 < n := by omega
  obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
  obtain ⟨hB, -, -, -, -⟩ := rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
  obtain ⟨hE2i, hE2, hM22⟩ := radSeq_polyMoment_eight (p := p) hn0
  exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable,
    iIndepFun_radSeqVec n p, h0, hB, by norm_num, hE2i, hE2, hM22, bootstrapLevel_mem hn⟩

/-- **Non-trivial non-vacuity of `HighDimCLTConvexTrunc.multiplierBootstrap_noBall_ae_of_polyMoment`
(first case of Proposition 4.2, Remark 4.2)** with `q = 8`: the design and the sets of
`HighDimCLTConvexTrunc.radSeq_multiplierBootstrap_noBall_ae` (its (E.2) part) with `q = 8` in
place of `q = 4`: `A = {z : |z_{j₀}| ≤ ε/4, ‖z‖ ≤ 1}` inside the thin slab
`{z : |z_{j₀}| ≤ ε/4}`. The rate term of the bound tends to `0`. -/
theorem radSeq_multiplierBootstrap_noBall_ae_eight_of_polyMoment (p : ℕ) [NeZero p]
    (hp : 1 ≤ Real.log p) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    (∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}|
        ≤ bootSimpleConvexConstPoly 0 1 1 (1 : ℕ) 8
            * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n))
          + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2)) ∧
    Tendsto (fun n => bootSimpleConvexConstPoly 0 1 1 (1 : ℕ) 8
      * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 8 (bootstrapLevel n))) atTop
        (𝓝 0) := by
  intro j₀
  refine ⟨?_, tendsto_rate_eight p (by have := three_le_of_one_le_log hp; omega) _⟩
  have k2 :=
      multiplierBootstrap_noBall_ae_of_polyMoment (P := radSeqMeasure p) (κ := fun _ => Fin p)
    (p := fun _ => p) (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ))
    (fun _ => 2) bootstrapLevel (by norm_num : (2 : ℝ) ≤ 8) summable_bootstrapLevel
      (radSeq_eight_input2 p hp)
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

end RadSeqExample

end HighDimSparseBootstrap
end EmpiricalProcess
