/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.BootstrapMaximal

/-!
# Proposition 4.3 of [CCK17]: the empirical bootstrap for hyperrectangles

Continuation of `EmpiricalProcess.GaussianApproximation.BootstrapMaximal` (Corollary 4.2 and the
covariance events) and `EmpiricalProcess.GaussianApproximation.Bootstrap` (Theorem 4.2 at fixed
data). Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: standing assumption `n ≥ 4`, `p ≥ 3`, p. 2312;
(M.1), (M.2), (E.1), (E.2) and `D_n^{(1)} = (Bₙ² log⁷(pn)/n)^{1/6}`,
`D_{n,q}^{(2)} = (Bₙ² log³(pn)/n^{1-2/q})^{1/3}` in (9), p. 2314; `D_n^{(1)}(α)`,
`D_{n,q}^{(2)}(α) = (Bₙ² log³(pn)/(α^{2/q} n^{1-2/q}))^{1/3}`, p. 2319; §4.2 (`X*ᵢ`, `S^{X*}_n`,
`ρ^{EB}_n`, `L̂ₙ`, `M̂_{n,X}(φ)`, `M̂_{n,Y}(φ)`) and Theorem 4.2, pp. 2321–2322; Proposition 4.3
(`α ∈ (0, e⁻¹)`, `log(1/α) ≤ K log(pn)`, (16) under (E.1) with `C = C(b, K)`, (17) under (E.2)
with `C = C(b, q, K)`), p. 2322; Lemmas E.3 and E.4 (maximal and deviation inequalities for
nonnegative summands) and Lemma E.5, pp. 2339–2340, proof of Lemma E.4, pp. 2340–2341; proof of
Theorem 4.2, p. 2347; proof of Proposition 4.3 with the reduction (41)
`Bₙ² log⁷(pn) ≤ cn`, case (E.1), pp. 2347–2349, case (E.2) with (42), pp. 2349–2350.

## Main results

1. **Deterministic control by truncation** (`centeredData_third_le`, `centeredData_le_of_trunc`):
   `L̂ₙ = maxⱼ n⁻¹ ∑ᵢ |xᵢⱼ − x̄ⱼ|³ ≤ 8 maxⱼ n⁻¹ ∑ᵢ |xᵢⱼ|³` ([CCK17], p. 2347), and with a
   truncation level `s`, if `W_s = ∑ᵢ ‖xᵢ‖ 1{‖xᵢ‖ > s} ≤ T` and the truncated cubic means
   `n⁻¹ ∑ᵢ min(|xᵢⱼ|, s)³` are at most `A`, then `L̂ₙ ≤ 8 (A + T³/n)` and
   `maxᵢ ‖xᵢ − x̄‖ ≤ 2 (s + T)`.
2. **The role of Lemmas E.3–E.4** (`measure_exists_truncCube_gt_le`,
   `one_sub_le_measureReal_centeredData_trunc`): Bernstein's inequality for the truncated cubes
   (bounded by `s³`, second moments at most `s³ E|Xᵢⱼ|³`) and a union bound; with a bound on
   `P(W_s > T)` this gives `L̂ₙ ≤ 8 (B + t + T³/n)` with high probability.
   Under (E.1): `one_sub_le_measureReal_centeredData_of_expMoment` (level `thirdLevelExp`, Chernoff
   bound for `W_s`); under (E.2): `one_sub_le_measureReal_centeredData_of_polyMoment` (level
   `thirdLevelPoly`; all `‖Xᵢ‖ ≤ B (8n/α)^{1/q}` with probability `≥ 1 − α/4`). Each holds with
   probability `≥ 1 − α/2` on an explicit measurable event, which also bounds `maxᵢ ‖Xᵢ − X̄‖`.
3. **The tail term `M̂ₙ(φ)` on the bootstrap space** (`tailMoment_ebVec_zero_eq_zero`,
   `tailMoment_ebVec_one_le`, `tailSum_ebMeasure_le`): the bootstrap-draw part `M̂_{n,X}`
   vanishes when `maxᵢ ‖xᵢ − x̄‖` is below the threshold `√n/(4φ log p)`; the Gaussian part
   `M̂_{n,Y}` is bounded through the exponential moments of `N(0, Σ̂)` when `Σ̂ⱼⱼ ≤ v`.
4. **The fixed-data step** (`empBootstrap_rect_le_of_bounds`): Theorem 4.2
   (`HighDimBootstrap.abs_empBootstrap_sub_gaussian_le`) with a general level `L ≥ 32 Bₙ` and a
   bound `R` on the centered data with `R³ log p ≤ κ c₀ L n`, giving
   `5K'² (((c₀L)² log⁷ p/n)^{1/6} + 324 D_n^{(1)}) + (multiplier error)`.
5. **[CCK17], Proposition 4.3 in the paper's form.** For `α ∈ (0, e⁻¹)` with
   `log(1/α) ≤ K log(pn)`, there is a measurable event `G` with `P(G) ≥ 1 − α` on which, for
   every rectangle, `|P*(S^{X*} ∈ [a, c]) − P(Bη ∈ [a, c])|` is at most
   `empBootConstExp b K · D_n^{(1)}` under (E.1) and (M.1)–(M.2) (`empBootstrap_rect_of_expMoment`),
   and `empBootConstPoly b q K · (D_n^{(1)} + D_{n,q}^{(2)}(α))` under (E.2), any `q > 0`, and
   (M.1)–(M.2) (`empBootstrap_rect_of_polyMoment`).
6. **Non-vacuity** (`radGaussCopy_empBootstrap_of_expMoment`,
   `radGaussCopy_empBootstrap_of_polyMoment`): Rademacher data (`Σ = B = I`, `b = 1`, `Bₙ = 2`,
   `q = 4`, `K = log(1/α)`) satisfy every hypothesis of item 5, for all `n ≥ 1`, `log p ≥ 1`,
   `α ∈ (0, e⁻¹)`.

## Deviations and conventions (the library's own)

* **Lemmas E.3–E.5 are not formalized; they are replaced, not assumed.** [CCK17] bound
  `E maxⱼ n⁻¹ ∑ᵢ |Xᵢⱼ|³` by Lemma E.3 (Lemma 9 of their reference [20]) and its deviation by
  Lemma E.4 (proved through Lemma E.5 and the Hoffmann-Jørgensen inequality). Here the
  cubes are truncated at `‖Xᵢ‖ ≤ s`; the truncated cubes are bounded by `s³` with variance at
  most `s³ E|Xᵢⱼ|³`, so Bernstein's inequality (van der Vaart and Wellner, Lemma 2.2.10,
  proved in `EmpiricalProcess.Maximal.Bernstein`) plus a union bound give the deviation
  `√(2s³Bℓ/n) + 2s³ℓ/n ≤ B/2 + 3s³ℓ/n`, `ℓ = log(8p/α)`; the exceedance sum is controlled as in
  `GaussianApproximation.BootstrapMaximal` (Chernoff under (E.1), `s = 2B log(2pn)`; Markov and a
  union bound under (E.2), `s = B (8n/α)^{1/q}`). The resulting levels are [CCK17]'s `Lₙ = CBₙ`
  under (E.1) (`thirdLevelExp ≤ 32Bₙ` under (41), `thirdLevelExp_le`) and
  `Lₙ = C(Bₙ + Bₙ³ n^{-1+3/q} α^{-3/q} log(pn))` under (E.2) (`thirdLevelPoly_le`; [CCK17] have
  `log p`, the difference is absorbed by `log(1/α) ≤ K log(pn)`). No literature result enters
  as a hypothesis.
* **The Gaussian tail term is bounded, not shown to vanish.** [CCK17] assert
  `P(M̂_{n,Y}(φₙ) > 0) ≤ α/3` in case (E.1), p. 2348, and `P(M̂_{n,Y}(φₙ) > 0) ≤ α/2` in case
  (E.2), p. 2349. But `M̂_{n,Y}(φₙ)` is a truncated third moment of the conditional law
  `N(0, Σ̂)`, which has unbounded support whenever `Σ̂ ≠ 0`, so `M̂_{n,Y}(φₙ) > 0` on the
  covariance event (`Σ̂ⱼⱼ ≥ b/2`). The gap is repairable: Theorem 4.2 needs only an upper bound
  on `M̂ₙ(φₙ)`, and the rate is unchanged. Here, on the covariance
  event (`Σ̂ⱼⱼ ≤ 6Bₙ²`), `M̂_{n,Y}(φₙ) ≤ 192 (3Bₙ)³ p e^{−T/(6Bₙ)}` with `T` the threshold
  (`tailMoment_ebVec_one_le`), which is at most `5184 Bₙ · Bₙ² log⁷(pn)/n` by (41)
  (`HighDimCLT.mul_exp_neg_le_of_small`); its contribution to Theorem 4.2 is then
  `≤ 324 Bₙ² log⁷(pn)/n ≤ 324 D_n^{(1)}`. The rate is unchanged.
* **Splitting of `α`.** The covariance event of Corollary 4.2 is taken at level `α/2`
  (`one_sub_le_measureReal_empCov_dev_of_expMoment`/`_of_polyMoment`), the event for `L̂ₙ` and the
  centered data at `α/2` (internally `α/4 + α/4`); [CCK17] use `α/6` pieces. The multiplier term
  `D_n^{(1)}(α/2)` is converted to `D_n^{(1)}` through `log(2/α) ≤ 2K log(pn)`, and
  `D_{n,q}^{(2)}(α/2) ≤ 2^{1/3} D_{n,q}^{(2)}(α)` for `q ≥ 2`.
* **Hypotheses.** As in `GaussianApproximation.BootstrapMaximal`: `X₁, …, Xₙ` independent, centered,
  not necessarily identically distributed; `B` any matrix with `BBᵀ = Σ` (so `Bη =ᵈ S^Y`); closed
  rectangles with finite endpoints ([CCK17]'s `A^{re}`, (4), p. 2312, allows endpoints `±∞`;
  the extension to `A^{re}` by continuity of measure is
  `EmpiricalProcess.GaussianApproximation.RectExtended`, `empBootstrap_rect_extRect_of_expMoment`,
  `empBootstrap_rect_extRect_of_polyMoment`); `Bₙ ≥ 1` (as [CCK17], p. 2314) and `log p ≥ 1`, i.e.
  `p ≥ 3` ([CCK17], p. 2312, also assume `n ≥ 4`; here `n ≥ 1`). Under (E.1) both parts of (M.2)
  are Bochner-integral bounds, the integrability of `|Xᵢⱼ|³`, `Xᵢⱼ⁴` being derived from (E.1);
  under (E.2) both parts of (M.2) are lower-integral bounds, so no integrability is presupposed.
  `K` is unrestricted (`K > 0` follows from `α < e⁻¹`).
* **Range of `q`.** `empBootstrap_rect_of_polyMoment` covers [CCK17]'s full range `q > 0`: for
  `q < 2`, `D_{n,q}^{(2)}(α) ≥ 1` and the claim is trivial; the proof for `q ≥ 2` has no further
  restriction (unlike Proposition 2.1, no `q ≥ 3` step is used).
* **Reductions (41)–(42).** As in [CCK17], outside the regime
  `Bₙ² log⁷(pn)/n ≤ c(b, K)` (and, under (E.2), `D_{n,q}^{(2)}(α)³ ≤ c'(b, q)`) the bound
  exceeds `1` and the event is `univ`. The levels `c(b, K) = empBootSmallExp b K`,
  `empBootSmallPoly b K`, `empBootSmallPolyTail b q` are explicit.
* **The bootstrap probability** `P*(S^{X*} ∈ ·)` is computed on the bootstrap space
  `HighDimBootstrap.ebMeasure` at the data `X(ω)` (draws from the centered empirical law); its
  identification with a conditional probability on a joint space is not formalized (as in
  `GaussianApproximation.Bootstrap`).
* **Constants** (`thirdLevelExp`, `thirdLevelPoly`, `centeredBoundExp`, `empBootSmallExp`,
  `empBootSmallPoly`, `empBootSmallPolyTail`, `empBootConstExp b K`, `empBootConstPoly b q K`, and
  the numerical constants `8`, `16`, `24`, `32`, `324`, `589824`) are the library's own; [CCK17]
  assert constants depending only on `b` and `K` (and `q`). They are explicit functions of these
  parameters.

## Not formalized

* Lemmas E.3–E.5 themselves (they are not needed).
* The identification of `ebMeasure` with the conditional law given the data on a joint space.
  The almost-sure version (Remark 4.2) of `empBootstrap_rect_of_expMoment` is
  `HighDimFacetBootstrap.empBootstrap_rect_ae_of_expMoment`.
-/

namespace EmpiricalProcess
namespace HighDimBootstrap

open MeasureTheory ProbabilityTheory Real Set GaussianComparison GaussianComparisonMax HighDimCLT
  HighDimCLTRate HighDimCLTRateApplications NazarovCorollaries HighDimBootstrap
  HighDimBootstrapMaximal
open HighDimCLTKeyLemma (abs_coord_le_norm)
open scoped ENNReal NNReal Matrix Nat

/-! ### Deterministic bounds on `L̂ₙ` and on the centered data -/

section Deterministic

variable {n p : ℕ}

/-- `|x̄ⱼ| ≤ n⁻¹ ∑ᵢ |xᵢⱼ|`. -/
lemma abs_dataMean_le (x : Fin n → Fin p → ℝ) (j : Fin p) :
    |dataMean x j| ≤ (n : ℝ)⁻¹ * ∑ i, |x i j| := by
  rw [dataMean, abs_mul, abs_inv, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Jensen's inequality for the cube: `|x̄ⱼ|³ ≤ n⁻¹ ∑ᵢ |xᵢⱼ|³`. -/
lemma abs_dataMean_pow_three_le [NeZero n] (x : Fin n → Fin p → ℝ) (j : Fin p) :
    |dataMean x j| ^ 3 ≤ (n : ℝ)⁻¹ * ∑ i, |x i j| ^ 3 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hw : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn.ne']
  have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ : Fin n => (n : ℝ)⁻¹)
    (fun i => |x i j|) (fun _ _ => by positivity) hw (fun _ _ => abs_nonneg _) 3
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_dataMean_le x j) 3).trans h

/-- `L̂ₙ ≤ 8 maxⱼ n⁻¹ ∑ᵢ |xᵢⱼ|³` ([CCK17], proof of Proposition 4.3, p. 2347: `|a − b|³ ≤
4(|a|³ + |b|³)` and Jensen's inequality), coordinatewise. -/
lemma centeredData_third_le [NeZero n] (x : Fin n → Fin p → ℝ) (j : Fin p) :
    (n : ℝ)⁻¹ * ∑ i, |centeredData x i j| ^ 3 ≤ 8 * ((n : ℝ)⁻¹ * ∑ i, |x i j| ^ 3) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hpt : ∀ i, |centeredData x i j| ^ 3 ≤ 4 * (|x i j| ^ 3 + |dataMean x j| ^ 3) := fun i =>
    calc |centeredData x i j| ^ 3 ≤ (|x i j| + |dataMean x j|) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 3
      _ ≤ _ := add_pow_three_le (abs_nonneg _) (abs_nonneg _)
  have hm := abs_dataMean_pow_three_le x j
  calc (n : ℝ)⁻¹ * ∑ i, |centeredData x i j| ^ 3
      ≤ (n : ℝ)⁻¹ * ∑ i, 4 * (|x i j| ^ 3 + |dataMean x j| ^ 3) := by
        gcongr with i; exact hpt i
    _ = 4 * ((n : ℝ)⁻¹ * ∑ i, |x i j| ^ 3) + 4 * |dataMean x j| ^ 3 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ _ := by linarith

/-- Truncation at `‖y‖ ≤ s`: `|yⱼ|³ ≤ min(|yⱼ|, s)³ + ‖y‖³ 1{‖y‖ > s}`. -/
lemma abs_pow_three_le_trunc {s : ℝ} (hs : 0 ≤ s) (y : Fin p → ℝ) (j : Fin p) :
    |y j| ^ 3 ≤ min (|y j|) s ^ 3 + {x : Fin p → ℝ | s < ‖x‖}.indicator (fun x => ‖x‖ ^ 3) y := by
  by_cases hy : s < ‖y‖
  · rw [indicator_of_mem (show y ∈ {x : Fin p → ℝ | s < ‖x‖} from hy)]
    have : |y j| ^ 3 ≤ ‖y‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm y j) 3
    have : 0 ≤ min (|y j|) s ^ 3 := pow_nonneg (le_min (abs_nonneg _) hs) 3
    linarith
  · rw [indicator_of_notMem (show y ∉ {x : Fin p → ℝ | s < ‖x‖} from hy), add_zero,
      min_eq_left ((abs_coord_le_norm y j).trans (not_lt.1 hy))]

/-- `∑ᵢ aᵢ³ ≤ (∑ᵢ aᵢ)³` for `aᵢ ≥ 0`. -/
lemma sum_pow_three_le_pow_three {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i ^ 3 ≤ (∑ i, a i) ^ 3 := by
  set S := ∑ i, a i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => ha i
  have hi : ∀ i, a i ^ 3 ≤ S ^ 2 * a i := fun i => by
    have h1 : a i ≤ S := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
    have : a i ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (ha i) h1 2
    nlinarith [ha i]
  calc ∑ i, a i ^ 3 ≤ ∑ i, S ^ 2 * a i := Finset.sum_le_sum fun i _ => hi i
    _ = S ^ 3 := by rw [← Finset.mul_sum]; ring

/-- **Deterministic control of `L̂ₙ` and of the centered data by truncation.** For data
`x₁, …, xₙ ∈ ℝᵖ` (`n ≥ 1`) and a truncation level `s ≥ 0`, if the exceedance sum
`W_s = ∑ᵢ ‖xᵢ‖ 1{‖xᵢ‖ > s}` is at most `T` and the truncated cubic means satisfy
`n⁻¹ ∑ᵢ min(|xᵢⱼ|, s)³ ≤ A` for all `j`, then
`L̂ₙ = maxⱼ n⁻¹ ∑ᵢ |xᵢⱼ − x̄ⱼ|³ ≤ 8 (A + T³/n)` and `maxᵢ ‖xᵢ − x̄‖ ≤ 2 (s + T)`. -/
theorem centeredData_le_of_trunc [NeZero n] (x : Fin n → Fin p → ℝ) {s T A : ℝ} (hs : 0 ≤ s)
    (hW : ∑ i, {y : Fin p → ℝ | s < ‖y‖}.indicator (fun y => ‖y‖) (x i) ≤ T)
    (hA : ∀ j, (n : ℝ)⁻¹ * ∑ i, min (|x i j|) s ^ 3 ≤ A) :
    (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData x i j| ^ 3 ≤ 8 * (A + T ^ 3 / n)) ∧
      ∀ i, ‖centeredData x i‖ ≤ 2 * (s + T) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set S : Set (Fin p → ℝ) := {y | s < ‖y‖}
  have hind0 : ∀ i, 0 ≤ S.indicator (fun y => ‖y‖) (x i) := fun i =>
    indicator_nonneg (fun y _ => norm_nonneg y) _
  have hT0 : 0 ≤ T := (Finset.sum_nonneg fun i _ => hind0 i).trans hW
  have hcube : ∀ i, S.indicator (fun y => ‖y‖ ^ 3) (x i) = S.indicator (fun y => ‖y‖) (x i) ^ 3 :=
    fun i => by
      by_cases h : x i ∈ S
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h]; norm_num
  have hxi : ∀ i, ‖x i‖ ≤ s + T := fun i => by
    by_cases h : x i ∈ S
    · have : S.indicator (fun y => ‖y‖) (x i) ≤ ∑ i, S.indicator (fun y => ‖y‖) (x i) :=
        Finset.single_le_sum (fun j _ => hind0 j) (Finset.mem_univ i)
      rw [indicator_of_mem h] at this
      linarith
    · have : ‖x i‖ ≤ s := not_lt.1 h
      linarith
  refine ⟨fun j => ?_, fun i => ?_⟩
  · refine (centeredData_third_le x j).trans ?_
    gcongr
    have h1 : (n : ℝ)⁻¹ * ∑ i, |x i j| ^ 3 ≤ (n : ℝ)⁻¹ * ∑ i, min (|x i j|) s ^ 3
        + (n : ℝ)⁻¹ * ∑ i, S.indicator (fun y => ‖y‖ ^ 3) (x i) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      gcongr with i
      exact abs_pow_three_le_trunc hs (x i) j
    have h2 : ∑ i, S.indicator (fun y => ‖y‖ ^ 3) (x i) ≤ T ^ 3 := by
      simp only [hcube]
      exact (sum_pow_three_le_pow_three hind0).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hind0 i) hW 3)
    have h3 : (n : ℝ)⁻¹ * ∑ i, S.indicator (fun y => ‖y‖ ^ 3) (x i) ≤ T ^ 3 / n := by
      rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right h2 hn.le
    linarith [hA j]
  · have hmean : ‖fun j => dataMean x j‖ ≤ s + T := by
      refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      refine (abs_dataMean_le x j).trans (inv_mul_sum_le_of_forall_le
        (Nat.pos_of_ne_zero (NeZero.ne n)) fun i => ?_)
      exact (abs_coord_le_norm (x i) j).trans (hxi i)
    have e : centeredData x i = x i - fun j => dataMean x j := rfl
    rw [e]
    calc ‖x i - fun j => dataMean x j‖ ≤ ‖x i‖ + ‖fun j => dataMean x j‖ := norm_sub_le _ _
      _ ≤ 2 * (s + T) := by linarith [hxi i]

end Deterministic

/-! ### High-probability bound on `L̂ₙ` (the role of Lemmas E.3–E.4) -/

section ThirdMoment

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Bernstein bound for the truncated cubic means** (the library's replacement for [CCK17],
Lemmas E.3–E.4, pp. 2339–2340, in the proof of Proposition 4.3). Let `X₁, …, Xₙ` be independent
random vectors in `ℝᵖ` with the `k = 1` part of (M.2) in lower-integral form,
`n⁻¹ ∑ᵢ ∫⁻ |Xᵢⱼ|³ ≤ B`. For `s ≥ 0` and `t > 0`,
`P(∃ j, n⁻¹ ∑ᵢ min(|Xᵢⱼ|, s)³ > B + t) ≤ 2p exp(−n t²/(2(s³B + s³t)))`.
The summands are bounded by `s³` and their second moments by `s³ E|Xᵢⱼ|³`, so no moment of
order higher than three is used (this is what makes the variance self-bounding, as in Lemma E.5
of [CCK17]). -/
theorem measure_exists_truncCube_gt_le (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {B : ℝ} (hB : 0 ≤ B)
    (hM21 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P ≤ ENNReal.ofReal B)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    P {ω | ∃ j, B + t < (n : ℝ)⁻¹ * ∑ i, min (|X i ω j|) s ^ 3}
      ≤ ENNReal.ofReal (p * (2 * exp (-(1 / 2) * (n * t ^ 2 / (s ^ 3 * B + s ^ 3 * t))))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set g : Fin p → (Fin p → ℝ) → ℝ := fun j x => min (|x j|) s ^ 3 with hg
  have hgc : ∀ j, Continuous (g j) := fun j =>
    ((continuous_apply j).abs.min continuous_const).pow 3
  have hg0 : ∀ j x, 0 ≤ g j x := fun j x => pow_nonneg (le_min (abs_nonneg _) hs) 3
  have hgK : ∀ j x, g j x ≤ s ^ 3 := fun j x =>
    pow_le_pow_left₀ (le_min (abs_nonneg _) hs) (min_le_right _ _) 3
  have hgx : ∀ j x, g j x ≤ |x j| ^ 3 := fun j x =>
    pow_le_pow_left₀ (le_min (abs_nonneg _) hs) (min_le_left _ _) 3
  have hgi : ∀ j i, Integrable (fun ω => g j (X i ω)) P := fun j i =>
    Integrable.of_bound ((hgc j).measurable.comp (hX i)).aestronglyMeasurable (s ^ 3)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 j _)]; exact hgK j _)
  have hninv : ENNReal.ofReal (n : ℝ)⁻¹ = ((n : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast]
  have hmean : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, g j (X i ω) ∂P ≤ B := fun j => by
    have hi : ∀ i, ENNReal.ofReal (∫ ω, g j (X i ω) ∂P) ≤ ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P := fun i => by
      rw [ofReal_integral_eq_lintegral_ofReal (hgi j i) (ae_of_all _ fun ω => hg0 j _)]
      refine lintegral_mono fun ω => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hgx j _)
    have hle : ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, ∫ ω, g j (X i ω) ∂P) ≤ ENNReal.ofReal B := by
      rw [ENNReal.ofReal_mul (by positivity), hninv,
        ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun ω => hg0 j _]
      exact (mul_le_mul_right (Finset.sum_le_sum fun i _ => hi i) _).trans (hM21 j)
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 hle
  have hv : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖g j (X i ω)‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (s ^ 3 * B) := fun j => by
    have hi : ∀ i, ∫⁻ ω, ‖g j (X i ω)‖ₑ ^ 2 ∂P
        ≤ ENNReal.ofReal (s ^ 3) * ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P := fun i => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (hg0 j _), sq]
      exact mul_le_mul (hgK j _) (hgx j _) (hg0 j _) (by positivity)
    calc ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖g j (X i ω)‖ₑ ^ 2 ∂P
        ≤ ((n : ℝ≥0∞))⁻¹ * ∑ i, ENNReal.ofReal (s ^ 3) * ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P := by
          gcongr with i; exact hi i
      _ = ENNReal.ofReal (s ^ 3) * (((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ENNReal.ofReal (s ^ 3) * ENNReal.ofReal B := mul_le_mul_right (hM21 j) _
      _ = ENNReal.ofReal (s ^ 3 * B) := (ENNReal.ofReal_mul (by positivity)).symm
  have h := measure_exists_trunc_dev_le hn hX hind g (fun j => (hgc j).measurable) hgi
    MeasurableSet.univ (K := s ^ 3) (by positivity)
    (fun j x _ => by rw [abs_of_nonneg (hg0 j x)]; exact hgK j x) 0
    (fun j x hx => absurd (mem_univ x) hx) (v := s ^ 3 * B) (by positivity) hv (β := 0)
    (fun j => by simp) ht (u := 0)
  refine (measure_mono ?_).trans (h.trans_eq (by simp))
  intro ω hω
  obtain ⟨j, hj⟩ := hω
  refine ⟨⟨j, ?_⟩, by simp⟩
  have e : (n : ℝ)⁻¹ * ∑ i, (g j (X i ω) - ∫ ω', g j (X i ω') ∂P)
      = (n : ℝ)⁻¹ * ∑ i, g j (X i ω) - (n : ℝ)⁻¹ * ∑ i, ∫ ω', g j (X i ω') ∂P := by
    rw [Finset.sum_sub_distrib, mul_sub]
  rw [e]
  have := hmean j
  exact lt_of_lt_of_le (by simp only [hg] at this ⊢; linarith) (le_abs_self _)

/-- **High-probability bound on `L̂ₙ` and on the centered data, given a bound on the exceedance
sum.** Let `X₁, …, Xₙ` be independent random vectors in `ℝᵖ` (`n ≥ 1`) with the `k = 1` part of
(M.2), `n⁻¹ ∑ᵢ ∫⁻ |Xᵢⱼ|³ ≤ B`. Let `s ≥ 0`, `t > 0`, `γ ≥ 0` and `T` be such that the exceedance
sum `W_s = ∑ᵢ ‖Xᵢ‖ 1{‖Xᵢ‖ > s}` satisfies `P(W_s > T) ≤ γ`. Then, with probability at least
`1 − γ − 2p exp(−n t²/(2(s³B + s³t)))`,
`L̂ₙ = maxⱼ n⁻¹ ∑ᵢ |Xᵢⱼ − X̄ⱼ|³ ≤ 8 (B + t + T³/n)` and `maxᵢ ‖Xᵢ − X̄‖ ≤ 2 (s + T)`. -/
theorem one_sub_le_measureReal_centeredData_trunc [NeZero n] {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {B : ℝ} (hB : 0 ≤ B)
    (hM21 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P ≤ ENNReal.ofReal B)
    {s T t γ : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hγ : 0 ≤ γ)
    (hW : P {ω | T < exceedSum X s ω} ≤ ENNReal.ofReal γ) :
    1 - γ - p * (2 * exp (-(1 / 2) * (n * t ^ 2 / (s ^ 3 * B + s ^ 3 * t))))
      ≤ P.real {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
          ≤ 8 * (B + t + T ^ 3 / n)) ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ 2 * (s + T)} := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set c := p * (2 * exp (-(1 / 2) * (n * t ^ 2 / (s ^ 3 * B + s ^ 3 * t))))
  have hc : 0 ≤ c := by positivity
  set good := {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
      ≤ 8 * (B + t + T ^ 3 / n)) ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ 2 * (s + T)}
  have hXv : Measurable fun ω (i : Fin n) => X i ω := Measurable.of_eval hX
  have hc1 : ∀ j, Continuous fun x : Fin n → Fin p → ℝ =>
      (n : ℝ)⁻¹ * ∑ i, |centeredData x i j| ^ 3 := fun j => by
    unfold centeredData dataMean; fun_prop
  have hc2 : ∀ i, Continuous fun x : Fin n → Fin p → ℝ => ‖centeredData x i‖ := fun i => by
    unfold centeredData dataMean; fun_prop
  have hmeas : MeasurableSet good := by
    simp only [good, ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun j =>
      measurableSet_le ((hc1 j).measurable.comp hXv) measurable_const).inter
      (MeasurableSet.iInter fun i => measurableSet_le ((hc2 i).measurable.comp hXv)
        measurable_const)
  have hsub : goodᶜ ⊆ {ω | T < exceedSum X s ω}
      ∪ {ω | ∃ j, B + t < (n : ℝ)⁻¹ * ∑ i, min (|X i ω j|) s ^ 3} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists] at hcon
    exact hω (centeredData_le_of_trunc (fun i => X i ω) hs hcon.1 hcon.2)
  have hle : P goodᶜ ≤ ENNReal.ofReal (γ + c) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add hW (measure_exists_truncCube_gt_le hn hX hind hB hM21 hs ht)).trans_eq
        (ENNReal.ofReal_add hγ hc).symm))
  have hR : P.real goodᶜ ≤ γ + c := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  rw [probReal_compl_eq_one_sub hmeas] at hR
  linarith

end ThirdMoment

/-! ### The tail term `M̂ₙ(φ)` on the bootstrap space -/

section BootstrapTail

variable {n p : ℕ}

/-- **The bootstrap-draw part of the tail term vanishes on bounded centered data** ([CCK17],
proof of Proposition 4.3, p. 2348): if `‖xᵢ − x̄‖ ≤ T` for all `i`, then
`M̂_{n,X} = n⁻¹ ∑ᵢ E*[‖Xᵢ* − x̄‖³ 1{‖Xᵢ* − x̄‖ > T}] = 0`. -/
lemma tailMoment_ebVec_zero_eq_zero [NeZero n] (x : Fin n → Fin p → ℝ) {T : ℝ}
    (hx : ∀ i, ‖centeredData x i‖ ≤ T) : tailMoment (ebMeasure x) (ebVec 0) T = 0 := by
  have hS : MeasurableSet {y : Fin p → ℝ | T < ‖y‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have h : ∀ i, (ebMeasure x) {ω | T < ‖ebVec 0 i ω‖} = 0 := fun i => by
    rw [show {ω | T < ‖ebVec 0 i ω‖} = ebVec 0 i ⁻¹' {y : Fin p → ℝ | T < ‖y‖} from rfl,
      (measurePreserving_ebVec x 0 i).measure_preimage hS.nullMeasurableSet]
    rw [show ebLaw x 0 = centeredEmpLaw x by simp [ebLaw], centeredEmpLaw, _root_.smul_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.sum_eq_zero fun k _ => ?_,
      mul_zero]
    rw [Measure.dirac_apply' _ hS, indicator_of_notMem]
    exact not_lt.2 (hx k)
  simp only [tailMoment]
  rw [Finset.sum_eq_zero fun i _ => setIntegral_measure_zero _ (h i), mul_zero]

/-- **The Gaussian part of the tail term** ([CCK17], proof of Proposition 4.3, p. 2348, where
`‖S^{eX}_j‖_{ψ₂} ≲ Bₙ^{1/2}` given the data): on the bootstrap space the `N(0, Σ̂)` vectors
satisfy, whenever `Σ̂ⱼⱼ ≤ v` for all `j` and `B' > 0`,
`M̂_{n,Y}(T) ≤ 48 B'³ e^{−T/(2B')} · 2p e^{v/(2B'²)}`. -/
lemma tailMoment_ebVec_one_le [NeZero n] [NeZero p] (x : Fin n → Fin p → ℝ) {v B' : ℝ}
    (hB' : 0 < B') (hv : ∀ j, empCov x j j ≤ v) (T : ℝ) :
    tailMoment (ebMeasure x) (ebVec 1) T
      ≤ 48 * B' ^ 3 * rexp (-(T / (2 * B'))) * (p * (2 * rexp (v / (2 * B' ^ 2)))) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set M := multiplierMatrix (centeredData x)
  have mp := measurePreserving_ebVec x 1
  have law1 : ebLaw x 1 = multLaw x := by simp [ebLaw]
  have hint : ∀ i {g : (Fin p → ℝ) → ℝ}, Continuous g →
      ∫ ω, g (ebVec 1 i ω) ∂ebMeasure x = ∫ y, g y ∂(ebLaw x 1) := by
    intro i g hg
    rw [← (mp i).map_eq, integral_map (mp i).measurable.aemeasurable hg.aestronglyMeasurable]
  have hmult : ∀ {g : (Fin p → ℝ) → ℝ}, Continuous g →
      ∫ y, g y ∂multLaw x = ∫ e, g (M *ᵥ e) ∂gaussPi (Fin n) := fun hg => by
    rw [multLaw, integral_map (continuous_mulVec _).aemeasurable hg.aestronglyMeasurable]
  have hY : ∀ i, Measurable (ebVec (n := n) (p := p) 1 i) := fun i => (mp i).measurable
  have hG : ∀ i, HasGaussianLaw (ebVec (n := n) (p := p) 1 i) (ebMeasure x) := fun i =>
    ⟨(hY i).aemeasurable, by rw [(mp i).map_eq, law1]; exact isGaussian_map_mulVec M⟩
  have hY1 : ∀ i j, ∫ ω, ebVec (n := n) (p := p) 1 i ω j ∂ebMeasure x = 0 := fun i j => by
    rw [hint i (g := fun y => y j) (by fun_prop), law1]
    exact integral_map_mulVec_coord M j
  have hvv : ∀ i j, ∫ ω, ebVec (n := n) (p := p) 1 i ω j ^ 2 ∂ebMeasure x ≤ v := fun i j => by
    simp only [sq]
    rw [hint i (g := fun y => y j * y j) (by fun_prop), law1,
      hmult (g := fun y => y j * y j) (by fun_prop), integral_mulVec_mul_mulVec,
      ← empCov_eq_mul_transpose]
    exact hv j
  exact tailMoment_le_of_gaussCopy hn hY hG hY1 (fun _ _ _ => rfl) hB' hvv T

/-- **The tail term `M̂ₙ(φ)` at fixed data.** If `‖xᵢ − x̄‖ ≤ T` for all `i`, where
`T = √n/(4φ log p)` is the threshold of `tailSum`, and `Σ̂ⱼⱼ ≤ v` for all `j`, then for `B' > 0`
`M̂_{n,X}(φ) + 2 M̂_{n,Y}(φ) ≤ 2 · 48 B'³ e^{−T/(2B')} · 2p e^{v/(2B'²)}`. -/
lemma tailSum_ebMeasure_le [NeZero n] [NeZero p] (x : Fin n → Fin p → ℝ) {θ v B' : ℝ}
    (hx : ∀ i, ‖centeredData x i‖ ≤ √(n : ℝ) / (4 * θ * Real.log p)) (hB' : 0 < B')
    (hv : ∀ j, empCov x j j ≤ v) :
    tailSum (ebMeasure x) (ebVec 0) (ebVec 1) (ebVec 1) θ
      ≤ 2 * (48 * B' ^ 3 * rexp (-(√(n : ℝ) / (4 * θ * Real.log p) / (2 * B')))
        * (p * (2 * rexp (v / (2 * B' ^ 2))))) := by
  have h1 := tailMoment_ebVec_one_le x hB' hv (√(n : ℝ) / (4 * θ * Real.log p))
  simp only [tailSum, tailMoment_ebVec_zero_eq_zero x hx]
  linarith

end BootstrapTail

/-! ### The bound on `L̂ₙ` under (E.1) -/

section ThirdMomentE1

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The `k = 1` part of (M.2) in `lintegral` form from its Bochner form (with `|Xᵢⱼ|³`
integrable). -/
lemma lintegral_third_le_of_integral {X : Fin n → Ω → Fin p → ℝ}
    (hi3 : ∀ i j, Integrable (fun ω => |X i ω j| ^ 3) P) {V : ℝ}
    (hM : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ V) (j : Fin p) :
    ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P ≤ ENNReal.ofReal V := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hi : ∀ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P = ENNReal.ofReal (∫ ω, |X i ω j| ^ 3 ∂P) := fun i => by
    rw [ofReal_integral_eq_lintegral_ofReal (hi3 i j) (ae_of_all _ fun ω => by positivity)]
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  simp only [hi]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun ω => by positivity,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn', ← ENNReal.ofReal_mul
      (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hM j)

/-- The level of `L̂ₙ` under (E.1) at confidence `1 − α/2` (the library's own): with the
truncation level `s = 2B log(2pn)`, the exceedance level `T = 2B(1 + log(4/α))` and
`t = bernsteinLevel n s³ (s³B) (log(8p/α))`, `L̂ₙ^{E1}(α) = 8 (B + t + T³/n)`. -/
noncomputable def thirdLevelExp (n p : ℕ) (B α : ℝ) : ℝ :=
  8 * (B + bernsteinLevel n ((2 * B * Real.log (2 * p * n)) ^ 3)
      ((2 * B * Real.log (2 * p * n)) ^ 3 * B) (Real.log (8 * p / α))
    + (2 * B * (1 + Real.log (4 / α))) ^ 3 / n)

/-- The bound `2 (s + T)` on `maxᵢ ‖Xᵢ − X̄‖` under (E.1) (the library's own), with `s`, `T` as
in `thirdLevelExp`. -/
noncomputable def centeredBoundExp (n p : ℕ) (B α : ℝ) : ℝ :=
  2 * (2 * B * Real.log (2 * p * n) + 2 * B * (1 + Real.log (4 / α)))

/-- **High-probability bound on `L̂ₙ` under (E.1)** (the library's form of [CCK17], proof of
Proposition 4.3, p. 2348, which uses Lemmas E.3 and E.4(i) with `β = 1/3`). Let `X₁, …, Xₙ` be
independent random vectors in `ℝᵖ` (`n ≥ 1`) with (E.1) `E e^{|Xᵢⱼ|/B} ≤ 2` and the `k = 1` part
of (M.2), `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ B`. Then for `0 < α ≤ 1`, with probability at least `1 − α/2`,
`L̂ₙ ≤ thirdLevelExp n p B α` and `maxᵢ ‖Xᵢ − X̄‖ ≤ centeredBoundExp n p B α`. -/
theorem one_sub_le_measureReal_centeredData_of_expMoment [NeZero n] [NeZero p]
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    {B : ℝ} (hB : 0 < B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2)
    (hM21 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 - α / 2 ≤ P.real {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
        ≤ thirdLevelExp n p B α)
      ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ centeredBoundExp n p B α} := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn : (1 : ℝ) < 2 * p * n := by nlinarith
  set L := Real.log (2 * p * n) with hL
  have hL0 : 0 < L := Real.log_pos hpn
  set s := 2 * B * L with hs
  have hs0 : 0 < s := by positivity
  set T := 2 * B * (1 + Real.log (4 / α)) with hT
  set ℓ := Real.log (8 * p / α)
  have hℓ : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hα]; nlinarith)
  set t := bernsteinLevel n (s ^ 3) (s ^ 3 * B) ℓ
  have ht : 0 < t := bernsteinLevel_pos hn (by positivity) (by positivity) hℓ
  have hi3 : ∀ i j, Integrable (fun ω => |X i ω j| ^ 3) P := fun i j =>
    integrable_abs_pow_of_exp (by have := hX i; fun_prop) hB (hE1i i j) 3
  have hc : rexp (-(s / (2 * B))) = (2 * (p : ℝ) * n)⁻¹ := by
    rw [show s / (2 * B) = L by rw [hs]; field_simp, Real.exp_neg, Real.exp_log (by linarith)]
  have hW : P.real {ω | T < exceedSum X s ω} ≤ α / 4 := by
    have h := measureReal_le_exceedSum_le_chernoff hX hind hB hE1i hE1 s T
    have h1 : 2 * (p : ℝ) * rexp (-(s / (2 * B))) = (n : ℝ)⁻¹ := by
      rw [hc]; field_simp
    have h2 : rexp (-(T / (2 * B))) = rexp (-1) * (α / 4) := by
      rw [show T / (2 * B) = 1 + Real.log (4 / α) by rw [hT]; field_simp, neg_add,
        Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div]
    rw [h1, h2] at h
    calc P.real {ω | T < exceedSum X s ω} ≤ P.real {ω | T ≤ exceedSum X s ω} :=
          measureReal_mono (fun ω hω => show T ≤ exceedSum X s ω from le_of_lt hω)
      _ ≤ _ := h
      _ ≤ rexp (-1) * (α / 4) * rexp 1 := by gcongr; exact one_add_inv_pow_le_exp_one n
      _ = α / 4 := by rw [mul_comm, ← mul_assoc, ← Real.exp_add]; simp
  have hW' : P {ω | T < exceedSum X s ω} ≤ ENNReal.ofReal (α / 4) := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hW
  have hbern : (p : ℝ) * (2 * exp (-(1 / 2) * (n * t ^ 2 / (s ^ 3 * B + s ^ 3 * t)))) ≤ α / 4 := by
    have h := exp_bernstein_le hn (by positivity : 0 ≤ s ^ 3)
      (by positivity : 0 < s ^ 3 * B) hℓ.le
    have hx : rexp (-ℓ) = α / (8 * p) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc _ ≤ (p : ℝ) * (2 * (α / (8 * p))) := by rw [← hx]; gcongr
      _ = α / 4 := by field_simp; ring
  have h := one_sub_le_measureReal_centeredData_trunc hX hind hB.le
    (lintegral_third_le_of_integral hi3 hM21) hs0.le ht (by positivity : (0 : ℝ) ≤ α / 4) hW'
  have e : {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
        ≤ thirdLevelExp n p B α)
      ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ centeredBoundExp n p B α}
      = {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
        ≤ 8 * (B + t + T ^ 3 / n)) ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ 2 * (s + T)} := by
    simp only [thirdLevelExp, centeredBoundExp, t, s, T, ℓ, L]
  rw [e]
  linarith

end ThirdMomentE1

/-! ### Arithmetic under the reduction (41) -/

section Arithmetic

variable {n p : ℕ}

/-- [CCK17]'s rate `D_n^{(1)} = (Bₙ² log⁷(pn)/n)^{1/6}` of (9), p. 2314 (free of `α`; not to be
confused with `HighDimBootstrapMaximal.bootRateExp`, which is `D_n^{(1)}(α)` of p. 2319). -/
noncomputable def cltRateExp (n p : ℕ) (Bn : ℝ) : ℝ :=
  (Bn ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)

/-- `log(1/α) ≥ 1` for `0 < α < e⁻¹`. -/
lemma one_le_log_inv_of_lt_exp {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    1 ≤ Real.log (1 / α) := by
  rw [one_div, Real.log_inv]
  have := (Real.log_lt_log_iff hα (Real.exp_pos _)).2 hαe
  rw [Real.log_exp] at this
  linarith

/-- `log(2/α) ≤ 2 log(1/α)` when `log(1/α) ≥ 1`. -/
lemma log_two_div_le {α : ℝ} (hα : 0 < α) (hb : 1 ≤ Real.log (1 / α)) :
    Real.log (1 / (α / 2)) ≤ 2 * Real.log (1 / α) := by
  have e : Real.log (1 / (α / 2)) = Real.log 2 + Real.log (1 / α) := by
    rw [show 1 / (α / 2) = 2 * (1 / α) by field_simp, Real.log_mul (by norm_num) (by positivity)]
  have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith

/-- **The level `L̂ₙ^{E1}(α)` under (41)**: if `n ≥ 1`, `Bₙ ≥ 0`, `log(pn) ≥ 1`,
`1 ≤ log(1/α) ≤ K log(pn)` and `640 (1 + K)³ Bₙ² log⁷(pn)/n ≤ 1`, then
`thirdLevelExp n p Bₙ α ≤ 32 Bₙ` (the library's own constants; [CCK17]'s `Lₙ = CBₙ`). -/
lemma thirdLevelExp_le (hn : 0 < n) [NeZero p] {Bn α K : ℝ} (hB0 : 0 ≤ Bn) (hα : 0 < α)
    (ha : 1 ≤ Real.log (p * n)) (hb : 1 ≤ Real.log (1 / α))
    (hK : Real.log (1 / α) ≤ K * Real.log (p * n))
    (hsmall : 640 * (1 + K) ^ 3 * (Bn ^ 2 * Real.log (p * n) ^ 7 / n) ≤ 1) :
    thirdLevelExp n p Bn α ≤ 32 * Bn := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  obtain ⟨-, -, hℓ, hℓ0, hl4, hl40, hL, hL0⟩ := log_mul_div_alpha_bounds hp1 hn1 hα ha hb
  unfold thirdLevelExp bernsteinLevel
  generalize Real.log (8 * p / α) = ℓ at *
  generalize 1 + Real.log (4 / α) = m at *
  generalize Real.log (2 * p * n) = L at *
  generalize Real.log (p * n) = Λ at *
  generalize Real.log (1 / α) = a at *
  have hK0 : 0 ≤ K := by
    by_contra h
    push Not at h
    nlinarith
  set x := Bn ^ 2 * Λ ^ 7 / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hK1 : K ≤ (1 + K) ^ 3 := by
    have : 1 + K ≤ (1 + K) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hK3 : K ^ 3 ≤ (1 + K) ^ 3 := pow_le_pow_left₀ hK0 (by linarith) 3
  have hKx : 640 * K * x ≤ 1 := by nlinarith
  have hK3x : 640 * K ^ 3 * x ≤ 1 := by nlinarith
  have hy : Bn ^ 2 * Λ ^ 5 / n ≤ x := by
    have : Λ ^ 5 ≤ Λ ^ 7 := pow_le_pow_right₀ ha (by norm_num)
    rw [hx]; gcongr
  have hz : Bn ^ 2 * Λ ^ 3 / n ≤ x := by
    have : Λ ^ 3 ≤ Λ ^ 7 := pow_le_pow_right₀ ha (by norm_num)
    rw [hx]; gcongr
  have hs3 : (2 * Bn * L) ^ 3 ≤ 64 * Bn ^ 3 * Λ ^ 3 := by
    calc (2 * Bn * L) ^ 3 ≤ (4 * Bn * Λ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) 3
      _ = _ := by ring
  have hℓ' : ℓ ≤ 5 * K * Λ ^ 2 := by nlinarith
  have hm' : m ≤ 4 * K * Λ := by nlinarith
  have hP : (2 * Bn * L) ^ 3 * ℓ / n ≤ 320 * K * Bn * x := by
    calc (2 * Bn * L) ^ 3 * ℓ / n ≤ (64 * Bn ^ 3 * Λ ^ 3) * (5 * K * Λ ^ 2) / n := by
          gcongr
      _ = 320 * K * Bn * (Bn ^ 2 * Λ ^ 5 / n) := by ring
      _ ≤ 320 * K * Bn * x := by gcongr
  have h1 : √(2 * ((2 * Bn * L) ^ 3 * Bn) * ℓ / n) ≤ Bn := by
    rw [Real.sqrt_le_left hB0]
    calc 2 * ((2 * Bn * L) ^ 3 * Bn) * ℓ / n = 2 * Bn * ((2 * Bn * L) ^ 3 * ℓ / n) := by ring
      _ ≤ 2 * Bn * (320 * K * Bn * x) := by gcongr
      _ = Bn ^ 2 * (640 * K * x) := by ring
      _ ≤ Bn ^ 2 * 1 := by gcongr
      _ = Bn ^ 2 := mul_one _
  have h2 : 2 * (2 * Bn * L) ^ 3 * ℓ / n ≤ Bn := by
    calc 2 * (2 * Bn * L) ^ 3 * ℓ / n = 2 * ((2 * Bn * L) ^ 3 * ℓ / n) := by ring
      _ ≤ 2 * (320 * K * Bn * x) := by gcongr
      _ = Bn * (640 * K * x) := by ring
      _ ≤ Bn * 1 := by gcongr
      _ = Bn := mul_one _
  have h3 : (2 * Bn * m) ^ 3 / n ≤ Bn := by
    have hm8 : (2 * Bn * m) ^ 3 ≤ (8 * K * Bn * Λ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    calc (2 * Bn * m) ^ 3 / n ≤ (8 * K * Bn * Λ) ^ 3 / n := by gcongr
      _ = 512 * K ^ 3 * Bn * (Bn ^ 2 * Λ ^ 3 / n) := by ring
      _ ≤ 512 * K ^ 3 * Bn * x := by gcongr
      _ ≤ Bn * (640 * K ^ 3 * x) := by
          have := mul_nonneg (mul_nonneg (pow_nonneg hK0 3) hB0) hx0
          linarith
      _ ≤ Bn * 1 := by gcongr
      _ = Bn := mul_one _
  linarith

/-- **The bound `centeredBoundExp` under (41)**: if `1 ≤ log(1/α) ≤ K log(pn)` (and `log(pn) ≥ 1`,
`Bₙ ≥ 0`), then `centeredBoundExp n p Bₙ α ≤ 16 (1 + K) Bₙ log(pn)`. -/
lemma centeredBoundExp_le (hn : 0 < n) [NeZero p] {Bn α K : ℝ} (hB : 0 ≤ Bn) (hα : 0 < α)
    (ha : 1 ≤ Real.log (p * n)) (hb : 1 ≤ Real.log (1 / α))
    (hK : Real.log (1 / α) ≤ K * Real.log (p * n)) :
    centeredBoundExp n p Bn α ≤ 16 * (1 + K) * Bn * Real.log (p * n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  obtain ⟨-, -, -, -, hl4, -, hL, -⟩ := log_mul_div_alpha_bounds hp1 hn1 hα ha hb
  unfold centeredBoundExp
  generalize 1 + Real.log (4 / α) = m at *
  generalize Real.log (2 * p * n) = L at *
  generalize Real.log (p * n) = Λ at *
  generalize Real.log (1 / α) = a at *
  have hK0 : 0 ≤ K := by
    by_contra h
    push Not at h
    nlinarith
  have hm' : m ≤ 4 * K * Λ := by nlinarith
  nlinarith

/-- The smallness level of the reduction (41) for Proposition 4.3 under (E.1) (the library's
own explicit function of `b` and `K`): with `K' = rectCLTKey (b/2)`, `κ = (K'/4)³` and
`c₀ = 1 + 12√3`,
`c(b, K) = min(κ/72, κ c₀/(128 (1 + K)³), 1/(640 (1 + K)³), (b/(14400 (1 + K)))²)`. -/
noncomputable def empBootSmallExp (b K : ℝ) : ℝ :=
  min (min ((rectCLTKey (b / 2) / 4) ^ 3 / 72)
      ((rectCLTKey (b / 2) / 4) ^ 3 * (1 + 12 * √3) / (128 * (1 + K) ^ 3)))
    (min (1 / (640 * (1 + K) ^ 3)) ((b / (14400 * (1 + K))) ^ 2))

lemma empBootSmallExp_pos {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) : 0 < empBootSmallExp b K := by
  have := eight_le_rectCLTKey (b / 2)
  unfold empBootSmallExp
  refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) ?_)
  have : 0 < b / (14400 * (1 + K)) := by positivity
  positivity

/-- The constant of Proposition 4.3 under (E.1) (the library's own explicit function of `b` and
`K`): `C(b, K) = 5 K'² (32 c₀ + 324) + c (172800/b)^{1/3} (4K²)^{1/6} + c(b, K)^{-1/6}`, with
`K' = rectCLTKey (b/2)`, `c₀ = 1 + 12√3`, `c = stepC₂/2 + stepC₁ + 2` and
`c(b, K) = empBootSmallExp b K`. -/
noncomputable def empBootConstExp (b K : ℝ) : ℝ :=
  5 * rectCLTKey (b / 2) ^ 2 * (32 * (1 + 12 * √3) + 324)
    + (stepC₂ / 2 + stepC₁ + 2) * (172800 / b) ^ (1 / 3 : ℝ) * (4 * K ^ 2) ^ (1 / 6 : ℝ)
    + (empBootSmallExp b K ^ (1 / 6 : ℝ))⁻¹

/-- `P(s ∩ t) ≥ P(s) + P(t) − 1`. -/
lemma add_sub_one_le_measureReal_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s t : Set Ω} (ht : MeasurableSet t) :
    P.real s + P.real t - 1 ≤ P.real (s ∩ t) := by
  have := measureReal_union_add_inter (μ := P) (s := s) ht
  have := measureReal_le_one (μ := P) (s := s ∪ t)
  linarith

end Arithmetic

/-! ### Proposition 4.3 under (E.1) -/

section Prop43E1

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The fixed-data step of Proposition 4.3** ([CCK17], proof of Proposition 4.3,
pp. 2347–2350). Let data `z₁, …, zₙ ∈ ℝᵖ` (`n ≥ 1`, `log p ≥ 1`) and a target `Bη` with
`∑ₖ Bⱼₖ² ≥ b > 0` satisfy, with `Bₙ > 0`, `x = Bₙ² log⁷(pn)/n ≤ 1` and `72 x ≤ κ`
(`κ = (K'/4)³`, `K' = rectCLTKey (b/2)`, `c₀ = 1 + 12√3`):
`max_{j,k} |Σ̂ⱼₖ − (BBᵀ)ⱼₖ| ≤ Δ`, `b/2 ≤ Σ̂ⱼⱼ ≤ 6Bₙ²`, `L̂ₙ ≤ L` with `L ≥ 32 Bₙ`, and
`maxᵢ ‖zᵢ − z̄‖ ≤ R` with `R³ log p ≤ κ c₀ L n`. Then for every rectangle
`|P*(S^{X*} ∈ [a, c]) − P(Bη ∈ [a, c])|
  ≤ 5K'² (((c₀L)² log⁷ p/n)^{1/6} + 324 D_n^{(1)}) + compRate b Δ (log 2p)`:
Theorem 4.2 with `Lₙ = L`, where `M̂_{n,X}(φₙ) = 0` because the centered data lie below the
threshold `√n/(4φₙ log p)`, and `M̂_{n,Y}(φₙ)` is bounded by `tailMoment_ebVec_one_le` and
`mul_exp_neg_le_of_small`. -/
lemma empBootstrap_rect_le_of_bounds [NeZero n] [NeZero p] (z : Fin n → Fin p → ℝ)
    (B : Matrix (Fin p) κ ℝ) {b Bn L R Δ M : ℝ} (hb : 0 < b) (hB0 : 0 < Bn)
    (hp : 1 ≤ Real.log p) (hvarB : ∀ j, b ≤ ∑ k, B j k ^ 2)
    (hΔ : ∀ j k, |empCov z j k - (B * B.transpose) j k| ≤ Δ)
    (hdiag : ∀ j, b / 2 ≤ empCov z j j) (hdiagU : ∀ j, empCov z j j ≤ 6 * Bn ^ 2)
    (hBL : 32 * Bn ≤ L) (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData z i j| ^ 3 ≤ L)
    (hc : ∀ i, ‖centeredData z i‖ ≤ R)
    (hR : R ^ 3 * Real.log p ≤ (rectCLTKey (b / 2) / 4) ^ 3 * ((1 + 12 * √3) * L) * n)
    (hs : 72 * (Bn ^ 2 * Real.log (p * n) ^ 7 / n) ≤ (rectCLTKey (b / 2) / 4) ^ 3)
    (hx1 : Bn ^ 2 * Real.log (p * n) ^ 7 / n ≤ 1)
    (hM : compRate b Δ (Real.log (2 * p)) ≤ M) (a c : Fin p → ℝ) :
    |(ebMeasure z).real {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
      ≤ 5 * rectCLTKey (b / 2) ^ 2 * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + 324 * cltRateExp n p Bn) + M := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hL0 : 0 < L := by linarith
  have hℓΛ : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have hlog : 1 ≤ Real.log (2 * p) := hp.trans (Real.log_le_log hp0 (by linarith))
  set x := Bn ^ 2 * Real.log (p * n) ^ 7 / n with hx
  have hx0 : 0 ≤ x :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 7)) hn0.le
  have hD : cltRateExp n p Bn = x ^ (1 / 6 : ℝ) := rfl
  set κ' := (rectCLTKey (b / 2) / 4) ^ 3 with hκ'
  set c₀ := 1 + 12 * √3 with hc₀
  have hc₀1 : 1 ≤ c₀ := by have := Real.sqrt_nonneg 3; linarith
  have h := abs_empBootstrap_sub_gaussian_le z (by positivity) hdiag hL hp B hb hvarB hΔ hlog a c
  rw [show 8 * keyConst ((√2 + 2) / √(b / 2)) = rectCLTKey (b / 2) from rfl] at h
  -- the threshold
  obtain ⟨hT0, hT3⟩ := threshold_pow_three hn (K := rectCLTKey (b / 2)) (L := c₀ * L)
    (ℓ := Real.log p) (by linarith [eight_le_rectCLTKey (b / 2)]) (by positivity) (by linarith)
  set T := √(n : ℝ) / (4 * (rectCLTKey (b / 2) * ((c₀ * L) ^ 2 * Real.log p ^ 4 / n)
    ^ (1 / 6 : ℝ))⁻¹ * Real.log p) with hT
  -- the centered data lie below the threshold
  have hcT : ∀ i, ‖centeredData z i‖ ≤ T := fun i => by
    refine (hc i).trans (le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hT0.le ?_)
    rw [hT3, le_div_iff₀ (by linarith)]
    exact hR.trans_eq (by ring)
  -- the tail term
  have htail0 := tailSum_ebMeasure_le z (θ := (rectCLTKey (b / 2)
      * ((c₀ * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹) hcT
    (by positivity : (0 : ℝ) < 3 * Bn) hdiagU
  have he3 : rexp (6 * Bn ^ 2 / (2 * (3 * Bn) ^ 2)) ≤ 2 := by
    have e : 6 * Bn ^ 2 / (2 * (3 * Bn) ^ 2) = 1 / 3 := by field_simp; ring
    rw [e]
    exact (Real.exp_le_exp.2 (by norm_num)).trans exp_half_le_two
  have e9 : (3 * Bn) ^ 2 * Real.log (p * n) ^ 7 / n = 9 * x := by rw [hx]; ring
  have hsmall := mul_exp_neg_le_of_small hn (B := 3 * Bn) (L := c₀ * L)
    (by positivity) (by nlinarith) hp hℓΛ hT0.le (κ := κ') (c := κ' / 8) hT3 (by linarith)
    (by rw [e9]; linarith)
  rw [e9] at hsmall
  set E := rexp (-(T / (2 * (3 * Bn))))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have htail : tailSum (ebMeasure z) (ebVec 0) (ebVec 1) (ebVec 1) (rectCLTKey (b / 2)
      * ((c₀ * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ / (c₀ * L) ≤ 324 * x := by
    rw [div_le_iff₀ (by positivity)]
    refine htail0.trans ?_
    calc 2 * (48 * (3 * Bn) ^ 3 * E * (p * (2 * rexp (6 * Bn ^ 2 / (2 * (3 * Bn) ^ 2)))))
        ≤ 2 * (48 * (3 * Bn) ^ 3 * E * (p * (2 * 2))) := by gcongr
      _ = 1152 * Bn * (p * (3 * Bn) ^ 2 * E) := by ring
      _ ≤ 1152 * Bn * (9 * x) := by gcongr
      _ = 324 * x * (32 * Bn) := by ring
      _ ≤ 324 * x * (c₀ * L) := by
          have : 32 * Bn ≤ c₀ * L := hBL.trans (le_mul_of_one_le_left hL0.le hc₀1)
          gcongr
  have hx6 : x ≤ x ^ (1 / 6 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hK2 : 0 ≤ 5 * rectCLTKey (b / 2) ^ 2 := by positivity
  rw [hD]
  calc _ ≤ _ := h
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (htail.trans (by linarith))) hK2) hM

/-- **The fixed-data step under (E.1)**: `empBootstrap_rect_le_of_bounds` with `L = 32 Bₙ` and
`R = 16 (1 + K) Bₙ log(pn)`, under (41) in the form `Bₙ² log⁷(pn)/n ≤ empBootSmallExp b K`
(`Bₙ > 0`, `K ≥ 0`): the bound is `5K'² (32 c₀ + 324) D_n^{(1)} + compRate b Δ (log 2p)`. -/
lemma empBootstrap_rect_le_of_small [NeZero n] [NeZero p] (z : Fin n → Fin p → ℝ)
    (B : Matrix (Fin p) κ ℝ) {b Bn K Δ M : ℝ} (hb : 0 < b) (hB0 : 0 < Bn) (hK0 : 0 ≤ K)
    (hp : 1 ≤ Real.log p) (hvarB : ∀ j, b ≤ ∑ k, B j k ^ 2)
    (hΔ : ∀ j k, |empCov z j k - (B * B.transpose) j k| ≤ Δ)
    (hdiag : ∀ j, b / 2 ≤ empCov z j j) (hdiagU : ∀ j, empCov z j j ≤ 6 * Bn ^ 2)
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData z i j| ^ 3 ≤ 32 * Bn)
    (hc : ∀ i, ‖centeredData z i‖ ≤ 16 * (1 + K) * Bn * Real.log (p * n))
    (hs : Bn ^ 2 * Real.log (p * n) ^ 7 / n ≤ empBootSmallExp b K)
    (hM : compRate b Δ (Real.log (2 * p)) ≤ M) (a c : Fin p → ℝ) :
    |(ebMeasure z).real {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
      ≤ 5 * rectCLTKey (b / 2) ^ 2 * (32 * (1 + 12 * √3) + 324) * cltRateExp n p Bn + M := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hℓΛ : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have hΛ1 : 1 ≤ Real.log (p * n) := hp.trans hℓΛ
  set x := Bn ^ 2 * Real.log (p * n) ^ 7 / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hD : cltRateExp n p Bn = x ^ (1 / 6 : ℝ) := rfl
  set κ' := (rectCLTKey (b / 2) / 4) ^ 3 with hκ'
  set c₀ := 1 + 12 * √3 with hc₀
  have hc₀1 : 1 ≤ c₀ := by have := Real.sqrt_nonneg 3; linarith
  have hs1 : x ≤ κ' / 72 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : x ≤ κ' * c₀ / (128 * (1 + K) ^ 3) :=
    hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : x ≤ 1 / (640 * (1 + K) ^ 3) := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs2' : 128 * (1 + K) ^ 3 * x ≤ κ' * c₀ := by
    rw [le_div_iff₀ (by positivity)] at hs2; linarith
  have hx1 : x ≤ 1 := by
    have h1 : 1 ≤ (1 + K) ^ 3 := one_le_pow₀ (by linarith)
    rw [le_div_iff₀ (by positivity)] at hs3
    nlinarith
  have hR : (16 * (1 + K) * Bn * Real.log (p * n)) ^ 3 * Real.log p
      ≤ κ' * (c₀ * (32 * Bn)) * n := by
    set Λ := Real.log (p * n)
    have hx' : Bn ^ 2 * Λ ^ 7 = x * n := by rw [hx]; field_simp
    have h47 : Λ ^ 4 ≤ Λ ^ 7 := pow_le_pow_right₀ hΛ1 (by norm_num)
    calc (16 * (1 + K) * Bn * Λ) ^ 3 * Real.log p
        ≤ (16 * (1 + K) * Bn * Λ) ^ 3 * Λ := by gcongr
      _ = 32 * Bn * (128 * (1 + K) ^ 3 * (Bn ^ 2 * Λ ^ 4)) := by ring
      _ ≤ 32 * Bn * (128 * (1 + K) ^ 3 * (Bn ^ 2 * Λ ^ 7)) := by gcongr
      _ = 32 * Bn * (128 * (1 + K) ^ 3 * x) * n := by rw [hx']; ring
      _ ≤ 32 * Bn * (κ' * c₀) * n := by gcongr
      _ = κ' * (c₀ * (32 * Bn)) * n := by ring
  have key := empBootstrap_rect_le_of_bounds z B hb hB0 hp hvarB hΔ hdiag hdiagU le_rfl hL hc
    hR (by linarith) hx1 hM a c
  -- the main term
  have hmain : ((c₀ * (32 * Bn)) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
      ≤ 32 * c₀ * x ^ (1 / 6 : ℝ) := by
    have e : (c₀ * (32 * Bn)) ^ 2 * Real.log p ^ 7 / n
        = (32 * c₀) ^ 2 * (Bn ^ 2 * Real.log p ^ 7 / n) := by ring
    rw [e]
    refine rpow_sixth_mul_le (by linarith) (by positivity) ?_
    have : Real.log p ^ 7 ≤ Real.log (p * n) ^ 7 := pow_le_pow_left₀ (by linarith) hℓΛ 7
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hn0.le
  have hK2 : 0 ≤ 5 * rectCLTKey (b / 2) ^ 2 := by positivity
  refine key.trans ?_
  rw [hD]
  have := mul_le_mul_of_nonneg_left (add_le_add_right hmain (324 * x ^ (1 / 6 : ℝ))) hK2
  linarith

/-- **Levels under the reduction (41) for Proposition 4.3 under (E.1).** If `n ≥ 1`,
`Bₙ ≥ 1`, `log p ≥ 1`, `α ∈ (0, e⁻¹)`, `log(1/α) ≤ K log(pn)` and
`Bₙ² log⁷(pn)/n ≤ empBootSmallExp b K`, then: the covariance level at confidence `1 − α/2` is at
most `b/2`; the multiplier error at that level is at most
`c (172800/b)^{1/3} (4K²)^{1/6} D_n^{(1)}`; `thirdLevelExp n p Bₙ α ≤ 32 Bₙ`; and
`centeredBoundExp n p Bₙ α ≤ 16 (1 + K) Bₙ log(pn)`. -/
lemma empBootExp_levels (hn : 0 < n) [NeZero p] {b Bn α K : ℝ} (hb : 0 < b) (hBn : 1 ≤ Bn)
    (hα : 0 < α) (hαe : α < rexp (-1)) (hp : 1 ≤ Real.log p)
    (hK : Real.log (1 / α) ≤ K * Real.log (p * n))
    (hs : Bn ^ 2 * Real.log (p * n) ^ 7 / n ≤ empBootSmallExp b K) :
    covDevLevelExp n p Bn (α / 2) ≤ b / 2
      ∧ compRate b (covDevLevelExp n p Bn (α / 2)) (Real.log (2 * p))
        ≤ (stepC₂ / 2 + stepC₁ + 2) * (172800 / b) ^ (1 / 3 : ℝ) * (4 * K ^ 2) ^ (1 / 6 : ℝ)
          * cltRateExp n p Bn
      ∧ thirdLevelExp n p Bn α ≤ 32 * Bn
      ∧ centeredBoundExp n p Bn α ≤ 16 * (1 + K) * Bn * Real.log (p * n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hB0 : 0 < Bn := by linarith
  have hb1 : 1 ≤ Real.log (1 / α) := one_le_log_inv_of_lt_exp hα hαe
  have hℓΛ : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have hΛ1 : 1 ≤ Real.log (p * n) := hp.trans hℓΛ
  have hK0 : 0 ≤ K := by
    by_contra h
    push Not at h
    nlinarith
  set x := Bn ^ 2 * Real.log (p * n) ^ 7 / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hD : cltRateExp n p Bn = x ^ (1 / 6 : ℝ) := rfl
  -- consequences of the smallness
  have hs3 : x ≤ 1 / (640 * (1 + K) ^ 3) := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : x ≤ (b / (14400 * (1 + K))) ^ 2 :=
    hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs3' : 640 * (1 + K) ^ 3 * x ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hs3; linarith
  -- logarithms for the level `α/2`
  have hα2 : 0 < α / 2 := by positivity
  have hb2 : 1 ≤ Real.log (1 / (α / 2)) :=
    hb1.trans (Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ hα hα2]; linarith))
  have hlog2 : Real.log (1 / (α / 2)) ≤ 2 * K * Real.log (p * n) := by
    have := log_two_div_le hα hb1; linarith
  have hlog2sq : Real.log (1 / (α / 2)) ^ 2 ≤ 4 * K ^ 2 * Real.log (p * n) ^ 2 := by
    exact (pow_le_pow_left₀ (by linarith) hlog2 2).trans_eq (by ring)
  have hK2x : 4 * K ^ 2 * x ≤ 1 := by
    have h1 : K ^ 2 ≤ (1 + K) ^ 2 := pow_le_pow_left₀ hK0 (by linarith) 2
    have h2 : (1 + K) ^ 2 ≤ (1 + K) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 0 ≤ (1 + K) ^ 3 := by positivity
    have : 4 * K ^ 2 ≤ 640 * (1 + K) ^ 3 := by linarith
    calc 4 * K ^ 2 * x ≤ 640 * (1 + K) ^ 3 * x := mul_le_mul_of_nonneg_right this hx0
      _ ≤ 1 := hs3'
  have h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / (α / 2)) ^ 2 ≤ n := by
    have e : Bn ^ 2 * Real.log (p * n) ^ 5 * (4 * K ^ 2 * Real.log (p * n) ^ 2)
        = 4 * K ^ 2 * x * n := by rw [hx]; field_simp
    calc _ ≤ Bn ^ 2 * Real.log (p * n) ^ 5 * (4 * K ^ 2 * Real.log (p * n) ^ 2) := by gcongr
      _ = 4 * K ^ 2 * x * n := e
      _ ≤ 1 * n := by gcongr
      _ = n := one_mul _
  have hinner : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / (α / 2)) ^ 2 / n
      ≤ 4 * K ^ 2 * x := by
    rw [div_le_iff₀ hn0, hx]
    calc _ ≤ Bn ^ 2 * Real.log (p * n) ^ 5 * (4 * K ^ 2 * Real.log (p * n) ^ 2) := by gcongr
      _ = _ := by field_simp
  -- the covariance level is at most `b/2`
  have hΔb : covDevLevelExp n p Bn (α / 2) ≤ b / 2 := by
    refine (covDevLevelExp_le hn hBn hα2 hΛ1 hb2 h40).trans ?_
    have hsq : Bn ^ 2 * Real.log (p * n) * Real.log (1 / (α / 2)) ^ 2 / n ≤ 4 * K ^ 2 * x := by
      refine le_trans ?_ hinner
      have : Real.log (p * n) ≤ Real.log (p * n) ^ 5 := le_self_pow₀ hΛ1 (by norm_num)
      gcongr
    have hsx : √x ≤ b / (14400 * (1 + K)) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hs4
    calc 3600 * √(Bn ^ 2 * Real.log (p * n) * Real.log (1 / (α / 2)) ^ 2 / n)
        ≤ 3600 * √(4 * K ^ 2 * x) := by gcongr
      _ = 3600 * (2 * K) * √x := by
          rw [Real.sqrt_mul (by positivity), show 4 * K ^ 2 = (2 * K) ^ 2 by ring,
            Real.sqrt_sq (by linarith)]; ring
      _ ≤ 3600 * (2 * (1 + K)) * (b / (14400 * (1 + K))) := by gcongr; linarith
      _ = b / 2 := by field_simp; ring
  -- the multiplier term
  have hmult : compRate b (covDevLevelExp n p Bn (α / 2)) (Real.log (2 * p))
      ≤ (stepC₂ / 2 + stepC₁ + 2) * (172800 / b) ^ (1 / 3 : ℝ) * (4 * K ^ 2) ^ (1 / 6 : ℝ)
        * cltRateExp n p Bn := by
    rw [hD]
    refine (compRate_covDevLevelExp_le hn hb hBn hα2 hp hb2 h40).trans ?_
    have hD1 : bootRateExp n p Bn (α / 2) ≤ (4 * K ^ 2) ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hx0]
      exact Real.rpow_le_rpow (by positivity) hinner (by norm_num)
    have := compRateConst_nonneg
    calc _ ≤ (stepC₂ / 2 + stepC₁ + 2) * (172800 / b) ^ (1 / 3 : ℝ)
          * ((4 * K ^ 2) ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ)) := by gcongr
      _ = _ := by ring
  exact ⟨hΔb, hmult, thirdLevelExp_le hn hB0.le hα hΛ1 hb1 hK hs3',
    centeredBoundExp_le hn hB0.le hα hΛ1 hb1 hK⟩

/-- **[CCK17], Proposition 4.3, p. 2322, under (E.1), in the paper's form.** Let
`X₁, …, Xₙ` (`n ≥ 1`) be independent centered random vectors in `ℝᵖ` satisfying
(M.1) `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0`, (M.2) `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ Bₙ` and `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²`, and (E.1)
`E e^{|Xᵢⱼ|/Bₙ} ≤ 2`, with `Bₙ ≥ 1` and `log p ≥ 1`; let `B` be any matrix with `BBᵀ = Σ`
(so `Bη =ᵈ S^Y`). Let `α ∈ (0, e⁻¹)` with `log(1/α) ≤ K log(pn)`. Then there is a measurable
event `G` with `P(G) ≥ 1 − α` on which, for every rectangle `[a, c]` (closed, finite
endpoints), the empirical bootstrap statistic `S^{X*} = n^{-1/2} ∑ᵢ (Xᵢ* − X̄)` (realized on
the bootstrap space `ebMeasure` at the data `X(ω)`) satisfies
`|P*(S^{X*} ∈ [a, c]) − P(Bη ∈ [a, c])| ≤ C(b, K) D_n^{(1)}`,
`D_n^{(1)} = (Bₙ² log⁷(pn)/n)^{1/6}`, `C(b, K) = empBootConstExp b K`. That is,
`ρ^{EB}_n(A^{re}) ≤ C D_n^{(1)}` with probability at least `1 − α`.

The proof follows [CCK17], pp. 2347–2349: on the covariance event of Corollary 4.2
(probability `≥ 1 − α/2`) `b/2 ≤ Σ̂ⱼⱼ ≤ 6Bₙ²`; on the event of
`one_sub_le_measureReal_centeredData_of_expMoment` (probability `≥ 1 − α/2`) `L̂ₙ ≤ 32 Bₙ` and
`maxᵢ ‖Xᵢ − X̄‖` is below the threshold of `M̂ₙ(φₙ)`, so `M̂_{n,X}(φₙ) = 0`; the Gaussian part
`M̂_{n,Y}(φₙ)` is bounded through its exponential moments; Theorem 4.2 then applies with
`Lₙ = 32 Bₙ`. Outside the reduction (41) (`Bₙ² log⁷(pn)/n > c(b, K)`) the bound exceeds `1`.
For endpoints in `[−∞, ∞]` see `HighDimRectExtended.empBootstrap_rect_extRect_of_expMoment`. -/
theorem empBootstrap_rect_of_expMoment [NeZero n] [NeZero p]
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM21 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ Bn)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) {K : ℝ}
    (hK : Real.log (1 / α) ≤ K * Real.log (p * n)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |(ebMeasure (fun i => X i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
        ≤ empBootConstExp b K * cltRateExp n p Bn := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hB0 : 0 < Bn := by linarith
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hb1 : 1 ≤ Real.log (1 / α) := one_le_log_inv_of_lt_exp hα hαe
  have hℓΛ : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have hΛ1 : 1 ≤ Real.log (p * n) := hp.trans hℓΛ
  have hK0 : 0 ≤ K := by
    by_contra h
    push Not at h
    nlinarith
  set x := Bn ^ 2 * Real.log (p * n) ^ 7 / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hD : cltRateExp n p Bn = x ^ (1 / 6 : ℝ) := rfl
  have hsm := empBootSmallExp_pos hb hK0
  have hC0 : 0 ≤ 5 * rectCLTKey (b / 2) ^ 2 * (32 * (1 + 12 * √3) + 324)
      + (stepC₂ / 2 + stepC₁ + 2) * (172800 / b) ^ (1 / 3 : ℝ) * (4 * K ^ 2) ^ (1 / 6 : ℝ) := by
    have := compRateConst_nonneg
    positivity
  by_cases hs : x ≤ empBootSmallExp b K
  swap
  · -- outside (41) the bound is trivial
    push Not at hs
    refine ⟨univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun ω _ a c => ?_⟩
    have h6 : empBootSmallExp b K ^ (1 / 6 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow hsm.le hs.le (by norm_num)
    have h6p : 0 < empBootSmallExp b K ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hsm _
    calc _ ≤ 1 := abs_measureReal_sub_measureReal_le_one _ _ _ _
      _ = (empBootSmallExp b K ^ (1 / 6 : ℝ))⁻¹ * empBootSmallExp b K ^ (1 / 6 : ℝ) := by
          field_simp
      _ ≤ (empBootSmallExp b K ^ (1 / 6 : ℝ))⁻¹ * x ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ empBootConstExp b K * cltRateExp n p Bn := by
          rw [hD]
          unfold empBootConstExp
          gcongr
          exact le_add_of_nonneg_left hC0
  obtain ⟨hΔb, hmult, hthirdL, hcentB⟩ := empBootExp_levels hn hb hBn hα hαe hp hK hs
  have hα2 : 0 < α / 2 := by positivity
  have hcov := one_sub_le_measureReal_empCov_dev_of_expMoment hn hX hind h0 hB0 hE1i hE1 hM22 hα2
    (by linarith)
  have hthird := one_sub_le_measureReal_centeredData_of_expMoment hX hind hB0 hE1i hE1 hM21 hα hα1
  have hXv : Measurable fun ω (i : Fin n) => X i ω := Measurable.of_eval hX
  have hc1 : ∀ j, Continuous fun x : Fin n → Fin p → ℝ =>
      (n : ℝ)⁻¹ * ∑ i, |centeredData x i j| ^ 3 := fun j => by
    unfold centeredData dataMean; fun_prop
  have hc2 : ∀ i, Continuous fun x : Fin n → Fin p → ℝ => ‖centeredData x i‖ := fun i => by
    unfold centeredData dataMean; fun_prop
  have hG₂m : MeasurableSet {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
      ≤ thirdLevelExp n p Bn α)
    ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ centeredBoundExp n p Bn α} := by
    simp only [ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun j =>
      measurableSet_le ((hc1 j).measurable.comp hXv) measurable_const).inter
      (MeasurableSet.iInter fun i => measurableSet_le ((hc2 i).measurable.comp hXv)
        measurable_const)
  refine ⟨_, (measurableSet_empCov_dev_le (P := P) hX (covDevLevelExp n p Bn (α / 2))).inter
    hG₂m, ?_, fun ω hω a c => ?_⟩
  · have := add_sub_one_le_measureReal_inter (P := P)
      (s := {ω | ∀ j k, |empCov (fun i => X i ω) j k - popCov P X j k|
        ≤ covDevLevelExp n p Bn (α / 2)}) hG₂m
    linarith
  obtain ⟨hω1, hω2L, hω2c⟩ := hω
  -- the empirical variances
  have hvar : ∀ j, popCov P X j j ≤ 4 * Bn ^ 2 := fun j => by
    rw [popCov]
    refine inv_mul_sum_le_of_forall_le hn fun i => ?_
    have h1 := integral_sq_le_of_exp hB0 (hE1i i j)
    have h2 := hE1 i j
    simp only [← sq]
    nlinarith
  have hbpop : ∀ j, b ≤ popCov P X j j := fun j => by
    rw [popCov]; simpa only [sq] using hM1 j
  have hdiag : ∀ j, b / 2 ≤ empCov (fun i => X i ω) j j := fun j => by
    have := (abs_le.1 ((hω1 j j).trans hΔb)).1
    linarith [hbpop j]
  have hdiagU : ∀ j, empCov (fun i => X i ω) j j ≤ 6 * Bn ^ 2 := fun j => by
    have := (abs_le.1 ((hω1 j j).trans hΔb)).2
    linarith [hbpop j, hvar j]
  have key := empBootstrap_rect_le_of_small (fun i => X i ω) B hb hB0 hK0 hp
    (le_sum_sq_of_popCov B hB hM1) (fun j k => by rw [hB]; exact hω1 j k) hdiag hdiagU
    (fun j => (hω2L j).trans hthirdL) (fun i => (hω2c i).trans hcentB) hs hmult a c
  have hD0 : 0 ≤ cltRateExp n p Bn := by rw [hD]; exact Real.rpow_nonneg hx0 _
  calc _ ≤ _ := key
    _ = (5 * rectCLTKey (b / 2) ^ 2 * (32 * (1 + 12 * √3) + 324)
        + (stepC₂ / 2 + stepC₁ + 2) * (172800 / b) ^ (1 / 3 : ℝ) * (4 * K ^ 2) ^ (1 / 6 : ℝ))
          * cltRateExp n p Bn := by ring
    _ ≤ empBootConstExp b K * cltRateExp n p Bn := by
        refine mul_le_mul_of_nonneg_right ?_ hD0
        unfold empBootConstExp
        exact le_add_of_nonneg_right (by positivity)

end Prop43E1

/-! ### The bound on `L̂ₙ` under (E.2) -/

section ThirdMomentE2

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The level of `L̂ₙ` under (E.2) at confidence `1 − α/2` (the library's own): with the
truncation level `s = envLevelPoly n B q α = B (8n/α)^{1/q}` and
`t = bernsteinLevel n s³ (s³B) (log(8p/α))`, `L̂ₙ^{E2}(α) = 8 (B + t)`. -/
noncomputable def thirdLevelPoly (n p : ℕ) (B q α : ℝ) : ℝ :=
  8 * (B + bernsteinLevel n (envLevelPoly n B q α ^ 3) (envLevelPoly n B q α ^ 3 * B)
    (Real.log (8 * p / α)))

/-- **High-probability bound on `L̂ₙ` under (E.2)** (the library's form of [CCK17], proof of
Proposition 4.3, case (E.2), p. 2349, which uses Lemmas E.3 and E.4(ii) with `s = q/3`). Let
`X₁, …, Xₙ` be independent random vectors in `ℝᵖ` (`n ≥ 1`) with (E.2)
`E (maxⱼ |Xᵢⱼ|/B)^q ≤ 2` for some `q > 0` and the `k = 1` part of (M.2) in lower-integral
form, `n⁻¹ ∑ᵢ ∫⁻ |Xᵢⱼ|³ ≤ B`. Then for `0 < α ≤ 1`, with probability at least `1 − α/2`,
`L̂ₙ ≤ thirdLevelPoly n p B q α` and `maxᵢ ‖Xᵢ − X̄‖ ≤ 2 B (8n/α)^{1/q}`. Here all `‖Xᵢ‖` are at
most `s = B (8n/α)^{1/q}` with probability at least `1 − α/4` (Markov's inequality and a union
bound), so the exceedance sum vanishes. -/
theorem one_sub_le_measureReal_centeredData_of_polyMoment [NeZero n] [NeZero p]
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    {B q : ℝ} (hB : 0 < B) (hq : 0 < q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    (hM21 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P ≤ ENNReal.ofReal B)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 - α / 2 ≤ P.real {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
        ≤ thirdLevelPoly n p B q α)
      ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ 2 * envLevelPoly n B q α} := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  set s := envLevelPoly n B q α with hs
  have hs0 : 0 < s := by rw [hs, envLevelPoly]; positivity
  set ℓ := Real.log (8 * p / α)
  have hℓ : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hα]; nlinarith)
  set t := bernsteinLevel n (s ^ 3) (s ^ 3 * B) ℓ
  have ht : 0 < t := bernsteinLevel_pos hn (by positivity) (by positivity) hℓ
  have hBs : (B / s) ^ q = α / (8 * n) := by
    rw [hs, envLevelPoly, div_mul_rpow_inv_rpow hB (by positivity) hq.ne', inv_div]
  have hW : P {ω | 0 < exceedSum X s ω} ≤ ENNReal.ofReal (α / 4) := by
    have hsub : {ω | 0 < exceedSum X s ω} ⊆ ⋃ i, {ω | s < ‖X i ω‖} := by
      intro ω hω
      by_contra hcon
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hcon
      have : exceedSum X s ω = 0 := Finset.sum_eq_zero fun i _ =>
        indicator_of_notMem (show X i ω ∉ {x : Fin p → ℝ | s < ‖x‖} from not_lt.2 (hcon i)) _
      exact (lt_irrefl (0 : ℝ)) (this ▸ hω)
    calc P {ω | 0 < exceedSum X s ω} ≤ P (⋃ i, {ω | s < ‖X i ω‖}) := measure_mono hsub
      _ ≤ ∑ i, P {ω | s < ‖X i ω‖} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal (2 * (B / s) ^ q) := by
          gcongr with i
          exact measure_lt_norm_le_of_rpow hB hq hs0 (hE2i i) (hE2 i)
      _ = ENNReal.ofReal (α / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hBs,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          field_simp
          ring
  have hbern : (p : ℝ) * (2 * exp (-(1 / 2) * (n * t ^ 2 / (s ^ 3 * B + s ^ 3 * t)))) ≤ α / 4 := by
    have h := exp_bernstein_le hn (by positivity : 0 ≤ s ^ 3)
      (by positivity : 0 < s ^ 3 * B) hℓ.le
    have hx : rexp (-ℓ) = α / (8 * p) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc _ ≤ (p : ℝ) * (2 * (α / (8 * p))) := by rw [← hx]; gcongr
      _ = α / 4 := by field_simp; ring
  have h := one_sub_le_measureReal_centeredData_trunc hX hind hB.le hM21 hs0.le ht
    (by positivity : (0 : ℝ) ≤ α / 4) hW
  have hmono : P.real {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
        ≤ 8 * (B + t + 0 ^ 3 / n)) ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ 2 * (s + 0)}
      ≤ P.real {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
        ≤ thirdLevelPoly n p B q α)
      ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ 2 * envLevelPoly n B q α} := by
    refine measureReal_mono (fun ω hω => ?_)
    obtain ⟨h1, h2⟩ := hω
    refine ⟨fun j => (h1 j).trans_eq ?_, fun i => (h2 i).trans_eq (by rw [add_zero])⟩
    simp only [thirdLevelPoly, t, ℓ, s]
    norm_num
  linarith

end ThirdMomentE2

/-! ### Arithmetic under (41)–(42) -/

section ArithmeticE2

variable {n p : ℕ}

/-- `s² log³(pn)/n = 8^{2/q} D_{n,q}^{(2)}(α)³` for `s = B (8n/α)^{1/q}`: the truncation level of
`thirdLevelPoly` in terms of [CCK17]'s rate (p. 2319). -/
lemma envLevelPoly_sq_mul (hn : 0 < n) {B q α Λ : ℝ} (hα : 0 < α) :
    envLevelPoly n B q α ^ 2 * Λ ^ 3 / n
      = (8 : ℝ) ^ (2 / q) * (B ^ 2 * Λ ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : envLevelPoly n B q α ^ 2 = B ^ 2 * (8 * n / α) ^ (2 / q) := by
    rw [envLevelPoly, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    congr 2
    push_cast
    ring
  have h2 : (8 * n / α : ℝ) ^ (2 / q) = (8 : ℝ) ^ (2 / q) * (n : ℝ) ^ (2 / q) / α ^ (2 / q) := by
    rw [Real.div_rpow (by positivity) hα.le, Real.mul_rpow (by norm_num) hn0.le]
  have h3 : (n : ℝ) ^ (1 - 2 / q) = n / (n : ℝ) ^ (2 / q) := by
    rw [Real.rpow_sub hn0, Real.rpow_one]
  have h4 : 0 < (n : ℝ) ^ (2 / q) := Real.rpow_pos_of_pos hn0 _
  have h5 : 0 < α ^ (2 / q) := Real.rpow_pos_of_pos hα _
  rw [h1, h2, h3]
  field_simp

/-- **The level `L̂ₙ^{E2}(α)`**: if `log(8p/α) ≤ (4 + K) log(pn)` and `B ≥ 0`, then
`thirdLevelPoly n p B q α ≤ 32 B + 24 (4 + K) s³ log(pn)/n` with `s = B (8n/α)^{1/q}`
([CCK17]'s `Lₙ = C(Bₙ + Bₙ³ n^{-1+3/q} α^{-3/q} log p)`, p. 2349, up to the logarithm). -/
lemma thirdLevelPoly_le (hn : 0 < n) {B q α K : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hℓ0 : 0 ≤ Real.log (8 * p / α))
    (hℓ : Real.log (8 * p / α) ≤ (4 + K) * Real.log (p * n)) :
    thirdLevelPoly n p B q α
      ≤ 32 * B + 24 * (4 + K) * envLevelPoly n B q α ^ 3 * Real.log (p * n) / n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs0 : 0 ≤ envLevelPoly n B q α :=
    mul_nonneg hB (Real.rpow_nonneg (div_nonneg (by positivity) hα.le) _)
  unfold thirdLevelPoly bernsteinLevel
  generalize envLevelPoly n B q α = s at *
  generalize Real.log (8 * p / α) = ℓ at *
  set u := s ^ 3 * ℓ / n with hu
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (pow_nonneg hs0 3) hℓ0) hn0.le
  have hsq : √(2 * (s ^ 3 * B) * ℓ / n) ≤ B / 2 + u := by
    rw [Real.sqrt_le_left (by linarith)]
    have e : 2 * (s ^ 3 * B) * ℓ / n = 2 * B * u := by rw [hu]; ring
    rw [e]
    nlinarith [sq_nonneg (B / 2 - u)]
  have h2 : 2 * s ^ 3 * ℓ / n = 2 * u := by rw [hu]; ring
  have hu' : u ≤ (4 + K) * s ^ 3 * Real.log (p * n) / n := by
    rw [hu]
    have := mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ s ^ 3)
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  rw [h2]
  have e3 : 24 * (4 + K) * s ^ 3 * Real.log (p * n) / n
      = 24 * ((4 + K) * s ^ 3 * Real.log (p * n) / n) := by ring
  rw [e3]
  linarith

end ArithmeticE2

/-! ### Proposition 4.3 under (E.2) -/

section Prop43E2

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The diagonal of `Σ` under (E.2) with `q ≥ 2`: `Σⱼⱼ = n⁻¹ ∑ᵢ E Xᵢⱼ² ≤ 3B²`. -/
lemma popCov_diag_le_of_rpow (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ} {B q : ℝ} (hB : 0 < B)
    (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2) (j : Fin p) :
    popCov P X j j ≤ 3 * B ^ 2 := by
  rw [popCov]
  refine inv_mul_sum_le_of_forall_le hn fun i => ?_
  have hpt : ∀ ω, X i ω j * X i ω j ≤ B ^ 2 * (1 + (‖X i ω‖ / B) ^ q) := fun ω => by
    have h1 : X i ω j * X i ω j ≤ ‖X i ω‖ ^ 2 := by
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm _ _) 2
    have h2 : ‖X i ω‖ ^ 2 = B ^ 2 * (‖X i ω‖ / B) ^ 2 := by field_simp
    have h3 := sq_le_one_add_rpow (div_nonneg (norm_nonneg (X i ω)) hB.le) hq
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  calc ∫ ω, X i ω j * X i ω j ∂P ≤ ∫ ω, B ^ 2 * (1 + (‖X i ω‖ / B) ^ q) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => mul_self_nonneg _)
          (((integrable_const 1).add (hE2i i)).const_mul _) (ae_of_all _ hpt)
    _ ≤ 3 * B ^ 2 := by
        rw [integral_const_mul, integral_add (integrable_const 1) (hE2i i)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        have := hE2 i
        nlinarith [sq_nonneg B]

/-- The covariance level under (E.2) in terms of [CCK17]'s rates (from the proof of
`compRate_covDevLevelPoly_le`): under (40),
`Δₙ^{E2}(α) ≤ 124 (Bₙ² log⁵(pn) log²(1/α)/n)^{1/2} + 400 (5 + q) D_{n,q}^{(2)}(α)³`. -/
lemma covDevLevelPoly_le_rate (hn : 0 < n) [NeZero p] {Bn q α : ℝ} (hB : 1 ≤ Bn) (hq : 2 ≤ q)
    (hα : 0 < α) (hp : 1 ≤ Real.log p) (hb' : 1 ≤ Real.log (1 / α))
    (h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n) :
    covDevLevelPoly n p Bn q α
      ≤ 124 * √(Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 / n)
        + 400 * (5 + q) * (Bn ^ 2 * Real.log (p * n) ^ 3
          / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hlpn : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have ha : 1 ≤ Real.log (p * n) := hp.trans hlpn
  have hα1 : α ≤ 1 := by
    by_contra h
    push Not at h
    have : Real.log (1 / α) ≤ 0 :=
      Real.log_nonpos (by positivity) (by rw [div_le_one hα]; exact h.le)
    linarith
  obtain ⟨hs2, hr2, hβ₁, hβ₂, hAb, hA0, hA1, hαn⟩ :=
    truncLevelPoly_facts (B := Bn) hn (by linarith) hq hα hα1
  obtain ⟨hℓ₁, hℓ₁0, hℓ₂, hℓ₂0, -, -, -, -⟩ := log_mul_div_alpha_bounds hp1 hn1 hα ha hb'
  obtain ⟨hℓ₁', hℓ₂'⟩ := log_mul_div_alpha_bounds_add hp1 hn1 hα
  have hΔle : covDevLevelPoly n p Bn q α
      ≤ 124 * √(Bn ^ 2 * Real.log (p * n) * Real.log (1 / α) ^ 2 / n)
        + 400 * (5 + q) * (Bn ^ 2 * Real.log (p * n) * (((n : ℝ) ^ (1 / q)) ^ 2
          / (n * (α ^ (1 / (2 * q))) ^ 4))) := by
    unfold covDevLevelPoly bernsteinLevel
    exact covDevLevelPoly_le_aux hn1 hB ha hb' (by linarith) hA0 hA1 hs2 hr2 hβ₁ hβ₂ hAb
      hℓ₁ hℓ₁' hℓ₁0 hℓ₂ hℓ₂' hℓ₂0 h40
  refine hΔle.trans (add_le_add ?_ ?_)
  · have : Real.log (p * n) ≤ Real.log (p * n) ^ 5 := le_self_pow₀ ha (by norm_num)
    gcongr
  · rw [hαn]
    have hM0 : 0 < ((n : ℝ) ^ (1 / q)) ^ 2 := by
      have := Real.rpow_pos_of_pos hn0 (1 / q); positivity
    have : Real.log (p * n) ≤ Real.log (p * n) ^ 3 := le_self_pow₀ ha (by norm_num)
    have e : Bn ^ 2 * Real.log (p * n) ^ 3
        / ((n : ℝ) * (α ^ (1 / (2 * q))) ^ 4 / ((n : ℝ) ^ (1 / q)) ^ 2)
        = Bn ^ 2 * Real.log (p * n) ^ 3 * (((n : ℝ) ^ (1 / q)) ^ 2
          / (n * (α ^ (1 / (2 * q))) ^ 4)) := by
      field_simp
    rw [e]
    gcongr

/-- The smallness level of the reduction (41) for Proposition 4.3 under (E.2) (the library's
own explicit function of `b` and `K`): `min(κ/72, 1/(640 (1 + K)³), (b/(1000 (1 + K)))²)`,
`κ = (rectCLTKey (b/2)/4)³`. -/
noncomputable def empBootSmallPoly (b K : ℝ) : ℝ :=
  min ((rectCLTKey (b / 2) / 4) ^ 3 / 72)
    (min (1 / (640 * (1 + K) ^ 3)) ((b / (1000 * (1 + K))) ^ 2))

/-- The smallness level of the reduction (42) for Proposition 4.3 under (E.2), applied to
`D_{n,q}^{(2)}(α)³` (the library's own): `min(1, b/(3200 (5 + q)))`. -/
noncomputable def empBootSmallPolyTail (b q : ℝ) : ℝ := min 1 (b / (3200 * (5 + q)))

/-- The constant of Proposition 4.3 under (E.2) (the library's own explicit function of `b`,
`q` and `K`): with `K' = rectCLTKey (b/2)`, `c₀ = 1 + 12√3`, `c = stepC₂/2 + stepC₁ + 2` and
`C₂ = (c₀² · 589824 (4 + K)²)^{1/6}`,
`C(b, q, K) = 5K'² (C₂ + 324) + c (19200 (5 + q)/b)^{1/3} ((4K²)^{1/6} + 2^{1/3})
  + empBootSmallPoly b K^{-1/6} + empBootSmallPolyTail b q^{-1/3}`. -/
noncomputable def empBootConstPoly (b q K : ℝ) : ℝ :=
  5 * rectCLTKey (b / 2) ^ 2
      * (((1 + 12 * √3) ^ 2 * (589824 * (4 + K) ^ 2)) ^ (1 / 6 : ℝ) + 324)
    + (stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b) ^ (1 / 3 : ℝ)
      * ((4 * K ^ 2) ^ (1 / 6 : ℝ) + 2 ^ (1 / 3 : ℝ))
    + (empBootSmallPoly b K ^ (1 / 6 : ℝ))⁻¹ + (empBootSmallPolyTail b q ^ (1 / 3 : ℝ))⁻¹

/-- **The covariance and multiplier levels under (41)–(42) for Proposition 4.3 under (E.2).**
Write `x = Bₙ² log⁷(pn)/n` and `y = D_{n,q}^{(2)}(α)³`. If `n ≥ 1`, `b > 0`, `Bₙ ≥ 1`,
`q ≥ 2`, `α ∈ (0, e⁻¹)`, `log p ≥ 1`, `log(1/α) ≤ K log(pn)`, `x ≤ empBootSmallPoly b K` and
`y ≤ empBootSmallPolyTail b q`, then the covariance level at confidence `1 − α/2` is at most `b/2`,
and the multiplier error at that level is at most
`c (19200(5 + q)/b)^{1/3} ((4K²)^{1/6} D_n^{(1)} + 2^{1/3} D_{n,q}^{(2)}(α))`. -/
lemma empBootPoly_cov_levels (hn : 0 < n) [NeZero p] {b Bn q α K : ℝ} (hb : 0 < b)
    (hBn : 1 ≤ Bn) (hq : 2 ≤ q) (hα : 0 < α) (hαe : α < rexp (-1)) (hp : 1 ≤ Real.log p)
    (hK : Real.log (1 / α) ≤ K * Real.log (p * n))
    (hsx : Bn ^ 2 * Real.log (p * n) ^ 7 / n ≤ empBootSmallPoly b K)
    (hsy : Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))
      ≤ empBootSmallPolyTail b q) :
    covDevLevelPoly n p Bn q (α / 2) ≤ b / 2
      ∧ compRate b (covDevLevelPoly n p Bn q (α / 2)) (Real.log (2 * p))
        ≤ (stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b) ^ (1 / 3 : ℝ)
          * ((4 * K ^ 2) ^ (1 / 6 : ℝ) * cltRateExp n p Bn + 2 ^ (1 / 3 : ℝ) *
            bootRatePoly n p Bn q α) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : 0 < q := by linarith
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hb1 : 1 ≤ Real.log (1 / α) := one_le_log_inv_of_lt_exp hα hαe
  have hℓΛ : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have hΛ1 : 1 ≤ Real.log (p * n) := hp.trans hℓΛ
  have hK0 : 0 ≤ K := by
    by_contra h
    push Not at h
    nlinarith
  have hK1 : 0 < 1 + K := by linarith
  generalize hΛ : Real.log (p * n) = Λ at *
  generalize hxd : Bn ^ 2 * Λ ^ 7 / n = x at *
  generalize hyd : Bn ^ 2 * Λ ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)) = y at *
  have hx0 : 0 ≤ x := by rw [← hxd]; positivity
  have hden : 0 < α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
    mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hn0 _)
  have hy0 : 0 ≤ y := by rw [← hyd]; positivity
  have hD1 : cltRateExp n p Bn = x ^ (1 / 6 : ℝ) := by rw [cltRateExp, hΛ, hxd]
  have hD2 : bootRatePoly n p Bn q α = y ^ (1 / 3 : ℝ) := by rw [bootRatePoly, hΛ, hyd]
  have hs3 : x ≤ 1 / (640 * (1 + K) ^ 3) := hsx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : x ≤ (b / (1000 * (1 + K))) ^ 2 :=
    hsx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hyb : y ≤ b / (3200 * (5 + q)) := hsy.trans (min_le_right _ _)
  have hs3' : 640 * (1 + K) ^ 3 * x ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hs3; linarith
  -- logarithms for the level `α/2`
  have hα2 : 0 < α / 2 := by positivity
  have hb2 : 1 ≤ Real.log (1 / (α / 2)) :=
    hb1.trans (Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ hα hα2]; linarith))
  have hlog2 : Real.log (1 / (α / 2)) ≤ 2 * K * Λ := by
    have := log_two_div_le hα hb1; linarith
  have hK2x : 4 * K ^ 2 * x ≤ 1 := by
    have h1 : K ^ 2 ≤ (1 + K) ^ 2 := pow_le_pow_left₀ hK0 (by linarith) 2
    have h2 : (1 + K) ^ 2 ≤ (1 + K) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 0 ≤ (1 + K) ^ 3 := by positivity
    have : 4 * K ^ 2 ≤ 640 * (1 + K) ^ 3 := by linarith
    calc 4 * K ^ 2 * x ≤ 640 * (1 + K) ^ 3 * x := mul_le_mul_of_nonneg_right this hx0
      _ ≤ 1 := hs3'
  have hinner : Bn ^ 2 * Λ ^ 5 * Real.log (1 / (α / 2)) ^ 2 / n ≤ 4 * K ^ 2 * x := by
    rw [div_le_iff₀ hn0, ← hxd]
    have hsq : Real.log (1 / (α / 2)) ^ 2 ≤ 4 * K ^ 2 * Λ ^ 2 :=
      (pow_le_pow_left₀ (by linarith) hlog2 2).trans_eq (by ring)
    calc _ ≤ Bn ^ 2 * Λ ^ 5 * (4 * K ^ 2 * Λ ^ 2) := by gcongr
      _ = _ := by field_simp
  have h40 : Bn ^ 2 * Λ ^ 5 * Real.log (1 / (α / 2)) ^ 2 ≤ n := by
    have := (div_le_iff₀ hn0).1 (hinner.trans hK2x)
    linarith
  -- `y` at the level `α/2`
  have h2q : (2 : ℝ) ^ (2 / q) ≤ 2 := by
    calc (2 : ℝ) ^ (2 / q) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hq0]; exact hq)
      _ = 2 := Real.rpow_one 2
  have hy2 : Bn ^ 2 * Λ ^ 3 / ((α / 2) ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)) ≤ 2 * y := by
    rw [Real.div_rpow hα.le (by norm_num), ← hyd]
    have h2p : 0 < (2 : ℝ) ^ (2 / q) := Real.rpow_pos_of_pos (by norm_num) _
    have e : Bn ^ 2 * Λ ^ 3 / (α ^ (2 / q) / 2 ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))
        = 2 ^ (2 / q) * (Bn ^ 2 * Λ ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))) := by
      field_simp
    rw [e]
    gcongr
  have hΛ' : Real.log (p * n) = Λ := hΛ
  refine ⟨?_, ?_⟩
  · refine (covDevLevelPoly_le_rate hn hBn hq hα2 hp hb2
      (by rw [hΛ']; exact h40)).trans ?_
    rw [hΛ']
    have hsx' : √x ≤ b / (1000 * (1 + K)) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hs4
    have h1 : √(Bn ^ 2 * Λ ^ 5 * Real.log (1 / (α / 2)) ^ 2 / n) ≤ 2 * K * √x := by
      calc _ ≤ √(4 * K ^ 2 * x) := Real.sqrt_le_sqrt hinner
        _ = 2 * K * √x := by
            rw [Real.sqrt_mul (by positivity), show 4 * K ^ 2 = (2 * K) ^ 2 by ring,
              Real.sqrt_sq (by linarith)]
    have h2 : 2 * K * √x ≤ b / 500 := by
      calc 2 * K * √x ≤ 2 * (1 + K) * (b / (1000 * (1 + K))) := by gcongr; linarith
        _ = b / 500 := by field_simp; ring
    have h3 : 400 * (5 + q) * (Bn ^ 2 * Λ ^ 3 / ((α / 2) ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)))
        ≤ b / 4 := by
      calc _ ≤ 400 * (5 + q) * (2 * (b / (3200 * (5 + q)))) := by
            gcongr; exact hy2.trans (by linarith)
        _ = b / 4 := by field_simp; ring
    linarith
  · refine (compRate_covDevLevelPoly_le hn hb hBn hq hα2 (by linarith) hp hb2
      (by rw [hΛ']; exact h40)).trans ?_
    have hc1 : bootRateExp n p Bn (α / 2) ≤ (4 * K ^ 2) ^ (1 / 6 : ℝ) * cltRateExp n p Bn := by
      rw [hD1, ← Real.mul_rpow (by positivity) hx0, bootRateExp, hΛ']
      exact Real.rpow_le_rpow (by positivity) hinner (by norm_num)
    have hc2 : bootRatePoly n p Bn q (α / 2) ≤ 2 ^ (1 / 3 : ℝ) * bootRatePoly n p Bn q α := by
      rw [hD2, ← Real.mul_rpow (by norm_num) hy0, bootRatePoly, hΛ']
      have : 0 < (α / 2) ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
        mul_pos (Real.rpow_pos_of_pos hα2 _) (Real.rpow_pos_of_pos hn0 _)
      exact Real.rpow_le_rpow (by positivity) hy2 (by norm_num)
    have := compRateConst_nonneg
    have h5 : 0 ≤ 19200 * (5 + q) / b := div_nonneg (by linarith) hb.le
    gcongr

/-- **The level `L` and the main term under (41)–(42) for Proposition 4.3 under (E.2).** With
`x`, `y` as in `empBootPoly_cov_levels`, `s = B (8n/α)^{1/q}` and
`L = 32 Bₙ + 24 (4 + K) s³ log(pn)/n`: `thirdLevelPoly n p Bₙ q α ≤ L`, `(2s)³ log p ≤ κ c₀ L n`,
`((c₀ L)² log⁷ p/n)^{1/6} ≤ C₂ (D_n^{(1)} + D_{n,q}^{(2)}(α))`, `72 x ≤ κ` and `x ≤ 1`
(`κ = (rectCLTKey (b/2)/4)³`, `c₀ = 1 + 12√3`, `C₂ = (c₀² · 589824 (4 + K)²)^{1/6}`). -/
lemma empBootPoly_L_levels (hn : 0 < n) [NeZero p] {b Bn q α K : ℝ} (hB0 : 0 < Bn)
    (hq : 2 ≤ q) (hα : 0 < α) (hαe : α < rexp (-1)) (hp : 1 ≤ Real.log p)
    (hK : Real.log (1 / α) ≤ K * Real.log (p * n))
    (hsx : Bn ^ 2 * Real.log (p * n) ^ 7 / n ≤ empBootSmallPoly b K)
    (hsy : Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))
      ≤ empBootSmallPolyTail b q) :
    thirdLevelPoly n p Bn q α
        ≤ 32 * Bn + 24 * (4 + K) * envLevelPoly n Bn q α ^ 3 * Real.log (p * n) / n
      ∧ (2 * envLevelPoly n Bn q α) ^ 3 * Real.log p
        ≤ (rectCLTKey (b / 2) / 4) ^ 3 * ((1 + 12 * √3)
          * (32 * Bn + 24 * (4 + K) * envLevelPoly n Bn q α ^ 3 * Real.log (p * n) / n)) * n
      ∧ (((1 + 12 * √3)
          * (32 * Bn + 24 * (4 + K) * envLevelPoly n Bn q α ^ 3 * Real.log (p * n) / n)) ^ 2
          * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        ≤ ((1 + 12 * √3) ^ 2 * (589824 * (4 + K) ^ 2)) ^ (1 / 6 : ℝ)
          * (cltRateExp n p Bn + bootRatePoly n p Bn q α)
      ∧ 72 * (Bn ^ 2 * Real.log (p * n) ^ 7 / n) ≤ (rectCLTKey (b / 2) / 4) ^ 3
      ∧ Bn ^ 2 * Real.log (p * n) ^ 7 / n ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : 0 < q := by linarith
  have hℓΛ : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have hΛ1 : 1 ≤ Real.log (p * n) := hp.trans hℓΛ
  have hb1 : 1 ≤ Real.log (1 / α) := one_le_log_inv_of_lt_exp hα hαe
  have hK0 : 0 ≤ K := by
    by_contra h
    push Not at h
    nlinarith
  have hK1 : 0 < 1 + K := by linarith
  have hκ8 : 8 ≤ (rectCLTKey (b / 2) / 4) ^ 3 := by
    have : (2 : ℝ) ≤ rectCLTKey (b / 2) / 4 := by linarith [eight_le_rectCLTKey (b / 2)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 3]
  have hc₀1 : 1 ≤ 1 + 12 * √3 := by have := Real.sqrt_nonneg 3; linarith
  have hℓ0 : 0 ≤ Real.log (8 * p / α) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα]; nlinarith [hαe.le.trans (Real.exp_le_one_iff.2
      (by norm_num : (-1 : ℝ) ≤ 0))])
  have hℓ : Real.log (8 * p / α) ≤ (4 + K) * Real.log (p * n) := by
    have := (log_mul_div_alpha_bounds_add hp1 hn1 hα).2
    nlinarith
  have hthird := thirdLevelPoly_le hn hB0.le hα hℓ0 hℓ (q := q)
  have hsq : envLevelPoly n Bn q α ^ 2 * Real.log (p * n) ^ 3 / n
      ≤ 8 * (Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))) := by
    rw [envLevelPoly_sq_mul hn hα]
    have h8 : (8 : ℝ) ^ (2 / q) ≤ 8 := by
      calc (8 : ℝ) ^ (2 / q) ≤ 8 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hq0]; exact hq)
        _ = 8 := Real.rpow_one 8
    have : 0 ≤ Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)) := by
      have : 0 < α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
        mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hn0 _)
      positivity
    gcongr
  have hs0 : 0 ≤ envLevelPoly n Bn q α :=
    mul_nonneg hB0.le (Real.rpow_nonneg (div_nonneg (by positivity) hα.le) _)
  have hD1 : cltRateExp n p Bn = (Bn ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := rfl
  have hD2 : bootRatePoly n p Bn q α
      = (Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))) ^ (1 / 3 : ℝ) :=
    rfl
  rw [hD1, hD2]
  have hy0 : 0 ≤ Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)) := by
    have : 0 < α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
      mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hn0 _)
    positivity
  have hx0 : 0 ≤ Bn ^ 2 * Real.log (p * n) ^ 7 / n :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 7)) hn0.le
  generalize hΛ : Real.log (p * n) = Λ at *
  generalize Real.log p = ℓp at *
  generalize envLevelPoly n Bn q α = s at *
  generalize hxd : Bn ^ 2 * Λ ^ 7 / n = x at *
  generalize hyd : Bn ^ 2 * Λ ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)) = y at *
  have hs1 : x ≤ (rectCLTKey (b / 2) / 4) ^ 3 / 72 := hsx.trans (min_le_left _ _)
  have hs3 : x ≤ 1 / (640 * (1 + K) ^ 3) := hsx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hy1 : y ≤ 1 := hsy.trans (min_le_left _ _)
  have hx1 : x ≤ 1 := by
    have h1 : 1 ≤ (1 + K) ^ 3 := one_le_pow₀ (by linarith)
    rw [le_div_iff₀ (by positivity)] at hs3
    nlinarith
  set κ' := (rectCLTKey (b / 2) / 4) ^ 3
  set c₀ := 1 + 12 * √3
  have hlam0 : 0 ≤ 24 * (4 + K) * s ^ 3 * Λ / n := by positivity
  generalize hlam : 24 * (4 + K) * s ^ 3 * Λ / n = lam at hthird hlam0 ⊢
  refine ⟨hthird, ?_, ?_, by linarith, hx1⟩
  · -- the threshold condition
    have h1 : (2 * s) ^ 3 * ℓp ≤ lam * n := by
      rw [← hlam, div_mul_cancel₀ _ hn0.ne']
      have h0 : 0 ≤ s ^ 3 * Λ := by positivity
      calc (2 * s) ^ 3 * ℓp ≤ (2 * s) ^ 3 * Λ := by gcongr
        _ = 8 * (s ^ 3 * Λ) := by ring
        _ ≤ (24 * (4 + K)) * (s ^ 3 * Λ) := mul_le_mul_of_nonneg_right (by linarith) h0
        _ = 24 * (4 + K) * s ^ 3 * Λ := by ring
    have h2 : lam ≤ κ' * (c₀ * (32 * Bn + lam)) := by
      have h1' : 1 ≤ κ' * c₀ := one_le_mul_of_one_le_of_one_le (by linarith) hc₀1
      calc lam ≤ 32 * Bn + lam := by linarith
        _ ≤ κ' * c₀ * (32 * Bn + lam) := le_mul_of_one_le_left (by linarith) h1'
        _ = _ := by ring
    calc _ ≤ lam * n := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hn0.le
  · -- the main term
    have hlamsq : lam ^ 2 * Λ ^ 7 / n ≤ 294912 * (4 + K) ^ 2 * y ^ 3 := by
      have e : lam ^ 2 * Λ ^ 7 / n = 576 * (4 + K) ^ 2 * (s ^ 2 * Λ ^ 3 / n) ^ 3 := by
        rw [← hlam]; field_simp; ring
      rw [e]
      have : (s ^ 2 * Λ ^ 3 / n) ^ 3 ≤ (8 * y) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hsq 3
      calc 576 * (4 + K) ^ 2 * (s ^ 2 * Λ ^ 3 / n) ^ 3 ≤ 576 * (4 + K) ^ 2 * (8 * y) ^ 3 := by
            gcongr
        _ = _ := by ring
    have hL2 : (32 * Bn + lam) ^ 2 ≤ 2 * (32 * Bn) ^ 2 + 2 * lam ^ 2 := by
      have h := sq_nonneg (32 * Bn - lam)
      have e : (32 * Bn + lam) ^ 2 + (32 * Bn - lam) ^ 2 = 2 * (32 * Bn) ^ 2 + 2 * lam ^ 2 := by
        ring
      linarith
    have h7 : ℓp ^ 7 ≤ Λ ^ 7 := pow_le_pow_left₀ (by linarith) hℓΛ 7
    have hK16 : (16 : ℝ) ≤ (4 + K) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (4 : ℝ) ≤ 4 + K) 2
      linarith
    have hin : (c₀ * (32 * Bn + lam)) ^ 2 * ℓp ^ 7 / n
        ≤ c₀ ^ 2 * (589824 * (4 + K) ^ 2) * (x + y ^ 3) := by
      calc (c₀ * (32 * Bn + lam)) ^ 2 * ℓp ^ 7 / n
          ≤ (c₀ * (32 * Bn + lam)) ^ 2 * Λ ^ 7 / n := by gcongr
        _ = c₀ ^ 2 * ((32 * Bn + lam) ^ 2 * Λ ^ 7 / n) := by ring
        _ ≤ c₀ ^ 2 * ((2 * (32 * Bn) ^ 2 + 2 * lam ^ 2) * Λ ^ 7 / n) := by gcongr
        _ = c₀ ^ 2 * (2048 * x + 2 * (lam ^ 2 * Λ ^ 7 / n)) := by rw [← hxd]; ring
        _ ≤ c₀ ^ 2 * (2048 * x + 2 * (294912 * (4 + K) ^ 2 * y ^ 3)) := by gcongr
        _ ≤ c₀ ^ 2 * (589824 * (4 + K) ^ 2 * (x + y ^ 3)) := by
            have h2048 : 2048 * x ≤ 589824 * (4 + K) ^ 2 * x :=
              mul_le_mul_of_nonneg_right (by linarith) hx0
            gcongr
            linarith
        _ = _ := by ring
    have hy3 : (y ^ 3) ^ (1 / 6 : ℝ) ≤ y ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
      exact Real.rpow_le_rpow_of_exponent_ge' hy0 hy1 (by norm_num) (by norm_num)
    calc _ ≤ (c₀ ^ 2 * (589824 * (4 + K) ^ 2) * (x + y ^ 3)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hin (by norm_num)
      _ = (c₀ ^ 2 * (589824 * (4 + K) ^ 2)) ^ (1 / 6 : ℝ) * (x + y ^ 3) ^ (1 / 6 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (c₀ ^ 2 * (589824 * (4 + K) ^ 2)) ^ (1 / 6 : ℝ)
          * (x ^ (1 / 6 : ℝ) + (y ^ 3) ^ (1 / 6 : ℝ)) := by
          gcongr
          exact Real.rpow_add_le_add_rpow hx0 (by positivity) (by norm_num) (by norm_num)
      _ ≤ _ := by gcongr

/-- The constant `empBootConstPoly b q K` is at least `1`, at least `empBootSmallPoly b K^{-1/6}`
and at least `empBootSmallPolyTail b q^{-1/3}` (`b > 0`, `q ≥ 0`, `K ≥ 0`). -/
lemma empBootConstPoly_ge {b q K : ℝ} (hb : 0 < b) (hq : 0 ≤ q) (hK : 0 ≤ K) :
    0 < empBootSmallPoly b K ∧ 0 < empBootSmallPolyTail b q
      ∧ (empBootSmallPoly b K ^ (1 / 6 : ℝ))⁻¹ ≤ empBootConstPoly b q K
      ∧ (empBootSmallPolyTail b q ^ (1 / 3 : ℝ))⁻¹ ≤ empBootConstPoly b q K
      ∧ 1 ≤ empBootConstPoly b q K := by
  have hK1 : 0 < 1 + K := by linarith
  have hsmx : 0 < empBootSmallPoly b K := by
    have := eight_le_rectCLTKey (b / 2)
    have h1 : 0 < b / (1000 * (1 + K)) := div_pos hb (by positivity)
    unfold empBootSmallPoly
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hsmy : 0 < empBootSmallPolyTail b q := lt_min one_pos (div_pos hb (by positivity))
  have hsmy1 : empBootSmallPolyTail b q ≤ 1 := min_le_left _ _
  have hC0 : 0 ≤ 5 * rectCLTKey (b / 2) ^ 2
      * (((1 + 12 * √3) ^ 2 * (589824 * (4 + K) ^ 2)) ^ (1 / 6 : ℝ) + 324)
    + (stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b) ^ (1 / 3 : ℝ)
      * ((4 * K ^ 2) ^ (1 / 6 : ℝ) + 2 ^ (1 / 3 : ℝ)) := by
    have := compRateConst_nonneg
    have : 0 ≤ 19200 * (5 + q) / b := div_nonneg (by linarith) hb.le
    positivity
  have hx' : 0 ≤ (empBootSmallPoly b K ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have hy' : 0 ≤ (empBootSmallPolyTail b q ^ (1 / 3 : ℝ))⁻¹ := by positivity
  have hCy : (empBootSmallPolyTail b q ^ (1 / 3 : ℝ))⁻¹ ≤ empBootConstPoly b q K := by
    unfold empBootConstPoly; linarith
  refine ⟨hsmx, hsmy, by unfold empBootConstPoly; linarith, hCy, le_trans ?_ hCy⟩
  rw [one_le_inv₀ (Real.rpow_pos_of_pos hsmy _)]
  exact Real.rpow_le_one hsmy.le hsmy1 (by norm_num)

/-- **The trivial cases of Proposition 4.3 under (E.2)**: if `q < 2`, or
`Bₙ² log⁷(pn)/n > empBootSmallPoly b K`, or `D_{n,q}^{(2)}(α)³ > empBootSmallPolyTail b q`, then
`empBootConstPoly b q K (D_n^{(1)} + D_{n,q}^{(2)}(α)) ≥ 1` (`n ≥ 1`, `Bₙ ≥ 1`, `log(pn) ≥ 1`,
`0 < α ≤ 1`, `q > 0`, `b > 0`, `K ≥ 0`). -/
lemma one_le_empBootConstPoly_mul (hn : 0 < n) {b Bn q α K : ℝ} (hb : 0 < b) (hBn : 1 ≤ Bn)
    (hq0 : 0 < q) (hα : 0 < α) (hα1 : α ≤ 1) (hK0 : 0 ≤ K) (hΛ1 : 1 ≤ Real.log (p * n))
    (h : ¬ (2 ≤ q ∧ Bn ^ 2 * Real.log (p * n) ^ 7 / n ≤ empBootSmallPoly b K
      ∧ Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))
        ≤ empBootSmallPolyTail b q)) :
    1 ≤ empBootConstPoly b q K * (cltRateExp n p Bn + bootRatePoly n p Bn q α) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hsmx, hsmy, hCx, hCy, hC1⟩ := empBootConstPoly_ge (K := K) hb hq0.le hK0
  have hden : 0 < α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
    mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hn0 _)
  have hx0 : 0 ≤ Bn ^ 2 * Real.log (p * n) ^ 7 / n :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 7)) hn0.le
  have hy0 : 0 ≤ Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 3)) hden.le
  have hD10 : 0 ≤ cltRateExp n p Bn := Real.rpow_nonneg hx0 _
  have hD20 : 0 ≤ bootRatePoly n p Bn q α := Real.rpow_nonneg hy0 _
  by_cases hq : 2 ≤ q
  swap
  · -- `q < 2`: `D_{n,q}^{(2)}(α) ≥ 1`
    have hden1 : α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) ≤ 1 := by
      have h1 : α ^ (2 / q) ≤ 1 := Real.rpow_le_one hα.le hα1 (by positivity)
      have h2 : (n : ℝ) ^ (1 - 2 / q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
        rw [sub_nonpos, le_div_iff₀ hq0]; linarith)
      have h3 : 0 ≤ (n : ℝ) ^ (1 - 2 / q) := Real.rpow_nonneg hn0.le _
      nlinarith
    have hy1 : 1 ≤ Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)) := by
      rw [le_div_iff₀ hden]
      have : 1 ≤ Bn ^ 2 * Real.log (p * n) ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hBn) (one_le_pow₀ hΛ1)
      linarith
    have : 1 ≤ bootRatePoly n p Bn q α := Real.one_le_rpow hy1 (by norm_num)
    nlinarith
  by_cases hsx : Bn ^ 2 * Real.log (p * n) ^ 7 / n ≤ empBootSmallPoly b K
  swap
  · push Not at hsx
    have h6 : empBootSmallPoly b K ^ (1 / 6 : ℝ) ≤ cltRateExp n p Bn :=
      Real.rpow_le_rpow hsmx.le hsx.le (by norm_num)
    have h6p : 0 < empBootSmallPoly b K ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hsmx _
    calc (1 : ℝ) = (empBootSmallPoly b K ^ (1 / 6 : ℝ))⁻¹ * empBootSmallPoly b K ^ (1 / 6 : ℝ) := by
          field_simp
      _ ≤ empBootConstPoly b q K * (cltRateExp n p Bn + bootRatePoly n p Bn q α) := by
          gcongr
          linarith
  have hsy : ¬ Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))
      ≤ empBootSmallPolyTail b q := fun hsy => h ⟨hq, hsx, hsy⟩
  push Not at hsy
  have h3 : empBootSmallPolyTail b q ^ (1 / 3 : ℝ) ≤ bootRatePoly n p Bn q α :=
    Real.rpow_le_rpow hsmy.le hsy.le (by norm_num)
  have h3p : 0 < empBootSmallPolyTail b q ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hsmy _
  calc (1 : ℝ) = (empBootSmallPolyTail b q ^ (1 / 3 : ℝ))⁻¹ *
         empBootSmallPolyTail b q ^ (1 / 3 : ℝ) := by
        field_simp
    _ ≤ empBootConstPoly b q K * (cltRateExp n p Bn + bootRatePoly n p Bn q α) := by
        gcongr
        linarith

/-- The final arithmetic of Proposition 4.3 under (E.2): if `0 ≤ D₁, D₂` and
`m ≤ C₂ (D₁ + D₂)`, then
`5K'² (m + 324 D₁) + c (19200(5 + q)/b)^{1/3} ((4K²)^{1/6} D₁ + 2^{1/3} D₂)
  ≤ empBootConstPoly b q K (D₁ + D₂)`. -/
lemma empBootConstPoly_combine {b q K m D₁ D₂ : ℝ} (hb : 0 < b) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hm : m ≤ ((1 + 12 * √3) ^ 2 * (589824 * (4 + K) ^ 2)) ^ (1 / 6 : ℝ) * (D₁ + D₂)) :
    5 * rectCLTKey (b / 2) ^ 2 * (m + 324 * D₁)
        + (stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b) ^ (1 / 3 : ℝ)
          * ((4 * K ^ 2) ^ (1 / 6 : ℝ) * D₁ + 2 ^ (1 / 3 : ℝ) * D₂)
      ≤ empBootConstPoly b q K * (D₁ + D₂) := by
  obtain ⟨hsmx, hsmy, -, -, -⟩ := empBootConstPoly_ge (K := K) hb hq hK
  have hx' : 0 ≤ (empBootSmallPoly b K ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have hy' : 0 ≤ (empBootSmallPolyTail b q ^ (1 / 3 : ℝ))⁻¹ := by positivity
  have hD : 0 ≤ D₁ + D₂ := by positivity
  have h5 : (5 * rectCLTKey (b / 2) ^ 2
        * (((1 + 12 * √3) ^ 2 * (589824 * (4 + K) ^ 2)) ^ (1 / 6 : ℝ) + 324)
      + (stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b) ^ (1 / 3 : ℝ)
        * ((4 * K ^ 2) ^ (1 / 6 : ℝ) + 2 ^ (1 / 3 : ℝ))) * (D₁ + D₂)
      ≤ empBootConstPoly b q K * (D₁ + D₂) := by
    refine mul_le_mul_of_nonneg_right ?_ hD
    unfold empBootConstPoly
    linarith
  refine le_trans ?_ h5
  generalize ((1 + 12 * √3) ^ 2 * (589824 * (4 + K) ^ 2)) ^ (1 / 6 : ℝ) = C₂ at *
  have hc₃ : 0 ≤ (stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b) ^ (1 / 3 : ℝ) := by
    have := compRateConst_nonneg
    have : 0 ≤ 19200 * (5 + q) / b := div_nonneg (by linarith) hb.le
    positivity
  generalize (stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b) ^ (1 / 3 : ℝ) = c₃ at *
  have hk : 0 ≤ (4 * K ^ 2) ^ (1 / 6 : ℝ) := by positivity
  have ht : 0 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  generalize (4 * K ^ 2) ^ (1 / 6 : ℝ) = k at *
  generalize (2 : ℝ) ^ (1 / 3 : ℝ) = t at *
  have hK2 : 0 ≤ 5 * rectCLTKey (b / 2) ^ 2 := by positivity
  generalize 5 * rectCLTKey (b / 2) ^ 2 = A at *
  have h1 : m + 324 * D₁ ≤ (C₂ + 324) * (D₁ + D₂) := by nlinarith
  have hkt := mul_nonneg hk hD₂
  have htk := mul_nonneg ht hD₁
  have h2 : k * D₁ + t * D₂ ≤ (k + t) * (D₁ + D₂) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hK2
  have h4 := mul_le_mul_of_nonneg_left h2 hc₃
  calc _ ≤ A * ((C₂ + 324) * (D₁ + D₂)) + c₃ * ((k + t) * (D₁ + D₂)) := add_le_add h3 h4
    _ = _ := by ring

/-- **[CCK17], Proposition 4.3, p. 2322, under (E.2), in the paper's form.** Let
`X₁, …, Xₙ` (`n ≥ 1`) be independent centered random vectors in `ℝᵖ` satisfying
(M.1) `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0`, (M.2) `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ Bₙ` and `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²` (both in
lower-integral form, so no integrability is presupposed), and (E.2) `E (maxⱼ |Xᵢⱼ|/Bₙ)^q ≤ 2`
with `q > 0`, `Bₙ ≥ 1` and `log p ≥ 1`; let `B` be any matrix with `BBᵀ = Σ`. Let
`α ∈ (0, e⁻¹)` with `log(1/α) ≤ K log(pn)`. Then there is a measurable event `G` with
`P(G) ≥ 1 − α` on which, for every rectangle `[a, c]` (closed, finite endpoints),
`|P*(S^{X*} ∈ [a, c]) − P(Bη ∈ [a, c])| ≤ C(b, q, K) (D_n^{(1)} + D_{n,q}^{(2)}(α))`,
`C(b, q, K) = empBootConstPoly b q K`. That is,
`ρ^{EB}_n(A^{re}) ≤ C (D_n^{(1)} + D_{n,q}^{(2)}(α))` with probability at least `1 − α`.

The proof follows [CCK17], pp. 2349–2350: for `q < 2`, `D_{n,q}^{(2)}(α) ≥ 1` and the claim is
trivial; for `q ≥ 2`, outside (41)–(42) the bound exceeds `1`; otherwise, on the covariance event
of Corollary 4.2 (probability `≥ 1 − α/2`), `b/2 ≤ Σ̂ⱼⱼ ≤ 6Bₙ²`, and on the event of
`one_sub_le_measureReal_centeredData_of_polyMoment` (probability `≥ 1 − α/2`) all `‖Xᵢ‖ ≤ s`, so
`L̂ₙ ≤ L` and `M̂_{n,X}(φₙ) = 0`, with `L = 32 Bₙ + 24 (4 + K) s³ log(pn)/n`
(`empBootPoly_L_levels`); the Gaussian part `M̂_{n,Y}(φₙ)` is bounded through its exponential
moments (it is positive, so the claim `P(M̂_{n,Y}(φₙ) > 0) ≤ α/2` of [CCK17], p. 2349, is replaced
by this bound); Theorem 4.2 then applies with `Lₙ = L`. For endpoints in `[−∞, ∞]` see
`HighDimRectExtended.empBootstrap_rect_extRect_of_polyMoment`. -/
theorem empBootstrap_rect_of_polyMoment [NeZero n] [NeZero p]
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq0 : 0 < q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM21 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P ≤ ENNReal.ofReal Bn)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) {K : ℝ}
    (hK : Real.log (1 / α) ≤ K * Real.log (p * n)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |(ebMeasure (fun i => X i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
        ≤ empBootConstPoly b q K * (cltRateExp n p Bn + bootRatePoly n p Bn q α) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hB0 : 0 < Bn := by linarith
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hb1 : 1 ≤ Real.log (1 / α) := one_le_log_inv_of_lt_exp hα hαe
  have hΛ1 : 1 ≤ Real.log (p * n) := hp.trans (Real.log_le_log hp0 (by nlinarith))
  have hK0 : 0 ≤ K := by
    by_contra h
    push Not at h
    nlinarith
  by_cases hreg : 2 ≤ q ∧ Bn ^ 2 * Real.log (p * n) ^ 7 / n ≤ empBootSmallPoly b K
      ∧ Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))
        ≤ empBootSmallPolyTail b q
  swap
  · have h1 := one_le_empBootConstPoly_mul hn hb hBn hq0 hα hα1 hK0 hΛ1 hreg
    exact ⟨univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun ω _ a c =>
      (abs_measureReal_sub_measureReal_le_one _ _ _ _).trans h1⟩
  obtain ⟨hq, hsx, hsy⟩ := hreg
  obtain ⟨hΔb, hmult⟩ := empBootPoly_cov_levels hn hb hBn hq hα hαe hp hK hsx hsy
  obtain ⟨hthirdL, hR, hmain, hs72, hx1⟩ :=
    empBootPoly_L_levels (b := b) hn hB0 hq hα hαe hp hK hsx hsy
  have hα2 : 0 < α / 2 := by positivity
  have hcov :=
      one_sub_le_measureReal_empCov_dev_of_polyMoment hn hX hind h0 hB0 hq hE2i hE2 hM22 hα2
    (by linarith)
  have hthird :=
      one_sub_le_measureReal_centeredData_of_polyMoment hX hind hB0 hq0 hE2i hE2 hM21 hα hα1
  have hXv : Measurable fun ω (i : Fin n) => X i ω := Measurable.of_eval hX
  have hc1 : ∀ j, Continuous fun x : Fin n → Fin p → ℝ =>
      (n : ℝ)⁻¹ * ∑ i, |centeredData x i j| ^ 3 := fun j => by
    unfold centeredData dataMean; fun_prop
  have hc2 : ∀ i, Continuous fun x : Fin n → Fin p → ℝ => ‖centeredData x i‖ := fun i => by
    unfold centeredData dataMean; fun_prop
  have hG₂m : MeasurableSet {ω | (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3
      ≤ thirdLevelPoly n p Bn q α)
    ∧ ∀ i, ‖centeredData (fun i => X i ω) i‖ ≤ 2 * envLevelPoly n Bn q α} := by
    simp only [ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun j =>
      measurableSet_le ((hc1 j).measurable.comp hXv) measurable_const).inter
      (MeasurableSet.iInter fun i => measurableSet_le ((hc2 i).measurable.comp hXv)
        measurable_const)
  refine ⟨_, (measurableSet_empCov_dev_le (P := P) hX (covDevLevelPoly n p Bn q (α / 2))).inter
    hG₂m, ?_, fun ω hω a c => ?_⟩
  · have := add_sub_one_le_measureReal_inter (P := P)
      (s := {ω | ∀ j k, |empCov (fun i => X i ω) j k - popCov P X j k|
        ≤ covDevLevelPoly n p Bn q (α / 2)}) hG₂m
    linarith
  obtain ⟨hω1, hω2L, hω2c⟩ := hω
  have hbpop : ∀ j, b ≤ popCov P X j j := fun j => by
    rw [popCov]; simpa only [sq] using hM1 j
  have hvar := popCov_diag_le_of_rpow hn hB0 hq hE2i hE2
  have hdiag : ∀ j, b / 2 ≤ empCov (fun i => X i ω) j j := fun j => by
    have := (abs_le.1 ((hω1 j j).trans hΔb)).1
    linarith [hbpop j]
  have hdiagU : ∀ j, empCov (fun i => X i ω) j j ≤ 6 * Bn ^ 2 := fun j => by
    have := (abs_le.1 ((hω1 j j).trans hΔb)).2
    linarith [hbpop j, hvar j]
  have hlam0 : 0 ≤ 24 * (4 + K) * envLevelPoly n Bn q α ^ 3 * Real.log (p * n) / n := by
    have : 0 ≤ envLevelPoly n Bn q α :=
      mul_nonneg hB0.le (Real.rpow_nonneg (div_nonneg (by positivity) hα.le) _)
    have : 0 ≤ Real.log (p * n) := by linarith
    positivity
  have key := empBootstrap_rect_le_of_bounds (fun i => X i ω) B hb hB0 hp
    (le_sum_sq_of_popCov B hB hM1) (fun j k => by rw [hB]; exact hω1 j k) hdiag hdiagU
    (by linarith) (fun j => (hω2L j).trans hthirdL) hω2c hR hs72 hx1 hmult a c
  have hD10 : 0 ≤ cltRateExp n p Bn :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 7))
      (by positivity)) _
  have hD20 : 0 ≤ bootRatePoly n p Bn q α := by
    have : 0 < α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
      mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos (by positivity) _)
    exact Real.rpow_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
      (pow_nonneg (by linarith) 3)) this.le) _
  exact key.trans (empBootConstPoly_combine hb hq0.le hK0 hD10 hD20 hmain)
end Prop43E2

/-! ### Non-vacuity -/

section Example

/-- The Rademacher data of `radGaussCopyMeasure` satisfy the `k = 1` part of (M.2) with
`Bₙ = 2`: `|Xᵢⱼ|³` is integrable and `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ 2`. -/
lemma radGaussCopy_third_moment (n p : ℕ) (hn : 0 < n) :
    (∀ i j, Integrable (fun ω => |radGaussCopyVec n p 0 i ω j| ^ 3) (radGaussCopyMeasure n p))
      ∧ ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |radGaussCopyVec n p 0 i ω j| ^ 3 ∂radGaussCopyMeasure n p
        ≤ 2 := by
  obtain ⟨hX, -, -, -, -, hbd, -, -⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  set P := radGaussCopyMeasure n p
  set X := radGaussCopyVec n p 0
  have hbdj : ∀ i j, ∀ᵐ ω ∂P, ‖|X i ω j| ^ 3‖ ≤ 1 := fun i j => by
    filter_upwards [hbd i] with ω hω
    have := (abs_coord_le_norm (X i ω) j).trans hω
    rw [Real.norm_eq_abs, abs_pow, abs_abs]
    exact pow_le_one₀ (abs_nonneg _) this
  have hi3 : ∀ i j, Integrable (fun ω => |X i ω j| ^ 3) P := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hbdj i j)
  refine ⟨hi3, fun j => inv_mul_sum_le_of_forall_le hn fun i => ?_⟩
  have h := norm_integral_le_of_norm_le_const (hbdj i j)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (by norm_num))

/-- **Non-vacuity of `empBootstrap_rect_of_expMoment`** ([CCK17], Proposition 4.3 under (E.1)): for
Rademacher data (`Σ = B = I`, `b = 1`, `Bₙ = 2`), for `n ≥ 1`, `log p ≥ 1` and
`α ∈ (0, e⁻¹)`, with `K = log(1/α)` (which satisfies `log(1/α) ≤ K log(pn)`), on a measurable
event of probability at least `1 − α`, for all rectangles,
`|P*(S^{X*} ∈ [a, c]) − P(η ∈ [a, c])| ≤ C(1, K) D_n^{(1)}`. -/
theorem radGaussCopy_empBootstrap_of_expMoment (n p : ℕ) [NeZero n] [NeZero p]
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a c : Fin p → ℝ,
      |(ebMeasure (fun i => radGaussCopyVec n p 0 i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
          ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ empBootConstExp 1 (Real.log (1 / α)) * cltRateExp n p 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨hX, hind, hX1, hB, hM1, hbd, -, hM22⟩ :=
      radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨-, hM21⟩ := radGaussCopy_third_moment n p hn
  set P := radGaussCopyMeasure n p
  set X := radGaussCopyVec n p 0
  have hexp : ∀ i j, ∀ᵐ ω ∂P, ‖rexp (|X i ω j| / 2)‖ ≤ rexp (1 / 2) := fun i j => by
    filter_upwards [hbd i] with ω hω
    have := (abs_coord_le_norm (X i ω) j).trans hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / 2)) P := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hexp i j)
  have hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / 2) ∂P ≤ 2 := fun i j => by
    have h := norm_integral_le_of_norm_le_const (hexp i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans exp_half_le_two)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΛ : 1 ≤ Real.log (p * n) := hp.trans (Real.log_le_log hp0 (by nlinarith))
  have hb1 := one_le_log_inv_of_lt_exp hα hαe
  exact empBootstrap_rect_of_expMoment hX hind hX1 (1 : Matrix (Fin p) (Fin p) ℝ) hB one_pos hM1
    (by norm_num : (1 : ℝ) ≤ 2) hE1i hE1 hM21 hM22 hp hα hαe
    (le_mul_of_one_le_right (by linarith) hΛ)

/-- **Non-vacuity of `empBootstrap_rect_of_polyMoment`** ([CCK17], Proposition 4.3 under (E.2)): for
Rademacher data with `Bₙ = 2`, `q = 4`, for `n ≥ 1`, `log p ≥ 1` and `α ∈ (0, e⁻¹)`, with
`K = log(1/α)`, on a measurable event of probability at least `1 − α`, for all rectangles,
`|P*(S^{X*} ∈ [a, c]) − P(η ∈ [a, c])| ≤ C(1, 4, K) (D_n^{(1)} + D_{n,4}^{(2)}(α))`. -/
theorem radGaussCopy_empBootstrap_of_polyMoment (n p : ℕ) [NeZero n] [NeZero p]
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a c : Fin p → ℝ,
      |(ebMeasure (fun i => radGaussCopyVec n p 0 i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
          ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ empBootConstPoly 1 4 (Real.log (1 / α)) *
          (cltRateExp n p 2 + bootRatePoly n p 2 4 α) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨hX, hind, hX1, hB, hM1, -, hi4, hM22⟩ :=
      radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hi3, hM21⟩ := radGaussCopy_third_moment n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_four n p
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΛ : 1 ≤ Real.log (p * n) := hp.trans (Real.log_le_log hp0 (by nlinarith))
  have hb1 := one_le_log_inv_of_lt_exp hα hαe
  exact empBootstrap_rect_of_polyMoment hX hind hX1 (1 : Matrix (Fin p) (Fin p) ℝ) hB one_pos hM1
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 4) hE2i hE2
    (lintegral_third_le_of_integral hi3 hM21) (lintegral_fourth_le_of_integral hi4 hM22) hp
    hα hαe (le_mul_of_one_le_right (by linarith) hΛ)

end Example

end HighDimBootstrap
end EmpiricalProcess
