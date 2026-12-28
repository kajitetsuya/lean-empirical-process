/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLTConvex

/-!
# The multiplier bootstrap for simple convex sets in the paper's form ([CCK17], Proposition 4.1)

Continuation of `EmpiricalProcess.GaussianApproximation.CLTConvex` (the explicit-level form
`multiplierBootstrap_polySet_of_expMoment`, `_of_polyMoment`) and
`EmpiricalProcess.GaussianApproximation.BootstrapMaximal` (Corollary 4.2 in the paper's form).
Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: standing assumption `n ≥ 4`, `p ≥ 3`, p. 2312;
(M.2), (E.1), (E.2), p. 2314; condition (C), `A^{si}(a, d)` and (M.1'), p. 2315; §4.1:
`S^{eX}_n`, `ρ^{MB}_n(𝒜)`, `Σ̂`, `Σ`, `Δₙ(𝒜)`, Theorem 4.1, p. 2318; Remark 4.1, condition (S),
`D_n^{(1)}(α)`, `D_{n,q}^{(2)}(α)` (for `α ∈ (0, e⁻¹)`), Proposition 4.1, p. 2319;
Corollary 4.2, p. 2320; proof of Proposition 4.1 (normalization (40), the reduction to
`Δ_{n,r} = max_{j,k} |Σ̂ⱼₖ − Σⱼₖ|` through (S), cases (E.1) and (E.2)), pp. 2343–2344.

## Main results

1. **[CCK17], Proposition 4.1, case (E.1)** (`multiplierBootstrap_simpleConvex_of_expMoment`): let
   `X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ` with (E.1)
   `E e^{|Xᵢⱼ|/Bₙ} ≤ 2`, the `k = 2` part of (M.2) `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²`, `Bₙ ≥ 1`,
   `log p ≥ 1`, and let `B` satisfy `BBᵀ = Σ`. For `α ∈ (0, e⁻¹)` there is a measurable event
   `G` with `P(G) ≥ 1 − α` on which, simultaneously for all `a ≥ 0`, `b > 0`, `d`, `s`, all
   facet matrices `v ∈ ℝ^{m×p}` with `1 ≤ m ≤ (pn)^d` satisfying (S) and (M.1'), and all `A`
   with `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + a/n}`,
   `|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C(a, b, d, s) D_n^{(1)}(α)`,
   `C = bootSimpleConvexConstExp a b d s`.
2. **[CCK17], Proposition 4.1, case (E.2)** (`multiplierBootstrap_simpleConvex_of_polyMoment`): the
   same under (E.2) `E (maxⱼ |Xᵢⱼ|/Bₙ)^q ≤ 2` for any `q > 0` (and the `k = 2` part of (M.2) in
   lower-integral form), with the bound `C(a, b, d, s, q) (D_n^{(1)}(α) + D_{n,q}^{(2)}(α))`,
   `C = bootSimpleConvexConstPoly a b d s q`.
3. **Non-vacuity** (`radGaussCopy_multiplierBootstrap_simpleConvex_of_expMoment`, `_of_polyMoment`):
   Rademacher data (`Σ = B = I`, `b = 1`, `Bₙ = 2`, `q = 4` for (E.2)) with the identity as facet
   matrix (`m = p ≤ (pn)¹`, `d = 1`, `s = 1`) satisfy every hypothesis, for every `A` with
   `{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`.

The proof follows [CCK17]: under (40), `Bₙ² log⁵(pn) log²(1/α) ≤ n`, the explicit-level
bound of `HighDimCLTConvex.multiplierBootstrap_polySet_of_expMoment` (`_of_polyMoment`) is converted
into the rate, using `log²(pn) Δₙ(α) ≤ 3600 D_n^{(1)}(α)³` (E.1, from `covDevLevelExp_le`) or
`≤ 400(5 + q)(D_n^{(1)}(α) + D_{n,q}^{(2)}(α))³` (E.2), `log 2(m + 3) ≤ (d + 3) log(pn)` and
`n⁻¹ log^{1/2}(pn) ≤ D_n^{(1)}(α)` (the Nazarov term at `ε = a/n`). If (40) fails, then
`D_n^{(1)}(α) ≥ 1`; if `q < 2`, then `D_{n,q}^{(2)}(α) ≥ 1`; in both cases the bound is trivial
(`G = Ω`), as in `HighDimBootstrapMaximal.multiplierBootstrap_rect_of_expMoment`, `_of_polyMoment`.
Lemmas E.1–E.2 of [CCK17] are not used: `GaussianApproximation.BootstrapMaximal` replaces them by
truncation, Bernstein's inequality and a Chernoff or Markov bound for the exceedances (no literature
hypothesis).

## Hypotheses compared with [CCK17], Proposition 4.1

* **Moment conditions are on the coordinates of `Xᵢ`**, as in [CCK17]: (E.1) or (E.2) and
  (M.2); only the `k = 2` part of (M.2) is used (the `k = 1` part is not needed). Under (E.1),
  (M.2) is stated with Bochner integrals (integrability of `Xᵢⱼ⁴` follows from (E.1)); under
  (E.2), as `n⁻¹ ∑ᵢ ∫⁻ ‖Xᵢⱼ‖ₑ⁴ ≤ Bₙ²`. Square integrability of `Xᵢⱼ`, needed to identify
  (M.1') with `vₖᵀ Σ vₖ ≥ b`, is derived from (E.1), resp. from (E.2) with `q ≥ 2`.
* **(M.1') is on the facets**, in [CCK17]'s moment form `n⁻¹ ∑ᵢ E (vₖᵀ Xᵢ)² ≥ b` for every row
  `vₖ` of `v` (hypothesis on `linData v X`), assumed set by set.
* **Condition (S)** ([CCK17]: `‖v‖₀ ≤ s` for the unit outward normals): here every row of `v`
  has at most `s` nonzero entries, each of modulus `≤ 1`; rows need not be unit vectors
  (weaker). Condition (C) is the per-set sandwich `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + a/n}` with
  `1 ≤ m ≤ (pn)^d` (for unit rows, [CCK17]'s `Aᵐ ⊆ A ⊆ A^{m,ε}`, `ε = a/n`). `A` need not be
  convex or Borel (both probabilities are then outer measures).
* **The encoding covers [CCK17]'s class.** If `A ∈ A^{si}(a, d)` satisfies (S) and (M.1'), let
  the rows `vₖ` of `v` be the unit outward normals `V(Aᵐ(A))` and `cₖ = S_{Aᵐ}(vₖ)`; then
  `{v w ≤ c} = Aᵐ ⊆ A ⊆ A^{m,a/n} = {v w ≤ c + a/n}` with `1 ≤ m ≤ (pn)^d`, each unit row with
  `‖vₖ‖₀ ≤ s` has at most `s` nonzero entries of modulus `≤ 1`, and (M.1') is the hypothesis on
  `linData v X`. Hence the theorems below imply [CCK17]'s Proposition 4.1 for such `A`.
* **Uniformity.** The event `G` does not depend on `a, b, d, s, m, v, A`, so the bound holds
  simultaneously for every class `𝒜 ⊆ A^{si}(a, d)` satisfying (S) and (M.1'), which is
  [CCK17]'s `ρ^{MB}_n(𝒜) ≤ C D_n^{(1)}(α)`. `G` is the event `{Δ_{n,r} ≤ Δₙ(α)}` (measurable), on
  which the facet covariance error `Δₙ(𝒜)` is at most `s² Δ_{n,r}` ([CCK17]: `C Δ_{n,r}`).
* **Ranges.** `log p ≥ 1` (i.e. `p ≥ 3`, as [CCK17]); `n ≥ 1` is not assumed (for `n = 0`,
  (M.1') with `b > 0` cannot hold; [CCK17] assume `n ≥ 4`); `Bₙ ≥ 1` (as [CCK17], p. 2314);
  `α ∈ (0, e⁻¹)`; `q > 0`; `d ≥ 0` follows from `1 ≤ m ≤ (pn)^d`.
* **Statements** as in `GaussianApproximation.Bootstrap`: `P_e` is the law of the multipliers with
  the data fixed (`gaussPi (Fin n)`), and the target is `Bη` for any `B` with `BBᵀ = Σ`
  (so `Bη =ᵈ S^Y_n`).
* **Constants** (`bootSimpleConvexConstExp a b d s = max(1, c (43200 (d + 3)² s²/b)^{1/3}
  + (a/√b)(√(2(d + 2)) + 2))`, `bootSimpleConvexConstPoly a b d s q` with `4800 (5 + q)` in place
  of `43200`, `c = stepC₂/2 + stepC₁ + 2`) are the library's own; [CCK17] assert constants
  depending only on `a, b, d, s` (and `q`).

## Not formalized

* Proposition 4.2 (`A^{sp}(s)`, which needs Lemma D.1 and the truncation to the cube for the
  conditional law, p. 2346), not formalized beyond its second case
  (`HighDimFacetBootstrap.multStat_thin_polySet_sub_le`) and its first case
  (`HighDimSparseThin.multiplierBootstrap_noBall_of_expMoment`, `_of_polyMoment`, without Lemma
  A.2).
* The truncation step of the proof of Proposition 4.2 (`P(S^{eX} ∉ cube | X₁ⁿ)` on the
  covariance event, p. 2346).

Remark 4.2 (almost-sure version:
`HighDimFacetBootstrap.multiplierBootstrap_simpleConvex_ae_of_expMoment`, `_ae_of_polyMoment`) and
Corollary 4.1 (`HighDimFacetBootstrap.multiplierBootstrap_logConcave`) are in
`EmpiricalProcess.GaussianApproximation.BootstrapAlmostSure`.
-/

namespace EmpiricalProcess
namespace HighDimBootstrapConvex

open MeasureTheory ProbabilityTheory Real Set HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimCLTConvex GaussianComparison
  GaussianComparisonMax
open HighDimCLTKeyLemma (abs_coord_le_norm)
open scoped ENNReal NNReal Matrix

/-! ### Deterministic bookkeeping -/

section Bookkeeping

/-- The constant of [CCK17], Proposition 4.1, case (E.1) (the library's own; depends only on
`a`, `b`, `d`, `s`). -/
noncomputable def bootSimpleConvexConstExp (a b d s : ℝ) : ℝ :=
  max 1 ((stepC₂ / 2 + stepC₁ + 2) * (43200 * (d + 3) ^ 2 * s ^ 2 / b) ^ (1 / 3 : ℝ)
    + a / √b * (√(2 * (d + 2)) + 2))

/-- The constant of [CCK17], Proposition 4.1, case (E.2) (the library's own; depends only on
`a`, `b`, `d`, `s`, `q`). -/
noncomputable def bootSimpleConvexConstPoly (a b d s q : ℝ) : ℝ :=
  max 1 ((stepC₂ / 2 + stepC₁ + 2) * (4800 * (5 + q) * (d + 3) ^ 2 * s ^ 2 / b) ^ (1 / 3 : ℝ)
    + a / √b * (√(2 * (d + 2)) + 2))

/-- **`compRate` under a logarithmic and a level bound**: if `1 ≤ ℓ ≤ K L`, `Δ ≥ 0` and
`L² Δ ≤ R`, then `compRate b Δ ℓ ≤ c (12 K² R/b)^{1/3}`, `c = stepC₂/2 + stepC₁ + 2`. -/
lemma compRate_le_of_sq_mul_le {b Δ ℓ K L R : ℝ} (hb : 0 < b) (hℓ : 1 ≤ ℓ) (hℓK : ℓ ≤ K * L)
    (hΔ : 0 ≤ Δ) (hR : L ^ 2 * Δ ≤ R) :
    compRate b Δ ℓ ≤ (stepC₂ / 2 + stepC₁ + 2) * (12 * K ^ 2 * R / b) ^ (1 / 3 : ℝ) := by
  have hf := compRate_factor_le hb hℓ
  have hℓ2 : ℓ ^ 2 ≤ K ^ 2 * L ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hℓK 2
  have hinner : ((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ ≤ 12 * K ^ 2 * R / b := by
    calc ((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ ≤ 12 * ℓ / b * Δ * ℓ := by gcongr
      _ = 12 / b * (ℓ ^ 2 * Δ) := by ring
      _ ≤ 12 / b * (K ^ 2 * L ^ 2 * Δ) := by gcongr
      _ = 12 * K ^ 2 / b * (L ^ 2 * Δ) := by ring
      _ ≤ 12 * K ^ 2 / b * R := by gcongr
      _ = 12 * K ^ 2 * R / b := by ring
  have h0 : 0 ≤ ((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ := by
    have : 0 ≤ ℓ := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hinner (by norm_num))
    compRateConst_nonneg

/-- The Nazarov term at `ε = a/n`: if `0 ≤ ℓ ≤ K L`, `L ≥ 1`, `K ≥ 0`, `a ≥ 0`, `n > 0`, then
`(a/n)/√b (√(2ℓ) + 2) ≤ (a/√b)(√(2K) + 2) (√L/n)`. -/
lemma nazTerm_le_sqrt {a b K L ℓ n : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hℓ : ℓ ≤ K * L) (hn : 0 < n) :
    a / n / √b * (√(2 * ℓ) + 2) ≤ a / √b * (√(2 * K) + 2) * (√L / n) := by
  have hL0 : 0 ≤ L := by linarith
  have hsL : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have h1 : √(2 * ℓ) + 2 ≤ (√(2 * K) + 2) * √L := by
    have : √(2 * ℓ) ≤ √(2 * K) * √L := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    nlinarith [Real.sqrt_nonneg (2 * K)]
  have hc : 0 ≤ a / √b := by positivity
  calc a / n / √b * (√(2 * ℓ) + 2) = a / √b * ((√(2 * ℓ) + 2) / n) := by ring
    _ ≤ a / √b * ((√(2 * K) + 2) * √L / n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hn.le) hc
    _ = _ := by ring

variable {n p : ℕ}

/-- `n⁻¹ log^{1/2}(pn) ≤ D_n^{(1)}(α)` ([CCK17], proof of Proposition 4.1, p. 2343) for
`n ≥ 1`, `Bₙ ≥ 1`, `log(pn) ≥ 1`, `log(1/α) ≥ 1`. -/
lemma sqrt_log_div_le_bootRateExp (hn : 0 < n) {Bn α : ℝ} (hB : 1 ≤ Bn)
    (ha : 1 ≤ Real.log (p * n)) (hb : 1 ≤ Real.log (1 / α)) :
    √(Real.log (p * n)) / n ≤ bootRateExp n p Bn α := by
  unfold bootRateExp
  set L := Real.log (p * n)
  set lam := Real.log (1 / α)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 ≤ L := by linarith
  have h0 : 0 ≤ √L / n := by positivity
  rw [← pow_six_rpow_sixth h0]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have e : (√L / n) ^ 6 = L ^ 3 / n ^ 6 := by
    rw [div_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hL0]
  rw [e, div_le_div_iff₀ (by positivity) hn0]
  have hL3 : L ^ 3 ≤ L ^ 5 := pow_le_pow_right₀ ha (by norm_num)
  have hn6 : (n : ℝ) ≤ n ^ 6 := by
    calc (n : ℝ) = n ^ 1 := (pow_one _).symm
      _ ≤ n ^ 6 := pow_le_pow_right₀ hn1 (by norm_num)
  have hB2 : 1 ≤ Bn ^ 2 := one_le_pow₀ hB
  have hlam2 : 1 ≤ lam ^ 2 := one_le_pow₀ hb
  have hc : 1 ≤ Bn ^ 2 * lam ^ 2 := one_le_mul_of_one_le_of_one_le hB2 hlam2
  have hL5 : 0 ≤ L ^ 5 * n ^ 6 := by positivity
  calc L ^ 3 * n ≤ L ^ 5 * n ^ 6 := mul_le_mul hL3 hn6 (by linarith) (by positivity)
    _ ≤ (Bn ^ 2 * lam ^ 2) * (L ^ 5 * n ^ 6) := le_mul_of_one_le_left hL5 hc
    _ = Bn ^ 2 * L ^ 5 * lam ^ 2 * n ^ 6 := by ring

/-- **The (E.1) level in rate form** under (40): `log²(pn) Δₙ^{E1}(α) ≤ 3600 D_n^{(1)}(α)³`. -/
lemma sq_log_mul_covDevLevelExp_le (hn : 0 < n) [NeZero p] {Bn α : ℝ} (hB : 1 ≤ Bn)
    (hα : 0 < α) (hp : 1 ≤ Real.log p) (hb : 1 ≤ Real.log (1 / α))
    (h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n) :
    Real.log (p * n) ^ 2 * covDevLevelExp n p Bn α ≤ 3600 * bootRateExp n p Bn α ^ 3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have ha : 1 ≤ Real.log (p * n) := hp.trans (Real.log_le_log (by linarith) (by nlinarith))
  have hΔ := covDevLevelExp_le hn hB hα ha hb h40
  set a := Real.log (p * n)
  set lam := Real.log (1 / α)
  have hx0 : 0 ≤ Bn ^ 2 * a ^ 5 * lam ^ 2 / n := by positivity
  have hD : bootRateExp n p Bn α ^ 3 = a ^ 2 * √(Bn ^ 2 * a * lam ^ 2 / n) := by
    rw [bootRateExp, rpow_sixth_pow_three hx0,
      show Bn ^ 2 * a ^ 5 * lam ^ 2 / n = (a ^ 2) ^ 2 * (Bn ^ 2 * a * lam ^ 2 / n) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hD]
  calc a ^ 2 * covDevLevelExp n p Bn α ≤ a ^ 2 * (3600 * √(Bn ^ 2 * a * lam ^ 2 / n)) := by
        gcongr
    _ = _ := by ring

/-- **The (E.2) level in rate form** under (40), `q ≥ 2`:
`log²(pn) Δₙ^{E2}(α) ≤ 400 (5 + q) (D_n^{(1)}(α) + D_{n,q}^{(2)}(α))³`. -/
lemma sq_log_mul_covDevLevelPoly_le (hn : 0 < n) [NeZero p] {Bn q α : ℝ} (hB : 1 ≤ Bn)
    (hq : 2 ≤ q) (hα : 0 < α) (hp : 1 ≤ Real.log p) (hb' : 1 ≤ Real.log (1 / α))
    (h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n) :
    Real.log (p * n) ^ 2 * covDevLevelPoly n p Bn q α
      ≤ 400 * (5 + q) * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) ^ 3 := by
  have hα1 : α ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / α)
    have e : α * (1 / α) = 1 := by field_simp
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have ha : 1 ≤ Real.log (p * n) := hp.trans (Real.log_le_log hp0 (by nlinarith))
  obtain ⟨hs2, hr2, hβ₁, hβ₂, hAb, hA0, hA1, hαn⟩ :=
    truncLevelPoly_facts (B := Bn) hn (by linarith) hq hα hα1
  obtain ⟨hℓ₁, hℓ₁0, hℓ₂, hℓ₂0, -, -, -, -⟩ := log_mul_div_alpha_bounds hp1 hn1 hα ha hb'
  obtain ⟨hℓ₁', hℓ₂'⟩ := log_mul_div_alpha_bounds_add hp1 hn1 hα
  set a := Real.log (p * n)
  set b'' := Real.log (1 / α)
  set M := (n : ℝ) ^ (1 / q)
  set A := α ^ (1 / (2 * q))
  set s := truncLevelPoly n Bn q α
  set r := envLevelPoly n Bn q α
  have hΔle : covDevLevelPoly n p Bn q α
      ≤ 124 * √(Bn ^ 2 * a * b'' ^ 2 / n) + 400 * (5 + q) * (Bn ^ 2 * a * (M ^ 2 / (n * A ^ 4))) :=
    by
    unfold covDevLevelPoly bernsteinLevel
    exact covDevLevelPoly_le_aux hn1 hB ha hb' (by linarith) hA0 hA1 hs2 hr2 hβ₁ hβ₂ hAb
      hℓ₁ hℓ₁' hℓ₁0 hℓ₂ hℓ₂' hℓ₂0 h40
  set x := Bn ^ 2 * a ^ 5 * b'' ^ 2 / n with hx
  have hx0 : 0 ≤ x := by positivity
  set y := Bn ^ 2 * a ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)) with hy
  have hy0 : 0 ≤ y := by
    have : 0 < α ^ (2 / q) := Real.rpow_pos_of_pos hα _
    have : 0 < (n : ℝ) ^ (1 - 2 / q) := Real.rpow_pos_of_pos hn0 _
    positivity
  set D1 := bootRateExp n p Bn α
  set D2 := bootRatePoly n p Bn q α
  have hD1 : D1 = x ^ (1 / 6 : ℝ) := rfl
  have hD2 : D2 = y ^ (1 / 3 : ℝ) := rfl
  have hD10 : 0 ≤ D1 := by rw [hD1]; exact Real.rpow_nonneg hx0 _
  have hD20 : 0 ≤ D2 := by rw [hD2]; exact Real.rpow_nonneg hy0 _
  have hT : a ^ 2 * √(Bn ^ 2 * a * b'' ^ 2 / n) = D1 ^ 3 := by
    rw [hD1, rpow_sixth_pow_three hx0, hx,
      show Bn ^ 2 * a ^ 5 * b'' ^ 2 / n = (a ^ 2) ^ 2 * (Bn ^ 2 * a * b'' ^ 2 / n) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hτ : a ^ 2 * (Bn ^ 2 * a * (M ^ 2 / (n * A ^ 4))) = D2 ^ 3 := by
    rw [hD2, rpow_third_pow_three hy0, hy, hαn]
    have : 0 < A := hA0
    have : 0 < M := Real.rpow_pos_of_pos hn0 _
    field_simp
  have hcube : D1 ^ 3 + D2 ^ 3 ≤ (D1 + D2) ^ 3 := by
    have e : (D1 + D2) ^ 3 = D1 ^ 3 + D2 ^ 3 + 3 * (D1 * D2) * (D1 + D2) := by ring
    have : 0 ≤ 3 * (D1 * D2) * (D1 + D2) := by positivity
    linarith
  have h3 : 0 ≤ D1 ^ 3 := by positivity
  have h4 : (124 : ℝ) ≤ 400 * (5 + q) := by linarith
  calc a ^ 2 * covDevLevelPoly n p Bn q α
      ≤ a ^ 2 * (124 * √(Bn ^ 2 * a * b'' ^ 2 / n)
          + 400 * (5 + q) * (Bn ^ 2 * a * (M ^ 2 / (n * A ^ 4)))) := by gcongr
    _ = 124 * D1 ^ 3 + 400 * (5 + q) * D2 ^ 3 := by rw [← hT, ← hτ]; ring
    _ ≤ 400 * (5 + q) * D1 ^ 3 + 400 * (5 + q) * D2 ^ 3 := by
        have := mul_le_mul_of_nonneg_right h4 h3
        linarith
    _ = 400 * (5 + q) * (D1 ^ 3 + D2 ^ 3) := by ring
    _ ≤ _ := by gcongr

end Bookkeeping

/-! ### (M.1') on the facets and the covariance -/

section Facets

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p m : ℕ} {κ : Type*} [Fintype κ]

/-- **(M.1') in covariance form**: if `BBᵀ = Σ` and the coordinates of `Xᵢ` are square
integrable, then `∑ₗ (vB)ₖₗ² = vₖᵀ Σ vₖ = n⁻¹ ∑ᵢ E (vₖᵀ Xᵢ)²`. -/
lemma sum_mul_sq_eq_linData {X : Fin n → Ω → Fin p → ℝ} (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P) (v : Matrix (Fin m) (Fin p) ℝ) (k : Fin m) :
    ∑ l, (v * B) k l ^ 2 = (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P := by
  have hL : ∑ l, (v * B) k l ^ 2 = ∑ j, ∑ j', v k j * v k j' * popCov P X j j' := by
    simp_rw [← hB, Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => by ring
  have hR : ∀ i, ∫ ω, linData v X i ω k ^ 2 ∂P
      = ∑ j, ∑ j', v k j * v k j' * ∫ ω, X i ω j * X i ω j' ∂P := fun i => by
    simp_rw [sq]
    exact integral_mulVec_mul (Z := X i) v (hX2 i) k k
  rw [hL]
  simp_rw [hR, popCov, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => by ring

/-- Square integrability of the coordinates from (E.1). -/
lemma memLp_two_of_expMoment {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) {Bn : ℝ}
    (hBn : 0 < Bn) (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P) (i : Fin n)
    (j : Fin p) : MemLp (fun ω => X i ω j) 2 P := by
  have hm : Measurable fun ω => X i ω j := (measurable_pi_apply j).comp (hX i)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simpa only [sq_abs] using integrable_abs_pow_of_exp hm hBn (hE1i i j) 2

/-- Square integrability of the coordinates from (E.2) with `q ≥ 2` (finite measure). -/
lemma memLp_two_of_polyMoment [IsFiniteMeasure P] {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) {Bn q : ℝ} (hBn : 0 < Bn) (hq : 2 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P) (i : Fin n) (j : Fin p) :
    MemLp (fun ω => X i ω j) 2 P := by
  have hm : Measurable fun ω => X i ω j := (measurable_pi_apply j).comp (hX i)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (((integrable_const 1).add (hE2i i)).const_mul (Bn ^ 2)).mono' (by fun_prop)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 : |X i ω j| ≤ ‖X i ω‖ := abs_coord_le_norm (X i ω) j
  have h2 : |X i ω j| ^ 2 ≤ ‖X i ω‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 := sq_le_one_add_rpow (u := ‖X i ω‖ / Bn) (by positivity) hq
  have e : ‖X i ω‖ ^ 2 = Bn ^ 2 * (‖X i ω‖ / Bn) ^ 2 := by field_simp
  show |X i ω j| ^ 2 ≤ Bn ^ 2 * (1 + (‖X i ω‖ / Bn) ^ q)
  have : Bn ^ 2 * (‖X i ω‖ / Bn) ^ 2 ≤ Bn ^ 2 * (1 + (‖X i ω‖ / Bn) ^ q) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

end Facets

/-! ### The bound on the covariance event -/

section OnEvent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p m : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **The rate on the covariance event.** If `max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| ≤ Δ` at `ω` and
`log²(pn) Δ ≤ R`, then for every polytope sandwich `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + a/n}` with
`1 ≤ m ≤ (pn)^d` facets satisfying (S) (`s`-sparse rows, entries of modulus `≤ 1`) and
`∑ₗ (vB)ₖₗ² ≥ b > 0`, `|P_e(S^{eX} ∈ A) − P(Bη ∈ A)|
  ≤ c (12 (d + 3)² s² R/b)^{1/3} + (a/√b)(√(2(d + 2)) + 2) n⁻¹ log^{1/2}(pn)`. -/
lemma multStat_simpleConvex_le_of_level [NeZero p] (hn : 0 < n) (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k) {Δ : ℝ} {ω : Ω}
    (hω : ∀ j k, |empCov (fun i => X i ω) j k - popCov P X j k| ≤ Δ) {R : ℝ}
    (hR : Real.log ((p : ℝ) * n) ^ 2 * Δ ≤ R) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (v : Matrix (Fin m) (Fin p) ℝ) (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hvar : ∀ k, b ≤ ∑ l, (v * B) k l ^ 2) {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
        - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
      ≤ (stepC₂ / 2 + stepC₁ + 2) * (12 * (d + 3) ^ 2 * ((s : ℝ) ^ 2 * R) / b) ^ (1 / 3 : ℝ)
        + a / √b * (√(2 * (d + 2)) + 2) * (√(Real.log ((p : ℝ) * n)) / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hL : 1 ≤ Real.log ((p : ℝ) * n) :=
    hp.trans (Real.log_le_log (by linarith) (by nlinarith))
  have hd := nonneg_of_le_rpow hp hn hm0 hmd
  obtain ⟨-, hl2⟩ := log_pad_le hp hn hm0 hmd
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hω 0 0)
  have h := multStat_polySet_sub_le_sparse_pad B hB hω v hsupp hv1 hb hvar hm0
    (ε := a / n) (by positivity) hlow hup
  have hM3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  have hl2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hℓe : Real.log (2 * ((m + 3 : ℕ) : ℝ)) = Real.log 2 + Real.log ((m + 3 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) hM3.ne'
  have hℓ1 : 1 ≤ Real.log (2 * ((m + 3 : ℕ) : ℝ)) := by
    rw [hℓe]; linarith [one_le_log_pad m, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hℓK : Real.log (2 * ((m + 3 : ℕ) : ℝ)) ≤ (d + 3) * Real.log ((p : ℝ) * n) := by
    rw [hℓe]; nlinarith
  have hR' : Real.log ((p : ℝ) * n) ^ 2 * ((s : ℝ) ^ 2 * Δ) ≤ (s : ℝ) ^ 2 * R := by
    have := mul_le_mul_of_nonneg_left hR (sq_nonneg (s : ℝ))
    linarith
  have t1 := compRate_le_of_sq_mul_le hb hℓ1 hℓK (by positivity) hR'
  have t2 := nazTerm_le_sqrt (b := b) ha (by linarith : (0 : ℝ) ≤ d + 2) hL hl2 hn0
  exact h.trans (add_le_add t1 t2)

end OnEvent

/-! ### Proposition 4.1 of [CCK17] in the paper's form -/

section Prop41

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [IsProbabilityMeasure P] in
/-- With `n = 0`, (M.1') with `b > 0` fails for every facet. -/
lemma not_forall_le_secondMoment_linData_of_zero {X : Fin 0 → Ω → Fin p → ℝ} {m : ℕ}
    (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) {b : ℝ} (hb : 0 < b)
    (hM1 : ∀ k, b ≤ ((0 : ℕ) : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P) : False := by
  have := hM1 ⟨0, hm0⟩
  simp at this
  linarith

/-- The cube-root rescaling `(K D³)^{1/3} = K^{1/3} D`. -/
lemma cube_root_mul_pow_three {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) :
    (K * D ^ 3) ^ (1 / 3 : ℝ) = K ^ (1 / 3 : ℝ) * D := by
  rw [Real.mul_rpow hK (by positivity), pow_three_rpow_third hD]

/-- **[CCK17], Proposition 4.1, p. 2319, case (E.1), in the paper's form** (multiplier bootstrap
for simple convex sets). Let `X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ`
satisfying (E.1) `E e^{|Xᵢⱼ|/Bₙ} ≤ 2` and the `k = 2` part of (M.2) `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²`,
with `Bₙ ≥ 1` and `log p ≥ 1`; let `B` be any matrix with `BBᵀ = Σ = n⁻¹ ∑ᵢ E[XᵢXᵢᵀ]`. Then for
every `α ∈ (0, e⁻¹)` there is a measurable event `G` with `P(G) ≥ 1 − α` on which, for all
`a ≥ 0`, `b > 0`, `d`, `s`, every `v ∈ ℝ^{m×p}` with `1 ≤ m ≤ (pn)^d` whose rows have at most
`s` nonzero entries of modulus `≤ 1` (condition (S)) and satisfy (M.1')
`n⁻¹ ∑ᵢ E (vₖᵀXᵢ)² ≥ b`, and every `A` with `{v w ≤ c} ⊆ A ⊆ {v w ≤ c + a/n}` (condition (C)),
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C(a, b, d, s) D_n^{(1)}(α)`,
`C = bootSimpleConvexConstExp a b d s`. That is, `ρ^{MB}_n(𝒜) ≤ C D_n^{(1)}(α)` with probability
at least `1 − α`, simultaneously for all such classes `𝒜`. -/
theorem multiplierBootstrap_simpleConvex_of_expMoment (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (a b d : ℝ) (m s : ℕ)
      (v : Matrix (Fin m) (Fin p) ℝ), 0 ≤ a → 0 < b → 0 < m → (m : ℝ) ≤ ((p : ℝ) * n) ^ d →
      (∀ k, (rowSupp v k).card ≤ s) → (∀ k j, |v k j| ≤ 1) →
      (∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', linData v X i ω' k ^ 2 ∂P) →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin m → ℝ),
      polySet v c ⊆ A → A ⊆ polySet v (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstExp a b d s * bootRateExp n p Bn α := by
  have := ne_zero_of_one_le_log hp
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hPu : 1 - α ≤ P.real univ := by rw [probReal_univ]; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨univ, MeasurableSet.univ, hPu, fun ω _ a b d m s v _ hb hm0 _ _ _ hM1 =>
      (not_forall_le_secondMoment_linData_of_zero v hm0 hb hM1).elim⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb' : 1 ≤ Real.log (1 / α) := by
    rw [one_div, Real.log_inv]
    have := (Real.log_lt_log_iff hα (Real.exp_pos _)).2 hαe
    rw [Real.log_exp] at this
    linarith
  have hX2 := memLp_two_of_expMoment hX (by linarith : (0 : ℝ) < Bn) hE1i
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 ≤ Real.log (p * n) := Real.log_nonneg (by nlinarith)
  have hD0 : 0 ≤ bootRateExp n p Bn α := Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg
    (sq_nonneg _) (pow_nonneg ha0 5)) (sq_nonneg _)) hn0.le) _
  by_cases h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n
  · refine ⟨_, measurableSet_empCov_dev_le hX (covDevLevelExp n p Bn α),
      one_sub_le_measureReal_empCov_dev_of_expMoment hn hX hind h0 (by linarith) hE1i hE1 hM22 hα
        hα1,
      fun ω hω a b d m s v ha hb hm0 hmd hsupp hv1 hM1 A c hlow hup => ?_⟩
    have hvar : ∀ k, b ≤ ∑ l, (v * B) k l ^ 2 := fun k =>
      (hM1 k).trans_eq (sum_mul_sq_eq_linData B hB hX2 v k).symm
    have h := multStat_simpleConvex_le_of_level hn hp B hB hω
      (sq_log_mul_covDevLevelExp_le hn hBn hα hp hb' h40) ha hb v hm0 hmd hsupp hv1 hvar
      hlow hup
    have hd := nonneg_of_le_rpow hp hn hm0 hmd
    have hK0 : 0 ≤ 43200 * (d + 3) ^ 2 * (s : ℝ) ^ 2 / b := by positivity
    have e : 12 * (d + 3) ^ 2 * ((s : ℝ) ^ 2 * (3600 * bootRateExp n p Bn α ^ 3)) / b
        = 43200 * (d + 3) ^ 2 * (s : ℝ) ^ 2 / b * bootRateExp n p Bn α ^ 3 := by ring
    rw [e, cube_root_mul_pow_three hK0 hD0] at h
    have t := sqrt_log_div_le_bootRateExp hn hBn
      (hp.trans (Real.log_le_log (by linarith) (show (p : ℝ) ≤ p * n by nlinarith))) hb'
    have hN : 0 ≤ a / √b * (√(2 * (d + 2)) + 2) := by positivity
    refine h.trans ?_
    calc _ ≤ (stepC₂ / 2 + stepC₁ + 2)
            * ((43200 * (d + 3) ^ 2 * (s : ℝ) ^ 2 / b) ^ (1 / 3 : ℝ) * bootRateExp n p Bn α)
          + a / √b * (√(2 * (d + 2)) + 2) * bootRateExp n p Bn α := by gcongr
      _ = ((stepC₂ / 2 + stepC₁ + 2) * (43200 * (d + 3) ^ 2 * (s : ℝ) ^ 2 / b) ^ (1 / 3 : ℝ)
            + a / √b * (√(2 * (d + 2)) + 2)) * bootRateExp n p Bn α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hD0
  · refine ⟨univ, MeasurableSet.univ, hPu, fun ω _ a b d m s v _ _ _ _ _ _ _ A c _ _ => ?_⟩
    have hD : 1 ≤ bootRateExp n p Bn α := by
      unfold bootRateExp
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [le_div_iff₀ hn0]; linarith [not_le.1 h40]
    have hC1 : 1 ≤ bootSimpleConvexConstExp a b d s := le_max_left _ _
    calc _ ≤ 1 := abs_measureReal_sub_measureReal_le_one _ _ _ _
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ _ := mul_le_mul hC1 hD zero_le_one (by linarith)

/-- **[CCK17], Proposition 4.1, p. 2319, case (E.2), in the paper's form.** As
`multiplierBootstrap_simpleConvex_of_expMoment`, under (E.2) `E (maxⱼ |Xᵢⱼ|/Bₙ)^q ≤ 2` with any
`q > 0` and the `k = 2` part of (M.2) in lower-integral form `n⁻¹ ∑ᵢ ∫⁻ ‖Xᵢⱼ‖ₑ⁴ ≤ Bₙ²`: for every
`α ∈ (0, e⁻¹)` there is a measurable event `G` with `P(G) ≥ 1 − α` on which, uniformly over the
same sets, `|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C(a, b, d, s, q) (D_n^{(1)}(α) + D_{n,q}^{(2)}(α))`,
`C = bootSimpleConvexConstPoly a b d s q`. For `q < 2` the claim is trivial
(`D_{n,q}^{(2)}(α) ≥ 1`). -/
theorem multiplierBootstrap_simpleConvex_of_polyMoment (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq0 : 0 < q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (a b d : ℝ) (m s : ℕ)
      (v : Matrix (Fin m) (Fin p) ℝ), 0 ≤ a → 0 < b → 0 < m → (m : ℝ) ≤ ((p : ℝ) * n) ^ d →
      (∀ k, (rowSupp v k).card ≤ s) → (∀ k j, |v k j| ≤ 1) →
      (∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', linData v X i ω' k ^ 2 ∂P) →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin m → ℝ),
      polySet v c ⊆ A → A ⊆ polySet v (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstPoly a b d s q *
          (bootRateExp n p Bn α + bootRatePoly n p Bn q α) := by
  have := ne_zero_of_one_le_log hp
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hPu : 1 - α ≤ P.real univ := by rw [probReal_univ]; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨univ, MeasurableSet.univ, hPu, fun ω _ a b d m s v _ hb hm0 _ _ _ hM1 =>
      (not_forall_le_secondMoment_linData_of_zero v hm0 hb hM1).elim⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hb' : 1 ≤ Real.log (1 / α) := by
    rw [one_div, Real.log_inv]
    have := (Real.log_lt_log_iff hα (Real.exp_pos _)).2 hαe
    rw [Real.log_exp] at this
    linarith
  have ha1 : 1 ≤ Real.log (p * n) := hp.trans (Real.log_le_log (by linarith) (by nlinarith))
  have ha0 : 0 ≤ Real.log (p * n) := by linarith
  have hD10 : 0 ≤ bootRateExp n p Bn α := Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg
    (sq_nonneg _) (pow_nonneg ha0 5)) (sq_nonneg _)) hn0.le) _
  have hD20 : 0 ≤ bootRatePoly n p Bn q α := by
    have : 0 < α ^ (2 / q) := Real.rpow_pos_of_pos hα _
    have : 0 < (n : ℝ) ^ (1 - 2 / q) := Real.rpow_pos_of_pos hn0 _
    exact Real.rpow_nonneg (by positivity) _
  -- the trivial case: `|·| ≤ 1 ≤ C (D₁ + D₂)` whenever `D₁ + D₂ ≥ 1`
  have triv : 1 ≤ bootRateExp n p Bn α + bootRatePoly n p Bn q α → ∃ G : Set Ω, MeasurableSet G ∧
      1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (a b d : ℝ) (m s : ℕ)
      (v : Matrix (Fin m) (Fin p) ℝ), 0 ≤ a → 0 < b → 0 < m → (m : ℝ) ≤ ((p : ℝ) * n) ^ d →
      (∀ k, (rowSupp v k).card ≤ s) → (∀ k j, |v k j| ≤ 1) →
      (∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', linData v X i ω' k ^ 2 ∂P) →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin m → ℝ),
      polySet v c ⊆ A → A ⊆ polySet v (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstPoly a b d s q *
          (bootRateExp n p Bn α + bootRatePoly n p Bn q α) := by
    intro hD
    refine ⟨univ, MeasurableSet.univ, hPu, fun ω _ a b d m s v _ _ _ _ _ _ _ A c _ _ => ?_⟩
    have hC1 : 1 ≤ bootSimpleConvexConstPoly a b d s q := le_max_left _ _
    calc _ ≤ 1 := abs_measureReal_sub_measureReal_le_one _ _ _ _
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ _ := mul_le_mul hC1 hD zero_le_one (by linarith)
  by_cases hq : 2 ≤ q
  swap
  · -- `q < 2`: then `D_{n,q}^{(2)}(α) ≥ 1`
    refine triv ?_
    have hden1 : α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) ≤ 1 := by
      have h1 : α ^ (2 / q) ≤ 1 := Real.rpow_le_one hα.le hα1 (by positivity)
      have h2 : (n : ℝ) ^ (1 - 2 / q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
        rw [sub_nonpos, le_div_iff₀ hq0]; linarith)
      have h3 : 0 ≤ (n : ℝ) ^ (1 - 2 / q) := Real.rpow_nonneg hn0.le _
      nlinarith
    have hden0 : 0 < α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
      mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hn0 _)
    have hD2 : 1 ≤ bootRatePoly n p Bn q α := by
      unfold bootRatePoly
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [le_div_iff₀ hden0]
      have : 1 ≤ Bn ^ 2 * Real.log (p * n) ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hBn) (one_le_pow₀ ha1)
      linarith
    linarith
  by_cases h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n
  swap
  · refine triv ?_
    have hD : 1 ≤ bootRateExp n p Bn α := by
      unfold bootRateExp
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [le_div_iff₀ hn0]; linarith [not_le.1 h40]
    linarith
  have hX2 := memLp_two_of_polyMoment hX (by linarith : (0 : ℝ) < Bn) hq hE2i
  refine ⟨_, measurableSet_empCov_dev_le hX (covDevLevelPoly n p Bn q α),
    one_sub_le_measureReal_empCov_dev_of_polyMoment hn hX hind h0 (by linarith) hq hE2i hE2 hM22 hα
      hα1,
    fun ω hω a b d m s v ha hb hm0 hmd hsupp hv1 hM1 A c hlow hup => ?_⟩
  have hvar : ∀ k, b ≤ ∑ l, (v * B) k l ^ 2 := fun k =>
    (hM1 k).trans_eq (sum_mul_sq_eq_linData B hB hX2 v k).symm
  have h := multStat_simpleConvex_le_of_level hn hp B hB hω
    (sq_log_mul_covDevLevelPoly_le hn hBn hq hα hp hb' h40) ha hb v hm0 hmd hsupp hv1 hvar
    hlow hup
  have hd := nonneg_of_le_rpow hp hn hm0 hmd
  set D := bootRateExp n p Bn α + bootRatePoly n p Bn q α
  have hD0 : 0 ≤ D := by positivity
  have hK0 : 0 ≤ 4800 * (5 + q) * (d + 3) ^ 2 * (s : ℝ) ^ 2 / b := by
    have : 0 ≤ 5 + q := by linarith
    positivity
  have e : 12 * (d + 3) ^ 2 * ((s : ℝ) ^ 2 * (400 * (5 + q) * D ^ 3)) / b
      = 4800 * (5 + q) * (d + 3) ^ 2 * (s : ℝ) ^ 2 / b * D ^ 3 := by ring
  rw [e, cube_root_mul_pow_three hK0 hD0] at h
  have t := (sqrt_log_div_le_bootRateExp hn hBn ha1 hb').trans (le_add_of_nonneg_right hD20)
  have hN : 0 ≤ a / √b * (√(2 * (d + 2)) + 2) := by positivity
  refine h.trans ?_
  calc _ ≤ (stepC₂ / 2 + stepC₁ + 2)
          * ((4800 * (5 + q) * (d + 3) ^ 2 * (s : ℝ) ^ 2 / b) ^ (1 / 3 : ℝ) * D)
        + a / √b * (√(2 * (d + 2)) + 2) * D := by gcongr
    _ = ((stepC₂ / 2 + stepC₁ + 2) * (4800 * (5 + q) * (d + 3) ^ 2 * (s : ℝ) ^ 2 / b)
          ^ (1 / 3 : ℝ) + a / √b * (√(2 * (d + 2)) + 2)) * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hD0

end Prop41

/-! ### Non-vacuity -/

section Example

/-- The Rademacher design of `HighDimBootstrapMaximal.radGaussCopy_multiplierBootstrap_hypotheses`
satisfies (M.1') for the identity facet matrix with `b = 1`. -/
lemma one_le_secondMoment_linData_one_radGaussCopy (n p : ℕ) (hn : 0 < n) :
    ∀ k : Fin p, (1 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω,
      linData (1 : Matrix (Fin p) (Fin p) ℝ) (radGaussCopyVec n p 0) i ω k ^ 2
        ∂radGaussCopyMeasure n p := by
  obtain ⟨-, -, -, -, hM1, -⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  rw [linData_one]
  exact hM1

/-- **Non-vacuity of `multiplierBootstrap_simpleConvex_of_expMoment`.** Rademacher data
(`Σ = B = I`, `b = 1`, `Bₙ = 2`) with the identity as facet matrix (`m = p`, `d = 1`, `s = 1`): for
`n ≥ 1`, `log p ≥ 1` and `α ∈ (0, e⁻¹)`, on a measurable event of probability at least `1 − α`, for
all `a ≥ 0` and every `A` with `{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`,
`|P_e(S^{eX} ∈ A) − P(η ∈ A)| ≤ C(a, 1, 1, 1) D_n^{(1)}(α)`. -/
theorem radGaussCopy_multiplierBootstrap_simpleConvex_of_expMoment (n p : ℕ) (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a : ℝ, 0 ≤ a → ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ bootSimpleConvexConstExp a 1 1 1 * bootRateExp n p 2 α := by
  have := ne_zero_of_one_le_log hp
  obtain ⟨hX, hind, hX1, hB, -, -, -, hM22⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_simpleConvex_of_expMoment hp hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (1 : ℝ) ≤ 2) hE1i hE1 hM22 hα hαe
  exact ⟨G, hGm, hPG, fun ω hω a ha A c hlow hup => by
    simpa using hG ω hω a 1 1 p 1 1 ha one_pos (Nat.pos_of_ne_zero (NeZero.ne p))
      (radGaussCopy_le_rpow_one n p hn) rowSupp_one_card_le abs_one_apply_le
      (one_le_secondMoment_linData_one_radGaussCopy n p hn) A c hlow hup⟩

/-- **Non-vacuity of `multiplierBootstrap_simpleConvex_of_polyMoment`.** The design of
`radGaussCopy_multiplierBootstrap_simpleConvex_of_expMoment` with (E.2), `Bₙ = 2`, `q = 4`: on a
measurable event of probability at least `1 − α`, for all `a ≥ 0` and every `A` with
`{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`,
`|P_e(S^{eX} ∈ A) − P(η ∈ A)| ≤ C(a, 1, 1, 1, 4) (D_n^{(1)}(α) + D_{n,4}^{(2)}(α))`. -/
theorem radGaussCopy_multiplierBootstrap_simpleConvex_of_polyMoment (n p : ℕ) (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a : ℝ, 0 ≤ a → ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ bootSimpleConvexConstPoly a 1 1 1 4 * (bootRateExp n p 2 α + bootRatePoly n p 2 4 α) := by
  have := ne_zero_of_one_le_log hp
  obtain ⟨hX, hind, hX1, hB, -, -, hi4, hM22⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_four n p
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_simpleConvex_of_polyMoment hp hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 4)
    hE2i hE2 (lintegral_fourth_le_of_integral hi4 hM22) hα hαe
  exact ⟨G, hGm, hPG, fun ω hω a ha A c hlow hup => by
    simpa using hG ω hω a 1 1 p 1 1 ha one_pos (Nat.pos_of_ne_zero (NeZero.ne p))
      (radGaussCopy_le_rpow_one n p hn) rowSupp_one_card_le abs_one_apply_le
      (one_le_secondMoment_linData_one_radGaussCopy n p hn) A c hlow hup⟩

end Example

end HighDimBootstrapConvex
end EmpiricalProcess
