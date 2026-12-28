/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.BootstrapConvex
import EmpiricalProcess.GaussianApproximation.BootstrapEmpirical
import Mathlib.Analysis.PSeries

/-!
# Corollaries 3.1 and 4.1, Remark 4.2, and steps of Propositions 3.2 and 4.2 of [CCK17]

Continuation of `EmpiricalProcess.GaussianApproximation.CLTConvex` (Propositions 3.1 and 3.2, Step
1, Theorem 4.1 for polytope sandwiches), `EmpiricalProcess.GaussianApproximation.BootstrapConvex`
(Proposition 4.1) and `EmpiricalProcess.GaussianApproximation.BootstrapEmpirical` (Proposition 4.3).
Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: log-concave measures and Corollary 3.1,
p. 2316; Definition 3.1, p. 2316; Proposition 3.2, p. 2317; condition (S), Proposition 4.1,
p. 2319; Remark 4.2, pp. 2319–2320; Corollary 4.1, p. 2320; Proposition 4.2, p. 2321;
Proposition 4.3, p. 2322; proof of Corollary 3.1 (Borell's inequality, [CCK17]'s references
[11], Lemma 3.1, and [28], Appendix III), p. 2335; proof of Proposition 3.2 (truncation
`R = pn^{5/2}`, p. 2335; statement of Lemma D.1, p. 2336; Step 1, pp. 2336–2337; Step 2,
pp. 2337–2338); proof of Lemma D.1 (`d_BM`, (36), Barvinok's Corollary 1.5 = reference [4],
(37)), pp. 2338–2339; proof of Corollary 4.1, p. 2345; proof of Proposition 4.2, pp. 2345–2347;
proof of Proposition 4.3, pp. 2347–2349.

## Main results

1. **Corollary 3.1** (`simpleConvex_sub_le_logConcave`; `ψ₁` form
   `simpleConvex_sub_le_psiOne`): if every `Xᵢ` satisfies `PsiOneL2Bound` (Borell's lemma for
   log-concave laws, see below) and `k₁‖u‖² ≤ E(uᵀXᵢ)² ≤ k₂‖u‖²`, then for every set
   sandwiched by a polytope with `1 ≤ m ≤ (pn)^d` unit facet normals,
   `|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(a, d, k₁, k₂, c) n^{-1/6} log^{7/6}(pn)`. The `ψ₁` bound
   `E e^{|V|/K} ≤ 2` yields (E.1') and (M.2') with `Bₙ = 12 max(1, K)³` (`psiOne_moments`).
2. **Corollary 4.1** (`multiplierBootstrap_logConcave`; `ψ₁` form
   `multiplierBootstrap_facets_psiOne`): with the facet normals of the class the rows of one
   matrix `V` with `M ≤ (pn)^d` rows, with probability at least `1 − α`, simultaneously for all
   such sets, `|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C n^{-1/6} log^{5/6}(pn) log^{1/3}(1/α)`.
   Condition (S) is not assumed. The proof applies the covariance-deviation bound of
   Proposition 4.1 to the `M`-dimensional data `VXᵢ` (`empCov_mulVec`, `popCov_linData`).
3. **Remark 4.2** (`ae_eventually_of_summable`, the Borel–Cantelli step;
   `multiplierBootstrap_simpleConvex_ae_of_expMoment`, `_ae_of_polyMoment` for Proposition 4.1;
   `empBootstrap_rect_ae_of_expMoment` for Proposition 4.3): for data `X^{(n)}` on one probability
   space and any summable levels `αₙ ∈ (0, e⁻¹)`, almost surely the bootstrap bounds hold for all
   large `n`. For `αₙ = n⁻¹ (log n)⁻²` (`bootstrapLevel`, `summable_bootstrapLevel` by Cauchy
   condensation), `D_n^{(1)}(αₙ) → 0` if `Bₙ² log⁷(pₙn)/n → 0`
   (`tendsto_bootRateExp_bootstrapLevel`) and `D_{n,q}^{(2)}(αₙ) → 0` if
   `Bₙ² log³(pₙn) log^{4/q} n / n^{1-4/q} → 0` (`tendsto_bootRatePoly_bootstrapLevel`), as asserted
   in [CCK17].
4. **Steps of the proof of Proposition 3.2.** The truncation to the cube `‖w‖ ≤ pn^{5/2}`
   (`abs_sub_le_cube_of_expMoment`: error `4Bₙ/n²` under (E.1), by Markov's inequality,
   `measureReal_norm_normSum_gt_le`); the second case of Step 2
   (`sparsePolytope_thin_sub_le_of_expMoment`: a set inside a sparse polytope whose `δ`-shrinkage is
   empty); the domination step common to both cases of Step 2 (`abs_measureReal_sub_le_of_subset`).
5. **Proposition 4.2, second case** (`multStat_thin_polySet_sub_le`, deterministic in the data;
   on the covariance event its bound is of order `D_n^{(1)}(α)`, which suffices for (14)).
6. **Lemma D.1, assembly** (`polySet_stackMat_subset_iInter_subset`,
   `polySet_supportVal_subset_iInter_subset`): component approximations `P_q ⊆ A_q ⊆ (1 + γ)P_q`
   stack (`stackMat`, `polySet_stack`) to `Aᵐ ⊆ ⋂_q A_q ⊆ (1 + γ)Aᵐ` with `m = QM` facets,
   preserving sparsity; with unit normals, support values (`supportVal`, `polySet_supportVal`) and
   `⋂_q A_q` in the Euclidean ball of radius `R`, `(1 + γ)Aᵐ ⊆ A^{m,γR}`.
7. **Non-vacuity**: Rademacher designs (`rademacher_design_facts`,
   `rademacher_design_moments`): `radGaussCopy_simpleConvex_psiOne`,
   `radGaussCopy_simpleConvex_logConcave`, `radGaussCopy_multiplierBootstrap_facets_psiOne`,
   `radGaussCopy_multiplierBootstrap_logConcave`, `radGaussCopy_abs_sub_le_cube_of_expMoment`,
   `radGaussCopy_sparsePolytope_thin_of_expMoment` (the hyperplane `{w_{j₀} = 0}` as a two-facet
   polytope, `slabMat`), `multStat_thin_polySet_example`; for the almost-sure results, the first `n`
   vectors of one infinite Rademacher sequence (`radSeqMeasure`, `radSeqVec`):
   `radSeq_multiplierBootstrap_ae_of_expMoment`, `radSeq_multiplierBootstrap_ae_of_polyMoment`,
   `radSeq_empBootstrap_ae_of_expMoment`, `tendsto_bootRateExp_bootstrapLevel_const`,
   `tendsto_bootRatePoly_bootstrapLevel_const`; an `example` for
   `polySet_stackMat_subset_iInter_subset` and `polySet_supportVal_subset_iInter_subset`.

## Hypotheses standing for literature results

* `PsiOneL2Bound P Z c`: `‖uᵀZ‖_{ψ₁} ≤ c ‖uᵀZ‖_{L²}` for all `u` (in the form
  `E e^{|uᵀZ|/C} ≤ 2` for `C ≥ c (E(uᵀZ)²)^{1/2}`). For log-concave `Z` it holds with a universal
  `c` (Borell (1974), Lemma 3.1; Milman and Schechtman (1986), Appendix III); it is proved with
  `c = 20` in `HighDimLogConcave.psiOneL2Bound_of_isLogConcaveMeasure`, and Corollaries 3.1 and
  4.1 under log-concavity itself are in `EmpiricalProcess.GaussianApproximation.LogConcave`.
* `polySet_stackMat_subset_iInter_subset`, `polySet_supportVal_subset_iInter_subset`: the component
  approximations `happrox` (Barvinok's Corollary 1.5 and the facet count (37) in [CCK17]'s proof of
  Lemma D.1).

## Deviations and conventions (the library's own)

* **Corollaries 3.1 and 4.1.** The eigenvalue bounds are stated as
  `k₁ ∑ⱼ uⱼ² ≤ E(uᵀXᵢ)² ≤ k₂ ∑ⱼ uⱼ²` for all `u` (equivalent); square integrability of `Xᵢ` is
  derived from `PsiOneL2Bound`. The `ψ₁` forms assume only `E e^{|vₖᵀXᵢ|/K} ≤ 2` on the facets
  (more general; for Corollary 4.1 also square-integrable coordinates). Facets are unit rows of
  `v` (Corollary 3.1) or of `V` (Corollary 4.1, facets of a set: `V.submatrix σ id` for any
  `σ : Fin m → Fin M` with `1 ≤ m ≤ (pn)^d`). The rates are written as
  `(log⁷(pn)/n)^{1/6}` and `(log⁵(pn) log²(1/α)/n)^{1/6}`. `n ≥ 1` is assumed in the paper
  forms (for (M.1') with `b = k₁`); [CCK17] assume `n ≥ 4`.
* **Corollary 4.1, dimension.** The covariance level in dimension `M` is compared with the level
  in dimension `M + p` (`covDevLevelExp_mono`, `log_add_dim_le`), so that `log(pn)` remains the
  leading logarithm when `M < p`; this costs the factor `((d + 3)⁵)^{1/6}` in `facetBootConst`.
* **Remark 4.2.** No relation between the data for different `n` is assumed (the first
  Borel–Cantelli lemma needs none). Hypotheses are required only for all large `n`. The
  constants depend on `a, b, d, s` (and `q`), as in [CCK17] where these are fixed.
* **Proposition 3.2 truncation.** [CCK17] bound `P(S^X ∉ cube)` by `C/n^{1/2}` through
  `P(maxᵢⱼ |Xᵢⱼ| > pn²)`; here Markov's inequality for `‖S_n‖` gives `2Bₙ/n²` for each of
  `S^X` and `S^Y` under (E.1). The cube is `‖w‖ ≤ p n² √n`. A version under (M.2) alone, which
  covers (E.2), is `HighDimSparseAssembly.abs_sub_le_cube_of_thirdMoment`.
* **Step 2, second case.** The polytope `U` with empty `δ`-shrinkage is a hypothesis (in
  [CCK17] it comes from Lemma D.1, with `δ = 2/n`). Only the (E.1) case is given here; the (E.2)
  case is `HighDimSparseThin.sparsePolytope_thin_sub_le_of_polyMoment` (`q ≥ 3`) and
  `HighDimCLTConvexTrunc.sparsePolytope_thin_sub_le_of_polyMoment_of_two_le` (`q ≥ 2`).
* **Proposition 4.2, second case.** The bound uses Theorem 4.1 for `U` and one Nazarov term for
  the Gaussian target; [CCK17] use Lemma A.1 for both the conditional and the target law. The
  bound therefore contains the Theorem 4.1 term for `U`, of order `D_n^{(1)}(α)` on the
  covariance event: weaker than [CCK17]'s intermediate `C log^{1/2}(pn)/n`, but enough for (14).
* **Lemma D.1.** The ball `sup_{w ∈ A} ‖w‖ ≤ R` is the Euclidean ball `∑ⱼ wⱼ² ≤ R²`
  (`Fin p → ℝ` carries the sup norm). `A` is assumed nonempty ([CCK17]: `A` contains the
  origin); the hypotheses `−βA_q ⊆ A_q` and the facet count enter only through `happrox`.
* **Constants** (`psiOneB`, `logConcaveScale`, `logConcaveConstExp`, `facetBootConst`,
  `logConcaveFacetBootConst`) are the library's own explicit functions of the parameters.

## Not formalized

* **Lemma D.1** beyond the assembly: the existence of the component approximations is derived in
  `EmpiricalProcess.GaussianApproximation.SparseThin` (`exists_component_approx`) from Barvinok's
  Corollary 1.5(2) and the facet count (37). The facet count is proved
  (`HighDimSparseFacets.polytopeFacetCount`), so only Barvinok's corollary remains an explicit
  literature hypothesis (`HighDimSparseFacets.exists_component_approx`); Mathlib has no theory
  of polytope approximation of convex bodies.
* **Step 2 of the proof of Proposition 3.2, first case** (a component without a ball of radius
  `1/n`) and **the first case of Proposition 4.2** are in
  `EmpiricalProcess.GaussianApproximation.SparseThin` (`sparseConvex_noBall_sub_le_of_expMoment`,
  `_of_polyMoment`, `multiplierBootstrap_noBall_of_expMoment`, `_of_polyMoment`), by a route
  avoiding Lemma A.2 and the Berry–Esseen bound for convex sets: the thin component lies in a thin
  sparse slab. **Proposition 3.2 for all of `A^{sp}(s)`** ((12), (13)) and **Proposition 4.2,
  (14)**, including the conditional-law truncation (p. 2346), are in
  `EmpiricalProcess.GaussianApproximation.SparseAssembly`; Proposition
  4.2, (15) (case (E.2)), over all of `A^{sp}(s)` is in
  `EmpiricalProcess.GaussianApproximation.SparseBootstrap`.
* **Almost-sure versions** (Remark 4.2, "similar conclusions also follow") other than those of
  Propositions 4.1 and 4.3 (E.1) are not in this file. Corollaries 4.1 and 4.2, Proposition 4.3
  under (E.2) and the first case of Proposition 4.2 are in
  `EmpiricalProcess.GaussianApproximation.CLTConvexTrunc` (`multiplierBootstrap_logConcave_ae`,
  `multiplierBootstrap_rect_ae_of_expMoment`, `_ae_of_polyMoment`,
  `empBootstrap_rect_ae_of_polyMoment`, `multiplierBootstrap_noBall_ae_of_expMoment`,
  `_ae_of_polyMoment`), each `ae_eventually_of_summable` applied to the corresponding
  high-probability result. The almost-sure form of Proposition 4.2 under (E.1) over all of
  `A^{sp}(s)`, covering both cases of [CCK17]'s proof, is
  `HighDimSparseAssembly.multiplierBootstrap_sparseConvex_ae_of_expMoment`.
* **(E.2) with `q < 3` in Proposition 2.1 and §3** is not in this file: [CCK17]'s step
  `E[|Z|³ 1{|Z| > t}] ≤ t^{3-q} E|Z|^q`, p. 2334, needs `q ≥ 3`. Proposition 2.1 under (E.2)
  for every `q ≥ 2` is `HighDimCLT.abs_rect_sub_le_of_polyMoment_of_two_le` (truncation
  with recentring), and §3 for every `q ≥ 2` is
  `EmpiricalProcess.GaussianApproximation.CLTConvexTrunc`.
* Log-concavity and Borell's lemma are not in this file; see
  `EmpiricalProcess.Probability.LogConcaveBorell` and
  `EmpiricalProcess.GaussianApproximation.LogConcave`.
-/

namespace EmpiricalProcess
namespace HighDimFacetBootstrap

open MeasureTheory ProbabilityTheory Real Set Filter HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimCLTConvex HighDimBootstrapConvex
  GaussianComparison GaussianComparisonMax
open scoped ENNReal NNReal Matrix Topology Nat

/-! ### The `ψ₁` condition and its moment consequences -/

section PsiOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}

/-- **The `ψ₁`–`L²` comparison of one-dimensional projections**: for every direction `u` and
every `C > 0` with `C ≥ c (E (uᵀZ)²)^{1/2}`,
`E e^{|uᵀZ|/C} ≤ 2` (and the exponential moment is finite). In Orlicz-norm language,
`‖uᵀZ‖_{ψ₁} ≤ c ‖uᵀZ‖_{L²}` for all `u`.

For a random vector `Z` with a log-concave law this holds with a universal constant `c`: the
one-dimensional marginals of a log-concave law are log-concave, and Borell's lemma
(C. Borell (1974), Convex measures on locally convex spaces, *Ark. Mat.* 12, 239–252,
Lemma 3.1; see V. D. Milman and G. Schechtman (1986), *Asymptotic Theory of
Finite-Dimensional Normed Spaces*, Lecture Notes in Math. 1200, Appendix III) gives
`‖Y‖_{ψ₁} ≤ c ‖Y‖_{L²}` for log-concave real `Y`; this is the step of the proof of [CCK17],
Corollary 3.1, p. 2335. It is proved for every log-concave law with `c = 20` in
`HighDimLogConcave.psiOneL2Bound_of_isLogConcaveMeasure`. -/
def PsiOneL2Bound (P : Measure Ω) (Z : Ω → Fin p → ℝ) (c : ℝ) : Prop :=
  ∀ (u : Fin p → ℝ) (C : ℝ), 0 < C → c * √(∫ ω, (u ⬝ᵥ Z ω) ^ 2 ∂P) ≤ C →
    Integrable (fun ω => rexp (|u ⬝ᵥ Z ω| / C)) P ∧ ∫ ω, rexp (|u ⬝ᵥ Z ω| / C) ∂P ≤ 2

/-- The moment level `12 max(1, K)³` produced by a `ψ₁` bound at scale `K` (the library's own
constant). -/
noncomputable def psiOneB (K : ℝ) : ℝ := 12 * max 1 K ^ 3

lemma one_le_max_one (K : ℝ) : 1 ≤ max 1 K := le_max_left _ _

lemma one_le_psiOneB (K : ℝ) : 1 ≤ psiOneB K := by
  have h := one_le_pow₀ (n := 3) (one_le_max_one K)
  unfold psiOneB; linarith

lemma max_one_le_psiOneB (K : ℝ) : max 1 K ≤ psiOneB K := by
  have h1 := one_le_max_one K
  have h3 : max 1 K ≤ max 1 K ^ 3 := by
    calc max 1 K = max 1 K ^ 1 := (pow_one _).symm
      _ ≤ max 1 K ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  unfold psiOneB; linarith

lemma pow_four_le_psiOneB_sq (K : ℝ) : 48 * max 1 K ^ 4 ≤ psiOneB K ^ 2 := by
  have h1 := one_le_max_one K
  have h : max 1 K ^ 4 ≤ max 1 K ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
  have e : psiOneB K ^ 2 = 144 * max 1 K ^ 6 := by unfold psiOneB; ring
  rw [e]; nlinarith [pow_nonneg (le_trans zero_le_one h1) 4]

/-- **Moments from a `ψ₁` bound.** If `E e^{|V|/K} ≤ 2` (`K > 0`), then with
`B = psiOneB K = 12 max(1, K)³`: `E e^{|V|/B} ≤ 2`, `E|V|³ ≤ B` and `E V⁴ ≤ B²`, and these
moments are finite. -/
lemma psiOne_moments {V : Ω → ℝ} (hV : Measurable V) {K : ℝ} (hK : 0 < K)
    (hi : Integrable (fun ω => rexp (|V ω| / K)) P) (h2 : ∫ ω, rexp (|V ω| / K) ∂P ≤ 2) :
    Integrable (fun ω => rexp (|V ω| / psiOneB K)) P ∧
      ∫ ω, rexp (|V ω| / psiOneB K) ∂P ≤ 2 ∧
      Integrable (fun ω => |V ω| ^ 3) P ∧ ∫ ω, |V ω| ^ 3 ∂P ≤ psiOneB K ∧
      Integrable (fun ω => V ω ^ 4) P ∧ ∫ ω, V ω ^ 4 ∂P ≤ psiOneB K ^ 2 := by
  have hKK : K ≤ max 1 K := le_max_right _ _
  have hKB : K ≤ psiOneB K := hKK.trans (max_one_le_psiOneB K)
  have hpt : ∀ ω, rexp (|V ω| / psiOneB K) ≤ rexp (|V ω| / K) := fun ω =>
    Real.exp_le_exp.2 (div_le_div_of_nonneg_left (abs_nonneg _) hK hKB)
  have hiB : Integrable (fun ω => rexp (|V ω| / psiOneB K)) P :=
    hi.mono' (by fun_prop) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  have h3i := integrable_abs_pow_of_exp hV hK hi 3
  have h4i' := integrable_abs_pow_of_exp hV hK hi 4
  have h4i : Integrable (fun ω => V ω ^ 4) P := by
    refine h4i'.congr (ae_of_all _ fun ω => ?_)
    show |V ω| ^ 4 = V ω ^ 4
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have hK3 : K ^ 3 ≤ max 1 K ^ 3 := pow_le_pow_left₀ hK.le hKK 3
  have hK4 : K ^ 4 ≤ max 1 K ^ 4 := pow_le_pow_left₀ hK.le hKK 4
  refine ⟨hiB, (integral_mono hiB hi hpt).trans h2, h3i, ?_, h4i, ?_⟩
  · have hle : ∫ ω, |V ω| ^ 3 ∂P ≤ ∫ ω, ((3 ! : ℕ) : ℝ) * K ^ 3 * rexp (|V ω| / K) ∂P :=
      integral_mono h3i (hi.const_mul _) fun ω => abs_pow_le_factorial_mul_exp hK _ 3
    rw [integral_const_mul] at hle
    have : ((3 ! : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [this] at hle
    unfold psiOneB
    nlinarith [pow_pos hK 3]
  · have hle : ∫ ω, V ω ^ 4 ∂P ≤ ∫ ω, ((4 ! : ℕ) : ℝ) * K ^ 4 * rexp (|V ω| / K) ∂P := by
      refine integral_mono h4i (hi.const_mul _) fun ω => ?_
      have := abs_pow_le_factorial_mul_exp hK (V ω) 4
      rwa [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul] at this
    rw [integral_const_mul] at hle
    have : ((4 ! : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [this] at hle
    have := pow_four_le_psiOneB_sq K
    nlinarith [pow_pos hK 4]

/-- The coordinates of `Z` are square integrable under `PsiOneL2Bound` (take `u = eⱼ` and
`C = max(1, c (E Zⱼ²)^{1/2})`). -/
lemma memLp_two_of_psiOneL2Bound {Z : Ω → Fin p → ℝ} (hZ : Measurable Z) {c : ℝ}
    (h : PsiOneL2Bound P Z c) (j : Fin p) : MemLp (fun ω => Z ω j) 2 P := by
  have hm : Measurable fun ω => Z ω j := (measurable_pi_apply j).comp hZ
  set C := max 1 (c * √(∫ ω, (Pi.single j (1 : ℝ) ⬝ᵥ Z ω) ^ 2 ∂P))
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hi := (h (Pi.single j 1) C hC (le_max_right _ _)).1
  simp only [single_dotProduct, one_mul] at hi
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simpa only [sq_abs] using integrable_abs_pow_of_exp hm hC hi 2

end PsiOne

/-! ### Corollary 3.1 of [CCK17] -/

section Cor31

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

lemma measurable_linData_coord (v : Matrix (Fin m) (Fin p) ℝ) (hX : ∀ i, Measurable (X i))
    (i : Fin n) (k : Fin m) : Measurable fun ω => linData v X i ω k :=
  (measurable_pi_apply k).comp ((measurable_mulVec v).comp (hX i))

/-- **[CCK17], Proposition 3.1, (10), with (M.2') and (E.1') replaced by a `ψ₁` bound on the
facets** (the form in which the proof of Corollary 3.1, p. 2335, uses Proposition 3.1). In the
setting of `HighDimCLTConvex.simpleConvex_sub_le_of_expMoment`, if `E e^{|vₖᵀXᵢ|/K} ≤ 2` for all `i`
and all facets `k` (`K > 0`), then (M.2') with `k = 1` and (E.1') hold with
`Bₙ = psiOneB K = 12 max(1, K)³` (`psiOne_moments`), and
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(a, b, d) (psiOneB(K)² log⁷(pn)/n)^{1/6}`. -/
theorem simpleConvex_sub_le_psiOne {a d : ℝ} (ha : 0 ≤ a) (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {K : ℝ} (hK : 0 < K)
    (hψi : ∀ i k, Integrable (fun ω => rexp (|linData v X i ω k| / K)) P)
    (hψ : ∀ i k, ∫ ω, rexp (|linData v X i ω k| / K) ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ}
    (hlow : polySet v c ⊆ A) (hup : A ⊆ polySet v (fun k => c k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexConstExp a b d
        * (psiOneB K ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have hn := pos_of_le_secondMoment_linData v hm0 hb hM1
  have hmom := fun i k => psiOne_moments (measurable_linData_coord v hX i k) hK (hψi i k)
    (hψ i k)
  exact simpleConvex_sub_le_of_expMoment ha v hm0 hmd hp hX hY hW hind hG hlawW hX2 hX1 hY1 hYY hb
      hM1
    (one_le_psiOneB K) (fun k => inv_mul_sum_le_of_forall_le hn fun i => (hmom i k).2.2.2.1)
    (fun i k => (hmom i k).1) (fun i k => (hmom i k).2.1) hlow hup

/-- The `ψ₁` scale on unit facets under `PsiOneL2Bound` and the upper eigenvalue bound `k₂`:
`K = max(1, |c| √k₂)`. -/
noncomputable def logConcaveScale (c k₂ : ℝ) : ℝ := max 1 (|c| * √k₂)

lemma logConcaveScale_pos (c k₂ : ℝ) : 0 < logConcaveScale c k₂ :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- On a unit direction `u` with `E (uᵀZ)² ≤ k₂`, `PsiOneL2Bound` gives the `ψ₁` bound at the
scale `logConcaveScale c k₂`. -/
lemma psiOne_of_psiOneL2Bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Fin p → ℝ} {c k₂ : ℝ} (h : PsiOneL2Bound P Z c) (u : Fin p → ℝ)
    (hu : ∫ ω, (u ⬝ᵥ Z ω) ^ 2 ∂P ≤ k₂) :
    Integrable (fun ω => rexp (|u ⬝ᵥ Z ω| / logConcaveScale c k₂)) P ∧
      ∫ ω, rexp (|u ⬝ᵥ Z ω| / logConcaveScale c k₂) ∂P ≤ 2 := by
  refine h u _ (logConcaveScale_pos c k₂) ?_
  have hs : √(∫ ω, (u ⬝ᵥ Z ω) ^ 2 ∂P) ≤ √k₂ := Real.sqrt_le_sqrt hu
  calc c * √(∫ ω, (u ⬝ᵥ Z ω) ^ 2 ∂P) ≤ |c| * √(∫ ω, (u ⬝ᵥ Z ω) ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (Real.sqrt_nonneg _)
    _ ≤ |c| * √k₂ := mul_le_mul_of_nonneg_left hs (abs_nonneg c)
    _ ≤ _ := le_max_right _ _

/-- The constant of [CCK17], Corollary 3.1 (the library's own; depends only on `a`, `d`, `k₁`,
`k₂` and the constant `c` of `PsiOneL2Bound`, which is universal for log-concave laws: `c = 20`,
`HighDimLogConcave.psiOneL2Bound_of_isLogConcaveMeasure`). -/
noncomputable def logConcaveConstExp (a d k₁ k₂ c : ℝ) : ℝ :=
  simpleConvexConstExp a k₁ d * (psiOneB (logConcaveScale c k₂) ^ 2) ^ (1 / 6 : ℝ)

lemma le_inv_mul_sum {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {R : ℝ} (h : ∀ i, R ≤ f i) :
    R ≤ (n : ℝ)⁻¹ * ∑ i, f i := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [le_inv_mul_iff₀ hn']
  calc (n : ℝ) * R = ∑ _i : Fin n, R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i, f i := Finset.sum_le_sum fun i _ => h i

/-- **[CCK17], Corollary 3.1, p. 2316 (simple convex sets, log-concave distributions).** Let
`X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` be as in `HighDimCLTConvex.simpleConvex_sub_le_of_expMoment`
(`Xᵢ` centered, `Yᵢ` centered Gaussian with the covariance of `Xᵢ`, `Wᵢ =ᵈ Yᵢ`, all `3n`
vectors independent), `n ≥ 1`, `log p ≥ 1`. Assume:

* `PsiOneL2Bound P (Xᵢ) c` for every `i` — for log-concave `Xᵢ` this is Borell's lemma, proved
  with `c = 20` (`HighDimLogConcave.psiOneL2Bound_of_isLogConcaveMeasure`);
* the eigenvalues of `E XᵢXᵢᵀ` lie in `[k₁, k₂]`, `k₁ > 0`, in the form
  `k₁ ‖u‖² ≤ E (uᵀXᵢ)² ≤ k₂ ‖u‖²` for all `u` and `i`.

Then for every `A` satisfying condition (C) with a polytope `{v w ≤ c'}` whose `1 ≤ m ≤ (pn)^d`
facet normals are unit vectors (`{v w ≤ c'} ⊆ A ⊆ {v w ≤ c' + a/n}`),
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C (log⁷(pn)/n)^{1/6} = C n^{-1/6} log^{7/6}(pn)`, with
`C = logConcaveConstExp a d k₁ k₂ c`. Square integrability of `Xᵢ` is derived. -/
theorem simpleConvex_sub_le_logConcave {a d : ℝ} (ha : 0 ≤ a) (v : Matrix (Fin m) (Fin p) ℝ)
    (hv : ∀ k, ∑ j, v k j ^ 2 = 1)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hn : 0 < n) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {c k₁ k₂ : ℝ} (hBorell : ∀ i, PsiOneL2Bound P (X i) c) (hk₁ : 0 < k₁)
    (hlow₁ : ∀ i (u : Fin p → ℝ), k₁ * ∑ j, u j ^ 2 ≤ ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    (hup₂ : ∀ i (u : Fin p → ℝ), ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P ≤ k₂ * ∑ j, u j ^ 2)
    {A : Set (Fin p → ℝ)} {c' : Fin m → ℝ}
    (hlow : polySet v c' ⊆ A) (hup : A ⊆ polySet v (fun k => c' k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ logConcaveConstExp a d k₁ k₂ c * (Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P := fun i j =>
    memLp_two_of_psiOneL2Bound (hX i) (hBorell i) j
  have hlin : ∀ i ω k, linData v X i ω k = v k ⬝ᵥ X i ω := fun _ _ _ => rfl
  have hM1 : ∀ k, k₁ ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P := fun k =>
    le_inv_mul_sum hn fun i => by
      have := hlow₁ i (v k)
      rw [hv k, mul_one] at this
      simpa only [hlin] using this
  have hψ := fun i k => psiOne_of_psiOneL2Bound (hBorell i) (v k)
    (k₂ := k₂) (by have := hup₂ i (v k); rwa [hv k, mul_one] at this)
  have h := simpleConvex_sub_le_psiOne ha v hm0 hmd hp hX hY hW hind hG hlawW hX2 hX1 hY1 hYY
    hk₁ hM1 (logConcaveScale_pos c k₂) (fun i k => by simpa only [hlin] using (hψ i k).1)
    (fun i k => by simpa only [hlin] using (hψ i k).2) hlow hup
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp1 : (1 : ℝ) ≤ p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · simp [h0] at hp; linarith
    · exact_mod_cast h0
  have hL : 0 ≤ Real.log (p * n) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith)
  rw [mul_div_assoc, Real.mul_rpow (sq_nonneg _) (by positivity)] at h
  unfold logConcaveConstExp
  linarith [h]

end Cor31

/-! ### Corollary 4.1 of [CCK17]: deterministic bookkeeping -/

section Cor41Bookkeeping

variable {n p M : ℕ}

/-- `n⁻¹ ∑ᵢ ∑ⱼ ∑ⱼ' V_{rj} V_{r'j'} fᵢⱼⱼ' = (V F Vᵀ)_{rr'}` with `F_{jj'} = n⁻¹ ∑ᵢ fᵢⱼⱼ'`. -/
lemma quadForm_avg (V : Matrix (Fin M) (Fin p) ℝ) (f : Fin n → Fin p → Fin p → ℝ)
    (r r' : Fin M) :
    (n : ℝ)⁻¹ * ∑ i, ∑ j, ∑ j', V r j * V r' j' * f i j j'
      = (V * Matrix.of (fun j j' => (n : ℝ)⁻¹ * ∑ i, f i j j') * V.transpose) r r' := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The centered data of `Vxᵢ` are `V(xᵢ − x̄)`. -/
lemma centeredData_mulVec (V : Matrix (Fin M) (Fin p) ℝ) (x : Fin n → Fin p → ℝ) (i : Fin n)
    (r : Fin M) :
    centeredData (fun i => V *ᵥ x i) i r = ∑ j, V r j * centeredData x i j := by
  simp only [centeredData, dataMean, mulVec_apply_eq, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **The empirical covariance of `Vxᵢ` is `V Σ̂ Vᵀ`.** -/
lemma empCov_mulVec (V : Matrix (Fin M) (Fin p) ℝ) (x : Fin n → Fin p → ℝ) (r r' : Fin M) :
    empCov (fun i => V *ᵥ x i) r r' = (V * Matrix.of (empCov x) * V.transpose) r r' := by
  have e : empCov (fun i => V *ᵥ x i) r r' = (n : ℝ)⁻¹ * ∑ i, ∑ j, ∑ j',
      V r j * V r' j' * (centeredData x i j * centeredData x i j') := by
    unfold empCov
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [centeredData_mulVec, centeredData_mulVec, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  rw [e, quadForm_avg]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The second-moment matrix of `VXᵢ` is `V Σ Vᵀ`** (square-integrable coordinates). -/
lemma popCov_linData (V : Matrix (Fin M) (Fin p) ℝ) {X : Fin n → Ω → Fin p → ℝ}
    (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P) (r r' : Fin M) :
    popCov P (linData V X) r r' = (V * Matrix.of (popCov P X) * V.transpose) r r' := by
  have e : popCov P (linData V X) r r' = (n : ℝ)⁻¹ * ∑ i, ∑ j, ∑ j',
      V r j * V r' j' * ∫ ω, X i ω j * X i ω j' ∂P := by
    unfold popCov
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_mulVec_mul (Z := X i) V (hX2 i) r r'
  rw [e, quadForm_avg]
  rfl

/-- Rows of a submatrix: `(V_σ D V_σᵀ)ₖₗ = (V D Vᵀ)_{σ(k)σ(l)}`. -/
lemma submatrix_mul_mul_transpose_apply {m : ℕ} (V : Matrix (Fin M) (Fin p) ℝ)
    (σ : Fin m → Fin M) (D : Matrix (Fin p) (Fin p) ℝ) (k l : Fin m) :
    (V.submatrix σ id * D * (V.submatrix σ id).transpose) k l
      = (V * D * V.transpose) (σ k) (σ l) := rfl

/-- The explicit (E.1) level is nondecreasing in the dimension (`1 ≤ M ≤ N`, `B > 0`,
`0 < α ≤ 1`). -/
lemma covDevLevelExp_mono {N : ℕ} (hn : 0 < n) (hM : 0 < M) (hMN : M ≤ N) {B α : ℝ}
    (hB : 0 < B) (hα : 0 < α) (hα1 : α ≤ 1) :
    covDevLevelExp n M B α ≤ covDevLevelExp n N B α := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hL : 0 ≤ Real.log (2 * M * n) := Real.log_nonneg (by nlinarith)
  have hLL : Real.log (2 * M * n) ≤ Real.log (2 * N * n) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hℓ₁ : 0 ≤ Real.log (8 * M ^ 2 / α) := Real.log_nonneg (by
    rw [le_div_iff₀ hα]; nlinarith)
  have hℓ₁' : Real.log (8 * M ^ 2 / α) ≤ Real.log (8 * N ^ 2 / α) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hℓ₂ : 0 ≤ Real.log (8 * M / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; nlinarith)
  have hℓ₂' : Real.log (8 * M / α) ≤ Real.log (8 * N / α) :=
    Real.log_le_log (by positivity) (by gcongr)
  have h4 : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  have hN2 : 0 ≤ 2 * (2 * B * Real.log (2 * N * n)) :=
    mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hL.trans hLL))
  unfold covDevLevelExp bernsteinLevel
  gcongr

/-- With `log p ≥ 1`, `n ≥ 1`, `d ≥ 0` and `M ≤ (pn)^d`: `log(pn) ≤ log((M + p) n)` and
`log((M + p) n) ≤ (d + 3) log(pn)`. -/
lemma log_add_dim_le {d : ℝ} (hp : 1 ≤ Real.log p) (hn : 0 < n) (hd : 0 ≤ d)
    (hMd : (M : ℝ) ≤ ((p : ℝ) * n) ^ d) :
    Real.log ((p : ℝ) * n) ≤ Real.log (((M + p : ℕ) : ℝ) * n) ∧
      Real.log (((M + p : ℕ) : ℝ) * n) ≤ (d + 3) * Real.log ((p : ℝ) * n) := by
  have hp0 : (0 : ℝ) < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact_mod_cast h
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 0 < p by exact_mod_cast hp0)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpn : 0 < (p : ℝ) * n := by positivity
  set L := Real.log ((p : ℝ) * n)
  have hLp : Real.log p ≤ L := Real.log_le_log hp0 (by nlinarith)
  have hL1 : 1 ≤ L := hp.trans hLp
  have hLn : Real.log n ≤ L := by
    have e : L = Real.log p + Real.log n := Real.log_mul hp0.ne' hn0.ne'
    linarith [Real.log_nonneg hp1]
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hMp0 : (0 : ℝ) < ((M + p : ℕ) : ℝ) := by push_cast; positivity
  have hMp : Real.log ((M + p : ℕ) : ℝ) ≤ (d + 2) * L := by
    push_cast
    rcases le_total (M : ℝ) p with h | h
    · calc Real.log ((M : ℝ) + p) ≤ Real.log (2 * p) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp0.ne'
        _ ≤ (d + 2) * L := by nlinarith
    · have hM0 : (0 : ℝ) < M := lt_of_lt_of_le hp0 h
      have hlm : Real.log M ≤ d * L := by
        rw [← Real.log_rpow hpn]
        exact Real.log_le_log hM0 hMd
      calc Real.log ((M : ℝ) + p) ≤ Real.log (2 * M) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM0.ne'
        _ ≤ (d + 2) * L := by nlinarith
  refine ⟨Real.log_le_log hpn (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) M]),
    ?_⟩
  rw [Real.log_mul hMp0.ne' hn0.ne']
  nlinarith

/-- `D_n^{(1)}(α)` in dimension `N` against dimension `p`: if `0 ≤ log(Nn) ≤ K log(pn)`, then
`D^{(1)}_{n,N}(α) ≤ (K⁵)^{1/6} D^{(1)}_{n,p}(α)`. -/
lemma bootRateExp_le_of_log_le {N : ℕ} (hn : 0 < n) {K Bn α : ℝ} (hK : 0 ≤ K)
    (h0 : 0 ≤ Real.log ((N : ℝ) * n))
    (hle : Real.log ((N : ℝ) * n) ≤ K * Real.log ((p : ℝ) * n))
    (hp0 : 0 ≤ Real.log ((p : ℝ) * n)) :
    bootRateExp n N Bn α ≤ (K ^ 5) ^ (1 / 6 : ℝ) * bootRateExp n p Bn α := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := rate_pow_le 5 (B := Bn * Real.log (1 / α)) h0 hp0 hK hle hn0
    (by norm_num : (0 : ℝ) ≤ 1 / 6)
  unfold bootRateExp
  have e : ∀ x : ℝ, Bn ^ 2 * x ^ 5 * Real.log (1 / α) ^ 2 / n
      = (Bn * Real.log (1 / α)) ^ 2 * x ^ 5 / n := fun x => by ring
  rw [e, e]
  exact h

/-- The constant of [CCK17], Corollary 4.1, in `ψ₁` form (the library's own; depends only on
`a`, `b`, `d`). -/
noncomputable def facetBootConst (a b d : ℝ) : ℝ :=
  max (((d + 3) ^ 5) ^ (1 / 6 : ℝ))
    ((stepC₂ / 2 + stepC₁ + 2) * (43200 * (d + 3) ^ 2 / b) ^ (1 / 3 : ℝ)
        * ((d + 3) ^ 5) ^ (1 / 6 : ℝ)
      + a / √b * (√(2 * (d + 2)) + 2))

lemma one_le_log_inv_of_lt {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    1 ≤ Real.log (1 / α) := by
  rw [one_div, Real.log_inv]
  have := (Real.log_lt_log_iff hα (Real.exp_pos _)).2 hαe
  rw [Real.log_exp] at this
  linarith

/-- **The rate on the covariance event, for facets taken from a fixed matrix.** Let
`M ≤ (pn)^d`, `1 ≤ m ≤ (pn)^d`, `0 ≤ Δ ≤ Δₙ^{E1}` in dimension `M + p`, and assume (40) in
dimension `M + p`. Then the bound of `multStat_polySet_sub_le_of_cov_pad` at `ε = a/n` is at
most `facetBootConst a b d · D_n^{(1)}(α)`. -/
lemma compRate_facets_le (hn : 0 < n) (hp : 1 ≤ Real.log p) {m : ℕ} (hm0 : 0 < m) {d : ℝ}
    (hMd : (M : ℝ) ≤ ((p : ℝ) * n) ^ d) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d)
    {Bt α : ℝ} (hBt : 1 ≤ Bt) (hα : 0 < α) (hαe : α < rexp (-1)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ covDevLevelExp n (M + p) Bt α)
    (h40 : Bt ^ 2 * Real.log (((M + p : ℕ) : ℝ) * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n) :
    compRate b Δ (Real.log (2 * ((m + 3 : ℕ) : ℝ)))
        + a / n / √b * (√(2 * Real.log ((m + 3 : ℕ) : ℝ)) + 2)
      ≤ facetBootConst a b d * bootRateExp n p Bt α := by
  have := ne_zero_of_one_le_log hp
  have hd := nonneg_of_le_rpow hp hn hm0 hmd
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hL : 1 ≤ Real.log ((p : ℝ) * n) :=
    hp.trans (Real.log_le_log (by linarith) (by nlinarith))
  have hb' := one_le_log_inv_of_lt hα hαe
  obtain ⟨-, hl2⟩ := log_pad_le hp hn hm0 hmd
  obtain ⟨hLN1, hLN2⟩ := log_add_dim_le (M := M) hp hn hd hMd
  have : NeZero (M + p) := ⟨by have := NeZero.ne p; omega⟩
  have hpN : 1 ≤ Real.log ((M + p : ℕ) : ℝ) :=
    hp.trans (Real.log_le_log (by linarith)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) M]))
  have hM3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  have hl2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hℓe : Real.log (2 * ((m + 3 : ℕ) : ℝ)) = Real.log 2 + Real.log ((m + 3 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) hM3.ne'
  have hℓ1 : 1 ≤ Real.log (2 * ((m + 3 : ℕ) : ℝ)) := by
    rw [hℓe]; linarith [one_le_log_pad m, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hℓK : Real.log (2 * ((m + 3 : ℕ) : ℝ))
      ≤ (d + 3) * Real.log (((M + p : ℕ) : ℝ) * n) := by
    rw [hℓe]; nlinarith
  have hR : Real.log (((M + p : ℕ) : ℝ) * n) ^ 2 * Δ ≤ 3600 * bootRateExp n (M + p) Bt α ^ 3 :=
    (mul_le_mul_of_nonneg_left hΔ (sq_nonneg _)).trans
      (sq_log_mul_covDevLevelExp_le hn hBt hα hpN hb' h40)
  have t1 := compRate_le_of_sq_mul_le hb hℓ1 hℓK hΔ0 hR
  have hDN0 : 0 ≤ bootRateExp n (M + p) Bt α := Real.rpow_nonneg (by
    have : 0 ≤ Real.log (((M + p : ℕ) : ℝ) * n) := by linarith
    positivity) _
  have hK0 : 0 ≤ 43200 * (d + 3) ^ 2 / b := by positivity
  have e : 12 * (d + 3) ^ 2 * (3600 * bootRateExp n (M + p) Bt α ^ 3) / b
      = 43200 * (d + 3) ^ 2 / b * bootRateExp n (M + p) Bt α ^ 3 := by ring
  rw [e, cube_root_mul_pow_three hK0 hDN0] at t1
  have hDN := bootRateExp_le_of_log_le (N := M + p) (Bn := Bt) (α := α) hn (by linarith)
    (by linarith) hLN2 (by linarith)
  have t2 := nazTerm_le_sqrt (b := b) ha (by linarith : (0 : ℝ) ≤ d + 2) hL hl2 hn0
  have t3 := sqrt_log_div_le_bootRateExp hn hBt hL hb'
  set D := bootRateExp n p Bt α
  set c₀ := stepC₂ / 2 + stepC₁ + 2
  have hc₀ : 0 ≤ c₀ := compRateConst_nonneg
  have hN : 0 ≤ a / √b * (√(2 * (d + 2)) + 2) := by positivity
  have hcK : 0 ≤ c₀ * (43200 * (d + 3) ^ 2 / b) ^ (1 / 3 : ℝ) :=
    mul_nonneg hc₀ (Real.rpow_nonneg hK0 _)
  have hD0 : 0 ≤ D := Real.rpow_nonneg (by
    have : 0 ≤ Real.log ((p : ℝ) * n) := by linarith
    positivity) _
  calc _ ≤ c₀ * ((43200 * (d + 3) ^ 2 / b) ^ (1 / 3 : ℝ) * bootRateExp n (M + p) Bt α)
          + a / √b * (√(2 * (d + 2)) + 2) * (√(Real.log ((p : ℝ) * n)) / n) :=
        add_le_add t1 t2
    _ ≤ c₀ * (43200 * (d + 3) ^ 2 / b) ^ (1 / 3 : ℝ) * ((((d + 3) ^ 5) ^ (1 / 6 : ℝ)) * D)
          + a / √b * (√(2 * (d + 2)) + 2) * D := by
        rw [← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hDN hcK) (mul_le_mul_of_nonneg_left t3 hN)
    _ = (c₀ * (43200 * (d + 3) ^ 2 / b) ^ (1 / 3 : ℝ) * ((d + 3) ^ 5) ^ (1 / 6 : ℝ)
          + a / √b * (√(2 * (d + 2)) + 2)) * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hD0

/-- If (40) fails in dimension `M + p`, then `1 ≤ facetBootConst a b d · D_n^{(1)}(α)`. -/
lemma one_le_facetBootConst_mul_of_not (hn : 0 < n) (hp : 1 ≤ Real.log p) {d : ℝ} (hd : 0 ≤ d)
    (hMd : (M : ℝ) ≤ ((p : ℝ) * n) ^ d) {Bt α a b : ℝ}
    (h40 : ¬ Bt ^ 2 * Real.log (((M + p : ℕ) : ℝ) * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n) :
    1 ≤ facetBootConst a b d * bootRateExp n p Bt α := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hLN1, hLN2⟩ := log_add_dim_le (M := M) hp hn hd hMd
  have hp1 : (1 : ℝ) ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact_mod_cast h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ Real.log ((p : ℝ) * n) :=
    hp.trans (Real.log_le_log (by linarith) (by nlinarith))
  have hDN : 1 ≤ bootRateExp n (M + p) Bt α := by
    unfold bootRateExp
    refine Real.one_le_rpow ?_ (by norm_num)
    rw [le_div_iff₀ hn0]; linarith [not_le.1 h40]
  have h := bootRateExp_le_of_log_le (N := M + p) (Bn := Bt) (α := α) hn (by linarith)
    (by linarith) hLN2 (by linarith)
  have hD0 : 0 ≤ bootRateExp n p Bt α := Real.rpow_nonneg (by
    have : 0 ≤ Real.log ((p : ℝ) * n) := by linarith
    positivity) _
  calc (1 : ℝ) ≤ ((d + 3) ^ 5) ^ (1 / 6 : ℝ) * bootRateExp n p Bt α := hDN.trans h
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hD0

end Cor41Bookkeeping

/-! ### Corollary 4.1 of [CCK17] -/

section Cor41

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK17], Corollary 4.1, `ψ₁` form (multiplier bootstrap for simple convex sets whose facet
normals come from one matrix with at most `(pn)^d` rows).** Let `X₁, …, Xₙ` be independent
centered random vectors in `ℝᵖ` with square-integrable coordinates, `log p ≥ 1`, and `B` any
matrix with `BBᵀ = Σ = n⁻¹ ∑ᵢ E XᵢXᵢᵀ`. Let `V ∈ ℝ^{M×p}` with `M ≤ (pn)^d` collect the facet
normals of the class (its rows play the role of [CCK17]'s `⋃_{A ∈ 𝒜} V(Aᵐ(A))`), and assume
the `ψ₁` bound `E e^{|V_rᵀXᵢ|/K} ≤ 2` for all `i` and rows `r` (`K > 0`). For `α ∈ (0, e⁻¹)`
there is a measurable event `G` with `P(G) ≥ 1 − α` on which, simultaneously for all `a ≥ 0`,
`b > 0`, all choices of rows `σ : Fin m → Fin M` with `1 ≤ m ≤ (pn)^d` satisfying (M.1')
`n⁻¹ ∑ᵢ E (V_{σ(k)}ᵀXᵢ)² ≥ b`, and all `A` with `{V_σ w ≤ c} ⊆ A ⊆ {V_σ w ≤ c + a/n}`,
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C(a, b, d) D_n^{(1)}(α)` with `Bₙ = psiOneB K` and
`C = facetBootConst a b d`. No sparsity (condition (S)) is assumed.

The proof is that of [CCK17], p. 2345: Theorem 4.1 (here `multStat_polySet_sub_le_of_cov_pad`)
with the covariance error of the `M`-dimensional data `VXᵢ`, whose deviation is controlled as in
the proof of Proposition 4.1, case (E.1) (here `one_sub_le_measureReal_empCov_dev_of_expMoment`
applied to `VXᵢ`, with (E.1) and (M.2) for `VXᵢ` from the `ψ₁` bound, `psiOne_moments`). The level
in dimension `M` is compared with the level in dimension `M + p ≥ p` (`covDevLevelExp_mono`), which
keeps `log(pn)` as the leading logarithm when `M < p`. -/
theorem multiplierBootstrap_facets_psiOne (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {M : ℕ} (V : Matrix (Fin M) (Fin p) ℝ) {d : ℝ} (hMd : (M : ℝ) ≤ ((p : ℝ) * n) ^ d)
    {K : ℝ} (hK : 0 < K)
    (hψi : ∀ i r, Integrable (fun ω => rexp (|linData V X i ω r| / K)) P)
    (hψ : ∀ i r, ∫ ω, rexp (|linData V X i ω r| / K) ∂P ≤ 2)
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (a b : ℝ) (m : ℕ)
      (σ : Fin m → Fin M), 0 ≤ a → 0 < b → 0 < m → (m : ℝ) ≤ ((p : ℝ) * n) ^ d →
      (∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', linData V X i ω' (σ k) ^ 2 ∂P) →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin m → ℝ),
      polySet (V.submatrix σ id) c ⊆ A →
      A ⊆ polySet (V.submatrix σ id) (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ facetBootConst a b d * bootRateExp n p (psiOneB K) α := by
  have := ne_zero_of_one_le_log hp
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hPu : 1 - α ≤ P.real univ := by rw [probReal_univ]; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨univ, MeasurableSet.univ, hPu, fun ω _ a b m σ _ hb hm0 _ hM1 _ _ _ _ => ?_⟩
    exact (not_forall_le_secondMoment_linData_of_zero (P := P) (X := X) (V.submatrix σ id) hm0 hb
        hM1).elim
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · exact ⟨univ, MeasurableSet.univ, hPu, fun ω _ a b m σ _ _ hm0 => (σ ⟨0, hm0⟩).elim0⟩
  have : NeZero M := ⟨hM0.ne'⟩
  have hBt := one_le_psiOneB K
  have hmom := fun i r =>
    psiOne_moments (measurable_linData_coord V hX i r) hK (hψi i r) (hψ i r)
  have hd : 0 ≤ d := nonneg_of_le_rpow hp hn hM0 hMd
  by_cases h40 : psiOneB K ^ 2 * Real.log (((M + p : ℕ) : ℝ) * n) ^ 5 * Real.log (1 / α) ^ 2
      ≤ n
  · have hXt : ∀ i, Measurable (linData V X i) := fun i => (measurable_mulVec V).comp (hX i)
    have hindt : iIndepFun (linData V X) P :=
      hind.comp (fun _ x => V *ᵥ x) (fun _ => measurable_mulVec V)
    have h0t : ∀ i r, ∫ ω, linData V X i ω r ∂P = 0 := fun i r => by
      simp only [linData]
      rw [integral_mulVec_apply V (fun j => (hX2 i j).integrable one_le_two)]
      simp [h0]
    have hM22 : ∀ r, (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData V X i ω r ^ 4 ∂P ≤ psiOneB K ^ 2 :=
      fun r => inv_mul_sum_le_of_forall_le hn fun i => (hmom i r).2.2.2.2.2
    refine ⟨_, measurableSet_empCov_dev_le (P := P) hXt (covDevLevelExp n M (psiOneB K) α),
      one_sub_le_measureReal_empCov_dev_of_expMoment hn hXt hindt h0t (by linarith)
        (fun i r => (hmom i r).1) (fun i r => (hmom i r).2.1) hM22 hα hα1,
      fun ω hω a b m σ ha hb hm0 hmd hM1 A c hlow hup => ?_⟩
    have hvar : ∀ k, b ≤ ∑ l, (V.submatrix σ id * B) k l ^ 2 := fun k =>
      (hM1 k).trans_eq (sum_mul_sq_eq_linData B hB hX2 (V.submatrix σ id) k).symm
    have hBB : B * B.transpose = Matrix.of (popCov P X) := by ext j k; exact hB j k
    have hcov : ∀ k l, |(V.submatrix σ id * (Matrix.of (empCov (fun i => X i ω))
        - B * B.transpose) * (V.submatrix σ id).transpose) k l|
          ≤ covDevLevelExp n M (psiOneB K) α := fun k l => by
      rw [submatrix_mul_mul_transpose_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
        hBB, ← empCov_mulVec, ← popCov_linData V hX2]
      exact hω (σ k) (σ l)
    have h := multStat_polySet_sub_le_of_cov_pad (fun i => X i ω) B (V.submatrix σ id) hm0 hb
      hvar hcov (ε := a / n) (by positivity) hlow hup
    have hΔ0 : 0 ≤ covDevLevelExp n M (psiOneB K) α :=
      (abs_nonneg _).trans (hω ⟨0, hM0⟩ ⟨0, hM0⟩)
    exact h.trans (compRate_facets_le hn hp hm0 hMd hmd hBt hα hαe ha hb hΔ0
      (covDevLevelExp_mono hn hM0 (by omega) (by linarith) hα hα1) h40)
  · refine ⟨univ, MeasurableSet.univ, hPu, fun ω _ a b m σ _ _ _ _ _ A c _ _ => ?_⟩
    calc _ ≤ 1 := abs_measureReal_sub_measureReal_le_one _ _ _ _
      _ ≤ _ := one_le_facetBootConst_mul_of_not hn hp hd hMd h40

/-- The constant of [CCK17], Corollary 4.1 (the library's own; depends only on `a`, `d`, `k₁`,
`k₂` and the constant `c` of `PsiOneL2Bound`, universal for log-concave laws: `c = 20`,
`HighDimLogConcave.psiOneL2Bound_of_isLogConcaveMeasure`). -/
noncomputable def logConcaveFacetBootConst (a d k₁ k₂ c : ℝ) : ℝ :=
  facetBootConst a k₁ d * (psiOneB (logConcaveScale c k₂) ^ 2) ^ (1 / 6 : ℝ)

/-- `D_n^{(1)}(α) = (Bₙ²)^{1/6} (log⁵(pn) log²(1/α)/n)^{1/6}`. -/
lemma bootRateExp_eq_mul {Bn α : ℝ} (hn : 0 < n) (hp : 1 ≤ Real.log p) :
    bootRateExp n p Bn α = (Bn ^ 2) ^ (1 / 6 : ℝ)
      * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 / n) ^ (1 / 6 : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp1 : (1 : ℝ) ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact_mod_cast h
  have hL : 0 ≤ Real.log (p * n) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith)
  unfold bootRateExp
  rw [← Real.mul_rpow (sq_nonneg _) (by positivity)]
  congr 1
  ring

/-- **[CCK17], Corollary 4.1, p. 2320 (multiplier bootstrap for simple convex sets with
log-concave distributions).** Let `X₁, …, Xₙ` (`n ≥ 1`) be independent centered random vectors in
`ℝᵖ` (`log p ≥ 1`), `B` any matrix with `BBᵀ = Σ`, and assume:

* `PsiOneL2Bound P (Xᵢ) c` for every `i` — for log-concave `Xᵢ` this is Borell's lemma, proved
  with `c = 20` (`HighDimLogConcave.psiOneL2Bound_of_isLogConcaveMeasure`);
* `k₁ ‖u‖² ≤ E (uᵀXᵢ)² ≤ k₂ ‖u‖²` for all `u` and `i` (eigenvalues of `E XᵢXᵢᵀ` in
  `[k₁, k₂]`, `k₁ > 0`);
* the facet normals of the class are the unit rows of `V ∈ ℝ^{M×p}`, `M ≤ (pn)^d` ([CCK17]:
  the cardinality of `⋃_{A ∈ 𝒜} V(Aᵐ(A))` is at most `(pn)^d`).

Then for `α ∈ (0, e⁻¹)` there is a measurable event `G` with `P(G) ≥ 1 − α` on which, for all
`a ≥ 0`, all `σ : Fin m → Fin M` with `1 ≤ m ≤ (pn)^d` and all `A` with
`{V_σ w ≤ c'} ⊆ A ⊆ {V_σ w ≤ c' + a/n}`,
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C (log⁵(pn) log²(1/α)/n)^{1/6}
  = C n^{-1/6} log^{5/6}(pn) log^{1/3}(1/α)`, `C = logConcaveFacetBootConst a d k₁ k₂ c`.
Square integrability of `Xᵢ` and (M.1') with `b = k₁` are derived. -/
theorem multiplierBootstrap_logConcave (hp : 1 ≤ Real.log p) (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {c k₁ k₂ : ℝ} (hBorell : ∀ i, PsiOneL2Bound P (X i) c) (hk₁ : 0 < k₁)
    (hlow₁ : ∀ i (u : Fin p → ℝ), k₁ * ∑ j, u j ^ 2 ≤ ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    (hup₂ : ∀ i (u : Fin p → ℝ), ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P ≤ k₂ * ∑ j, u j ^ 2)
    {M : ℕ} (V : Matrix (Fin M) (Fin p) ℝ) (hV : ∀ r, ∑ j, V r j ^ 2 = 1) {d : ℝ}
    (hMd : (M : ℝ) ≤ ((p : ℝ) * n) ^ d) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (a : ℝ) (m : ℕ)
      (σ : Fin m → Fin M), 0 ≤ a → 0 < m → (m : ℝ) ≤ ((p : ℝ) * n) ^ d →
      ∀ (A : Set (Fin p → ℝ)) (c' : Fin m → ℝ),
      polySet (V.submatrix σ id) c' ⊆ A →
      A ⊆ polySet (V.submatrix σ id) (fun k => c' k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ logConcaveFacetBootConst a d k₁ k₂ c
          * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 / n) ^ (1 / 6 : ℝ) := by
  have hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P := fun i j =>
    memLp_two_of_psiOneL2Bound (hX i) (hBorell i) j
  have hlin : ∀ i ω r, linData V X i ω r = V r ⬝ᵥ X i ω := fun _ _ _ => rfl
  have hψ := fun i r => psiOne_of_psiOneL2Bound (hBorell i) (V r)
    (k₂ := k₂) (by have := hup₂ i (V r); rwa [hV r, mul_one] at this)
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_facets_psiOne hp hX hind h0 hX2 B hB V hMd
    (logConcaveScale_pos c k₂) (fun i r => by simpa only [hlin] using (hψ i r).1)
    (fun i r => by simpa only [hlin] using (hψ i r).2) hα hαe
  refine ⟨G, hGm, hPG, fun ω hω a m σ ha hm0 hmd A c' hlow hup => ?_⟩
  have hM1 : ∀ k, k₁ ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', linData V X i ω' (σ k) ^ 2 ∂P := fun k =>
    le_inv_mul_sum hn fun i => by
      have := hlow₁ i (V (σ k))
      rw [hV (σ k), mul_one] at this
      simpa only [hlin] using this
  have h := hG ω hω a k₁ m σ ha hk₁ hm0 hmd hM1 A c' hlow hup
  rw [bootRateExp_eq_mul hn hp] at h
  unfold logConcaveFacetBootConst
  linarith [h]

end Cor41

/-! ### Rademacher designs -/

section Rademacher

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {X : Fin n → Ω → Fin p → ℝ}

/-- `(∑ⱼ |uⱼ|) ≤ √p (∑ⱼ uⱼ²)^{1/2}` (Cauchy–Schwarz). -/
lemma sum_abs_le_sqrt_mul (u : Fin p → ℝ) : ∑ j, |u j| ≤ √p * √(∑ j, u j ^ 2) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |u j|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith

/-- **Facts about a Rademacher design**: if each `Xᵢ` has the law of a vector of independent
Rademacher signs (`MeasurePreserving` onto `Measure.pi rademacherReal`), then `‖Xᵢ‖ ≤ 1` a.s.,
`E Xᵢⱼ = 0`, `E XᵢⱼXᵢₖ = 1{j = k}`, `E (uᵀXᵢ)² = ‖u‖²`, and `PsiOneL2Bound P (Xᵢ) (2√p)`
(from `|uᵀXᵢ| ≤ ‖u‖₁ ≤ √p ‖u‖`). -/
lemma rademacher_design_facts
    (mp : ∀ i, MeasurePreserving (X i) P (Measure.pi fun _ : Fin p => rademacherReal)) :
    (∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 1) ∧ (∀ i j, ∫ ω, X i ω j ∂P = 0) ∧
    (∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = if j = k then 1 else 0) ∧
    (∀ i j, MemLp (fun ω => X i ω j) 2 P) ∧
    (∀ i (u : Fin p → ℝ), ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P = ∑ j, u j ^ 2) ∧
    (∀ i, PsiOneL2Bound P (X i) (2 * √p)) := by
  have hX : ∀ i, Measurable (X i) := fun i => (mp i).measurable
  have hb : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 1 := fun i =>
    (mp i).quasiMeasurePreserving.ae (p := fun x => ‖x‖ ≤ 1) ae_norm_le_one_rademacher_pi
  have rmean : ∫ t, t ∂rademacherReal = 0 := by rw [integral_rademacherReal]; ring
  have rvar : ∫ t, t ^ 2 ∂rademacherReal = 1 := by rw [integral_rademacherReal]; ring
  have hmean : ∀ i j, ∫ ω, X i ω j ∂P = 0 := fun i j => by
    have := integral_map (μ := P) (mp i).measurable.aemeasurable
      (f := fun x : Fin p → ℝ => x j) (continuous_apply j).aestronglyMeasurable
    rw [(mp i).map_eq, integral_coord_pi _ rmean] at this
    exact this.symm
  have hXX : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = if j = k then 1 else 0 := fun i j k => by
    have := integral_map (μ := P) (mp i).measurable.aemeasurable
      (f := fun x : Fin p → ℝ => x j * x k) (by fun_prop)
    rw [(mp i).map_eq, integral_coord_mul_pi _ rmean rvar] at this
    exact this.symm
  have hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P := fun i j => by
    refine MemLp.of_bound ((measurable_pi_apply j).comp (hX i)).aestronglyMeasurable 1 ?_
    filter_upwards [hb i] with ω hω
    exact (norm_le_pi_norm (X i ω) j).trans hω
  have hdot : ∀ i (u : Fin p → ℝ), ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P = ∑ j, u j ^ 2 := fun i u => by
    have e := integral_mulVec_mul (P := P) (Z := X i) (Matrix.of fun (_ : Fin 1) j => u j)
      (hX2 i) 0 0
    have h1 : ∀ ω, (u ⬝ᵥ X i ω) ^ 2 = ((Matrix.of fun (_ : Fin 1) j => u j) *ᵥ X i ω) 0
        * ((Matrix.of fun (_ : Fin 1) j => u j) *ᵥ X i ω) 0 := fun ω => by rw [sq]; rfl
    simp_rw [h1, e, hXX]
    simp [mul_ite, sq]
  refine ⟨hb, hmean, hXX, hX2, hdot, fun i u C hC hcC => ?_⟩
  rw [hdot] at hcC
  have hm : Measurable fun ω => u ⬝ᵥ X i ω := by
    have := hX i; simp only [dotProduct]; fun_prop
  have hs := sum_abs_le_sqrt_mul u
  have hbd : ∀ᵐ ω ∂P, ‖rexp (|u ⬝ᵥ X i ω| / C)‖ ≤ rexp (1 / 2) := by
    filter_upwards [hb i] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have h1 : |u ⬝ᵥ X i ω| ≤ ∑ j, |u j| := by
      calc |u ⬝ᵥ X i ω| = |∑ j, u j * X i ω j| := rfl
        _ ≤ ∑ j, |u j * X i ω j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |u j| := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            have h2 := (norm_le_pi_norm (X i ω) j).trans hω
            rw [Real.norm_eq_abs] at h2
            nlinarith [abs_nonneg (u j), abs_nonneg (X i ω j)]
    rw [div_le_iff₀ hC]
    nlinarith
  refine ⟨Integrable.of_bound (by fun_prop) _ hbd, ?_⟩
  have h := norm_integral_le_of_norm_le_const hbd
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans exp_half_le_two)

/-- **The moment hypotheses of the bootstrap results for a Rademacher design** (`n ≥ 1`):
`BBᵀ = Σ` with `B = I`, (E.1) with `Bₙ = 2`, (M.2) with `k = 2` and `Bₙ = 2`, and (M.1)
coordinatewise with `b = 1`. -/
lemma rademacher_design_moments (hn : 0 < n)
    (mp : ∀ i, MeasurePreserving (X i) P (Measure.pi fun _ : Fin p => rademacherReal)) :
    (∀ j k, ((1 : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ).transpose) j k
      = popCov P X j k) ∧
    (∀ i j, Integrable (fun ω => rexp (|X i ω j| / 2)) P) ∧
    (∀ i j, ∫ ω, rexp (|X i ω j| / 2) ∂P ≤ 2) ∧
    (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ 2 ^ 2) ∧
    (∀ k, (1 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω k ^ 2 ∂P) := by
  obtain ⟨hb, -, hXX, -, -, -⟩ := rademacher_design_facts mp
  have hX : ∀ i, Measurable (X i) := fun i => (mp i).measurable
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hbdj : ∀ i j, ∀ᵐ ω ∂P, ‖X i ω j ^ 4‖ ≤ 1 := fun i j => by
    filter_upwards [hb i] with ω hω
    have := (norm_le_pi_norm (X i ω) j).trans hω
    rw [Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) this
  have hbde : ∀ i j, ∀ᵐ ω ∂P, ‖rexp (|X i ω j| / 2)‖ ≤ rexp (1 / 2) := fun i j => by
    filter_upwards [hb i] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := (norm_le_pi_norm (X i ω) j).trans hω
    rw [Real.norm_eq_abs] at this
    linarith
  refine ⟨fun j k => ?_, fun i j => Integrable.of_bound (by have := hX i; fun_prop) _ (hbde i j),
    fun i j => ?_, fun j => ?_, fun k => ?_⟩
  · rw [popCov]
    simp only [hXX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply]
    split_ifs <;> field_simp
  · have h := norm_integral_le_of_norm_le_const (hbde i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans exp_half_le_two)
  · refine (inv_mul_sum_le_of_forall_le hn fun i => ?_)
    have h := norm_integral_le_of_norm_le_const (hbdj i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (by norm_num))
  · refine le_inv_mul_sum hn fun i => ?_
    rw [show (fun ω => X i ω k ^ 2) = fun ω => X i ω k * X i ω k from funext fun ω => sq _,
      hXX i k k]
    simp

lemma sum_one_apply_sq (k : Fin p) : ∑ j, (1 : Matrix (Fin p) (Fin p) ℝ) k j ^ 2 = 1 := by
  simp [Matrix.one_apply]

lemma radGaussCopy_measurePreserving_zero (n p : ℕ) (i : Fin n) :
    MeasurePreserving (radGaussCopyVec n p 0 i) (radGaussCopyMeasure n p)
      (Measure.pi fun _ : Fin p => rademacherReal) := by
  have := measurePreserving_radGaussCopyVec n p 0 i
  rwa [radGaussCopyLaw_zero] at this

end Rademacher

/-! ### Non-vacuity of Corollaries 3.1 and 4.1 -/

section Examples

/-- **Non-vacuity of `simpleConvex_sub_le_psiOne`.** Rademacher `Xᵢ` against standard Gaussian
`Yᵢ`, `Wᵢ` (all `3n` vectors independent), identity facets (`m = p`, `d = 1`), `b = 1`,
`K = 2`: for `n ≥ 1`, `log p ≥ 1`, `a ≥ 0` and every `A` with
`{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`. -/
theorem radGaussCopy_simpleConvex_psiOne (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexConstExp a 1 1 * (psiOneB 2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, -⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hX2, hE1i, hE1⟩ := radGaussCopy_extra n p
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [← linData_one (radGaussCopyVec n p 0)] at hM1 hE1i hE1
  exact simpleConvex_sub_le_psiOne ha 1 hp0 (radGaussCopy_le_rpow_one n p hn) hp hX hY hW hind
    hG hlawW hX2 hX1 hY1 hYY one_pos hM1 two_pos hE1i hE1 hlow hup

/-- **Non-vacuity of `simpleConvex_sub_le_logConcave`.** The design of
`radGaussCopy_simpleConvex_psiOne`: Rademacher vectors satisfy `PsiOneL2Bound` with
`c = 2√p` and have identity covariance (`k₁ = k₂ = 1`); the identity facets are unit vectors.
(Rademacher vectors are not log-concave; the example shows that the hypotheses are
consistent. Since `c = 2√p` grows with `p`, it does not exercise the dimension-free constant of
the log-concave case; `HighDimLogConcave.gaussTriple_simpleConvex_of_isLogConcave` does, with
Gaussian data and `c = 20`.) -/
theorem radGaussCopy_simpleConvex_logConcave (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ logConcaveConstExp a 1 1 1 (2 * √p) * (Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, -, -⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨-, -, -, -, hdot, hψ⟩ :=
    rademacher_design_facts (radGaussCopy_measurePreserving_zero n p)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  exact simpleConvex_sub_le_logConcave ha 1 sum_one_apply_sq hp0
    (radGaussCopy_le_rpow_one n p hn) hn hp hX hY hW hind hG hlawW hX1 hY1 hYY hψ one_pos
    (fun i u => by rw [hdot, one_mul]) (fun i u => by rw [hdot, one_mul]) hlow hup

/-- **Non-vacuity of `multiplierBootstrap_facets_psiOne`.** Rademacher data (`Σ = B = I`),
`V = I` (`M = p ≤ (pn)¹`, `d = 1`), `K = 2`, `σ = id`, `b = 1`: for `n ≥ 1`, `log p ≥ 1` and
`α ∈ (0, e⁻¹)`, on a measurable event of probability at least `1 − α`, for all `a ≥ 0` and
every `A` with `{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`. -/
theorem radGaussCopy_multiplierBootstrap_facets_psiOne (n p : ℕ) (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a : ℝ, 0 ≤ a → ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ facetBootConst a 1 1 * bootRateExp n p (psiOneB 2) α := by
  have := ne_zero_of_one_le_log hp
  obtain ⟨hX, hind, hX1, hB, -, -, -, -⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hX2, hE1i, hE1⟩ := radGaussCopy_extra n p
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [← linData_one (radGaussCopyVec n p 0)] at hE1i hE1
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_facets_psiOne hp hX hind hX1 hX2
    (1 : Matrix (Fin p) (Fin p) ℝ) hB 1 (radGaussCopy_le_rpow_one n p hn) two_pos hE1i hE1 hα
    hαe
  exact ⟨G, hGm, hPG, fun ω hω a ha A c hlow hup => by
    simpa using hG ω hω a 1 p id ha one_pos hp0 (radGaussCopy_le_rpow_one n p hn)
      (one_le_secondMoment_linData_one_radGaussCopy n p hn) A c (by simpa using hlow)
        (by simpa using hup)⟩

/-- **Non-vacuity of `multiplierBootstrap_logConcave`.** Rademacher data (`Σ = B = I`,
`k₁ = k₂ = 1`, `c = 2√p`), `V = I` (unit rows, `M = p ≤ (pn)¹`, `d = 1`), `σ = id`. As in
`radGaussCopy_simpleConvex_logConcave`, `c = 2√p` grows with `p`, so the example does not
exercise the dimension-free constant of the log-concave case;
`HighDimLogConcave.gaussTriple_multiplierBootstrap_of_isLogConcave` does, with Gaussian data and
`c = 20`. -/
theorem radGaussCopy_multiplierBootstrap_logConcave (n p : ℕ) (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a : ℝ, 0 ≤ a → ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ logConcaveFacetBootConst a 1 1 1 (2 * √p)
          * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 / n) ^ (1 / 6 : ℝ) := by
  have := ne_zero_of_one_le_log hp
  obtain ⟨hX, hind, hX1, hB, -, -, -, -⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨-, -, -, -, hdot, hψ⟩ :=
    rademacher_design_facts (radGaussCopy_measurePreserving_zero n p)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_logConcave hp hn hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB hψ one_pos (fun i u => by rw [hdot, one_mul])
    (fun i u => by rw [hdot, one_mul]) 1 sum_one_apply_sq (radGaussCopy_le_rpow_one n p hn) hα
    hαe
  exact ⟨G, hGm, hPG, fun ω hω a ha A c hlow hup => by
    simpa using hG ω hω a p id ha hp0 (radGaussCopy_le_rpow_one n p hn) A c
      (by simpa using hlow) (by simpa using hup)⟩

end Examples

/-! ### Remark 4.2 of [CCK17]: bootstrap theorems in the almost-sure sense -/

section Remark42

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The Borel–Cantelli step of [CCK17], Remark 4.2.** If for all large `n` there is a
measurable event `Gₙ` with `P(Gₙ) ≥ 1 − αₙ` on which `Q n` holds, and `∑ₙ αₙ < ∞`, then almost
surely `Q n` holds for all large `n`. No independence across `n` is needed (first
Borel–Cantelli lemma, `MeasureTheory.ae_eventually_notMem`). -/
theorem ae_eventually_of_summable {Q : ℕ → Ω → Prop} {α : ℕ → ℝ} (hsum : Summable α)
    (hG : ∀ᶠ n in atTop, ∃ G : Set Ω, MeasurableSet G ∧ 1 - α n ≤ P.real G ∧ ∀ ω ∈ G, Q n ω) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Q n ω := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hG
  choose! G hGm hPG hGQ using hN
  classical
  set s : ℕ → Set Ω := fun n => if N ≤ n then (G n)ᶜ else ∅
  have hs : ∀ n, P (s n) ≤ ENNReal.ofReal |α n| := fun n => by
    by_cases h : N ≤ n
    · simp only [s, h, ↓reduceIte]
      rw [← ofReal_measureReal (μ := P) (s := (G n)ᶜ) (measure_ne_top _ _),
        probReal_compl_eq_one_sub (hGm n h)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hPG n h, le_abs_self (α n)])
    · simp [s, h]
  have hfin : ∑' n, P (s n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => abs_nonneg _) hsum.abs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω, eventually_ge_atTop N] with n hn hNn
  simp only [s, hNn, ↓reduceIte, mem_compl_iff, not_not] at hn
  exact hGQ n hNn ω hn

/-- [CCK17]'s level in Remark 4.2: `αₙ = n⁻¹ (log n)⁻²`. -/
noncomputable def bootstrapLevel (n : ℕ) : ℝ := 1 / (n * Real.log n ^ 2)

/-- **`∑ₙ n⁻¹ (log n)⁻² < ∞`** ([CCK17], Remark 4.2; Cauchy condensation). -/
theorem summable_bootstrapLevel : Summable bootstrapLevel := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hnn : 0 ≤ᶠ[atTop] bootstrapLevel :=
    Eventually.of_forall fun n => by
      show (0 : ℝ) ≤ bootstrapLevel n
      unfold bootstrapLevel; positivity
  have hmono : ∀ᶠ k in atTop, bootstrapLevel (k + 1) ≤ bootstrapLevel k := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hk1 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hl : 1 ≤ Real.log k :=
      one_le_log_three.trans (Real.log_le_log (by norm_num) hk1)
    have hll : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    unfold bootstrapLevel
    apply one_div_le_one_div_of_le (by positivity)
    have : Real.log k ^ 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hll 2
    have hk' : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul hk' this (by positivity) (by positivity)
  rw [← summable_condensed_iff_of_eventually_nonneg hnn hmono]
  have e : (fun k : ℕ => (2 : ℝ) ^ k * bootstrapLevel (2 ^ k))
      = fun k : ℕ => (Real.log 2 ^ 2)⁻¹ * (1 / (k : ℝ) ^ 2) := by
    funext k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [bootstrapLevel]
    · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      unfold bootstrapLevel
      push_cast
      rw [Real.log_pow]
      field_simp
  rw [e]
  exact (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _

lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n :=
  one_le_log_three.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

/-- `0 < αₙ < e⁻¹` for `n ≥ 3`. -/
lemma bootstrapLevel_mem {n : ℕ} (hn : 3 ≤ n) :
    0 < bootstrapLevel n ∧ bootstrapLevel n < rexp (-1) := by
  have hl := one_le_log_of_three_le hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) * Real.log n ^ 2 := by positivity
  refine ⟨one_div_pos.2 hpos, ?_⟩
  unfold bootstrapLevel
  rw [Real.exp_neg, one_div, inv_lt_inv₀ hpos (Real.exp_pos 1)]
  have he := Real.exp_one_lt_d9
  have : 1 ≤ Real.log n ^ 2 := one_le_pow₀ hl
  nlinarith

/-- `0 ≤ log(1/αₙ) ≤ 3 log n` for `n ≥ 3`. -/
lemma log_inv_bootstrapLevel_le {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ Real.log (1 / bootstrapLevel n) ∧ Real.log (1 / bootstrapLevel n) ≤ 3 * Real.log n := by
  have hl := one_le_log_of_three_le hn
  have hn0 : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e : Real.log (1 / bootstrapLevel n) = Real.log n + 2 * Real.log (Real.log n) := by
    unfold bootstrapLevel
    rw [one_div_one_div, Real.log_mul hn0.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have h1 : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hl
  have h2 : Real.log (Real.log n) ≤ Real.log n - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [e]
  constructor <;> nlinarith

/-- **[CCK17], Remark 4.2, p. 2320: `D_n^{(1)}(αₙ) = o(1)` if `Bₙ² log⁷(pₙn) = o(n)`**, for
`αₙ = n⁻¹ (log n)⁻²` and `pₙ ≥ 1` (eventually). -/
theorem tendsto_bootRateExp_bootstrapLevel {p : ℕ → ℕ} {Bn : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 1 ≤ p n)
    (h : Tendsto (fun n => Bn n ^ 2 * Real.log (p n * n) ^ 7 / n) atTop (𝓝 0)) :
    Tendsto (fun n => bootRateExp n (p n) (Bn n) (bootstrapLevel n)) atTop (𝓝 0) := by
  have hg : Tendsto (fun n => (9 * (Bn n ^ 2 * Real.log (p n * n) ^ 7 / n)) ^ (1 / 6 : ℝ))
      atTop (𝓝 0) := by
    have := (h.const_mul 9).rpow_const (p := 1 / 6) (Or.inr (by norm_num))
    simpa using this
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn
    have hp1 : (1 : ℝ) ≤ p n := by exact_mod_cast hpn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hL := Real.log_nonneg (show (1 : ℝ) ≤ p n * n by nlinarith)
    exact Real.rpow_nonneg (by positivity) _
  · filter_upwards [hp, eventually_ge_atTop 3] with n hpn hn
    obtain ⟨hlam0, hlam⟩ := log_inv_bootstrapLevel_le hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp1 : (1 : ℝ) ≤ p n := by exact_mod_cast hpn
    have hn0 : (0 : ℝ) < n := by linarith
    have hLn : Real.log n ≤ Real.log (p n * n) := Real.log_le_log hn0 (by nlinarith)
    have hl := one_le_log_of_three_le hn
    have hL0 : 0 ≤ Real.log (p n * n) := by linarith
    unfold bootRateExp
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have hlam2 : Real.log (1 / bootstrapLevel n) ^ 2 ≤ 9 * Real.log (p n * n) ^ 2 := by
      have : Real.log (1 / bootstrapLevel n) ≤ 3 * Real.log (p n * n) := by linarith
      nlinarith
    rw [div_le_iff₀ hn0, mul_div_assoc', div_mul_cancel₀ _ hn0.ne']
    have h5 : 0 ≤ Bn n ^ 2 * Real.log (p n * n) ^ 5 := by positivity
    calc Bn n ^ 2 * Real.log (p n * n) ^ 5 * Real.log (1 / bootstrapLevel n) ^ 2
        ≤ Bn n ^ 2 * Real.log (p n * n) ^ 5 * (9 * Real.log (p n * n) ^ 2) :=
          mul_le_mul_of_nonneg_left hlam2 h5
      _ = 9 * (Bn n ^ 2 * Real.log (p n * n) ^ 7) := by ring

/-- `αₙ^{2/q} n^{1-2/q} (log n)^{4/q} = n^{1-4/q}` for `n ≥ 3`. -/
lemma bootstrapLevel_rpow_identity {n : ℕ} (hn : 3 ≤ n) {q : ℝ} :
    bootstrapLevel n ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) * Real.log n ^ (4 / q)
      = (n : ℝ) ^ (1 - 4 / q) := by
  have hl := one_le_log_of_three_le hn
  have hn0 : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hl0 : 0 < Real.log n := by linarith
  have e1 : bootstrapLevel n ^ (2 / q) = ((n : ℝ) ^ (2 / q) * Real.log n ^ (4 / q))⁻¹ := by
    unfold bootstrapLevel
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hn0.le (by positivity)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
    norm_num
    ring_nf
  have e2 : (n : ℝ) ^ (1 - 4 / q) = (n : ℝ) ^ (1 - 2 / q) / (n : ℝ) ^ (2 / q) := by
    rw [← Real.rpow_sub hn0]; ring_nf
  rw [e1, e2]
  have : 0 < (n : ℝ) ^ (2 / q) := Real.rpow_pos_of_pos hn0 _
  have : 0 < Real.log n ^ (4 / q) := Real.rpow_pos_of_pos hl0 _
  field_simp

/-- **[CCK17], Remark 4.2, p. 2320: `D_{n,q}^{(2)}(αₙ) = o(1)` if
`Bₙ² log³(pₙn) log^{4/q} n = o(n^{1-4/q})`**, for `αₙ = n⁻¹ (log n)⁻²`. -/
theorem tendsto_bootRatePoly_bootstrapLevel {p : ℕ → ℕ} {Bn : ℕ → ℝ} {q : ℝ}
    (h : Tendsto (fun n => Bn n ^ 2 * Real.log (p n * n) ^ 3 * Real.log n ^ (4 / q)
      / (n : ℝ) ^ (1 - 4 / q)) atTop (𝓝 0)) :
    Tendsto (fun n => bootRatePoly n (p n) (Bn n) q (bootstrapLevel n)) atTop (𝓝 0) := by
  have hg := h.rpow_const (p := 1 / 3) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at hg
  refine hg.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hl := one_le_log_of_three_le hn
  have hn0 : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hl0 : 0 < Real.log n ^ (4 / q) := Real.rpow_pos_of_pos (by linarith) _
  have hα0 : 0 < bootstrapLevel n := (bootstrapLevel_mem hn).1
  have hD : 0 < bootstrapLevel n ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
    mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos hn0 _)
  have hid := bootstrapLevel_rpow_identity hn (q := q)
  unfold bootRatePoly
  congr 1
  rw [← hid]
  field_simp

end Remark42

/-! ### Remark 4.2 for Proposition 4.1 -/

section Remark42Prop41

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- **[CCK17], Remark 4.2, p. 2319, case (E.1): the multiplier bootstrap for simple convex sets
in the almost-sure sense.** On one probability space, let `X^{(n)}₁, …, X^{(n)}ₙ` be data in
`ℝ^{pₙ}` for every `n` (no relation across `n` is assumed), `Bₙ` and `B^{(n)}` as in
`HighDimBootstrapConvex.multiplierBootstrap_simpleConvex_of_expMoment`, and `αₙ ∈ (0, e⁻¹)` with
`∑ αₙ < ∞` (for example `αₙ = n⁻¹ (log n)⁻²`, `summable_bootstrapLevel`, `bootstrapLevel_mem`),
all hypotheses holding for all large `n`. Then almost surely, for all large `n`, for all
`a, b, d, s` and all sets as in Proposition 4.1,
`|P_e(S^{eX} ∈ A) − P(B^{(n)}η ∈ A)| ≤ C(a, b, d, s) D_n^{(1)}(αₙ)`. With `a, b, d, s` fixed
this is [CCK17]'s `ρ^{MB}_n(𝒜) = O(D_n^{(1)}(αₙ))` a.s.; `D_n^{(1)}(αₙ) = o(1)` when
`Bₙ² log⁷(pₙn) = o(n)` (`tendsto_bootRateExp_bootstrapLevel`). -/
theorem multiplierBootstrap_simpleConvex_ae_of_expMoment {p : ℕ → ℕ}
    (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ) (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) (Bn α : ℕ → ℝ)
    (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧ 1 ≤ Bn n ∧
      (∀ i j, Integrable (fun ω => rexp (|X n i ω j| / Bn n)) P) ∧
      (∀ i j, ∫ ω, rexp (|X n i ω j| / Bn n) ∂P ≤ 2) ∧
      (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 4 ∂P ≤ Bn n ^ 2) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (a b d : ℝ) (m s : ℕ) (v : Matrix (Fin m) (Fin (p n)) ℝ),
      0 ≤ a → 0 < b → 0 < m → (m : ℝ) ≤ ((p n : ℝ) * n) ^ d →
      (∀ k, (rowSupp v k).card ≤ s) → (∀ k j, |v k j| ≤ 1) →
      (∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', linData v (X n) i ω' k ^ 2 ∂P) →
      ∀ (A : Set (Fin (p n) → ℝ)) (c : Fin m → ℝ),
      polySet v c ⊆ A → A ⊆ polySet v (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstExp a b d s * bootRateExp n (p n) (Bn n) (α n) :=
  ae_eventually_of_summable hsum (h.mono fun _ ⟨hp, hX, hind, h0, hB, hBn, hE1i, hE1, hM22,
    hα, hαe⟩ => multiplierBootstrap_simpleConvex_of_expMoment hp hX hind h0 _ hB hBn hE1i hE1 hM22
      hα hαe)

/-- **[CCK17], Remark 4.2, case (E.2).** As `multiplierBootstrap_simpleConvex_ae_of_expMoment`,
under (E.2) with a fixed `q > 0` and the `k = 2` part of (M.2) in lower-integral form (the
hypotheses of `HighDimBootstrapConvex.multiplierBootstrap_simpleConvex_of_polyMoment`): almost
surely, for all large `n`, the bound `C(a, b, d, s, q) (D_n^{(1)}(αₙ) + D_{n,q}^{(2)}(αₙ))` holds;
for `αₙ = n⁻¹ (log n)⁻²`, `D_{n,q}^{(2)}(αₙ) = o(1)` when
`Bₙ² log³(pₙn) log^{4/q} n = o(n^{1-4/q})` (`tendsto_bootRatePoly_bootstrapLevel`). -/
theorem multiplierBootstrap_simpleConvex_ae_of_polyMoment {p : ℕ → ℕ}
    (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ) (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) (Bn α : ℕ → ℝ)
    {q : ℝ} (hq0 : 0 < q) (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧ 1 ≤ Bn n ∧
      (∀ i, Integrable (fun ω => (‖X n i ω‖ / Bn n) ^ q) P) ∧
      (∀ i, ∫ ω, (‖X n i ω‖ / Bn n) ^ q ∂P ≤ 2) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X n i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn n ^ 2)) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (a b d : ℝ) (m s : ℕ) (v : Matrix (Fin m) (Fin (p n)) ℝ),
      0 ≤ a → 0 < b → 0 < m → (m : ℝ) ≤ ((p n : ℝ) * n) ^ d →
      (∀ k, (rowSupp v k).card ≤ s) → (∀ k j, |v k j| ≤ 1) →
      (∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', linData v (X n) i ω' k ^ 2 ∂P) →
      ∀ (A : Set (Fin (p n) → ℝ)) (c : Fin m → ℝ),
      polySet v c ⊆ A → A ⊆ polySet v (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstPoly a b d s q
          * (bootRateExp n (p n) (Bn n) (α n) + bootRatePoly n (p n) (Bn n) q (α n)) :=
  ae_eventually_of_summable hsum (h.mono fun _ ⟨hp, hX, hind, h0, hB, hBn, hE2i, hE2, hM22,
    hα, hαe⟩ =>
      multiplierBootstrap_simpleConvex_of_polyMoment hp hX hind h0 _ hB hBn hq0 hE2i hE2 hM22 hα
        hαe)

end Remark42Prop41

/-! ### Non-vacuity of the almost-sure results -/

section Remark42Examples

/-- An infinite sequence of independent Rademacher vectors in `ℝᵖ`: the product law on
`ℕ → ℝᵖ`. -/
noncomputable def radSeqMeasure (p : ℕ) : Measure (ℕ → Fin p → ℝ) :=
  Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin p => rademacherReal

instance (p : ℕ) : IsProbabilityMeasure (radSeqMeasure p) := by
  unfold radSeqMeasure; infer_instance

/-- The first `n` vectors of the Rademacher sequence. -/
def radSeqVec (n p : ℕ) (i : Fin n) (ω : ℕ → Fin p → ℝ) : Fin p → ℝ := ω i

lemma measurePreserving_radSeqVec (n p : ℕ) (i : Fin n) :
    MeasurePreserving (radSeqVec n p i) (radSeqMeasure p)
      (Measure.pi fun _ : Fin p => rademacherReal) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.pi fun _ : Fin p => rademacherReal)
    (i : ℕ)

lemma iIndepFun_radSeqVec (n p : ℕ) : iIndepFun (radSeqVec n p) (radSeqMeasure p) :=
  (iIndepFun_infinitePi (P := fun _ : ℕ => Measure.pi fun _ : Fin p => rademacherReal)
    (X := fun _ => id) (fun _ => measurable_id)).precomp (g := fun i : Fin n => (i : ℕ))
    Fin.val_injective

/-- **Non-vacuity of `multiplierBootstrap_simpleConvex_ae_of_expMoment`**: the first `n` vectors of
one infinite Rademacher sequence (`pₙ = p` with `log p ≥ 1`, `Σ = B = I`, `Bₙ = 2`,
`αₙ = n⁻¹ (log n)⁻²`), identity facets (`m = p`, `d = 1`, `s = 1`, `b = 1`): almost surely,
for all large `n`, for all `a ≥ 0` and every `A` with `{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`,
`|P_e(S^{eX} ∈ A) − P(η ∈ A)| ≤ C(a, 1, 1, 1) D_n^{(1)}(αₙ)`. -/
theorem radSeq_multiplierBootstrap_ae_of_expMoment (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 ≤ a →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ bootSimpleConvexConstExp a 1 1 1 * bootRateExp n p 2 (bootstrapLevel n) := by
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact h
  have key :=
      multiplierBootstrap_simpleConvex_ae_of_expMoment (P := radSeqMeasure p) (κ := fun _ => Fin p)
    (p := fun _ => p) (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ))
    (fun _ => 2) bootstrapLevel summable_bootstrapLevel (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : 0 < n := by omega
      obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, hE1i, hE1, hM22, -⟩ :=
        rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable, iIndepFun_radSeqVec n p,
        h0, hB, by norm_num, hE1i, hE1, hM22, bootstrapLevel_mem hn⟩)
  filter_upwards [key] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  intro a ha A c hlow hup
  obtain ⟨-, -, -, -, hM1⟩ := rademacher_design_moments hn1 (measurePreserving_radSeqVec n p)
  have hM1' : ∀ k : Fin p, (1 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω',
      linData (1 : Matrix (Fin p) (Fin p) ℝ) (radSeqVec n p) i ω' k ^ 2 ∂radSeqMeasure p := by
    rw [linData_one]; exact hM1
  simpa using hn a 1 1 p 1 1 ha one_pos hp0 (radGaussCopy_le_rpow_one n p hn1)
    rowSupp_one_card_le abs_one_apply_le hM1' A c hlow hup

/-- The Rademacher sequence satisfies (E.2) with `Bₙ = 2`, `q = 4`, and the lower-integral form
of (M.2) with `k = 2`. -/
lemma radSeq_polyMoment_four {n p : ℕ} (hn : 0 < n) :
    (∀ i, Integrable (fun ω => (‖radSeqVec n p i ω‖ / 2) ^ (4 : ℝ)) (radSeqMeasure p)) ∧
    (∀ i, ∫ ω, (‖radSeqVec n p i ω‖ / 2) ^ (4 : ℝ) ∂radSeqMeasure p ≤ 2) ∧
    (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖radSeqVec n p i ω j‖ₑ ^ 4 ∂radSeqMeasure p
      ≤ ENNReal.ofReal (2 ^ 2)) := by
  have mp := measurePreserving_radSeqVec n p
  obtain ⟨hb, -, -, -, -, -⟩ := rademacher_design_facts mp
  obtain ⟨-, -, -, hM22, -⟩ := rademacher_design_moments hn mp
  have hX := fun i => (mp i).measurable
  have hbd : ∀ i, ∀ᵐ ω ∂radSeqMeasure p, ‖(‖radSeqVec n p i ω‖ / 2) ^ (4 : ℝ)‖ ≤ 1 := fun i => by
    filter_upwards [hb i] with ω hω
    have h0 : 0 ≤ ‖radSeqVec n p i ω‖ / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 (by linarith) (by norm_num)
  have hbdj : ∀ i j, ∀ᵐ ω ∂radSeqMeasure p, ‖radSeqVec n p i ω j ^ 4‖ ≤ 1 := fun i j => by
    filter_upwards [hb i] with ω hω
    have := (norm_le_pi_norm (radSeqVec n p i ω) j).trans hω
    rw [Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) this
  have hi4 : ∀ i j, Integrable (fun ω => radSeqVec n p i ω j ^ 4) (radSeqMeasure p) :=
    fun i j => Integrable.of_bound (by have := hX i; fun_prop) _ (hbdj i j)
  refine ⟨fun i => Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i), fun i => ?_,
    lintegral_fourth_le_of_integral hi4 hM22⟩
  have h := norm_integral_le_of_norm_le_const (hbd i)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (by norm_num))

/-- **Non-vacuity of `multiplierBootstrap_simpleConvex_ae_of_polyMoment`**: the design of
`radSeq_multiplierBootstrap_ae_of_expMoment` with (E.2), `Bₙ = 2`, `q = 4`.
With `q = 4` and `αₙ = n⁻¹ (log n)⁻²`, `αₙ^{2/q} n^{1−2/q} = (log n)⁻¹`, so
`D_{n,4}^{(2)}(αₙ) → ∞` and the right-hand side eventually exceeds `1`: this checks that the
hypotheses can be discharged, but the bound is trivial for large `n`. A version with `q = 8`,
whose right-hand side tends to `0`, is
`HighDimSparseBootstrap.radSeq_multiplierBootstrap_simpleConvex_ae_eight_of_polyMoment`. -/
theorem radSeq_multiplierBootstrap_ae_of_polyMoment (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 ≤ a →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radSeqVec n p i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ bootSimpleConvexConstPoly a 1 1 1 4
          * (bootRateExp n p 2 (bootstrapLevel n) + bootRatePoly n p 2 4 (bootstrapLevel n)) := by
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact h
  have key :=
      multiplierBootstrap_simpleConvex_ae_of_polyMoment (P := radSeqMeasure p) (κ := fun _ => Fin p)
    (p := fun _ => p) (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ))
    (fun _ => 2) bootstrapLevel (by norm_num : (0 : ℝ) < 4) summable_bootstrapLevel (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : 0 < n := by omega
      obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, -, -, -, -⟩ := rademacher_design_moments hn0 (measurePreserving_radSeqVec n p)
      obtain ⟨hE2i, hE2, hM22⟩ := radSeq_polyMoment_four (p := p) hn0
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable, iIndepFun_radSeqVec n p,
        h0, hB, by norm_num, hE2i, hE2, hM22, bootstrapLevel_mem hn⟩)
  filter_upwards [key] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  intro a ha A c hlow hup
  obtain ⟨-, -, -, -, hM1⟩ := rademacher_design_moments hn1 (measurePreserving_radSeqVec n p)
  have hM1' : ∀ k : Fin p, (1 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω',
      linData (1 : Matrix (Fin p) (Fin p) ℝ) (radSeqVec n p) i ω' k ^ 2 ∂radSeqMeasure p := by
    rw [linData_one]; exact hM1
  simpa using hn a 1 1 p 1 1 ha one_pos hp0 (radGaussCopy_le_rpow_one n p hn1)
    rowSupp_one_card_le abs_one_apply_le hM1' A c hlow hup

/-- **Non-vacuity of `tendsto_bootRateExp_bootstrapLevel`**: for fixed `p ≥ 1` and `Bₙ = 2`,
`log⁷(pn)/n → 0`, hence `D_n^{(1)}(αₙ) → 0`. -/
theorem tendsto_bootRateExp_bootstrapLevel_const (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n => bootRateExp n p 2 (bootstrapLevel n)) atTop (𝓝 0) := by
  refine tendsto_bootRateExp_bootstrapLevel (p := fun _ => p) (Eventually.of_forall fun _ => hp) ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 7 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hp0)
  have h2 := h1.const_mul (4 * (p : ℝ))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, one_mul, add_zero]
  field_simp
  ring

/-- **Non-vacuity of `tendsto_bootRatePoly_bootstrapLevel`**: for fixed `p ≥ 1`, `Bₙ = 2` and
`q = 8`, `log³(pn) log^{1/2} n / n^{1/2} → 0`, hence `D_{n,8}^{(2)}(αₙ) → 0`. -/
theorem tendsto_bootRatePoly_bootstrapLevel_const (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n => bootRatePoly n p 2 8 (bootstrapLevel n)) atTop (𝓝 0) := by
  refine tendsto_bootRatePoly_bootstrapLevel (p := fun _ => p) ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 4 / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_rpow_atTop (r := (4 : ℝ)) (s := 1 / 2) (by norm_num))
      |>.tendsto_div_nhds_zero
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [← Real.rpow_natCast]; norm_num
  have h2 := (h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp0)).const_mul
    (4 * (p : ℝ) ^ (1 / 2 : ℝ))
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have := Real.log_nonneg (show (1 : ℝ) ≤ p * n by nlinarith)
    have := Real.log_nonneg hn1
    positivity
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hn0 : (0 : ℝ) < n := by linarith
    have hLn : Real.log n ≤ Real.log (p * n) := Real.log_le_log hn0 (by nlinarith)
    have hl0 := Real.log_nonneg hn1
    have hL0 : 0 ≤ Real.log (p * n) := by linarith
    simp only [Function.comp_apply]
    have e1 : (1 : ℝ) - 4 / 8 = 1 / 2 := by norm_num
    have e2 : (4 : ℝ) / 8 = 1 / 2 := by norm_num
    rw [e1, e2]
    have hs : Real.log n ^ (1 / 2 : ℝ) ≤ Real.log (p * n) := by
      rw [← Real.sqrt_eq_rpow]
      calc √(Real.log n) ≤ √(Real.log (p * n)) := Real.sqrt_le_sqrt hLn
        _ ≤ Real.log (p * n) := by
          have hL1 : 1 ≤ Real.log (p * n) := (one_le_log_of_three_le hn).trans hLn
          exact Real.sqrt_le_iff.2 ⟨hL0, by nlinarith⟩
    have hpn : ((p : ℝ) * n) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.mul_rpow hp0.le hn0.le
    have hn2 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have hp2 : 0 < (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp0 _
    rw [hpn, div_le_iff₀ hn2]
    have : (4 : ℝ) * p ^ (1 / 2 : ℝ) * (Real.log (p * n) ^ 4
        / (p ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ))) * n ^ (1 / 2 : ℝ) = 4 * Real.log (p * n) ^ 4 := by
      field_simp
    rw [this]
    have h3 : Real.log (p * n) ^ 3 * Real.log n ^ (1 / 2 : ℝ) ≤ Real.log (p * n) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hs (pow_nonneg hL0 3)
      linarith [show Real.log (p * n) ^ 3 * Real.log (p * n) = Real.log (p * n) ^ 4 by ring]
    nlinarith [pow_nonneg hL0 4]

end Remark42Examples

/-! ### Proposition 3.2 of [CCK17]: the reductions of the proof -/

section Prop32Reductions

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **Domination by a superset.** If `A ⊆ U`, then
`|P(S ∈ A) − Q(T ∈ A)| ≤ |P(S ∈ U) − Q(T ∈ U)| + Q(T ∈ U)` (no measurability needed). This
is the step "`A ⊆ A_q` (resp. `A ⊆ A⁰`), so both probabilities are small" of [CCK17], proof of
Proposition 3.2, Step 2, pp. 2337–2338. -/
lemma abs_measureReal_sub_le_of_subset {S : Ω → E} {T : Ω' → E} {A U : Set E} (hAU : A ⊆ U) :
    |P.real {ω | S ω ∈ A} - Q.real {ω | T ω ∈ A}|
      ≤ |P.real {ω | S ω ∈ U} - Q.real {ω | T ω ∈ U}| + Q.real {ω | T ω ∈ U} := by
  have h1 : P.real {ω | S ω ∈ A} ≤ P.real {ω | S ω ∈ U} := measureReal_mono fun ω h => hAU h
  have h2 : Q.real {ω | T ω ∈ A} ≤ Q.real {ω | T ω ∈ U} := measureReal_mono fun ω h => hAU h
  have h3 : 0 ≤ P.real {ω | S ω ∈ A} := measureReal_nonneg
  have h4 : 0 ≤ Q.real {ω | T ω ∈ A} := measureReal_nonneg
  have h5 := le_abs_self (P.real {ω | S ω ∈ U} - Q.real {ω | T ω ∈ U})
  have h6 := abs_nonneg (P.real {ω | S ω ∈ U} - Q.real {ω | T ω ∈ U})
  rw [abs_le]; constructor <;> linarith

/-- `μ(Z ∈ A ∩ K) ≤ μ(Z ∈ A) ≤ μ(Z ∈ A ∩ K) + μ(Z ∉ K)`. -/
lemma measureReal_inter_le_and {Ω₀ E₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    [IsProbabilityMeasure μ] (Z : Ω₀ → E₀) (A K : Set E₀) :
    μ.real {ω | Z ω ∈ A ∩ K} ≤ μ.real {ω | Z ω ∈ A} ∧
      μ.real {ω | Z ω ∈ A} ≤ μ.real {ω | Z ω ∈ A ∩ K} + μ.real {ω | Z ω ∉ K} := by
  refine ⟨measureReal_mono fun ω h => h.1, ?_⟩
  refine (measureReal_mono (s₂ := {ω | Z ω ∈ A ∩ K} ∪ {ω | Z ω ∉ K}) ?_).trans
    (measureReal_union_le _ _)
  intro ω h
  by_cases hk : Z ω ∈ K
  · exact Or.inl ⟨h, hk⟩
  · exact Or.inr hk

/-- **Truncation.** For every `K`,
`|P(S ∈ A) − Q(T ∈ A)| ≤ |P(S ∈ A ∩ K) − Q(T ∈ A ∩ K)| + P(S ∉ K) + Q(T ∉ K)` (no
measurability needed; [CCK17], proof of Proposition 3.2, p. 2335). -/
lemma abs_measureReal_sub_le_inter {S : Ω → E} {T : Ω' → E} (A K : Set E) :
    |P.real {ω | S ω ∈ A} - Q.real {ω | T ω ∈ A}|
      ≤ |P.real {ω | S ω ∈ A ∩ K} - Q.real {ω | T ω ∈ A ∩ K}|
        + P.real {ω | S ω ∉ K} + Q.real {ω | T ω ∉ K} := by
  obtain ⟨a1, a2⟩ := measureReal_inter_le_and P S A K
  obtain ⟨b1, b2⟩ := measureReal_inter_le_and Q T A K
  have h5 := le_abs_self (P.real {ω | S ω ∈ A ∩ K} - Q.real {ω | T ω ∈ A ∩ K})
  have h6 := neg_abs_le (P.real {ω | S ω ∈ A ∩ K} - Q.real {ω | T ω ∈ A ∩ K})
  have h7 : 0 ≤ P.real {ω | S ω ∉ K} := measureReal_nonneg
  have h8 : 0 ≤ Q.real {ω | T ω ∉ K} := measureReal_nonneg
  rw [abs_le]; constructor <;> linarith

variable {n p m : ℕ}

/-- **Markov's inequality for `S_n = n^{-1/2} ∑ᵢ Xᵢ` in the sup norm.** For `R > 0` and
integrable coordinates, `P(‖S_n‖ > R) ≤ n^{-1/2} ∑ᵢ ∑ⱼ E|Xᵢⱼ| / R`. -/
lemma measureReal_norm_normSum_gt_le {X : Fin n → Ω → Fin p → ℝ}
    (hint : ∀ i j, Integrable (fun ω => X i ω j) P) {R : ℝ} (hR : 0 < R) :
    P.real {ω | R < ‖normSum X ω‖} ≤ (√(n : ℝ))⁻¹ * (∑ i, ∑ j, ∫ ω, |X i ω j| ∂P) / R := by
  set f : Ω → ℝ := fun ω => (√(n : ℝ))⁻¹ * ∑ i, ∑ j, |X i ω j|
  have hf0 : 0 ≤ᵐ[P] f := ae_of_all _ fun ω => by positivity
  have hfi : Integrable f P :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).abs).const_mul
      _
  have hle : ∀ ω, ‖normSum X ω‖ ≤ f ω := fun ω => by
    simp only [normSum, f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      (by positivity)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |X i ω j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  have hM := mul_meas_ge_le_integral_of_nonneg hf0 hfi R
  have hsub : P.real {ω | R < ‖normSum X ω‖} ≤ P.real {ω | R ≤ f ω} :=
    measureReal_mono fun ω h => (le_of_lt h).trans (hle ω)
  have hint' : ∫ ω, f ω ∂P = (√(n : ℝ))⁻¹ * ∑ i, ∑ j, ∫ ω, |X i ω j| ∂P := by
    simp only [f]
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hint i j).abs]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hint i j).abs
  rw [hint'] at hM
  rw [le_div_iff₀ hR]
  nlinarith

variable {X Y W : Fin n → Ω → Fin p → ℝ}

/-- **[CCK17], Proof of Proposition 3.2, truncation to the cube (p. 2335), case (E.1).** Let
`Yᵢ` be Gaussian with `E Yᵢⱼ² = E Xᵢⱼ²` and let (E.1) `E e^{|Xᵢⱼ|/B} ≤ 2` hold
(`B > 0`, `n ≥ 1`). With the cube `K = {w : ‖w‖ ≤ R}`, `R = p n² √n` (that is,
[CCK17]'s `R = pn^{5/2}`), every set `A` satisfies
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ |P(S^X ∈ A ∩ K) − P(S^Y ∈ A ∩ K)| + 4B/n²`.
(Markov's inequality applied to `‖S_n‖`; [CCK17] obtain `C/n^{1/2}` through
`P(maxᵢⱼ |Xᵢⱼ| > pn²)`.) -/
theorem abs_sub_le_cube_of_expMoment (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hYY : ∀ i j, ∫ ω, Y i ω j * Y i ω j ∂P = ∫ ω, X i ω j * X i ω j ∂P)
    {B : ℝ} (hB : 0 < B) (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2) (A : Set (Fin p → ℝ)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ |P.real {ω | normSum X ω ∈ A ∩ {w | ‖w‖ ≤ p * n ^ 2 * √(n : ℝ)}}
          - P.real {ω | normSum Y ω ∈ A ∩ {w | ‖w‖ ≤ p * n ^ 2 * √(n : ℝ)}}|
        + 4 * B / n ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · have hw : ∀ w : Fin 0 → ℝ, ‖w‖ ≤ ((0 : ℕ) : ℝ) * n ^ 2 * √(n : ℝ) := fun w => by
      simp [Subsingleton.elim w 0]
    simp only [mem_inter_iff, mem_ofPred_eq, hw, and_true]
    have : 0 ≤ 4 * B / (n : ℝ) ^ 2 := by positivity
    linarith
  set R : ℝ := p * n ^ 2 * √(n : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0' : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hR : 0 < R := by positivity
  have hmX : ∀ i j, Measurable fun ω => X i ω j := fun i j => (measurable_pi_apply j).comp (hX i)
  -- moments of `X`
  have hX1i : ∀ i j, Integrable (fun ω => |X i ω j|) P := fun i j => by
    simpa using integrable_abs_pow_of_exp (hmX i j) hB (hE1i i j) 1
  have hX2i : ∀ i j, Integrable (fun ω => |X i ω j| ^ 2) P := fun i j =>
    integrable_abs_pow_of_exp (hmX i j) hB (hE1i i j) 2
  have hXabs : ∀ i j, ∫ ω, |X i ω j| ∂P ≤ 2 * B := fun i j => by
    have h := integral_mono (hX1i i j) ((hE1i i j).const_mul B) fun ω => by
      simpa using abs_pow_le_factorial_mul_exp hB (X i ω j) 1
    rw [integral_const_mul] at h
    nlinarith [hE1 i j]
  have hXsq : ∀ i j, ∫ ω, X i ω j * X i ω j ∂P ≤ 4 * B ^ 2 := fun i j => by
    have h := integral_mono (hX2i i j) ((hE1i i j).const_mul (2 * B ^ 2)) fun ω => by
      have := abs_pow_le_factorial_mul_exp hB (X i ω j) 2
      simpa [Nat.factorial] using this
    rw [integral_const_mul] at h
    have e : (fun ω => X i ω j * X i ω j) = fun ω => |X i ω j| ^ 2 := by
      funext ω; rw [sq_abs, sq]
    rw [e]
    nlinarith [hE1 i j]
  -- moments of `Y`
  have hY2 : ∀ i j, MemLp (fun ω => Y i ω j) 2 P := fun i j =>
    ((hG i).map_fun (ContinuousLinearMap.proj j)).memLp_two
  have hYi : ∀ i j, Integrable (fun ω => Y i ω j) P := fun i j => (hY2 i j).integrable one_le_two
  have hYabs : ∀ i j, ∫ ω, |Y i ω j| ∂P ≤ 2 * B := fun i j => by
    have hsqi : Integrable (fun ω => Y i ω j * Y i ω j) P := (hY2 i j).integrable_mul (hY2 i j)
    have hpt : ∀ ω, |Y i ω j| ≤ Y i ω j * Y i ω j / (4 * B) + B := fun ω => by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|Y i ω j| - 2 * B), sq_abs (Y i ω j)]
    have h : ∫ ω, |Y i ω j| ∂P ≤ ∫ ω, (Y i ω j * Y i ω j / (4 * B) + B) ∂P :=
      integral_mono (hYi i j).abs ((hsqi.div_const (4 * B)).add (integrable_const B)) hpt
    rw [integral_add (hsqi.div_const _) (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul, hYY i j] at h
    have := hXsq i j
    have : (∫ ω, X i ω j * X i ω j ∂P) / (4 * B) ≤ B := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  -- Markov
  have hbound : ∀ Z : Fin n → Ω → Fin p → ℝ,
      (∀ i j, Integrable (fun ω => Z i ω j) P) → (∀ i j, ∫ ω, |Z i ω j| ∂P ≤ 2 * B) →
      P.real {ω | normSum Z ω ∉ {w : Fin p → ℝ | ‖w‖ ≤ R}} ≤ 2 * B / n ^ 2 := by
    intro Z hZi hZabs
    have hM := measureReal_norm_normSum_gt_le hZi hR
    have hset : {ω | normSum Z ω ∉ {w : Fin p → ℝ | ‖w‖ ≤ R}} = {ω | R < ‖normSum Z ω‖} := by
      ext ω; simp
    rw [hset]
    refine hM.trans ?_
    have hsum : ∑ i, ∑ j, ∫ ω, |Z i ω j| ∂P ≤ n * p * (2 * B) := by
      calc ∑ i, ∑ j, ∫ ω, |Z i ω j| ∂P ≤ ∑ _i : Fin n, ∑ _j : Fin p, 2 * B :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hZabs i j
        _ = n * p * (2 * B) := by simp [Finset.sum_const]; ring
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
    calc (√(n : ℝ))⁻¹ * (∑ i, ∑ j, ∫ ω, |Z i ω j| ∂P) / R
        ≤ (√(n : ℝ))⁻¹ * (n * p * (2 * B)) / R := by gcongr
      _ = 2 * B / n ^ 2 := by
        simp only [R]
        field_simp
        exact (Real.sq_sqrt hn0.le).symm
  have hXo := hbound X (fun i j => (hX1i i j).mono' (hmX i j).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs])) hXabs
  have hYo := hbound Y hYi hYabs
  have h := abs_measureReal_sub_le_inter (P := P) (Q := P) (S := normSum X) (T := normSum Y) A
    {w : Fin p → ℝ | ‖w‖ ≤ R}
  refine h.trans ?_
  rw [add_assoc]
  gcongr
  have e : 4 * B / (n : ℝ) ^ 2 = 2 * B / (n : ℝ) ^ 2 + 2 * B / (n : ℝ) ^ 2 := by ring
  rw [e]
  exact add_le_add hXo hYo

end Prop32Reductions

/-! ### Proposition 3.2 of [CCK17]: the thin-polytope case of Step 2 -/

section Prop32Thin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

/-- **[CCK17], Proof of Proposition 3.2, Step 2, second case (pp. 2337–2338), case (E.1).** Let the
polytope `U = {v w ≤ c}` have `1 ≤ m ≤ (pn)^d` facets whose normals have at most `s` nonzero
entries of modulus `≤ 1`, and suppose its shrinkage `{v w ≤ c − δ}` is empty (`δ ≥ 0`). In the
setting of `HighDimCLTConvex.sparsePolytope_sub_le_of_expMoment`, every `A ⊆ U` satisfies
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(0, b, d) s D_n^{(1)} + (δ/√b)(√(2 log m) + 2)`.

In [CCK17], `U = A⁰ = ⋂_q A_q^{m,1/n}` is produced by Lemma D.1 from a sparse representation
`A = ⋂_q A_q` whose components all contain a ball of radius `ε = 1/n` while `A` does not, so
that `⋂_q A_q^{m,−ε} = ∅`; then `δ = ε + 1/n = 2/n`. The proof: `|P(S^X ∈ A) − P(S^Y ∈ A)|`
is at most `|P(S^X ∈ U) − P(S^Y ∈ U)| + P(S^Y ∈ U)` (`abs_measureReal_sub_le_of_subset`); the
first term is Proposition 3.2 for `U` (Step 1), the second is the Gaussian measure of the
`δ`-shell `U \ {v w ≤ c − δ}` (Lemma A.1, Nazarov's inequality). -/
theorem sparsePolytope_thin_sub_le_of_expMoment {d : ℝ} (v : Matrix (Fin m) (Fin p) ℝ) (hm0 : 0 < m)
    (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hp : 1 ≤ Real.log p) {s : ℕ}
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
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hup : A ⊆ polySet v c) (hempty : polySet v (fun k => c k - δ) = ∅) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexConstExp 0 b d * s * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + δ / √b * (√(2 * Real.log m) + 2) := by
  have hU :=
      sparsePolytope_sub_le_of_expMoment (le_refl 0) v hm0 hmd hp hsupp hv1 hX hY hW hind hG hlawW
    hX1 hY1 hYY hb hM1 hB hM2 hE1i hE1 (A := polySet v c) (c := c) subset_rfl
    (fun w hw k => by simpa using hw k)
  have := ne_zero_of_one_le_log hp
  have hB0 : 0 < B := by linarith
  have hX3 := fun i => integrable_norm_pow_three_of_exp (hX i) hB0 (hE1i i)
  have hX2 := fun i j => memLp_two_coord_of_norm_pow_three (hX i) (hX3 i) j
  obtain ⟨-, -, -, hindt, hGt, -, -, hY1t, hYYt⟩ :=
    linData_hypotheses v hX hY hW hind hG hlawW hX2 hX1 hY1 hYY
  have hN := polySet_enlarge_sub_le v hindt hGt hY1t hYYt hb hM1 (fun k => c k - δ) hδ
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

end Prop32Thin

/-! ### Non-vacuity of the reductions of Proposition 3.2 -/

section Prop32Examples

/-- **Non-vacuity of `abs_sub_le_cube_of_expMoment`.** Rademacher `Xᵢ` against standard Gaussian
`Yᵢ` (`B = 2`), any set `A`. -/
theorem radGaussCopy_abs_sub_le_cube_of_expMoment (n p : ℕ) (hn : 0 < n) (A : Set (Fin p → ℝ)) :
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ |(radGaussCopyMeasure n p).real
            {ω | normSum (radGaussCopyVec n p 0) ω ∈ A ∩ {w | ‖w‖ ≤ p * n ^ 2 * √(n : ℝ)}}
          - (radGaussCopyMeasure n p).real
            {ω | normSum (radGaussCopyVec n p 1) ω ∈ A ∩ {w | ‖w‖ ≤ p * n ^ 2 * √(n : ℝ)}}|
        + 4 * 2 / n ^ 2 := by
  obtain ⟨hX, -, -, -, hG, -, -, -, -, hYY, -, -⟩ := radGaussCopy_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  exact abs_sub_le_cube_of_expMoment hn hX hG (fun i j => hYY i j j) two_pos hE1i hE1 A

/-- The two-facet matrix with rows `e_{j₀}` and `−e_{j₀}`: `{v w ≤ c}` is the slab
`−c₁ ≤ w_{j₀} ≤ c₀`. -/
def slabMat (p : ℕ) (j₀ : Fin p) : Matrix (Fin 2) (Fin p) ℝ :=
  Matrix.of fun k j => if j = j₀ then (if k = 0 then 1 else -1) else 0

lemma slabMat_mulVec {p : ℕ} (j₀ : Fin p) (x : Fin p → ℝ) (k : Fin 2) :
    (slabMat p j₀ *ᵥ x) k = (if k = 0 then 1 else -1) * x j₀ := by
  simp [slabMat, Matrix.mulVec, dotProduct, ite_mul]

lemma slabMat_rowSupp {p : ℕ} (j₀ : Fin p) (k : Fin 2) :
    (rowSupp (slabMat p j₀) k).card ≤ 1 := by
  have : rowSupp (slabMat p j₀) k ⊆ {j₀} := fun j hj => by
    simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_singleton]
    by_contra h
    exact hj (by simp [slabMat, h])
  simpa using Finset.card_le_card this

lemma slabMat_abs_le {p : ℕ} (j₀ : Fin p) (k : Fin 2) (j : Fin p) : |slabMat p j₀ k j| ≤ 1 := by
  unfold slabMat; simp only [Matrix.of_apply]; split_ifs <;> simp

/-- **Non-vacuity of `sparsePolytope_thin_sub_le_of_expMoment`.** Rademacher `Xᵢ` against standard
Gaussian `Yᵢ`, `Wᵢ`; the hyperplane `A = {w : w_{j₀} = 0} = {v w ≤ 0}` for the two-facet matrix
`slabMat` (`m = 2 ≤ (pn)¹`, `s = 1`, `b = 1`, `B = 2`), whose shrinkage
`{v w ≤ −δ}` is empty for `δ > 0`. -/
theorem radGaussCopy_sparsePolytope_thin_of_expMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {δ : ℝ} (hδ : 0 < δ) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    |(radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 0) ω ∈ polySet (slabMat p j₀) 0}
      - (radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 1) ω ∈ polySet (slabMat p j₀) 0}|
      ≤ simpleConvexConstExp 0 1 1 * (1 : ℕ) * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + δ / √1 * (√(2 * Real.log (2 : ℕ)) + 2) := by
  intro j₀
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, -, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  obtain ⟨-, -, -, -, hM1⟩ :=
    rademacher_design_moments hn (radGaussCopy_measurePreserving_zero n p)
  have hp3 : (3 : ℝ) ≤ p := by
    by_contra h
    have h2 : p ≤ 2 := by
      by_contra h'
      exact h (by exact_mod_cast (show 3 ≤ p by omega))
    have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    have := Real.log_le_log hp0 (show (p : ℝ) ≤ 2 by exact_mod_cast h2)
    linarith [Real.log_two_lt_d9]
  have hmd : ((2 : ℕ) : ℝ) ≤ ((p : ℝ) * n) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; nlinarith
  have hM1' : ∀ k, (1 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω,
      linData (slabMat p j₀) (radGaussCopyVec n p 0) i ω k ^ 2 ∂radGaussCopyMeasure n p := by
    intro k
    have e : ∀ i ω, linData (slabMat p j₀) (radGaussCopyVec n p 0) i ω k ^ 2
        = radGaussCopyVec n p 0 i ω j₀ ^ 2 := fun i ω => by
      simp only [linData, slabMat_mulVec]
      split_ifs <;> ring
    simp only [e]
    exact hM1 j₀
  have hempty : polySet (slabMat p j₀) (fun k => (0 : Fin 2 → ℝ) k - δ) = ∅ := by
    ext w
    simp only [mem_empty_iff_false, iff_false]
    intro h
    have h0 : (slabMat p j₀ *ᵥ w) 0 ≤ (0 : Fin 2 → ℝ) 0 - δ := h 0
    have h1 : (slabMat p j₀ *ᵥ w) 1 ≤ (0 : Fin 2 → ℝ) 1 - δ := h 1
    rw [slabMat_mulVec] at h0 h1
    norm_num at h0 h1
    linarith
  exact sparsePolytope_thin_sub_le_of_expMoment (slabMat p j₀) two_pos hmd hp (slabMat_rowSupp j₀)
    (slabMat_abs_le j₀) hX hY hW hind hG hlawW hX1 hY1 hYY one_pos hM1' (by norm_num)
    (fun j => (hL j).trans (by norm_num)) hE1i hE1 hδ.le subset_rfl hempty

end Prop32Examples

/-! ### Proposition 4.2 of [CCK17]: the thin-polytope case -/

section Prop42Thin

variable {p m : ℕ}

/-- **[CCK17], Proof of Proposition 4.2, second case (p. 2347), deterministic in the data.** Let
`x₁, …, xₙ` be data, `B ∈ ℝ^{p×κ}`, and `U = {v w ≤ c}` (`m ≥ 1` facets) with
`∑ₗ (vB)ₖₗ² ≥ b > 0` and facet covariance error `|vₖᵀ(Σ̂ − BBᵀ)vₗ| ≤ Δ`, whose shrinkage
`{v w ≤ c − δ}` is empty (`δ ≥ 0`). Then every `A ⊆ U` satisfies
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ compRate b Δ (log 2(m + 3)) + (δ/√b)(√(2 log m) + 2)`.

The first term is Theorem 4.1 for `U` itself (`multStat_polySet_sub_le_of_cov_pad`, `ε = 0`);
the second is the Gaussian measure of the `δ`-shell `U \ {v w ≤ c − δ}` (Lemma A.1). In
[CCK17], `U = A⁰` comes from Lemma D.1 and `δ = 2/n`; [CCK17] bound both
`P_e(S^{eX} ∈ A⁰)` and `P(S^Y ∈ A⁰)` by Lemma A.1, on the event `Δ_{n,r} ≤ C₁ Δ̄ₙ ≤ b/2`,
obtaining `C log^{1/2}(pn)/n`. The bound here contains the Theorem 4.1 term for `U`, which on
the covariance event is of order `D_n^{(1)}(α)` (as in `GaussianApproximation.BootstrapConvex`):
weaker than that intermediate bound, but enough for (14). -/
theorem multStat_thin_polySet_sub_le {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ) (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) {b : ℝ} (hb : 0 < b) (hvar : ∀ k, b ≤ ∑ l, (v * B) k l ^ 2) {Δ : ℝ}
    (hcov : ∀ k l, |(v * (Matrix.of (empCov x) - B * B.transpose) * v.transpose) k l| ≤ Δ)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hup : A ⊆ polySet v c) (hempty : polySet v (fun k => c k - δ) = ∅) :
    |(gaussPi (Fin n)).real {e | multStat x e ∈ A} - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
      ≤ compRate b Δ (Real.log (2 * ((m + 3 : ℕ) : ℝ))) + δ / √b * (√(2 * Real.log m) + 2) := by
  have hU := multStat_polySet_sub_le_of_cov_pad x B v hm0 hb hvar hcov (A := polySet v c)
    (c := c) (ε := 0) le_rfl subset_rfl (fun w hw k => by simpa using hw k)
  simp only [zero_div, zero_mul, add_zero] at hU
  have hG : HasGaussianLaw (fun y : κ → ℝ => (v * B) *ᵥ y) (gaussPi κ) :=
    ⟨(continuous_mulVec (v * B)).measurable.aemeasurable, isGaussian_map_mulVec (v * B)⟩
  have hN := Nazarov.hasGaussianLaw_rect_sub_le hG hb
    (fun k => by rw [variance_mulVec_apply]; exact hvar k) (fun k => c k - δ) hδ
  have e1 : {y : κ → ℝ | ∀ k, ((v * B) *ᵥ y) k ≤ c k - δ + δ} = {y | B *ᵥ y ∈ polySet v c} := by
    ext y; simp [polySet, Matrix.mulVec_mulVec]
  have e2 : {y : κ → ℝ | ∀ k, ((v * B) *ᵥ y) k ≤ c k - δ} = ∅ := by
    ext y
    simp only [mem_empty_iff_false, iff_false]
    intro h
    have : B *ᵥ y ∈ polySet v (fun k => c k - δ) := fun k => by
      have := h k; rwa [← Matrix.mulVec_mulVec] at this
    rw [hempty] at this
    exact this
  rw [e1, e2, measureReal_empty, sub_zero] at hN
  exact (abs_measureReal_sub_le_of_subset hup).trans (add_le_add hU hN)

end Prop42Thin

/-- **Non-vacuity of `multStat_thin_polySet_sub_le`.** Any data `x`, `B = I` (`Σ = I`), the
slab matrix with rows `±e_{j₀}` (`m = 2`, `b = 1`), `c = 0`, `δ > 0`, `A = {w : w_{j₀} = 0}`,
and `Δ` the facet covariance error of the data. -/
theorem multStat_thin_polySet_example {n p : ℕ} [NeZero p] (x : Fin n → Fin p → ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    let Δ := ∑ k : Fin 2, ∑ l : Fin 2, |(slabMat p j₀ * (Matrix.of (empCov x)
        - (1 : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ).transpose)
        * (slabMat p j₀).transpose) k l|
    |(gaussPi (Fin n)).real {e | multStat x e ∈ polySet (slabMat p j₀) 0}
        - (gaussPi (Fin p)).real
          {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈ polySet (slabMat p j₀) 0}|
      ≤ compRate 1 Δ (Real.log (2 * ((2 + 3 : ℕ) : ℝ)))
        + δ / √1 * (√(2 * Real.log (2 : ℕ)) + 2) := by
  intro j₀ Δ
  have hvar : ∀ k, (1 : ℝ) ≤ ∑ l, (slabMat p j₀ * (1 : Matrix (Fin p) (Fin p) ℝ)) k l ^ 2 := by
    intro k
    rw [Matrix.mul_one]
    have : ∑ l, slabMat p j₀ k l ^ 2 = 1 := by
      rw [Finset.sum_eq_single j₀]
      · fin_cases k <;> simp [slabMat]
      · intro j _ hj; simp [slabMat, hj]
      · simp
    rw [this]
  have hempty : polySet (slabMat p j₀) (fun k => (0 : Fin 2 → ℝ) k - δ) = ∅ := by
    ext w
    simp only [mem_empty_iff_false, iff_false]
    intro h
    have h0 : (slabMat p j₀ *ᵥ w) 0 ≤ (0 : Fin 2 → ℝ) 0 - δ := h 0
    have h1 : (slabMat p j₀ *ᵥ w) 1 ≤ (0 : Fin 2 → ℝ) 1 - δ := h 1
    rw [slabMat_mulVec] at h0 h1
    norm_num at h0 h1
    linarith
  refine multStat_thin_polySet_sub_le x 1 (slabMat p j₀) two_pos one_pos hvar (fun k l => ?_)
    hδ.le subset_rfl hempty
  exact Finset.single_le_sum (f := fun k => ∑ l : Fin 2, |(slabMat p j₀ * (Matrix.of (empCov x)
        - (1 : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ).transpose)
        * (slabMat p j₀).transpose) k l|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ k) |>.trans' (Finset.single_le_sum (f := fun l => |(slabMat p j₀ *
        (Matrix.of (empCov x) - (1 : Matrix (Fin p) (Fin p) ℝ)
          * (1 : Matrix (Fin p) (Fin p) ℝ).transpose) * (slabMat p j₀).transpose) k l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l))

/-! ### Lemma D.1 of [CCK17]: the assembly of the component approximations -/

section LemmaD1

open scoped Pointwise

variable {Q M p : ℕ}

/-- The facet matrix obtained by stacking `Q` facet matrices with `M` rows each (rows indexed
by `Fin (Q * M) ≃ Fin Q × Fin M`). -/
def stackMat (v : Fin Q → Matrix (Fin M) (Fin p) ℝ) : Matrix (Fin (Q * M)) (Fin p) ℝ :=
  Matrix.of fun r j => v (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 j

/-- The support values stacked as in `stackMat`. -/
def stackVec (c : Fin Q → Fin M → ℝ) : Fin (Q * M) → ℝ :=
  fun r => c (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

lemma stackMat_mulVec (v : Fin Q → Matrix (Fin M) (Fin p) ℝ) (w : Fin p → ℝ)
    (r : Fin (Q * M)) :
    (stackMat v *ᵥ w) r = (v (finProdFinEquiv.symm r).1 *ᵥ w) (finProdFinEquiv.symm r).2 := rfl

/-- `⋂_q {v_q w ≤ c_q} = {V w ≤ C}` for the stacked `V`, `C`. -/
lemma polySet_stack (v : Fin Q → Matrix (Fin M) (Fin p) ℝ) (c : Fin Q → Fin M → ℝ) :
    polySet (stackMat v) (stackVec c) = ⋂ q, polySet (v q) (c q) := by
  ext w
  simp only [mem_iInter]
  constructor
  · intro h q k
    have := h (finProdFinEquiv (q, k))
    simpa [stackMat_mulVec, stackVec] using this
  · intro h r
    exact h (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

lemma stackMat_rowSupp_card_le (v : Fin Q → Matrix (Fin M) (Fin p) ℝ) {s : ℕ}
    (h : ∀ q k, (rowSupp (v q) k).card ≤ s) (r : Fin (Q * M)) :
    (rowSupp (stackMat v) r).card ≤ s :=
  h (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

lemma stackMat_abs_le (v : Fin Q → Matrix (Fin M) (Fin p) ℝ) (h : ∀ q k j, |v q k j| ≤ 1)
    (r : Fin (Q * M)) (j : Fin p) : |stackMat v r j| ≤ 1 :=
  h (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 j

/-- Dilation of a polytope: `t • {v w ≤ c} = {v w ≤ t c}` for `t > 0`. -/
lemma smul_polySet {m : ℕ} (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ) {t : ℝ} (ht : 0 < t) :
    t • polySet v c = polySet v (fun k => t * c k) := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  simp only [polySet, mem_ofPred_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun k => ?_
  rw [inv_mul_le_iff₀ ht]

/-- **The assembly step of [CCK17], Lemma D.1, pp. 2338–2339 (the consequence of (36) used in
[CCK17]).** Let `A = ⋂_q A_q` (`q < Q`) and suppose each component has a polytope
approximation `P_q ⊆ A_q ⊆ (1 + γ) P_q` with `P_q = {v_q w ≤ c_q}` (`M` facets each). Then the
stacked polytope `Aᵐ = {V w ≤ C}` with `m = QM` facets satisfies `Aᵐ ⊆ A ⊆ (1 + γ) Aᵐ`; the
rows of `V` are the rows of the `v_q`, so sparsity and the bound `|V_{rj}| ≤ 1` pass to `V`
(`stackMat_rowSupp_card_le`, `stackMat_abs_le`). The final inclusion `(1 + γ)Aᵐ ⊆ A^{m,γR}`
is `polySet_supportVal_subset_iInter_subset`.

The existence of the component approximations with `M ≲ (γ^{-1/2} log(1/γ))^{s²}` facets
supported on the main components of `A_q` is the part of Lemma D.1 that rests on Barvinok's
Corollary 1.5 ([CCK17]'s reference [4]) and on the count (37) of facets of a polytope with few
vertices; it enters here as the hypothesis `happrox`.
`HighDimSparseThin.exists_component_approx` derives `happrox` for one component from
`HighDimSparseThin.BarvinokApprox` and `HighDimSparseThin.PolytopeFacetCount`; the latter is
proved (`HighDimSparseFacets.polytopeFacetCount`), and
`HighDimSparseFacets.exists_component_approx` needs only the cited `BarvinokApprox`. -/
theorem polySet_stackMat_subset_iInter_subset (A : Fin Q → Set (Fin p → ℝ))
    (v : Fin Q → Matrix (Fin M) (Fin p) ℝ)
    (c : Fin Q → Fin M → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (happrox : ∀ q, polySet (v q) (c q) ⊆ A q ∧ A q ⊆ (1 + γ) • polySet (v q) (c q)) :
    polySet (stackMat v) (stackVec c) ⊆ ⋂ q, A q ∧
      ⋂ q, A q ⊆ (1 + γ) • polySet (stackMat v) (stackVec c) := by
  constructor
  · rw [polySet_stack]
    exact iInter_mono fun q => (happrox q).1
  · intro w hw
    rw [smul_polySet _ _ (by linarith)]
    intro r
    have hq := (happrox (finProdFinEquiv.symm r).1).2 (mem_iInter.1 hw _)
    rw [smul_polySet _ _ (by linarith)] at hq
    exact hq (finProdFinEquiv.symm r).2

/-- The support values `S_P(Vₖ) = sup_{w ∈ P} Vₖᵀw` of the polytope `P = {V w ≤ C}`. -/
noncomputable def supportVal {m : ℕ} (V : Matrix (Fin m) (Fin p) ℝ) (C : Fin m → ℝ) :
    Fin m → ℝ :=
  fun k => sSup ((fun w => (V *ᵥ w) k) '' polySet V C)

/-- On a set inside the Euclidean ball of radius `R ≥ 0`, a unit row satisfies `Vₖᵀw ≤ R`. -/
lemma mulVec_le_of_sq_le {m : ℕ} (V : Matrix (Fin m) (Fin p) ℝ) (k : Fin m)
    (hV : ∑ j, V k j ^ 2 = 1) {R : ℝ} (hR0 : 0 ≤ R) {w : Fin p → ℝ} (hw : ∑ j, w j ^ 2 ≤ R ^ 2) :
    (V *ᵥ w) k ≤ R := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => V k j) w
  rw [hV, one_mul] at h
  have h2 : ((V *ᵥ w) k) ^ 2 ≤ R ^ 2 := (le_of_eq_of_le rfl h).trans hw
  nlinarith [sq_nonneg ((V *ᵥ w) k - R), sq_nonneg ((V *ᵥ w) k + R)]

/-- **The final inclusion of [CCK17]'s proof of Lemma D.1.** If `P = {V w ≤ C}` is nonempty,
has unit rows and lies in the Euclidean ball `{∑ⱼ wⱼ² ≤ R²}` (`R ≥ 0`), then with the support
values `C' = supportVal V C`: `{V w ≤ C'} = P` and `(1 + γ) P ⊆ {V w ≤ C' + γR}` (`γ ≥ 0`),
i.e. `(1 + γ)Aᵐ ⊆ A^{m,γR}`. -/
lemma polySet_supportVal {m : ℕ} (V : Matrix (Fin m) (Fin p) ℝ) (C : Fin m → ℝ)
    (hV : ∀ k, ∑ j, V k j ^ 2 = 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ w ∈ polySet V C, ∑ j, w j ^ 2 ≤ R ^ 2) (hne : (polySet V C).Nonempty)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    polySet V (supportVal V C) = polySet V C ∧
      (1 + γ) • polySet V C ⊆ polySet V (fun k => supportVal V C k + γ * R) := by
  have hbdd : ∀ k, BddAbove ((fun w => (V *ᵥ w) k) '' polySet V C) := fun k =>
    ⟨R, by rintro _ ⟨w, hw, rfl⟩; exact mulVec_le_of_sq_le V k (hV k) hR0 (hR w hw)⟩
  have hle : ∀ k, ∀ w ∈ polySet V C, (V *ᵥ w) k ≤ supportVal V C k := fun k w hw =>
    le_csSup (hbdd k) ⟨w, hw, rfl⟩
  refine ⟨subset_antisymm (fun w hw k => (hw k).trans
    (csSup_le (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hu k)))
    (fun w hw k => hle k w hw), ?_⟩
  rintro _ ⟨u, hu, rfl⟩ k
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have h1 := hle k u hu
  have h2 := mulVec_le_of_sq_le V k (hV k) hR0 (hR u hu)
  nlinarith

/-- **[CCK17], Lemma D.1, conclusion from the component approximations.** In the setting of
`polySet_stackMat_subset_iInter_subset`, if the facet normals are unit vectors, `A = ⋂_q A_q` is
nonempty and lies in the Euclidean ball `{∑ⱼ wⱼ² ≤ R²}` ([CCK17]: `sup_{w ∈ A} ‖w‖ ≤ R`), then with
the support values `C'` of `Aᵐ = {V w ≤ C}`: `{V w ≤ C'} ⊆ A ⊆ {V w ≤ C' + γR}`, i.e. `A` is
approximated with precision `γR` by an `m`-generated set, `m = QM`. -/
theorem polySet_supportVal_subset_iInter_subset (A : Fin Q → Set (Fin p → ℝ))
    (v : Fin Q → Matrix (Fin M) (Fin p) ℝ)
    (c : Fin Q → Fin M → ℝ) (hv : ∀ q k, ∑ j, v q k j ^ 2 = 1) {γ R : ℝ} (hγ : 0 ≤ γ)
    (hR0 : 0 ≤ R) (hA : ∀ w ∈ ⋂ q, A q, ∑ j, w j ^ 2 ≤ R ^ 2) (hne : (⋂ q, A q).Nonempty)
    (happrox : ∀ q, polySet (v q) (c q) ⊆ A q ∧ A q ⊆ (1 + γ) • polySet (v q) (c q)) :
    polySet (stackMat v) (supportVal (stackMat v) (stackVec c)) ⊆ ⋂ q, A q ∧
      ⋂ q, A q ⊆ polySet (stackMat v)
        (fun r => supportVal (stackMat v) (stackVec c) r + γ * R) := by
  obtain ⟨h1, h2⟩ := polySet_stackMat_subset_iInter_subset A v c hγ happrox
  have hV : ∀ r, ∑ j, stackMat v r j ^ 2 = 1 := fun r =>
    hv (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  have hPne : (polySet (stackMat v) (stackVec c)).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨u, hu, -⟩ := h2 hw
    exact ⟨u, hu⟩
  obtain ⟨e, hsub⟩ := polySet_supportVal (stackMat v) (stackVec c) hV hR0
    (fun w hw => hA w (h1 hw)) hPne hγ
  exact ⟨e ▸ h1, h2.trans hsub⟩

/-- **Non-vacuity of `polySet_stackMat_subset_iInter_subset` and
`polySet_supportVal_subset_iInter_subset`.** Two distinct slabs, `{−1 ≤ w_{j₀} ≤ 1}` and
`{−2 ≤ w_{j₀} ≤ 2}` (`Q = 2`, rows `±e_{j₀}`), each approximated by itself (`γ = 0`); the
intersection lies in the ball of radius `R = 1` when `p = 1`. -/
example :
    let A : Fin 2 → Set (Fin 1 → ℝ) := fun q => polySet (slabMat 1 0) (fun _ => (q : ℝ) + 1)
    polySet (stackMat fun _ : Fin 2 => slabMat 1 0)
        (supportVal (stackMat fun _ : Fin 2 => slabMat 1 0)
          (stackVec fun q _ => (q : ℝ) + 1)) ⊆ ⋂ q, A q ∧
      ⋂ q, A q ⊆ polySet (stackMat fun _ : Fin 2 => slabMat 1 0)
        (fun r => supportVal (stackMat fun _ : Fin 2 => slabMat 1 0)
          (stackVec fun q _ => (q : ℝ) + 1) r + 0 * 1) := by
  intro A
  refine polySet_supportVal_subset_iInter_subset A (fun _ => slabMat 1 0) (fun q _ => (q : ℝ) + 1)
    (fun q k => by fin_cases k <;> simp [slabMat]) le_rfl zero_le_one ?_ ⟨0, ?_⟩
    fun _ => ⟨subset_rfl, by rw [add_zero, one_smul]⟩
  · intro w hw
    have h0 := mem_iInter.1 hw 0
    have hw0 : (slabMat 1 0 *ᵥ w) 0 ≤ ((0 : Fin 2) : ℝ) + 1 := h0 0
    have hw1 : (slabMat 1 0 *ᵥ w) 1 ≤ ((0 : Fin 2) : ℝ) + 1 := h0 1
    rw [slabMat_mulVec] at hw0 hw1
    norm_num at hw0 hw1
    simp only [Fin.sum_univ_one, one_pow]
    nlinarith
  · refine mem_iInter.2 fun q k => ?_
    rw [slabMat_mulVec]
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    simp only [Pi.zero_apply, mul_zero]
    linarith

end LemmaD1

/-! ### Remark 4.2 for the empirical bootstrap (Proposition 4.3) -/

section Remark42Prop43

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- `log(1/αₙ) ≤ 3 log(pn)` for `n ≥ 3`, `p ≥ 1`, `αₙ = n⁻¹ (log n)⁻²`. -/
lemma log_inv_bootstrapLevel_le_log_mul {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p) :
    Real.log (1 / bootstrapLevel n) ≤ 3 * Real.log (p * n) := by
  have h := (log_inv_bootstrapLevel_le hn).2
  have hn0 : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have : Real.log n ≤ Real.log (p * n) := Real.log_le_log hn0 (by nlinarith)
  linarith

/-- **[CCK17], Remark 4.2 ("similar conclusions also follow from other propositions"), for the
empirical bootstrap on rectangles (Proposition 4.3, case (E.1)).** On one probability space, let
`X^{(n)}₁, …, X^{(n)}ₙ` be data in `ℝ^{pₙ}` satisfying, for all large `n`, the hypotheses of
`HighDimBootstrap.empBootstrap_rect_of_expMoment` with fixed `b > 0`. Then almost surely, for all
large `n`, for all rectangles `[a, c]`,
`|P*(S^{X*} ∈ [a, c]) − P(B^{(n)}η ∈ [a, c])| ≤ C(b, 3) D_n^{(1)}`, `C = empBootConstExp b 3`.
The level `αₙ = n⁻¹ (log n)⁻²` is used, for which `log(1/αₙ) ≤ 3 log(pₙn)`
(`log_inv_bootstrapLevel_le_log_mul`), so the rate has no `α`-dependence. The bootstrap
probability is that of `HighDimBootstrap.ebMeasure` at the data (see `HighDimBootstrap`,
which also records how the library's proof avoids the false step `P(M̂_{n,Y}(φₙ) > 0) ≤ α/3`
of [CCK17], p. 2348). -/
theorem empBootstrap_rect_ae_of_expMoment {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) (Bn : ℕ → ℝ) {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧
      (∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 2 ∂P) ∧ 1 ≤ Bn n ∧
      (∀ i j, Integrable (fun ω => rexp (|X n i ω j| / Bn n)) P) ∧
      (∀ i j, ∫ ω, rexp (|X n i ω j| / Bn n) ∂P ≤ 2) ∧
      (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X n i ω j| ^ 3 ∂P ≤ Bn n) ∧
      (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 4 ∂P ≤ Bn n ^ 2)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ a c : Fin (p n) → ℝ,
      |(ebMeasure (fun i => X n i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi (κ n)).real {y | ∀ j, a j ≤ (B n *ᵥ y) j ∧ (B n *ᵥ y) j ≤ c j}|
        ≤ HighDimBootstrap.empBootConstExp b 3
          * HighDimBootstrap.cltRateExp n (p n) (Bn n) := by
  refine ae_eventually_of_summable summable_bootstrapLevel
    ((h.and (eventually_ge_atTop 3)).mono fun n hn => ?_)
  obtain ⟨⟨hp, hX, hind, h0, hB, hM1, hBn, hE1i, hE1, hM21, hM22⟩, hn3⟩ := hn
  have : NeZero n := ⟨by omega⟩
  have := ne_zero_of_one_le_log hp
  obtain ⟨hα, hαe⟩ := bootstrapLevel_mem hn3
  exact HighDimBootstrap.empBootstrap_rect_of_expMoment hX hind h0 _ hB hb hM1 hBn hE1i hE1 hM21
      hM22
    hp hα hαe (log_inv_bootstrapLevel_le_log_mul hn3
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne (p n))))

/-- A Rademacher design satisfies the `k = 1` part of (M.2) with `Bₙ = 2`. -/
lemma rademacher_design_third {n p : ℕ} {X : Fin n → Ω → Fin p → ℝ} (hn : 0 < n)
    (mp : ∀ i, MeasurePreserving (X i) P (Measure.pi fun _ : Fin p => rademacherReal)) :
    ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ 2 := by
  obtain ⟨hb, -, -, -, -, -⟩ := rademacher_design_facts mp
  intro j
  refine inv_mul_sum_le_of_forall_le hn fun i => ?_
  have hbd : ∀ᵐ ω ∂P, ‖|X i ω j| ^ 3‖ ≤ 1 := by
    filter_upwards [hb i] with ω hω
    have := (norm_le_pi_norm (X i ω) j).trans hω
    rw [Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs, abs_pow, abs_abs]
    exact pow_le_one₀ (abs_nonneg _) this
  have h := norm_integral_le_of_norm_le_const hbd
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (by norm_num))

/-- **Non-vacuity of `empBootstrap_rect_ae_of_expMoment`**: the first `n` vectors of one infinite
Rademacher sequence (`pₙ = p`, `log p ≥ 1`, `Σ = B = I`, `b = 1`, `Bₙ = 2`): almost surely,
for all large `n` and all rectangles,
`|P*(S^{X*} ∈ [a, c]) − P(η ∈ [a, c])| ≤ C(1, 3) D_n^{(1)}`. -/
theorem radSeq_empBootstrap_ae_of_expMoment (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᵐ ω ∂radSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a c : Fin p → ℝ,
      |(ebMeasure (fun i => radSeqVec n p i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
            ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ HighDimBootstrap.empBootConstExp 1 3 * HighDimBootstrap.cltRateExp n p 2 :=
  empBootstrap_rect_ae_of_expMoment (P := radSeqMeasure p) (κ := fun _ => Fin p) (p := fun _ => p)
    (fun n => radSeqVec n p) (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ => 2) one_pos (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨-, h0, -, -, -, -⟩ := rademacher_design_facts (measurePreserving_radSeqVec n p)
      obtain ⟨hB, hE1i, hE1, hM22, hM1⟩ :=
        rademacher_design_moments hn (measurePreserving_radSeqVec n p)
      exact ⟨hp, fun i => (measurePreserving_radSeqVec n p i).measurable, iIndepFun_radSeqVec n p,
        h0, hB, hM1, by norm_num, hE1i, hE1,
        rademacher_design_third hn (measurePreserving_radSeqVec n p), hM22⟩)

end Remark42Prop43

end HighDimFacetBootstrap
end EmpiricalProcess
