/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLTRectangles
import EmpiricalProcess.GaussianApproximation.NazarovCorollaries
import EmpiricalProcess.Maximal.Bernstein
import EmpiricalProcess.Probability.IndependentConditioning

/-!
# Multiplier and empirical bootstrap in high dimensions ([CCK17], §4)

Continuation of `EmpiricalProcess.GaussianApproximation.ComparisonMax` (Gaussian comparison and the
deterministic multiplier step) and `EmpiricalProcess.GaussianApproximation.CLTRectangles` (the CLT).
Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: §4.1 (`S_n^{eX} = n^{-1/2} ∑ eᵢ(Xᵢ − X̄)`,
`ρ^{MB}_n`, `Σ̂`, `Σ = n⁻¹ ∑ E XᵢXᵢᵀ`, Theorem 4.1), p. 2318; Remark 4.1 (`Δ_{n,r}`,
hyperrectangles), `D_n^{(1)}`, `D_{n,q}^{(2)}` and Proposition 4.1, p. 2319; Corollary 4.2,
p. 2320; §4.2 (`X*ᵢ`, `S_n^{X*}`, `ρ^{EB}_n`, `L̂ₙ`, `M̂_{n,X}`, `M̂_{n,Y}`) and Theorem 4.2,
pp. 2321–2322; Proposition 4.3, p. 2322; Lemmas E.1–E.5, pp. 2339–2340; proof of Theorem 4.1,
(38)–(39), p. 2342; proof of Proposition 4.1 (`Δ_{n,r} ≤ Δ^{(1)}_{n,r} + (Δ^{(2)}_{n,r})²`,
case (E.1)), pp. 2343–2344; proofs of Theorem 4.2 and Proposition 4.3, pp. 2347–2349; proof of
Corollary 5.1 (augmentation `x ↦ (x, −x)`), p. 2331.

## Main results

1. **Conditional law given the data** (`condExp_indicator_ae_eq_of_indepFun`,
   `condExp_multStat_ae_eq`): for data `D` independent of `e ∼ ν`,
   `ω ↦ ν{e' : (D ω, e') ∈ S}` is a version of `P((D, e) ∈ S | σ(D))`; for the Gaussian
   multiplier statistic `multStat x e = n^{-1/2} ∑ eᵢ(xᵢ − x̄) = M e` with `M Mᵀ = Σ̂`
   (`multStat_eq_mulVec`, `empCov_eq_mul_transpose`), so given the data `S^{eX}` is `N(0, Σ̂)`.
2. **Deterministic comparison on two-sided rectangles** (`abs_gaussian_twoSided_sub_le`,
   `abs_multStat_twoSided_sub_le`): `|P_e(a ≤ S^{eX} ≤ c) − P(a ≤ Bη ≤ c)| ≤ compRate b Δ (log 2p)
   ≤ C(b) Δ^{1/3} log^{2/3}(2p)` (for `log 2p ≥ 1`) whenever `max |Σ̂ⱼₖ − (BBᵀ)ⱼₖ| ≤ Δ` and
   `∑ₖ Bⱼₖ² ≥ b` ([CCK17], Remark 4.1). Unconditional (Nazarov's inequality is
   proved in the library).
3. **The Gaussian target** (`map_eq_map_mulVec_of_hasGaussianLaw`, `map_normSum_eq_map_mulVec`,
   `measureReal_normSum_rect_eq`): a centered Gaussian vector with second moments `BBᵀ` has the
   law of `Bη`; in particular `S^Y = n^{-1/2} ∑ Yᵢ` for independent centered Gaussian `Yᵢ`.
4. **Probability of the event `{Δ̂ ≤ Δₙ(α)}`** (`measure_empCov_dev_lt_le`,
   `one_sub_le_measureReal_empCov_dev`): from `Σ̂ − Σ = n⁻¹ ∑(XᵢXᵢᵀ − E XᵢXᵢᵀ) − X̄X̄ᵀ`
   (`empCov_eq`, `abs_empCov_sub_le`), a union bound and Bernstein's inequality for the
   coordinates and the pairwise products, `P(Δ̂ ≤ Δₙ(α)) ≥ 1 − α` with the explicit level
   `Δₙ(α) = covDevLevel n p M₁ v₁ M₂ v₂ α ≍ √(v₂ log(p²/α)/n) + M₂ log(p²/α)/n + (…)²`.
5. **Multiplier bootstrap with high probability** (`multiplierBootstrap_rect_gaussian_le`;
   [CCK17], Corollary 4.2, Bernstein form): on a measurable event `G` with `P(G) ≥ 1 − α`, for
   all rectangles, `|P_e(S^{eX} ∈ R) − P(Bη ∈ R)| ≤ compRate b Δₙ(α) (log 2p)`.
   With a CLT step (Corollary 4.2 + CLT, `multiplierBootstrap_rect_le`): if the CLT error of
   `S^X` against `Bη` is at most `ρ`, then on `G`,
   `|P(S^X ∈ R) − P_e(S^{eX} ∈ R)| ≤ ρ + compRate b Δₙ(α) (log 2p)`;
   `multiplierBootstrap_rect_prod_of_expMoment` instantiates `ρ` by Proposition 2.1 (E.1), deriving
   the coordinate Bernstein condition from (E.1) but assuming one for the products.
6. **Empirical bootstrap at fixed data** (`abs_empBootstrap_sub_multStat_le`,
   `abs_empBootstrap_sub_gaussian_le`; [CCK17], Theorem 4.2): on an explicit bootstrap space
   (`ebMeasure`: draws from the centered empirical law and `N(0, Σ̂)` copies), Theorem 2.1 applied
   given the data, with `L̂ₙ` and `M̂_{n,X} + 2M̂_{n,Y}`, plus the multiplier error.
7. **Non-vacuity** (`radGaussCopy_multiplierBootstrap`): Rademacher data (`Σ = B = I`, `b = 1`,
   `Bₘ = 2`, product Bernstein constants `M₂ = 1`, `v₂ = 2`) satisfy every hypothesis of
   `multiplierBootstrap_rect_prod_of_expMoment`, for all `n ≥ 1`, `log p ≥ 1`, `0 < α ≤ 1`;
   `pmOneData_empBootstrap`: two-point data `±(1, …, 1)` with `p ≥ 3` satisfy every hypothesis
   of `abs_empBootstrap_sub_gaussian_le`.

## Deviations and conventions (the library's own)

* **Conditional probabilities.** The bootstrap probabilities `P_e(·)` are computed under
  `gaussPi (Fin n)` with the data fixed; item 1 identifies them with conditional probabilities
  given the data when the multipliers are independent of it. For the empirical bootstrap the
  resampling is realized on the product space `ebMeasure x` for fixed data `x` (draws from the
  centered empirical law `n⁻¹ ∑ δ_{xᵢ − x̄}`, which is the law of `X*ᵢ − X̄` given the data); its
  identification with a conditional law given data on a joint space is not formalized.
* **Measurability.** The high-probability statements exhibit the measurable event
  `G = {max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| ≤ Δₙ(α)}` (`measurableSet_empCov_dev_le`) rather than the
  (uncountable) intersection over rectangles.
* **General lemmas** used here (conditioning on independent data, linear functionals on `ℝᵖ`,
  Bernstein's inequality for means, Bernstein's condition from boundedness or an exponential
  moment) are in `EmpiricalProcess.Probability.IndependentConditioning`.
* **Rectangles** are closed with finite endpoints, reduced to orthants in `ℝ^{2p}` by the
  augmentation of [CCK17], p. 2331, so the logarithm is `log(2p)` (assumed `≥ 1`). The
  paper-form results for endpoints in `[−∞, ∞]` are in
  `EmpiricalProcess.GaussianApproximation.RectExtended`
  (`multiplierBootstrap_rect_extRect_of_expMoment`,
  `multiplierBootstrap_rect_extRect_of_polyMoment`, `empBootstrap_rect_extRect_of_expMoment`,
  `empBootstrap_rect_extRect_of_polyMoment`).
* **The CLT step is a hypothesis-free parameter** in item 5: any bound `ρ` on the rectangle
  CLT error against `Bη` can be used (Theorem 2.1, Proposition 2.1 (E.1) or (E.2) from
  `GaussianApproximation.CLTRateApplications`/`HighDimCLT`, after `measureReal_normSum_rect_eq`).
* **The bound on `Δ̂`.** [CCK17] bound `E Δ^{(1)}_{n,r}` by Lemma E.1 (Lemma 8 of [CCK15]) and
  its deviation by Lemma E.2 (Adamczak's / Fuk–Nagaev-type inequalities), under (E.1) with a
  `ψ_{1/2}` bound for the products. Here a union bound over the `p² + p` entries and Bernstein's
  inequality (van der Vaart and Wellner, Lemma 2.2.10, proved in
  `EmpiricalProcess.Maximal.Bernstein`) are used instead; the hypotheses are Bernstein's moment
  conditions on `Xᵢⱼ` and on `XᵢⱼXᵢₖ`, which hold e.g. for bounded data
  (`bernsteinMoment_of_bounded`). The resulting level is `√(log(p/α)/n) + log(p/α)/n` (up to
  the constants `v`, `M`), comparable to [CCK17]'s `(Bₙ² log(pn) log²(1/α)/n)^{1/2}` in the
  regime where both apply. [CCK17]'s cases (E.1) and (E.2) for `Δ̂` (unbounded, only
  sub-exponential or `q`-th moment data, whose products need not satisfy Bernstein's
  condition) are covered in `EmpiricalProcess.GaussianApproximation.BootstrapMaximal`
  (`one_sub_le_measureReal_empCov_dev_of_expMoment`/`_of_polyMoment`,
  `multiplierBootstrap_rect_of_expMoment`/`_of_polyMoment`).
* **Constants** (`compRate`, `bernsteinLevel`, `covDevLevel`, `rectCLTConstExp`, `keyConst`,
  `stepC₁`, `stepC₂`) are the library's own; [CCK17] assert constants depending only on `b`.
* **Generality.** The data need not be centered in items 1–2; the multiplier comparison needs no
  lower bound on `Σ̂`; the empirical-bootstrap step assumes `Σ̂ⱼⱼ ≥ b` and `L ≥ L̂ₙ` at the fixed
  data (the event of [CCK17], Theorem 4.2) and no moment condition on the data-generating law.

## Not formalized

* Continued in `EmpiricalProcess.GaussianApproximation.BootstrapMaximal`: the high-probability
  bounds on `Δ̂` under (E.1)/(E.2) are proved there, by a truncation route rather than through
  Lemmas E.1–E.2, and so is the bound `minⱼ Σ̂ⱼⱼ ≥ b/2` on that event. The bounds on `L̂ₙ` and
  `M̂ₙ` and Proposition 4.3 itself (the empirical bootstrap with probability `1 − α`) are in
  `EmpiricalProcess.GaussianApproximation.BootstrapEmpirical` (`empBootstrap_rect_of_expMoment`,
  `empBootstrap_rect_of_polyMoment`), proved by truncation rather than through Lemmas E.3–E.4.
* Simple and sparsely convex sets (Theorem 4.1 for `A^{si}(a, d)`, Proposition 4.1,
  Corollary 4.1, Proposition 4.2) and the almost-sure version (Remark 4.2). Theorem 4.1 and
  Proposition 4.1 for polytope sandwiches are continued in
  `EmpiricalProcess.GaussianApproximation.CLTConvex` (`multStat_polySet_sub_le_of_cov`,
  `multStat_polySet_sub_le_of_cov_pad`, `multStat_polySet_sub_le`,
  `multiplierBootstrap_polySet_of_expMoment`, `multiplierBootstrap_polySet_of_polyMoment`);
  Corollary 4.1 and Remark 4.2 in `EmpiricalProcess.GaussianApproximation.BootstrapAlmostSure`.
  Proposition 4.2 is not formalized beyond its second case
  (`HighDimFacetBootstrap.multStat_thin_polySet_sub_le`).
-/

namespace EmpiricalProcess
namespace HighDimBootstrap

open MeasureTheory ProbabilityTheory Real Set GaussianComparison GaussianComparisonMax HighDimCLT
  HighDimCLTRate HighDimCLTRateApplications NazarovCorollaries
open scoped ENNReal NNReal Matrix Nat

/-! ### The multiplier statistic -/

section Multiplier

variable {n p : ℕ}

/-- The sample mean `X̄ⱼ = n⁻¹ ∑ᵢ Xᵢⱼ` ([CCK17], §4.1, p. 2318). -/
noncomputable def dataMean (x : Fin n → Fin p → ℝ) (j : Fin p) : ℝ := (n : ℝ)⁻¹ * ∑ i, x i j

/-- The centered data `Xᵢ − X̄`. -/
noncomputable def centeredData (x : Fin n → Fin p → ℝ) : Fin n → Fin p → ℝ :=
  fun i j => x i j - dataMean x j

/-- The Gaussian-multiplier statistic `S_n^{eX} = n^{-1/2} ∑ᵢ eᵢ (Xᵢ − X̄)` of [CCK17], §4.1,
p. 2318, as a function of the data `x` and the multipliers `e`. -/
noncomputable def multStat (x : Fin n → Fin p → ℝ) (e : Fin n → ℝ) : Fin p → ℝ :=
  fun j => (√n)⁻¹ * ∑ i, e i * centeredData x i j

/-- The empirical covariance `Σ̂ⱼₖ = n⁻¹ ∑ᵢ (Xᵢⱼ − X̄ⱼ)(Xᵢₖ − X̄ₖ)` ([CCK17], p. 2318). -/
noncomputable def empCov (x : Fin n → Fin p → ℝ) (j k : Fin p) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, centeredData x i j * centeredData x i k

lemma continuous_multStat :
    Continuous fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => multStat q.1 q.2 := by
  unfold multStat centeredData dataMean; fun_prop

lemma multStat_eq_mulVec (x : Fin n → Fin p → ℝ) (e : Fin n → ℝ) :
    multStat x e = multiplierMatrix (centeredData x) *ᵥ e := by
  funext j; rw [multiplierMatrix_mulVec]; rfl

lemma empCov_eq_mul_transpose (x : Fin n → Fin p → ℝ) (j k : Fin p) :
    empCov x j k = (multiplierMatrix (centeredData x)
      * (multiplierMatrix (centeredData x)).transpose) j k := by
  rw [multiplierMatrix_mul_transpose]; rfl

/-- `Σ̂ = n⁻¹ ∑ᵢ XᵢXᵢᵀ − X̄X̄ᵀ` ([CCK17], proof of Proposition 4.1, p. 2343). -/
lemma empCov_eq (x : Fin n → Fin p → ℝ) (j k : Fin p) :
    empCov x j k = (n : ℝ)⁻¹ * ∑ i, x i j * x i k - dataMean x j * dataMean x k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empCov, dataMean]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [empCov, centeredData, dataMean]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  field_simp
  ring

end Multiplier

/-! ### The multiplier statistic given the data -/

section MultiplierLaw

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **[CCK17], §4.1, p. 2318 ("conditional on `X₁ⁿ`, `S_n^{eX}` is centered Gaussian with
covariance `Σ̂`"), conditional-law part.** Let the data `D = (X₁, …, Xₙ)` and the multipliers
`e = (e₁, …, eₙ)` be independent with `e ∼ N(0, Iₙ)`. For every Borel `R ⊆ ℝᵖ`,
`ω ↦ P_e(S^{eX}(D(ω), e) ∈ R)` (the probability under `gaussPi (Fin n)` with the data fixed) is a
version of `P(S^{eX} ∈ R | X₁ⁿ)`. Together with `multStat_eq_mulVec` and
`empCov_eq_mul_transpose` this says that, given the data, `S^{eX} = M e` with `M Mᵀ = Σ̂`, so
its conditional law is centered Gaussian with covariance `Σ̂` (`isGaussian_map_mulVec`). -/
theorem condExp_multStat_ae_eq {D : Ω → Fin n → Fin p → ℝ} {e : Ω → Fin n → ℝ}
    (hD : Measurable D) (he : Measurable e) (hind : IndepFun D e P)
    (hlaw : P.map e = gaussPi (Fin n)) {R : Set (Fin p → ℝ)} (hR : MeasurableSet R) :
    (fun ω => (gaussPi (Fin n)).real {e' | multStat (D ω) e' ∈ R})
      =ᵐ[P] P[{ω | multStat (D ω) (e ω) ∈ R}.indicator (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap D inferInstance] :=
  condExp_indicator_ae_eq_of_indepFun (S := {q | multStat q.1 q.2 ∈ R}) hD he hind hlaw
    (continuous_multStat.measurable hR)

lemma measurableSet_rect (a c : Fin p → ℝ) :
    MeasurableSet {y : Fin p → ℝ | ∀ j, a j ≤ y j ∧ y j ≤ c j} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_le measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le (measurable_pi_apply j) measurable_const)

end MultiplierLaw

/-! ### Two-sided rectangles by augmentation -/

section Augment

variable {p : ℕ} {κ : Type*} [Fintype κ]

/-- The augmented matrix `[M; −M]`, so that `augMat M x = augVec (M x) = (Mx, −Mx)`
([CCK17], proof of Corollary 5.1, p. 2331). -/
def augMat (M : Matrix (Fin p) κ ℝ) : Matrix (Fin (p + p)) κ ℝ :=
  fun k l => augVec (fun j => M j l) k

lemma augMat_mulVec (M : Matrix (Fin p) κ ℝ) (x : κ → ℝ) :
    augMat M *ᵥ x = augVec (M *ᵥ x) := by
  ext k
  obtain ⟨j, σ, -, h⟩ := augVec_apply_eq (p := p) k
  rw [h, mulVec_apply_eq_sum, mulVec_apply_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by simp only [augMat, h]; ring

lemma augMat_mul_transpose_apply {k k' : Fin (p + p)} {j j' : Fin p} {σ σ' : ℝ}
    (hk : ∀ x : Fin p → ℝ, augVec x k = σ * x j) (hk' : ∀ x : Fin p → ℝ, augVec x k' = σ' * x j')
    (M : Matrix (Fin p) κ ℝ) :
    (augMat M * (augMat M).transpose) k k' = σ * σ' * (M * M.transpose) j j' := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, augMat, hk, hk', Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma abs_augMat_cov_sub_le {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ) {Δ : ℝ}
    (hΔ : ∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ) (k k' : Fin (p + p)) :
    |(augMat A * (augMat A).transpose) k k' - (augMat B * (augMat B).transpose) k k'| ≤ Δ := by
  obtain ⟨j, σ, hσ, h⟩ := augVec_apply_eq (p := p) k
  obtain ⟨j', σ', hσ', h'⟩ := augVec_apply_eq (p := p) k'
  rw [augMat_mul_transpose_apply h h', augMat_mul_transpose_apply h h', ← mul_sub, abs_mul,
    abs_mul, hσ, hσ', one_mul, one_mul]
  exact hΔ j j'

lemma sum_augMat_sq (B : Matrix (Fin p) κ ℝ) (k : Fin (p + p)) :
    ∃ j, ∑ l, augMat B k l ^ 2 = ∑ l, B j l ^ 2 := by
  obtain ⟨j, σ, hσ, h⟩ := augVec_apply_eq (p := p) k
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  refine ⟨j, Finset.sum_congr rfl fun l _ => ?_⟩
  simp only [augMat, h, mul_pow, hσ2, one_mul]

lemma augMat_rect_eq (M : Matrix (Fin p) κ ℝ) (a c : Fin p → ℝ) :
    {x : κ → ℝ | ∀ k, (augMat M *ᵥ x) k ≤ Fin.append c (-a) k}
      = {x | ∀ j, a j ≤ (M *ᵥ x) j ∧ (M *ᵥ x) j ≤ c j} := by
  ext x; simp only [mem_ofPred_eq, augMat_mulVec]; exact augVec_le_iff _ _ _

/-- The rate function of the comparison bound: with `ℓ = log(2p)`,
`compRate b Δ ℓ = (c₂/2 + c₁ + 2) (((√(2ℓ) + 2)/√b)² Δ ℓ)^{1/3}`, i.e. a constant depending only
on `b` times `Δ^{1/3} ℓ^{2/3}` for `ℓ ≥ 1` (the library's own explicit form of [CCK17]'s
`C Δ^{1/3} log^{2/3} p`, Remark 4.1, p. 2319). -/
noncomputable def compRate (b Δ ℓ : ℝ) : ℝ :=
  (stepC₂ / 2 + stepC₁ + 2) * (((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ) ^ (1 / 3 : ℝ)

/-- **Gaussian comparison on two-sided rectangles** ([CCK17], Remark 4.1, p. 2319, for
`A^{re}`; proof of Theorem 4.1, (38)–(39), p. 2342, with the augmentation of the proof of
Corollary 5.1, p. 2331): for centered Gaussian `X = Aξ`, `Y = Bη` in `ℝᵖ` with
`∑ₖ Bⱼₖ² ≥ b > 0`, `max_{j,k} |Σˣⱼₖ − Σʸⱼₖ| ≤ Δ` and `log(2p) ≥ 1`, for all `a, c`,
`|P(a ≤ X ≤ c) − P(a ≤ Y ≤ c)| ≤ compRate b Δ (log(2p))`. -/
theorem abs_gaussian_twoSided_sub_le [NeZero p] {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2) {Δ : ℝ}
    (hΔ : ∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ)
    (hlog : 1 ≤ Real.log (2 * p)) (a c : Fin p → ℝ) :
    |(gaussPi κ₁).real {x | ∀ j, a j ≤ (A *ᵥ x) j ∧ (A *ᵥ x) j ≤ c j}
        - (gaussPi κ₂).real {x | ∀ j, a j ≤ (B *ᵥ x) j ∧ (B *ᵥ x) j ≤ c j}|
      ≤ compRate b Δ (Real.log (2 * p)) := by
  have : NeZero (p + p) := ⟨by have := NeZero.ne p; omega⟩
  have hcast : ((p + p : ℕ) : ℝ) = 2 * p := by push_cast; ring
  have hvar' : ∀ k, b ≤ ∑ l, augMat B k l ^ 2 := fun k => by
    obtain ⟨j, hj⟩ := sum_augMat_sq B k; rw [hj]; exact hvar j
  have h := abs_gaussian_rect_sub_le_explicit (augMat A) (augMat B) hb hvar'
    (abs_augMat_cov_sub_le A B hΔ) (by rw [hcast]; exact hlog) (Fin.append c (-a))
  rw [augMat_rect_eq, augMat_rect_eq, hcast] at h
  exact h

/-- **Multiplier bootstrap on two-sided rectangles, deterministic step** ([CCK17], Theorem 4.1
with Remark 4.1, p. 2319; proof, (38)–(39), p. 2342). Fix data `x₁, …, xₙ ∈ ℝᵖ` and a centered
Gaussian target `Y = Bη` with `∑ₖ Bⱼₖ² ≥ b > 0`. If `max_{j,k} |Σ̂ⱼₖ − (BBᵀ)ⱼₖ| ≤ Δ`, with `Σ̂`
the empirical covariance of the centered data, and `log(2p) ≥ 1`, then for all `a, c`,
`|P_e(a ≤ S^{eX} ≤ c) − P(a ≤ Y ≤ c)| ≤ compRate b Δ (log(2p))`, where `P_e` is the law of
`e ∼ N(0, Iₙ)` with the data fixed (the conditional law given the data, by
`condExp_multStat_ae_eq`). -/
theorem abs_multStat_twoSided_sub_le [NeZero p] {n : ℕ} [DecidableEq κ]
    (x : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ) {b : ℝ} (hb : 0 < b)
    (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2) {Δ : ℝ}
    (hΔ : ∀ j k, |empCov x j k - (B * B.transpose) j k| ≤ Δ)
    (hlog : 1 ≤ Real.log (2 * p)) (a c : Fin p → ℝ) :
    |(gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat x e j ∧ multStat x e j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
      ≤ compRate b Δ (Real.log (2 * p)) := by
  have h := abs_gaussian_twoSided_sub_le (multiplierMatrix (centeredData x)) B hb hvar
    (fun j k => by rw [← empCov_eq_mul_transpose]; exact hΔ j k) hlog a c
  simpa only [← multStat_eq_mulVec] using h

end Augment

/-! ### Identifying the Gaussian target -/

section GaussianTarget

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For `Y = Bη` with `η` standard Gaussian, `Var L(Y) = ∑ⱼₖ cⱼ cₖ (BBᵀ)ⱼₖ`. -/
lemma variance_map_mulVec_strongDual {κ : Type*} [Fintype κ] (B : Matrix (Fin p) κ ℝ)
    (L : StrongDual ℝ (Fin p → ℝ)) :
    Var[L; (gaussPi κ).map fun x => B *ᵥ x] = ∑ j, ∑ k, L (fun i => if j = i then 1 else 0)
      * L (fun i => if k = i then 1 else 0) * (B * B.transpose) j k := by
  set c : Fin p → ℝ := fun j => L (fun i => if j = i then 1 else 0) with hc
  rw [variance_map L.continuous.aemeasurable (continuous_mulVec B).aemeasurable]
  set R : Matrix Unit κ ℝ := fun _ l => ∑ j, c j * B j l
  have e : (⇑L ∘ fun x => B *ᵥ x) = fun x => (R *ᵥ x) () := by
    funext x
    rw [Function.comp_apply, strongDual_apply_eq_sum L (B *ᵥ x), mulVec_apply_eq_sum]
    simp only [R, mulVec_apply_eq_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e, variance_mulVec_apply R ()]
  calc ∑ l, R () l ^ 2 = ∑ l, ∑ j, ∑ k, c j * B j l * (c k * B k l) := by
        simp only [R, sq, Finset.sum_mul_sum]
    _ = ∑ j, ∑ k, ∑ l, c j * B j l * (c k * B k l) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp only [Matrix.transpose_apply, c]; ring

/-- **A centered Gaussian vector is `Bη` in law**: if `U` has a Gaussian law, is centered, and
`E UⱼUₖ = (BBᵀ)ⱼₖ`, then the law of `U` is that of `Bη` with `η` standard Gaussian. -/
theorem map_eq_map_mulVec_of_hasGaussianLaw {κ : Type*} [Fintype κ] {U : Ω → Fin p → ℝ}
    (hU : HasGaussianLaw U P) (h0 : ∀ j, ∫ ω, U ω j ∂P = 0) (B : Matrix (Fin p) κ ℝ)
    (hcov : ∀ j k, ∫ ω, U ω j * U ω k ∂P = (B * B.transpose) j k) :
    P.map U = (gaussPi κ).map fun x => B *ᵥ x := by
  have hG1 := hU.isGaussian_map
  have hG2 := isGaussian_map_mulVec B
  have hm : ∀ j, MemLp (fun ω => U ω j) 2 P := fun j =>
    (hU.map_fun (ContinuousLinearMap.proj j)).memLp_two
  have hint1 : ∀ j, Integrable (fun x : Fin p → ℝ => x j) (P.map U) := fun j =>
    IsGaussian.integrable_dual (P.map U)
      (ContinuousLinearMap.proj j : (Fin p → ℝ) →L[ℝ] ℝ)
  have hint2 : ∀ j, Integrable (fun x : Fin p → ℝ => x j) ((gaussPi κ).map fun x => B *ᵥ x) :=
    fun j => IsGaussian.integrable_dual ((gaussPi κ).map fun x => B *ᵥ x)
      (ContinuousLinearMap.proj j : (Fin p → ℝ) →L[ℝ] ℝ)
  have h01 : ∀ j, ∫ x, x j ∂(P.map U) = 0 := fun j => by
    rw [integral_map hU.aemeasurable (continuous_apply j).aestronglyMeasurable]; exact h0 j
  apply Measure.ext_of_charFunDual
  funext L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, integral_complex_ofReal,
    integral_complex_ofReal,
    integral_strongDual_eq_zero _ hint1 h01, integral_strongDual_eq_zero _ hint2
      (integral_map_mulVec_coord B),
    variance_map_strongDual hU.aemeasurable hm h0, variance_map_mulVec_strongDual]
  simp only [hcov]

end GaussianTarget

/-! ### The law of `S^Y` -/

section NormSumLaw

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
lemma normSum_apply (Y : Fin n → Ω → Fin p → ℝ) (ω : Ω) (j : Fin p) :
    normSum Y ω j = (√n)⁻¹ * ∑ i, Y i ω j := by
  simp [normSum, Finset.sum_apply]

omit [IsProbabilityMeasure P] in
/-- `E[S^Y_j S^Y_k] = n⁻¹ ∑ᵢ E[YᵢⱼYᵢₖ]` for independent centered square-integrable `Yᵢ`. -/
lemma integral_normSum_mul_normSum {Y : Fin n → Ω → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hm : ∀ i j, MemLp (fun ω => Y i ω j) 2 P)
    (h0 : ∀ i j, ∫ ω, Y i ω j ∂P = 0) (j k : Fin p) :
    ∫ ω, normSum Y ω j * normSum Y ω k ∂P = (n : ℝ)⁻¹ * ∑ i, ∫ ω, Y i ω j * Y i ω k ∂P := by
  have hint : ∀ i i', Integrable (fun ω => Y i ω j * Y i' ω k) P := fun i i' =>
    (hm i j).integrable_mul (hm i' k)
  have hcross : ∀ i i', i ≠ i' → ∫ ω, Y i ω j * Y i' ω k ∂P = 0 := fun i i' h =>
    integral_mul_eq_zero_of_indepFun (hY i) (hY i') (hind.indepFun h) (h0 i) j k
  have hsq : (√(n : ℝ))⁻¹ * (√n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have e : (fun ω => normSum Y ω j * normSum Y ω k)
      = fun ω => (n : ℝ)⁻¹ * ∑ i, ∑ i', Y i ω j * Y i' ω k := by
    funext ω
    rw [normSum_apply, normSum_apply, mul_mul_mul_comm, hsq, Finset.sum_mul_sum]
  rw [e, integral_const_mul, integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun i' _ => hint i i']
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun i' _ => hint i i']
  exact Finset.sum_eq_single i (fun i' _ h => hcross i i' (Ne.symm h)) (by simp)

/-- **The law of `S^Y` is that of `Bη`.** If `Y₁, …, Yₙ` are independent centered Gaussian
vectors and `BBᵀ = n⁻¹ ∑ᵢ E[YᵢYᵢᵀ]`, then `S^Y = n^{-1/2} ∑ᵢ Yᵢ` has the law of `Bη`,
`η ∼ N(0, I)`. -/
theorem map_normSum_eq_map_mulVec {κ : Type*} [Fintype κ] {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (h0 : ∀ i j, ∫ ω, Y i ω j ∂P = 0) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k = (n : ℝ)⁻¹ * ∑ i, ∫ ω, Y i ω j * Y i ω k ∂P) :
    P.map (normSum Y) = (gaussPi κ).map fun x => B *ᵥ x := by
  have hm : ∀ i j, MemLp (fun ω => Y i ω j) 2 P := fun i j =>
    ((hG i).map_fun (ContinuousLinearMap.proj j)).memLp_two
  refine map_eq_map_mulVec_of_hasGaussianLaw
    (HighDimCLTGaussian.hasGaussianLaw_normalizedSum hind hG) (fun j => ?_) B
    (fun j k => by
      show ∫ ω, normSum Y ω j * normSum Y ω k ∂P = _
      rw [integral_normSum_mul_normSum hY hind hm h0, hB])
  show ∫ ω, normSum Y ω j ∂P = 0
  simp only [normSum_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hm i j).integrable one_le_two]
  simp [h0]

/-- Rectangle probabilities of `S^Y` are those of `Bη` (under the hypotheses of
`map_normSum_eq_map_mulVec`). -/
theorem measureReal_normSum_rect_eq {κ : Type*} [Fintype κ] {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (h0 : ∀ i j, ∫ ω, Y i ω j ∂P = 0) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k = (n : ℝ)⁻¹ * ∑ i, ∫ ω, Y i ω j * Y i ω k ∂P)
    (a c : Fin p → ℝ) :
    P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}
      = (gaussPi κ).real {x | ∀ j, a j ≤ (B *ᵥ x) j ∧ (B *ᵥ x) j ≤ c j} := by
  have h1 := map_measureReal_apply (μ := P) (measurable_normSum hY) (measurableSet_rect a c)
  have h2 := map_measureReal_apply (μ := gaussPi κ) (continuous_mulVec B).measurable
    (measurableSet_rect a c)
  rw [map_normSum_eq_map_mulVec hY hind hG h0 B hB, h2] at h1
  exact h1.symm

end NormSumLaw

/-! ### High-probability bound on `Δ̂` -/

section Deviation

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The population second-moment matrix `Σⱼₖ = n⁻¹ ∑ᵢ E[XᵢⱼXᵢₖ]` ([CCK17], p. 2318). -/
noncomputable def popCov (P : Measure Ω) (X : Fin n → Ω → Fin p → ℝ) (j k : Fin p) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j * X i ω k ∂P

omit [MeasurableSpace Ω] in
/-- `|Σ̂ⱼₖ − Sⱼₖ| ≤ |n⁻¹ ∑ᵢ xᵢⱼxᵢₖ − Sⱼₖ| + |x̄ⱼ| |x̄ₖ|` ([CCK17], proof of Proposition 4.1,
p. 2343: `Δ_{n,r} ≤ Δ^{(1)}_{n,r} + (Δ^{(2)}_{n,r})²`). -/
lemma abs_empCov_sub_le (x : Fin n → Fin p → ℝ) (S : Fin p → Fin p → ℝ) (j k : Fin p) :
    |empCov x j k - S j k|
      ≤ |(n : ℝ)⁻¹ * ∑ i, x i j * x i k - S j k| + |dataMean x j| * |dataMean x k| := by
  rw [empCov_eq, ← abs_mul]
  calc _ = |((n : ℝ)⁻¹ * ∑ i, x i j * x i k - S j k) - dataMean x j * dataMean x k| := by
        ring_nf
    _ ≤ _ := abs_sub _ _

/-- The deviation level `t(M, v, ℓ) = √(2vℓ/n) + 2Mℓ/n` at which Bernstein's tail
`exp(−n t²/(2(v + M t)))` is at most `e^{−ℓ}` (the library's own inversion). -/
noncomputable def bernsteinLevel (n : ℕ) (M v ℓ : ℝ) : ℝ := √(2 * v * ℓ / n) + 2 * M * ℓ / n

lemma bernsteinLevel_pos {M v ℓ : ℝ} (hn : 0 < n) (hM : 0 ≤ M) (hv : 0 < v) (hℓ : 0 < ℓ) :
    0 < bernsteinLevel n M v ℓ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold bernsteinLevel
  have : 0 < √(2 * v * ℓ / n) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma exp_bernstein_le {M v ℓ : ℝ} (hn : 0 < n) (hM : 0 ≤ M) (hv : 0 < v) (hℓ : 0 ≤ ℓ) :
    exp (-(1 / 2) * (n * bernsteinLevel n M v ℓ ^ 2 / (v + M * bernsteinLevel n M v ℓ)))
      ≤ exp (-ℓ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set a := √(2 * v * ℓ / n) with ha
  set t := bernsteinLevel n M v ℓ with ht
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : n * a ^ 2 = 2 * v * ℓ := by
    rw [ha, Real.sq_sqrt (by positivity)]; field_simp
  have hta : t = a + 2 * M * ℓ / n := rfl
  have hnt : n * t = n * a + 2 * M * ℓ := by rw [hta]; field_simp
  have ht0 : 0 ≤ t := by rw [hta]; positivity
  have hD : 0 < v + M * t := by nlinarith [mul_nonneg hM ht0]
  apply Real.exp_le_exp.2
  have key : 2 * ℓ * (v + M * t) ≤ n * t ^ 2 := by
    have h1 : n * t ^ 2 - 2 * ℓ * (v + M * t) = n * a * (t - a) := by
      have : n * t ^ 2 = t * (n * t) := by ring
      rw [this, hnt]; nlinarith [ha2]
    have h2 : 0 ≤ n * a * (t - a) := by
      have : t - a = 2 * M * ℓ / n := by rw [hta]; ring
      rw [this]; positivity
    linarith
  have : 2 * ℓ ≤ n * t ^ 2 / (v + M * t) := by rw [le_div_iff₀ hD]; linarith
  linarith

omit [IsProbabilityMeasure P] in
/-- **High-probability bound on `Δ̂` (Bernstein form).** Let `X₁, …, Xₙ` be independent centered
random vectors in `ℝᵖ` such that the coordinates `Xᵢⱼ` satisfy Bernstein's moment condition
with constants `(M₁, v₁)` and the products `XᵢⱼXᵢₖ` with `(M₂, v₂)`. Then for all `t₁, t₂ > 0`,
`P(max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| > t₁ + t₂²)
  ≤ 2p² e^{−n t₁²/(2(v₂ + M₂ t₁))} + 2p e^{−n t₂²/(2(v₁ + M₁ t₂))}`,
with `Σ = n⁻¹ ∑ᵢ E[XᵢXᵢᵀ]` (`popCov`). This is the role of [CCK17], Proof of Proposition 4.1,
pp. 2343–2344, with the union bound and Bernstein's inequality (van der Vaart and Wellner,
Lemma 2.2.10) in place of the maximal inequalities Lemmas E.1–E.2. -/
theorem measure_empCov_dev_lt_le (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    {M₁ v₁ M₂ v₂ : ℝ}
    (hmom₁ : ∀ j, ∀ m : ℕ, 2 ≤ m → ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ m ∂P ≤
      ENNReal.ofReal (m ! * M₁ ^ (m - 2) * v₁ / 2))
    (hmom₂ : ∀ j k, ∀ m : ℕ, 2 ≤ m →
      ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (m ! * M₂ ^ (m - 2) * v₂ / 2))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    P {ω | ∃ j k, t₁ + t₂ ^ 2 < |empCov (fun i => X i ω) j k - popCov P X j k|}
      ≤ ENNReal.ofReal (p ^ 2 * (2 * exp (-(1 / 2) * (n * t₁ ^ 2 / (v₂ + M₂ * t₁))))
        + p * (2 * exp (-(1 / 2) * (n * t₂ ^ 2 / (v₁ + M₁ * t₂))))) := by
  set c₂ := 2 * exp (-(1 / 2) * (n * t₁ ^ 2 / (v₂ + M₂ * t₁)))
  set c₁ := 2 * exp (-(1 / 2) * (n * t₂ ^ 2 / (v₁ + M₁ * t₂)))
  set A : Fin p → Fin p → Set Ω := fun j k =>
    {ω | t₁ < |(n : ℝ)⁻¹ * ∑ i, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂P)|}
  set D : Fin p → Set Ω := fun j =>
    {ω | t₂ < |(n : ℝ)⁻¹ * ∑ i, (X i ω j - ∫ ω', X i ω' j ∂P)|}
  have hA : ∀ j k, P (A j k) ≤ ENNReal.ofReal c₂ := fun j k =>
    measure_lt_abs_mean_sub_le hn (hind.comp (fun _ x => x j * x k) fun _ => by fun_prop)
      (fun i => by have := hX i; fun_prop) (hmom₂ j k) ht₁
  have hD : ∀ j, P (D j) ≤ ENNReal.ofReal c₁ := fun j =>
    measure_lt_abs_mean_sub_le hn (hind.comp (fun _ x => x j) fun _ => by fun_prop)
      (fun i => by have := hX i; fun_prop) (hmom₁ j) ht₂
  have hsub : {ω | ∃ j k, t₁ + t₂ ^ 2 < |empCov (fun i => X i ω) j k - popCov P X j k|}
      ⊆ (⋃ j, ⋃ k, A j k) ∪ ⋃ j, D j := by
    intro ω hω
    obtain ⟨j, k, hjk⟩ := hω
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨hA', hD'⟩ := hcon
    have e1 : (n : ℝ)⁻¹ * ∑ i, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂P)
        = (n : ℝ)⁻¹ * ∑ i, X i ω j * X i ω k - popCov P X j k := by
      rw [popCov, Finset.sum_sub_distrib, mul_sub]
    have e2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, (X i ω j - ∫ ω', X i ω' j ∂P)
        = dataMean (fun i => X i ω) j := fun j => by simp [h0, dataMean]
    have h1 : |(n : ℝ)⁻¹ * ∑ i, X i ω j * X i ω k - popCov P X j k| ≤ t₁ := by
      have := hA' j k; simp only [A, mem_ofPred_eq, not_lt, e1] at this; exact this
    have h2 : ∀ j, |dataMean (fun i => X i ω) j| ≤ t₂ := fun j => by
      have := hD' j; simp only [D, mem_ofPred_eq, not_lt, e2] at this; exact this
    have h3 := abs_empCov_sub_le (fun i => X i ω) (popCov P X) j k
    have h4 : |dataMean (fun i => X i ω) j| * |dataMean (fun i => X i ω) k| ≤ t₂ ^ 2 := by
      rw [sq]; exact mul_le_mul (h2 j) (h2 k) (abs_nonneg _) ht₂.le
    linarith
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  clear_value c₁ c₂
  have hfin : ENNReal.ofReal (p ^ 2 * c₂ + p * c₁)
      = (p : ℝ≥0∞) * ((p : ℝ≥0∞) * ENNReal.ofReal c₂) + (p : ℝ≥0∞) * ENNReal.ofReal c₁ := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, sq, mul_assoc]
  calc _ ≤ P ((⋃ j, ⋃ k, A j k) ∪ ⋃ j, D j) := measure_mono hsub
    _ ≤ P (⋃ j, ⋃ k, A j k) + P (⋃ j, D j) := measure_union_le _ _
    _ ≤ ∑ j, ∑ k, P (A j k) + ∑ j, P (D j) := by
        gcongr
        · exact (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun j _ => measure_iUnion_fintype_le _ _)
        · exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin p, ∑ _k : Fin p, ENNReal.ofReal c₂ + ∑ _j : Fin p, ENNReal.ofReal c₁ := by
        gcongr with j _ k _ j _
        · exact hA j k
        · exact hD j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact hfin.symm

omit [IsProbabilityMeasure P] in
/-- The covariance-deviation event `{max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| ≤ Δ}` is measurable. -/
lemma measurableSet_empCov_dev_le {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i))
    (Δ : ℝ) :
    MeasurableSet {ω | ∀ j k, |empCov (fun i => X i ω) j k - popCov P X j k| ≤ Δ} := by
  have hXv : Measurable fun ω (i : Fin n) => X i ω := Measurable.of_eval hX
  have hc : ∀ j k, Continuous fun x : Fin n → Fin p → ℝ =>
      |empCov x j k - popCov P X j k| := fun j k => by
    unfold empCov centeredData dataMean; fun_prop
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
    measurableSet_le ((hc j k).measurable.comp hXv) measurable_const

/-- The high-probability level `Δₙ(α) = t₁(α) + t₂(α)²` of `Δ̂` (the roles of `t₁`, `t₂` are
those of `measure_empCov_dev_lt_le`), with Bernstein levels
`t₁ = bernsteinLevel n M₂ v₂ (log(4p²/α))` (products) and
`t₂ = bernsteinLevel n M₁ v₁ (log(4p/α))` (means). The library's own explicit form;
compare [CCK17], p. 2344, where
`Δ̂ ≲ (n⁻¹ Bₙ² log(pn) log²(1/α))^{1/2}` with probability `1 − α/2` under (E.1). -/
noncomputable def covDevLevel (n p : ℕ) (M₁ v₁ M₂ v₂ α : ℝ) : ℝ :=
  bernsteinLevel n M₂ v₂ (Real.log (4 * p ^ 2 / α))
    + bernsteinLevel n M₁ v₁ (Real.log (4 * p / α)) ^ 2

/-- **The event `{Δ̂ ≤ Δₙ(α)}` has probability at least `1 − α`** (Bernstein form of
[CCK17], proof of Proposition 4.1, case (E.1), pp. 2343–2344, and Corollary 4.2, p. 2320):
under the hypotheses of `measure_empCov_dev_lt_le` with `M₁, M₂ ≥ 0`, `v₁, v₂ > 0`, `p ≥ 1` and
`0 < α ≤ 1`, `P(max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| ≤ covDevLevel n p M₁ v₁ M₂ v₂ α) ≥ 1 − α`. -/
theorem one_sub_le_measureReal_empCov_dev [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    {M₁ v₁ M₂ v₂ : ℝ} (hM₁ : 0 ≤ M₁) (hv₁ : 0 < v₁) (hM₂ : 0 ≤ M₂) (hv₂ : 0 < v₂)
    (hmom₁ : ∀ j, ∀ m : ℕ, 2 ≤ m → ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ m ∂P ≤
      ENNReal.ofReal (m ! * M₁ ^ (m - 2) * v₁ / 2))
    (hmom₂ : ∀ j k, ∀ m : ℕ, 2 ≤ m →
      ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (m ! * M₂ ^ (m - 2) * v₂ / 2))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real {ω | ∀ j k,
      |empCov (fun i => X i ω) j k - popCov P X j k| ≤ covDevLevel n p M₁ v₁ M₂ v₂ α} := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  set ℓ₁ := Real.log (4 * p ^ 2 / α)
  set ℓ₂ := Real.log (4 * p / α)
  have hℓ₂ : 0 < ℓ₁ := Real.log_pos (by rw [lt_div_iff₀ hα]; nlinarith)
  have hℓ₁ : 0 < ℓ₂ := Real.log_pos (by rw [lt_div_iff₀ hα]; nlinarith)
  set t₁ := bernsteinLevel n M₂ v₂ ℓ₁
  set t₂ := bernsteinLevel n M₁ v₁ ℓ₂
  have ht₂ := bernsteinLevel_pos hn hM₂ hv₂ hℓ₂
  have ht₁ := bernsteinLevel_pos hn hM₁ hv₁ hℓ₁
  set bad := {ω | ∃ j k, t₁ + t₂ ^ 2 < |empCov (fun i => X i ω) j k - popCov P X j k|}
  have hmeas : MeasurableSet bad := by
    have hXv : Measurable fun ω (i : Fin n) => X i ω := Measurable.of_eval hX
    have hc : ∀ j k, Continuous fun x : Fin n → Fin p → ℝ =>
        |empCov x j k - popCov P X j k| := fun j k => by
      unfold empCov centeredData dataMean; fun_prop
    simp only [bad, ofPred_exists]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
      measurableSet_lt measurable_const ((hc j k).measurable.comp hXv)
  have hbad := measure_empCov_dev_lt_le hn hX hind h0 hmom₁ hmom₂ ht₂ ht₁
  have he₂ := exp_bernstein_le hn hM₂ hv₂ hℓ₂.le
  have he₁ := exp_bernstein_le hn hM₁ hv₁ hℓ₁.le
  have hx₂ : rexp (-ℓ₁) = α / (4 * p ^ 2) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hx₁ : rexp (-ℓ₂) = α / (4 * p) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hbound : (p : ℝ) ^ 2 * (2 * exp (-(1 / 2) * (n * t₁ ^ 2 / (v₂ + M₂ * t₁))))
      + p * (2 * exp (-(1 / 2) * (n * t₂ ^ 2 / (v₁ + M₁ * t₂)))) ≤ α := by
    have hp0 : (0 : ℝ) < p := by linarith
    calc _ ≤ (p : ℝ) ^ 2 * (2 * (α / (4 * p ^ 2))) + p * (2 * (α / (4 * p))) := by
          rw [← hx₂, ← hx₁]; gcongr
      _ = α := by field_simp; ring
  have hbadR : P.real bad ≤ α := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hα.le (hbad.trans (ENNReal.ofReal_le_ofReal hbound))
  have hgood : {ω | ∀ j k, |empCov (fun i => X i ω) j k - popCov P X j k|
      ≤ covDevLevel n p M₁ v₁ M₂ v₂ α} = badᶜ := by
    ext ω; simp [bad, covDevLevel, t₂, t₁, ℓ₂, ℓ₁]
  rw [hgood, probReal_compl_eq_one_sub hmeas]
  linarith

end Deviation

/-! ### Assembly: the multiplier bootstrap for rectangles -/

section Assembly

variable {n p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [IsProbabilityMeasure P] in
/-- **The bootstrap error at fixed data** ([CCK17], proof of Theorem 4.1 and Corollary 4.2):
if the CLT error of `S^X` against the Gaussian target `Bη` on rectangles is at most `ρ`, then at
any data point `x` with `max_{j,k} |Σ̂ⱼₖ − (BBᵀ)ⱼₖ| ≤ Δ`,
`|P(a ≤ S^X ≤ c) − P_e(a ≤ S^{eX} ≤ c)| ≤ ρ + compRate b Δ (log(2p))` for all `a, c`. -/
theorem abs_rect_sub_multStat_le (X : Fin n → Ω → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ)
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2) {ρ : ℝ}
    (hCLT : ∀ a c : Fin p → ℝ,
      |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}| ≤ ρ)
    (x : Fin n → Fin p → ℝ) {Δ : ℝ} (hΔ : ∀ j k, |empCov x j k - (B * B.transpose) j k| ≤ Δ)
    (hlog : 1 ≤ Real.log (2 * p)) (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
        - (gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat x e j ∧ multStat x e j ≤ c j}|
      ≤ ρ + compRate b Δ (Real.log (2 * p)) := by
  have h1 := hCLT a c
  have h2 := abs_multStat_twoSided_sub_le x B hb hvar hΔ hlog a c
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- **[CCK17], Corollary 4.2, p. 2320, for hyperrectangles (Bernstein form)**: the multiplier
bootstrap approximates the Gaussian target with high probability. Let `X₁, …, Xₙ` be
independent centered random vectors in `ℝᵖ` and `B` a matrix with `BBᵀ = Σ = n⁻¹ ∑ᵢ E[XᵢXᵢᵀ]`
and `∑ₖ Bⱼₖ² ≥ b > 0`. If the coordinates and the products `XᵢⱼXᵢₖ` satisfy Bernstein's moment
condition with constants `(M₁, v₁)` and `(M₂, v₂)`, then for `0 < α ≤ 1` there is a measurable
event `G` (namely `{max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| ≤ Δₙ(α)}`) with `P(G) ≥ 1 − α` on which, for every
rectangle `[a, c]`, `|P_e(S^{eX} ∈ [a, c]) − P(Bη ∈ [a, c])| ≤ compRate b Δₙ(α) (log(2p))`,
`Δₙ(α) = covDevLevel n p M₁ v₁ M₂ v₂ α`. Here `P_e` is the law of the multipliers with the data
fixed, which is the conditional law given the data (`condExp_multStat_ae_eq`). Proof: Remark 4.1
(`abs_multStat_twoSided_sub_le`) on the event of `one_sub_le_measureReal_empCov_dev`. -/
theorem multiplierBootstrap_rect_gaussian_le (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2)
    {M₁ v₁ M₂ v₂ : ℝ} (hM₁ : 0 ≤ M₁) (hv₁ : 0 < v₁) (hM₂ : 0 ≤ M₂) (hv₂ : 0 < v₂)
    (hmom₁ : ∀ j, ∀ m : ℕ, 2 ≤ m → ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ m ∂P ≤
      ENNReal.ofReal (m ! * M₁ ^ (m - 2) * v₁ / 2))
    (hmom₂ : ∀ j k, ∀ m : ℕ, 2 ≤ m →
      ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (m ! * M₂ ^ (m - 2) * v₂ / 2))
    (hlog : 1 ≤ Real.log (2 * p)) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
        ≤ compRate b (covDevLevel n p M₁ v₁ M₂ v₂ α) (Real.log (2 * p)) :=
  ⟨_, measurableSet_empCov_dev_le hX _,
    one_sub_le_measureReal_empCov_dev hn hX hind h0 hM₁ hv₁ hM₂ hv₂ hmom₁ hmom₂ hα hα1,
    fun _ hω a c => abs_multStat_twoSided_sub_le _ B hb hvar
      (fun j k => by rw [hB]; exact hω j k) hlog a c⟩

/-- **[CCK17], Corollary 4.2 combined with a CLT step.** Under the hypotheses of
`multiplierBootstrap_rect_gaussian_le`, if moreover the CLT error of `S^X` against `Bη` on
rectangles is at most `ρ` (e.g. [CCK17], Proposition 2.1; see
`multiplierBootstrap_rect_prod_of_expMoment`), then on a measurable event `G` with `P(G) ≥ 1 − α`,
for every rectangle `[a, c]`,
`|P(S^X ∈ [a, c]) − P_e(S^{eX} ∈ [a, c])| ≤ ρ + compRate b Δₙ(α) (log(2p))`. -/
theorem multiplierBootstrap_rect_le (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2) {ρ : ℝ}
    (hCLT : ∀ a c : Fin p → ℝ,
      |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}| ≤ ρ)
    {M₁ v₁ M₂ v₂ : ℝ} (hM₁ : 0 ≤ M₁) (hv₁ : 0 < v₁) (hM₂ : 0 ≤ M₂) (hv₂ : 0 < v₂)
    (hmom₁ : ∀ j, ∀ m : ℕ, 2 ≤ m → ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ m ∂P ≤
      ENNReal.ofReal (m ! * M₁ ^ (m - 2) * v₁ / 2))
    (hmom₂ : ∀ j k, ∀ m : ℕ, 2 ≤ m →
      ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (m ! * M₂ ^ (m - 2) * v₂ / 2))
    (hlog : 1 ≤ Real.log (2 * p)) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |P.real {ω' | ∀ j, a j ≤ normSum X ω' j ∧ normSum X ω' j ≤ c j}
        - (gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}|
        ≤ ρ + compRate b (covDevLevel n p M₁ v₁ M₂ v₂ α) (Real.log (2 * p)) := by
  obtain ⟨G, hGm, hPG, hGb⟩ := multiplierBootstrap_rect_gaussian_le hn hX hind h0 B hB hb hvar
    hM₁ hv₁ hM₂ hv₂ hmom₁ hmom₂ hlog hα hα1
  refine ⟨G, hGm, hPG, fun ω hω a c => ?_⟩
  have h2 := hGb ω hω a c
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add (hCLT a c) h2)

/-- **[CCK17], Corollary 4.2 + Proposition 2.1 (E.1) for hyperrectangles.** Let
`X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` be independent, `Xᵢ` centered, `Yᵢ` centered Gaussian with the
covariance of `Xᵢ`, `Wᵢ =ᵈ Yᵢ` (the setting of `HighDimCLT.abs_rect_sub_le_of_expMoment`),
with (M.1) `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0`, (M.2) (`k = 1`) and (E.1) `E e^{|Xᵢⱼ|/Bₘ} ≤ 2`, and
`log p ≥ 1`. Let `B` be any matrix with `BBᵀ = Σ = n⁻¹ ∑ᵢ E[XᵢXᵢᵀ]`. Assume in addition that the
products `XᵢⱼXᵢₖ` satisfy Bernstein's moment condition with constants `(M₂, v₂)`. Then for
`0 < α ≤ 1` there is a measurable event `G` with `P(G) ≥ 1 − α` on which, for all rectangles,
`|P(S^X ∈ [a, c]) − P_e(S^{eX} ∈ [a, c])|
  ≤ C₁(b) (Bₘ² log⁷(pn)/n)^{1/6} + compRate b Δₙ(α) (log(2p))`,
the Proposition 2.1 rate plus the comparison rate at `Δₙ(α) = covDevLevel n p Bₘ (4Bₘ²) M₂ v₂ α`.
The coordinate Bernstein condition is derived from (E.1) (`bernsteinMoment_of_expMoment`), and
`∑ₖ Bⱼₖ² ≥ b` from (M.1).

**Strength of the hypotheses.** Bernstein's condition with fixed `(M₂, v₂)` on `XᵢⱼXᵢₖ` amounts to
a `ψ₁` (sub-exponential) bound on the products, which is stronger than what (E.1) gives (only
`ψ_{1/2}` for the products, [CCK17], p. 2343). So this theorem assumes (E.1) plus an extra tail
condition on the products; it holds e.g. for bounded or sub-Gaussian data, but does not cover
[CCK17]'s Corollary 4.2 under (E.1) alone. -/
theorem multiplierBootstrap_rect_prod_of_expMoment (hn : 0 < n) {X Y W : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bm : ℝ} (hBm : 0 < Bm) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ Bm)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bm)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bm) ∂P ≤ 2) (hp : 1 ≤ Real.log p)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {M₂ v₂ : ℝ} (hM₂ : 0 ≤ M₂) (hv₂ : 0 < v₂)
    (hmom₂ : ∀ j k, ∀ m : ℕ, 2 ≤ m →
      ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (m ! * M₂ ^ (m - 2) * v₂ / 2))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |P.real {ω' | ∀ j, a j ≤ normSum X ω' j ∧ normSum X ω' j ≤ c j}
        - (gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}|
        ≤ rectCLTConstExp b * (Bm ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + compRate b (covDevLevel n p Bm (4 * Bm ^ 2) M₂ v₂ α) (Real.log (2 * p)) := by
  have hindX : iIndepFun X P :=
    hind.precomp (g := fun i : Fin n => ((0 : Fin 3), i)) fun _ _ h => (Prod.ext_iff.1 h).2
  have hindY := iIndepFun_Y_of_vecXYW hind
  have hBY : ∀ j k, (B * B.transpose) j k = (n : ℝ)⁻¹ * ∑ i, ∫ ω, Y i ω j * Y i ω k ∂P :=
    fun j k => by rw [hB, popCov]; simp only [hYY]
  have hvar : ∀ j, b ≤ ∑ k, B j k ^ 2 := fun j => by
    have e : ∑ k, B j k ^ 2 = (B * B.transpose) j j := by
      rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, sq]
    rw [e, hB, popCov]
    simpa only [sq] using hM1 j
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hlog : 1 ≤ Real.log (2 * p) :=
    hp.trans (Real.log_le_log hp' (by linarith))
  refine multiplierBootstrap_rect_le hn hX hindX hX1 B hB hb hvar (fun a c => ?_) hBm.le
    (by positivity) hM₂ hv₂
    (fun j => bernsteinMoment_of_expMoment hBm (fun i => hE1i i j) (fun i => hE1 i j))
    hmom₂ hlog hα hα1
  rw [← measureReal_normSum_rect_eq hY hindY hG hY1 B hBY a c]
  exact abs_rect_sub_le_of_expMoment hX hY hW hind hG hlawW hX1 hY1 hYY hb hM1 hBm hM2 hE1i hE1 hp
    a c

end Assembly

/-! ### Non-vacuity -/

section Example

/-- **Non-vacuity of `multiplierBootstrap_rect_prod_of_expMoment`.** For Rademacher data `Xᵢ`
(i.i.d. `±1` coordinates, `Σ = I`, `B = I`), with Gaussian copies `Yᵢ`, `Wᵢ` as in
`HighDimCLTRateApplications.radGaussCopy_hypotheses`, every hypothesis of
`multiplierBootstrap_rect_prod_of_expMoment` is discharged (`b = 1`, `Bₘ = 2`, product Bernstein
constants `M₂ = 1`, `v₂ = 2`): for `n ≥ 1`, `log p ≥ 1` and `0 < α ≤ 1`, on a measurable event
of probability at least `1 − α`, for all rectangles,
`|P(S^X ∈ [a, c]) − P_e(S^{eX} ∈ [a, c])|
  ≤ C₁(1) (4 log⁷(pn)/n)^{1/6} + compRate 1 Δₙ(α) (log(2p))`. -/
theorem radGaussCopy_multiplierBootstrap (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a c : Fin p → ℝ,
      |(radGaussCopyMeasure n p).real {ω' | ∀ j, a j ≤ normSum (radGaussCopyVec n p 0) ω' j
          ∧ normSum (radGaussCopyVec n p 0) ω' j ≤ c j}
        - (gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat (fun i => radGaussCopyVec n p 0 i ω) e j
          ∧ multStat (fun i => radGaussCopyVec n p 0 i ω) e j ≤ c j}|
        ≤ rectCLTConstExp 1 * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + compRate 1 (covDevLevel n p 2 (4 * 2 ^ 2) 1 (2 * 1 ^ 2) α) (Real.log (2 * p)) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  set P := radGaussCopyMeasure n p
  set X := radGaussCopyVec n p 0
  have mp := measurePreserving_radGaussCopyVec n p
  have hbd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 1 := fun i =>
    (mp 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbdj : ∀ j i, ∀ᵐ ω ∂P, |X i ω j| ≤ 1 := fun j i => by
    filter_upwards [hbd i] with ω hω
    have := norm_le_pi_norm (X i ω) j
    rw [Real.norm_eq_abs] at this
    linarith
  have hbdjk : ∀ j k i, ∀ᵐ ω ∂P, |X i ω j * X i ω k| ≤ 1 := fun j k i => by
    filter_upwards [hbdj j i, hbdj k i] with ω h1 h2
    rw [abs_mul]
    nlinarith [abs_nonneg (X i ω j), abs_nonneg (X i ω k)]
  have hexp : ∀ i j, ∀ᵐ ω ∂P, ‖rexp (|X i ω j| / 2)‖ ≤ rexp (1 / 2) := fun i j => by
    filter_upwards [hbdj j i] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / 2)) P := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hexp i j)
  have hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / 2) ∂P ≤ 2 := fun i j => by
    have h := norm_integral_le_of_norm_le_const (hexp i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans exp_half_le_two)
  have rmean : ∫ t, t ∂rademacherReal = 0 := by rw [integral_rademacherReal]; ring
  have rvar : ∫ t, t ^ 2 ∂rademacherReal = 1 := by rw [integral_rademacherReal]; ring
  have hXX : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = if j = k then 1 else 0 := fun i j k => by
    have := integral_map (μ := P) (mp 0 i).measurable.aemeasurable
      (f := fun x : Fin p → ℝ => x j * x k) (by fun_prop)
    rw [(mp 0 i).map_eq, radGaussCopyLaw_zero, integral_coord_mul_pi _ rmean rvar] at this
    exact this.symm
  have hB : ∀ j k, ((1 : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ).transpose) j k
      = popCov P X j k := fun j k => by
    rw [popCov]
    simp only [hXX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    split_ifs <;> field_simp
  exact multiplierBootstrap_rect_prod_of_expMoment hn hX hY hW hind hG hlawW hX1 hY1 hYY one_pos hM1
    (by norm_num : (0 : ℝ) < 2) (fun j => (hL j).trans (by norm_num)) hE1i hE1 hp
    (1 : Matrix (Fin p) (Fin p) ℝ) hB zero_le_one (by norm_num)
    (fun j k => bernsteinMoment_of_bounded zero_le_one (hbdjk j k)) hα hα1

end Example

/-! ### The empirical bootstrap at fixed data (Theorem 4.2) -/

section EmpiricalBootstrap

variable {n p : ℕ}

/-- The empirical law of the centered data, `n⁻¹ ∑ᵢ δ_{xᵢ − x̄}`: the conditional law of
`Xᵢ* − X̄` for `Xᵢ*` drawn from the empirical distribution of the data ([CCK17], §4.2,
p. 2321). -/
noncomputable def centeredEmpLaw (x : Fin n → Fin p → ℝ) : Measure (Fin p → ℝ) :=
  ((n : ℝ≥0∞))⁻¹ • ∑ i, Measure.dirac (centeredData x i)

instance [NeZero n] (x : Fin n → Fin p → ℝ) : IsProbabilityMeasure (centeredEmpLaw x) := by
  constructor
  simp only [centeredEmpLaw, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)

lemma integral_centeredEmpLaw (x : Fin n → Fin p → ℝ) (f : (Fin p → ℝ) → ℝ) :
    ∫ y, f y ∂centeredEmpLaw x = (n : ℝ)⁻¹ * ∑ i, f (centeredData x i) := by
  rw [centeredEmpLaw, integral_smul_measure, integral_finsetSum_measure
    fun i _ => integrable_dirac (by simp)]
  simp [ENNReal.toReal_inv]

/-- The law `N(0, Σ̂)` of the multiplier statistic given the data. -/
noncomputable def multLaw (x : Fin n → Fin p → ℝ) : Measure (Fin p → ℝ) :=
  (gaussPi (Fin n)).map fun e => multiplierMatrix (centeredData x) *ᵥ e

instance (x : Fin n → Fin p → ℝ) : IsProbabilityMeasure (multLaw x) :=
  by unfold multLaw; infer_instance

/-- The law of block `a` on the bootstrap space: `centeredEmpLaw x` for `a = 0`, `N(0, Σ̂)` for
`a = 1, 2`. -/
noncomputable def ebLaw (x : Fin n → Fin p → ℝ) (a : Fin 3) : Measure (Fin p → ℝ) :=
  if a = 0 then centeredEmpLaw x else multLaw x

instance [NeZero n] (x : Fin n → Fin p → ℝ) (a : Fin 3) : IsProbabilityMeasure (ebLaw x a) := by
  unfold ebLaw; split_ifs <;> infer_instance

/-- The bootstrap space: `3n` independent vectors, the `n` bootstrap draws `Xᵢ* − x̄` and two
blocks of `n` independent `N(0, Σ̂)` vectors (the Gaussian copies of the proof of Theorem 2.1,
applied conditionally on the data as in [CCK17], proof of Theorem 4.2, p. 2347). -/
noncomputable def ebMeasure (x : Fin n → Fin p → ℝ) : Measure (Fin 3 × Fin n → Fin p → ℝ) :=
  Measure.pi fun k => ebLaw x k.1

instance [NeZero n] (x : Fin n → Fin p → ℝ) : IsProbabilityMeasure (ebMeasure x) := by
  unfold ebMeasure; infer_instance

/-- The `i`-th vector of block `a` on the bootstrap space. -/
def ebVec (a : Fin 3) (i : Fin n) (ω : Fin 3 × Fin n → Fin p → ℝ) : Fin p → ℝ := ω (a, i)

lemma measurePreserving_ebVec [NeZero n] (x : Fin n → Fin p → ℝ) (a : Fin 3) (i : Fin n) :
    MeasurePreserving (ebVec a i) (ebMeasure x) (ebLaw x a) :=
  measurePreserving_eval (fun k : Fin 3 × Fin n => ebLaw x k.1) (a, i)

/-- `E[(Mξ)ⱼ(Mξ)ₖ] = (MMᵀ)ⱼₖ` for `ξ` standard Gaussian on `ℝ^m`. -/
lemma integral_mulVec_mul_mulVec {m : ℕ} (M : Matrix (Fin p) (Fin m) ℝ) (j k : Fin p) :
    ∫ ξ, (M *ᵥ ξ) j * (M *ᵥ ξ) k ∂gaussPi (Fin m) = (M * M.transpose) j k := by
  have hG := isGaussian_gaussPi (κ := Fin m)
  have hm : ∀ l, MemLp (fun ξ : Fin m → ℝ => ξ l) 2 (gaussPi (Fin m)) := fun l =>
    IsGaussian.memLp_dual _ (ContinuousLinearMap.proj l : (Fin m → ℝ) →L[ℝ] ℝ) 2 (by simp)
  have hint : ∀ l l', Integrable (fun ξ : Fin m → ℝ => M j l * M k l' * (ξ l * ξ l'))
      (gaussPi (Fin m)) := fun l l' => ((hm l).integrable_mul (hm l')).const_mul _
  have e : (fun ξ : Fin m → ℝ => (M *ᵥ ξ) j * (M *ᵥ ξ) k)
      = fun ξ => ∑ l, ∑ l', M j l * M k l' * (ξ l * ξ l') := by
    funext ξ
    rw [mulVec_apply_eq_sum, mulVec_apply_eq_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
  rw [e, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hint l l']
  simp only [fun l => integral_finsetSum _ fun l' (_ : l' ∈ Finset.univ) => hint l l',
    integral_const_mul]
  simp only [integral_coord_mul_pi (p := m) (gaussianReal 0 1) integral_id_gaussianReal
    integral_sq_gaussianReal_std, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.mul_apply, Matrix.transpose_apply]

/-- **[CCK17], Theorem 4.2, p. 2321, CLT step at fixed data (abstract empirical bootstrap
theorem, against the multiplier law).** Fix data `x₁, …, xₙ ∈ ℝᵖ` (`n ≥ 1`) with
`Σ̂ⱼⱼ ≥ b > 0` for all `j` and `L ≥ L̂ₙ = maxⱼ n⁻¹ ∑ᵢ |xᵢⱼ − x̄ⱼ|³`, and `log p ≥ 1`. On the
bootstrap space `ebMeasure x`, the draws `Xᵢ* − x̄` (block `0`) are i.i.d. from the centered
empirical law, so `S^{X*} = n^{-1/2} ∑ᵢ (Xᵢ* − x̄)` has the conditional law of [CCK17]'s
empirical-bootstrap statistic. Then for all `a, c`,
`|P*(a ≤ S^{X*} ≤ c) − P_e(a ≤ S^{eX} ≤ c)|
  ≤ 5K'² ((L'² log⁷ p/n)^{1/6} + (M̂_{n,X}(φₙ) + 2 M̂_{n,Y}(φₙ))/L')`
with the constants of `abs_rect_sub_le_rate_gaussCopy` (`L' = (1 + 12√3) L`,
`K' = 8 keyConst((√2 + 2)/√b)`, `φₙ = K'⁻¹ (L'² log⁴ p/n)^{-1/6}`); the tail term is `tailSum`
of the bootstrap draws and of `N(0, Σ̂)` vectors, i.e. [CCK17]'s `M̂_{n,X}(φₙ) + 2M̂_{n,Y}(φₙ)`. -/
theorem abs_empBootstrap_sub_multStat_le [NeZero n] [NeZero p] (x : Fin n → Fin p → ℝ)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ empCov x j j) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData x i j| ^ 3 ≤ L) (hp : 1 ≤ Real.log p)
    (a c : Fin p → ℝ) :
    |(ebMeasure x).real {ω | ∀ j, a j ≤ normSum (ebVec 0) ω j ∧ normSum (ebVec 0) ω j ≤ c j}
      - (gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat x e j ∧ multStat x e j ≤ c j}|
      ≤ 5 * (8 * keyConst ((√2 + 2) / √b)) ^ 2
      * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + tailSum (ebMeasure x) (ebVec 0) (ebVec 1) (ebVec 1) (8 * keyConst ((√2 + 2) / √b)
            * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
          / ((1 + 12 * √3) * L)) := by
  set P := ebMeasure x
  set M := multiplierMatrix (centeredData x)
  have mp := measurePreserving_ebVec x
  have hint : ∀ a i {g : (Fin p → ℝ) → ℝ}, Continuous g →
      ∫ ω, g (ebVec a i ω) ∂P = ∫ y, g y ∂(ebLaw x a) := by
    intro a i g hg
    rw [← (mp a i).map_eq, integral_map (mp a i).measurable.aemeasurable
      hg.aestronglyMeasurable]
  have law0 : ebLaw x 0 = centeredEmpLaw x := by simp [ebLaw]
  have law1 : ebLaw x 1 = multLaw x := by simp [ebLaw]
  have law2 : ebLaw x 2 = multLaw x := by simp [ebLaw]
  have hmult : ∀ {g : (Fin p → ℝ) → ℝ}, Continuous g →
      ∫ y, g y ∂multLaw x = ∫ e, g (M *ᵥ e) ∂gaussPi (Fin n) := fun hg => by
    rw [multLaw, integral_map (continuous_mulVec _).aemeasurable hg.aestronglyMeasurable]
  have hX : ∀ i, Measurable (ebVec (n := n) (p := p) 0 i) := fun i => (mp 0 i).measurable
  have hY : ∀ i, Measurable (ebVec (n := n) (p := p) 1 i) := fun i => (mp 1 i).measurable
  have hW : ∀ i, Measurable (ebVec (n := n) (p := p) 2 i) := fun i => (mp 2 i).measurable
  have hind : iIndepFun (fun k : Fin 3 × Fin n =>
      ![ebVec (n := n) (p := p) 0, ebVec 1, ebVec 2] k.1 k.2) P := by
    have e : (fun k : Fin 3 × Fin n => ![ebVec (n := n) (p := p) 0, ebVec 1, ebVec 2] k.1 k.2)
        = fun k (ω : Fin 3 × Fin n → Fin p → ℝ) => id (ω k) := by
      funext k ω
      obtain ⟨a, i⟩ := k
      fin_cases a <;> rfl
    rw [e]
    exact iIndepFun_pi (μ := fun k : Fin 3 × Fin n => ebLaw x k.1)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have hG : ∀ i, HasGaussianLaw (ebVec (n := n) (p := p) 1 i) P := fun i =>
    ⟨(hY i).aemeasurable, by rw [(mp 1 i).map_eq, law1]; exact isGaussian_map_mulVec M⟩
  have hlawW : ∀ i, P.map (ebVec 2 i) = P.map (ebVec 1 i) := fun i => by
    rw [(mp 2 i).map_eq, (mp 1 i).map_eq, law1, law2]
  have hcd : ∀ j, ∑ i, centeredData x i j = 0 := fun j => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [centeredData, dataMean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hX3 : ∀ i, Integrable (fun ω => ‖ebVec (n := n) (p := p) 0 i ω‖ ^ 3) P := fun i => by
    have := (mp 0 i).integrable_comp_of_integrable (g := fun y : Fin p → ℝ => ‖y‖ ^ 3)
      (by
        rw [law0, centeredEmpLaw]
        exact (integrable_finsetSum_measure.2 fun i _ => integrable_dirac (by simp)).smul_measure
          (by simp [NeZero.ne n]))
    exact this
  have hX1 : ∀ i j, ∫ ω, ebVec (n := n) (p := p) 0 i ω j ∂P = 0 := fun i j => by
    rw [hint 0 i (g := fun y => y j) (by fun_prop), law0, integral_centeredEmpLaw, hcd, mul_zero]
  have hY1 : ∀ i j, ∫ ω, ebVec (n := n) (p := p) 1 i ω j ∂P = 0 := fun i j => by
    rw [hint 1 i (g := fun y => y j) (by fun_prop), law1]
    exact integral_map_mulVec_coord M j
  have hYY : ∀ i j k, ∫ ω, ebVec (n := n) (p := p) 1 i ω j * ebVec 1 i ω k ∂P
      = ∫ ω, ebVec 0 i ω j * ebVec 0 i ω k ∂P := fun i j k => by
    rw [hint 1 i (g := fun y => y j * y k) (by fun_prop),
      hint 0 i (g := fun y => y j * y k) (by fun_prop), law1, law0, integral_centeredEmpLaw,
      hmult (g := fun y => y j * y k) (by fun_prop), integral_mulVec_mul_mulVec,
      ← empCov_eq_mul_transpose]
    rfl
  have hsum : ∀ (f : Fin p → ℝ), (n : ℝ)⁻¹ * ∑ _i : Fin n, (n : ℝ)⁻¹ * f 0 = (n : ℝ)⁻¹ * f 0 :=
    fun f => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n), one_mul]
  have hM1' : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, ebVec (n := n) (p := p) 0 i ω j ^ 2 ∂P :=
    fun j => by
      have e : ∀ i, ∫ ω, ebVec (n := n) (p := p) 0 i ω j ^ 2 ∂P = empCov x j j := fun i => by
        rw [hint 0 i (g := fun y => y j ^ 2) (by fun_prop), law0, integral_centeredEmpLaw]
        simp only [empCov, sq]
      simp only [e]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n), one_mul]
      exact hM1 j
  have hL' : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |ebVec (n := n) (p := p) 0 i ω j| ^ 3 ∂P ≤ L :=
    fun j => by
      have e : ∀ i, ∫ ω, |ebVec (n := n) (p := p) 0 i ω j| ^ 3 ∂P
          = (n : ℝ)⁻¹ * ∑ i, |centeredData x i j| ^ 3 := fun i => by
        rw [hint 0 i (g := fun y => |y j| ^ 3) (by fun_prop), law0, integral_centeredEmpLaw]
      simp only [e]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n), one_mul]
      exact hL j
  have hindY : iIndepFun (ebVec (n := n) (p := p) 1) P := iIndepFun_Y_of_vecXYW hind
  have hBY : ∀ j k, (M * M.transpose) j k
      = (n : ℝ)⁻¹ * ∑ i, ∫ ω, ebVec (n := n) (p := p) 1 i ω j * ebVec 1 i ω k ∂P :=
    fun j k => by
      have e : ∀ i, ∫ ω, ebVec (n := n) (p := p) 1 i ω j * ebVec 1 i ω k ∂P
          = (M * M.transpose) j k := fun i => by
        rw [hint 1 i (g := fun y => y j * y k) (by fun_prop), law1,
          hmult (g := fun y => y j * y k) (by fun_prop), integral_mulVec_mul_mulVec]
      simp only [e]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n), one_mul]
  have h := abs_rect_sub_le_rate_gaussCopy hX hY hW hind hG hlawW hX3 hX1 hY1 hYY hb hM1' hL'
    hp a c
  rw [measureReal_normSum_rect_eq hY hindY hG hY1 M hBY a c] at h
  simp only [M] at h
  simpa only [← multStat_eq_mulVec] using h

/-- **[CCK17], Theorem 4.2, p. 2321 (abstract empirical bootstrap theorem), against a Gaussian
target.** In the setting of `abs_empBootstrap_sub_multStat_le`, if moreover `Y = Bη` with
`∑ₖ Bⱼₖ² ≥ b' > 0`, `max_{j,k} |Σ̂ⱼₖ − (BBᵀ)ⱼₖ| ≤ Δ` and `log(2p) ≥ 1`, then for all `a, c`,
`|P*(a ≤ S^{X*} ≤ c) − P(a ≤ Y ≤ c)|` is at most the bound of
`abs_empBootstrap_sub_multStat_le` plus `compRate b' Δ (log(2p))`, the multiplier-bootstrap
error of Remark 4.1 (this is [CCK17]'s `ρ^{EB}_n ≤ ρ^{MB}_n + …`). -/
theorem abs_empBootstrap_sub_gaussian_le [NeZero n] [NeZero p] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (x : Fin n → Fin p → ℝ)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ empCov x j j) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData x i j| ^ 3 ≤ L) (hp : 1 ≤ Real.log p)
    (B : Matrix (Fin p) κ ℝ) {b' : ℝ} (hb' : 0 < b') (hvar : ∀ j, b' ≤ ∑ k, B j k ^ 2) {Δ : ℝ}
    (hΔ : ∀ j k, |empCov x j k - (B * B.transpose) j k| ≤ Δ)
    (hlog : 1 ≤ Real.log (2 * p)) (a c : Fin p → ℝ) :
    |(ebMeasure x).real {ω | ∀ j, a j ≤ normSum (ebVec 0) ω j ∧ normSum (ebVec 0) ω j ≤ c j}
      - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
      ≤ 5 * (8 * keyConst ((√2 + 2) / √b)) ^ 2
      * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + tailSum (ebMeasure x) (ebVec 0) (ebVec 1) (ebVec 1) (8 * keyConst ((√2 + 2) / √b)
            * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
          / ((1 + 12 * √3) * L))
        + compRate b' Δ (Real.log (2 * p)) := by
  have h1 := abs_empBootstrap_sub_multStat_le x hb hM1 hL hp a c
  have h2 := abs_multStat_twoSided_sub_le x B hb' hvar hΔ hlog a c
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- The two-point data set `x₁ = (1, …, 1)`, `x₂ = −x₁` in `ℝᵖ`. -/
def pmOneData (p : ℕ) : Fin 2 → Fin p → ℝ := fun i _ => if i = 0 then 1 else -1

lemma centeredData_pmOneData (p : ℕ) (i : Fin 2) (j : Fin p) :
    centeredData (pmOneData p) i j = pmOneData p i j := by
  simp [centeredData, dataMean, pmOneData, Fin.sum_univ_two]

lemma empCov_pmOneData (p : ℕ) (j k : Fin p) : empCov (pmOneData p) j k = 1 := by
  simp only [empCov, centeredData_pmOneData, Fin.sum_univ_two, pmOneData]
  norm_num

/-- **Non-vacuity of `abs_empBootstrap_sub_gaussian_le`** (hence of
`abs_empBootstrap_sub_multStat_le`). For `n = 2`, the data `x₁ = (1, …, 1)`, `x₂ = −x₁` and
`p ≥ 3`, every hypothesis holds with `b = L = 1` (`x̄ = 0`, `Σ̂ⱼₖ = 1`, `L̂ₙ = 1`), target
`B = I` (`b' = 1`) and `Δ = 1` (`|Σ̂ⱼₖ − δⱼₖ| ≤ 1`). -/
theorem pmOneData_empBootstrap (p : ℕ) [NeZero p] (hp : 3 ≤ p) (a c : Fin p → ℝ) :
    |(ebMeasure (pmOneData p)).real
        {ω | ∀ j, a j ≤ normSum (ebVec 0) ω j ∧ normSum (ebVec 0) ω j ≤ c j}
      - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
          ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
      ≤ 5 * (8 * keyConst ((√2 + 2) / √1)) ^ 2
      * ((((1 + 12 * √3) * 1) ^ 2 * Real.log p ^ 7 / (2 : ℕ)) ^ (1 / 6 : ℝ)
        + tailSum (ebMeasure (pmOneData p)) (ebVec 0) (ebVec 1) (ebVec 1)
            (8 * keyConst ((√2 + 2) / √1)
            * (((1 + 12 * √3) * 1) ^ 2 * Real.log p ^ 4 / (2 : ℕ)) ^ (1 / 6 : ℝ))⁻¹
          / ((1 + 12 * √3) * 1))
        + compRate 1 1 (Real.log (2 * p)) := by
  have hlogp := one_le_log_of_three_le hp
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  refine abs_empBootstrap_sub_gaussian_le (pmOneData p) one_pos
    (fun j => (empCov_pmOneData p j j).ge) (fun j => ?_) hlogp
    (1 : Matrix (Fin p) (Fin p) ℝ) one_pos (fun j => by simp [Matrix.one_apply])
    (fun j k => ?_) (hlogp.trans (Real.log_le_log hp' (by linarith))) a c
  · simp only [centeredData_pmOneData, Fin.sum_univ_two, pmOneData]
    norm_num
  · rw [empCov_pmOneData, Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply]
    split_ifs <;> norm_num

end EmpiricalBootstrap

end HighDimBootstrap
end EmpiricalProcess
