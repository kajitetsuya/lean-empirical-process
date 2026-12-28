/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLTConvexTrunc
import EmpiricalProcess.Probability.LogConcaveGaussian

/-!
# Corollaries 3.1 and 4.1 of [CCK17] for log-concave designs

Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: definition of log-concave measures (compact
sets) and Corollary 3.1, p. 2316; Corollary 4.1, p. 2320; Remark 4.2, pp. 2319–2320; proof of
Corollary 3.1 (Borell's inequality, [CCK17]'s references [11], Lemma 3.1, and [28],
Appendix III), p. 2335.

`EmpiricalProcess.GaussianApproximation.BootstrapAlmostSure` states Corollaries 3.1 and 4.1 under
`HighDimFacetBootstrap.PsiOneL2Bound P Z c` (`‖uᵀZ‖_{ψ₁} ≤ c ‖uᵀZ‖_{L²}` for all `u`), the
consequence of log-concavity that [CCK17] take from Borell's lemma. Here that hypothesis is
proved for every log-concave law with the explicit constant `c = 20`, and the corollaries are
restated with log-concavity itself as the hypothesis.

## Main results

* `psiOneL2Bound_of_isLogConcaveMeasure`: if the law of `Z` is log-concave
  (`LogConcave.IsLogConcaveMeasure`, the definition of [CCK17], p. 2316), then
  `PsiOneL2Bound P Z 20`. No moment assumption: square integrability follows from
  log-concavity. `psiOneL2Bound_of_hasGaussianLaw`: every Gaussian vector.
* **Corollary 3.1** (`simpleConvex_sub_le_of_isLogConcave`), **Corollary 4.1**
  (`multiplierBootstrap_of_isLogConcave`) and **Remark 4.2 for Corollary 4.1**
  (`multiplierBootstrap_of_isLogConcave_ae`) for centered log-concave `Xᵢ` with covariance
  eigenvalues in `[k₁, k₂]`, with constants `logConcaveConstExp a d k₁ k₂ 20` and
  `logConcaveFacetBootConst a d k₁ k₂ 20`, depending only on `a, d, k₁, k₂`. This matches [CCK17]
  for Corollary 4.1; for Corollary 3.1 [CCK17] list the constant as depending on `a, b, d, k₁, k₂`,
  an apparent misprint, since `b` (the (M.1') level of Proposition 3.1) is not a parameter of
  Corollary 3.1, where it is replaced by `k₁`.
* **Non-vacuity** with standard Gaussian data (log-concave, identity covariance, `k₁ = k₂ = 1`):
  `gaussTriple_simpleConvex_of_isLogConcave`, `gaussTriple_multiplierBootstrap_of_isLogConcave`
  (independent standard Gaussian `Xᵢ`, `Yᵢ`, `Wᵢ`, `gaussTripleMeasure`) and
  `gaussSeq_multiplierBootstrap_of_isLogConcave_ae` (one infinite i.i.d. standard Gaussian
  sequence, `gaussSeqMeasure`). `gaussian_design_facts` collects the design facts.

## Method

Borell's lemma (`LogConcave.IsLogConcaveMeasure.measureReal_lt_abs_le`) applied to the slab
`{|uᵀx| ≤ a}` with `θ = P(|uᵀZ| ≤ a) ≥ 24/25` gives `P(|uᵀZ| > (k+1)a) ≤ 4^{-(k+2)}` and hence
`E e^{|uᵀZ|/(4a)} ≤ 3/2` (`LogConcave.IsLogConcaveMeasure.integrable_exp_abs_div`). First a
large `a` gives square integrability of `uᵀZ`; then, for `C ≥ 20 (E(uᵀZ)²)^{1/2}`, Chebyshev's
inequality with `a = C/4` gives `θ ≥ 24/25`.

## Deviations and conventions

* **Log-concavity** is the measure form of [CCK17], p. 2316, for compact sets (the weakest
  form); it is assumed for the law `P ∘ Xᵢ⁻¹` of each `Xᵢ`. No density is assumed.
* **Constant.** [CCK17] (citing Borell and Milman–Schechtman) state the `ψ₁` bound with an
  unspecified universal `c`; here `c = 20`.
* The remaining conventions (eigenvalue bounds as quadratic-form bounds, `n ≥ 1`, rates written
  as sixth roots) are those of `HighDimFacetBootstrap.simpleConvex_sub_le_logConcave` and
  `HighDimFacetBootstrap.multiplierBootstrap_logConcave`.

## Not formalized

* Here log-concavity of each law is a hypothesis. Gaussian laws are log-concave
  (`LogConcave.isLogConcaveMeasure_of_isGaussian`, via Ehrhard's inequality); by the
  Prékopa–Leindler inequality (`EmpiricalProcess.Probability.PrekopaLeindler`) so are laws with
  log-concave Lebesgue densities and uniform laws on convex sets, and
  `EmpiricalProcess.GaussianApproximation.LogConcaveDensity` restates the corollaries for them.
-/

namespace EmpiricalProcess
namespace HighDimLogConcave

open MeasureTheory ProbabilityTheory Real Set Filter HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimCLTConvex HighDimBootstrapConvex
  GaussianComparison GaussianComparisonMax HighDimFacetBootstrap HighDimCLTConvexTrunc LogConcave
open scoped ENNReal NNReal Matrix Topology

/-! ### Borell's lemma gives the `ψ₁`–`L²` comparison -/

section PsiOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

/-- `x ↦ uᵀx` as a linear functional. -/
private def dotLin (u : Fin p → ℝ) : (Fin p → ℝ) →ₗ[ℝ] ℝ where
  toFun x := u ⬝ᵥ x
  map_add' x y := dotProduct_add u x y
  map_smul' c x := dotProduct_smul c u x

/-- **Borell's lemma in `ψ₁` form ([CCK17], proof of Corollary 3.1, p. 2335).** If the law of
the random vector `Z` is log-concave, then `PsiOneL2Bound P Z 20`: for every `u` and every
`C > 0` with `C ≥ 20 (E(uᵀZ)²)^{1/2}`, `e^{|uᵀZ|/C}` is integrable and `E e^{|uᵀZ|/C} ≤ 2`
(in fact `≤ 3/2`). No moment assumption is made. -/
theorem psiOneL2Bound_of_isLogConcaveMeasure {Z : Ω → Fin p → ℝ} (hZ : AEMeasurable Z P)
    (h : IsLogConcaveMeasure (P.map Z)) : PsiOneL2Bound P Z 20 := by
  intro u C hC hcC
  set μ := P.map Z with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set f := dotLin u
  have hfc : Continuous fun x : Fin p → ℝ => u ⬝ᵥ x := by simp only [dotProduct]; fun_prop
  have hf : Measurable f := hfc.measurable
  have hint : ∀ g : ℝ → ℝ, Continuous g → ∫ ω, g (u ⬝ᵥ Z ω) ∂P = ∫ x, g (f x) ∂μ :=
    fun g hg => by
      show _ = ∫ x, g (u ⬝ᵥ x) ∂(P.map Z)
      exact (integral_map hZ (f := fun x => g (u ⬝ᵥ x))
        (hg.comp hfc).aestronglyMeasurable).symm
  have hintg : ∀ g : ℝ → ℝ, Continuous g →
      (Integrable (fun x => g (f x)) μ ↔ Integrable (fun ω => g (u ⬝ᵥ Z ω)) P) := fun g hg =>
    integrable_map_measure (hg.comp hfc).aestronglyMeasurable hZ
  have hmeas : ∀ r : ℝ, MeasurableSet {x | |f x| ≤ r} := fun r =>
    measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  -- square integrability, from a large slab
  obtain ⟨a₀, ha₀, hθ₀⟩ : ∃ a : ℝ, 0 < a ∧ 24 / 25 ≤ μ.real {x | |f x| ≤ a} := by
    set S : ℕ → Set (Fin p → ℝ) := fun n => {x | |f x| ≤ (n : ℝ) + 1}
    have hmono : Monotone S := fun m n hmn x hx => by
      simp only [S, mem_ofPred_eq] at hx ⊢
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    have hU : (⋃ n, S n) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |f x|
      exact ⟨n, by simp only [S, mem_ofPred_eq]; linarith⟩
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU, measure_univ] at hlim
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).1 (ENNReal.ofReal (24 / 25))
      (ENNReal.ofReal_lt_one.2 (by norm_num))).exists
    refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hn.le
  have h0 := h.integrable_exp_abs_div f hf ha₀ hθ₀
  have hsq : Integrable (fun x => f x ^ 2) μ := by
    have := integrable_abs_pow_of_exp hf (by positivity : (0 : ℝ) < 4 * a₀) h0.1 2
    simpa only [sq_abs] using this
  -- Chebyshev at `a = C/4`
  set s2 := ∫ ω, (u ⬝ᵥ Z ω) ^ 2 ∂P
  have hs2 : s2 = ∫ x, f x ^ 2 ∂μ := hint (fun t => t ^ 2) (continuous_pow 2)
  have hs2nn : 0 ≤ s2 := integral_nonneg fun _ => sq_nonneg _
  have hs2C : s2 ≤ (C / 20) ^ 2 := by
    have h1 : √s2 ≤ C / 20 := by rw [le_div_iff₀ (by norm_num)]; linarith
    calc s2 = (√s2) ^ 2 := (sq_sqrt hs2nn).symm
      _ ≤ (C / 20) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h1 2
  set a := C / 4 with ha_def
  have ha : 0 < a := by positivity
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg (f x)) hsq
    (a ^ 2)
  have htail : μ.real {x | a < |f x|} ≤ 1 / 25 := by
    have hsub : {x | a < |f x|} ⊆ {x | a ^ 2 ≤ f x ^ 2} := fun x hx => by
      simp only [mem_ofPred_eq] at hx ⊢
      nlinarith [abs_nonneg (f x), sq_abs (f x)]
    have h1 : μ.real {x | a < |f x|} ≤ μ.real {x | a ^ 2 ≤ f x ^ 2} := measureReal_mono hsub
    have h2 : a ^ 2 * μ.real {x | a ^ 2 ≤ f x ^ 2} ≤ (C / 20) ^ 2 := hmk.trans (hs2 ▸ hs2C)
    have ha2 : a ^ 2 = 25 * (C / 20) ^ 2 := by rw [ha_def]; ring
    have hpos : 0 < (C / 20) ^ 2 := by positivity
    rw [ha2] at h2
    have h3 : μ.real {x | a ^ 2 ≤ f x ^ 2} ≤ 1 / 25 := by
      by_contra hlt
      push Not at hlt
      nlinarith
    linarith
  have hθ : 24 / 25 ≤ μ.real {x | |f x| ≤ a} := by
    have hc : {x | |f x| ≤ a} = {x | a < |f x|}ᶜ := by ext x; simp [not_lt]
    have hm : MeasurableSet {x | a < |f x|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
    rw [hc, probReal_compl_eq_one_sub hm]
    linarith
  have h1 := h.integrable_exp_abs_div f hf ha hθ
  have h4a : 4 * a = C := by rw [ha_def]; ring
  rw [h4a] at h1
  refine ⟨(hintg (fun t => rexp (|t| / C)) (by fun_prop)).1 h1.1, ?_⟩
  rw [hint (fun t => rexp (|t| / C)) (by fun_prop)]
  linarith [h1.2]

/-- **Gaussian vectors satisfy `PsiOneL2Bound` with `c = 20`** (Gaussian laws are log-concave,
`LogConcave.isLogConcaveMeasure_of_isGaussian`). -/
theorem psiOneL2Bound_of_hasGaussianLaw {Z : Ω → Fin p → ℝ} (h : HasGaussianLaw Z P) :
    PsiOneL2Bound P Z 20 := by
  have := h.isGaussian_map
  exact psiOneL2Bound_of_isLogConcaveMeasure h.aemeasurable
    (isLogConcaveMeasure_of_isGaussian _)

end PsiOne

/-! ### Corollaries 3.1 and 4.1 of [CCK17] for log-concave laws -/

section Corollaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

/-- **[CCK17], Corollary 3.1, p. 2316 (simple convex sets, log-concave distributions).** Let
`X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` be as in `HighDimCLTConvex.simpleConvex_sub_le_of_expMoment` (`Xᵢ`
centered, `Yᵢ` centered Gaussian with the covariance of `Xᵢ`, `Wᵢ =ᵈ Yᵢ`, all `3n` vectors
independent), `n ≥ 1`, `log p ≥ 1`. Assume that each `Xᵢ` has a log-concave law and that the
eigenvalues of `E XᵢXᵢᵀ` lie in `[k₁, k₂]`, `k₁ > 0`, in the form
`k₁ ‖u‖² ≤ E (uᵀXᵢ)² ≤ k₂ ‖u‖²`. Then for every `A` with
`{v w ≤ c'} ⊆ A ⊆ {v w ≤ c' + a/n}` for a polytope with `1 ≤ m ≤ (pn)^d` unit facet normals,
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C n^{-1/6} log^{7/6}(pn)` with
`C = logConcaveConstExp a d k₁ k₂ 20`, depending only on `a, d, k₁, k₂`. -/
theorem simpleConvex_sub_le_of_isLogConcave {a d : ℝ} (ha : 0 ≤ a)
    (v : Matrix (Fin m) (Fin p) ℝ) (hv : ∀ k, ∑ j, v k j ^ 2 = 1)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hn : 0 < n) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hLC : ∀ i, IsLogConcaveMeasure (P.map (X i))) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hlow₁ : ∀ i (u : Fin p → ℝ), k₁ * ∑ j, u j ^ 2 ≤ ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    (hup₂ : ∀ i (u : Fin p → ℝ), ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P ≤ k₂ * ∑ j, u j ^ 2)
    {A : Set (Fin p → ℝ)} {c' : Fin m → ℝ}
    (hlow : polySet v c' ⊆ A) (hup : A ⊆ polySet v (fun k => c' k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ logConcaveConstExp a d k₁ k₂ 20 * (Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
  simpleConvex_sub_le_logConcave ha v hv hm0 hmd hn hp hX hY hW hind hG hlawW hX1 hY1 hYY
    (fun i => psiOneL2Bound_of_isLogConcaveMeasure (hX i).aemeasurable (hLC i)) hk₁ hlow₁ hup₂
    hlow hup

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK17], Corollary 4.1, p. 2320 (multiplier bootstrap for simple convex sets with
log-concave distributions).** Let `X₁, …, Xₙ` (`n ≥ 1`) be independent centered random vectors in
`ℝᵖ` (`log p ≥ 1`) with log-concave laws, `B` any matrix with `BBᵀ = Σ`, and assume
`k₁ ‖u‖² ≤ E (uᵀXᵢ)² ≤ k₂ ‖u‖²` (`k₁ > 0`) and that the facet normals of the class are the unit
rows of `V ∈ ℝ^{M×p}`, `M ≤ (pn)^d`. Then for `α ∈ (0, e⁻¹)` there is a measurable event `G`
with `P(G) ≥ 1 − α` on which, for all `a ≥ 0`, all `σ : Fin m → Fin M` with `1 ≤ m ≤ (pn)^d` and
all `A` with `{V_σ w ≤ c'} ⊆ A ⊆ {V_σ w ≤ c' + a/n}`,
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C n^{-1/6} log^{5/6}(pn) log^{1/3}(1/α)`,
`C = logConcaveFacetBootConst a d k₁ k₂ 20`. -/
theorem multiplierBootstrap_of_isLogConcave (hp : 1 ≤ Real.log p) (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    (hLC : ∀ i, IsLogConcaveMeasure (P.map (X i))) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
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
        ≤ logConcaveFacetBootConst a d k₁ k₂ 20
          * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 / n) ^ (1 / 6 : ℝ) :=
  multiplierBootstrap_logConcave hp hn hX hind h0 B hB
    (fun i => psiOneL2Bound_of_isLogConcaveMeasure (hX i).aemeasurable (hLC i)) hk₁ hlow₁ hup₂
    V hV hMd hα hαe

omit [Fintype κ] [DecidableEq κ] in
/-- **[CCK17], Remark 4.2, for Corollary 4.1 with log-concave designs.** On one probability
space, let `X^{(n)}₁, …, X^{(n)}ₙ` satisfy, for all large `n`, the hypotheses of
`multiplierBootstrap_of_isLogConcave` with fixed `k₁ > 0`, `k₂`, `d`, facet matrices `V^{(n)}`
with `Mₙ ≤ (pₙn)^d` unit rows, and summable levels `αₙ ∈ (0, e⁻¹)`. Then almost surely, for all
large `n`, for every `a ≥ 0`, every selection of `1 ≤ m ≤ (pₙn)^d` facets and every `A`
sandwiched as in Corollary 4.1,
`|P_e(S^{eX} ∈ A) − P(B^{(n)}η ∈ A)| ≤ C (log⁵(pₙn) log²(1/αₙ)/n)^{1/6}`,
`C = logConcaveFacetBootConst a d k₁ k₂ 20`. -/
theorem multiplierBootstrap_of_isLogConcave_ae {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    [∀ n, DecidableEq (κ n)] {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) {k₁ k₂ d : ℝ} (hk₁ : 0 < k₁) {M : ℕ → ℕ}
    (V : ∀ n, Matrix (Fin (M n)) (Fin (p n)) ℝ) (α : ℕ → ℝ) (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧
      (∀ i, IsLogConcaveMeasure (P.map (X n i))) ∧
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
        ≤ logConcaveFacetBootConst a d k₁ k₂ 20
          * (Real.log (p n * n) ^ 5 * Real.log (1 / α n) ^ 2 / n) ^ (1 / 6 : ℝ) :=
  multiplierBootstrap_logConcave_ae X B hk₁ V α hsum (h.mono fun n hn => by
    obtain ⟨hp, hX, hind, h0, hB, hLC, hlow₁, hup₂, hV, hMd, hα, hαe⟩ := hn
    exact ⟨hp, hX, hind, h0, hB,
      fun i => psiOneL2Bound_of_isLogConcaveMeasure (hX i).aemeasurable (hLC i), hlow₁, hup₂,
      hV, hMd, hα, hαe⟩)

end Corollaries

/-! ### Gaussian designs -/

section GaussianDesign

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {X : Fin n → Ω → Fin p → ℝ}

/-- **Facts about a standard Gaussian design**: if each `Xᵢ` has law `N(0, I_p)`
(`MeasurePreserving` onto `gaussPi (Fin p)`), then each law is log-concave,
`E Xᵢⱼ = 0`, `E XᵢⱼXᵢₖ = 1{j = k}`, `E (uᵀXᵢ)² = ‖u‖²`, and for `n ≥ 1`, `I Iᵀ = Σ`. -/
theorem gaussian_design_facts (hn : 0 < n)
    (mp : ∀ i, MeasurePreserving (X i) P (gaussPi (Fin p))) :
    (∀ i, IsLogConcaveMeasure (P.map (X i))) ∧ (∀ i j, ∫ ω, X i ω j ∂P = 0) ∧
    (∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = if j = k then 1 else 0) ∧
    (∀ i (u : Fin p → ℝ), ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P = ∑ j, u j ^ 2) ∧
    (∀ j k, ((1 : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ).transpose) j k
      = popCov P X j k) := by
  have : IsGaussian (gaussPi (Fin p)) := isGaussian_gaussPi
  have hX : ∀ i, Measurable (X i) := fun i => (mp i).measurable
  have hLC : ∀ i, IsLogConcaveMeasure (P.map (X i)) := fun i => by
    rw [(mp i).map_eq]; exact isLogConcaveMeasure_of_isGaussian _
  have hmean : ∀ i j, ∫ ω, X i ω j ∂P = 0 := fun i j => by
    have := integral_map (μ := P) (mp i).measurable.aemeasurable
      (f := fun x : Fin p → ℝ => x j) (continuous_apply j).aestronglyMeasurable
    rw [(mp i).map_eq, integral_coord_pi _ integral_id_gaussianReal] at this
    exact this.symm
  have hXX : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = if j = k then 1 else 0 := fun i j k => by
    have := integral_map (μ := P) (mp i).measurable.aemeasurable
      (f := fun x : Fin p → ℝ => x j * x k) (by fun_prop)
    rw [(mp i).map_eq, integral_coord_mul_pi _ integral_id_gaussianReal
      integral_sq_gaussianReal_std] at this
    exact this.symm
  have hX2 : ∀ i j, MemLp (fun ω => X i ω j) 2 P := fun i j =>
    memLp_two_of_psiOneL2Bound (hX i)
      (psiOneL2Bound_of_isLogConcaveMeasure (hX i).aemeasurable (hLC i)) j
  have hdot : ∀ i (u : Fin p → ℝ), ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P = ∑ j, u j ^ 2 := fun i u => by
    have e := integral_mulVec_mul (P := P) (Z := X i) (Matrix.of fun (_ : Fin 1) j => u j)
      (hX2 i) 0 0
    have h1 : ∀ ω, (u ⬝ᵥ X i ω) ^ 2 = ((Matrix.of fun (_ : Fin 1) j => u j) *ᵥ X i ω) 0
        * ((Matrix.of fun (_ : Fin 1) j => u j) *ᵥ X i ω) 0 := fun ω => by rw [sq]; rfl
    simp_rw [h1, e, hXX]
    simp [mul_ite, sq]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨hLC, hmean, hXX, hdot, fun j k => ?_⟩
  rw [popCov]
  simp only [hXX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply]
  split_ifs <;> field_simp

/-- The product law of `3n` independent standard Gaussian vectors `(Xᵢ)`, `(Yᵢ)`, `(Wᵢ)` in
`ℝᵖ`, on `Fin 3 × Fin n → ℝᵖ`. -/
noncomputable def gaussTripleMeasure (n p : ℕ) : Measure (Fin 3 × Fin n → Fin p → ℝ) :=
  Measure.pi fun _ : Fin 3 × Fin n => gaussPi (Fin p)

instance (n p : ℕ) : IsProbabilityMeasure (gaussTripleMeasure n p) := by
  unfold gaussTripleMeasure; infer_instance

/-- The `i`-th vector of block `a` (`a = 0`: `Xᵢ`; `a = 1`: `Yᵢ`; `a = 2`: `Wᵢ`). -/
def gaussTripleVec (n p : ℕ) (a : Fin 3) (i : Fin n) (ω : Fin 3 × Fin n → Fin p → ℝ) :
    Fin p → ℝ :=
  ω (a, i)

lemma measurePreserving_gaussTripleVec (n p : ℕ) (a : Fin 3) (i : Fin n) :
    MeasurePreserving (gaussTripleVec n p a i) (gaussTripleMeasure n p) (gaussPi (Fin p)) :=
  measurePreserving_eval (fun _ : Fin 3 × Fin n => gaussPi (Fin p)) (a, i)

/-- The independence and law hypotheses of Corollary 3.1 for the Gaussian triple design. -/
lemma gaussTriple_hypotheses (n p : ℕ) :
    let P := gaussTripleMeasure n p
    let X := gaussTripleVec n p 0
    let Y := gaussTripleVec n p 1
    let W := gaussTripleVec n p 2
    (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧ (∀ i, Measurable (W i)) ∧
    iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P ∧ iIndepFun X P ∧
    (∀ i, HasGaussianLaw (Y i) P) ∧ (∀ i, P.map (W i) = P.map (Y i)) ∧
    (∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P) := by
  intro P X Y W
  have mp := measurePreserving_gaussTripleVec n p
  have hall : iIndepFun (fun (k : Fin 3 × Fin n) (ω : Fin 3 × Fin n → Fin p → ℝ) => ω k) P :=
    iIndepFun_pi (μ := fun _ : Fin 3 × Fin n => gaussPi (Fin p)) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have e : (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2)
      = fun k (ω : Fin 3 × Fin n → Fin p → ℝ) => ω k := by
    funext k ω
    obtain ⟨a, i⟩ := k
    fin_cases a <;> rfl
  refine ⟨fun i => (mp 0 i).measurable, fun i => (mp 1 i).measurable,
    fun i => (mp 2 i).measurable, by rw [e]; exact hall, ?_, fun i => ?_, fun i => ?_,
    fun i j k => ?_⟩
  · exact hall.precomp (g := fun i : Fin n => ((0 : Fin 3), i)) fun i i' h => by
      simpa using h
  · refine ⟨(mp 1 i).measurable.aemeasurable, ?_⟩
    rw [(mp 1 i).map_eq]
    exact isGaussian_gaussPi
  · rw [(mp 2 i).map_eq, (mp 1 i).map_eq]
  · have h1 := integral_map (μ := P) (mp 1 i).measurable.aemeasurable
      (f := fun x : Fin p → ℝ => x j * x k) (by fun_prop)
    have h0 := integral_map (μ := P) (mp 0 i).measurable.aemeasurable
      (f := fun x : Fin p → ℝ => x j * x k) (by fun_prop)
    rw [(mp 1 i).map_eq] at h1
    rw [(mp 0 i).map_eq] at h0
    exact h1.symm.trans h0

/-- **Non-vacuity of `simpleConvex_sub_le_of_isLogConcave`.** Independent standard Gaussian
`Xᵢ`, `Yᵢ`, `Wᵢ` in `ℝᵖ` (log-concave, centered, identity covariance: `k₁ = k₂ = 1`), identity
facets (`m = p`, `d = 1`): for `n ≥ 1`, `log p ≥ 1`, `a ≥ 0` and every `A` with
`{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`. -/
theorem gaussTriple_simpleConvex_of_isLogConcave (n p : ℕ) (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(gaussTripleMeasure n p).real {ω | normSum (gaussTripleVec n p 0) ω ∈ A}
      - (gaussTripleMeasure n p).real {ω | normSum (gaussTripleVec n p 1) ω ∈ A}|
      ≤ logConcaveConstExp a 1 1 1 20 * (Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have := ne_zero_of_one_le_log hp
  obtain ⟨hX, hY, hW, hind, -, hG, hlawW, hYY⟩ := gaussTriple_hypotheses n p
  obtain ⟨hLC, hX1, -, hdot, -⟩ :=
    gaussian_design_facts hn (measurePreserving_gaussTripleVec n p 0)
  obtain ⟨-, hY1, -, -, -⟩ :=
    gaussian_design_facts hn (measurePreserving_gaussTripleVec n p 1)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  exact simpleConvex_sub_le_of_isLogConcave ha 1 sum_one_apply_sq hp0
    (radGaussCopy_le_rpow_one n p hn) hn hp hX hY hW hind hG hlawW hX1 hY1 hYY hLC one_pos
    (fun i u => by rw [hdot, one_mul]) (fun i u => by rw [hdot, one_mul]) hlow hup

/-- **Non-vacuity of `multiplierBootstrap_of_isLogConcave`.** Independent standard Gaussian
data (`Σ = B = I`, `k₁ = k₂ = 1`), `V = I` (unit rows, `M = p ≤ (pn)¹`, `d = 1`), `σ = id`: for
`n ≥ 1`, `log p ≥ 1` and `α ∈ (0, e⁻¹)`, on a measurable event of probability at least
`1 − α`, for all `a ≥ 0` and every `A` with `{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`. -/
theorem gaussTriple_multiplierBootstrap_of_isLogConcave (n p : ℕ) (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (gaussTripleMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a : ℝ, 0 ≤ a → ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => gaussTripleVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ logConcaveFacetBootConst a 1 1 1 20
          * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 / n) ^ (1 / 6 : ℝ) := by
  have := ne_zero_of_one_le_log hp
  obtain ⟨hX, -, -, -, hind, -, -, -⟩ := gaussTriple_hypotheses n p
  obtain ⟨hLC, hX1, -, hdot, hB⟩ :=
    gaussian_design_facts hn (measurePreserving_gaussTripleVec n p 0)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_of_isLogConcave hp hn hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB hLC one_pos (fun i u => by rw [hdot, one_mul])
    (fun i u => by rw [hdot, one_mul]) 1 sum_one_apply_sq (radGaussCopy_le_rpow_one n p hn) hα
    hαe
  exact ⟨G, hGm, hPG, fun ω hω a ha A c hlow hup => by
    simpa using hG ω hω a p id ha hp0 (radGaussCopy_le_rpow_one n p hn) A c
      (by simpa using hlow) (by simpa using hup)⟩

/-- An infinite i.i.d. sequence of standard Gaussian vectors in `ℝᵖ`: the product law on
`ℕ → ℝᵖ`. -/
noncomputable def gaussSeqMeasure (p : ℕ) : Measure (ℕ → Fin p → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussPi (Fin p)

instance (p : ℕ) : IsProbabilityMeasure (gaussSeqMeasure p) := by
  unfold gaussSeqMeasure; infer_instance

/-- The first `n` vectors of the Gaussian sequence. -/
def gaussSeqVec (n p : ℕ) (i : Fin n) (ω : ℕ → Fin p → ℝ) : Fin p → ℝ := ω i

lemma measurePreserving_gaussSeqVec (n p : ℕ) (i : Fin n) :
    MeasurePreserving (gaussSeqVec n p i) (gaussSeqMeasure p) (gaussPi (Fin p)) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => gaussPi (Fin p)) (i : ℕ)

lemma iIndepFun_gaussSeqVec (n p : ℕ) : iIndepFun (gaussSeqVec n p) (gaussSeqMeasure p) :=
  (iIndepFun_infinitePi (P := fun _ : ℕ => gaussPi (Fin p))
    (X := fun _ => id) (fun _ => measurable_id)).precomp (g := fun i : Fin n => (i : ℕ))
    Fin.val_injective

/-- **Non-vacuity of `multiplierBootstrap_of_isLogConcave_ae`**: the first `n` vectors of one
infinite i.i.d. standard Gaussian sequence in `ℝᵖ` (`log p ≥ 1`; log-concave, `k₁ = k₂ = 1`,
`Σ = B = I`), the identity as facet matrix (`d = 1`), `αₙ = n⁻¹ (log n)⁻²`: almost surely, for
all large `n`, for all `a ≥ 0` and all `A` with `{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`,
`|P_e(S^{eX} ∈ A) − P(η ∈ A)| ≤ C (log⁵(pn) log²(1/αₙ)/n)^{1/6}`. -/
theorem gaussSeq_multiplierBootstrap_of_isLogConcave_ae (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᵐ ω ∂gaussSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 ≤ a →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => gaussSeqVec n p i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ logConcaveFacetBootConst a 1 1 1 20
          * (Real.log (p * n) ^ 5 * Real.log (1 / bootstrapLevel n) ^ 2 / n) ^ (1 / 6 : ℝ) := by
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact h
  have key := multiplierBootstrap_of_isLogConcave_ae (P := gaussSeqMeasure p)
    (κ := fun _ => Fin p) (p := fun _ => p) (fun n => gaussSeqVec n p)
    (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ)) (k₂ := 1) (d := 1) one_pos (M := fun _ => p)
    (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ)) bootstrapLevel summable_bootstrapLevel (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : 0 < n := by omega
      obtain ⟨hLC, h0, -, hdot, hB⟩ :=
        gaussian_design_facts hn0 (measurePreserving_gaussSeqVec n p)
      exact ⟨hp, fun i => (measurePreserving_gaussSeqVec n p i).measurable,
        iIndepFun_gaussSeqVec n p, h0, hB, hLC, fun i u => by rw [hdot, one_mul],
        fun i u => by rw [hdot, one_mul], sum_one_apply_sq, radGaussCopy_le_rpow_one n p hn0,
        bootstrapLevel_mem hn⟩)
  filter_upwards [key] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  intro a ha A c hlow hup
  simpa using hn a p id ha hp0 (radGaussCopy_le_rpow_one n p hn1) A c
    (by simpa using hlow) (by simpa using hup)

end GaussianDesign

end HighDimLogConcave
end EmpiricalProcess
