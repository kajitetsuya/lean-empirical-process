/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Weak.BoundedFunctions
import EmpiricalProcess.Bracketing.Monotone
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The two-sample problem and the independence empirical process

van der Vaart and Wellner (2023), §3.8 (pp. 506–511) and §3.9 (pp. 513–514).

## Main results

* `weakConv_prod_add_of_measurable`, `exists_weakConv_add_prod` (the library's general form of
  the joint convergence step on p. 506): if `Uα` on `(Ω₁ α, μ₁ α)` and `Vα` on `(Ω₂ α, μ₂ α)`
  converge weakly in `ℓ^∞(T)` to tight laws, with measurable marginals, then `Uα(ω₁) + Vα(ω₂)`
  on the product space converges weakly to a tight law whose marginals are the convolutions
  of those of the two limits. `multivariateGaussian_map_smul_conv`:
  `aN(0, S₁) ∗ bN(0, S₂) = N(0, a²S₁ + b²S₂)`.
* `twoSampleProc`, `twoSampleProc_apply`: the two-sample process
  `√(mn/N)((ℙₘ − ℚₙ) − (P − Q)) = √(n/N) 𝔾ₘ − √(m/N) 𝔾'ₙ` on `(𝒳^∞ × 𝒳^∞, P^∞ ⊗ Q^∞)`.
* `weakConv_twoSampleProc` (§3.8, pp. 506–507): `m, n → ∞`, `m/N → r ∈ [0, 1]`, and
  `𝔾ₙ ⇝ νP`, `𝔾'ₙ ⇝ νQ` tight; the limit has the marginals of `√(1 − r) 𝔾_P − √r 𝔾_Q`.
  `IsDonsker.weakConv_twoSampleProc`: the same under the book's predicate `IsDonsker`.
  `IsDonskerL2.weakConv_twoSampleProc`: the marginals are `N(0, (1 − r)Σ_P + rΣ_Q)`.
* `IsDonskerL2.weakConv_twoSampleProc_null`: **Problem 3.8.1** (p. 511) and the null limit of
  p. 507: for `P = Q`, the two-sample process converges to the limit of `𝔾ₙ` (centered
  Gaussian marginals of covariance `Σ_P`) along any `m, n → ∞`, without convergence of `m/N`,
  and `D_{m,n} ⇝ ‖𝔾_P‖_𝓕`.
* `weakConv_twoSampleProc_of_l2Bracketing` and the non-vacuity example
  `weakConv_twoSampleProc_monotoneUnitClass` (an analogue of Example 3.8.4: the monotone class
  on `ℝ`, which contains the indicators of `(−∞, t]`, for arbitrary `P`, `Q`).
* `indepProc`, `indepProc_apply`, `weakConv_indepProc`: the independence empirical process and
  **Theorem 3.9.1** (p. 514), with the limit identified as `𝔾_H((f − Pf) × (g − Qg))`;
  `weakConv_norm_indepProc`: `‖ℤₙ‖_{𝓕×𝓖} ⇝ ‖ℤ_H‖_{𝓕×𝓖}` (under `H = P × Q` this is
  `Kₙ ⇝ ‖ℤ_H‖`, p. 514);
  `integral_centeredProd_mul_centeredProd_prod`: the covariance factorization under
  `H = P × Q` (p. 514). `tendsto_measure_lt_mul_norm_mul_norm`: the negligibility of the
  remainder `𝔾ₙ f · (ℚₙ − Q) g`.

## Conventions and deviations (the library's own)

* The two samples live on the product `(𝒳^∞ × 𝒳^∞, P^∞ ⊗ Q^∞)` of the canonical spaces
  (`canonLaw`, `canonSample`), indexed by `m i, n i` along any filter on any index type.
* Joint convergence of `(𝔾ₘ, 𝔾'ₙ)` in `ℓ^∞(𝓕) × ℓ^∞(𝓕)` (the book's "converge jointly in
  distribution to independent Brownian bridges") is not formalized; only the sum is needed, and
  it is handled through Theorem 1.5.4 (asymptotic tightness plus marginals), so no separability
  of the limits is used. Measurability of the members of `𝓕` is assumed, for the marginals.
* The limit's marginals are stated as convolutions (general form) or as `multivariateGaussian`
  with covariance `empiricalCovMatrix` of the canonical sample (`cov_P(f, g)`).
* Theorem 3.9.1 assumes the centered product class `{(f − Pf) × (g − Qg)}` to be `H`-Donsker
  instead of `𝓕 × 𝓖`; see `weakConv_indepProc`. The marginal means are `∫ f(x) dH(x, y)`.
  `EmpiricalProcess.Donsker.Unions` discharges this hypothesis (`isDonsker_centeredProdClass`)
  and states the library's `L₂(P)` analogue of Theorem 3.9.1 under the book's hypotheses
  (`weakConv_indepProc_of_isDonskerL2`, `weakConv_indepProc_of_isDonskerL2_of_envelope`).

## Not formalized

* §3.8.1–3.8.2 (permutation and two-sample bootstrap processes) are treated in
  `EmpiricalProcess.Statistics.Permutation` and `EmpiricalProcess.Statistics.TwoSampleBootstrap`:
  the two-sample bootstrap Theorems 3.8.6–3.8.7 are proved (first clauses; the conditional
  equicontinuity in `TwoSampleBootstrap`), the permutation Theorems 3.8.1–3.8.2 are proved in
  `EmpiricalProcess.Statistics.PermutationProcess` with the conditional equicontinuity
  discharged by Hoeffding's comparison (Proposition A.1.10), and with no assumed step in
  `EmpiricalProcess.Statistics.CombinatorialCLT` (the `_hajek` theorems; the marginal
  convergence by the "if" direction of the rank central limit theorem, Proposition A.5.3, for
  indicator scores), and the level of the permutation test (at most `α`, p. 510) is proved.
  The convergence of the permutation critical values `c̃_{m,n}` (assuming the strict crossing
  `IsStrictUpperQuantile` of the limit of the norm) and the consistency of the two-sample and
  independence tests (`D_{m,n} → ∞`, `Kₙ → ∞` under alternatives) are in
  `EmpiricalProcess.Statistics.TwoSampleTests`, with the general critical-value results in
  `EmpiricalProcess.Statistics.CriticalValues`. The bootstrap critical values `ĉ_{m,n}` and the
  bootstrap test are in `EmpiricalProcess.Statistics.TwoSampleBootstrapTests`; under the null
  hypothesis both critical values are shown to converge with no assumed step in
  `EmpiricalProcess.Statistics.TwoSampleCriticalValuesNull`, the strict crossing being derived
  from Corollary A.2.10 in `EmpiricalProcess.Statistics.GaussianUpperQuantile`. Not
  formalized: the absolute continuity of `‖𝔾_H‖_𝓕` (the book's reason for the strict
  crossing; not needed); the "only if" direction of Proposition A.5.3 (the "if" direction for
  general scores is `tendsto_rankStdLaw_of_lindeberg`,
  `Statistics/RankCLTDistributionFunction.lean`). Example 3.8.5 is in
  `EmpiricalProcess.Statistics.TwoSampleUniversalClass`.
* The permutation and bootstrap critical values and the alternatives of Problems 3.8.2–3.8.3
  (`k`-sample problems); their null limits are in `EmpiricalProcess.Statistics.KSample`.
  Problem 3.8.4 (deficient bootstrap) is false as stated:
  `not_condWeakConvOuterProb_defBootLaw` in `EmpiricalProcess.Statistics.DeficientBootstrap`.
* The derivation of the convergence of `𝔾ₙ` on the centered product class from the book's
  `IsDonsker` property of `𝓕 × 𝓖`, `𝓕`, `𝓖` (the `IsDonskerL2` route is in
  `EmpiricalProcess.Donsker.Unions`); the Gaussianity of the limit
  in Theorem 3.9.1 (here the limit is
  identified as the image of the limit of `𝔾ₙ` on the centered product class); the Gaussian
  identification of the limit in Example 3.9.2 (its covariance is in
  `EmpiricalProcess.Statistics.IndependenceBootstrap`); the `Ẑₙ` and `K̂ₙ` assertions of
  Theorem 3.9.3 (bootstrap for `Kₙ`). Its `Ĝₙ` assertion is `ae_weakConv_indepBoot` in
  `EmpiricalProcess.Statistics.IndependenceBootstrapCLT`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

/-! ### Sums of independent weakly convergent maps -/

section Independent

variable {ι : Type*} {l : Filter ι} {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)]
  [∀ i, MeasurableSpace (Ω₂ i)] {μ₁ : ∀ i, Measure (Ω₁ i)} {μ₂ : ∀ i, Measure (Ω₂ i)}
  [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)]

/-- For a measurable map, the outer expectation of `f ∘ Z` is the integral of `f` against the
law of `Z`. -/
theorem outerExp_comp_eq_integral_map {Ω' E : Type*} [MeasurableSpace Ω'] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → E} (hZ : Measurable Z) (f : E →ᵇ ℝ) :
    outerExp μ' (fun ω => f (Z ω)) = ∫ x, f x ∂(μ'.map Z) := by
  rw [outerExp_eq_integral (isBoundedMap_comp f Z) (f.continuous.measurable.comp hZ),
    integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable]

/-- For measurable maps into a second-countable normed group, weak convergence of
independent components gives weak convergence of their sum to the convolution. -/
theorem weakConv_prod_add_of_measurable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {A : ∀ i, Ω₁ i → E} {B : ∀ i, Ω₂ i → E}
    (hAm : ∀ i, Measurable (A i)) (hBm : ∀ i, Measurable (B i)) {L₁ L₂ : Measure E}
    [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂] (hA : WeakConv μ₁ A l L₁)
    (hB : WeakConv μ₂ B l L₂) :
    WeakConv (fun i => (μ₁ i).prod (μ₂ i)) (fun i ω => A i ω.1 + B i ω.2) l (L₁ ∗ L₂) := by
  let p₁ : ι → ProbabilityMeasure E := fun i =>
    ⟨(μ₁ i).map (A i), inferInstance⟩
  let p₂ : ι → ProbabilityMeasure E := fun i =>
    ⟨(μ₂ i).map (B i), inferInstance⟩
  have h₁ : Tendsto p₁ l (𝓝 ⟨L₁, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => by
      simpa only [ProbabilityMeasure.coe_mk, p₁, outerExp_comp_eq_integral_map (hAm _)] using hA f
  have h₂ : Tendsto p₂ l (𝓝 ⟨L₂, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => by
      simpa only [ProbabilityMeasure.coe_mk, p₂, outerExp_comp_eq_integral_map (hBm _)] using hB f
  have hprod := ((ProbabilityMeasure.continuous_prod (α := E) (β := E)).tendsto
    (⟨L₁, inferInstance⟩, ⟨L₂, inferInstance⟩)).comp (h₁.prodMk_nhds h₂)
  intro f
  let g : E × E →ᵇ ℝ := f.compContinuous ⟨fun p => p.1 + p.2, by fun_prop⟩
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hprod g
  simp only [Function.comp_apply,
    p₁, p₂] at this
  rw [Measure.conv, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  refine this.congr fun i => ?_
  show ∫ ω, g ω ∂((μ₁ i).map (A i)).prod ((μ₂ i).map (B i)) = _
  rw [outerExp_comp_eq_integral_map
      (by fun_prop : Measurable fun ω : Ω₁ i × Ω₂ i => A i ω.1 + B i ω.2),
    Measure.map_prod_map _ _ (hAm i) (hBm i), integral_map (by fun_prop)
      g.continuous.aestronglyMeasurable,
    integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  rfl

omit [∀ i, IsProbabilityMeasure (μ₁ i)] in
/-- Asymptotic tightness of `Xα` on `Ω₁ α` transfers to `ω ↦ Xα(ω.1)` on the product space
`(Ω₁ α × Ω₂ α, μ₁ α ⊗ μ₂ α)`: the outer probability of a cylinder `A × Ω₂` is `μ₁* A`. -/
theorem AsymptoticallyTight.comp_fst_prod {E : Type*} [PseudoMetricSpace E] {X : ∀ i, Ω₁ i → E}
    (h : AsymptoticallyTight μ₁ X l) :
    AsymptoticallyTight (fun i => (μ₁ i).prod (μ₂ i)) (fun i ω => X i ω.1) l := by
  intro ε hε
  obtain ⟨K, hK, hX⟩ := h ε hε
  refine ⟨K, hK, fun δ hδ => le_of_eq_of_le ?_ (hX δ hδ)⟩
  congr 1
  funext i
  rw [show {ω : Ω₁ i × Ω₂ i | X i ω.1 ∉ Metric.thickening δ K} =
      {ω | X i ω ∉ Metric.thickening δ K} ×ˢ univ by ext; simp, Measure.prod_prod,
    measure_univ, mul_one]

/-- The mirror image of `AsymptoticallyTight.comp_fst_prod` for the second factor. -/
theorem AsymptoticallyTight.comp_snd_prod {E : Type*} [PseudoMetricSpace E] {Y : ∀ i, Ω₂ i → E}
    (h : AsymptoticallyTight μ₂ Y l) :
    AsymptoticallyTight (fun i => (μ₁ i).prod (μ₂ i)) (fun i ω => Y i ω.2) l := by
  intro ε hε
  obtain ⟨K, hK, hY⟩ := h ε hε
  refine ⟨K, hK, fun δ hδ => le_of_eq_of_le ?_ (hY δ hδ)⟩
  congr 1
  funext i
  rw [show {ω : Ω₁ i × Ω₂ i | Y i ω.2 ∉ Metric.thickening δ K} =
      univ ×ˢ {ω | Y i ω ∉ Metric.thickening δ K} by ext; simp, Measure.prod_prod,
    measure_univ, one_mul]

theorem coordVec_add {T : Type*} {k : ℕ} (c : Fin k → T) (z w : LInf T) :
    coordVec c (z + w) = coordVec c z + coordVec c w := rfl

theorem coordVec_smul {T : Type*} {k : ℕ} (c : Fin k → T) (a : ℝ) (z : LInf T) :
    coordVec c (a • z) = a • coordVec c z := rfl

/-- **Sums of independent processes in `ℓ^∞(T)`** (the library's general form of the step in
§3.8, p. 506, where `𝔾ₘ` and `𝔾'ₙ` "converge jointly in distribution to independent Brownian
bridges"). Let `Uα` on `(Ω₁ α, μ₁ α)` and `Vα` on `(Ω₂ α, μ₂ α)` converge weakly in `ℓ^∞(T)` to
tight Borel probability measures `ν₁` and `ν₂`, with measurable finite-dimensional marginals.
Then on the product space `(Ω₁ α × Ω₂ α, μ₁ α ⊗ μ₂ α)`, `Uα(ω₁) + Vα(ω₂)` converges weakly to a
tight Borel probability measure `ν` whose marginal at `(t₁, …, t_k)` is the convolution of the
marginals of `ν₁` and `ν₂`. Since a tight law on `ℓ^∞(T)` is determined by its marginals
(Lemma 1.5.3), `ν` is the law of `U + V` for independent `U ∼ ν₁` and `V ∼ ν₂` in that sense.
No separability of the limits beyond tightness is needed: the proof goes through
Theorem 1.5.4 (asymptotic tightness and marginal convergence), not through a product of the
limit laws on the non-separable space `ℓ^∞(T) × ℓ^∞(T)`. -/
theorem exists_weakConv_add_prod [l.NeBot] {T : Type*} [Nonempty T] {U : ∀ i, Ω₁ i → LInf T}
    {V : ∀ i, Ω₂ i → LInf T}
    (hUm : ∀ i k (c : Fin k → T), Measurable fun ω => coordVec c (U i ω))
    (hVm : ∀ i k (c : Fin k → T), Measurable fun ω => coordVec c (V i ω))
    {ν₁ ν₂ : Measure (LInf T)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₁ K)
    (ht₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₂ K)
    (hU : WeakConv μ₁ U l ν₁) (hV : WeakConv μ₂ V l ν₂) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun i => (μ₁ i).prod (μ₂ i)) (fun i ω => U i ω.1 + V i ω.2) l ν ∧
      ∀ k (c : Fin k → T), ν.map (coordVec c) = ν₁.map (coordVec c) ∗ ν₂.map (coordVec c) := by
  obtain ⟨hUt, hUmarg⟩ := asymptoticallyTight_and_marginals_of_weakConv ht₁ hU
  obtain ⟨hVt, hVmarg⟩ := asymptoticallyTight_and_marginals_of_weakConv ht₂ hV
  have htight : AsymptoticallyTight (fun i => (μ₁ i).prod (μ₂ i))
      (fun i ω => U i ω.1 + V i ω.2) l :=
    (asymptoticallyTight_prod_iff.1 ⟨hUt.comp_fst_prod, hVt.comp_snd_prod⟩).comp_continuous
      (g := fun p : LInf T × LInf T => p.1 + p.2) (by fun_prop)
  have hmarg : ∀ k (c : Fin k → T), WeakConv (fun i => (μ₁ i).prod (μ₂ i))
      (fun i ω => coordVec c (U i ω.1 + V i ω.2)) l
      (ν₁.map (coordVec c) ∗ ν₂.map (coordVec c)) := fun k c => by
    simp only [coordVec_add]
    exact weakConv_prod_add_of_measurable (hUm · k c) (hVm · k c) (hUmarg k c) (hVmarg k c)
  obtain ⟨ν, hν, htν, hw, hνm⟩ := exists_weakConv_of_asymptoticallyTight _ htight hmarg
  exact ⟨ν, hν, htν, hw, fun k c => map_coordVec_eq (hνm k c)⟩

end Independent

/-! ### Scaled Gaussian convolutions -/

/-- **Convolution of scaled centered Gaussians** (the library's own lemma): if `U ∼ N(0, S₁)` and
`V ∼ N(0, S₂)` are independent, then `aU + bV ∼ N(0, a² S₁ + b² S₂)`. Proved through
characteristic functions. -/
theorem multivariateGaussian_map_smul_conv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {S₁ S₂ : Matrix ι' ι' ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) (a b : ℝ) :
    (multivariateGaussian 0 S₁).map (a • ·) ∗ (multivariateGaussian 0 S₂).map (b • ·) =
      multivariateGaussian 0 (a ^ 2 • S₁ + b ^ 2 • S₂) := by
  have hS : (a ^ 2 • S₁ + b ^ 2 • S₂).PosSemidef :=
    (h₁.smul (sq_nonneg a)).add (h₂.smul (sq_nonneg b))
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_map_smul, charFun_map_smul, charFun_multivariateGaussian h₁,
    charFun_multivariateGaussian h₂, charFun_multivariateGaussian hS, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, WithLp.ofLp_smul,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  push_cast
  ring

/-! ### The two-sample empirical process -/

section TwoSample

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {𝓕 : Set (𝒳 → ℝ)}

/-- **The two-sample empirical process** (§3.8, p. 506) on the canonical product space
`(𝒳^∞ × 𝒳^∞, P^∞ ⊗ Q^∞)`, whose first factor carries `X₁, X₂, …` and second `Y₁, Y₂, …`:
with `N = m + n`,
`√(n/N) 𝔾ₘ − √(m/N) 𝔾'ₙ = √(mn/N) ((ℙₘ − ℚₙ) − (P − Q))` (`twoSampleProc_apply`),
as an element of `ℓ^∞(𝓕)` under pointwise finiteness for `P` and `Q`. -/
noncomputable def twoSampleProc (hBP : IsPointwiseCenteredBounded P 𝓕)
    (hBQ : IsPointwiseCenteredBounded Q 𝓕) (m n : ℕ) (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) : LInf 𝓕 :=
  Real.sqrt (n / (m + n)) • empProcLInfOf P hBP (fun i : Fin m => canonSample i ω.1) -
    Real.sqrt (m / (m + n)) • empProcLInfOf Q hBQ (fun i : Fin n => canonSample i ω.2)

/-- `√x · m^{-1/2} ∑ (aᵢ − c) = √(m x) (m⁻¹ ∑ aᵢ − c)`. -/
theorem sqrt_mul_inv_sqrt_sum_sub_eq {m : ℕ} (x : ℝ) (a : Fin m → ℝ) (c : ℝ) :
    Real.sqrt x * ((Real.sqrt m)⁻¹ * ∑ i, (a i - c)) =
      Real.sqrt (m * x) * ((m : ℝ)⁻¹ * ∑ i, a i - c) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm').ne'
  have hinv : (m : ℝ)⁻¹ = (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hm'.le]
  have hmc : (m : ℝ) * c = Real.sqrt m * Real.sqrt m * c := by rw [Real.mul_self_sqrt hm'.le]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Real.sqrt_mul hm'.le, hinv, hmc]
  field_simp

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The two-sample process at `f`: `√(mn/N) ((ℙₘ f − ℚₙ f) − (Pf − Qf))` (§3.8, p. 506). -/
theorem twoSampleProc_apply (hBP : IsPointwiseCenteredBounded P 𝓕)
    (hBQ : IsPointwiseCenteredBounded Q 𝓕) (m n : ℕ) (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) (f : 𝓕) :
    twoSampleProc hBP hBQ m n ω f = Real.sqrt (m * n / (m + n)) *
      (((m : ℝ)⁻¹ * ∑ i : Fin m, (f : 𝒳 → ℝ) (ω.1 i) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (ω.2 i)) -
        ((∫ z, (f : 𝒳 → ℝ) z ∂P) - ∫ z, (f : 𝒳 → ℝ) z ∂Q)) := by
  have h1 := sqrt_mul_inv_sqrt_sum_sub_eq (n / (m + n) : ℝ)
    (fun i : Fin m => (f : 𝒳 → ℝ) (ω.1 i)) (∫ z, (f : 𝒳 → ℝ) z ∂P)
  have h2 := sqrt_mul_inv_sqrt_sum_sub_eq (m / (m + n) : ℝ)
    (fun i : Fin n => (f : 𝒳 → ℝ) (ω.2 i)) (∫ z, (f : 𝒳 → ℝ) z ∂Q)
  have e1 : (m : ℝ) * (n / (m + n)) = m * n / (m + n) := by ring
  have e2 : (n : ℝ) * (m / (m + n)) = m * n / (m + n) := by ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [twoSampleProc, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, empProcLInfOf_apply, empProc, canonSample]
  rw [h1, h2]
  ring

omit [IsProbabilityMeasure P] in
/-- The finite-dimensional marginals of the canonical empirical process are measurable. -/
theorem measurable_coordVec_empProcLInfOf (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ} (c : Fin k → 𝓕) (n : ℕ) :
    Measurable fun ω : ℕ → 𝒳 =>
      coordVec c (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => ?_)
  simp only [empProcLInfOf_apply, empProc]
  exact (Finset.measurable_sum _ fun (i : Fin n) _ =>
    ((hFm _ (c j).2).comp (measurable_canonSample (i : ℕ))).sub_const _).const_mul _

/-- Deterministic points of a (pseudo)metric space converge in outer probability to their
limit (the sets are empty eventually). -/
theorem tendsto_measure_dist_const_lt {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) {X : Type*} [PseudoMetricSpace X]
    {a : ι → X} {c : X}
    (ha : Tendsto a l (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {_ω | ε < dist (a i) c}) l (𝓝 0) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.1 ha ε hε] with i hi
  rw [show {_ω : Ω i | ε < dist (a i) c} = ∅ from
    eq_empty_of_forall_notMem fun _ h => (lt_asymm hi h).elim, measure_empty]

/-- If `m → ∞` and `m/(m + n) → r`, then `√(n/(m + n)) → √(1 − r)`. -/
theorem tendsto_sqrt_div_add {ι : Type*} {l : Filter ι} {m n : ι → ℕ}
    (hm : Tendsto m l atTop) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) :
    Tendsto (fun i => Real.sqrt ((n i : ℝ) / (m i + n i))) l (𝓝 (Real.sqrt (1 - r))) := by
  refine (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds.sub hr).congr' ?_)
  filter_upwards [hm.eventually_gt_atTop 0] with i hi
  have : (0 : ℝ) < m i + n i := by positivity
  field_simp
  ring

/-- **Weak convergence of the two-sample empirical process** (§3.8, pp. 506–507), general
form. Let `𝓕` be a nonempty class of measurable functions, with pointwise finiteness under `P`
and `Q`, such that the canonical empirical processes `𝔾ₙ` under `P` and `𝔾'ₙ` under `Q`
converge weakly in `ℓ^∞(𝓕)` to tight Borel laws `νP` and `νQ` (e.g. `𝓕` is `P`- and
`Q`-Donsker). Let `m, n → ∞` along any filter with `m/N → r` (`N = m + n`). Then the
two-sample process `√(mn/N)((ℙₘ − ℚₙ) − (P − Q))` on the product space converges weakly in
`ℓ^∞(𝓕)` to a tight Borel law, whose marginals are those of `√(1 − r) 𝔾_P − √r 𝔾_Q` for
independent `𝔾_P ∼ νP` and `𝔾_Q ∼ νQ`. Generalizations of the book's statement: the limit
`r` of `m/N` may be `0` or `1` (p. 507 requires only `m/N → λ`; Theorems 3.8.1 and 3.8.6 take
`λ ∈ (0, 1)`), `P ≠ Q` is allowed (the book's display combines this
with `√(mn/N)(P − Q)`), and `ν_P`, `ν_Q` need not be Brownian bridges. -/
theorem weakConv_twoSampleProc [Nonempty 𝓕] (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hBP : IsPointwiseCenteredBounded P 𝓕) (hBQ : IsPointwiseCenteredBounded Q 𝓕)
    {νP νQ : Measure (LInf 𝓕)} [IsProbabilityMeasure νP] [IsProbabilityMeasure νQ]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    (htQ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νQ K)
    (hwP : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hBP (fun i : Fin n => canonSample i ω)) atTop νP)
    (hwQ : WeakConv (fun _ : ℕ => canonLaw Q)
      (fun n ω => empProcLInfOf Q hBQ (fun i : Fin n => canonSample i ω)) atTop νQ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {m n : ι → ℕ} (hm : Tendsto m l atTop)
    (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw Q))
        (fun i ω => twoSampleProc hBP hBQ (m i) (n i) ω) l ν ∧
      ∀ k (c : Fin k → 𝓕), ν.map (coordVec c) =
        (νP.map (coordVec c)).map (Real.sqrt (1 - r) • ·) ∗
          (νQ.map (coordVec c)).map ((-Real.sqrt r) • ·) := by
  -- the scalars `√(n/N) → √(1 − r)` and `−√(m/N) → −√r`
  have ha := tendsto_sqrt_div_add hm hr
  have hr' : Tendsto (fun i => (n i : ℝ) / (n i + m i)) l (𝓝 (1 - r)) := by
    refine (tendsto_const_nhds.sub hr).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with i hi
    have : (0 : ℝ) < m i + n i := by positivity
    field_simp
    ring
  have hb := (tendsto_sqrt_div_add hn hr').neg
  rw [sub_sub_cancel] at hb
  -- the two factors
  have hwP' : WeakConv (fun _ : ι => canonLaw P)
      (fun i ω => empProcLInfOf P hBP (fun j : Fin (m i) => canonSample j ω)) l νP :=
    fun f => (hwP f).comp hm
  have hwQ' : WeakConv (fun _ : ι => canonLaw Q)
      (fun i ω => empProcLInfOf Q hBQ (fun j : Fin (n i) => canonSample j ω)) l νQ :=
    fun f => (hwQ f).comp hn
  have hU := weakConv_smul_const hwP' (tendsto_measure_dist_const_lt _ ha)
  have hV := weakConv_smul_const hwQ' (tendsto_measure_dist_const_lt _ hb)
  have hUm : ∀ i k (c : Fin k → 𝓕), Measurable fun ω : ℕ → 𝒳 => coordVec c
      (Real.sqrt ((n i : ℝ) / (m i + n i)) •
        empProcLInfOf P hBP (fun j : Fin (m i) => canonSample j ω)) := fun i k c => by
    simp only [coordVec_smul]
    exact (measurable_coordVec_empProcLInfOf hFm hBP c (m i)).const_smul
      (Real.sqrt ((n i : ℝ) / (m i + n i)))
  have hVm : ∀ i k (c : Fin k → 𝓕), Measurable fun ω : ℕ → 𝒳 => coordVec c
      (-Real.sqrt ((m i : ℝ) / (n i + m i)) •
        empProcLInfOf Q hBQ (fun j : Fin (n i) => canonSample j ω)) := fun i k c => by
    simp only [coordVec_smul]
    exact (measurable_coordVec_empProcLInfOf hFm hBQ c (n i)).const_smul
      (-Real.sqrt ((m i : ℝ) / (n i + m i)))
  obtain ⟨ν, hν, htν, hw, hmarg⟩ := exists_weakConv_add_prod hUm hVm
    (isTight_map_of_continuous htP (continuous_const_smul _))
    (isTight_map_of_continuous htQ (continuous_const_smul _)) hU hV
  refine ⟨ν, hν, htν, ?_, fun k c => ?_⟩
  · refine (show (fun i (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) => twoSampleProc hBP hBQ (m i) (n i) ω) =
      _ from ?_) ▸ hw
    funext i ω
    rw [twoSampleProc, sub_eq_add_neg, ← neg_smul, add_comm (n i : ℝ) (m i)]
  · rw [hmarg, Measure.map_map (continuous_coordVec c).measurable
      (continuous_const_smul _).measurable, Measure.map_map (continuous_coordVec c).measurable
      (continuous_const_smul _).measurable, Measure.map_map (continuous_const_smul _).measurable
      (continuous_coordVec c).measurable, Measure.map_map (continuous_const_smul _).measurable
      (continuous_coordVec c).measurable]
    rfl

/-- **The two-sample theorem under the book's predicate `IsDonsker`** (§3.8, pp. 506–507): if
`𝓕` is a nonempty class of measurable functions that is `P`- and `Q`-Donsker (Donsker limits
`νP`, `νQ`; no envelope needed), the two-sample process converges weakly to a tight law with
the marginals of `√(1 − r) 𝔾_P − √r 𝔾_Q`. -/
theorem IsDonsker.weakConv_twoSampleProc [Nonempty 𝓕] (hP : IsDonsker P 𝓕)
    (hQ : IsDonsker Q 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hBP : IsPointwiseCenteredBounded P 𝓕)
    (hBQ : IsPointwiseCenteredBounded Q 𝓕) {ι : Type*} {l : Filter ι} [l.NeBot] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) :
    ∃ νP νQ ν : Measure (LInf 𝓕),
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hBP (fun i : Fin n => canonSample i ω)) atTop νP ∧
      WeakConv (fun _ : ℕ => canonLaw Q)
        (fun n ω => empProcLInfOf Q hBQ (fun i : Fin n => canonSample i ω)) atTop νQ ∧
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw Q))
        (fun i ω => twoSampleProc hBP hBQ (m i) (n i) ω) l ν ∧
      ∀ k (c : Fin k → 𝓕), ν.map (coordVec c) =
        (νP.map (coordVec c)).map (Real.sqrt (1 - r) • ·) ∗
          (νQ.map (coordVec c)).map ((-Real.sqrt r) • ·) := by
  obtain ⟨hBP', νP, hνP, htP, hwP⟩ := hP
  obtain ⟨hBQ', νQ, hνQ, htQ, hwQ⟩ := hQ
  obtain ⟨ν, hν, htν, hw, hmarg⟩ := EmpiricalProcess.weakConv_twoSampleProc hFm hBP hBQ htP htQ
    (by exact hwP) (by exact hwQ) hm hn hr
  exact ⟨νP, νQ, ν, by exact hwP, by exact hwQ, hν, htν, hw, hmarg⟩

end TwoSample

/-! ### Gaussian limits, the null hypothesis, and examples -/

section Gaussian

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {𝓕 : Set (𝒳 → ℝ)}

/-- A limit of `m/(m + n)` lies in `[0, 1]`. -/
theorem mem_Icc_of_tendsto_div_add {ι : Type*} {l : Filter ι} [l.NeBot] {m n : ι → ℕ} {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) : r ∈ Icc (0 : ℝ) 1 :=
  ⟨ge_of_tendsto' hr fun _ => by positivity,
    le_of_tendsto' hr fun _ => div_le_one_of_le₀ (by simp) (by positivity)⟩

/-- The coordinates `f ∘ X₀` of a class in `L₂(P)` are in `L₂(P^∞)`. -/
theorem memLp_comp_canonSample_zero {f : 𝒳 → ℝ} (hf : MemLp f 2 P) :
    MemLp (f ∘ canonSample 0) 2 (canonLaw P) :=
  (by rw [map_canonSample]; exact hf : MemLp f 2 ((canonLaw P).map (canonSample 0))).comp_of_map
    (measurable_canonSample 0).aemeasurable

/-- The covariance matrix `(cov_P(fⱼ, fₗ))` of a class in `L₂(P)` is positive semidefinite. -/
theorem posSemidef_empiricalCovMatrix_canon (h2 : ∀ f ∈ 𝓕, MemLp f 2 P) {k : ℕ}
    (c : Fin k → 𝓕) :
    (empiricalCovMatrix (canonLaw P) canonSample fun j => (c j : 𝒳 → ℝ)).PosSemidef :=
  posSemidef_empiricalCovMatrix fun j => memLp_comp_canonSample_zero (h2 _ (c j).2)

/-- **The two-sample process under `L₂` Donsker hypotheses** (§3.8, pp. 506–507): if `𝓕` is
`P`- and `Q`-Donsker in the `L₂` form, with integrable envelopes, and `m, n → ∞` with
`m/N → r`, the two-sample process `√(mn/N)((ℙₘ − ℚₙ) − (P − Q))` converges weakly in
`ℓ^∞(𝓕)` to a tight Borel law whose marginals are centered normal with covariance
`(1 − r) Σ_P + r Σ_Q`, where `Σ_P(f, g) = cov_P(f, g)` (written through the canonical sample,
`empiricalCovMatrix`). These are the marginals of `√(1 − r) 𝔾_P − √r 𝔾_Q` for independent
Brownian bridges; `r ∈ [0, 1]` may be an endpoint (p. 507 requires only `m/N → λ`). -/
theorem IsDonskerL2.weakConv_twoSampleProc [Nonempty 𝓕] (hP : IsDonskerL2 P 𝓕)
    (hQ : IsDonskerL2 Q 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {GP GQ : 𝒳 → ℝ}
    (hGP : Integrable GP P) (hGPb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ GP z) (hGQ : Integrable GQ Q)
    (hGQb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ GQ z) (hBP : IsPointwiseCenteredBounded P 𝓕)
    (hBQ : IsPointwiseCenteredBounded Q 𝓕) {ι : Type*} {l : Filter ι} [l.NeBot] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw Q))
        (fun i ω => twoSampleProc hBP hBQ (m i) (n i) ω) l ν ∧
      ∀ k (c : Fin k → 𝓕), ν.map (coordVec c) = multivariateGaussian 0
        ((1 - r) • empiricalCovMatrix (canonLaw P) canonSample (fun j => (c j : 𝒳 → ℝ)) +
          r • empiricalCovMatrix (canonLaw Q) canonSample (fun j => (c j : 𝒳 → ℝ))) := by
  obtain ⟨νP, hνP, htP, hwP, hmP⟩ := hP.exists_weakConv hFm hGP hGPb
  obtain ⟨νQ, hνQ, htQ, hwQ, hmQ⟩ := hQ.exists_weakConv hFm hGQ hGQb
  obtain ⟨ν, hν, htν, hw, hmarg⟩ := EmpiricalProcess.weakConv_twoSampleProc hFm hBP hBQ htP htQ
    (by exact hwP) (by exact hwQ) hm hn hr
  obtain ⟨hr0, hr1⟩ := mem_Icc_of_tendsto_div_add hr
  refine ⟨ν, hν, htν, hw, fun k c => ?_⟩
  rw [hmarg, map_coordVec_eq (hmP k c), map_coordVec_eq (hmQ k c),
    multivariateGaussian_map_smul_conv (posSemidef_empiricalCovMatrix_canon hP.1 c)
      (posSemidef_empiricalCovMatrix_canon hQ.1 c),
    neg_sq, Real.sq_sqrt (sub_nonneg.2 hr1), Real.sq_sqrt hr0]

/-- **Problem 3.8.1** (p. 511) and the null distribution in §3.8 (p. 507): if `𝓕` is
`P`-Donsker (`L₂` form, integrable envelope) and both samples are drawn from `P`, then
`√(mn/N)(ℙₘ − ℚₙ)` converges weakly in `ℓ^∞(𝓕)` to the same tight law `ν` as `𝔾ₙ` (with
centered Gaussian marginals of covariance `Σ_P`, by `IsDonskerL2.exists_weakConv`), whenever
`m, n → ∞`, whether or not `m/N` converges (the book: "also
if `m/n → 0` or does not converge"). Consequently the two-sample Kolmogorov–Smirnov statistic
`D_{m,n} = √(mn/N) ‖ℙₘ − ℚₙ‖_𝓕` converges weakly to `‖𝔾_P‖_𝓕`. The proof passes to
ultrafilters finer than `l`, along which `m/N` converges by compactness of `[0, 1]`, and
identifies the limit by Lemma 1.5.3. -/
theorem IsDonskerL2.weakConv_twoSampleProc_null [Nonempty 𝓕] (hP : IsDonskerL2 P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hGb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hB : IsPointwiseCenteredBounded P 𝓕) {ι : Type*}
    {l : Filter ι} [l.NeBot] {m n : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ k (c : Fin k → 𝓕), ν.map (coordVec c) =
        multivariateGaussian 0 (empiricalCovMatrix (canonLaw P) canonSample
          (fun j => (c j : 𝒳 → ℝ)))) ∧
      WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw P))
        (fun i ω => twoSampleProc hB hB (m i) (n i) ω) l ν ∧
      WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw P))
        (fun i ω => ‖twoSampleProc hB hB (m i) (n i) ω‖) l (ν.map (‖·‖)) := by
  obtain ⟨νP, hνP, htP, hwP, hmP⟩ := hP.exists_weakConv hFm hGi hGb
  -- along any finer nontrivial filter on which `m/N` converges, the limit is `νP`
  have key : ∀ l' : Filter ι, l'.NeBot → l' ≤ l → ∀ r : ℝ,
      Tendsto (fun i => (m i : ℝ) / (m i + n i)) l' (𝓝 r) →
      WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw P))
        (fun i ω => twoSampleProc hB hB (m i) (n i) ω) l' νP := by
    intro l' hl' hle r hr
    obtain ⟨ν, hν, htν, hw, hmarg⟩ := hP.weakConv_twoSampleProc hP hFm hGi hGb hGi hGb hB hB
      (hm.mono_left hle) (hn.mono_left hle) hr
    have heq : ν = νP := by
      refine measure_eq_of_map_coordVec_eq_of_isTight htν htP fun k c => ?_
      rw [hmarg k c, map_coordVec_eq (hmP k c), ← add_smul, sub_add_cancel, one_smul]
    exact heq ▸ hw
  have hw : WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw P))
      (fun i ω => twoSampleProc hB hB (m i) (n i) ω) l νP := by
    intro f
    rw [tendsto_iff_ultrafilter]
    intro U hU
    have hIcc : ↑(U.map fun i => (m i : ℝ) / (m i + n i)) ≤ 𝓟 (Icc (0 : ℝ) 1) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 (univ_mem' fun i =>
        show (m i : ℝ) / (m i + n i) ∈ Icc (0 : ℝ) 1 from
          ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
            (by positivity)⟩)
    obtain ⟨r, -, hr⟩ := isCompact_Icc.ultrafilter_le_nhds _ hIcc
    exact key U inferInstance hU r hr f
  exact ⟨νP, hνP, htP, by exact hwP, fun k c => map_coordVec_eq (hmP k c), hw,
    hw.map continuous_norm⟩

/-- **The two-sample theorem for bracketing classes** (§3.8 with Theorem 2.5.6, p. 194): if
`𝓕` is a nonempty class of measurable functions with finite `L₂(P)` and `L₂(Q)` bracketing
integrals, the two-sample process converges weakly in `ℓ^∞(𝓕)` to a tight law with centered
normal marginals of covariance `(1 − r) Σ_P + r Σ_Q`. -/
theorem weakConv_twoSampleProc_of_l2Bracketing [Nonempty 𝓕] (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hJP : l2BracketingIntegral P 1 𝓕 ≠ ⊤) (hJQ : l2BracketingIntegral Q 1 𝓕 ≠ ⊤)
    (hBP : IsPointwiseCenteredBounded P 𝓕) (hBQ : IsPointwiseCenteredBounded Q 𝓕) {ι : Type*}
    {l : Filter ι} [l.NeBot] {m n : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop)
    {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw Q))
        (fun i ω => twoSampleProc hBP hBQ (m i) (n i) ω) l ν ∧
      ∀ k (c : Fin k → 𝓕), ν.map (coordVec c) = multivariateGaussian 0
        ((1 - r) • empiricalCovMatrix (canonLaw P) canonSample (fun j => (c j : 𝒳 → ℝ)) +
          r • empiricalCovMatrix (canonLaw Q) canonSample (fun j => (c j : 𝒳 → ℝ))) := by
  obtain ⟨GP, -, -, hGP2, hGP⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJP
  obtain ⟨GQ, -, -, hGQ2, hGQ⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJQ
  exact (isDonskerL2_of_l2Bracketing hFm hJP).weakConv_twoSampleProc
    (isDonskerL2_of_l2Bracketing hFm hJQ) hFm (hGP2.integrable one_le_two) hGP
    (hGQ2.integrable one_le_two) hGQ hBP hBQ hm hn hr

end Gaussian

section Example

/-- The members of `monotoneUnitClass` are measurable and bounded by `1`. -/
theorem measurable_of_mem_monotoneUnitClass {f : ℝ → ℝ} (hf : f ∈ monotoneUnitClass) :
    Measurable f :=
  hf.1.elim Monotone.measurable Antitone.measurable

theorem isPointwiseCenteredBounded_monotoneUnitClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsPointwiseCenteredBounded P monotoneUnitClass :=
  isPointwiseCenteredBounded_of_envelope (G := fun _ => 1) (integrable_const 1) fun f hf z => by
    rw [abs_le]
    exact ⟨by linarith [(hf.2 z).1], (hf.2 z).2⟩

instance nonempty_monotoneUnitClass : Nonempty monotoneUnitClass :=
  ⟨⟨fun _ => 0, Or.inl monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩

/-- **Non-vacuity: the two-sample problem on the line** (an analogue of Example 3.8.4, p. 509,
for the monotone class of Theorem 2.7.9 in place of a VC class).
For any laws `P`, `Q` on `ℝ`, the class of monotone
functions `ℝ → [0, 1]` (which contains the indicators of the cells `(−∞, t]`, so the statistic
dominates the classical two-sample Kolmogorov–Smirnov statistic) satisfies the two-sample
theorem with Gaussian marginals of covariance `(1 − r) Σ_P + r Σ_Q`. -/
theorem weakConv_twoSampleProc_monotoneUnitClass (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ι : Type*} {l : Filter ι} [l.NeBot] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) :
    ∃ ν : Measure (LInf monotoneUnitClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : Set (LInf monotoneUnitClass), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw Q))
        (fun i ω => twoSampleProc (isPointwiseCenteredBounded_monotoneUnitClass P)
          (isPointwiseCenteredBounded_monotoneUnitClass Q) (m i) (n i) ω) l ν ∧
      ∀ k (c : Fin k → monotoneUnitClass), ν.map (coordVec c) = multivariateGaussian 0
        ((1 - r) • empiricalCovMatrix (canonLaw P) canonSample (fun j => (c j : ℝ → ℝ)) +
          r • empiricalCovMatrix (canonLaw Q) canonSample (fun j => (c j : ℝ → ℝ))) :=
  weakConv_twoSampleProc_of_l2Bracketing (fun _ hf => measurable_of_mem_monotoneUnitClass hf)
    l2BracketingIntegral_monotoneUnitClass_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
    _ _ hm hn hr

end Example

/-! ### §3.9: the independence empirical process -/

section LInfOps

variable {S T U : Type*}

/-- Reindexing `z ↦ z ∘ φ` from `ℓ^∞(T)` to `ℓ^∞(S)`. -/
noncomputable def lInfPrecomp (φ : S → T) (z : LInf T) : LInf S :=
  ⟨fun s => z (φ s), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨s, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z (φ s)⟩⟩

@[simp] theorem lInfPrecomp_apply (φ : S → T) (z : LInf T) (s : S) :
    lInfPrecomp φ z s = z (φ s) := rfl

/-- The reindexing `z ↦ z ∘ φ` is `1`-Lipschitz. -/
theorem lipschitzWith_lInfPrecomp (φ : S → T) : LipschitzWith 1 (lInfPrecomp φ) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun s => ?_
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) (φ s)

theorem continuous_lInfPrecomp (φ : S → T) : Continuous (lInfPrecomp φ) :=
  (lipschitzWith_lInfPrecomp φ).continuous

/-- The pointwise product `u ↦ a(φ u) b(ψ u)` of two bounded functions, reindexed. -/
noncomputable def lInfMulMap (φ : U → S) (ψ : U → T) (a : LInf S) (b : LInf T) : LInf U :=
  ⟨fun u => a (φ u) * b (ψ u), memℓp_infty_iff.2 ⟨‖a‖ * ‖b‖, by
    rintro _ ⟨u, rfl⟩
    refine (le_of_eq (norm_mul (a (φ u)) (b (ψ u)))).trans ?_
    exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero a _)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero b _) (norm_nonneg _) (norm_nonneg _)⟩⟩

@[simp] theorem lInfMulMap_apply (φ : U → S) (ψ : U → T) (a : LInf S) (b : LInf T) (u : U) :
    lInfMulMap φ ψ a b u = a (φ u) * b (ψ u) := rfl

theorem norm_lInfMulMap_le (φ : U → S) (ψ : U → T) (a : LInf S) (b : LInf T) :
    ‖lInfMulMap φ ψ a b‖ ≤ ‖a‖ * ‖b‖ :=
  lp.norm_le_of_forall_le (by positivity) fun u => by
    refine (le_of_eq (norm_mul (a (φ u)) (b (ψ u)))).trans ?_
    exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero a _)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero b _) (norm_nonneg _) (norm_nonneg _)

end LInfOps

section TightProduct

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)}

/-- **A vanishing multiple of a product of asymptotically tight norms tends to zero in outer
probability** (the library's own lemma; the step "`𝔾ₙ f (ℚₙ − Q) g` is asymptotically
negligible" in §3.9, p. 513). If `Xα` and `Yα` are asymptotically tight in normed groups and
`cα → 0`, then `P*(ε < cα ‖Xα‖ ‖Yα‖) → 0` for every `ε > 0`. -/
theorem tendsto_measure_lt_mul_norm_mul_norm {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {X : ∀ i, Ω i → E} {Y : ∀ i, Ω i → F}
    (hX : AsymptoticallyTight μ X l) (hY : AsymptoticallyTight μ Y l) {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ε < c i * (‖X i ω‖ * ‖Y i ω‖)}) l (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨J, hJ⟩ := exists_ofReal_one_div_lt hη
  have hε' : (0 : ℝ) < 1 / ((J : ℝ) + 1) := by positivity
  obtain ⟨K, hK, hlim⟩ := (asymptoticallyTight_prod_iff.1 ⟨hX, hY⟩) _ hε'
  obtain ⟨M₀, hM₀⟩ := (hK.isBounded.thickening (δ := 1)).subset_closedBall (0 : E × F)
  set M := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : Metric.thickening 1 K ⊆ Metric.closedBall (0 : E × F) M :=
    hM₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hev : ∀ᶠ i in l, |c i| * (M * M) < ε := by
    have : Tendsto (fun i => |c i| * (M * M)) l (𝓝 0) := by
      simpa using (hc.abs).mul_const (M * M)
    exact this.eventually (gt_mem_nhds hε)
  have hlt := eventually_lt_of_limsup_lt ((hlim 1 one_pos).trans_lt (hJ J le_rfl))
  filter_upwards [hev, hlt] with i hi hlti
  refine le_of_lt (lt_of_le_of_lt (measure_mono fun ω hω => ?_) hlti)
  intro hmem
  have hb := hM hmem
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
  have h1 : ‖X i ω‖ ≤ M := (le_max_left _ _).trans hb
  have h2 : ‖Y i ω‖ ≤ M := (le_max_right _ _).trans hb
  have : c i * (‖X i ω‖ * ‖Y i ω‖) ≤ |c i| * (M * M) :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖X i ω‖ * ‖Y i ω‖)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) hM0) (abs_nonneg _))
  exact absurd hω (not_lt.2 (this.trans hi.le))

end TightProduct

section Independence

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {H : Measure (𝒳 × 𝒴)}
  [IsProbabilityMeasure H] {𝓕 : Set (𝒳 → ℝ)} {𝓖 : Set (𝒴 → ℝ)}

/-- The class `{f ∘ π₁ : f ∈ 𝓕}` on `𝒳 × 𝒴` ("`𝓕` is `H`-Donsker" in Theorem 3.9.1 refers to
it). -/
def liftFstClass (𝓕 : Set (𝒳 → ℝ)) : Set (𝒳 × 𝒴 → ℝ) := (fun f z => f z.1) '' 𝓕

/-- The class `{g ∘ π₂ : g ∈ 𝓖}` on `𝒳 × 𝒴`. -/
def liftSndClass (𝓖 : Set (𝒴 → ℝ)) : Set (𝒳 × 𝒴 → ℝ) := (fun g z => g z.2) '' 𝓖

/-- The centered product `(f − Pf) × (g − Qg)` (§3.9, p. 513), with `Pf = ∫ f(x) dH(x, y)` and
`Qg = ∫ g(y) dH(x, y)` the marginal means. -/
noncomputable def centeredProd (H : Measure (𝒳 × 𝒴)) (f : 𝒳 → ℝ) (g : 𝒴 → ℝ) : 𝒳 × 𝒴 → ℝ :=
  fun z => (f z.1 - ∫ w, f w.1 ∂H) * (g z.2 - ∫ w, g w.2 ∂H)

/-- The class `{(f − Pf) × (g − Qg) : f ∈ 𝓕, g ∈ 𝓖}`. -/
noncomputable def centeredProdClass (H : Measure (𝒳 × 𝒴)) (𝓕 : Set (𝒳 → ℝ)) (𝓖 : Set (𝒴 → ℝ)) :
    Set (𝒳 × 𝒴 → ℝ) :=
  image2 (centeredProd H) 𝓕 𝓖

/-- The index map `(f, g) ↦ (f − Pf) × (g − Qg)`. -/
noncomputable def centeredProdIndex (H : Measure (𝒳 × 𝒴)) (𝓕 : Set (𝒳 → ℝ)) (𝓖 : Set (𝒴 → ℝ)) :
    𝓕 × 𝓖 → centeredProdClass H 𝓕 𝓖 :=
  fun p => ⟨centeredProd H p.1 p.2, mem_image2_of_mem p.1.2 p.2.2⟩

/-- The index map `(f, g) ↦ f ∘ π₁`. -/
def liftFstIndex (𝓕 : Set (𝒳 → ℝ)) (𝓖 : Set (𝒴 → ℝ)) :
    𝓕 × 𝓖 → liftFstClass (𝒴 := 𝒴) 𝓕 :=
  fun p => ⟨fun z => (p.1 : 𝒳 → ℝ) z.1, mem_image_of_mem _ p.1.2⟩

/-- The index map `(f, g) ↦ g ∘ π₂`. -/
def liftSndIndex (𝓕 : Set (𝒳 → ℝ)) (𝓖 : Set (𝒴 → ℝ)) :
    𝓕 × 𝓖 → liftSndClass (𝒳 := 𝒳) 𝓖 :=
  fun p => ⟨fun z => (p.2 : 𝒴 → ℝ) z.2, mem_image_of_mem _ p.2.2⟩

/-- **The independence empirical process** (§3.9, p. 513), third representation:
`ℤₙ(f, g) = 𝔾ₙ((f − Pf) × (g − Qg)) − 𝔾ₙ(f ∘ π₁) · n^{-1/2} 𝔾ₙ(g ∘ π₂)`, where
`n^{-1/2} 𝔾ₙ(g ∘ π₂) = (ℚₙ − Q) g`, as an element of `ℓ^∞(𝓕 × 𝓖)`, at the sample
`y = ((X₁, Y₁), …, (Xₙ, Yₙ))`. `indepProc_apply` gives the defining form
`√n((ℍₙ − ℙₙ × ℚₙ)(f × g) − (H − P × Q)(f × g))`. -/
noncomputable def indepProc (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) {n : ℕ}
    (y : Fin n → 𝒳 × 𝒴) : LInf (𝓕 × 𝓖) :=
  lInfPrecomp (centeredProdIndex H 𝓕 𝓖) (empProcLInfOf H hBC y) -
    (Real.sqrt n)⁻¹ • lInfMulMap (liftFstIndex 𝓕 𝓖) (liftSndIndex 𝓕 𝓖)
      (empProcLInfOf H hBA y) (empProcLInfOf H hBB y)

/-- The algebraic identity behind the third representation of `ℤₙ` (§3.9, p. 513). -/
theorem indep_algebra {n : ℕ} (a : Fin n → ℝ) (b : Fin n → ℝ) (A B C : ℝ) :
    (Real.sqrt n)⁻¹ * ∑ i, ((a i - A) * (b i - B) - (C - A * B)) -
      (Real.sqrt n)⁻¹ * (((Real.sqrt n)⁻¹ * ∑ i, (a i - A)) *
        ((Real.sqrt n)⁻¹ * ∑ i, (b i - B))) =
    Real.sqrt n * (((n : ℝ)⁻¹ * ∑ i, a i * b i - ((n : ℝ)⁻¹ * ∑ i, a i) *
      ((n : ℝ)⁻¹ * ∑ i, b i)) - (C - A * B)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨t, ht, htn, hts⟩ : ∃ t : ℝ, 0 < t ∧ (n : ℝ) = t * t ∧ Real.sqrt n = t :=
    ⟨Real.sqrt n, Real.sqrt_pos.2 hn', (Real.mul_self_sqrt hn'.le).symm, rfl⟩
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hts, htn]
  field_simp
  ring

/-- **The defining form of the independence process** (§3.9, p. 513): for `f`, `g` with
`f ∘ π₁`, `g ∘ π₂`, `f × g` integrable under `H`,
`ℤₙ(f, g) = √n((ℍₙ(f × g) − ℙₙ f ℚₙ g) − (H(f × g) − Pf Qg))`. -/
theorem indepProc_apply (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) {n : ℕ}
    (y : Fin n → 𝒳 × 𝒴) (p : 𝓕 × 𝓖)
    (hf : Integrable (fun z : 𝒳 × 𝒴 => (p.1 : 𝒳 → ℝ) z.1) H)
    (hg : Integrable (fun z : 𝒳 × 𝒴 => (p.2 : 𝒴 → ℝ) z.2) H)
    (hfg : Integrable (fun z : 𝒳 × 𝒴 => (p.1 : 𝒳 → ℝ) z.1 * (p.2 : 𝒴 → ℝ) z.2) H) :
    indepProc hBC hBA hBB y p = Real.sqrt n *
      (((n : ℝ)⁻¹ * ∑ i, (p.1 : 𝒳 → ℝ) (y i).1 * (p.2 : 𝒴 → ℝ) (y i).2 -
          ((n : ℝ)⁻¹ * ∑ i, (p.1 : 𝒳 → ℝ) (y i).1) * ((n : ℝ)⁻¹ * ∑ i, (p.2 : 𝒴 → ℝ) (y i).2)) -
        ((∫ z, (p.1 : 𝒳 → ℝ) z.1 * (p.2 : 𝒴 → ℝ) z.2 ∂H) -
          (∫ z, (p.1 : 𝒳 → ℝ) z.1 ∂H) * ∫ z, (p.2 : 𝒴 → ℝ) z.2 ∂H)) := by
  obtain ⟨f, g⟩ := p
  set A := ∫ z, (f : 𝒳 → ℝ) z.1 ∂H
  set B := ∫ z, (g : 𝒴 → ℝ) z.2 ∂H
  set C := ∫ z, (f : 𝒳 → ℝ) z.1 * (g : 𝒴 → ℝ) z.2 ∂H
  dsimp only at hf hg hfg
  have hint : ∫ z, centeredProd H f g z ∂H = C - A * B := by
    have e : centeredProd H f g = fun z => ((f : 𝒳 → ℝ) z.1 * (g : 𝒴 → ℝ) z.2 -
        B * (f : 𝒳 → ℝ) z.1) - (A * (g : 𝒴 → ℝ) z.2 - A * B) := by
      funext z; simp only [centeredProd, A, B]; ring
    have h1 := integral_sub (hfg.sub (hf.const_mul B))
      ((hg.const_mul A).sub (integrable_const (A * B)))
    have h2 := integral_sub hfg (hf.const_mul B)
    have h3 := integral_sub (hg.const_mul A) (integrable_const (μ := H) (A * B))
    simp only [Pi.sub_apply] at h1 h2 h3
    rw [e, h1, h2, h3, integral_const_mul, integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, A, B, C]
    ring
  simp only [indepProc, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    lInfPrecomp_apply, lInfMulMap_apply, empProcLInfOf_apply, empProc, centeredProdIndex,
    liftFstIndex, liftSndIndex]
  rw [hint]
  exact indep_algebra _ _ A B C

/-- **Theorem 3.9.1** (p. 514), the library's form. Let the centered product class
`{(f − Pf) × (g − Qg)}` and the lifted classes `{f ∘ π₁ : f ∈ 𝓕}`, `{g ∘ π₂ : g ∈ 𝓖}` be
`H`-Donsker. Then the independence processes `ℤₙ` converge weakly in `ℓ^∞(𝓕 × 𝓖)` to the
tight law of `ℤ_H(f, g) = 𝔾_H((f − Pf) × (g − Qg))`: the image of the limit `ν` of the
empirical process on the centered product class under `z ↦ z((f − Pf) × (g − Qg))`.

Deviation from the book: the book assumes `𝓕 × 𝓖`, `𝓕`, `𝓖` `H`-Donsker and `‖P‖_𝓕`,
`‖Q‖_𝓖 < ∞`, and applies Slutsky's lemma to the third representation. The Slutsky argument
needs `𝔾ₙ` on the centered products to converge, which follows from the book's hypotheses:
`𝔾ₙ((f − Pf)(g − Qg)) = 𝔾ₙ(fg) − Qg 𝔾ₙ(f ∘ π₁) − Pf 𝔾ₙ(g ∘ π₂)` is a bounded linear image of
`𝔾ₙ` on the finite union `𝓕 × 𝓖 ∪ 𝓕 ∘ π₁ ∪ 𝓖 ∘ π₂` (Donsker as a finite union of Donsker
classes, the coefficients bounded by `‖P‖_𝓕`, `‖Q‖_𝓖`), followed by precomposition with a
section of `centeredProdIndex`. Here the Donsker property of the centered product class is the
hypothesis; `𝓕 × 𝓖` itself need not be Donsker. `EmpiricalProcess.Donsker.Unions` derives it
(`isDonsker_centeredProdClass`, from the union `𝓕 × 𝓖 ∪ 𝓕 ∘ π₁ ∪ 𝓖 ∘ π₂` being Donsker) and
gives the library's `L₂(P)` analogue of the theorem under the book's hypotheses
(`weakConv_indepProc_of_isDonskerL2`); finite unions are formalized only for `IsDonskerL2`. (The
centered class is not covered by Theorem 2.10.8 / Example 2.10.9, p. 284: its members couple
`f` and `g` and have index-dependent coefficients.) No measurability of the members is
needed. The book's display of `ℤ_H` on p. 514 writes `g − Pg`; the intended `g − Qg` is used
here. -/
theorem weakConv_indepProc (hC : IsDonsker H (centeredProdClass H 𝓕 𝓖))
    (hA : IsDonsker H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonsker H (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) :
    ∃ ν : Measure (LInf (centeredProdClass H 𝓕 𝓖)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : Set (LInf (centeredProdClass H 𝓕 𝓖)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => empProcLInfOf H hBC (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 × 𝓖)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖)) K) ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => indepProc hBC hBA hBB (fun i : Fin n => canonSample i ω)) atTop
        (ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖))) := by
  obtain ⟨hBC', ν, hν, htν, hwC⟩ := hC
  obtain ⟨hBA', νA, hνA, htA, hwA⟩ := hA
  obtain ⟨hBB', νB, hνB, htB, hwB⟩ := hB
  have hwC : WeakConv (fun _ : ℕ => canonLaw H)
      (fun n ω => empProcLInfOf H hBC (fun i : Fin n => canonSample i ω)) atTop ν := hwC
  have hwA : WeakConv (fun _ : ℕ => canonLaw H)
      (fun n ω => empProcLInfOf H hBA (fun i : Fin n => canonSample i ω)) atTop νA := hwA
  have hwB : WeakConv (fun _ : ℕ => canonLaw H)
      (fun n ω => empProcLInfOf H hBB (fun i : Fin n => canonSample i ω)) atTop νB := hwB
  have hW := hwC.map (continuous_lInfPrecomp (centeredProdIndex H 𝓕 𝓖))
  have htW := isTight_map_of_continuous htν (continuous_lInfPrecomp (centeredProdIndex H 𝓕 𝓖))
  have hA' := (asymptoticallyTight_and_marginals_of_weakConv htA hwA).1
  have hB' := (asymptoticallyTight_and_marginals_of_weakConv htB hwB).1
  have hc : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    exact this
  have hR := tendsto_measure_lt_mul_norm_mul_norm hA' hB' hc
  have hW' := weakConv_add_const (c := (0 : LInf (𝓕 × 𝓖))) hW
    (Y := fun (n : ℕ) ω => -((Real.sqrt n)⁻¹ • lInfMulMap (liftFstIndex 𝓕 𝓖) (liftSndIndex 𝓕 𝓖)
      (empProcLInfOf H hBA (fun i : Fin n => canonSample i ω))
      (empProcLInfOf H hBB (fun i : Fin n => canonSample i ω)))) fun ε hε => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hR ε hε)
      (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at hω ⊢
    exact hω.trans_le (mul_le_mul_of_nonneg_left (norm_lInfMulMap_le _ _ _ _)
      (inv_nonneg.2 (Real.sqrt_nonneg _)))
  simp only [add_zero, ← sub_eq_add_neg] at hW'
  rw [Measure.map_id' ] at hW'
  exact ⟨ν, hν, htν, hwC, htW, hW'⟩

/-- **The independence statistic** (p. 514): under the hypotheses of `weakConv_indepProc`,
`‖ℤₙ‖_{𝓕×𝓖} ⇝ ‖ℤ_H‖_{𝓕×𝓖}`. Under `H = P × Q` (and integrability of `f ∘ π₁`, `g ∘ π₂`,
`f × g`), `‖ℤₙ‖ = Kₙ = √n ‖ℍₙ − ℙₙ × ℚₙ‖_{𝓕×𝓖}` by `indepProc_apply`. -/
theorem weakConv_norm_indepProc (hC : IsDonsker H (centeredProdClass H 𝓕 𝓖))
    (hA : IsDonsker H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonsker H (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) :
    ∃ ν : Measure (LInf (centeredProdClass H 𝓕 𝓖)),
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => empProcLInfOf H hBC (fun i : Fin n => canonSample i ω)) atTop ν ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => ‖indepProc hBC hBA hBB (fun i : Fin n => canonSample i ω)‖) atTop
        ((ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖))).map (‖·‖)) := by
  obtain ⟨ν, -, -, hwC, -, hw⟩ := weakConv_indepProc hC hA hB hBC hBA hBB
  exact ⟨ν, hwC, hw.map continuous_norm⟩

end Independence

section IndependenceNull

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (P : Measure 𝒳)
  (Q : Measure 𝒴) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Under `H = P × Q`, the marginal mean `∫ f(x) dH(x, y)` is `Pf`. -/
theorem integral_fst_prod (f : 𝒳 → ℝ) : ∫ z, f z.1 ∂P.prod Q = ∫ x, f x ∂P := by
  have := integral_prod_mul (μ := P) (ν := Q) f (fun _ => (1 : ℝ))
  simpa using this

/-- Under `H = P × Q`, the marginal mean `∫ g(y) dH(x, y)` is `Qg`. -/
theorem integral_snd_prod (g : 𝒴 → ℝ) : ∫ z, g z.2 ∂P.prod Q = ∫ y, g y ∂Q := by
  have := integral_prod_mul (μ := P) (ν := Q) (fun _ => (1 : ℝ)) g
  simpa using this

/-- **The covariance of the limit independence process under the null hypothesis** (§3.9,
p. 514): for `H = P × Q`,
`H[((f₁ − Pf₁) × (g₁ − Qg₁)) ((f₂ − Pf₂) × (g₂ − Qg₂))] =
  P[(f₁ − Pf₁)(f₂ − Pf₂)] · Q[(g₁ − Qg₁)(g₂ − Qg₂)]`,
i.e. `(Pf₁f₂ − Pf₁Pf₂)(Qg₁g₂ − Qg₁Qg₂)` for square-integrable members. (The centered products
have mean zero when `f`, `g` are integrable, so this is their covariance.) No integrability is
needed for the identity itself (Bochner integrals of non-integrable functions are `0` on both
sides). -/
theorem integral_centeredProd_mul_centeredProd_prod (f₁ f₂ : 𝒳 → ℝ) (g₁ g₂ : 𝒴 → ℝ) :
    ∫ z, centeredProd (P.prod Q) f₁ g₁ z * centeredProd (P.prod Q) f₂ g₂ z ∂P.prod Q =
      (∫ x, (f₁ x - ∫ x, f₁ x ∂P) * (f₂ x - ∫ x, f₂ x ∂P) ∂P) *
        ∫ y, (g₁ y - ∫ y, g₁ y ∂Q) * (g₂ y - ∫ y, g₂ y ∂Q) ∂Q := by
  simp only [centeredProd, integral_fst_prod, integral_snd_prod]
  rw [← integral_prod_mul]
  congr 1
  funext z
  ring

end IndependenceNull

end EmpiricalProcess
