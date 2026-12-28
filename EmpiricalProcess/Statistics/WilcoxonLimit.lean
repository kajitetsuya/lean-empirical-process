/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov
import EmpiricalProcess.Statistics.DeltaMethodExamplesStopped
import EmpiricalProcess.Statistics.CopulaSklar
import EmpiricalProcess.Statistics.GaussianUpperQuantile
import EmpiricalProcess.Bootstrap.Exchangeable
import EmpiricalProcess.Donsker.CharacterizationSufficiency

/-!
# The Wilcoxon statistic: joint limit, Mann–Whitney form and null distribution

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Example 3.10.19 (pp. 528–529), which applies Lemma 3.10.18 (p. 528) to the Mann–Whitney form
`∫ 𝔽_m d𝔾_n` of the Wilcoxon statistic. `Statistics/DeltaMethodExamplesCLT.lean`
(`weakConv_wilcoxon_empirical`) proves the joint weak convergence of
`√(mn/N)((𝔽_m, 𝔾_n) − (F, G))` and the delta method, and `Statistics/DeltaMethodExamplesCov.lean`
(`weakConv_wilcoxon_gaussian`) identifies the limit of the statistic as
`N(0, (1 − λ) var G(X−) + λ var F(Y))`. This file adds the finite-dimensional identification of
the joint limit, the Mann–Whitney count, the `√N` normalization and the null distribution;
the independence of the two Brownian bridges is shown at the level of finite-dimensional laws.

## Main declarations

* `stieltjesMap_wilcoxonEmpPair`: `∫ 𝔽_m d𝔾_n = (mn)⁻¹ #{(i, j) : X_i ≤ Y_j}`, the
  Mann–Whitney count.
* `cdfBridgeCovMatrix`, `empiricalCovMatrix_wilcoxonFn`: the covariance matrix
  `(F(s_i ∧ s_j) − F(s_i) F(s_j))_{ij}` of the `F`-Brownian bridge.
* `map_coordVec_prod_of_weakConv_wilcoxon`: **the joint limit consists of independent scaled
  Brownian bridges**. If `√(mn/N)((𝔽_m, 𝔾_n) − (F, G)) ⇝ L` (a Borel probability law on
  `ℓ^∞(ℝ) × ℓ^∞(ℝ)`), then for all points `s_1, …, s_a` and `t_1, …, t_b` the law of
  `((z₁(s_i))_i, (z₂(t_j))_j)` under `L` is the product
  `N(0, (1 − λ) Σ_F(s)) ⊗ N(0, λ Σ_G(t))`: the two components are independent, distributed as
  `√(1 − λ) 𝔾_F` and `√λ 𝔾_G` at the level of finite-dimensional laws. Since `L` is tight, these
  laws determine it (a tight law on `ℓ^∞` is determined by its marginals, Lemma 1.5.3, p. 34,
  applied on `ℓ^∞(ℝ ⊕ ℝ)`); that step is not formalized here.
* `weakConv_wilcoxon_joint`: the end-to-end statement: the joint weak convergence to this `L`,
  the normal law `L ∘ φ'⁻¹ = N(0, wilcoxonVar P Q λ)` of the limit `φ'(Z₁, Z₂)`, and
  `√(mn/N)(∫ 𝔽_m d𝔾_n − P(X ≤ Y)) ⇝ N(0, wilcoxonVar P Q λ)`.
* `weakConv_sqrt_add_wilcoxon_gaussian`: with the normalization `√N`, `λ ∈ (0, 1)`,
  `√N(∫ 𝔽_m d𝔾_n − P(X ≤ Y)) ⇝ N(0, wilcoxonVar P Q λ / (λ(1 − λ)))`.
* Continuous `F = G` (the null hypothesis of the two-sample test): `map_cdf_eq_unifUnitIcc`
  (the probability integral transform: `F(X)` is uniform on `[0, 1]`),
  `variance_cdf_of_noAtoms` (`var F(X) = 1/12`), `integral_cdf_of_noAtoms` (`E F(X) = 1/2`),
  `measureReal_le_of_noAtoms` (`P(X ≤ Y) = 1/2`), `wilcoxonVar_self_of_noAtoms`
  (`wilcoxonVar P P λ = 1/12` for every `λ`); `weakConv_wilcoxon_null`
  (`√(mn/N)(∫ 𝔽_m d𝔾_n − 1/2) ⇝ N(0, 1/12)`) and `weakConv_sqrt_add_wilcoxon_null`
  (`√N(∫ 𝔽_m d𝔾_n − 1/2) ⇝ N(0, 1/(12 λ(1 − λ)))`).
* Non-vacuity: `cdfBridgeCovMatrix_unifUnitIcc` (a nonzero covariance entry for the uniform
  law), `weakConv_mannWhitney_unifUnitIcc` (two uniform samples of equal size `k`:
  `√(2k)(k⁻² #{X_i ≤ Y_j} − 1/2) ⇝ N(0, 1/3)`).

## Deviations and generality

* `P`, `Q` are arbitrary laws on `ℝ`; `m, n → ∞` along arbitrary sequences with `m/N → λ`,
  `λ ∈ [0, 1]` (`λ ∈ (0, 1)` for the `√N` normalization). The book's variance
  `λ var F(Y) + (1 − λ) var G(X)` holds for continuous `G`; with atoms `var G(X)` must be
  replaced by `var G(X−)` (`wilcoxonVar`, `wilcoxon_atom_variances` in
  `Statistics/DeltaMethodExamplesCov.lean`).
* The independence of the two limit components is stated through the finite-dimensional laws of
  `L`, not as a product of measures on `ℓ^∞(ℝ) × ℓ^∞(ℝ)` (whose Borel σ-field is not the
  product σ-field, the space being non-separable).
* The book's alternative route through the representation of Theorem 3.10.4 is not used: the
  derivative evaluated at the empirical pair is an exact sum of two independent centered
  averages (`stieltjesDerivAt_wilcoxon_emp`), whose central limit theorem identifies the law.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### The Mann–Whitney count -/

/-- **The Mann–Whitney form** (p. 528): `∫ 𝔽_m d𝔾_n = (mn)⁻¹ #{(i, j) : X_i ≤ Y_j}`. -/
theorem stieltjesMap_wilcoxonEmpPair (m n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    stieltjesMap (wilcoxonEmpPair m n ω) =
      ((m : ℝ) * n)⁻¹ *
        ((Finset.univ.filter fun p : Fin m × Fin n => ω.1 p.1 ≤ ω.2 p.2).card : ℝ) := by
  rw [stieltjesMap, wilcoxonEmpPair]
  dsimp only
  rw [stieltjesInt_empCdfLInf]
  simp_rw [empCdfLInf_apply]
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω.1 i ≤ ω.2 j <;> simp [indicator, h, mul_comm]

/-! ### Independent sequences on a product space -/

/-- Weak convergence of independent components: if `A_α ⇝ L₁` on `(Ω₁ α, μ₁ α)` and
`B_α ⇝ L₂` on `(Ω₂ α, μ₂ α)`, with measurable maps into separable metric spaces, then
`(A_α(ω₁), B_α(ω₂)) ⇝ L₁ ⊗ L₂` under `μ₁ α ⊗ μ₂ α`. -/
private theorem weakConv_prodMk_of_measurable {ι : Type*} {l : Filter ι} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)] {μ₁ : ∀ i, Measure (Ω₁ i)}
    {μ₂ : ∀ i, Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (μ₁ i)]
    [∀ i, IsProbabilityMeasure (μ₂ i)] {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [PseudoMetricSpace F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {A : ∀ i, Ω₁ i → E} {B : ∀ i, Ω₂ i → F}
    (hAm : ∀ i, Measurable (A i)) (hBm : ∀ i, Measurable (B i)) {L₁ : Measure E}
    {L₂ : Measure F} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂]
    (hA : WeakConv μ₁ A l L₁) (hB : WeakConv μ₂ B l L₂) :
    WeakConv (fun i => (μ₁ i).prod (μ₂ i)) (fun i ω => (A i ω.1, B i ω.2)) l (L₁.prod L₂) := by
  let p₁ : ι → ProbabilityMeasure E := fun i => ⟨(μ₁ i).map (A i), inferInstance⟩
  let p₂ : ι → ProbabilityMeasure F := fun i => ⟨(μ₂ i).map (B i), inferInstance⟩
  have h₁ : Tendsto p₁ l (𝓝 ⟨L₁, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => by
      simpa only [ProbabilityMeasure.coe_mk, p₁, outerExp_comp_eq_integral_map (hAm _)] using hA f
  have h₂ : Tendsto p₂ l (𝓝 ⟨L₂, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => by
      simpa only [ProbabilityMeasure.coe_mk, p₂, outerExp_comp_eq_integral_map (hBm _)] using hB f
  have hprod := ((ProbabilityMeasure.continuous_prod (α := E) (β := F)).tendsto
    (⟨L₁, inferInstance⟩, ⟨L₂, inferInstance⟩)).comp (h₁.prodMk_nhds h₂)
  intro f
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hprod f
  simp only [Function.comp_apply, p₁, p₂] at this
  refine this.congr fun i => ?_
  show ∫ ω, f ω ∂((μ₁ i).map (A i)).prod ((μ₂ i).map (B i)) =
    outerExp ((μ₁ i).prod (μ₂ i)) fun ω => f (A i ω.1, B i ω.2)
  rw [outerExp_comp_eq_integral_map (Z := fun ω : Ω₁ i × Ω₂ i => (A i ω.1, B i ω.2))
    (((hAm i).comp measurable_fst).prodMk
      ((hBm i).comp measurable_snd)), Measure.map_prod_map _ _ (hAm i) (hBm i)]
  rfl

/-! ### The joint limit: independent scaled Brownian bridges -/

/-- The covariance matrix `(F(s_i ∧ s_j) − F(s_i) F(s_j))_{ij}` of the `F`-Brownian bridge at
the points `s_1, …, s_k`, `F` the distribution function of `P`. -/
noncomputable def cdfBridgeCovMatrix (P : Measure ℝ) {k : ℕ} (s : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => cdf P (min (s i) (s j)) - cdf P (s i) * cdf P (s j)

theorem memLp_of_mem_wilcoxonClass (P : Measure ℝ) [IsProbabilityMeasure P] {f : ℝ → ℝ}
    (hf : f ∈ wilcoxonClass) : MemLp f 2 P :=
  MemLp.of_bound (measurable_of_mem_wilcoxonClass hf).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_wilcoxonClass hf x)

/-- The covariance matrix of the indicators `1{· ≤ s_j}` is the Brownian-bridge covariance. -/
theorem empiricalCovMatrix_wilcoxonFn (P : Measure ℝ) [IsProbabilityMeasure P] {k : ℕ}
    (s : Fin k → ℝ) :
    empiricalCovMatrix (canonLaw P) canonSample
        (fun j => ((wilcoxonFn (s j) : wilcoxonClass) : ℝ → ℝ)) = cdfBridgeCovMatrix P s := by
  ext i j
  rw [empiricalCovMatrix_canonLaw_apply P
    (fun j => measurable_of_mem_wilcoxonClass (wilcoxonFn (s j)).2) i j]
  simp only [coe_wilcoxonFn, cdfBridgeCovMatrix, Matrix.of_apply]
  rw [covariance_indicator_one measurableSet_Iic measurableSet_Iic, Iic_inter_Iic,
    ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real]

theorem posSemidef_cdfBridgeCovMatrix (P : Measure ℝ) [IsProbabilityMeasure P] {k : ℕ}
    (s : Fin k → ℝ) : (cdfBridgeCovMatrix P s).PosSemidef := by
  rw [← empiricalCovMatrix_wilcoxonFn]
  exact posSemidef_empiricalCovMatrix_canon (fun f hf => memLp_of_mem_wilcoxonClass P hf)
    (fun j => wilcoxonFn (s j))

/-- The scaled one-sample coordinates `a_k (𝔾_{m_k}(1{· ≤ s_j}))_j` converge to
`N(0, c² Σ_F(s))` when `a_k → c`. -/
private theorem weakConv_coordVec_wilcoxon_one (P : Measure ℝ) [IsProbabilityMeasure P]
    (hB : IsPointwiseCenteredBounded P wilcoxonClass) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) {k : ℕ} (s : Fin k → ℝ) :
    WeakConv (fun _ : ℕ => canonLaw P)
      (fun i ω => a i • coordVec (wilcoxonFn ∘ s)
        (empProcLInfOf P hB fun j : Fin (m i) => canonSample j ω)) atTop
      (multivariateGaussian 0 (c ^ 2 • cdfBridgeCovMatrix P s)) := by
  have h1 : WeakConv (fun _ : ℕ => canonLaw P)
      (fun i ω => coordVec (wilcoxonFn ∘ s)
        (empProcLInfOf P hB fun j : Fin (m i) => canonSample j ω)) atTop
      (multivariateGaussian 0 (cdfBridgeCovMatrix P s)) := by
    have h := weakConv_coordVec_empProcLInfOf hB
      (fun f hf => measurable_of_mem_wilcoxonClass hf)
      (fun f hf => memLp_of_mem_wilcoxonClass P hf) (wilcoxonFn ∘ s)
    rw [show (fun j => ((wilcoxonFn ∘ s) j : ℝ → ℝ)) =
      fun j => ((wilcoxonFn (s j) : wilcoxonClass) : ℝ → ℝ) from rfl,
      empiricalCovMatrix_wilcoxonFn] at h
    exact fun f => (h f).comp hm
  have h2 := weakConv_smul_const h1 (Y := fun i _ => a i) (tendsto_measure_dist_const_lt _ ha)
  rwa [multivariateGaussian_map_const_smul (posSemidef_cdfBridgeCovMatrix P s)] at h2

private theorem coordVec_wilcoxon_fst (P : Measure ℝ) [IsProbabilityMeasure P]
    (hB : IsPointwiseCenteredBounded P wilcoxonClass) (m n : ℕ) {k : ℕ} (s : Fin k → ℝ)
    (x : ℕ → ℝ) :
    coordVec s (wilcoxonRate m n • (empCdfLInf (fun i : Fin m => x i) - cdfLInf P)) =
      Real.sqrt ((n : ℝ) / (m + n)) • coordVec (wilcoxonFn ∘ s)
        (empProcLInfOf P hB fun j : Fin m => canonSample j x) := by
  refine PiLp.ext fun j => ?_
  simp only [coordVec, PiLp.smul_apply, PiLp.toLp_apply, FunLike.coe_smul, FunLike.coe_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, empProcLInfOf_apply, Function.comp_apply,
    coe_wilcoxonFn]
  rw [sqrt_mul_empProc_Iic, wilcoxonRate]
  congr 2
  ring

/-- **Example 3.10.19, the joint limit** (p. 529): if `√(mn/N)((𝔽_m, 𝔾_n) − (F, G)) ⇝ L` with
`m, n → ∞` and `m/N → λ`, then for all points `s_1, …, s_a` and `t_1, …, t_b` the law of
`((z₁(s_i))_i, (z₂(t_j))_j)` under `L` is `N(0, (1 − λ) Σ_F(s)) ⊗ N(0, λ Σ_G(t))`, with
`Σ_F(s) = (F(s_i ∧ s_l) − F(s_i) F(s_l))` the `F`-Brownian-bridge covariance: the limit is the
law of `(√(1 − λ) 𝔾_F, √λ 𝔾_G)` for independent `F`- and `G`-Brownian bridges, in the sense of
finite-dimensional laws. No hypothesis on `P`, `Q`. -/
theorem map_coordVec_prod_of_weakConv_wilcoxon [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) {lam : ℝ}
    (hlam : Tendsto (fun k => (m k : ℝ) / (m k + n k)) atTop (𝓝 lam))
    {L : Measure (LInf ℝ × LInf ℝ)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
      (fun k ω => wilcoxonRate (m k) (n k) •
        (wilcoxonEmpPair (m k) (n k) ω - (cdfLInf P, cdfLInf Q))) atTop L)
    {a b : ℕ} (s : Fin a → ℝ) (t : Fin b → ℝ) :
    L.map (fun p => (coordVec s p.1, coordVec t p.2)) =
      (multivariateGaussian 0 ((1 - lam) • cdfBridgeCovMatrix P s)).prod
        (multivariateGaussian 0 (lam • cdfBridgeCovMatrix Q t)) := by
  obtain ⟨hl0, hl1⟩ := mem_Icc_of_tendsto_div_add hlam
  obtain ⟨hBP, -⟩ := exists_weakConv_wilcoxonClass P
  obtain ⟨hBQ, -⟩ := exists_weakConv_wilcoxonClass Q
  have hA := weakConv_coordVec_wilcoxon_one P hBP hm (tendsto_sqrt_div_add hm hlam) s
  have hB := weakConv_coordVec_wilcoxon_one Q hBQ hn
    ((Real.continuous_sqrt.tendsto _).comp hlam) t
  rw [Real.sq_sqrt (sub_nonneg.2 hl1)] at hA
  rw [Real.sq_sqrt hl0] at hB
  have hAm : ∀ i, Measurable fun ω : ℕ → ℝ => Real.sqrt ((n i : ℝ) / (m i + n i)) •
      coordVec (wilcoxonFn ∘ s) (empProcLInfOf P hBP fun j : Fin (m i) => canonSample j ω) :=
    fun i => (measurable_coordVec_empProcLInfOf
      (fun f hf => measurable_of_mem_wilcoxonClass hf) hBP (wilcoxonFn ∘ s) (m i)).const_smul
        (Real.sqrt ((n i : ℝ) / (m i + n i)))
  have hBm : ∀ i, Measurable fun ω : ℕ → ℝ => Real.sqrt ((m i : ℝ) / (m i + n i)) •
      coordVec (wilcoxonFn ∘ t) (empProcLInfOf Q hBQ fun j : Fin (n i) => canonSample j ω) :=
    fun i => (measurable_coordVec_empProcLInfOf
      (fun f hf => measurable_of_mem_wilcoxonClass hf) hBQ (wilcoxonFn ∘ t) (n i)).const_smul
        (Real.sqrt ((m i : ℝ) / (m i + n i)))
  have hprod := weakConv_prodMk_of_measurable hAm hBm hA hB
  have hmap := hL.map (g := fun p : LInf ℝ × LInf ℝ => (coordVec s p.1, coordVec t p.2))
    (((continuous_coordVec s).comp continuous_fst).prodMk
      ((continuous_coordVec t).comp continuous_snd))
  refine hmap.unique (hprod.congr_eventually (Eventually.of_forall fun i ω => ?_))
  refine Prod.ext ?_ ?_
  · change _ = coordVec s (wilcoxonRate (m i) (n i) •
      (empCdfLInf (fun j : Fin (m i) => ω.1 j) - cdfLInf P))
    exact (coordVec_wilcoxon_fst P hBP (m i) (n i) s ω.1).symm
  · change _ = coordVec t (wilcoxonRate (m i) (n i) •
      (empCdfLInf (fun j : Fin (n i) => ω.2 j) - cdfLInf Q))
    rw [show wilcoxonRate (m i) (n i) = wilcoxonRate (n i) (m i) by
      rw [wilcoxonRate, wilcoxonRate, mul_comm, add_comm]]
    have h := coordVec_wilcoxon_fst Q hBQ (n i) (m i) t ω.2
    rw [add_comm ((n i : ℝ))] at h
    exact h.symm

/-- **Example 3.10.19 (Wilcoxon), as stated in the book** (pp. 528–529): for independent i.i.d.
samples `X_1, …, X_m ∼ P` and `Y_1, …, Y_n ∼ Q` on `ℝ` with `m, n → ∞` and `m/N → λ`, there is
a tight Borel law `L` on `ℓ^∞(ℝ) × ℓ^∞(ℝ)` such that
* `√(mn/N)((𝔽_m, 𝔾_n) − (F, G)) ⇝ L` (so `L` is unique);
* the finite-dimensional laws of `L` are those of `(√(1 − λ) 𝔾_F, √λ 𝔾_G)` with independent
  `F`- and `G`-Brownian bridges (`map_coordVec_prod_of_weakConv_wilcoxon`);
* the image of `L` under the derivative `φ'_{F,G}(α, β) = ∫ F dβ + ∫ α dG` of Lemma 3.10.18 is
  `N(0, (1 − λ) var G(X−) + λ var F(Y))` (`wilcoxonVar`);
* `√(mn/N)(∫ 𝔽_m d𝔾_n − P(X ≤ Y)) ⇝ N(0, (1 − λ) var G(X−) + λ var F(Y))`. -/
theorem weakConv_wilcoxon_joint [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) {lam : ℝ}
    (hlam : Tendsto (fun k => (m k : ℝ) / (m k + n k)) atTop (𝓝 lam)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
        (fun k ω => wilcoxonRate (m k) (n k) •
          (wilcoxonEmpPair (m k) (n k) ω - (cdfLInf P, cdfLInf Q))) atTop L ∧
      (∀ (a b : ℕ) (s : Fin a → ℝ) (t : Fin b → ℝ),
        L.map (fun p => (coordVec s p.1, coordVec t p.2)) =
          (multivariateGaussian 0 ((1 - lam) • cdfBridgeCovMatrix P s)).prod
            (multivariateGaussian 0 (lam • cdfBridgeCovMatrix Q t))) ∧
      L.map (stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤) =
        gaussianReal 0 (wilcoxonVar P Q lam).toNNReal ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
        (fun k ω => wilcoxonRate (m k) (n k) •
          (stieltjesMap (wilcoxonEmpPair (m k) (n k) ω) - (P.prod Q).real {p | p.1 ≤ p.2}))
        atTop (gaussianReal 0 (wilcoxonVar P Q lam).toNNReal) := by
  obtain ⟨L, -, hL, htight, -, hconv, -⟩ := weakConv_wilcoxon_empirical P Q hm hn hlam
  obtain ⟨L', hL', hconv', hmap, hstat⟩ := weakConv_wilcoxon_gaussian P Q hm hn hlam
  have hLL : L' = L := hconv'.unique hconv
  subst hLL
  exact ⟨L', hL', htight, hconv', fun a b s t =>
    map_coordVec_prod_of_weakConv_wilcoxon P Q hm hn hlam hconv' s t, hmap, hstat⟩

/-! ### The normalization `√N` -/

/-- **The Wilcoxon statistic with the normalization `√N`**: for `λ ∈ (0, 1)`,
`√N(∫ 𝔽_m d𝔾_n − P(X ≤ Y)) ⇝ N(0, wilcoxonVar P Q λ / (λ(1 − λ)))`. -/
theorem weakConv_sqrt_add_wilcoxon_gaussian [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) {lam : ℝ}
    (hlam : Tendsto (fun k => (m k : ℝ) / (m k + n k)) atTop (𝓝 lam)) (hl0 : 0 < lam)
    (hl1 : lam < 1) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
      (fun k ω => Real.sqrt ((m k : ℝ) + n k) *
        (stieltjesMap (wilcoxonEmpPair (m k) (n k) ω) - (P.prod Q).real {p | p.1 ≤ p.2}))
      atTop (gaussianReal 0 (wilcoxonVar P Q lam / (lam * (1 - lam))).toNNReal) := by
  obtain ⟨-, -, -, -, h⟩ := weakConv_wilcoxon_gaussian P Q hm hn hlam
  have hn' : Tendsto (fun k => (n k : ℝ) / (m k + n k)) atTop (𝓝 (1 - lam)) := by
    refine (tendsto_const_nhds.sub hlam).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with k hk
    have : (0 : ℝ) < m k + n k := by positivity
    field_simp
    ring
  have hpos : 0 < lam * (1 - lam) := mul_pos hl0 (sub_pos.2 hl1)
  set c : ℕ → ℝ := fun k => (Real.sqrt ((m k : ℝ) / (m k + n k) * (n k / (m k + n k))))⁻¹
    with hcdef
  have hc : Tendsto c atTop (𝓝 (Real.sqrt (lam * (1 - lam)))⁻¹) :=
    ((Real.continuous_sqrt.tendsto _).comp (hlam.mul hn')).inv₀
      (Real.sqrt_pos.2 hpos).ne'
  have h2 := weakConv_smul_const h (Y := fun k _ => c k) (tendsto_measure_dist_const_lt _ hc)
  simp only [smul_eq_mul] at h2
  rw [gaussianReal_map_const_mul, mul_zero, ← Real.toNNReal_of_nonneg (sq_nonneg _),
    ← Real.toNNReal_mul (sq_nonneg _), inv_pow, Real.sq_sqrt hpos.le,
    inv_mul_eq_div] at h2
  refine h2.congr_eventually ?_
  filter_upwards [hm.eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with k hk1 hk2 ω
  have hN : (0 : ℝ) < m k + n k := by positivity
  have hmk : (0 : ℝ) < m k := by exact_mod_cast hk1
  have hnk : (0 : ℝ) < n k := by exact_mod_cast hk2
  have hq : 0 < (m k : ℝ) / (m k + n k) * (n k / (m k + n k)) := by positivity
  have hsplit : wilcoxonRate (m k) (n k) =
      Real.sqrt ((m k : ℝ) + n k) * Real.sqrt ((m k : ℝ) / (m k + n k) * (n k / (m k + n k))) := by
    rw [wilcoxonRate, ← Real.sqrt_mul hN.le]
    congr 1
    field_simp
  rw [hcdef, hsplit]
  field_simp [(Real.sqrt_pos.2 hq).ne']

/-! ### Continuous `F = G`: the null distribution -/

section Null

variable (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P]

theorem continuous_cdf_of_noAtoms : Continuous (cdf P) :=
  continuous_cdf_of_forall_measure_singleton_eq_zero fun c => measure_singleton c

/-- **The probability integral transform**: for a law `P` on `ℝ` without atoms, `F(X)` is uniform
on `[0, 1]`: `P ∘ F⁻¹ = λ|_{[0, 1]}`. -/
theorem map_cdf_eq_unifUnitIcc : P.map (cdf P) = unifUnitIcc := by
  have hmeas : Measurable (cdf P) := (cdf P).mono.measurable
  have : IsProbabilityMeasure (P.map (cdf P)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic,
    ← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _)]
  congr 1
  rw [← cdf_eq_real]
  change P.real {x | cdf P x ≤ u} = _
  rcases le_or_gt u 0 with hu0 | hu0
  · have h1 : P.real {x | cdf P x ≤ u} = 0 :=
      le_antisymm ((measureReal_mono (show {x | cdf P x ≤ u} ⊆ {x | cdf P x ≤ 0} from fun _ hx => le_trans hx hu0)).trans
        (measureReal_setOf_cdf_le P le_rfl)) measureReal_nonneg
    have h2 : cdf unifUnitIcc u = 0 :=
      le_antisymm ((cdf unifUnitIcc).mono hu0 |>.trans_eq
        (cdf_unifUnitIcc ⟨le_rfl, zero_le_one⟩)) (cdf_nonneg _ _)
    rw [h1, h2]
  rcases lt_or_ge u 1 with hu1 | hu1
  · have h := measureReal_cdf_le_of_continuous (P := P) (X := id) measurable_id
      (by rw [Measure.map_id]; exact continuous_cdf_of_noAtoms P) ⟨hu0, hu1⟩
    rw [Measure.map_id] at h
    rw [cdf_unifUnitIcc ⟨hu0.le, hu1.le⟩]
    exact h
  · have h1 : {x | cdf P x ≤ u} = univ :=
      eq_univ_of_forall fun x => (cdf_le_one P x).trans hu1
    have h2 : cdf unifUnitIcc u = 1 :=
      le_antisymm (cdf_le_one _ _) ((cdf_unifUnitIcc ⟨zero_le_one, le_rfl⟩).symm.trans_le
        ((cdf unifUnitIcc).mono hu1))
    rw [h1, h2, probReal_univ]

theorem integral_id_unifUnitIcc : ∫ x, x ∂unifUnitIcc = 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- `E F(X) = 1/2` for a law without atoms. -/
theorem integral_cdf_of_noAtoms : ∫ x, cdf P x ∂P = 1 / 2 := by
  have h := integral_map (μ := P) (cdf P).mono.measurable.aemeasurable
    (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  rw [map_cdf_eq_unifUnitIcc, integral_id_unifUnitIcc] at h
  exact h.symm

/-- `var F(X) = 1/12` for a law without atoms. -/
theorem variance_cdf_of_noAtoms : Var[cdf P; P] = 1 / 12 := by
  have h := variance_map (μ := P) (X := id) measurable_id.aemeasurable
    (cdf P).mono.measurable.aemeasurable
  rw [map_cdf_eq_unifUnitIcc] at h
  have hu : Var[id; unifUnitIcc] = 1 / 12 := by
    rw [← variance_cdf_unifUnitIcc]
    exact variance_congr ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      (cdf_unifUnitIcc hx).symm)
  rw [← hu, h]
  rfl

/-- `P(X ≤ Y) = 1/2` for independent `X, Y ∼ P` without atoms (the null value of `∫ F dG`). -/
theorem measureReal_le_of_noAtoms : (P.prod P).real {p | p.1 ≤ p.2} = 1 / 2 := by
  rw [measureReal_le_eq_integral]
  have e : (fun x => P.real (Ici x)) = fun x => 1 - cdf P x := funext fun x => by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real, measureReal_def,
      measureReal_def, measure_congr Iio_ae_eq_Iic]
  rw [e, integral_sub (integrable_const _) ((integrable_const (1 : ℝ)).mono
      (cdf P).mono.measurable.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg P x), abs_one]
        exact cdf_le_one P x)),
    integral_const, integral_cdf_of_noAtoms, probReal_univ, one_smul]
  norm_num

/-- For `F = G` continuous, the Wilcoxon variance is `1/12`, whatever `λ` (p. 529:
`λ var F(Y) + (1 − λ) var G(X) = 1/12`). -/
theorem wilcoxonVar_self_of_noAtoms (lam : ℝ) : wilcoxonVar P P lam = 1 / 12 := by
  rw [wilcoxonVar_of_noAtoms, variance_cdf_of_noAtoms]
  ring

/-- **The null limit of the Wilcoxon statistic**: for two samples from the same continuous `F`,
`√(mn/N)(∫ 𝔽_m d𝔾_n − 1/2) ⇝ N(0, 1/12)`. -/
theorem weakConv_wilcoxon_null [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) {lam : ℝ}
    (hlam : Tendsto (fun k => (m k : ℝ) / (m k + n k)) atTop (𝓝 lam)) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw P))
      (fun k ω => wilcoxonRate (m k) (n k) •
        (stieltjesMap (wilcoxonEmpPair (m k) (n k) ω) - 1 / 2))
      atTop (gaussianReal 0 (1 / 12 : ℝ).toNNReal) := by
  obtain ⟨-, -, -, -, h⟩ := weakConv_wilcoxon_gaussian P P hm hn hlam
  rwa [wilcoxonVar_self_of_noAtoms, measureReal_le_of_noAtoms] at h

/-- **The null limit with the normalization `√N`**: for two samples from the same continuous
`F` and `λ ∈ (0, 1)`, `√N(∫ 𝔽_m d𝔾_n − 1/2) ⇝ N(0, 1/(12 λ(1 − λ)))`. -/
theorem weakConv_sqrt_add_wilcoxon_null [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) {lam : ℝ}
    (hlam : Tendsto (fun k => (m k : ℝ) / (m k + n k)) atTop (𝓝 lam)) (hl0 : 0 < lam)
    (hl1 : lam < 1) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw P))
      (fun k ω => Real.sqrt ((m k : ℝ) + n k) *
        (stieltjesMap (wilcoxonEmpPair (m k) (n k) ω) - 1 / 2))
      atTop (gaussianReal 0 (1 / (12 * (lam * (1 - lam))) : ℝ).toNNReal) := by
  have h := weakConv_sqrt_add_wilcoxon_gaussian P P hm hn hlam hl0 hl1
  rw [wilcoxonVar_self_of_noAtoms, measureReal_le_of_noAtoms, div_div] at h
  exact h

end Null

/-! ### Non-vacuity -/

/-- The Brownian-bridge covariance of the uniform law at `1/2` is `1/4` (so the limit of
`map_coordVec_prod_of_weakConv_wilcoxon` is non-degenerate). -/
theorem cdfBridgeCovMatrix_unifUnitIcc :
    cdfBridgeCovMatrix unifUnitIcc (fun _ : Fin 1 => (1 / 2 : ℝ)) 0 0 = 1 / 4 := by
  simp only [cdfBridgeCovMatrix, Matrix.of_apply, min_self]
  rw [cdf_unifUnitIcc ⟨by norm_num, by norm_num⟩]
  norm_num

/-- **Non-vacuity of the null limit**: for two uniform samples of equal size `k`, the
Mann–Whitney count satisfies `√(2k)(k⁻² #{(i, j) : X_i ≤ Y_j} − 1/2) ⇝ N(0, 1/3)`. -/
theorem weakConv_mannWhitney_unifUnitIcc [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] :
    WeakConv (fun _ : ℕ => (canonLaw unifUnitIcc).prod (canonLaw unifUnitIcc))
      (fun k ω => Real.sqrt ((k : ℝ) + k) * (((k : ℝ) * k)⁻¹ *
        ((Finset.univ.filter fun p : Fin k × Fin k => ω.1 p.1 ≤ ω.2 p.2).card : ℝ) - 1 / 2))
      atTop (gaussianReal 0 (1 / 3 : ℝ).toNNReal) := by
  have hlam : Tendsto (fun k : ℕ => (k : ℝ) / (k + k)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
    have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
    ring
  have h := weakConv_sqrt_add_wilcoxon_null unifUnitIcc tendsto_id tendsto_id hlam
    (by norm_num) (by norm_num)
  rw [show (1 / (12 * (1 / 2 * (1 - 1 / 2))) : ℝ) = 1 / 3 by norm_num] at h
  simp only [id_eq, stieltjesMap_wilcoxonEmpPair] at h
  exact h

end EmpiricalProcess
