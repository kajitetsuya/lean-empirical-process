/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodExamplesCLT

/-!
# Laws of the delta-method limits: Wilcoxon and Nelson–Aalen

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Example 3.10.19 (Wilcoxon statistic, pp. 528–529) and Example 3.10.20 (Nelson–Aalen,
pp. 529–530), continuing `Statistics/DeltaMethodExamplesCLT.lean`, whose end-to-end theorems
give the limits only as images `L ∘ φ'⁻¹` of the limit `L` of the input process. Here these
images are identified as centred normal laws with explicit (co)variances.

## Method

The book identifies the Wilcoxon limit through the representation of Theorem 3.10.4 and the
Nelson–Aalen limit through martingale calculus. Here a single device is used
(`map_eq_of_weakConv_of_linearOn`): if `X_n ⇝ L` in a normed space, `X_n` and `L`-almost all
points lie in a subspace `V`, `ψ` is linear and continuous on `V` with finite-dimensional
values, and `ψ(X_n) = Y_n ⇝ N`, then `L ∘ ψ⁻¹ = N`. (A Hahn–Banach extension of `ψ|_V` is
continuous, so the continuous mapping theorem and uniqueness of weak limits apply.) The
derivative of each example, applied to the empirical input `√n(ℙ_n − P)`, is exactly a centred
sum of i.i.d. terms, whose limit is given by the central limit theorem. No Fubini argument on
the (non-separable) limit process is needed.

## Main declarations

* Tools: `exists_clm_eqOn_of_linearOn`, `map_eq_of_weakConv_of_linearOn`,
  `WeakConv.congr_eventually`; `weakConv_empProc_gaussianReal` (`𝔾_n g ⇝ N(0, Var_P g)` on the
  canonical sample, from Mathlib's central limit theorem) and its scaled subsequence form
  `weakConv_mul_empProc_gaussianReal`; `stieltjesInt_sum_indicator_Iic` (Stieltjes integrals
  against weighted counting functions), `stieltjesInt_empCdfLInf`, `stieltjesInt_empCdfLInf_cdf`.
* **Example 3.10.19**: `stieltjesDerivAt_wilcoxon_emp` (the derivative
  `(α, β) ↦ ∫ F dβ + ∫ α dG` at `√(mn/N)((𝔽_m, 𝔾_n) − (F, G))` equals
  `√(n/N) 𝔾_m(x ↦ Q[x, ∞)) + √(m/N) 𝔾'_n(F)`); `weakConv_wilcoxon_gaussian`: the limit of
  `√(mn/N)(∫ 𝔽_m d𝔾_n − P(X ≤ Y))` is `N(0, wilcoxonVar P Q λ)` with
  `wilcoxonVar P Q λ = (1 − λ) var Q[X, ∞) + λ var F(Y)`, `λ = lim m/N`, `X ∼ P` the first
  sample (of size `m`), `Y ∼ Q`; `variance_measureReal_Ici_eq` (`var Q[X, ∞) = var G(X−)`),
  `wilcoxonVar_of_noAtoms` (for continuous `G`, the book's `λ var F(Y) + (1 − λ) var G(X)`).
* **Example 3.10.20**: `naInfl` (the influence function
  `φ_t(z, δ) = δ 1{z ≤ t ∧ τ}/H̄(z) − ∫_{(−∞, t]} 1{z ≥ u ∧ τ}/H̄(u ∧ τ)² dν_τ(u)`, with
  `ν_τ = censUncMeasure P τ` the Stieltjes measure of `H^{uc}(· ∧ τ)`), `integral_naInfl`
  (`P φ_t = 0`, by Fubini), `nelsonAalenDeriv_censEmpPair` (the derivative at the empirical pair
  is `n⁻¹ Σ_i φ_t(Z_i, Δ_i)`), `nelsonAalenDeriv_censPair_self` (it vanishes at the population
  pair), `nelsonAalenDeriv_apply`, `nelsonAalenDeriv_censPair_apply`;
  `weakConv_nelsonAalen_censored_marginals`: the finite-dimensional laws of the limit of
  `√n(Λ̂_n − Λ)` are `N(0, (cov(φ_{t_j}, φ_{t_l}))_{jl})`.
* The stopped estimator: `nelsonAalenMap_censEmpPair` (`Λ̂_n(t ∧ τ) =
  Σ_{i : Δ_i = 1, Z_i ≤ t ∧ τ} 1/#{j : Z_j ≥ Z_i}`, the classical Nelson–Aalen estimator).
* Non-vacuity: `weakConv_wilcoxon_unifUnitIcc` (two uniform samples on `[0, 1]` of equal sizes:
  `√(k/2)(∫ 𝔽_k d𝔾_k − 1/2) ⇝ N(0, 1/12)`, through `variance_cdf_unifUnitIcc` and
  `measureReal_le_unifUnitIcc`); `weakConv_nelsonAalen_censored_marginals` for a point mass and
  a uniform law; `wilcoxon_atom_variances` (two-point laws, `twoPointLaw`).
* Tools: `empiricalCovMatrix_canonLaw_apply` (the covariance matrix of the canonical sample is
  `cov[f_j, f_l; P]`).

## Deviations and generality

* Wilcoxon: `P`, `Q` are arbitrary laws on `ℝ` and `λ ∈ [0, 1]`. With atoms the correct variance
  involves `var G(X−)` (`Q[x, ∞) = 1 − G(x−)`), which differs from the book's `var G(X)` when `X`
  charges atoms of `G` (for `P = (δ₀ + δ₁)/2`, `Q = δ₀/3 + 2δ₁/3`: `var G(X) = 1/9`,
  `var G(X−) = 1/36`, `wilcoxon_atom_variances`); the two agree for continuous `G`
  (`wilcoxonVar_of_noAtoms`), the setting in which the book's formula is correct.
* Nelson–Aalen: `P` is any law of `(Z, Δ)` with `H̄(τ) = P(Z ≥ τ) > 0` (ties and atoms
  allowed). The covariance is given as the covariance of the influence functions, not in the
  book's closed form `Z(C)`.
* Distributions are on all of `ℝ`, stopped at `τ`, as in `Statistics/DeltaMethodExamplesCLT.lean`.

## Not formalized

* The closed form of the Nelson–Aalen covariance. The influence functions satisfy (by a direct
  computation, not formalized here) `cov(φ_s, φ_t) = var φ_{s ∧ t}` and
  `var φ_t = ∫_{(−∞, t ∧ τ]} (1 − ΔΛ) dΛ / H̄` with `dΛ = dH^{uc}/H̄`, `ΔΛ = ΔH^{uc}/H̄`; this is
  the book's `C(t)` (p. 530), which includes the factor `1 − ΔΛ` for laws with atoms.
* Here, the Kaplan–Meier limit of Example 3.10.33 (p. 540) and the trimming limits of
  Example 3.10.35. They are treated elsewhere with the same device: the Greenwood marginals of
  the Kaplan–Meier limit are `weakConv_kaplanMeier_censored_marginals` in
  `Statistics/KaplanMeierLimit.lean` (with `covariance_kmInfl` in
  `Statistics/DeltaMethodExamplesCovKM.lean`); the marginals and covariance of the trimming
  limit and the normal limit of the trimmed mean are `weakConv_trimMap_empirical_marginals`,
  `covariance_trimInfl` and `weakConv_trimmedMean_empirical_gaussian` in
  `Statistics/DeltaMethodExamplesFinal.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Limits of functionals linear on a subspace -/

section Tool

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map that is linear and continuous on a subspace `V`, with values in a finite-dimensional
space, agrees on `V` with a continuous linear map on the whole space (Hahn–Banach). -/
theorem exists_clm_eqOn_of_linearOn (V : Submodule ℝ D) {ψ : D → E}
    (hlin : IsLinearOn ψ V) (hcont : ContinuousOn ψ V) :
    ∃ g : D →L[ℝ] E, ∀ x ∈ V, g x = ψ x := by
  let f : V →L[ℝ] E :=
    { toFun := fun x => ψ x
      map_add' := fun x y => hlin.1 x x.2 y y.2
      map_smul' := fun c x => hlin.2 c x x.2
      cont := by exact hcont.domRestrict }
  obtain ⟨g, hg⟩ := f.exist_extension_of_finiteDimensional_range
  exact ⟨g, fun x hx => (congrArg (fun h : V →L[ℝ] E => h ⟨x, hx⟩) hg).symm⟩

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)}

/-- Weak convergence is unchanged by eventually equal maps, along any filter (the form
`WeakConv.congr_of_eventually_eq` in `Statistics/QuasiHadamard.lean` is the case of `atTop` on
`ℕ`, with the arguments in the other order). -/
theorem WeakConv.congr_eventually {F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    {X Y : ∀ i, Ω i → F} {L : Measure F} (h : WeakConv μ X l L)
    (hXY : ∀ᶠ i in l, ∀ ω, X i ω = Y i ω) : WeakConv μ Y l L := fun f =>
  (h f).congr' (hXY.mono fun i hi => by simp only [hi])

variable [MeasurableSpace D] [BorelSpace D] [MeasurableSpace E] [BorelSpace E] [l.NeBot]
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **The law of a functional of the limit, identified through the sequence.** Let
`X_α ⇝ L` in a normed space `D`, with `X_α` (eventually) and `L`-almost all points in a subspace
`V`, and let `ψ : D → E` (`E` finite-dimensional) be linear and continuous on `V`. If `ψ(X_α)`
agrees (eventually) with maps `Y_α` that converge weakly to `N`, then `L ∘ ψ⁻¹ = N`. Proof: a
Hahn–Banach extension `g` of `ψ|_V` is continuous on `D`, so `g(X_α) ⇝ L ∘ g⁻¹` (continuous
mapping), weak limits are unique, and `g = ψ` `L`-almost everywhere. This is how the
finite-dimensional laws of delta-method limits are computed from central limit theorems for the
linearized statistics, without a Fubini argument on the limit process. -/
theorem map_eq_of_weakConv_of_linearOn {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L] (hX : WeakConv μ X l L) (V : Submodule ℝ D)
    (hLV : ∀ᵐ x ∂L, x ∈ V) {ψ : D → E} (hlin : IsLinearOn ψ V) (hcont : ContinuousOn ψ V)
    {Y : ∀ i, Ω i → E}
    (hXV : ∀ᶠ i in l, ∀ ω, X i ω ∈ V ∧ ψ (X i ω) = Y i ω) {N : Measure E}
    [IsProbabilityMeasure N] (hN : WeakConv μ Y l N) : L.map ψ = N := by
  obtain ⟨g, hg⟩ := exists_clm_eqOn_of_linearOn V hlin hcont
  have h1 : WeakConv μ Y l (L.map g) := (hX.map g.continuous).congr_eventually
    (hXV.mono fun i hi ω => by rw [hg _ (hi ω).1, (hi ω).2])
  rw [← h1.unique hN]
  exact Measure.map_congr (hLV.mono fun x hx => (hg x hx).symm)

end Tool

/-! ### The one-dimensional central limit theorem for the canonical sample -/

section CLT

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The central limit theorem for `𝔾_n g`** on the canonical sample space: for `g ∈ L²(P)`,
`𝔾_n g = n^{-1/2} Σ_{i<n} (g(X_i) − Pg) ⇝ N(0, Var_P g)`. This is
`weakConv_inv_sqrt_mul_sum_sub_gaussianReal` (`Literature/WeightedEmpiricalDF.lean`) written with
`empProc`; `weakConv_pi_empProc_gaussianReal` (`Statistics/QMDPath.lean`) is the same statement on
the product spaces `(𝒳ⁿ, Pⁿ)`. -/
theorem weakConv_empProc_gaussianReal (P : Measure 𝒳) [IsProbabilityMeasure P] {g : 𝒳 → ℝ}
    (hg : Measurable g) (h2 : MemLp g 2 P) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProc P g fun i : Fin n => ω i) atTop
      (gaussianReal 0 Var[g; P].toNNReal) := by
  refine (weakConv_inv_sqrt_mul_sum_sub_gaussianReal P hg h2).congr_eventually
    (Eventually.of_forall fun n ω => ?_)
  rw [empProc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun k => g (ω k)) n]

/-- A scaled one-sample central limit theorem along a subsequence: if `m_k → ∞` and `a_k → c`,
then `a_k 𝔾_{m_k} g ⇝ N(0, c² Var_P g)`. -/
theorem weakConv_mul_empProc_gaussianReal (P : Measure 𝒳) [IsProbabilityMeasure P] {g : 𝒳 → ℝ}
    (hg : Measurable g) (h2 : MemLp g 2 P) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    WeakConv (fun _ : ℕ => canonLaw P)
      (fun k ω => a k * empProc P g fun i : Fin (m k) => ω i) atTop
      (gaussianReal 0 (c ^ 2 * Var[g; P]).toNNReal) := by
  have h := weakConv_empProc_gaussianReal P hg h2
  have h' : WeakConv (fun _ : ℕ => canonLaw P)
      (fun k ω => empProc P g fun i : Fin (m k) => ω i) atTop
      (gaussianReal 0 Var[g; P].toNNReal) := fun f => (h f).comp hm
  have h3 := weakConv_smul_const h' (Y := fun k _ => a k) (tendsto_measure_dist_const_lt _ ha)
  simp only [smul_eq_mul] at h3
  rw [gaussianReal_map_const_mul, mul_zero, ← Real.toNNReal_of_nonneg (sq_nonneg c),
    ← Real.toNNReal_mul (sq_nonneg c)] at h3
  exact h3

/-- The covariance matrix of the canonical sample is the covariance under `P`:
`empiricalCovMatrix (canonLaw P) canonSample f j l = cov[f j, f l; P]`. -/
theorem empiricalCovMatrix_canonLaw_apply (P : Measure 𝒳) [IsProbabilityMeasure P] {k : ℕ}
    {f : Fin k → 𝒳 → ℝ} (hf : ∀ j, Measurable (f j)) (j l : Fin k) :
    empiricalCovMatrix (canonLaw P) canonSample f j l = cov[f j, f l; P] := by
  have h := covariance_map (μ := canonLaw P) (Z := canonSample 0)
    (hf j).aestronglyMeasurable (hf l).aestronglyMeasurable
    (measurable_canonSample 0).aemeasurable
  rw [map_canonSample] at h
  rw [h]
  rfl

end CLT

/-! ### The stopped Nelson–Aalen estimator -/

section StoppedNelsonAalen

private theorem isFiniteMeasure_sum_dirac {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    IsFiniteMeasure (∑ i ∈ s, Measure.dirac (z i)) := by
  refine ⟨?_⟩
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  exact ENNReal.sum_lt_top.2 fun j _ => measure_lt_top _ _

private theorem eq_measureReal_sum_dirac {ι : Type*} (s : Finset ι) (z : ι → ℝ) (c : ℝ)
    {D : ℝ → ℝ} (hD : ∀ u, D u = c * ∑ i ∈ s, (Iic u).indicator (fun _ => (1 : ℝ)) (z i)) :
    D = fun t => c * (∑ i ∈ s, Measure.dirac (z i)).real (Iic t) := funext fun t => by
  rw [hD, measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : z j ∈ Iic t <;> simp [h]

/-- Stieltjes integrals against a weighted counting function: if
`D(u) = c Σ_{i ∈ s} 1{z_i ≤ u}`, then `∫_E f dD = c Σ_{i ∈ s} 1_E(z_i) f(z_i)` for every `f` and
Borel `E`. -/
theorem stieltjesInt_sum_indicator_Iic {ι : Type*} (s : Finset ι) (z : ι → ℝ) (c : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) (f : ℝ → ℝ) {D : ℝ → ℝ}
    (hD : ∀ u, D u = c * ∑ i ∈ s, (Iic u).indicator (fun _ => (1 : ℝ)) (z i)) :
    stieltjesInt E f D = c * ∑ i ∈ s, E.indicator f (z i) := by
  have := isFiniteMeasure_sum_dirac s z
  rw [eq_measureReal_sum_dirac s z c hD, stieltjesInt_measureReal_Iic _ c hE,
    ← integral_indicator hE,
    integral_finsetSum_measure fun i _ => integrable_dirac enorm_lt_top]
  simp only [integral_dirac]

/-- **The stopped Nelson–Aalen estimator** (Example 3.10.20, p. 529): the Nelson–Aalen map of
the empirical pair `(H_n^{uc}, H̄_n)` stopped at `τ` is the classical estimator
`Λ̂_n(t ∧ τ) = Σ_{i : Δ_i = 1, Z_i ≤ t ∧ τ} 1 / #{j : Z_j ≥ Z_i}`. -/
theorem nelsonAalenMap_censEmpPair (τ : ℝ) (n : ℕ) (ω : ℕ → ℝ × Bool) (t : ℝ) :
    nelsonAalenMap (censEmpPair τ n ω) t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (ω i).2 = true ∧ (ω i).1 ≤ min t τ),
        ((Finset.univ.filter fun j : Fin n => (ω i).1 ≤ (ω j).1).card : ℝ)⁻¹ := by
  classical
  set p := censEmpPair τ n ω with hp
  have hB2 : ∀ x, p.2 x = (n : ℝ)⁻¹ *
      ((Finset.univ.filter fun j : Fin n => min x τ ≤ (ω j).1).card : ℝ) := fun x => by
    simp only [hp, censEmpPair, stopLInf_apply, coe_empAtRiskLInf]
  have hB : ∀ x, |(p.2 x)⁻¹| ≤ n := fun x => by
    rw [hB2, mul_inv, inv_inv, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) (Nat.cast_inv_le_one _)
  have hA : ∀ u, p.1 u = (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter
      (fun i : Fin n => (ω i).2 = true ∧ (ω i).1 ≤ τ),
      (Iic u).indicator (fun _ => (1 : ℝ)) ((ω i).1) := fun u => by
    simp only [hp, censEmpPair, stopLInf_apply, coe_empSubdistLInf]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hd : (ω i).2 = true <;> by_cases hτ : (ω i).1 ≤ τ <;>
      by_cases hu : (ω i).1 ≤ u <;> simp [indicator, hd, hτ, hu]
  rw [coe_nelsonAalenMap_of_abs_le hB]
  dsimp only
  rw [
    stieltjesInt_sum_indicator_Iic _ (fun i : Fin n => (ω i).1) _ measurableSet_Iic _ hA,
    Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  by_cases hd : (ω i).2 = true
  · by_cases hτ' : (ω i).1 ≤ τ
    · by_cases ht : (ω i).1 ≤ t
      · rw [ite_eq_left ⟨hd, hτ'⟩, ite_eq_left ⟨hd, le_min ht hτ'⟩,
          indicator_of_mem (show (ω i).1 ∈ Iic t from ht), hB2, min_eq_left hτ', mul_inv,
          inv_inv, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      · rw [ite_eq_left ⟨hd, hτ'⟩, ite_eq_right (fun h => ht (le_min_iff.1 h.2).1),
          indicator_of_notMem (show (ω i).1 ∉ Iic t from ht), mul_zero]
    · rw [ite_eq_right (fun h => hτ' h.2), ite_eq_right (fun h => hτ' (le_min_iff.1 h.2).2)]
  · rw [ite_eq_right (fun h => hd h.1), ite_eq_right (fun h => hd h.1)]

end StoppedNelsonAalen

/-! ### Example 3.10.19: the Wilcoxon limit is normal -/

section Wilcoxon

/-- The Stieltjes integral against an empirical distribution function is an average:
`∫ f d𝔾_n = n⁻¹ Σ_j f(y_j)`. -/
theorem stieltjesInt_empCdfLInf {n : ℕ} (y : Fin n → ℝ) (f : ℝ → ℝ) :
    stieltjesInt univ f (empCdfLInf y) = (n : ℝ)⁻¹ * ∑ j, f (y j) := by
  rw [stieltjesInt_sum_indicator_Iic Finset.univ y _ MeasurableSet.univ f
    fun u => empCdfLInf_apply y u]
  simp only [indicator_univ]

/-- `∫ 𝔽_m dG = m⁻¹ Σ_i Q[X_i, ∞)` for the distribution function `G` of `Q`. -/
theorem stieltjesInt_empCdfLInf_cdf {m : ℕ} (x : Fin m → ℝ) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    stieltjesInt univ (empCdfLInf x) (cdf Q) = (m : ℝ)⁻¹ * ∑ i, Q.real (Ici (x i)) := by
  have e : ∀ (t : ℝ) (i : Fin m),
      (Iic t).indicator (fun _ => (1 : ℝ)) (x i) = (Ici (x i)).indicator 1 t := fun t i => by
    by_cases h : x i ≤ t <;> simp [indicator, h]
  rw [stieltjesInt_univ_cdf]
  simp_rw [empCdfLInf_apply, e]
  rw [integral_const_mul, integral_finsetSum (f := fun i => (Ici (x i)).indicator (1 : ℝ → ℝ)) _
    fun i _ => (integrable_const (1 : ℝ)).indicator measurableSet_Ici]
  simp_rw [integral_indicator_one measurableSet_Ici]

/-- `P(X ≤ Y) = ∫ Q[x, ∞) dP(x)`. -/
theorem measureReal_le_eq_integral (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (P.prod Q).real {p | p.1 ≤ p.2} = ∫ x, Q.real (Ici x) ∂P := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  rw [measureReal_def, Measure.prod_apply hS]
  have hpre : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2} = Ici x := fun x => by
    ext y; simp
  simp_rw [hpre, measureReal_def]
  rw [integral_toReal]
  · exact (Antitone.measurable fun a b hab => measure_mono (Ici_subset_Ici.2 hab)).aemeasurable
  · exact Eventually.of_forall fun x => measure_lt_top _ _

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The derivative of Example 3.10.19 at a pair whose second component is of bounded variation:
`∫ F dβ + ∫ α dG` with both integrals genuine Stieltjes integrals. -/
theorem stieltjesDerivAt_cdf_of_bv {p : LInf ℝ × LInf ℝ}
    (hp : BoundedVariationOn (⇑p.2) univ) :
    stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤ p =
      stieltjesInt univ (cdfLInf P) p.2 + stieltjesInt univ p.1 (cdfLInf Q) := by
  rw [stieltjesDerivAt, ← stieltjesInt_eq_ibpDeriv (boundedVariationOn_cdfLInf P)
    (sideLim_cdfLInf P) hp ⊤, cutSet_top]

theorem boundedVariationOn_empCdfLInf {n : ℕ} (y : Fin n → ℝ) :
    BoundedVariationOn (⇑(empCdfLInf y)) univ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_univ_le_of_monotone
    (monotone_empCdfLInf y) (empCdfLInf_nonneg y) (empCdfLInf_le_one y))

theorem wilcoxonEmpPair_mem_stieltjesTangent (m n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    wilcoxonEmpPair m n ω ∈ stieltjesTangent :=
  ⟨by rw [stepClosure_eq_regLInf]; exact mem_regLInf_of_monotone (monotone_empCdfLInf _),
    mem_regLInf_of_monotone (monotone_empCdfLInf _)⟩

/-- **The Wilcoxon derivative at the two-sample empirical process is a sum of two independent
centred averages**: with `r = √(mn/N)`,
`∫ F dβ + ∫ α dG` at `(α, β) = r((𝔽_m, 𝔾_n) − (F, G))` equals
`√(n/N) 𝔾_m(x ↦ Q[x, ∞)) + √(m/N) 𝔾'_n(F)`. -/
theorem stieltjesDerivAt_wilcoxon_emp {m n : ℕ} (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤
        (wilcoxonRate m n • (wilcoxonEmpPair m n ω - (cdfLInf P, cdfLInf Q))) =
      Real.sqrt ((n : ℝ) / (m + n)) *
          empProc P (fun x => Q.real (Ici x)) (fun i : Fin m => ω.1 i) +
        Real.sqrt ((m : ℝ) / (m + n)) * empProc Q (cdf P) (fun j : Fin n => ω.2 j) := by
  have hT := wilcoxonEmpPair_mem_stieltjesTangent m n ω
  have hT0 := cdfLInf_mem_stieltjesTangent P Q
  set θ : ℝ := ∫ x, Q.real (Ici x) ∂P with hθdef
  have hθ : ∫ y, cdf P y ∂Q = θ := by
    rw [hθdef, ← measureReal_le_eq_integral, ← stieltjesMap_cdfLInf, stieltjesMap, coe_cdfLInf,
      coe_cdfLInf, stieltjesInt_univ_cdf]
  have hE : stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤ (wilcoxonEmpPair m n ω) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, cdf P (ω.2 j) + (m : ℝ)⁻¹ * ∑ i : Fin m, Q.real (Ici (ω.1 i)) := by
    rw [stieltjesDerivAt_cdf_of_bv (p := wilcoxonEmpPair m n ω)
      (boundedVariationOn_empCdfLInf (fun j : Fin n => ω.2 j))]
    change stieltjesInt univ ⇑(cdfLInf P) ⇑(empCdfLInf fun j : Fin n => ω.2 j) +
      stieltjesInt univ ⇑(empCdfLInf fun i : Fin m => ω.1 i) ⇑(cdfLInf Q) = _
    rw [coe_cdfLInf P, coe_cdfLInf Q, stieltjesInt_empCdfLInf, stieltjesInt_empCdfLInf_cdf]
  have hE0 : stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤ (cdfLInf P, cdfLInf Q) =
      θ + θ := by
    rw [stieltjesDerivAt_cdf_of_bv (p := (cdfLInf P, cdfLInf Q)) (boundedVariationOn_cdfLInf Q)]
    change stieltjesInt univ ⇑(cdfLInf P) ⇑(cdfLInf Q) +
      stieltjesInt univ ⇑(cdfLInf P) ⇑(cdfLInf Q) = _
    rw [coe_cdfLInf P, coe_cdfLInf Q, stieltjesInt_univ_cdf, hθ]
  have h1 : Real.sqrt ((n : ℝ) / (m + n)) *
      ((Real.sqrt m)⁻¹ * ∑ i : Fin m, (Q.real (Ici (ω.1 i)) - θ)) =
      Real.sqrt ((m : ℝ) * n / (m + n)) * ((m : ℝ)⁻¹ * ∑ i : Fin m, Q.real (Ici (ω.1 i)) - θ) := by
    have h := sqrt_mul_inv_sqrt_sum_sub_eq ((n : ℝ) / (m + n))
      (fun i : Fin m => Q.real (Ici (ω.1 i))) θ
    rw [show (m : ℝ) * (n / (m + n)) = m * n / (m + n) by ring] at h
    exact h
  have h2 : Real.sqrt ((m : ℝ) / (m + n)) *
      ((Real.sqrt n)⁻¹ * ∑ j : Fin n, (cdf P (ω.2 j) - θ)) =
      Real.sqrt ((m : ℝ) * n / (m + n)) * ((n : ℝ)⁻¹ * ∑ j : Fin n, cdf P (ω.2 j) - θ) := by
    have h := sqrt_mul_inv_sqrt_sum_sub_eq ((m : ℝ) / (m + n))
      (fun j : Fin n => cdf P (ω.2 j)) θ
    rw [show (n : ℝ) * (m / (m + n)) = m * n / (m + n) by ring] at h
    exact h
  rw [stieltjesDerivAt_smul (sub_mem_stieltjesTangent hT hT0), stieltjesDerivAt_sub hT hT0, hE,
    hE0]
  simp only [empProc]
  rw [hθ, h1, h2, wilcoxonRate]
  ring

/-- The variance of the Wilcoxon limit, `(1 − λ) var Q[X, ∞) + λ var F(Y)` for `X ∼ P`,
`Y ∼ Q` (`Q[x, ∞) = 1 − G(x−)`, so the first variance is `var G(X−)`; it is the book's
`var G(X)` when `G` is continuous, `variance_measureReal_Ici_eq_cdf`). -/
noncomputable def wilcoxonVar (P Q : Measure ℝ) (lam : ℝ) : ℝ :=
  (1 - lam) * Var[fun x => Q.real (Ici x); P] + lam * Var[cdf P; Q]

/-- **Example 3.10.19 (Wilcoxon), the normal limit** (p. 529): for independent i.i.d. samples
`X_1, …, X_m ∼ P` and `Y_1, …, Y_n ∼ Q` with `m, n → ∞` and `m/N → λ`, the limit law `L` of
`√(mn/N)((𝔽_m, 𝔾_n) − (F, G))` of `weakConv_wilcoxon_empirical` is mapped by the derivative
`(α, β) ↦ ∫ F dβ + ∫ α dG` to the centred normal law with variance
`(1 − λ) var Q[X, ∞) + λ var F(Y)` (`wilcoxonVar`), and
`√(mn/N)(∫ 𝔽_m d𝔾_n − P(X ≤ Y)) ⇝ N(0, (1 − λ) var Q[X, ∞) + λ var F(Y))`. No hypothesis on
`P`, `Q` is needed; for continuous `G` the variance is the book's
`λ var F(Y) + (1 − λ) var G(X)` (`wilcoxonVar_of_noAtoms`). -/
theorem weakConv_wilcoxon_gaussian [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) {lam : ℝ}
    (hlam : Tendsto (fun k => (m k : ℝ) / (m k + n k)) atTop (𝓝 lam)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
        (fun k ω => wilcoxonRate (m k) (n k) •
          (wilcoxonEmpPair (m k) (n k) ω - (cdfLInf P, cdfLInf Q))) atTop L ∧
      L.map (stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤) =
        gaussianReal 0 (wilcoxonVar P Q lam).toNNReal ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
        (fun k ω => wilcoxonRate (m k) (n k) •
          (stieltjesMap (wilcoxonEmpPair (m k) (n k) ω) - (P.prod Q).real {p | p.1 ≤ p.2}))
        atTop (gaussianReal 0 (wilcoxonVar P Q lam).toNNReal) := by
  obtain ⟨L, -, hL, -, hpath, hconv, hstat⟩ := weakConv_wilcoxon_empirical P Q hm hn hlam
  obtain ⟨hl0, hl1⟩ := mem_Icc_of_tendsto_div_add hlam
  set g₁ : ℝ → ℝ := fun x => Q.real (Ici x) with hg₁
  have hg₁m : Measurable g₁ :=
    Antitone.measurable fun a b hab => measureReal_mono (Ici_subset_Ici.2 hab)
  have hg₁2 : MemLp g₁ 2 P := MemLp.of_bound hg₁m.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hFm : Measurable (cdf P) := (cdf P).mono.measurable
  have hF2 : MemLp (cdf P) 2 Q := MemLp.of_bound hFm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg P x)]; exact cdf_le_one P x)
  have hU := weakConv_mul_empProc_gaussianReal P hg₁m hg₁2 hm (tendsto_sqrt_div_add hm hlam)
  have hV := weakConv_mul_empProc_gaussianReal Q hFm hF2 hn
    ((Real.continuous_sqrt.tendsto _).comp hlam)
  have hUm : ∀ k, Measurable fun ω : ℕ → ℝ => Real.sqrt ((n k : ℝ) / (m k + n k)) *
      empProc P g₁ fun i : Fin (m k) => ω i := fun k =>
    ((Finset.measurable_sum _ fun i _ =>
      (hg₁m.comp (measurable_pi_apply _)).sub_const _).const_mul _).const_mul _
  have hVm : ∀ k, Measurable fun ω : ℕ → ℝ => Real.sqrt ((m k : ℝ) / (m k + n k)) *
      empProc Q (cdf P) fun j : Fin (n k) => ω j := fun k =>
    ((Finset.measurable_sum _ fun i _ =>
      (hFm.comp (measurable_pi_apply _)).sub_const _).const_mul _).const_mul _
  have hsum := weakConv_prod_add_of_measurable hUm hVm hU hV
  rw [gaussianReal_conv_gaussianReal, add_zero, Real.sq_sqrt (sub_nonneg.2 hl1),
    Real.sq_sqrt hl0, ← Real.toNNReal_add (mul_nonneg (sub_nonneg.2 hl1) (variance_nonneg _ _))
      (mul_nonneg hl0 (variance_nonneg _ _))] at hsum
  have hTV : ∀ x ∈ stieltjesTangent, x ∈ regLInf.prod regLInf := fun x hx =>
    Submodule.mem_prod.2 ⟨by rw [← stepClosure_eq_regLInf]; exact hx.1, hx.2⟩
  have hVeq : ((regLInf.prod regLInf : Submodule ℝ (LInf ℝ × LInf ℝ)) :
      Set (LInf ℝ × LInf ℝ)) = stieltjesTangent := by
    rw [Submodule.prod_coe, stieltjesTangent, stepClosure_eq_regLInf]
  have hH := hadamardDiff_stieltjesMap (A := cdfLInf P) (B := cdfLInf Q) (lc := false)
    (boundedVariationOn_cdfLInf P) (sideLim_cdfLInf P) 1
  rw [← hVeq] at hH
  have hmap : L.map (stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤) =
      gaussianReal 0 (wilcoxonVar P Q lam).toNNReal := by
    refine map_eq_of_weakConv_of_linearOn hconv (regLInf.prod regLInf)
      (hpath.mono fun x hx => hTV x hx) hH.isLinearOn hH.continuousOn ?_ hsum
    exact Eventually.of_forall fun k ω => ⟨(regLInf.prod regLInf).smul_mem _
      (hTV _ (sub_mem_stieltjesTangent (wilcoxonEmpPair_mem_stieltjesTangent _ _ ω)
        (cdfLInf_mem_stieltjesTangent P Q))), stieltjesDerivAt_wilcoxon_emp ω⟩
  exact ⟨L, hL, hconv, hmap, by rw [← hmap]; exact hstat⟩

/-- `Q[x, ∞) = 1 − G(x−)`, so `var Q[X, ∞) = var G(X−)`. -/
theorem variance_measureReal_Ici_eq (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    Var[fun x => Q.real (Ici x); P] = Var[fun x => Q.real (Iio x); P] := by
  have e : (fun x => Q.real (Ici x)) = fun x => 1 - Q.real (Iio x) := funext fun x => by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  rw [e, variance_const_sub]
  exact (Monotone.measurable fun a b hab =>
    measureReal_mono (Iio_subset_Iio hab)).aestronglyMeasurable

/-- For a continuous `G` (no atoms), `var Q[X, ∞) = var G(X)`. -/
theorem variance_measureReal_Ici_eq_cdf (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [NullSingletonClass Q] :
    Var[fun x => Q.real (Ici x); P] = Var[cdf Q; P] := by
  rw [variance_measureReal_Ici_eq]
  congr 1
  funext x
  rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]

/-- **The book's form of the Wilcoxon variance** (p. 529): for continuous `G`,
`wilcoxonVar P Q λ = λ var F(Y) + (1 − λ) var G(X)`. -/
theorem wilcoxonVar_of_noAtoms (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [NullSingletonClass Q] (lam : ℝ) :
    wilcoxonVar P Q lam = lam * Var[cdf P; Q] + (1 - lam) * Var[cdf Q; P] := by
  rw [wilcoxonVar, variance_measureReal_Ici_eq_cdf]
  ring

end Wilcoxon

/-! ### Example 3.10.20: the finite-dimensional laws of the Nelson–Aalen limit -/

section NelsonAalenCov

/-- The value of the Nelson–Aalen derivative at a point of the tangent set:
`Λ'(h)(t) = ∫_{(−∞, t]} (1/B) dh₁ − ∫_{(−∞, t]} (h₂/B²) dA` (the first integral by parts),
whenever `|B| ≥ δ > 0` and `1/B` is of bounded variation. -/
theorem nelsonAalenDeriv_apply {lc : Bool} {A B : LInf ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ x, δ ≤ |B x|) (hBi : BoundedVariationOn (fun x => (B x)⁻¹) univ)
    {h : LInf ℝ × LInf ℝ}
    (hh : h ∈ (regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ))) (t : ℝ) :
    nelsonAalenDeriv lc A B h t =
      stieltjesDerivAt lc (fun x => (B x)⁻¹) A t (nelsonAalenInnerDeriv B h) := by
  set W := compMapLInf (fun y => y⁻¹) B
  have hcoe : ⇑W = fun x => (B x)⁻¹ := coe_compMapLInf_inv hδ hB
  have hW : BoundedVariationOn (⇑W) univ := by rw [hcoe]; exact hBi
  have hm1 : (nelsonAalenInnerDeriv B h).1 ∈ stepClosure :=
    mul_mem_stepClosure (inv_sq_mem_stepClosure hδ hB hBi) hh.2
  have htan : nelsonAalenInnerDeriv B h ∈ stieltjesTangent := ⟨hm1, hh.1⟩
  refine linfOfFun_apply (M := (2 * ‖W‖ + (eVariationOn (fun x => (B x)⁻¹) univ).toReal +
    (eVariationOn (⇑A) univ).toReal) * ‖nelsonAalenInnerDeriv B h‖) (fun s => ?_) t
  have := abs_stieltjesDerivAt_le (A := W) (B := A) (lc := lc) hW htan (s : WithTop ℝ)
  rwa [hcoe] at this

/-- A function `c Σ_{i ∈ s} 1{z_i ≤ ·}` is of bounded variation. -/
theorem boundedVariationOn_sum_indicator_Iic {ι : Type*} (s : Finset ι) (z : ι → ℝ) (c : ℝ)
    {D : ℝ → ℝ} (hD : ∀ u, D u = c * ∑ i ∈ s, (Iic u).indicator (fun _ => (1 : ℝ)) (z i)) :
    BoundedVariationOn D univ := by
  have := isFiniteMeasure_sum_dirac s z
  rw [eq_measureReal_sum_dirac s z c hD]
  exact boundedVariationOn_measureReal_Iic _ c

variable (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P] (τ : ℝ)

/-- The law of the uncensored observation times not exceeding `τ`,
`ν_τ(E) = P(Z ∈ E, Z ≤ τ, Δ = 1)`: the Stieltjes measure of `H^{uc}(· ∧ τ)`. -/
noncomputable def censUncMeasure : Measure ℝ := (P.restrict (censUncSet τ)).map Prod.fst

instance : IsFiniteMeasure (censUncMeasure P τ) := by
  unfold censUncMeasure; infer_instance

theorem censPair_fst_apply (u : ℝ) :
    (censPair P τ).1 u = (censUncMeasure P τ).real (Iic u) := by
  rw [censUncMeasure, measureReal_def,
    Measure.map_apply measurable_fst measurableSet_Iic,
    Measure.restrict_apply (measurable_fst measurableSet_Iic)]
  change stopLInf τ (censSubdist P) u = _
  rw [stopLInf_apply, coe_censSubdist]
  dsimp only
  rw [measureReal_def]
  congr 2
  ext x
  simp only [censUncSet, mem_prod, mem_Iic, mem_singleton_iff, mem_inter_iff, mem_preimage,
    le_min_iff]
  tauto

theorem censPair_snd_apply (u : ℝ) :
    (censPair P τ).2 u = P.real (censRiskSet (min u τ)) :=
  stopLInf_censAtRisk_apply P τ u

theorem measurable_censPair_snd : Measurable ⇑(censPair P τ).2 :=
  (antitone_stopLInf (antitone_censAtRisk P) τ).measurable

/-- **The influence function of the Nelson–Aalen estimator** at `t` (stopped at `τ`):
`φ_t(z, δ) = δ 1{z ≤ t ∧ τ} / H̄(z) − ∫_{(−∞, t]} 1{z ≥ u ∧ τ} / H̄(u ∧ τ)² dν_τ(u)`, with
`H̄(u) = P(Z ≥ u)` and `ν_τ` the law of the uncensored times up to `τ` (`censUncMeasure`). -/
noncomputable def naInfl (t : ℝ) (x : ℝ × Bool) : ℝ :=
  (if x.2 = true ∧ x.1 ≤ min t τ then ((censPair P τ).2 x.1)⁻¹ else 0) -
    ∫ u in Iic t, (if min u τ ≤ x.1 then (1 : ℝ) else 0) * (((censPair P τ).2 u) ^ 2)⁻¹
      ∂censUncMeasure P τ

variable {P τ} (hτ : 0 < P.real (censRiskSet τ))
include hτ

theorem censPair_snd_pos (u : ℝ) : 0 < (censPair P τ).2 u :=
  hτ.trans_le (le_stopLInf_censAtRisk P τ u)

theorem abs_inv_sq_censPair_snd_le (u : ℝ) :
    |(((censPair P τ).2 u) ^ 2)⁻¹| ≤ (P.real (censRiskSet τ))⁻¹ ^ 2 := by
  rw [abs_inv, abs_pow, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hτ.le (censPair_hB u) 2)

/-- The Nelson–Aalen derivative at `(H^{uc}, H̄)` stopped at `τ`, at a direction `h` with `h₁` of
bounded variation and `h₂` regulated: `∫_{(−∞, t]} (1/H̄) dh₁ − ∫_{(−∞, t]} h₂/H̄² dν_τ`. -/
theorem nelsonAalenDeriv_censPair_apply {h : LInf ℝ × LInf ℝ}
    (h1 : BoundedVariationOn (⇑h.1) univ) (h2 : h.2 ∈ regLInf) (t : ℝ) :
    nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h t =
      stieltjesInt (Iic t) (fun y => ((censPair P τ).2 y)⁻¹) h.1 -
        ∫ u in Iic t, h.2 u * (((censPair P τ).2 u) ^ 2)⁻¹ ∂censUncMeasure P τ := by
  have hh : h ∈ (regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ)) :=
    ⟨BoundedVariationOn.isRegulated h1, by rw [stepClosure_eq_regLInf]; exact h2⟩
  rw [nelsonAalenDeriv_apply hτ (fun x => censPair_hB x) (censPair_hBi hτ) hh]
  change ibpDeriv true _ (t : WithTop ℝ) (⇑h.1) + stieltjesInt (cutSet (t : WithTop ℝ))
    ⇑(linfOfFun (fun x => -((censPair P τ).2 x ^ 2)⁻¹) * h.2) ⇑(censPair P τ).1 = _
  have hA : ⇑(censPair P τ).1 = fun u => 1 * (censUncMeasure P τ).real (Iic u) :=
    funext fun u => by rw [one_mul]; exact censPair_fst_apply P τ u
  rw [← stieltjesInt_eq_ibpDeriv (censPair_hBi hτ) (censPair_hBc hτ) h1, cutSet_coe, hA,
    stieltjesInt_measureReal_Iic _ 1 measurableSet_Iic, one_mul, sub_eq_add_neg,
    ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  rw [lp.infty_coeFn_mul, Pi.mul_apply,
    linfOfFun_apply (fun x => by rw [abs_neg]; exact abs_inv_sq_censPair_snd_le hτ x)]
  ring

omit hτ in
/-- The integrand of the compensator part of `naInfl` is measurable. -/
theorem measurable_naInfl_integrand :
    Measurable fun p : (ℝ × Bool) × ℝ =>
      (if min p.2 τ ≤ p.1.1 then (1 : ℝ) else 0) * (((censPair P τ).2 p.2) ^ 2)⁻¹ :=
  (Measurable.ite (measurableSet_le (measurable_snd.min measurable_const)
    (measurable_fst.comp measurable_fst)) measurable_const measurable_const).mul
    (((measurable_censPair_snd P τ).comp measurable_snd).pow_const 2).inv

theorem abs_naInfl_integrand_le (z u : ℝ) :
    |(if min u τ ≤ z then (1 : ℝ) else 0) * (((censPair P τ).2 u) ^ 2)⁻¹| ≤
      (P.real (censRiskSet τ))⁻¹ ^ 2 := by
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_inv_sq_censPair_snd_le hτ u)
  split_ifs <;> simp

omit hτ in
theorem measurable_naInfl (t : ℝ) : Measurable (naInfl P τ t) := by
  refine Measurable.sub ?_ ?_
  · refine Measurable.ite ?_ (((measurable_censPair_snd P τ).comp measurable_fst).inv)
      measurable_const
    exact ((measurableSet_singleton true).preimage measurable_snd).inter
      (measurableSet_le measurable_fst measurable_const)
  · exact ((measurable_naInfl_integrand (P := P) (τ := τ)).stronglyMeasurable.integral_prod_right'
      (ν := (censUncMeasure P τ).restrict (Iic t))).measurable

theorem abs_naInfl_le (t : ℝ) (x : ℝ × Bool) :
    |naInfl P τ t x| ≤ (P.real (censRiskSet τ))⁻¹ +
      (P.real (censRiskSet τ))⁻¹ ^ 2 * ((censUncMeasure P τ).restrict (Iic t)).real univ := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [abs_inv, abs_of_pos (censPair_snd_pos hτ _)]
      exact inv_anti₀ hτ (le_stopLInf_censAtRisk P τ _)
    · simp only [abs_zero]; positivity
  · rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact abs_naInfl_integrand_le hτ x.1 u)

theorem memLp_naInfl (t : ℝ) : MemLp (naInfl P τ t) 2 P :=
  MemLp.of_bound (measurable_naInfl t).aestronglyMeasurable _
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_naInfl_le hτ t x)

/-- **The influence function is centred**: `P φ_t = 0` (Fubini). -/
theorem integral_naInfl (t : ℝ) : ∫ x, naInfl P τ t x ∂P = 0 := by
  set ν := (censUncMeasure P τ).restrict (Iic t) with hν
  set δ := P.real (censRiskSet τ)
  -- the first part
  have e1 : (fun x : ℝ × Bool =>
      if x.2 = true ∧ x.1 ≤ min t τ then ((censPair P τ).2 x.1)⁻¹ else 0) =
      (censUncSet (min t τ)).indicator fun x => ((censPair P τ).2 x.1)⁻¹ := funext fun x => by
    simp only [indicator, censUncSet, mem_prod, mem_Iic, mem_singleton_iff, and_comm]
  have hU : MeasurableSet (censUncSet (min t τ)) := measurableSet_censUncSet _
  have hBm := measurable_censPair_snd P τ
  have i1 : Integrable (fun x : ℝ × Bool =>
      if x.2 = true ∧ x.1 ≤ min t τ then ((censPair P τ).2 x.1)⁻¹ else 0) P := by
    rw [e1]
    exact (Integrable.of_bound (hBm.comp measurable_fst).inv.aestronglyMeasurable δ⁻¹
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Pi.inv_apply, Function.comp_apply, abs_inv,
          abs_of_pos (censPair_snd_pos hτ _)]
        exact inv_anti₀ hτ (le_stopLInf_censAtRisk P τ _))).indicator hU
  set G : (ℝ × Bool) × ℝ → ℝ := fun p =>
    (if min p.2 τ ≤ p.1.1 then (1 : ℝ) else 0) * (((censPair P τ).2 p.2) ^ 2)⁻¹ with hG
  have hGm : Measurable G := measurable_naInfl_integrand
  have hGb : ∀ p, ‖G p‖ ≤ δ⁻¹ ^ 2 := fun p => by
    rw [Real.norm_eq_abs]; exact abs_naInfl_integrand_le hτ p.1.1 p.2
  have hGi : Integrable G (P.prod ν) :=
    Integrable.of_bound hGm.aestronglyMeasurable _ (Eventually.of_forall hGb)
  have i2 : Integrable (fun x => ∫ u, G (x, u) ∂ν) P :=
    Integrable.of_bound (hGm.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
      (δ⁻¹ ^ 2 * ν.real univ) (Eventually.of_forall fun x =>
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => hGb (x, u)))
  rw [show (∫ x, naInfl P τ t x ∂P) = ∫ x, ((if x.2 = true ∧ x.1 ≤ min t τ then
      ((censPair P τ).2 x.1)⁻¹ else 0) - ∫ u, G (x, u) ∂ν) ∂P from rfl,
    integral_sub i1 i2, sub_eq_zero]
  -- the first part is `∫_{(−∞, t]} (1/H̄) dν_τ`
  have h1 : ∫ x, (if x.2 = true ∧ x.1 ≤ min t τ then ((censPair P τ).2 x.1)⁻¹ else 0) ∂P =
      ∫ u, ((censPair P τ).2 u)⁻¹ ∂ν := by
    rw [e1, integral_indicator hU, hν, censUncMeasure,
      setIntegral_map (f := fun u => ((censPair P τ).2 u)⁻¹) measurableSet_Iic
        hBm.inv.aestronglyMeasurable
        measurable_fst.aemeasurable, Measure.restrict_restrict (measurable_fst measurableSet_Iic)]
    congr 2
    ext x
    simp only [censUncSet, mem_prod, mem_Iic, mem_singleton_iff, mem_inter_iff, mem_preimage,
      le_min_iff]
    tauto
  -- the second part, by Fubini
  have h2 : ∫ x, ∫ u, G (x, u) ∂ν ∂P = ∫ u, ((censPair P τ).2 u)⁻¹ ∂ν := by
    rw [integral_integral_swap (f := fun x u => G (x, u)) hGi]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hG]
    rw [integral_mul_const]
    have hind : (fun x : ℝ × Bool => if min u τ ≤ x.1 then (1 : ℝ) else 0) =
        (censRiskSet (min u τ)).indicator 1 := funext fun x => by
      simp only [indicator, censRiskSet, mem_prod, mem_Ici, mem_univ, and_true, Pi.one_apply]
    rw [hind, integral_indicator_one (measurableSet_censRiskSet _), ← censPair_snd_apply,
      sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (censPair_snd_pos hτ u).ne', one_mul]
  rw [h1, h2]

omit hτ in
/-- The empirical pair is a counting function in its first component. -/
theorem censEmpPair_fst_apply (n : ℕ) (ω : ℕ → ℝ × Bool) (u : ℝ) :
    (censEmpPair τ n ω).1 u = (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter
      (fun i : Fin n => (ω i).2 = true ∧ (ω i).1 ≤ τ),
      (Iic u).indicator (fun _ => (1 : ℝ)) ((ω i).1) := by
  classical
  simp only [censEmpPair, stopLInf_apply, coe_empSubdistLInf]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hd : (ω i).2 = true <;> by_cases hτ' : (ω i).1 ≤ τ <;>
    by_cases hu : (ω i).1 ≤ u <;> simp [indicator, hd, hτ', hu]

omit hτ in
theorem censEmpPair_snd_apply (n : ℕ) (ω : ℕ → ℝ × Bool) (u : ℝ) :
    (censEmpPair τ n ω).2 u =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (if min u τ ≤ (ω i).1 then (1 : ℝ) else 0) := by
  classical
  simp only [censEmpPair, stopLInf_apply, coe_empAtRiskLInf]
  rw [Finset.card_filter]
  push_cast
  rfl

/-- **The Nelson–Aalen derivative at the empirical pair is an average of influence functions**:
`Λ'_{(H^{uc}, H̄)}(H_n^{uc}, H̄_n)(t) = n⁻¹ Σ_i φ_t(Z_i, Δ_i)` (both pairs stopped at `τ`). -/
theorem nelsonAalenDeriv_censEmpPair (n : ℕ) (ω : ℕ → ℝ × Bool) (t : ℝ) :
    nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 (censEmpPair τ n ω) t =
      (n : ℝ)⁻¹ * ∑ i : Fin n, naInfl P τ t (ω i) := by
  classical
  have h1 := censEmpPair_fst_apply (τ := τ) n ω
  rw [nelsonAalenDeriv_censPair_apply hτ (boundedVariationOn_sum_indicator_Iic _ _ _ h1)
      (censEmpPair_mem τ n ω).2 t,
    stieltjesInt_sum_indicator_Iic _ (fun i : Fin n => (ω i).1) _ measurableSet_Iic _ h1]
  simp_rw [censEmpPair_snd_apply, mul_assoc, Finset.sum_mul]
  have hint : ∀ i : Fin n, Integrable (fun u =>
      (if min u τ ≤ (ω i).1 then (1 : ℝ) else 0) * (((censPair P τ).2 u) ^ 2)⁻¹)
      ((censUncMeasure P τ).restrict (Iic t)) := fun i =>
    Integrable.of_bound ((measurable_naInfl_integrand (P := P) (τ := τ)).comp
      ((measurable_const (a := ω i)).prodMk measurable_id)).aestronglyMeasurable
      ((P.real (censRiskSet τ))⁻¹ ^ 2) (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact abs_naInfl_integrand_le hτ (ω i).1 u)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i, ← mul_sub,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [naInfl]
  congr 1
  by_cases hd : (ω i).2 = true <;> by_cases hτ' : (ω i).1 ≤ τ <;>
    by_cases ht : (ω i).1 ≤ t <;> simp [indicator, hd, hτ', ht]

/-- The Nelson–Aalen derivative vanishes at the point `(H^{uc}, H̄)` itself:
`∫ (1/H̄) dH^{uc} − ∫ (H̄/H̄²) dH^{uc} = 0`. -/
theorem nelsonAalenDeriv_censPair_self (t : ℝ) :
    nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 (censPair P τ) t = 0 := by
  have hA : ⇑(censPair P τ).1 = fun u => 1 * (censUncMeasure P τ).real (Iic u) :=
    funext fun u => by rw [one_mul]; exact censPair_fst_apply P τ u
  have hAbv : BoundedVariationOn (⇑(censPair P τ).1) univ := by
    rw [hA]; exact boundedVariationOn_measureReal_Iic _ 1
  rw [nelsonAalenDeriv_censPair_apply hτ hAbv (censPair_mem P τ).2, hA,
    stieltjesInt_measureReal_Iic _ 1 measurableSet_Iic, one_mul, sub_eq_zero]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (censPair_snd_pos hτ u).ne', one_mul]

end NelsonAalenCov

section NelsonAalenMarginals

/-- **Example 3.10.20 (Nelson–Aalen): the finite-dimensional laws of the limit.** For i.i.d.
censored observations with law `P` and `H̄(τ) = P(Z ≥ τ) > 0`, the limit `L ∘ Λ'⁻¹` of
`√n(Λ̂_n − Λ)` in `weakConv_nelsonAalen_censored` has centred normal marginals: for
`t_1, …, t_k`, `(Z(t_1), …, Z(t_k))` is `N(0, Σ)` with
`Σ_{jl} = cov(φ_{t_j}(Z, Δ), φ_{t_l}(Z, Δ))` for the influence functions `φ_t = naInfl P τ t`
(the matrix is written through the canonical sample; `empiricalCovMatrix_canonLaw_apply`
rewrites its entries as `cov[φ_{t_j}, φ_{t_l}; P]`).
The proof identifies `Λ'(√n((H_n^{uc}, H̄_n) − (H^{uc}, H̄)))(t) = 𝔾_n φ_t` exactly
(`nelsonAalenDeriv_censEmpPair`, `nelsonAalenDeriv_censPair_self`, `integral_naInfl`) and applies
the multivariate central limit theorem through `map_eq_of_weakConv_of_linearOn`. -/
theorem weakConv_nelsonAalen_censored_marginals [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P]
    {τ : ℝ} (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ))) atTop
        (L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2)) ∧
      ∀ k (t : Fin k → ℝ),
        (L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2)).map (coordVec t) =
          multivariateGaussian 0
            (empiricalCovMatrix (canonLaw P) canonSample fun j => naInfl P τ (t j)) := by
  obtain ⟨L, -, hL, -, hpath, hconv, hNA⟩ := weakConv_nelsonAalen_censored P hτ
  refine ⟨L, hL, hconv, hNA, fun k t => ?_⟩
  set ΛD := nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 with hΛD
  set V : Submodule ℝ (LInf ℝ × LInf ℝ) := regLInf.prod regLInf with hVdef
  have hVs : (V : Set (LInf ℝ × LInf ℝ)) = (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ)) :=
    Submodule.prod_coe _ _
  have hH := hadamardDiff_nelsonAalenMap (lc := true) (A := (censPair P τ).1) hτ
    (fun x => censPair_hB x) (censPair_hBi hτ) (censPair_hBc hτ) 1
  rw [stepClosure_eq_regLInf, ← hVs] at hH
  have hlin : IsLinearOn ΛD V := hH.isLinearOn
  have hcont : ContinuousOn ΛD V := hH.continuousOn
  have hLV : ∀ᵐ x ∂L, x ∈ V := hpath.mono fun x hx => by
    rw [← SetLike.mem_coe, hVs]; exact hx
  have hVm : MeasurableSet (V : Set (LInf ℝ × LInf ℝ)) := by
    rw [hVs]; exact (isClosed_regLInf.prod isClosed_regLInf).measurableSet
  have hΛDae : AEMeasurable ΛD L := by
    have := hcont.aemeasurable (μ := L) hVm
    rwa [Measure.restrict_eq_self_of_ae_mem hLV] at this
  have hsub : ∀ x ∈ V, ∀ y ∈ V, ΛD (x - y) = ΛD x - ΛD y := by
    intro x hx y hy
    rw [sub_eq_add_neg, ← neg_one_smul ℝ y, hlin.1 x hx _ (V.smul_mem _ hy), hlin.2 _ y hy,
      neg_one_smul, ← sub_eq_add_neg]
  have hN := weakConv_empiricalVec (μ := canonLaw P) (X := canonSample)
    (f := fun j => naInfl P τ (t j)) (fun i => measurable_canonSample i)
    (fun j => measurable_naInfl (P := P) (τ := τ) (t j))
    (fun j => memLp_comp_canonSample_zero (memLp_naInfl hτ _))
    (iIndepFun_canonSample P) (identDistrib_canonSample P)
  have hmean : ∀ j, ∫ ω, (naInfl P τ (t j) ∘ canonSample 0) ω ∂(canonLaw P) = 0 := by
    intro j
    have h := integral_map (μ := canonLaw P) (measurable_canonSample 0).aemeasurable
      (measurable_naInfl (P := P) (τ := τ) (t j)).aestronglyMeasurable
    rw [map_canonSample] at h
    rw [← integral_naInfl hτ (t j), h]
    rfl
  have hψ := map_eq_of_weakConv_of_linearOn (ψ := fun h => coordVec t (ΛD h)) hconv V hLV
    ⟨fun x hx y hy => by simp only [hlin.1 x hx y hy, coordVec_add],
      fun c x hx => by simp only [hlin.2 c x hx, coordVec_smul]⟩
    ((continuous_coordVec t).comp_continuousOn hcont) ?_ hN
  · rw [AEMeasurable.map_map_of_aemeasurable (continuous_coordVec t).aemeasurable hΛDae]
    exact hψ
  filter_upwards [eventually_gt_atTop 0] with n hn ω
  have he : censEmpPair τ n ω ∈ V := Submodule.mem_prod.2 (censEmpPair_mem τ n ω)
  have hp : censPair P τ ∈ V := Submodule.mem_prod.2 (censPair_mem P τ)
  refine ⟨V.smul_mem _ (V.sub_mem he hp), ?_⟩
  rw [hlin.2 _ _ (V.sub_mem he hp), hsub _ he _ hp]
  simp only [coordVec, empiricalVec]
  congr 1
  funext j
  rw [hΛD]
  simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    nelsonAalenDeriv_censEmpPair hτ, nelsonAalenDeriv_censPair_self hτ, hmean, sub_zero,
    mul_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun i => naInfl P τ (t j) (canonSample i ω))]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn'.le]
  rw [hinv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hn').ne', one_mul]
  rfl

end NelsonAalenMarginals

/-! ### Non-vacuity: the uniform law -/

section Uniform

/-- The uniform law on `[0, 1]` (the non-vacuity examples). -/
noncomputable abbrev unifUnitIcc : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unifUnitIcc :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

theorem cdf_unifUnitIcc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cdf unifUnitIcc x = x := by
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have e : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx.2⟩
  rw [e, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1]

/-- `var F(Y) = 1/12` for `Y` uniform on `[0, 1]` and `F` its distribution function. -/
theorem variance_cdf_unifUnitIcc : Var[cdf unifUnitIcc; unifUnitIcc] = 1 / 12 := by
  have hae : (cdf unifUnitIcc : ℝ → ℝ) =ᵐ[unifUnitIcc] id :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx => cdf_unifUnitIcc hx
  have hmem : MemLp (id : ℝ → ℝ) 2 unifUnitIcc :=
    MemLp.of_bound measurable_id.aestronglyMeasurable 1
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> simp only [id] <;> linarith [hx.1, hx.2])
  have h1 : ∫ x, x ∂unifUnitIcc = 1 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  have h2 : ∫ x, x ^ 2 ∂unifUnitIcc = 1 / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  rw [variance_congr hae, variance_eq_sub hmem]
  simp only [Pi.pow_apply, id]
  rw [h1, h2]
  norm_num

/-- `P(X ≤ Y) = 1/2` for independent uniform `X`, `Y`. -/
theorem measureReal_le_unifUnitIcc :
    (unifUnitIcc.prod unifUnitIcc).real {p | p.1 ≤ p.2} = 1 / 2 := by
  rw [measureReal_le_eq_integral]
  have h : EqOn (fun x => unifUnitIcc.real (Ici x)) (fun x => 1 - x) (Icc (0 : ℝ) 1) :=
    fun x hx => by
      have e : Ici x ∩ Icc (0 : ℝ) 1 = Icc x 1 := by
        ext y
        simp only [mem_inter_iff, mem_Ici, mem_Icc]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, hx.1.trans h1, h2⟩
      simp only
      rw [measureReal_def, Measure.restrict_apply measurableSet_Ici, e, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [hx.2])]
  have hsub : ∫ x in (0 : ℝ)..1, (1 - x) = (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ x in (0 : ℝ)..1, x :=
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _)
  rw [setIntegral_congr_fun measurableSet_Icc h, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, hsub, integral_id,
    intervalIntegral.integral_const]
  norm_num

/-- For two uniform samples the Wilcoxon variance is `1/12`, whatever `λ`. -/
theorem wilcoxonVar_unifUnitIcc (lam : ℝ) : wilcoxonVar unifUnitIcc unifUnitIcc lam = 1 / 12 := by
  rw [wilcoxonVar_of_noAtoms, variance_cdf_unifUnitIcc]
  ring

/-- **Non-vacuity of `weakConv_wilcoxon_gaussian`**: for two uniform samples of equal sizes
`m = n = k`, `√(k/2)(∫ 𝔽_k d𝔾_k − 1/2) ⇝ N(0, 1/12)`. -/
theorem weakConv_wilcoxon_unifUnitIcc [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] :
    WeakConv (fun _ : ℕ => (canonLaw unifUnitIcc).prod (canonLaw unifUnitIcc))
      (fun k ω => wilcoxonRate k k •
        (stieltjesMap (wilcoxonEmpPair k k ω) - 1 / 2))
      atTop (gaussianReal 0 (1 / 12 : ℝ).toNNReal) := by
  have hlam : Tendsto (fun k : ℕ => (k : ℝ) / (k + k)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
    have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
    ring
  obtain ⟨-, -, -, -, h⟩ :=
    weakConv_wilcoxon_gaussian unifUnitIcc unifUnitIcc tendsto_id tendsto_id hlam
  rwa [wilcoxonVar_unifUnitIcc, measureReal_le_unifUnitIcc] at h

/-- `weakConv_nelsonAalen_censored_marginals` applies to a point mass `δ_{(0, 1)}` and to the
uniform law of `Z` on `[−1/2, 1/2]` (uncensored), with `τ = 0`. -/
example : True := by
  let _ : MeasurableSpace (LInf ℝ × LInf ℝ) := borel _
  have _ : BorelSpace (LInf ℝ × LInf ℝ) := ⟨rfl⟩
  have _ := weakConv_nelsonAalen_censored_marginals (Measure.dirac ((0 : ℝ), true))
    censRiskSet_dirac_pos
  have _ := weakConv_nelsonAalen_censored_marginals
    (trimExampleMeasure.prod (Measure.dirac true)) censRiskSet_uniform_pos
  trivial

end Uniform

/-! ### The Wilcoxon variance with atoms -/

section Atoms

/-- The two-point law `p δ_x + (1 − p) δ_y` on `ℝ`. -/
noncomputable def twoPointLaw (p x y : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal (1 - p) • Measure.dirac y

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

theorem isProbabilityMeasure_twoPointLaw (x y : ℝ) :
    IsProbabilityMeasure (twoPointLaw p x y) := ⟨by
  rw [twoPointLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1), add_sub_cancel, ENNReal.ofReal_one]⟩

theorem integral_twoPointLaw (x y : ℝ) (f : ℝ → ℝ) :
    ∫ z, f z ∂twoPointLaw p x y = p * f x + (1 - p) * f y := by
  rw [twoPointLaw,
    integral_add_measure ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.2 hp1), smul_eq_mul,
    smul_eq_mul]

theorem variance_twoPointLaw (x y : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Var[f; twoPointLaw p x y] = p * (1 - p) * (f x - f y) ^ 2 := by
  rw [variance_eq_integral hf.aemeasurable, integral_twoPointLaw hp0 hp1,
    integral_twoPointLaw hp0 hp1]
  ring

theorem measureReal_twoPointLaw (x y : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (twoPointLaw p x y).real s = p * s.indicator 1 x + (1 - p) * s.indicator 1 y := by
  rw [← integral_indicator_one hs, integral_twoPointLaw hp0 hp1]

omit hp0 hp1

/-- **The book's Wilcoxon variance fails with atoms.** For `X ∼ (δ₀ + δ₁)/2` and
`Y ∼ δ₀/3 + 2δ₁/3`, `var Q[X, ∞) = var G(X−) = 1/36` (the variance in `wilcoxonVar`) while
`var G(X) = 1/9` (the book's, p. 529). -/
theorem wilcoxon_atom_variances :
    Var[fun x => (twoPointLaw (1 / 3) 0 1).real (Ici x); twoPointLaw (1 / 2) 0 1] = 1 / 36 ∧
      Var[cdf (twoPointLaw (1 / 3) 0 1); twoPointLaw (1 / 2) 0 1] = 1 / 9 := by
  have hQ := isProbabilityMeasure_twoPointLaw (p := 1 / 3) (by norm_num) (by norm_num) 0 1
  constructor
  · rw [variance_twoPointLaw (by norm_num) (by norm_num) 0 1
      (Antitone.measurable fun a b hab => measureReal_mono (Ici_subset_Ici.2 hab))]
    rw [measureReal_twoPointLaw (by norm_num) (by norm_num) 0 1 measurableSet_Ici,
      measureReal_twoPointLaw (by norm_num) (by norm_num) 0 1 measurableSet_Ici]
    norm_num [indicator]
  · rw [variance_twoPointLaw (by norm_num) (by norm_num) 0 1 (cdf _).mono.measurable,
      cdf_eq_real, cdf_eq_real,
      measureReal_twoPointLaw (by norm_num) (by norm_num) 0 1 measurableSet_Iic,
      measureReal_twoPointLaw (by norm_num) (by norm_num) 0 1 measurableSet_Iic]
    norm_num [indicator]

/-- The two variances of `wilcoxon_atom_variances` differ. -/
theorem wilcoxon_atom_variance_ne :
    Var[fun x => (twoPointLaw (1 / 3) 0 1).real (Ici x); twoPointLaw (1 / 2) 0 1] ≠
      Var[cdf (twoPointLaw (1 / 3) 0 1); twoPointLaw (1 / 2) 0 1] := by
  rw [wilcoxon_atom_variances.1, wilcoxon_atom_variances.2]
  norm_num

end Atoms

end EmpiricalProcess
