/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.FiniteDimCLT
import EmpiricalProcess.Weak.BoundedFunctions
import EmpiricalProcess.Statistics.DeltaMethodGaussian
import EmpiricalProcess.Statistics.KaplanMeierFG
import Mathlib.Probability.BrownianMotion.Basic

/-!
# The delta-method limits of §3.10 as Gaussian processes

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10:
Example 3.10.20 (Nelson–Aalen, pp. 529–530), Example 3.10.33 (Kaplan–Meier, p. 540) and
Example 3.10.35 (multivariate trimming, pp. 542–543), with Lemma 1.5.3 (p. 34) and Lemma 3.10.8
(p. 522). The limit theorems of `Statistics/DeltaMethodExamplesCov.lean`,
`Statistics/DeltaMethodExamplesCovKM.lean`, `Statistics/KaplanMeierLimit.lean`,
`Statistics/KaplanMeierFG.lean` and `Statistics/DeltaMethodExamplesStopped.lean` identify the
finite-dimensional laws of these limits as centered multivariate normal laws. This file identifies
the limit laws themselves: each is a tight Borel law on `ℓ^∞` under which the coordinate process
is a centered Gaussian process with an explicit covariance kernel, and it is the only tight law
with that property.

## Setting and notation

`ℓ^∞(T)` is `LInf T` with its Borel σ-field, `T` an arbitrary index set, and `coordVec c z =
(z(c_1), …, z(c_k))`. "Tight" means `∀ ε > 0, ∃` compact `K` with `L(K) ≥ 1 − ε`. A kernel
`K : T → T → ℝ` is positive semidefinite if every matrix `(K(c_j, c_l))_{jl}` is. Pre-Brownian
motion is Mathlib's `IsPreBrownianReal`: a process indexed by `ℝ≥0` whose finite-dimensional laws
are those of standard Brownian motion (no path regularity). The censoring notation (`censPair`,
`naVar`, `greenwoodInt`, `kmInfl`, …) is that of `Statistics/DeltaMethodExamplesCovKM.lean`, and
the trimming notation (`TrimmingHyp`, `trimDeriv`, `trimInfl`) that of
`Statistics/DeltaMethodExamplesStopped.lean`.

## Main declarations

* **Centred Gaussian processes with kernel `K`.** `IsCenteredGaussianProcess X K P`: `X` is a
  Gaussian process (Mathlib's `IsGaussianProcess`), `E X_t = 0` and `cov(X_s, X_t) = K(s, t)`.
  `posSemidef_of_covariance` (covariance kernels are positive semidefinite),
  `IsCenteredGaussianProcess.posSemidef`, `hasGaussianLaw_toLp_of_isGaussianProcess` and
  `IsCenteredGaussianProcess.map_toLp_eq`: the vector `(X_{c_1}, …, X_{c_k})` is
  `N(0, (K(c_j, c_l))_{jl})`.
* **The bridge from marginals to the process.** `hasGaussianLaw_coordVec_of_map_eq`,
  `isGaussianProcess_coord_of_map_coordVec_eq` (normal marginals with any means and covariances
  give a Gaussian coordinate process) and **`isCenteredGaussianProcess_coord_of_map_coordVec_eq`**:
  if `K` is positive semidefinite and every marginal of `L` is `N(0, (K(t_j, t_l))_{jl})`, the
  coordinate process under `L` is a centered Gaussian process with kernel `K`.
  `isCenteredGaussianProcess_coord_iff` is the equivalence.
* **Uniqueness and Gaussianity of the law.** **`eq_of_isCenteredGaussianProcess_coord`**: two tight
  laws on `ℓ^∞(T)` whose coordinate processes are centered Gaussian with the same kernel are equal
  (from Lemma 1.5.3, `measure_eq_of_map_coordVec_eq_of_isTight`).
  `isGaussian_of_isGaussianProcess_coord`: a tight law with a Gaussian coordinate process is a
  Gaussian measure on `ℓ^∞(T)` (Lemma 3.10.8, `isGaussian_map_of_isGaussianProcess`).
* **Time-changed Brownian motion.** `isCenteredGaussianProcess_timeChange`: for a pre-Brownian
  motion `B`, a nondecreasing `C ≥ 0` and any `a`, `t ↦ a(t) B(C(t))` is centered Gaussian with
  kernel `a(s) a(t) C(s ∧ t)`; `map_coordVec_eq_map_timeChange`: a law on `ℓ^∞(T)` whose
  coordinate process has this kernel has the finite-dimensional laws of `a · (B ∘ C)`.
  `monotone_and_nonneg_of_posSemidef_min` and `monotone_and_nonneg_of_covariance_min`: a positive
  semidefinite kernel `C(s ∧ t)` forces `C` to be nondecreasing and nonnegative.
* `isTight_map_of_continuousOn`: a tight law concentrated on a closed set `V` has a tight image
  under a map continuous on `V`.
* **Nelson–Aalen** (Example 3.10.20). `monotone_naVar`,
  **`weakConv_nelsonAalen_censored_gaussianProcess`**: the limit law `L'` of `√n(Λ̂_n − Λ)` is
  tight and its coordinate process is centered Gaussian with kernel `C(s ∧ t)`, `C = naVar`;
  **`map_coordVec_eq_brownian_naVar`**: its finite-dimensional laws are those of `B ∘ C` for every
  pre-Brownian motion `B` (the book's `Z(C)`, p. 530).
* **Kaplan–Meier** (Example 3.10.33). `monotone_greenwoodInt`,
  **`weakConv_kaplanMeier_censored_gaussianProcess`**: the limit law of `√n(Ŝ_n − S)` is tight and
  its coordinate process is centered Gaussian with the Greenwood kernel
  `S(s) S(t) C̃(s ∧ t)`, `C̃ = greenwoodInt`; `map_coordVec_eq_brownian_greenwood`: its
  finite-dimensional laws are those of `t ↦ S(t) B(C̃(t))`. Under independent censoring, in terms
  of `F` and `G`: `greenwoodKernel_censLaw`, **`weakConv_kaplanMeier_censLaw_gaussianProcess`**
  (kernel `(1 − F(s ∧ τ))(1 − F(t ∧ τ)) ∫_{(−∞, s ∧ t ∧ τ]} dF/((1 − F)(1 − F_−)(1 − G_−))`) and
  `map_coordVec_eq_brownian_censLaw`.
* **Trimming** (Example 3.10.35). `memLp_trimInfl` and
  **`weakConv_trimMap_empirical_gaussianProcess`**: the limit law of `√n(R_{ℙ_n} − R_P)` in
  `ℓ^∞(S^{d−1})` is tight and its coordinate process is centered Gaussian with kernel
  `cov(ψ_u, ψ_w)`, `ψ_u = trimInfl` (closed form `covariance_trimInfl`).

In each application, `eq_of_isCenteredGaussianProcess_coord` and
`isGaussian_of_isGaussianProcess_coord` apply to the limit law: it is the unique tight law with
the stated kernel, and it is a Gaussian measure on `ℓ^∞`.

## Method

The bridge writes `z ↦ (z(t))_{t ∈ I}` for a finite set `I` as a linear image of one
`coordVec c`, so normal marginals give a Gaussian process; the mean and covariance are read from
one- and two-point marginals. Conversely, two Gaussian laws on `ℝ^k` with the same mean and
covariance agree (`IsGaussian.ext`), which identifies the marginals of a centered Gaussian
process. Tightness of each limit law is transported from the tight input limit through the
derivative, which is continuous on the closed set that carries the input law. The marginal
statements of the imported files concern a possibly different input limit; weak limits are unique
(`WeakConv.unique`), so the two output laws coincide. The time change uses
`cov(B_u, B_v) = u ∧ v` and `C(s) ∧ C(t) = C(s ∧ t)` for nondecreasing `C`.

## Deviations from the book and generality

* The bridge holds for any index set `T` and any positive semidefinite `K`, and needs no
  tightness; tightness enters only through uniqueness and Gaussianity of the law. Positive
  semidefiniteness cannot be dropped: Mathlib's `multivariateGaussian 0 S` is the point mass at
  `0` when `S` is not positive semidefinite.
* Example 3.10.20 (pp. 529–530) states `√n(Λ̂_n − Λ) ⇝ Z(C)` in `D[0, τ]` (p. 530) and
  derives the covariance by martingale calculus. Here the limit is in `ℓ^∞(ℝ)` for the pair
  stopped at `τ`, under `H̄(τ) > 0` (the book: `H(τ) < 1`), the covariance comes from the
  influence functions (`covariance_naInfl`), and the identification with `Z(C)` is at the level
  of all finite-dimensional laws, for every pre-Brownian motion. `C` includes the factor
  `1 − ΔΛ`, as in the book, so atoms are allowed.
* Example 3.10.33 (p. 540) gives the pathwise form `S(t) ∫_{(0, t]} (1 − ΔΛ)⁻¹ dZ` of the
  limit and its Greenwood covariance. The representation `S · (B ∘ C̃)` of the
  finite-dimensional laws is not stated there.
* Example 3.10.35 (pp. 542–543) states the covariance of the trimming limit; tightness of the
  input limit `𝔾_P` comes from the Donsker property of the half-spaces (p. 542). Here the
  trimming limit is shown to be tight and is identified as the tight centered Gaussian law
  with that covariance. No Brownian representation is given or claimed.

## Open items

* The statements about Brownian motion here are conditional on a given pre-Brownian motion `B`.
  (A Brownian motion with continuous paths is constructed in
  `Probability/BrownianContinuous.lean` (`exists_isBrownianReal`), and the equality of the limit
  laws with the laws on `ℓ^∞` of `B ∘ C` (Nelson–Aalen) and `S · (B ∘ C̃)` (Kaplan–Meier) is in
  `Statistics/DeltaMethodTimeChange.lean`.)
* The pathwise form `S(t) ∫_{(0, t]} (1 − ΔΛ)⁻¹ dZ` of the Kaplan–Meier limit (p. 540) and the
  martingale description of the Nelson–Aalen limit (p. 530).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Centred Gaussian processes with a given covariance kernel -/

section Kernel

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **A centered Gaussian process with covariance kernel `K`**: `X` is a Gaussian process
(Mathlib's `IsGaussianProcess`: all finite-dimensional laws are Gaussian), `E X_t = 0` for every
`t`, and `cov(X_s, X_t) = K(s, t)` for all `s`, `t`. -/
structure IsCenteredGaussianProcess (X : T → Ω → ℝ) (K : T → T → ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess X P
  integral_eq_zero : ∀ t, P[X t] = 0
  covariance_eq : ∀ s t, cov[X s, X t; P] = K s t

/-- A covariance kernel is positive semidefinite: for square-integrable `f_t`, every matrix
`(cov(f_{c_j}, f_{c_l}))_{jl}` is positive semidefinite. -/
theorem posSemidef_of_covariance [IsProbabilityMeasure P] {f : T → Ω → ℝ}
    (hf : ∀ t, MemLp (f t) 2 P) {k : ℕ} (c : Fin k → T) :
    (Matrix.of fun j l => cov[f (c j), f (c l); P]).PosSemidef :=
  posSemidef_empiricalCovMatrix (μ := P) (X := fun _ : ℕ => (id : Ω → Ω))
    (f := fun j => f (c j)) fun j => hf (c j)

/-- The kernel of a centered Gaussian process is positive semidefinite. -/
theorem IsCenteredGaussianProcess.posSemidef {X : T → Ω → ℝ} {K : T → T → ℝ}
    (hX : IsCenteredGaussianProcess X K P) {k : ℕ} (c : Fin k → T) :
    (Matrix.of fun j l => K (c j) (c l)).PosSemidef := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  have h := posSemidef_of_covariance (P := P) (f := X)
    (fun t => (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two) c
  simpa only [hX.covariance_eq] using h

/-- The vector `(X_{c_1}, …, X_{c_k})` of a Gaussian process is Gaussian in `ℝ^k`. -/
theorem hasGaussianLaw_toLp_of_isGaussianProcess {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    {k : ℕ} (c : Fin k → T) :
    HasGaussianLaw (fun ω => (WithLp.toLp 2 fun j => X (c j) ω : EuclideanSpace ℝ (Fin k))) P := by
  classical
  let Λ₀ : ((Finset.univ.image c) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    { toFun x j := x ⟨c j, by simp⟩
      map_add' x y := by ext; simp
      map_smul' m x := by ext; simp }
  let Λ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap.comp Λ₀
  have h := (hX.hasGaussianLaw (Finset.univ.image c)).map_fun Λ
  convert h using 1
  funext ω
  rfl

/-- **Finite-dimensional laws of a centered Gaussian process with kernel `K`**: the vector
`(X_{c_1}, …, X_{c_k})` is `N(0, (K(c_j, c_l))_{jl})`. -/
theorem IsCenteredGaussianProcess.map_toLp_eq {X : T → Ω → ℝ} {K : T → T → ℝ}
    (hX : IsCenteredGaussianProcess X K P) {k : ℕ} (c : Fin k → T) :
    P.map (fun ω => (WithLp.toLp 2 fun j => X (c j) ω : EuclideanSpace ℝ (Fin k))) =
      multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l)) := by
  have hP := hX.isGaussianProcess.isProbabilityMeasure
  have hV := hasGaussianLaw_toLp_of_isGaussianProcess hX.isGaussianProcess c
  have hVm := hV.aemeasurable
  have := hV.isGaussian_map
  have hS := hX.posSemidef c
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian']
    ext j
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin k) => x)
        (P.map fun ω => (WithLp.toLp 2 fun j => X (c j) ω : EuclideanSpace ℝ (Fin k))) :=
      IsGaussian.integrable_id
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) j).integral_comp_comm hint
    simp only [id_eq]
    refine h1.symm.trans ?_
    rw [integral_map hVm
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) j).continuous.aestronglyMeasurable]
    simpa using hX.integral_eq_zero (c j)
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian hS, covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map _ _ hVm]
    · simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      simp [PiLp.inner_apply, Function.comp_def, hX.covariance_eq, Matrix.mulVec, dotProduct]
    all_goals exact Measurable.aestronglyMeasurable (by fun_prop)


/-- **Time-changed Brownian motion**: for a pre-Brownian motion `B` (Mathlib's
`IsPreBrownianReal`), a nondecreasing `C ≥ 0` and any `a`, the process `t ↦ a(t) B(C(t))` is a
centered Gaussian process with covariance `a(s) a(t) C(s ∧ t)`. -/
theorem isCenteredGaussianProcess_timeChange {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    [LinearOrder T] {C : T → ℝ} (hC : Monotone C) (hC0 : ∀ t, 0 ≤ C t) (a : T → ℝ) :
    IsCenteredGaussianProcess (fun t ω => a t * B (C t).toNNReal ω)
      (fun s t => a s * a t * C (min s t)) P where
  isGaussianProcess := (hB.isGaussianProcess.comp_right fun t => (C t).toNNReal).smul a
  integral_eq_zero t := by
    show ∫ ω, a t * B (C t).toNNReal ω ∂P = 0
    rw [integral_const_mul, hB.integral_eval, mul_zero]
  covariance_eq s t := by
    show cov[fun ω => a s * B (C s).toNNReal ω, fun ω => a t * B (C t).toNNReal ω; P] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_fun_eval,
      NNReal.coe_min, Real.coe_toNNReal _ (hC0 s), Real.coe_toNNReal _ (hC0 t), hC.map_min]
    ring

/-- A kernel of the form `C(s ∧ t)` on a linearly ordered index set is positive semidefinite only
if `C` is nondecreasing and nonnegative (`C(t) − C(s)` is the variance of an increment). -/
theorem monotone_and_nonneg_of_posSemidef_min [LinearOrder T] {C : T → ℝ}
    (hK : ∀ k (c : Fin k → T), (Matrix.of fun j l => C (min (c j) (c l))).PosSemidef) :
    Monotone C ∧ ∀ t, 0 ≤ C t := by
  refine ⟨fun s t hst => ?_, fun t => ?_⟩
  · have h := (hK 2 ![s, t]).dotProduct_mulVec_nonneg ![-1, 1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, min_eq_left hst, min_eq_right hst] at h
    linarith
  · have h := (hK 1 ![t]).dotProduct_mulVec_nonneg ![1]
    simpa [Matrix.mulVec, dotProduct] using h

/-- If `cov(f_s, f_t) = C(s ∧ t)` for square-integrable `f_t`, then `C` is nondecreasing and
nonnegative. -/
theorem monotone_and_nonneg_of_covariance_min [LinearOrder T] [IsProbabilityMeasure P]
    {f : T → Ω → ℝ} (hf : ∀ t, MemLp (f t) 2 P) {C : T → ℝ}
    (hC : ∀ s t, cov[f s, f t; P] = C (min s t)) : Monotone C ∧ ∀ t, 0 ≤ C t :=
  monotone_and_nonneg_of_posSemidef_min fun k c => by
    simpa only [hC] using posSemidef_of_covariance hf c

end Kernel

/-! ### From finite-dimensional marginals to the process -/

section Bridge

variable {T : Type*}

/-- A measure on `ℓ^∞(T)` whose marginal at `c` is multivariate normal makes `coordVec c` a
Gaussian vector. -/
theorem hasGaussianLaw_coordVec_of_map_eq {L : Measure (LInf T)} {k : ℕ} {c : Fin k → T}
    {m : EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ}
    (h : L.map (coordVec c) = multivariateGaussian m S) : HasGaussianLaw (coordVec c) L where
  aemeasurable := (continuous_coordVec c).measurable.aemeasurable
  isGaussian_map := by rw [h]; infer_instance

/-- **Gaussian marginals give a Gaussian process.** If every finite-dimensional marginal of a
measure `L` on `ℓ^∞(T)` is a multivariate normal law (any means and covariance matrices), then
the coordinate process `t ↦ z(t)` under `L` is a Gaussian process. -/
theorem isGaussianProcess_coord_of_map_coordVec_eq {L : Measure (LInf T)}
    {m : ∀ k, (Fin k → T) → EuclideanSpace ℝ (Fin k)}
    {S : ∀ k, (Fin k → T) → Matrix (Fin k) (Fin k) ℝ}
    (hmarg : ∀ k (c : Fin k → T), L.map (coordVec c) = multivariateGaussian (m k c) (S k c)) :
    IsGaussianProcess (fun t (z : LInf T) => z t) L where
  hasGaussianLaw I := by
    classical
    let e := I.equivFin
    let c : Fin I.card → T := fun j => (e.symm j : T)
    let Λ₀ : (Fin I.card → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x i := x (e i)
        map_add' x y := by ext; simp
        map_smul' r x := by ext; simp }
    let Λ := Λ₀.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin I.card => ℝ)).toContinuousLinearMap
    have h := (hasGaussianLaw_coordVec_of_map_eq (hmarg _ c)).map_fun Λ
    convert h using 1
    funext z
    funext i
    simp [Λ, Λ₀, coordVec, c]

/-- **Bridge from marginals to the process.** Let `K` be a positive semidefinite kernel on `T`.
If every finite-dimensional marginal of `L` on `ℓ^∞(T)` is `N(0, (K(t_j, t_l))_{jl})`, then the
coordinate process under `L` is a centered Gaussian process with covariance kernel `K`. -/
theorem isCenteredGaussianProcess_coord_of_map_coordVec_eq {L : Measure (LInf T)}
    {K : T → T → ℝ}
    (hK : ∀ k (c : Fin k → T), (Matrix.of fun j l => K (c j) (c l)).PosSemidef)
    (hmarg : ∀ k (c : Fin k → T),
      L.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l))) :
    IsCenteredGaussianProcess (fun t (z : LInf T) => z t) K L where
  isGaussianProcess := isGaussianProcess_coord_of_map_coordVec_eq hmarg
  integral_eq_zero t := by
    have hm := (continuous_coordVec (![t] : Fin 1 → T)).measurable.aemeasurable (μ := L)
    have h1 : ∫ z, z t ∂L = ∫ v, v 0 ∂(L.map (coordVec ![t])) := by
      rw [integral_map hm (by fun_prop)]
      rfl
    have h2 := (measurePreserving_eval_multivariateGaussian (μ := 0) (hK 1 ![t])
      (i := 0)).map_eq
    rw [h1, hmarg 1 ![t]]
    have h3 := integral_map
      (μ := multivariateGaussian 0 (Matrix.of fun j l => K ((![t] : Fin 1 → T) j) (![t] l)))
      (φ := fun x : EuclideanSpace ℝ (Fin 1) => x 0) (by fun_prop) (f := fun y : ℝ => y)
      aestronglyMeasurable_id
    rw [h2, integral_id_gaussianReal] at h3
    simpa using h3.symm
  covariance_eq s t := by
    have hm := (continuous_coordVec (![s, t] : Fin 2 → T)).measurable.aemeasurable (μ := L)
    have h := covariance_eval_multivariateGaussian (μ := 0) (hK 2 ![s, t]) 0 1
    rw [← hmarg 2 ![s, t], covariance_map (by fun_prop) (by fun_prop) hm] at h
    simpa [coordVec, Function.comp_def] using h

/-- **Characterization**: for a positive semidefinite kernel `K`, the coordinate process under a
measure `L` on `ℓ^∞(T)` is a centered Gaussian process with covariance `K` if and only if every
finite-dimensional marginal of `L` is `N(0, (K(t_j, t_l))_{jl})`. -/
theorem isCenteredGaussianProcess_coord_iff {L : Measure (LInf T)} {K : T → T → ℝ}
    (hK : ∀ k (c : Fin k → T), (Matrix.of fun j l => K (c j) (c l)).PosSemidef) :
    IsCenteredGaussianProcess (fun t (z : LInf T) => z t) K L ↔
      ∀ k (c : Fin k → T),
        L.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l)) :=
  ⟨fun h _ c => h.map_toLp_eq c, isCenteredGaussianProcess_coord_of_map_coordVec_eq hK⟩

/-- **Uniqueness of the tight Gaussian law with kernel `K`** (Lemma 1.5.3, p. 34): two tight Borel
measures on `ℓ^∞(T)` under which the coordinate process is centered Gaussian with the same
covariance kernel are equal. -/
theorem eq_of_isCenteredGaussianProcess_coord {ν₁ ν₂ : Measure (LInf T)} {K : T → T → ℝ}
    (h₁ : IsCenteredGaussianProcess (fun t (z : LInf T) => z t) K ν₁)
    (h₂ : IsCenteredGaussianProcess (fun t (z : LInf T) => z t) K ν₂)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν₁ C)
    (ht₂ : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν₂ C) :
    ν₁ = ν₂ := by
  have := h₁.isGaussianProcess.isProbabilityMeasure
  have := h₂.isGaussianProcess.isProbabilityMeasure
  exact measure_eq_of_map_coordVec_eq_of_isTight ht₁ ht₂ fun k c =>
    (h₁.map_toLp_eq c).trans (h₂.map_toLp_eq c).symm

/-- **The law is Gaussian on `ℓ^∞(T)`** (Lemma 3.10.8, p. 522): a tight Borel measure under which
the coordinate process is a Gaussian process is a Gaussian measure (every continuous linear
functional has a normal law). -/
theorem isGaussian_of_isGaussianProcess_coord {L : Measure (LInf T)}
    (hL : IsGaussianProcess (fun t (z : LInf T) => z t) L)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ L C) :
    IsGaussian L := by
  have := hL.isProbabilityMeasure
  have h := isGaussian_map_of_isGaussianProcess (X := id) (P := L) (fun ε hε => ?_) hL
  · simpa using h
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨∅, isCompact_empty, le_top⟩
  obtain ⟨C, hC, hLC⟩ := ht ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
  refine ⟨C, hC, ?_⟩
  have := measure_compl_le_of_ofReal_one_sub_le hC.isClosed.measurableSet hLC
  rwa [ENNReal.ofReal_toReal hεt] at this

/-- **Identification with a time-changed Brownian motion.** If the coordinate process under `L`
is centered Gaussian with covariance `a(s) a(t) C(s ∧ t)`, `C` nondecreasing and nonnegative, then
for every pre-Brownian motion `B` the finite-dimensional laws of `L` are those of
`t ↦ a(t) B(C(t))`. -/
theorem map_coordVec_eq_map_timeChange [LinearOrder T] {L : Measure (LInf T)} {a C : T → ℝ}
    (hL : IsCenteredGaussianProcess (fun t (z : LInf T) => z t)
      (fun s t => a s * a t * C (min s t)) L)
    (hC : Monotone C) (hC0 : ∀ t, 0 ≤ C t) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {k : ℕ} (c : Fin k → T) :
    L.map (coordVec c) =
      P.map fun ω => (WithLp.toLp 2 fun j => a (c j) * B (C (c j)).toNNReal ω :
        EuclideanSpace ℝ (Fin k)) :=
  (hL.map_toLp_eq c).trans
    ((isCenteredGaussianProcess_timeChange hB hC hC0 a).map_toLp_eq c).symm

end Bridge

/-! ### Tightness of images -/

/-- A Borel probability measure that is tight and concentrated on a closed set `V` has a tight
image under any map continuous on `V`. -/
theorem isTight_map_of_continuousOn {D E : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure D}
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {V : Set D} (hV : IsClosed V) (hνV : ∀ᵐ x ∂ν, x ∈ V) {g : D → E} (hg : ContinuousOn g V) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν.map g K := by
  have hgm : AEMeasurable g ν := by
    have := hg.aemeasurable (μ := ν) hV.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hνV] at this
  intro ε hε
  obtain ⟨K, hK, hνK⟩ := ht ε hε
  have hKV : IsCompact (K ∩ V) := hK.inter_right hV
  have hgK : IsCompact (g '' (K ∩ V)) := hKV.image_of_continuousOn (hg.mono inter_subset_right)
  refine ⟨g '' (K ∩ V), hgK, hνK.trans ?_⟩
  rw [Measure.map_apply_of_aemeasurable hgm hgK.isClosed.measurableSet,
    ← measure_inter_conull (s := K) (t := V) (ae_iff.1 hνV)]
  exact measure_mono (subset_preimage_image g _)

/-! ### Example 3.10.20: the Nelson–Aalen limit -/

section NelsonAalen

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}

/-- The variance function `C` of the Nelson–Aalen limit (`naVar`) is nondecreasing and
nonnegative: `C(s ∧ t)` is the covariance of the influence functions. -/
theorem monotone_naVar (hτ : 0 < P.real (censRiskSet τ)) :
    Monotone (naVar P τ) ∧ ∀ t, 0 ≤ naVar P τ t :=
  monotone_and_nonneg_of_covariance_min (memLp_naInfl hτ) (covariance_naInfl hτ)

/-- **Example 3.10.20 (Nelson–Aalen), the limit process** (pp. 529–530): for i.i.d. censored
observations with law `P` and `H̄(τ) = P(Z ≥ τ) > 0`, there is a tight probability measure `L`,
the weak limit of `√n((H_n^{uc}, H̄_n) − (H^{uc}, H̄))` for the pairs stopped at `τ`
(`censEmpPair τ`, `censPair P τ`), such that `√n(Λ̂_n − Λ)` converges weakly
in `ℓ^∞(ℝ)` to `L' = L ∘ Λ'⁻¹`, `L'` is tight, and the coordinate process under `L'` is a
centered Gaussian process with covariance `C(s ∧ t)`, `C = naVar`. By
`eq_of_isCenteredGaussianProcess_coord`, `L'` is the only tight law with this property; by
`isGaussian_of_isGaussianProcess_coord` it is a Gaussian measure on `ℓ^∞(ℝ)`. -/
theorem weakConv_nelsonAalen_censored_gaussianProcess [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ))) atTop
        (L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤
        L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2) K) ∧
      IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t) (fun s t => naVar P τ (min s t))
        (L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2)) := by
  obtain ⟨L, -, hL, htight, hpath, hconv, hNA⟩ := weakConv_nelsonAalen_censored P hτ
  obtain ⟨L₂, hL₂, -, hNA₂, hmarg⟩ := weakConv_nelsonAalen_censored_marginals_naVar hτ
  have heq := hNA.unique hNA₂
  have hVs : ((regLInf.prod regLInf : Submodule ℝ (LInf ℝ × LInf ℝ)) :
      Set (LInf ℝ × LInf ℝ)) = (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ)) :=
    Submodule.prod_coe _ _
  have hH := hadamardDiff_nelsonAalenMap (lc := true) (A := (censPair P τ).1) hτ
    (fun x => censPair_hB x) (censPair_hBi hτ) (censPair_hBc hτ) 1
  rw [stepClosure_eq_regLInf, ← hVs] at hH
  have hK : ∀ k (c : Fin k → ℝ),
      (Matrix.of fun j l => naVar P τ (min (c j) (c l))).PosSemidef := fun k c => by
    simpa only [covariance_naInfl hτ] using posSemidef_of_covariance (memLp_naInfl hτ) c
  refine ⟨L, hL, htight, hconv, hNA, ?_, ?_⟩
  · refine isTight_map_of_continuousOn htight (isClosed_regLInf.prod isClosed_regLInf) hpath ?_
    rw [← hVs]
    exact hH.continuousOn
  · rw [heq]
    exact isCenteredGaussianProcess_coord_of_map_coordVec_eq hK hmarg

/-- **Finite-dimensional laws of the Nelson–Aalen limit: those of `B ∘ C`** (p. 530: "distributed as
`Z(C)` for a standard Brownian motion `Z`"): if the coordinate process under `L'` is centered
Gaussian with covariance `C(s ∧ t)`, `C = naVar` (as for the limit law of
`weakConv_nelsonAalen_censored_gaussianProcess`), then for every pre-Brownian motion `B` the
finite-dimensional laws of `L'` are those of `t ↦ B(C(t))`. -/
theorem map_coordVec_eq_brownian_naVar (hτ : 0 < P.real (censRiskSet τ))
    {L' : Measure (LInf ℝ)}
    (hL' : IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
      (fun s t => naVar P τ (min s t)) L')
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B Q) {k : ℕ} (c : Fin k → ℝ) :
    L'.map (coordVec c) =
      Q.map fun ω => (WithLp.toLp 2 fun j => B (naVar P τ (c j)).toNNReal ω :
        EuclideanSpace ℝ (Fin k)) := by
  obtain ⟨hmono, hnn⟩ := monotone_naVar hτ
  have hL'' : IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
      (fun s t => (fun _ : ℝ => (1 : ℝ)) s * (fun _ : ℝ => (1 : ℝ)) t * naVar P τ (min s t))
      L' :=
    ⟨hL'.isGaussianProcess, hL'.integral_eq_zero, fun s t => by
      simp only [one_mul]; exact hL'.covariance_eq s t⟩
  simpa only [one_mul] using map_coordVec_eq_map_timeChange hL'' hmono hnn hB c

end NelsonAalen

/-! ### Example 3.10.33: the Kaplan–Meier limit -/

section KaplanMeier

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}

/-- The Greenwood integral `greenwoodInt` is nondecreasing and nonnegative: it is the variance
function of the weighted Nelson–Aalen influence functions with weight `1/(1 − ΔΛ)`. -/
theorem monotone_greenwoodInt (hτ : 0 < P.real (censRiskSet τ)) :
    Monotone (greenwoodInt P τ) ∧ ∀ t, 0 ≤ greenwoodInt P τ t :=
  monotone_and_nonneg_of_covariance_min
    (memLp_naInflW hτ (measurable_kmWeight P τ) (abs_kmWeight_le hτ)) fun s t => by
      rw [covariance_naInflW hτ (measurable_kmWeight P τ) (abs_kmWeight_le hτ), naVarW_kmWeight]

/-- **Example 3.10.33 (Kaplan–Meier), the limit process** (p. 540): for i.i.d. censored
observations with law `P` and `H̄(τ) > 0` (atoms, ties and `ΔΛ(τ) = 1` allowed), there is a tight
probability measure `L`, the weak limit of `√n((H_n^{uc}, H̄_n) − (H^{uc}, H̄))` for the pairs
stopped at `τ` (`censEmpPair τ`, `censPair P τ`), such that `√n(Ŝ_n − S)` converges weakly in
`ℓ^∞(ℝ)` to `L' = L ∘ φ'⁻¹`, `L'` is tight, and the coordinate process under `L'` is a centered
Gaussian process with the Greenwood covariance
`S(s) S(t) ∫_{(−∞, s ∧ t ∧ τ]} dΛ / ((1 − ΔΛ) H̄)` (`greenwoodInt`). -/
theorem weakConv_kaplanMeier_censored_gaussianProcess [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - kaplanMeierMap (censPair P τ))) atTop
        (L.map fun h => prodIntDeriv (-nelsonAalenMap (censPair P τ))
          (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤
        (L.map fun h => prodIntDeriv (-nelsonAalenMap (censPair P τ))
          (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h)) K) ∧
      IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
        (fun s t => kaplanMeierMap (censPair P τ) s * kaplanMeierMap (censPair P τ) t *
          greenwoodInt P τ (min s t))
        (L.map fun h => prodIntDeriv (-nelsonAalenMap (censPair P τ))
          (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h)) := by
  obtain ⟨L, -, hL, htight, hpath, hconv, hKM⟩ := weakConv_kaplanMeier_censored P hτ
  obtain ⟨L₂, hL₂, -, hKM₂, hmarg⟩ := weakConv_kaplanMeier_censored_marginals P hτ
  have heq := hKM.unique hKM₂
  have hVs : ((regLInf.prod regLInf : Submodule ℝ (LInf ℝ × LInf ℝ)) :
      Set (LInf ℝ × LInf ℝ)) = (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ)) :=
    Submodule.prod_coe _ _
  have hH := hadamardDiff_kaplanMeierMap (lc := true) (A := (censPair P τ).1)
    (B := (censPair P τ).2) hτ (fun x => censPair_hB x) (censPair_hBi hτ) (censPair_hBc hτ) 1 1
  rw [stepClosure_eq_regLInf, ← hVs] at hH
  have hK : ∀ k (c : Fin k → ℝ), (Matrix.of fun j l =>
      kaplanMeierMap (censPair P τ) (c j) * kaplanMeierMap (censPair P τ) (c l) *
        greenwoodInt P τ (min (c j) (c l))).PosSemidef := fun k c => by
    simpa only [covariance_kmInfl hτ] using posSemidef_of_covariance (memLp_kmInfl hτ) c
  refine ⟨L, hL, htight, hconv, hKM, ?_, ?_⟩
  · refine isTight_map_of_continuousOn htight (isClosed_regLInf.prod isClosed_regLInf) hpath ?_
    rw [← hVs]
    exact hH.continuousOn
  · rw [heq]
    exact isCenteredGaussianProcess_coord_of_map_coordVec_eq hK hmarg

/-- **Finite-dimensional laws of the Kaplan–Meier limit: those of `S · (B ∘ C̃)`**: if the
coordinate process under `L'` is centered Gaussian with the Greenwood covariance (as for the
limit law of `weakConv_kaplanMeier_censored_gaussianProcess`), then for every pre-Brownian
motion `B` the
finite-dimensional laws of `L'` are those of `t ↦ S(t) B(C̃(t))`, `S` the Kaplan–Meier map of
the population pair and `C̃ = greenwoodInt`. -/
theorem map_coordVec_eq_brownian_greenwood (hτ : 0 < P.real (censRiskSet τ))
    {L' : Measure (LInf ℝ)}
    (hL' : IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
      (fun s t => kaplanMeierMap (censPair P τ) s * kaplanMeierMap (censPair P τ) t *
        greenwoodInt P τ (min s t)) L')
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B Q) {k : ℕ} (c : Fin k → ℝ) :
    L'.map (coordVec c) =
      Q.map fun ω => (WithLp.toLp 2 fun j =>
        kaplanMeierMap (censPair P τ) (c j) * B (greenwoodInt P τ (c j)).toNNReal ω :
        EuclideanSpace ℝ (Fin k)) :=
  map_coordVec_eq_map_timeChange (a := fun t => kaplanMeierMap (censPair P τ) t) hL'
    (monotone_greenwoodInt hτ).1 (monotone_greenwoodInt hτ).2 hB c

end KaplanMeier

/-! ### Example 3.10.33 under independent censoring, in terms of `F` and `G` -/

section KaplanMeierFG

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {τ : ℝ}

/-- The Greenwood kernel in `F`, `G` form agrees with the general one under `censLaw F G`. -/
theorem greenwoodKernel_censLaw (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ)) (s t : ℝ) :
    kaplanMeierMap (censPair (censLaw F G) τ) s * kaplanMeierMap (censPair (censLaw F G) τ) t *
        greenwoodInt (censLaw F G) τ (min s t) =
      (1 - cdf F (min s τ)) * (1 - cdf F (min t τ)) *
        ∫ u in Iic (min (min s t) τ), (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F := by
  have hτ := censLaw_pos hF hG
  rw [kaplanMeierMap_censPair_censLaw_apply hτ, kaplanMeierMap_censPair_censLaw_apply hτ,
    greenwoodInt_censLaw hτ]

/-- **Example 3.10.33 under independent censoring, the limit process in `F`, `G` form**: for
i.i.d. observations from `censLaw F G` with `F[τ, ∞) > 0` and `G[τ, ∞) > 0`, the limit law `L'` of
`√n(Ŝ_n − (1 − F(· ∧ τ)))` in `ℓ^∞(ℝ)` is tight and the coordinate process under `L'` is a
centered Gaussian process with the Greenwood covariance
`(1 − F(s ∧ τ))(1 − F(t ∧ τ)) ∫_{(−∞, s ∧ t ∧ τ]} dF/((1 − F)(1 − F_−)(1 − G_−))`. -/
theorem weakConv_kaplanMeier_censLaw_gaussianProcess [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (F G : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] {τ : ℝ} (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv (fun _ : ℕ => canonLaw (censLaw F G))
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair (censLaw F G) τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw (censLaw F G))
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - linfOfFun fun t => 1 - cdf F (min t τ))) atTop
        (L.map fun h => prodIntDeriv (-stoppedHazard F τ)
          (-nelsonAalenDeriv true (censPair (censLaw F G) τ).1 (censPair (censLaw F G) τ).2 h)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤
        (L.map fun h => prodIntDeriv (-stoppedHazard F τ)
          (-nelsonAalenDeriv true (censPair (censLaw F G) τ).1 (censPair (censLaw F G) τ).2
            h)) K) ∧
      IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
        (fun s t => (1 - cdf F (min s τ)) * (1 - cdf F (min t τ)) *
          ∫ u in Iic (min (min s t) τ), (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F)
        (L.map fun h => prodIntDeriv (-stoppedHazard F τ)
          (-nelsonAalenDeriv true (censPair (censLaw F G) τ).1 (censPair (censLaw F G) τ).2
            h)) := by
  have hτ := censLaw_pos hF hG
  obtain ⟨L, hL, htight, hconv, hKM, hKMt, hGP⟩ :=
    weakConv_kaplanMeier_censored_gaussianProcess (P := censLaw F G) hτ
  have hker : (fun s t => kaplanMeierMap (censPair (censLaw F G) τ) s *
      kaplanMeierMap (censPair (censLaw F G) τ) t * greenwoodInt (censLaw F G) τ (min s t)) =
      fun s t => (1 - cdf F (min s τ)) * (1 - cdf F (min t τ)) *
        ∫ u in Iic (min (min s t) τ), (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F :=
    funext fun s => funext fun t => greenwoodKernel_censLaw hF hG s t
  rw [hker] at hGP
  rw [kaplanMeierMap_censPair_censLaw hτ, nelsonAalenMap_censPair_censLaw hτ] at hKM
  rw [nelsonAalenMap_censPair_censLaw hτ] at hKMt hGP
  exact ⟨L, hL, htight, hconv, hKM, hKMt, hGP⟩

/-- **Brownian representation in `F`, `G` form**: under the Greenwood kernel of
`weakConv_kaplanMeier_censLaw_gaussianProcess`, the finite-dimensional laws of `L'` are those of
`t ↦ (1 − F(t ∧ τ)) B(C(t))` with
`C(t) = ∫_{(−∞, t ∧ τ]} dF/((1 − F)(1 − F_−)(1 − G_−))`, for every pre-Brownian motion `B`. -/
theorem map_coordVec_eq_brownian_censLaw (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ))
    {L' : Measure (LInf ℝ)}
    (hL' : IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
      (fun s t => (1 - cdf F (min s τ)) * (1 - cdf F (min t τ)) *
        ∫ u in Iic (min (min s t) τ), (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F)
      L')
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B Q) {k : ℕ} (c : Fin k → ℝ) :
    L'.map (coordVec c) =
      Q.map fun ω => (WithLp.toLp 2 fun j => (1 - cdf F (min (c j) τ)) *
        B (∫ u in Iic (min (c j) τ),
          (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F).toNNReal ω :
        EuclideanSpace ℝ (Fin k)) := by
  have hτ := censLaw_pos hF hG
  have hC : (fun t => ∫ u in Iic (min t τ),
      (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F) = greenwoodInt (censLaw F G) τ :=
    funext fun t => (greenwoodInt_censLaw hτ t).symm
  obtain ⟨hmono, hnn⟩ := monotone_greenwoodInt hτ
  rw [← hC] at hmono hnn
  exact map_coordVec_eq_map_timeChange (a := fun t => 1 - cdf F (min t τ))
    (C := fun t => ∫ u in Iic (min t τ),
      (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F) hL' hmono hnn hB c

end KaplanMeierFG

/-! ### Example 3.10.35: the multivariate trimming limit -/

section Trimming

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

variable {μ : Measure E} [IsProbabilityMeasure μ] {α ε : ℝ} {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The influence functions of the trimming map are square integrable (they are bounded). -/
theorem memLp_trimInfl (u : 𝕊) : MemLp (trimInfl μ α V p u) 2 μ := by
  set R := trimRadius α (halfSpaceProb μ)
  have hH := (isClosed_trimHalfSpace (V u : E) (trimLevel R V u)).measurableSet
  have h1 : MemLp (fun _ : E => (1 : ℝ)) 2 μ := memLp_const 1
  have h2 : MemLp (fun _ : E => halfSpaceProb μ (V u, trimLevel R V u)) 2 μ := memLp_const _
  have h := ((h1.indicator hH.nullMeasurableSet).sub h2).neg.const_mul
    (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u))⁻¹
  convert h using 1
  funext x
  simp only [trimInfl, Pi.neg_apply, Pi.sub_apply]
  rw [div_eq_inv_mul]
  rfl

/-- **Example 3.10.35, the limit process of the trimming map** (pp. 542–543): under the
hypotheses of Lemma 3.10.34 (`TrimmingHyp`), there is a tight probability measure `L`, the weak
limit of
`√n(ℙ_n − P)` in `ℓ^∞(S^{d−1} × ℝ)` (indexing the half-spaces `{x : ⟨v, x⟩ ≤ r}`), such
that `√n(R_{ℙ_n} − R_P)` converges weakly in `ℓ^∞(S^{d−1})` to
`L' = L ∘ φ'_P⁻¹`, `L'` is tight, and the coordinate process under `L'` is a centered Gaussian
process with covariance `cov(ψ_u, ψ_w)`, `ψ_u = trimInfl` (closed form `covariance_trimInfl`). -/
theorem weakConv_trimMap_empirical_gaussianProcess [Nontrivial E] (H : TrimmingHyp μ α ε V p) :
    ∃ L : Measure (LInf (𝕊 × ℝ)), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (LInf (𝕊 × ℝ)), IsCompact K ∧
        ENNReal.ofReal (1 - η) ≤ L K) ∧
      WeakConv (fun _ : ℕ => canonLaw μ)
        (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw μ) (fun n ω => Real.sqrt n •
        (trimMap α (halfSpaceCdf (empMeasureOr μ n ω)) - trimMap α (halfSpaceCdf μ))) atTop
        (L.map (trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (LInf 𝕊), IsCompact K ∧
        ENNReal.ofReal (1 - η) ≤ L.map (trimDeriv (trimRadius α (halfSpaceProb μ)) V p) K) ∧
      IsCenteredGaussianProcess (fun u (z : LInf 𝕊) => z u)
        (fun u w => cov[trimInfl μ α V p u, trimInfl μ α V p w; μ])
        (L.map (trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) := by
  obtain ⟨L, -, hL, htight, -, hconv, -, hconv'⟩ := weakConv_trimMap_empirical μ H
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  refine ⟨L, hL, htight, hconv, hconv', isTight_map_of_continuous htight
    (continuous_trimDeriv hm hden), ?_⟩
  exact isCenteredGaussianProcess_coord_of_map_coordVec_eq
    (fun k c => posSemidef_of_covariance memLp_trimInfl c)
    fun k u => map_trimDeriv_coordVec_eq_gaussian H hconv u

end Trimming

end EmpiricalProcess
