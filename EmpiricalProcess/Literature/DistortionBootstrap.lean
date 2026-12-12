/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.WeightedEmpiricalDF
import EmpiricalProcess.Statistics.QuasiHadamardBootstrap
import EmpiricalProcess.Bootstrap.Donsker
import EmpiricalProcess.Donsker.Characterization
import Mathlib.MeasureTheory.Function.Floor

/-!
# Bootstrap of distortion risk measures at the empirical distribution function

E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard
differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16), and *Bootstrapping
Average Value at Risk of single and collective risks*, Risks 6 (2018), 96 (BZ18); van der Vaart
and Wellner (2023), Theorem 3.7.1, p. 494, and Theorem 3.10.11, p. 524. Definitions and
encodings as in `Literature/WeightedEmpiricalDF.lean` (`empiricalCDF`, `weightedIndicator`,
`weightedIndicatorClass`, `weightedEmpProc`, `BoundedMeasurable`, `boundedMeasurableEval`,
`weightedEmbedOf`), `Statistics/DistortionFunctional.lean` (`distortionOfCDF`, `avarDistortion`)
and `Bootstrap/InProbability.lean` (`bootProcLInf`, `bootLawLInf`, `unifLaw`, `dBL`).

## Setting

The data are the coordinates of `(ℝ^ℕ, P^ℕ)` (`canonLaw P`, `canonSample`), `F` is the
distribution function of `P` and `𝔽ₙ` the empirical distribution function of the first `n`
coordinates. Efron's bootstrap (the scheme of BZ16, Theorem 5.2 (a), p. 1195; van der Vaart and
Wellner (2023), §3.7.1, pp. 492–493) draws an index vector `I : Fin n → Fin n` uniformly; the
bootstrap empirical distribution function is `𝔽*ₙ = bootEmpiricalCDF n ω I`, and the conditional
law of a statistic `T(ω, I)` given the data `ω` is `unifLaw fun I => T(ω, I)`. Bootstrap
consistency is consistency in outer probability for the bounded Lipschitz distance (BZ16,
Definitions 2.2–2.3, pp. 1185–1186, and (22), p. 1191; van der Vaart and Wellner, Theorem
3.10.11): `P*(d_BL(law*, limit) > ε) → 0`, where `canonLaw P {ω | …}` is an outer measure (the
set need not be measurable).

## Relation to BZ16

BZ16, Corollary 4.2 (pp. 1190–1191), has two bootstrap assertions: (ii) under the almost sure
hypothesis (f), (21), and (iii) under the in-outer-probability hypothesis (f′), (22); both
conclude in probability. Their Theorem 5.2 (a) (p. 1195) supplies "(condition (a) and) the
second part of condition (f)", i.e. the almost sure form (21), and BZ16 remark (p. 1189) that it
is unclear whether (f) implies (f′) (it does under the joint measurability in (f), finite nets
carrying the limit and Borel-measurable sections: `tendsto_measure_dBL_of_ae_tendsto` in
`Statistics/QuasiHadamardBootstrapAE.lean`); their §5.3 item 1) (pp. 1200–1201) thus goes
through Corollary 4.2 (ii). Here the in-outer-probability form (f′) is derived from van der Vaart
and Wellner (2023), Theorem 3.7.1, in the library's form
(`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker`), and the bootstrap delta
method is applied in the form of Corollary 4.2 (iii)
(`QuasiHadamardDiff.conditionalDeltaMethod_of_continuous`).

## Main declarations

**1. The weighted bootstrap process.** `bootEmpiricalCDF`, `weightedBootProc φ n ω I`
`= φ √n (𝔽*ₙ − 𝔽ₙ) ∈ B_m(ℝ)`, with `coe_weightedBootProc` (it is the reindexed Efron bootstrap
process `bootProcLInf` of the class `weightedIndicatorClass φ`) and
`weightedEmbedOf_weightedBootProc` (`√n (𝔽*ₙ − 𝔽ₙ) = Ẑₙ/φ`). Helpers:
`measurable_of_continuousWithinAt_Ioi` (a right-continuous `φ` is measurable) and
`memLp_id_of_weightedIndicator_le` (`φ > 0`, `∫ 1/φ < ∞` and an `L₂(P)` envelope of the
weighted class force `∫ x² dP < ∞`, since `|x| ≤ (∫ 1/φ) G(x)`).

**2. Bootstrap weighted Donsker theorem.** `exists_weakConv_weightedEmpProc_and_bootstrap`: if
`weightedIndicatorClass φ` is `P`-Donsker, `φ` is right-continuous, and the class has an envelope
`G ∈ L₂(P)`, there is a tight Borel probability law `L` on `B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L` and
`P*(d_BL(law_I φ √n (𝔽*ₙ − 𝔽ₙ), L) > ε) → 0`. Route: the Donsker property gives the `L₂(P)`
form (`IsDonsker.isDonskerL2`), the class is pointwise measurable (rational `t`,
right-continuity), so the library's Theorem 3.7.1 applies in `ℓ^∞(weightedIndicatorClass φ)`;
the reindexing `z ↦ (t ↦ z(f_t))` is `1`-Lipschitz (`lipschitzWith_lInfPrecomp`), weak limits
are unique (`WeakConv.unique`), and `d_BL` on the subspace `B_m(ℝ)` is dominated by `d_BL` in
`ℓ^∞(ℝ)` (`dBL_le_dBL_map_subtypeVal`).

**3. Bootstrap delta method at `𝔽ₙ`.** `QuasiHadamardDiff.empiricalCDF_bootstrap`: any
functional `ρ` on `ℝ → ℝ` that is quasi-Hadamard differentiable at `F` along `h ↦ h/φ`,
tangentially to all of `B_m(ℝ)`, on a domain containing every empirical distribution function,
satisfies `√n (ρ(𝔽ₙ) − ρ(F)) ⇝ L ∘ ρ̇⁻¹` and the Efron bootstrap of `ρ(𝔽ₙ)` is consistent for
the same limit (BZ16, Corollary 4.2 (i) and (iii), pp. 1190–1191, with (f′) supplied by item 2).

**4. Distortion risk measures.**
* `distortionOfCDF_empiricalCDF_bootstrap`: Lipschitz `g` with derivative `d(x)` at `F(x)` for
  a.e. `x` (derivative `h ↦ ∫ d h/φ`, `quasiHadamardDiff_distortionFunctional_eval`).
* `distortionOfCDF_empiricalCDF_concave_bootstrap`: concave nondecreasing `g` on `[0, 1]`,
  possibly with unbounded derivative at `0` (Krätschmer, Schied and Zähle (2015), Theorem 2.7,
  p. 29; BZ16, Example 4.6, p. 1193, and §5.3 item 1), pp. 1200–1201, there in the almost sure
  route).
* `avar_empiricalCDF_bootstrap`: AVaR at level `p` when `{F = p}` is Lebesgue-null. BZ18, (1),
  p. 1, use the upper-tail distortion `g_α(t) = max(t − α, 0)/(1 − α)`, whereas
  `avarDistortion p` is the lower-tail form `min(t/p, 1)`; `AVaR_p(F_X)` here is BZ18's
  `R_{1−p}(F_{−X})`. BZ18's hypothesis (Theorem 1, p. 3) that `F` takes the value `α` only once
  then reads `F(x−) = p` for at most one `x`, which for nondecreasing `F` is equivalent to
  `Leb{F = p} = 0` (reading "only once" as "at most once"); the Lebesgue-null condition also
  covers an `F` that jumps over `p`. BZ18 state the almost sure bootstrap; here it is in outer
  probability.
* Normal limits: `distortionOfCDF_empiricalCDF_bootstrap_gaussian`,
  `avar_empiricalCDF_bootstrap_gaussian`: the conditional law converges to
  `N(0, Var_P ψ)`, `ψ(y) = ∫ g′(F(x)) (1_{y ≤ x} − 1_{0 ≤ x}) dx`, the limit of
  `distortionOfCDF_empiricalCDF_weakConv_gaussian` (the two limits are identified by
  `WeakConv.unique`); the moment conditions `∫ |y| dP < ∞`, `ψ ∈ L₂(P)` of that theorem are
  derived from the weight hypotheses (`memLp_id_of_weightedIndicator_le`).
* Non-vacuity, every hypothesis verified: `avar_empiricalCDF_bootstrap_unitUniform`,
  `avar_empiricalCDF_bootstrap_gaussian_unitUniform` (uniform law on `[0, 1]`,
  `φ(t) = (1 + |t|)²`, `p = 1/2`) and `concave_empiricalCDF_bootstrap_negExpLaw` (the law of
  `−E`, `E` standard exponential, `g(u) = u^{3/4}`, `φ(t) = e^{|t|/3}`).

## Conventions and deviations

* Weights: BZ16 (p. 1189; Theorem 5.2) take `φ ≥ 1` continuous, nonincreasing on `(−∞, 0]`,
  nondecreasing on `[0, ∞)`, with `∫ φ² dF < ∞`; BZ18 (Theorem 1) take `φ ≥ 1` continuous with
  `∫ φ² dF < ∞` and `∫ 1/φ < ∞`, without the monotone shape. Here: `φ > 0` right-continuous (hence
  measurable, `measurable_of_continuousWithinAt_Ioi`), an envelope `G` of the weighted class with
  `G ∈ L₂(P)` (measurable in the distortion results, for the uniform-entropy Donsker theorem
  `isDonsker_weightedIndicatorClass`), and `∫ 1/φ < ∞` where the derivative needs it.
  `φ ≥ 0` and the monotone shape are used only to take `G = φ` (`abs_weightedIndicator_le`), as
  in the witnesses; `φ ≥ 1` is not used. In `exists_weakConv_weightedEmpProc_and_bootstrap` `φ`
  may take any sign; the Donsker property is assumed there instead. Right-continuity serves the
  pointwise measurability required by the library's bootstrap theorem (BZ16, proof of
  Theorem 5.2, pp. 1195–1196, verify the measurability condition of van der Vaart and Wellner
  (1996), Theorem 3.6.13, likewise by rational approximation from the right). The `L₂(P)`
  envelope is the library's form of the moment condition (see `Bootstrap/Donsker.lean`).
* Tangent space: `B_m(ℝ)` (bounded measurable, sup norm after weighting) instead of BZ16's
  separable `C_{φ,F} ⊂ D_φ` (p. 1190; Example 4.3, p. 1192); the derivative is continuous and
  linear on all of `B_m(ℝ)`, so BZ16's extension condition (d) is not needed, and the
  separability of the limit is supplied by the tightness of `L` (from the Donsker property).
  BZ16's measurability conditions (b), (e) and the measurability part of (f′) are not needed
  (outer probabilities are used throughout). Limits are Hoffmann-Jørgensen limits in `B_m(ℝ)`
  with its Borel σ-field, not BZ16's convergence for the open-ball σ-field.
* Efron's bootstrap is modelled by uniform index vectors (`nⁿ` of them), equivalent to BZ16's
  multinomial weights (25) with Theorem 5.2 (a); the conditional laws are exact finite mixtures.
* The differentiability conditions on `g` are those of `Literature/WeightedEmpiricalDF.lean`: the
  Lipschitz results ask for `g′(F(x))` for a.e. `x`, including where `F(x) ∈ {0, 1}`; the concave
  results ask `F > 0` a.e.

## Not formalized here

* BZ16, Corollary 4.2 (ii) at `𝔽ₙ` (the almost sure hypothesis (f), non-uniform
  differentiability) is `QuasiHadamardDiff.empiricalCDF_bootstrap_of_ae` in
  `Literature/DistortionBootstrapExchangeable.lean`, which verifies the measurability hypothesis
  of `QuasiHadamardDiff.conditionalDeltaMethod_unifLaw_ae` on the right-continuous members of
  `B_m(ℝ)`.
* Bayesian and other exchangeable bootstrap weights (BZ16, Theorem 5.2 (b); BZ18, S2) at `𝔽ₙ` in
  `B_m(ℝ)` are in `Literature/DistortionBootstrapExchangeable.lean`. Not formalized: dependent
  data at the process level (BZ16, Theorem 5.4; BZ18, Theorem A5; the functional delta method
  and the block-bootstrap delta method given the process-level results are in
  `Literature/DistortionDependent.lean`); U- and V-statistics (BZ16, §5.3, item 2); collective
  risks (BZ18, Theorem 2).
* The identification of `L` with the law of the weighted `F`-Brownian bridge (BZ16, Theorem 5.2,
  asserts `B = B_F`) is in `Literature/WeightedBrownianBridge.lean`, where the bootstrap limits
  are restated as images of that law; the linear images are identified as normal laws, with
  BZ18's variance `σ_F²`, in `Literature/DistortionAsymptoticVariance.lean`.
* Nonlinear derivatives. For AVaR with `F` flat at level `p` the derivative (`avarDeriv`) is not
  linear and the bootstrap theorem of BZ16 does not apply (their step (39) is stated on p. 1204,
  and linearity is invoked on p. 1205). By Fang and Santos (2019), Theorem 3.1, consistency of
  the standard bootstrap forces linearity of the derivative on the support of the limit: the
  necessity of (S.31) is `HadamardDirDiff.map_translate_eq_of_standardBootstrap` in
  `Literature/FangSantosBootstrap.lean`, and the Gaussian step is
  `isLinearOn_of_map_translate_eq` in `Literature/FangSantosCameronMartin.lean`. Their
  application to AVaR is not formalized: it needs the limit law `L` identified as a Gaussian law
  on a separable weighted space, together with its support, and the quasi-Hadamard setting of
  BZ16 recast as Hadamard directional differentiability.
* Positivity of the limiting variance in general; in the uniform witness it is `5/48`
  (`variance_iicKernelIntegral_avar_unitUniform`, `distortionAsymVar_avar_unitUniform`,
  `Literature/DistortionAsymptoticVariance.lean`).

See also `Literature/DistortionBootstrapAS.lean` for the almost sure conclusion (5) of BZ18,
Theorem 1 (`avar_empiricalCDF_bootstrap_ae`), under uniform quasi-Hadamard differentiability
(BZ18, Appendix B.1: Definition A1, pp. 20–21, and Theorem A4, pp. 22–23), with the abstract
theory in `Statistics/QuasiHadamardUniform.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ### The Efron bootstrap of the weighted empirical process -/

section BootstrapProcess

/-- The Efron resample `(ω_{I 0}, …, ω_{I (n−1)})` of the first `n` coordinates of `ω`, for an
index vector `I : Fin n → Fin n`, padded with `0` to a sequence (the library's encoding, so that
`empiricalCDF` applies). -/
noncomputable def bootSample (n : ℕ) (ω : ℕ → ℝ) (I : Fin n → Fin n) (k : ℕ) : ℝ :=
  if h : k < n then ω (I ⟨k, h⟩) else 0

/-- **The Efron bootstrap empirical distribution function**
`𝔽*ₙ(t) = n⁻¹ #{j < n : ω_{I j} ≤ t}` of the resample with index vector `I`
(`bootEmpiricalCDF_apply`). -/
noncomputable def bootEmpiricalCDF (n : ℕ) (ω : ℕ → ℝ) (I : Fin n → Fin n) : ℝ → ℝ :=
  empiricalCDF n (bootSample n ω I)

theorem bootEmpiricalCDF_apply (n : ℕ) (ω : ℕ → ℝ) (I : Fin n → Fin n) (t : ℝ) :
    bootEmpiricalCDF n ω I t =
      (n : ℝ)⁻¹ * ∑ j : Fin n, (Iic t).indicator (fun _ => (1 : ℝ)) (ω (I j)) := by
  simp [bootEmpiricalCDF, empiricalCDF, bootSample]

/-- The weighted bootstrap process `t ↦ φ(t) √n (𝔽*ₙ(t) − 𝔽ₙ(t))` as a function. -/
noncomputable def weightedBootProcFun (φ : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) (I : Fin n → Fin n)
    (t : ℝ) : ℝ :=
  φ t * (Real.sqrt n * (bootEmpiricalCDF n ω I t - empiricalCDF n ω t))

open Classical in
/-- **The weighted bootstrap process** `Ẑₙ = φ √n (𝔽*ₙ − 𝔽ₙ)` as an element of `B_m(ℝ)` (when it
is bounded and measurable, which holds for measurable `φ` given an envelope of the weighted class,
`coe_weightedBootProc`; `0` otherwise, the library's encoding as for `weightedEmpProc`). -/
noncomputable def weightedBootProc (φ : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) (I : Fin n → Fin n) :
    BoundedMeasurable ℝ :=
  if h : Measurable (⇑(linfOfFun (weightedBootProcFun φ n ω I)) : ℝ → ℝ) then ⟨_, h⟩ else 0

/-- The Efron bootstrap process at `f_t` is `φ(t) √n (𝔽*ₙ(t) − 𝔽ₙ(t))`. -/
theorem bootProcLInf_weightedIndicatorFn {φ G : ℝ → ℝ}
    (hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → ℝ)
    (I : Fin n → Fin n) (t : ℝ) :
    bootProcLInf hG (fun i : Fin n => canonSample i ω) I (weightedIndicatorFn φ t) =
      weightedBootProcFun φ n ω I t := by
  rw [bootProcLInf_apply]
  simp only [weightedIndicatorFn, weightedIndicator, canonSample, weightedBootProcFun,
    bootEmpiricalCDF_apply, empiricalCDF]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set c := (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t
  set a : ℕ → ℝ := fun i => (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) with ha
  have e1 : ∀ x : ℝ, φ t * ((Iic t).indicator (fun _ => (1 : ℝ)) x - c) =
      φ t * (Iic t).indicator (fun _ => (1 : ℝ)) x - φ t * c := fun x => by ring
  simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt n := ⟨_, rfl⟩
  rw [← hr] at hs hsq ⊢
  rw [← hsq]
  field_simp
  ring

variable {φ G : ℝ → ℝ}

/-- For measurable `φ` and an envelope `G` of the weighted class, `Ẑₙ` is the reindexed Efron
bootstrap process `bootProcLInf`. -/
theorem coe_weightedBootProc (hφ : Measurable φ)
    (hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → ℝ)
    (I : Fin n → Fin n) :
    (weightedBootProc φ n ω I : LInf ℝ) =
      lInfPrecomp (weightedIndicatorFn φ)
        (bootProcLInf hG (fun i : Fin n => canonSample i ω) I) := by
  set z := lInfPrecomp (weightedIndicatorFn φ)
    (bootProcLInf hG (fun i : Fin n => canonSample i ω) I)
  have hz : ∀ t, linfOfFun (weightedBootProcFun φ n ω I) t = z t := fun t => by
    rw [linfOfFun_apply (M := ‖z‖) (fun s => ?_) t, lInfPrecomp_apply,
      bootProcLInf_weightedIndicatorFn]
    rw [← bootProcLInf_weightedIndicatorFn hG n ω I s]
    exact abs_apply_le_norm z s
  have hm : Measurable (⇑(linfOfFun (weightedBootProcFun φ n ω I)) : ℝ → ℝ) := by
    have e : (⇑(linfOfFun (weightedBootProcFun φ n ω I)) : ℝ → ℝ) =
        weightedBootProcFun φ n ω I := by
      funext t
      rw [hz, lInfPrecomp_apply, bootProcLInf_weightedIndicatorFn]
    rw [e]
    exact hφ.mul (measurable_const.mul ((measurable_empiricalCDF n _).sub
      (measurable_empiricalCDF n ω)))
  unfold weightedBootProc
  simp only [hm, ↓reduceDIte]
  ext t
  exact hz t

/-- `√n (𝔽*ₙ − 𝔽ₙ) = w Ẑₙ` with `w = 1/φ`, for a measurable weight without zeros. -/
theorem weightedEmbedOf_weightedBootProc (hφ : Measurable φ) (hφ0 : ∀ t, φ t ≠ 0)
    (hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → ℝ)
    (I : Fin n → Fin n) :
    weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ) (weightedBootProc φ n ω I) =
      Real.sqrt n • (bootEmpiricalCDF n ω I - empiricalCDF n ω) := by
  funext t
  rw [weightedEmbedOf_apply, boundedMeasurableEval_apply, coe_weightedBootProc hφ hG,
    lInfPrecomp_apply, bootProcLInf_weightedIndicatorFn, weightedBootProcFun, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hφ0 t), one_mul]

end BootstrapProcess

/-! ### Two consequences of the hypotheses -/

section Helpers

/-- **A right-continuous function `ℝ → ℝ` is measurable**: it is the pointwise limit of the
step functions `t ↦ f((⌊m t⌋ + 1)/m)`, `m = n + 1` (measurable through `⌊·⌋ : ℝ → ℤ`), whose
arguments decrease to `t` strictly from the right. -/
theorem measurable_of_continuousWithinAt_Ioi {f : ℝ → ℝ}
    (hf : ∀ t, ContinuousWithinAt f (Ioi t) t) : Measurable f := by
  have hm : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hu : ∀ n : ℕ, Measurable fun t : ℝ =>
      f (((⌊((n : ℝ) + 1) * t⌋ : ℝ) + 1) / ((n : ℝ) + 1)) := fun n => by
    have e : (fun t : ℝ => f (((⌊((n : ℝ) + 1) * t⌋ : ℝ) + 1) / ((n : ℝ) + 1))) =
        (fun k : ℤ => f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ∘
          fun t : ℝ => ⌊((n : ℝ) + 1) * t⌋ := rfl
    rw [e]
    exact (measurable_of_countable _).comp
      ((Int.measurable_floor (R := ℝ)).comp (measurable_const.mul measurable_id))
  refine measurable_of_tendsto_metrizable hu (tendsto_pi_nhds.2 fun t => ?_)
  have hlt : ∀ n : ℕ, t < ((⌊((n : ℝ) + 1) * t⌋ : ℝ) + 1) / ((n : ℝ) + 1) := fun n => by
    rw [lt_div_iff₀ (hm n), mul_comm]
    exact Int.lt_floor_add_one _
  have hle : ∀ n : ℕ, ((⌊((n : ℝ) + 1) * t⌋ : ℝ) + 1) / ((n : ℝ) + 1) ≤
      t + 1 / ((n : ℝ) + 1) := fun n => by
    have h1 := Int.floor_le (((n : ℝ) + 1) * t)
    have h2 : t + 1 / ((n : ℝ) + 1) = (((n : ℝ) + 1) * t + 1) / ((n : ℝ) + 1) := by
      field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith) (hm n).le
  refine (hf t).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlt⟩)
  have h0 : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => (hlt n).le) hle

/-- **The envelope of the weighted class bounds `|x|`**: for `φ > 0` with `∫ 1/φ < ∞` and an
envelope `G` of `weightedIndicatorClass φ`, `|x| ≤ (∫ 1/φ) G(x)`. Indeed `|f_t(x)| = φ(t)` for
`t` between `0` (included) and `x` (excluded), so `φ(t) ≤ G(x)` there, and
`|x| = ∫_{[0, x)} 1 ≤ G(x) ∫ 1/φ`. -/
theorem abs_le_integral_inv_mul_of_weightedIndicator_le {φ G : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hw : Integrable fun t => (φ t)⁻¹) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) (x : ℝ) :
    |x| ≤ (∫ t, (φ t)⁻¹) * G x := by
  have hGx : 0 ≤ G x := (abs_nonneg _).trans (hG 0 x)
  have hint : Integrable fun t => G x * (φ t)⁻¹ := hw.const_mul _
  have hS : ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Ico a b, φ t ≤ G x) →
      b - a ≤ (∫ t, (φ t)⁻¹) * G x := by
    intro a b hab h
    calc b - a = ∫ _ in Ico a b, (1 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hab]
      _ ≤ ∫ t in Ico a b, G x * (φ t)⁻¹ :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
            measurableSet_Ico fun t ht => by
              rw [le_mul_inv_iff₀ (hφ0 t), one_mul]; exact h t ht
      _ ≤ ∫ t, G x * (φ t)⁻¹ := setIntegral_le_integral hint
          (Eventually.of_forall fun t => mul_nonneg hGx (inv_nonneg.2 (hφ0 t).le))
      _ = _ := by rw [integral_const_mul, mul_comm]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    simpa using hS hx fun t ht => by
      have := hG t x
      simp only [weightedIndicator, indicator, mem_Iic, mem_Ici, not_le.2 ht.2, ht.1,
        ite_true, ite_false, zero_sub, mul_neg, mul_one, abs_neg, abs_of_pos (hφ0 t)] at this
      exact this
  · rw [abs_of_nonpos hx]
    simpa using hS hx fun t ht => by
      have := hG t x
      simp only [weightedIndicator, indicator, mem_Iic, mem_Ici, ht.1, not_le.2 ht.2,
        ite_true, ite_false, sub_zero, mul_one, abs_of_pos (hφ0 t)] at this
      exact this

/-- Under the hypotheses of `abs_le_integral_inv_mul_of_weightedIndicator_le` and `G ∈ L₂(P)`,
the law `P` has a finite second moment. -/
theorem memLp_id_of_weightedIndicator_le (P : Measure ℝ) {φ G : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hw : Integrable fun t => (φ t)⁻¹) (hG2 : MemLp G 2 P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) : MemLp id 2 P := by
  have hc : 0 ≤ ∫ t, (φ t)⁻¹ := integral_nonneg fun t => inv_nonneg.2 (hφ0 t).le
  refine (hG2.const_mul (∫ t, (φ t)⁻¹)).of_le measurable_id.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_mul, abs_of_nonneg hc]
  exact (abs_le_integral_inv_mul_of_weightedIndicator_le hφ0 hw hG x).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hc)

end Helpers

/-! ### Bootstrap consistency for the weighted empirical process -/

section WeightedBootstrap

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Weighted Donsker theorem and Efron bootstrap consistency in `B_m(ℝ)`**: condition (a) and
the in-outer-probability form (f′), (22), p. 1191, of Beutner and Zähle (2016), Corollary 4.2,
for `𝔽ₙ`. BZ16, Theorem 5.2 (a), p. 1195, instead supply the almost sure form (f), (21), and note
(p. 1189) that it is unclear whether (f) implies (f′) (for the measurability under which it does,
see `tendsto_measure_dBL_of_ae_tendsto`); here (f′) is derived from van der Vaart
and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, first clause, in the library's form
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker`. If
`weightedIndicatorClass φ` is `P`-Donsker, `φ` is right-continuous, and the class
has an envelope `G ∈ L₂(P)`, then for a tight Borel probability law `L` on `B_m(ℝ)`:
`Zₙ = φ √n (𝔽ₙ − F) ⇝ L`, and the conditional law of `Ẑₙ = φ √n (𝔽*ₙ − 𝔽ₙ)` given the data
converges to `L` in outer probability for `d_BL` on `B_m(ℝ)`.

Generality: `φ` may take any sign and need not be continuous or monotone; BZ16 assume `φ ≥ 1`
continuous with the monotone shape and `∫ φ² dF < ∞`. For `φ ≥ 0` the Donsker property follows
from the other hypotheses when `G` is measurable (`isDonsker_weightedIndicatorClass`); this is
how the distortion results below use it. Right-continuity is used only for the pointwise
measurability needed by the library's bootstrap theorem (and gives measurability of `φ`,
`measurable_of_continuousWithinAt_Ioi`), and `G ∈ L₂(P)` is that theorem's moment condition. -/
theorem exists_weakConv_weightedEmpProc_and_bootstrap {φ : ℝ → ℝ}
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    {G : ℝ → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n => weightedBootProc φ n ω I) L}) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  set 𝓕 := weightedIndicatorClass φ with h𝓕
  have hG' : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z := by rintro _ ⟨t, rfl⟩ z; exact hG t z
  have hFm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨t, rfl⟩; exact measurable_weightedIndicator φ t
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hG2.of_le (hFm f hf).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG' f hf z).trans (le_abs_self _))
  have hGi : Integrable G P := hG2.integrable one_le_two
  have hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ ∫ x, G x ∂P := fun f hf => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hG' f hf z)
  obtain ⟨-, hnet, haec⟩ := hDon.isDonskerL2 hFm hf2 hM
  have hpm : IsPointwiseMeasurable 𝓕 := by
    have := isPointwiseMeasurable_weightedIndicator_image hφr (S := univ) fun t _ =>
      ⟨t + 1, by linarith, subset_univ _⟩
    rwa [image_univ] at this
  have : Nonempty 𝓕 := ⟨weightedIndicatorFn φ 0⟩
  have hmap := map_canonSample P 0
  obtain ⟨ν, hν, hwν, hboot⟩ := exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker
    (μ := canonLaw P) (X := canonSample) measurable_canonSample (iIndepFun_canonSample P)
    (identDistrib_canonSample P) hpm (G := G) (by rw [hmap]; exact hG2) hG'
    (fun ε hε => by rw [hmap]; exact hnet ε hε)
    (fun x hx η hη => by rw [hmap]; exact haec x hx η hη)
  have : IsProbabilityMeasure ν := hν
  obtain ⟨L, hL, hcpt, hconv⟩ := exists_weakConv_weightedEmpProc P hφ hDon
  obtain ⟨hB, -⟩ := hDon
  set Ψ : LInf 𝓕 → LInf ℝ := lInfPrecomp (weightedIndicatorFn φ) with hΨdef
  have hΨ : LipschitzWith 1 Ψ := lipschitzWith_lInfPrecomp _
  have h1 : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => (weightedEmpProc P φ n ω : LInf ℝ)) atTop (ν.map Ψ) := by
    refine (hwν.map hΨ.continuous).congr_of_eventually_eq (Eventually.of_forall fun n ω => ?_)
    rw [coe_weightedEmpProc P hφ hB]
    congr 1
    ext f
    simp [hmap]
  have h2 : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => (weightedEmpProc P φ n ω : LInf ℝ)) atTop (L.map Subtype.val) :=
    hconv.map continuous_subtype_val
  have hLν : L.map Subtype.val = ν.map Ψ := h2.unique h1
  refine ⟨L, hL, hcpt, hconv, fun ε hε => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hboot ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans_le ?_
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  have := isProbabilityMeasure_unifLaw (fun I : Fin n → Fin n => weightedBootProc φ n ω I)
  calc dBL (unifLaw fun I : Fin n → Fin n => weightedBootProc φ n ω I) L
      ≤ dBL ((unifLaw fun I : Fin n → Fin n => weightedBootProc φ n ω I).map Subtype.val)
          (L.map Subtype.val) := dBL_le_dBL_map_subtypeVal _ _
    _ = dBL ((bootLawLInf hG' (fun i : Fin n => canonSample i ω)).map Ψ) (ν.map Ψ) := by
        rw [hLν, map_unifLaw _ measurable_subtype_coe, bootLawLInf,
          map_unifLaw _ hΨ.continuous.measurable]
        congr 2
        funext I
        exact coe_weightedBootProc hφ hG' n ω I
    _ ≤ max ((1 : ℝ≥0) : ℝ) 1 * dBL (bootLawLInf hG' (fun i : Fin n => canonSample i ω)) ν :=
        dBL_map_le_of_lipschitzWith hΨ hΨ.continuous.measurable
    _ = _ := by simp

end WeightedBootstrap

/-! ### The bootstrap delta method at the empirical distribution function -/

section BootstrapDeltaMethod

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Bootstrap consistency for quasi-Hadamard differentiable functionals of the empirical
distribution function** (Beutner and Zähle (2016), Corollary 4.2 (i) and (iii), pp. 1190–1191,
with (a) and the in-outer-probability hypothesis (f′) supplied by
`exists_weakConv_weightedEmpProc_and_bootstrap`, not by BZ16's Theorem 5.2 (a), which gives the
almost sure form (f); the analogue of van der Vaart and Wellner (2023), Theorem 3.10.11, p. 524,
for quasi-Hadamard derivatives). Let `φ` be a right-continuous weight without zeros such that
`weightedIndicatorClass φ` is
`P`-Donsker with an envelope `G ∈ L₂(P)`, and let `ρ : (ℝ → ℝ) → ℝ` be quasi-Hadamard
differentiable (`QuasiHadamardDiff`, two-sided, linear derivative) at `F` along
`h ↦ h/φ` from `B_m(ℝ)` (`weightedEmbedOf`), tangentially to all of `B_m(ℝ)`, with derivative
`ρ̇` and a domain `V_ρ` containing every empirical distribution function. Then, for a tight
Borel probability law `L` on `B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L`:
`√n (ρ(𝔽ₙ) − ρ(F)) ⇝ L ∘ ρ̇⁻¹`, and the Efron bootstrap is consistent for the same limit,
`P*(d_BL(law_I √n (ρ(𝔽*ₙ) − ρ(𝔽ₙ)), L ∘ ρ̇⁻¹) > ε) → 0` for every `ε > 0`.

The derivative is continuous on `B_m(ℝ)` (part of `QuasiHadamardDiff` on the tangent set
`univ`), which replaces BZ16's condition (d); the separability of the limit is supplied by the
tightness of `L` (from the Donsker property). BZ16's measurability conditions (b), (e) and the
measurability part of (f′) are not needed. -/
theorem QuasiHadamardDiff.empiricalCDF_bootstrap {φ : ℝ → ℝ} (hφ0 : ∀ t, φ t ≠ 0)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t)
    (hDon : IsDonsker P (weightedIndicatorClass φ)) {G : ℝ → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)}
    {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : QuasiHadamardDiff ρ Vρ (cdf P)
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hV : ∀ n ω, empiricalCDF n ω ∈ Vρ) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n * (ρ (empiricalCDF n ω) - ρ (cdf P))) atTop (L.map ρ') ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n =>
          Real.sqrt n * (ρ (bootEmpiricalCDF n ω I) - ρ (empiricalCDF n ω))) (L.map ρ')})
        atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨L, hL, hcpt, hconv, hboot⟩ :=
    exists_weakConv_weightedEmpProc_and_bootstrap P hφr hDon hG2 hG
  obtain ⟨hB, -⟩ := hDon
  have hG' : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨t, rfl⟩ z; exact hG t z
  have hcont : Continuous ρ' := continuousOn_univ.1 hρ.continuousOn
  have hcpt' : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ C ⊆ univ ∧ L Cᶜ ≤ ENNReal.ofReal η :=
    fun η hη => let ⟨C, hC, hLC⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hLC⟩
  have hZn : ∀ᶠ n in atTop, ∀ ω, weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
      (weightedEmpProc P φ n ω) = Real.sqrt n • (empiricalCDF n ω - cdf P) :=
    Eventually.of_forall fun n ω => weightedEmbedOf_weightedEmpProc P hφ hφ0 hB n ω
  have : ∀ n, Nonempty (Fin n → Fin n) := fun n => ⟨id⟩
  have key := hρ.conditionalDeltaMethod_of_continuous hcont (fun _ _ _ _ => trivial)
    tendsto_sqrt_natCast_atTop_atTop (Ω := fun _ => ℕ → ℝ) (μ := fun _ => canonLaw P)
    (W := fun n => Fin n → Fin n) (Pn := fun n ω => empiricalCDF n ω)
    (Ph := fun n ω I => bootEmpiricalCDF n ω I) (Eventually.of_forall fun n ω => hV n ω)
    (Eventually.of_forall fun n ω I => hV n _) (Zn := weightedEmpProc P φ)
    (Zh := fun n ω I => weightedBootProc φ n ω I) hZn
    (Eventually.of_forall fun n ω I => weightedEmbedOf_weightedBootProc hφ hφ0 hG' n ω I)
    hconv hcpt' hboot
  have hdm := (hρ.quasiHadamardDirDiff.deltaMethod_sub (fun x _ => hcont.continuousAt)
    tendsto_sqrt_natCast_atTop_atTop (T := fun n ω => empiricalCDF n ω)
    (Eventually.of_forall fun n ω => hV n ω) hZn hconv hcpt').2
  exact ⟨L, hL, hcpt, hconv, hdm, key⟩

end BootstrapDeltaMethod

/-! ### Distortion risk measures -/

section Distortion

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Bootstrap consistency for Lipschitz distortion risk measures at the empirical distribution
function**: the in-outer-probability route (Corollary 4.2 (iii)) for the plug-in setting of
Beutner and Zähle (2016), §5.3 item 1), pp. 1200–1201, which goes through Corollary 4.2 (ii) with
the almost sure Theorem 5.2 (a), for continuous concave `g`; here for Lipschitz `g` with a linear
derivative. Let `φ > 0` be right-continuous with `∫ 1/φ dx < ∞`, and `G` a
measurable envelope of `weightedIndicatorClass φ` with `G ∈ L₂(P)`; let `g` be `K`-Lipschitz
with `g ∘ F − 1_{[0,∞)}` integrable and `g′(F(x)) = d(x)` for a.e. `x`. Then for a tight law
`L` on `B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L` and `ρ̇(h) = ∫ d(x) h(x)/φ(x) dx`:
`√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ L ∘ ρ̇⁻¹` and
`P*(d_BL(law_I √n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ)), L ∘ ρ̇⁻¹) > ε) → 0` (`ρ_g = distortionOfCDF g`).
The Donsker property is derived (`isDonsker_weightedIndicatorClass`). The derivative is asked
at `F(x)` for a.e. `x`, also where `F(x) ∈ {0, 1}` (see
`quasiHadamardDiff_distortionFunctional_eval`). For a nonlinear directional derivative the
conclusion fails in general; see the module docstring. -/
theorem distortionOfCDF_empiricalCDF_bootstrap {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasDerivAt g (d x) (cdf P x)) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
          (distortionOfCDF g (bootEmpiricalCDF n ω I) - distortionOfCDF g (empiricalCDF n ω)))
          (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) :=
  QuasiHadamardDiff.empiricalCDF_bootstrap P (fun t => (hφ0 t).ne') hφr
    (isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG) hG2 hG
    (quasiHadamardDiff_distortionFunctional_eval (isBoundedEval_boundedMeasurableEval volume) hg
      hw (monotone_cdf P).measurable.aestronglyMeasurable hF hd univ univ)
    fun _ _ => mem_univ _

/-- **Bootstrap consistency for concave distortion risk measures at the empirical distribution
function** (the setting of Beutner and Zähle (2016), §5.3 item 1), pp. 1200–1201, with
Example 4.3 and Examples 4.5–4.6, pp. 1192–1193; BZ16 go through Corollary 4.2 (ii) with the
almost sure Theorem 5.2 (a), here through Corollary 4.2 (iii) with (f′) from
`exists_weakConv_weightedEmpProc_and_bootstrap`; the derivative is that of Krätschmer, Schied and
Zähle (2015), Theorem 2.7, p. 29). As
`distortionOfCDF_empiricalCDF_bootstrap`, for `g` concave and nondecreasing on `[0, 1]`, possibly
with unbounded derivative at `0`: `γ ∈ (0, 1)`, `∫ (1/φ) (g(γF) − g(0))/(γF) dx < ∞` (BZ16,
(24), p. 1193, for `g(0) = 0`; `distortionSlope`), `g` differentiable within `[0, 1]` at `F(x)`
with derivative `d(x)` for a.e. `x`, and `g ∘ F − 1_{[0,∞)}` integrable. Deviation, as in
`distortionOfCDF_empiricalCDF_concave_deltaMethod`: `F > 0` a.e. is assumed (BZ16, Example 4.6,
ask `0 < F < 1`). -/
theorem distortionOfCDF_empiricalCDF_concave_bootstrap {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hFpos : ∀ᵐ x, cdf P x ≠ 0)
    (hint : Integrable fun x => |(φ x)⁻¹| * distortionSlope g γ (cdf P x)) {d : ℝ → ℝ}
    (hd : ∀ᵐ x, HasDerivWithinAt g (d x) (Icc 0 1) (cdf P x))
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
          (distortionOfCDF g (bootEmpiricalCDF n ω I) - distortionOfCDF g (empiricalCDF n ω)))
          (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) :=
  QuasiHadamardDiff.empiricalCDF_bootstrap P (fun t => (hφ0 t).ne') hφr
    (isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG) hG2 hG
    (quasiHadamardDiff_distortionFunctional_concave_eval
      (b := (Ici (0 : ℝ)).indicator fun _ => 1)
      (isBoundedEval_boundedMeasurableEval volume) hg hm hγ0 hγ1
      (Eventually.of_forall fun x => ⟨cdf_nonneg P x, cdf_le_one P x⟩)
      (monotone_cdf P).measurable.aestronglyMeasurable
      (measurable_of_continuousWithinAt_Ioi hφr).inv.aestronglyMeasurable
      (hFpos.mono fun _ hx h0 => absurd h0 hx) hint (hd.mono fun _ hx _ => hx) hF
      (Vφ := {F | ∀ x, F x ∈ Icc (0 : ℝ) 1}) (fun _ hF => Eventually.of_forall hF) univ)
    fun n ω => empiricalCDF_mem_Icc n ω

/-- **Bootstrap consistency for AVaR at the empirical distribution function, unique quantile**
(the in-outer-probability counterpart of Beutner and Zähle (2018), Theorem 1, p. 3, Efron's
scheme S1, whose (5) is almost sure). `AVaR_p = distortionOfCDF (avarDistortion p)`,
`g(u) = min(u/p, 1)`, the lower-tail form; BZ18, (1), p. 1, use the upper-tail
`g_α(t) = max(t − α, 0)/(1 − α)`, and `AVaR_p(F_X)` here is their `R_{1−p}(F_{−X})`, so their
hypothesis that `F` takes the value `α` only once reads `F(x−) = p` for at most one `x`, which
for nondecreasing `F` is equivalent to `Leb{F = p} = 0` (reading "only once" as "at most once";
the Lebesgue-null condition also covers an `F` that jumps over `p`). Then `g` is differentiable
at `F(x)` for a.e. `x` with `g′(F(x)) = p⁻¹ 1_{F(x) < p}` and
`distortionOfCDF_empiricalCDF_bootstrap` applies. If `F` is flat at level `p` the derivative is
nonlinear and this route does not apply (module docstring). -/
theorem avar_empiricalCDF_bootstrap {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => avarDistortion p (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hFp : volume {x | cdf P x = p} = 0) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion p) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion p) (cdf P))) atTop
        (L.map fun h => ∫ x, (if cdf P x < p then p⁻¹ else 0) *
          ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
          (distortionOfCDF (avarDistortion p) (bootEmpiricalCDF n ω I) -
            distortionOfCDF (avarDistortion p) (empiricalCDF n ω)))
          (L.map fun h => ∫ x, (if cdf P x < p then p⁻¹ else 0) *
            ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) :=
  distortionOfCDF_empiricalCDF_bootstrap P hφ0 hφr hGm hG2 hG
    (lipschitzWith_avarDistortion hp) hw hF
    ((measure_eq_zero_iff_ae_notMem.1 hFp).mono fun _ hx => hasDerivAt_avarDistortion hp hx)

/-- **Bootstrap consistency for the normal limit of Lipschitz distortion risk measures**: under
the hypotheses of `distortionOfCDF_empiricalCDF_bootstrap` with `d = g′ ∘ F`, and
`ψ(y) = ∫ g′(F(x)) (1_{y ≤ x} − 1_{0 ≤ x}) dx` (`iicKernelIntegral`), the conditional law of
`√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ))` converges in outer probability to
`N(0, Var_P ψ)`, the limit of `√n (ρ_g(𝔽ₙ) − ρ_g(F))`
(`distortionOfCDF_empiricalCDF_weakConv_gaussian`). Proof: the two limits of
`√n (ρ_g(𝔽ₙ) − ρ_g(F))` coincide (`WeakConv.unique`). The moment conditions `∫ |y| dP < ∞` and
`ψ ∈ L₂(P)` of `distortionOfCDF_empiricalCDF_weakConv_gaussian` are not assumed: they follow from
`φ > 0`, `∫ 1/φ < ∞`, the envelope and the Lipschitz property (`memLp_id_of_weightedIndicator_le`,
`memLp_iicKernelIntegral`). -/
theorem distortionOfCDF_empiricalCDF_bootstrap_gaussian {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hd : ∀ᵐ x, DifferentiableAt ℝ g (cdf P x)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
      dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
        (distortionOfCDF g (bootEmpiricalCDF n ω I) - distortionOfCDF g (empiricalCDF n ω)))
        (gaussianReal 0 (Var[iicKernelIntegral (fun x => deriv g (cdf P x)); P]).toNNReal)})
      atTop (𝓝 0) := by
  have hDon := isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG
  have hX2 := memLp_id_of_weightedIndicator_le P hφ0 hw hG2 hG
  have hc : Measurable fun x => deriv g (cdf P x) :=
    (measurable_deriv g).comp (monotone_cdf P).measurable
  have hC : ∀ x, |deriv g (cdf P x)| ≤ K := fun x => by
    rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hg
  obtain ⟨L, hL, -, -, hconv, hboot⟩ := distortionOfCDF_empiricalCDF_bootstrap P hφ0 hφr
    hGm hG2 hG hg hw hF (hd.mono fun x hx => hx.hasDerivAt)
  have : IsProbabilityMeasure L := hL
  have heq := hconv.unique (distortionOfCDF_empiricalCDF_weakConv_gaussian P
    (measurable_of_continuousWithinAt_Ioi hφr) hφ0 hDon hg hw hF hd (hX2.integrable one_le_two)
    (memLp_iicKernelIntegral P hc hC hX2))
  rwa [heq] at hboot

/-- **Bootstrap consistency for the normal limit of AVaR, unique quantile** (the
in-outer-probability form of Beutner and Zähle (2018), Theorem 1, p. 3, (5), scheme S1): if
`{F = p}` is Lebesgue-null (see `avar_empiricalCDF_bootstrap` for the translation of BZ18's
hypothesis), the conditional law of
`√n (AVaR_p(𝔽*ₙ) − AVaR_p(𝔽ₙ))` converges in outer probability to `N(0, Var_P ψ)`. BZ18 write
the variance as `∫∫ g′(F(x₀)) Γ(x₀, x₁) g′(F(x₁)) dx₀ dx₁`, `Γ` the covariance of the
`F`-Brownian bridge; the identification with `Var_P ψ` (Fubini) is
`variance_iicKernelIntegral_eq_distortionAsymVar` in
`Literature/DistortionAsymptoticVariance.lean`. -/
theorem avar_empiricalCDF_bootstrap_gaussian {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t)
    {G : ℝ → ℝ} (hGm : Measurable G) (hG2 : MemLp G 2 P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => avarDistortion p (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hFp : volume {x | cdf P x = p} = 0) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
      dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
        (distortionOfCDF (avarDistortion p) (bootEmpiricalCDF n ω I) -
          distortionOfCDF (avarDistortion p) (empiricalCDF n ω)))
        (gaussianReal 0
          (Var[iicKernelIntegral (fun x => deriv (avarDistortion p) (cdf P x)); P]).toNNReal)})
      atTop (𝓝 0) :=
  distortionOfCDF_empiricalCDF_bootstrap_gaussian P hφ0 hφr hGm hG2 hG
    (lipschitzWith_avarDistortion hp) hw hF ((measure_eq_zero_iff_ae_notMem.1 hFp).mono
      fun _ hx => (hasDerivAt_avarDistortion hp hx).differentiableAt)

end Distortion

/-! ### Non-vacuity -/

section Witnesses

/-- The AVaR hypotheses at level `1/2` for the uniform law on `[0, 1]`: `g ∘ F − 1_{[0,∞)}` is
integrable, and `{F = 1/2} = {1/2}` is Lebesgue-null. -/
theorem unitUniform_avar_data :
    (Integrable fun t => avarDistortion (1 / 2) (cdf unitUniform t) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) t) ∧ volume {x | cdf unitUniform x = 1 / 2} = 0 := by
  have hF : Integrable fun t => avarDistortion (1 / 2) (cdf unitUniform t) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
    refine Integrable.mono' ((integrable_indicator_iff (s := Icc (0 : ℝ) 1) measurableSet_Icc).2
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])))
      ((((continuous_id.div_const _).min continuous_const).measurable.comp
        (monotone_cdf _).measurable).sub
        (measurable_const.indicator measurableSet_Ici)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [cdf_unitUniform, Real.norm_eq_abs]
    unfold uniformCDF avarDistortion
    by_cases h0 : t < 0
    · simp [indicator, not_le.2 h0, max_eq_left (min_le_of_left_le h0.le)]
    by_cases h1 : 1 < t
    · have : (0 : ℝ) ≤ t := (zero_le_one.trans h1.le)
      simp [indicator, this, min_eq_right h1.le]
      split_ifs <;> norm_num
    push Not at h0 h1
    have hm : max 0 (min t 1) = t := by rw [min_eq_left h1, max_eq_right h0]
    rw [hm, indicator_of_mem (show t ∈ Icc (0 : ℝ) 1 from ⟨h0, h1⟩),
      indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0)]
    have : min (t / (1 / 2)) 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have hFp : volume {x | cdf unitUniform x = 1 / 2} = 0 := by
    have : {x | cdf unitUniform x = 1 / 2} = {1 / 2} := by
      ext x
      simp only [mem_ofPred_eq, cdf_unitUniform, uniformCDF_eq_half_iff, mem_singleton_iff]
    rw [this, measure_singleton]
  exact ⟨hF, hFp⟩

/-- `φ(t) = (1 + |t|)²` is square integrable under the uniform law on `[0, 1]`. -/
theorem memLp_polySqWeight_unitUniform :
    MemLp (fun t : ℝ => (1 + |t|) ^ 2) 2 unitUniform := by
  have hφc : Continuous (fun t : ℝ => (1 + |t|) ^ 2) := by fun_prop
  refine (memLp_two_iff_integrable_sq hφc.measurable.aestronglyMeasurable).2 ?_
  unfold unitUniform
  exact (hφc.pow 2).integrableOn_Icc

/-- **Non-vacuity of `avar_empiricalCDF_bootstrap`** for the uniform law on `[0, 1]`, the weight
`φ(t) = (1 + |t|)²` (envelope `G = φ`, `abs_weightedIndicator_le`) and the level `p = 1/2`:
every hypothesis is verified. -/
theorem avar_empiricalCDF_bootstrap_unitUniform :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw unitUniform)
        (weightedEmpProc unitUniform fun t => (1 + |t|) ^ 2) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2)) (cdf unitUniform))) atTop
        (L.map fun h => ∫ x, (if cdf unitUniform x < 1 / 2 then (1 / 2 : ℝ)⁻¹ else 0) *
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw unitUniform {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
          (distortionOfCDF (avarDistortion (1 / 2)) (bootEmpiricalCDF n ω I) -
            distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
          (L.map fun h => ∫ x, (if cdf unitUniform x < 1 / 2 then (1 / 2 : ℝ)⁻¹ else 0) *
            (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) := by
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨hF, hFp⟩ := unitUniform_avar_data
  exact avar_empiricalCDF_bootstrap unitUniform (by norm_num) hpos
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform
    (abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono) hw hF hFp

/-- **Non-vacuity of `avar_empiricalCDF_bootstrap_gaussian`** for the uniform law on `[0, 1]`,
the weight `φ(t) = (1 + |t|)²` (envelope `G = φ`, `abs_weightedIndicator_le`) and the level
`p = 1/2`: every hypothesis is verified, so the Efron bootstrap of the empirical `AVaR_{1/2}`
is consistent in outer probability for its normal limit. (The variance is `5/48`:
`variance_iicKernelIntegral_avar_unitUniform`, with the limits restated in
`avar_empiricalCDF_asymVar_unitUniform`, `Literature/DistortionAsymptoticVariance.lean`.) -/
theorem avar_empiricalCDF_bootstrap_gaussian_unitUniform :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw unitUniform {ω | ε <
      dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (bootEmpiricalCDF n ω I) -
          distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
        (gaussianReal 0 (Var[iicKernelIntegral
          (fun x => deriv (avarDistortion (1 / 2)) (cdf unitUniform x)); unitUniform]).toNNReal)})
      atTop (𝓝 0) := by
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨hF, hFp⟩ := unitUniform_avar_data
  exact avar_empiricalCDF_bootstrap_gaussian unitUniform (by norm_num) hpos
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform
    (abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono) hw hF hFp

/-- **Non-vacuity of `distortionOfCDF_empiricalCDF_concave_bootstrap`**, with the data of
`concave_empiricalCDF_deltaMethod_negExpLaw` (`negExpLaw_concave_data`): `P` the law of `−E`,
`E` standard exponential, `g(u) = u^{3/4}` (not Lipschitz), `γ = 1/2`, `φ(t) = e^{|t|/3}`
(envelope `G = φ`) and `d(x) = (3/4) F(x)^{−1/4}`. -/
theorem concave_empiricalCDF_bootstrap_negExpLaw :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw negExpLaw) (fun n ω => Real.sqrt n *
        (distortionOfCDF (fun u => u ^ (3 / 4 : ℝ)) (empiricalCDF n ω) -
          distortionOfCDF (fun u => u ^ (3 / 4 : ℝ)) (cdf negExpLaw))) atTop
        (L.map fun h => ∫ x, (3 / 4 * cdf negExpLaw x ^ (3 / 4 - 1 : ℝ)) *
          ((Real.exp (|x| / 3))⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw negExpLaw {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
          (distortionOfCDF (fun u => u ^ (3 / 4 : ℝ)) (bootEmpiricalCDF n ω I) -
            distortionOfCDF (fun u => u ^ (3 / 4 : ℝ)) (empiricalCDF n ω)))
          (L.map fun h => ∫ x, (3 / 4 * cdf negExpLaw x ^ (3 / 4 - 1 : ℝ)) *
            ((Real.exp (|x| / 3))⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) := by
  obtain ⟨hφc, hφpos, hanti, hmono, -, hφ2, hF0, hg, hm, hd, hint, hF⟩ :=
    negExpLaw_concave_data
  obtain ⟨L, hL, -, -, hconv, hboot⟩ := distortionOfCDF_empiricalCDF_concave_bootstrap negExpLaw
    hφpos (fun _ => hφc.continuousWithinAt) hφc.measurable
    ((memLp_two_iff_integrable_sq hφc.measurable.aestronglyMeasurable).2 hφ2)
    (abs_weightedIndicator_le (fun t => (hφpos t).le) hanti hmono) hg hm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (Eventually.of_forall fun x => (hF0 x).ne')
    hint hd hF
  exact ⟨L, hL, hconv, hboot⟩

end Witnesses

end EmpiricalProcess
