/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DistortionAsymptoticVariance
import EmpiricalProcess.Statistics.ExchangeableBootstrapAS
import EmpiricalProcess.Statistics.ExchangeableBootstrapExamplesMore
import EmpiricalProcess.Statistics.QuasiHadamardBootstrapAE

/-!
# Exchangeable and Bayesian bootstrap of distortion risk measures, and BZ16, Corollary 4.2 (ii)

E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard
differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16): (25), p. 1194;
Corollary 4.2 (pp. 1190–1191); Theorem 5.2 (a)–(b) (p. 1195); §5.3 item 1) (pp. 1200–1201).
E. Beutner and H. Zähle, *Bootstrapping Average Value at Risk of single and collective risks*,
Risks 6 (2018), 96 (BZ18): settings S1–S2 and Theorem 1 (p. 3); Theorem A4 (pp. 22–23). van der
Vaart and Wellner (2023), Theorem 3.7.13 and Example 3.7.9 (p. 501), conditions (3.7.8)
(p. 500). Definitions and encodings as in `Literature/DistortionBootstrap.lean`,
`Literature/DistortionBootstrapAS.lean`, `Literature/DistortionAsymptoticVariance.lean`
(`distortionAsymVar`, BZ18's `σ_F²`) and `Statistics/ExchangeableBootstrap.lean` (`exchProc`,
`exchCondLaw`, `centredWeights`, `IsExchangeableLaw`, `layerWeight`).

## Setting

Data: the coordinates of `(ℝ^ℕ, P^ℕ)`, `F = cdf P`, `𝔽ₙ = empiricalCDF n ω`. Bootstrap weights
`w ∈ ℝⁿ` have an exchangeable law `Q n` independent of the data, and the bootstrap distribution
function is `𝔽*ₙ = exchEmpiricalCDF n ω w = 𝔽ₙ + n⁻¹ ∑ (wᵢ − w̄) 1_{ωᵢ ≤ ·}`, which is BZ16's (25),
`n⁻¹ ∑ wᵢ 1_{[ωᵢ, ∞)}`, when `∑ wᵢ = n` (`exchEmpiricalCDF_eq_of_sum_eq`). The conditional law of a
statistic `T(ω, w)` given the data is `(Q n).map (T ω)`. The weights satisfy the library's form
of (3.7.8): `hlay`, `hmax` and `n⁻¹ ∑ (wᵢ − w̄)² → τ²` in probability (`hW2`). The Bayesian
bootstrap of BZ16, Theorem 5.2 (b), and BZ18, S2, is `Q n = bayesWeightLaw R n`
(`Wᵢ = Yᵢ/Ȳ`, `Yᵢ ≥ 0` i.i.d. with law `R`), for which (3.7.8) holds with
`τ² = Var Y/(E Y)²` when `E Y > 0` and `∫₀^∞ R(Y > t)^{1/2} dt < ∞`
(`bayesWeightLaw_conditions`); BZ's normalization "standard deviation equal to the mean" is
`τ² = 1`.

## Main declarations

**1. The weighted exchangeable bootstrap process.** `weightedExchProc φ n ω w = φ √n (𝔽*ₙ − 𝔽ₙ)` in
`B_m(ℝ)`: the reindexed `exchProc` (`coe_weightedExchProc`), continuous in `w`
(`continuous_weightedExchProc`), with `weightedEmbedOf_weightedExchProc`.

**2. Bootstrap consistency of the weighted process.**
`exists_weakConv_weightedEmpProc_and_exchBootstrap` (in outer probability, BZ16's (f′), (22)) and
`exists_weakConv_weightedEmpProc_and_ae_exchBootstrap` (almost surely, BZ16's (f), (21), which
their Theorem 5.2 (b) states for the Bayesian bootstrap): the conditional law of
`φ √n (𝔽*ₙ − 𝔽ₙ)` converges to `L ∘ (√τ² ·)⁻¹`, `L` the limit of `φ √n (𝔽ₙ − F)`;
from the library's Theorem 3.7.13 (both forms) through `dBL_map_weightedExchProc_le`.

**3. Delta methods.** `QuasiHadamardDiff.empiricalCDF_exchBootstrap` (outer probability, `τ² = 1`,
BZ16, Corollary 4.2 (iii)) and `UniformQuasiHadamardDirDiff.empiricalCDF_exchBootstrap_ae`
(almost surely, any `τ²`, BZ18, Theorem A4).

**4. Distortion risk measures and AVaR.** `distortionOfCDF_empiricalCDF_exchBootstrap_asymVar`
(outer probability, limit `N(0, σ_F²)`), `distortionOfCDF_empiricalCDF_exchBootstrap_ae_asymVar`
(almost surely, limit `N(0, τ² σ_F²)`), `avar_empiricalCDF_exchBootstrap_asymVar`, and
`avar_empiricalCDF_bayesBootstrap_asymVar` (BZ18, Theorem 1, (5), scheme S2, and its
in-outer-probability form; general `R` gives `N(0, τ² σ_F²)`). Non-vacuity, non-degenerate:
`avar_empiricalCDF_bayesBootstrap_unitUniform` (uniform law, `p = 1/2`, standard exponential `Y`:
limit `N(0, 5/48)`).

**5. BZ16, Corollary 4.2 (ii) at `𝔽ₙ`.** `QuasiHadamardDiff.empiricalCDF_bootstrap_of_ae`: Efron's
bootstrap is consistent in outer probability for every quasi-Hadamard differentiable functional
with a linear derivative (no uniform differentiability), derived from the almost sure hypothesis
(f) with BZ16's route (`QuasiHadamardDiff.conditionalDeltaMethod_unifLaw_ae`). Its measurability
hypothesis is verified on the closed set `rightContBoundedMeasurable` of right-continuous members
of `B_m(ℝ)`, which carries the limit, through `norm_eq_iSup_rat` and
`measurable_dist_of_mem_rightCont`. `distortionOfCDF_empiricalCDF_concave_bootstrap_of_ae` is
BZ16, §5.3 item 1), along this route (concave `g`, possibly with unbounded derivative at `0`).

## Conventions and deviations

* Weights: the library's (3.7.8) (`hlay`, `hmax`, `hW2`) with exchangeability, as in
  `Statistics/ExchangeableBootstrap.lean`; nonnegativity is not needed. BZ16, Theorem 5.2, treat
  the multinomial and Bayesian weights only (through van der Vaart and Wellner (1996),
  Theorem 3.6.13, condition (3.6.8)).
* `𝔽*ₙ` uses the centred weights `wᵢ − w̄`, so it is defined for all weights; for the Bayesian
  weights it is BZ16's `n⁻¹ ∑ (Yᵢ/Ȳ) 1_{[Xᵢ, ∞)}` on `Ȳ ≠ 0`. On `Ȳ = 0` BZ16's `Yᵢ/Ȳ` is
  undefined (an event of probability `R{0}ⁿ`, positive when `R` has an atom at `0`, which their
  hypotheses allow); the library's `bayesWeights` are then `0` and `𝔽*ₙ = 𝔽ₙ`.
* Weight hypotheses `φ > 0` right-continuous, an `L₂(P)` envelope, `∫ 1/φ < ∞`, as in
  `Literature/DistortionBootstrap.lean`. Tangent space `B_m(ℝ)`; Hoffmann-Jørgensen limits for the
  Borel σ-field of `B_m(ℝ)`; conditional laws are push-forwards of `Q n`.
* In outer probability the theorems assume `τ² = 1`: the in-probability bootstrap delta method
  compares the bootstrap with the limit of the statistic. Almost surely any `τ² ≥ 0` is allowed
  and the limit is `N(0, τ² σ_F²)`.
* The measurability of `w ↦ ρ(𝔽*ₙ(ω, w))` is an explicit hypothesis of the abstract theorems
  (BZ16's (e)); for distortion functionals with continuous `g` it is proved
  (`measurable_distortionOfCDF_exchEmpiricalCDF`).

## Not formalized

* Concave distortions with unbounded derivative at `0` under exchangeable or Bayesian weights
  (the domain condition `𝔽*ₙ ∈ [0, 1]` and the measurability in `w` are not verified there).
* BZ16, Corollary 4.2 (ii) for exchangeable weights (joint measurability in data and weights);
  for these weights (f′) is available directly (item 2), so (iii) applies.
* The exchangeable and Bayesian limits as images of the weighted bridge law are in
  `Literature/WeightedBrownianBridgeBootstrap.lean` (not here).
* Dependent data (BZ16, Theorem 5.4; BZ18, Theorem 3); collective risks (BZ18, Theorem 2).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ### The exchangeable bootstrap of the empirical distribution function -/

section ExchProcess

/-- **The exchangeably weighted bootstrap distribution function**
`𝔽*ₙ(t) = 𝔽ₙ(t) + n⁻¹ ∑ᵢ (wᵢ − w̄) 1_{ωᵢ ≤ t}`, the distribution function of the signed measure
`n⁻¹ ∑ᵢ (1 + wᵢ − w̄) δ_{ωᵢ}`. When `∑ wᵢ = n` it is `n⁻¹ ∑ wᵢ 1_{ωᵢ ≤ t}`, Beutner and Zähle
(2016), (25), p. 1194 (`exchEmpiricalCDF_eq_of_sum_eq`). -/
noncomputable def exchEmpiricalCDF (n : ℕ) (ω : ℕ → ℝ) (w : Fin n → ℝ) (t : ℝ) : ℝ :=
  empiricalCDF n ω t +
    (n : ℝ)⁻¹ * ∑ i : Fin n, centredWeights w i * (Iic t).indicator (fun _ => (1 : ℝ)) (ω i)

/-- For weights with `∑ wᵢ = n`, `𝔽*ₙ(t) = n⁻¹ ∑ᵢ wᵢ 1_{ωᵢ ≤ t}`. -/
theorem exchEmpiricalCDF_eq_of_sum_eq {n : ℕ} (ω : ℕ → ℝ) {w : Fin n → ℝ}
    (hw : ∑ i, w i = n) (t : ℝ) :
    exchEmpiricalCDF n ω w t =
      (n : ℝ)⁻¹ * ∑ i : Fin n, w i * (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [exchEmpiricalCDF, empiricalCDF]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : ∀ i, centredWeights w i = w i - 1 := fun i => by
    rw [centredWeights, hw, inv_mul_cancel₀ hn']
  simp only [exchEmpiricalCDF, empiricalCDF, hc, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  funext i
  ring

/-- The weighted exchangeable bootstrap process `t ↦ φ(t) √n (𝔽*ₙ(t) − 𝔽ₙ(t))` as a
function. -/
noncomputable def weightedExchProcFun (φ : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) (w : Fin n → ℝ)
    (t : ℝ) : ℝ :=
  φ t * (Real.sqrt n * (exchEmpiricalCDF n ω w t - empiricalCDF n ω t))

open Classical in
/-- **The weighted exchangeable bootstrap process** `Ẑₙ = φ √n (𝔽*ₙ − 𝔽ₙ) ∈ B_m(ℝ)` (when it is
bounded and measurable, `coe_weightedExchProc`; `0` otherwise, the library's encoding). -/
noncomputable def weightedExchProc (φ : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) (w : Fin n → ℝ) :
    BoundedMeasurable ℝ :=
  if h : Measurable (⇑(linfOfFun (weightedExchProcFun φ n ω w)) : ℝ → ℝ) then ⟨_, h⟩ else 0

/-- The exchangeable bootstrap process of `weightedIndicatorClass φ` at `f_t` is
`φ(t) √n (𝔽*ₙ(t) − 𝔽ₙ(t))` (the centred weights sum to `0`). -/
theorem exchProc_weightedIndicatorFn {φ G : ℝ → ℝ}
    (hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → ℝ)
    (w : Fin n → ℝ) (t : ℝ) :
    exchProc hG (fun i : Fin n => canonSample i ω) w (weightedIndicatorFn φ t) =
      weightedExchProcFun φ n ω w t := by
  rw [exchProc_apply]
  simp only [weightedIndicatorFn, weightedIndicator, canonSample, weightedExchProcFun,
    exchEmpiricalCDF, add_sub_cancel_left]
  set b := (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t
  set a : Fin n → ℝ := fun i => (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) with ha
  have e : ∑ i, centredWeights w i * (φ t * (a i - b)) =
      φ t * ∑ i, centredWeights w i * a i - φ t * b * ∑ i, centredWeights w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, sum_centredWeights, mul_zero, sub_zero, ← mul_assoc (Real.sqrt n), ← div_eq_mul_inv,
    Real.sqrt_div_self', one_div]
  ring

variable {φ G : ℝ → ℝ}

/-- For measurable `φ` and an envelope `G` of the weighted class, `Ẑₙ` is the reindexed
exchangeable bootstrap process `exchProc`. -/
theorem coe_weightedExchProc (hφ : Measurable φ)
    (hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → ℝ)
    (w : Fin n → ℝ) :
    (weightedExchProc φ n ω w : LInf ℝ) =
      lInfPrecomp (weightedIndicatorFn φ) (exchProc hG (fun i : Fin n => canonSample i ω) w) := by
  set z := lInfPrecomp (weightedIndicatorFn φ) (exchProc hG (fun i : Fin n => canonSample i ω) w)
  have hz : ∀ t, linfOfFun (weightedExchProcFun φ n ω w) t = z t := fun t => by
    rw [linfOfFun_apply (M := ‖z‖) (fun s => ?_) t, lInfPrecomp_apply,
      exchProc_weightedIndicatorFn]
    rw [← exchProc_weightedIndicatorFn hG n ω w s]
    exact abs_apply_le_norm z s
  have hm : Measurable (⇑(linfOfFun (weightedExchProcFun φ n ω w)) : ℝ → ℝ) := by
    have e : (⇑(linfOfFun (weightedExchProcFun φ n ω w)) : ℝ → ℝ) =
        weightedExchProcFun φ n ω w := by
      funext t
      rw [hz, lInfPrecomp_apply, exchProc_weightedIndicatorFn]
    rw [e]
    have hs : Measurable fun t => (n : ℝ)⁻¹ * ∑ i : Fin n,
        centredWeights w i * (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ
        (f := fun (i : Fin n) t => centredWeights w i * (Iic t).indicator (fun _ => (1 : ℝ)) (ω i))
        fun i _ => (measurable_const (a := centredWeights w i)).mul ?_)
      change Measurable fun t => (Iic t).indicator (fun _ => (1 : ℝ)) (ω i)
      have : (fun t => (Iic t).indicator (fun _ => (1 : ℝ)) (ω i)) =
          (Ici (ω i)).indicator fun _ => (1 : ℝ) := by
        funext t; simp [indicator]
      rw [this]
      exact measurable_const.indicator measurableSet_Ici
    unfold weightedExchProcFun exchEmpiricalCDF
    simp only [add_sub_cancel_left]
    exact hφ.mul (measurable_const.mul hs)
  unfold weightedExchProc
  simp only [hm, ↓reduceDIte]
  ext t
  exact hz t

/-- `√n (𝔽*ₙ − 𝔽ₙ) = w Ẑₙ` with `w = 1/φ`, for a measurable weight without zeros. -/
theorem weightedEmbedOf_weightedExchProc (hφ : Measurable φ) (hφ0 : ∀ t, φ t ≠ 0)
    (hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → ℝ)
    (w : Fin n → ℝ) :
    weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ) (weightedExchProc φ n ω w) =
      Real.sqrt n • (exchEmpiricalCDF n ω w - empiricalCDF n ω) := by
  funext t
  rw [weightedEmbedOf_apply, boundedMeasurableEval_apply, coe_weightedExchProc hφ hG,
    lInfPrecomp_apply, exchProc_weightedIndicatorFn, weightedExchProcFun, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hφ0 t), one_mul]

/-- For fixed data, `w ↦ Ẑₙ` is continuous (it is linear in the weights). -/
theorem continuous_weightedExchProc (hφ : Measurable φ)
    (hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → ℝ) :
    Continuous (weightedExchProc φ n ω) := by
  have e : weightedExchProc φ n ω = fun w => ⟨lInfPrecomp (weightedIndicatorFn φ)
      (exchProc hG (fun i : Fin n => canonSample i ω) w),
        coe_weightedExchProc hφ hG n ω w ▸ (weightedExchProc φ n ω w).2⟩ := by
    funext w
    exact Subtype.ext (coe_weightedExchProc hφ hG n ω w)
  rw [e]
  exact ((continuous_lInfPrecomp _).comp (continuous_exchProc hG _)).subtype_mk _

end ExchProcess


/-! ### Exchangeable bootstrap consistency for the weighted empirical process -/

section WeightedExchBootstrap

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Transfer of the bounded Lipschitz distance from `ℓ^∞(𝓕)` to `B_m(ℝ)`**: if the law `L` on
`B_m(ℝ)` and the law `ν` on `ℓ^∞(weightedIndicatorClass φ)` correspond under the reindexing
`Ψ z = (t ↦ z(f_t))`, then for every scale `c` the conditional law of `Ẑₙ = φ √n (𝔽*ₙ − 𝔽ₙ)` is
at least as close to `L ∘ (c ·)⁻¹` as the conditional law of the exchangeable bootstrap process
is to `ν ∘ (c ·)⁻¹`. -/
theorem dBL_map_weightedExchProc_le {φ G : ℝ → ℝ} (hφ : Measurable φ)
    (hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z) {L : Measure (BoundedMeasurable ℝ)}
    [IsProbabilityMeasure L] {ν : Measure (LInf (weightedIndicatorClass φ))}
    [IsProbabilityMeasure ν]
    (hLν : L.map Subtype.val = ν.map (lInfPrecomp (weightedIndicatorFn φ))) (c : ℝ) {n : ℕ}
    (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q] (ω : ℕ → ℝ) :
    dBL (Q.map (weightedExchProc φ n ω)) (L.map fun h => c • h) ≤
      dBL (exchCondLaw hG Q (fun i : Fin n => canonSample i ω)) (ν.map fun z => c • z) := by
  set Ψ : LInf (weightedIndicatorClass φ) → LInf ℝ := lInfPrecomp (weightedIndicatorFn φ)
    with hΨdef
  have hΨ : LipschitzWith 1 Ψ := lipschitzWith_lInfPrecomp _
  have hZ := continuous_weightedExchProc hφ hG n ω
  have hsm : Continuous fun h : BoundedMeasurable ℝ => c • h := continuous_const_smul c
  have hsm' : Continuous fun z : LInf (weightedIndicatorClass φ) => c • z :=
    continuous_const_smul c
  have : IsProbabilityMeasure (Q.map (weightedExchProc φ n ω)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (L.map fun h : BoundedMeasurable ℝ => c • h) :=
    (Measure.isProbabilityMeasure_map_iff hsm.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map fun z : LInf (weightedIndicatorClass φ) => c • z) :=
    (Measure.isProbabilityMeasure_map_iff hsm'.measurable.aemeasurable).2 inferInstance
  calc dBL (Q.map (weightedExchProc φ n ω)) (L.map fun h => c • h)
      ≤ dBL ((Q.map (weightedExchProc φ n ω)).map Subtype.val)
          ((L.map fun h => c • h).map Subtype.val) := dBL_le_dBL_map_subtypeVal _ _
    _ = dBL ((exchCondLaw hG Q (fun i : Fin n => canonSample i ω)).map Ψ)
          ((ν.map fun z => c • z).map Ψ) := by
        congr 1
        · rw [Measure.map_map measurable_subtypeVal hZ.measurable, exchCondLaw,
            Measure.map_map hΨ.continuous.measurable (continuous_exchProc hG _).measurable]
          congr 1
          funext w
          exact coe_weightedExchProc hφ hG n ω w
        · rw [Measure.map_map measurable_subtypeVal hsm.measurable,
            Measure.map_map hΨ.continuous.measurable hsm'.measurable]
          have e : (Subtype.val ∘ fun h : BoundedMeasurable ℝ => c • h) =
              (fun z : LInf ℝ => c • z) ∘ Subtype.val := rfl
          rw [e, ← Measure.map_map (continuous_const_smul c).measurable measurable_subtypeVal,
            hLν, Measure.map_map (continuous_const_smul c).measurable hΨ.continuous.measurable]
          congr 1
    _ ≤ max ((1 : ℝ≥0) : ℝ) 1 * dBL (exchCondLaw hG Q (fun i : Fin n => canonSample i ω))
          (ν.map fun z => c • z) := dBL_map_le_of_lipschitzWith hΨ hΨ.continuous.measurable
    _ = _ := by simp

/-- The common setting of the two exchangeable bootstrap theorems: the `L₂`-Donsker property,
pointwise measurability and an envelope of `weightedIndicatorClass φ`, the weak limit `L` in
`B_m(ℝ)`, and the identification of `L` with every weak limit of the empirical process in
`ℓ^∞(weightedIndicatorClass φ)`. -/
theorem weightedIndicatorClass_exch_setting {φ : ℝ → ℝ}
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    {G : ℝ → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) :
    ∃ hG' : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z,
      IsDonskerL2 P (weightedIndicatorClass φ) ∧
      IsPointwiseMeasurable (weightedIndicatorClass φ) ∧
      ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
        (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
        WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
        ∀ ν : Measure (LInf (weightedIndicatorClass φ)), IsProbabilityMeasure ν →
          WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P
            (hG2.integrable one_le_two) hG' (fun i : Fin n => canonSample i ω)) atTop ν →
          L.map Subtype.val = ν.map (lInfPrecomp (weightedIndicatorFn φ)) := by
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
  have hpm : IsPointwiseMeasurable 𝓕 := by
    have := isPointwiseMeasurable_weightedIndicator_image hφr (S := univ) fun t _ =>
      ⟨t + 1, by linarith, subset_univ _⟩
    rwa [image_univ] at this
  obtain ⟨L, hL, hcpt, hconv⟩ := exists_weakConv_weightedEmpProc P hφ hDon
  have hB := hDon.1
  refine ⟨hG', hDon.isDonskerL2 hFm hf2 hM, hpm, L, hL, hcpt, hconv, fun ν hν hwν => ?_⟩
  set Ψ : LInf 𝓕 → LInf ℝ := lInfPrecomp (weightedIndicatorFn φ) with hΨdef
  have hΨ : LipschitzWith 1 Ψ := lipschitzWith_lInfPrecomp _
  have h1 : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => (weightedEmpProc P φ n ω : LInf ℝ)) atTop (ν.map Ψ) := by
    refine (hwν.map hΨ.continuous).congr_of_eventually_eq (Eventually.of_forall fun n ω => ?_)
    rw [coe_weightedEmpProc P hφ hB]
    congr 1
  have h2 : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => (weightedEmpProc P φ n ω : LInf ℝ)) atTop (L.map Subtype.val) :=
    hconv.map continuous_subtypeVal
  have : IsProbabilityMeasure (ν.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.continuous.aemeasurable).2 inferInstance
  exact h2.unique h1

/-- **Weighted Donsker theorem and exchangeable bootstrap consistency in `B_m(ℝ)`, in outer
probability**: the in-outer-probability hypothesis (f′), (22), p. 1191, of Beutner and Zähle
(2016), Corollary 4.2, for exchangeable bootstrap weights (their (25), p. 1194). Under the
hypotheses of `exists_weakConv_weightedEmpProc_and_bootstrap` and for exchangeable weight laws
`Q n` on `ℝⁿ` satisfying the library's form of van der Vaart and Wellner (2023), (3.7.8),
p. 500 (the layer condition `hlay`, `hmax`, and `n⁻¹ ∑ (wᵢ − w̄)² → τ²` in probability), there is
a tight Borel probability law `L` on `B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L` and
`P*(d_BL(Q_n ∘ (φ √n (𝔽*ₙ − 𝔽ₙ))⁻¹, L ∘ (√τ² ·)⁻¹) > ε) → 0`. Route: the library's Theorem 3.7.13
(`IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw`, with `rankCLT`) and
`dBL_map_weightedExchProc_le`. -/
theorem exists_weakConv_weightedEmpProc_and_exchBootstrap {φ : ℝ → ℝ}
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    {G : ℝ → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * K)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - τ2|}) atTop (𝓝 0)) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL ((Q n).map (weightedExchProc φ n ω)) (L.map fun h => √τ2 • h)}) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨hG', hD, hpm, L, hL, hcpt, hconv, hid⟩ :=
    weightedIndicatorClass_exch_setting P hφr hDon hG2 hG
  have : Nonempty (weightedIndicatorClass φ) := ⟨weightedIndicatorFn φ 0⟩
  obtain ⟨ν, hν, -, hwν, hboot⟩ := hD.exists_tendsto_measure_dBL_exchCondLaw rankCLT hpm hG2 hG'
    Q hQ hK hlay hmax hW2
  have : IsProbabilityMeasure ν := hν
  have : IsProbabilityMeasure L := hL
  have hLν := hid ν hν hwν
  refine ⟨L, hL, hcpt, hconv, fun ε hε => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hboot ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  exact hω.trans_le (dBL_map_weightedExchProc_le hφ hG' hLν _ (Q n) ω)

/-- **Weighted Donsker theorem and exchangeable bootstrap consistency in `B_m(ℝ)`, almost
surely**: BZ16's almost sure hypothesis (f), (21), for exchangeable weights, which their
Theorem 5.2 (b) (p. 1195) supplies for the Bayesian bootstrap; here from the library's
Theorem 3.7.13 almost surely (`exists_weakConv_and_ae_tendsto_dBL_exchCondLaw_unconditional`).
Hypotheses as in `exists_weakConv_weightedEmpProc_and_exchBootstrap`; conclusion: for
`P^ℕ`-a.e. data sequence, `d_BL(Q_n ∘ (φ √n (𝔽*ₙ − 𝔽ₙ))⁻¹, L ∘ (√τ² ·)⁻¹) → 0`. -/
theorem exists_weakConv_weightedEmpProc_and_ae_exchBootstrap {φ : ℝ → ℝ}
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    {G : ℝ → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * K)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - τ2|}) atTop (𝓝 0)) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ =>
        dBL ((Q n).map (weightedExchProc φ n ω)) (L.map fun h => √τ2 • h)) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨hG', hD, hpm, L, hL, hcpt, hconv, hid⟩ :=
    weightedIndicatorClass_exch_setting P hφr hDon hG2 hG
  have : Nonempty (weightedIndicatorClass φ) := ⟨weightedIndicatorFn φ 0⟩
  have hmap := map_canonSample P 0
  obtain ⟨ν, hν, -, hwν, hboot, -⟩ := exists_weakConv_and_ae_tendsto_dBL_exchCondLaw_unconditional
    (μ := canonLaw P) (X := canonSample) measurable_canonSample (iIndepFun_canonSample P)
    (identDistrib_canonSample P) hmap hpm hG2 hG' hD.2.1 hD.2.2 Q hQ hK hlay hmax hW2
  have : IsProbabilityMeasure ν := hν
  have : IsProbabilityMeasure L := hL
  have hLν := hid ν hν hwν
  refine ⟨L, hL, hcpt, hconv, ?_⟩
  filter_upwards [hboot] with ω hω
  exact squeeze_zero (fun _ => dBL_nonneg _ _)
    (fun n => dBL_map_weightedExchProc_le hφ hG' hLν _ (Q n) ω) hω

end WeightedExchBootstrap


/-! ### The exchangeable bootstrap delta method at the empirical distribution function -/

section ExchDeltaMethod

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- The weights enter `𝔽*ₙ(t)` measurably, jointly with `t`. -/
theorem measurable_exchEmpiricalCDF_uncurry (n : ℕ) (ω : ℕ → ℝ) :
    Measurable (Function.uncurry fun (w : Fin n → ℝ) (t : ℝ) => exchEmpiricalCDF n ω w t) := by
  have hi : ∀ i : Fin n, Measurable fun t : ℝ => (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) :=
    fun i => by
      have : (fun t => (Iic t).indicator (fun _ => (1 : ℝ)) (ω i)) =
          (Ici (ω i)).indicator fun _ => (1 : ℝ) := by
        funext t; simp [indicator]
      rw [this]
      exact measurable_const.indicator measurableSet_Ici
  refine ((measurable_empiricalCDF n ω).comp measurable_snd).add
    (measurable_const.mul (Finset.measurable_sum Finset.univ
      (f := fun (i : Fin n) (p : (Fin n → ℝ) × ℝ) =>
        centredWeights p.1 i * (Iic p.2).indicator (fun _ => (1 : ℝ)) (ω i)) fun i _ => ?_))
  exact ((measurable_pi_apply i).comp (measurable_centredWeights.comp measurable_fst)).mul
    ((hi i).comp measurable_snd)

/-- For continuous `g`, `w ↦ ρ_g(𝔽*ₙ(ω, w))` is measurable (a parametric integral of a jointly
measurable integrand; `0` where the integrand is not integrable). -/
theorem measurable_distortionOfCDF_exchEmpiricalCDF {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ)
    (ω : ℕ → ℝ) : Measurable fun w : Fin n → ℝ => distortionOfCDF g (exchEmpiricalCDF n ω w) := by
  have h : StronglyMeasurable (Function.uncurry fun (w : Fin n → ℝ) (t : ℝ) =>
      g (exchEmpiricalCDF n ω w t) - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) :=
    ((hg.measurable.comp (measurable_exchEmpiricalCDF_uncurry n ω)).sub
      ((measurable_const.indicator measurableSet_Ici).comp measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable

/-- **The exchangeable bootstrap for quasi-Hadamard differentiable functionals of the empirical
distribution function, in outer probability** (Beutner and Zähle (2016), Corollary 4.2 (i) and
(iii), pp. 1190–1191, for the exchangeable weights of their (25), p. 1194, with (f′) supplied by
`exists_weakConv_weightedEmpProc_and_exchBootstrap`). As
`QuasiHadamardDiff.empiricalCDF_bootstrap`, with exchangeable weight laws `Q n` satisfying the
library's form of van der Vaart and Wellner (2023), (3.7.8), normalized so that
`n⁻¹ ∑ (wᵢ − w̄)² → 1` in probability (for the Bayesian weights `Yᵢ/Ȳ` this is BZ16's
"standard deviation coincides with the mean"), `𝔽*ₙ(ω, w) ∈ V_ρ` for `Q_n`-a.e. `w`, and
`w ↦ ρ(𝔽*ₙ(ω, w))` `Q_n`-a.e. measurable: `√n (ρ(𝔽ₙ) − ρ(F)) ⇝ L ∘ ρ̇⁻¹` and
`P*(d_BL(Q_n ∘ (√n (ρ(𝔽*ₙ) − ρ(𝔽ₙ)))⁻¹, L ∘ ρ̇⁻¹) > ε) → 0`. -/
theorem QuasiHadamardDiff.empiricalCDF_exchBootstrap {φ : ℝ → ℝ} (hφ0 : ∀ t, φ t ≠ 0)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t)
    (hDon : IsDonsker P (weightedIndicatorClass φ)) {G : ℝ → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)}
    {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : QuasiHadamardDiff ρ Vρ (cdf P)
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hV : ∀ n ω, empiricalCDF n ω ∈ Vρ)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * K)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0))
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - 1|}) atTop (𝓝 0))
    (hVh : ∀ n ω, ∀ᵐ w ∂Q n, exchEmpiricalCDF n ω w ∈ Vρ)
    (hρm : ∀ n ω, AEMeasurable (fun w => ρ (exchEmpiricalCDF n ω w)) (Q n)) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n * (ρ (empiricalCDF n ω) - ρ (cdf P))) atTop (L.map ρ') ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL ((Q n).map fun w => Real.sqrt n * (ρ (exchEmpiricalCDF n ω w) - ρ (empiricalCDF n ω)))
          (L.map ρ')}) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨L, hL, hcpt, hconv, hboot⟩ := exists_weakConv_weightedEmpProc_and_exchBootstrap P hφr
    hDon hG2 hG Q hQ hK hlay hmax hW2
  have e1 : (L.map fun h : BoundedMeasurable ℝ => √(1 : ℝ) • h) = L := by
    simp only [Real.sqrt_one, one_smul, Measure.map_id']
  rw [e1] at hboot
  obtain ⟨hB, -⟩ := hDon
  have hG' : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨t, rfl⟩ z; exact hG t z
  have hcont : Continuous ρ' := continuousOn_univ.1 hρ.continuousOn
  have hcpt' : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ C ⊆ univ ∧ L Cᶜ ≤ ENNReal.ofReal η :=
    fun η hη => let ⟨C, hC, hLC⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hLC⟩
  have hZn : ∀ᶠ n in atTop, ∀ ω, weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
      (weightedEmpProc P φ n ω) = Real.sqrt n • (empiricalCDF n ω - cdf P) :=
    Eventually.of_forall fun n ω => weightedEmbedOf_weightedEmpProc P hφ hφ0 hB n ω
  have key := hρ.quasiHadamardDirDiff.conditionalDeltaMethod_of_additive_weights hcont
    (fun _ _ _ _ => trivial) hρ.isLinearOn.1 tendsto_sqrt_natCast_atTop_atTop
    (Ω := fun _ => ℕ → ℝ) (μ := fun _ => canonLaw P) (W := fun n => Fin n → ℝ) (ξ := Q)
    (Pn := fun n ω => empiricalCDF n ω) (Ph := fun n ω w => exchEmpiricalCDF n ω w)
    (Eventually.of_forall fun n ω => hV n ω) (Eventually.of_forall hVh)
    (Zn := weightedEmpProc P φ) (Zh := fun n ω w => weightedExchProc φ n ω w) hZn
    (Eventually.of_forall fun n ω => ae_of_all _ fun w =>
      weightedEmbedOf_weightedExchProc hφ hφ0 hG' n ω w)
    (Eventually.of_forall fun n ω => (continuous_weightedExchProc hφ hG' n ω).aemeasurable)
    (Eventually.of_forall hρm) hconv hcpt' hboot
  have hdm := (hρ.quasiHadamardDirDiff.deltaMethod_sub (fun x _ => hcont.continuousAt)
    tendsto_sqrt_natCast_atTop_atTop (T := fun n ω => empiricalCDF n ω)
    (Eventually.of_forall fun n ω => hV n ω) hZn hconv hcpt').2
  exact ⟨L, hL, hcpt, hconv, hdm, by simpa only [smul_eq_mul] using key⟩

/-- **The exchangeable bootstrap for uniformly quasi-Hadamard differentiable functionals of the
empirical distribution function, almost surely** (Beutner and Zähle (2018), Theorem A4 with
Corollary A4, p. 24, for exchangeable weights; BZ16, Theorem 5.2 (b), supplies the almost sure
hypothesis (f) for the Bayesian bootstrap). As
`UniformQuasiHadamardDirDiff.empiricalCDF_bootstrap_ae`, with exchangeable weight laws `Q n`
satisfying the library's form of (3.7.8) with `n⁻¹ ∑ (wᵢ − w̄)² → τ²` in probability, `𝔽*ₙ ∈ V_ρ`,
and `w ↦ ρ(𝔽*ₙ(ω, w))` measurable: for `P^ℕ`-a.e. data sequence,
`d_BL(Q_n ∘ (√n (ρ(𝔽*ₙ) − ρ(𝔽ₙ)))⁻¹, law ρ̇(√τ² B)) → 0`, `B ∼ L`. No relation between `τ²` and
the limit of the statistic is needed (the centring `𝔽ₙ` moves). -/
theorem UniformQuasiHadamardDirDiff.empiricalCDF_exchBootstrap_ae {φ : ℝ → ℝ}
    (hφ0 : ∀ t, φ t ≠ 0) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t)
    (hDon : IsDonsker P (weightedIndicatorClass φ)) {G : ℝ → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)}
    {S : Set (ℕ → ℝ → ℝ)} {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : UniformQuasiHadamardDirDiff ρ Vρ S
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hS : ∀ᵐ ω ∂canonLaw P, (fun n => empiricalCDF (n + 1) ω) ∈ S)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * K)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    (hV : ∀ (n : ℕ) ω w, exchEmpiricalCDF (n + 1) ω w ∈ Vρ)
    (hρm : ∀ n ω, Measurable fun w => ρ (exchEmpiricalCDF n ω w)) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL ((Q n).map fun w =>
        Real.sqrt n * (ρ (exchEmpiricalCDF n ω w) - ρ (empiricalCDF n ω)))
        (L.map fun h => ρ' (√τ2 • h))) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨L, hL, hcpt, hconv, hboot⟩ := exists_weakConv_weightedEmpProc_and_ae_exchBootstrap P
    hφr hDon hG2 hG Q hQ hK hlay hmax hW2
  have hG' : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨t, rfl⟩ z; exact hG t z
  obtain ⟨s, hs, hLs⟩ := exists_isSeparable_measure_compl_eq_zero (D₀ := univ) fun η hη =>
    let ⟨C, hC, hLC⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hLC⟩
  have hsm : Continuous fun h : BoundedMeasurable ℝ => √τ2 • h := continuous_const_smul _
  have hsep : ∃ s' : Set (BoundedMeasurable ℝ), TopologicalSpace.IsSeparable s' ∧
      L ((fun h : BoundedMeasurable ℝ => √τ2 • h) ⁻¹' s'ᶜ) = 0 :=
    ⟨(fun h => √τ2 • h) '' s, hs.image hsm,
      measure_mono_null (by intro h hh hhs; exact hh ⟨h, hhs, rfl⟩) hLs⟩
  have hr : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_sqrt_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have key := hρ.conditionalDeltaMethod_ae_dBL
    (r := fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) (fun n => Real.sqrt_pos.2 (by positivity))
    hr (μ := canonLaw P) (W := fun n => Fin (n + 1) → ℝ) (ξ := fun n => Q (n + 1))
    (C := fun n ω => empiricalCDF (n + 1) ω) (T := fun n ω w => exchEmpiricalCDF (n + 1) ω w)
    (Z := fun n ω w => weightedExchProc φ (n + 1) ω w) hS
    (ae_of_all _ fun _ n w => hV n _ w)
    (ae_of_all _ fun ω n w => weightedEmbedOf_weightedExchProc hφ hφ0 hG' (n + 1) ω w)
    (ae_of_all _ fun ω n => ⟨(continuous_weightedExchProc hφ hG' (n + 1) ω).measurable,
      hρm (n + 1) ω⟩)
    (μ₀ := L) (X₀ := fun h => √τ2 • h) hsm.measurable (fun _ => mem_univ _) hsep
    (by
      filter_upwards [hboot] with ω hω
      exact hω.comp (tendsto_add_atTop_nat 1))
  refine ⟨L, hL, hcpt, hconv, ?_⟩
  filter_upwards [key] with ω hω
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simpa [smul_eq_mul] using hω

end ExchDeltaMethod


/-! ### Distortion risk measures under exchangeable and Bayesian bootstrap weights -/

section ExchDistortion

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- Almost surely `(𝔽_{n+1})_n` belongs to `distortionSeqs` (the step of
`distortionOfCDF_empiricalCDF_bootstrap_ae`, stated separately). -/
theorem ae_empiricalCDF_succ_mem_distortionSeqs {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t) :
    ∀ᵐ ω ∂canonLaw P, (fun n => empiricalCDF (n + 1) ω) ∈
      distortionSeqs volume g (fun t => (Ici (0 : ℝ)).indicator (fun _ => 1) t) (cdf P) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  have hB := (isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG).1
  filter_upwards [ae_ae_tendsto_empiricalCDF P volume] with ω hω
  have hrep : ∀ n : ℕ, weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
      ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ • weightedEmpProc P φ (n + 1) ω) =
      empiricalCDF (n + 1) ω - cdf P := fun n => by
    rw [map_smul, weightedEmbedOf_weightedEmpProc P hφ (fun t => (hφ0 t).ne') hB, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_smul]
  have hb : ∀ (n : ℕ) (x : ℝ), |empiricalCDF (n + 1) ω x - cdf P x| ≤
      |(φ x)⁻¹| * ‖(Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ • weightedEmpProc P φ (n + 1) ω‖ :=
    fun n x => by
      have h1 := congrFun (hrep n) x
      rw [weightedEmbedOf_apply, Pi.sub_apply] at h1
      have key := (isBoundedEval_boundedMeasurableEval (volume : Measure ℝ)).abs_le
        ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ • weightedEmpProc P φ (n + 1) ω) x
      rw [← h1, abs_mul]
      exact mul_le_mul_of_nonneg_left key (abs_nonneg _)
  refine ⟨fun n => (measurable_empiricalCDF (n + 1) ω).aestronglyMeasurable,
    fun n => integrable_distortion_sub_of_abs_sub_le hg hw
      (monotone_cdf P).measurable.aestronglyMeasurable hF
      (measurable_empiricalCDF (n + 1) ω).aestronglyMeasurable (hb n), ?_⟩
  filter_upwards [hω] with x hx
  exact hx.comp (tendsto_add_atTop_nat 1)

/-- **The exchangeable bootstrap for Lipschitz distortion risk measures, in outer probability,
with the limit `N(0, σ_F²)`** (the in-outer-probability form of Beutner and Zähle (2018),
Theorem 1, (5), p. 3, scheme S2 for general normalized exchangeable weights; BZ16, Corollary 4.2
(iii) with their (25)). Under the hypotheses of `distortionOfCDF_empiricalCDF_bootstrap_asymVar`
and exchangeable weight laws satisfying the library's (3.7.8) with `n⁻¹ ∑ (wᵢ − w̄)² → 1` in
probability, `P*(d_BL(Q_n ∘ (√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ)))⁻¹, N(0, σ_F²)) > ε) → 0`, the limit of
`√n (ρ_g(𝔽ₙ) − ρ_g(F))` (`distortionOfCDF_empiricalCDF_weakConv_asymVar`). -/
theorem distortionOfCDF_empiricalCDF_exchBootstrap_asymVar {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hd : ∀ᵐ x, DifferentiableAt ℝ g (cdf P x))
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * M)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0))
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - 1|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
      dBL ((Q n).map fun w => Real.sqrt n *
        (distortionOfCDF g (exchEmpiricalCDF n ω w) - distortionOfCDF g (empiricalCDF n ω)))
        (gaussianReal 0 (distortionAsymVar g (cdf P)).toNNReal)}) atTop (𝓝 0) := by
  have hDon := isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG
  have hX2 := memLp_id_of_weightedIndicator_le P hφ0 hw hG2 hG
  obtain ⟨L, hL, -, -, hstat, hboot⟩ := QuasiHadamardDiff.empiricalCDF_exchBootstrap P
    (fun t => (hφ0 t).ne') hφr hDon hG2 hG
    (quasiHadamardDiff_distortionFunctional_eval (isBoundedEval_boundedMeasurableEval volume) hg
      hw (monotone_cdf P).measurable.aestronglyMeasurable hF
      (hd.mono fun x hx => hx.hasDerivAt) univ univ)
    (fun _ _ => mem_univ _) Q hQ hM hlay hmax hW2 (fun _ _ => ae_of_all _ fun _ => mem_univ _)
    (fun n ω => (measurable_distortionOfCDF_exchEmpiricalCDF hg.continuous n ω).aemeasurable)
  have : IsProbabilityMeasure L := hL
  have heq := hstat.unique (distortionOfCDF_empiricalCDF_weakConv_asymVar P
    (measurable_of_continuousWithinAt_Ioi hφr) hφ0 hDon hg hw hF hd hX2)
  rwa [heq] at hboot

/-- **The exchangeable bootstrap for Lipschitz distortion risk measures, almost surely, with the
limit `N(0, τ² σ_F²)`** (Beutner and Zähle (2018), Theorem 1, (5), p. 3, scheme S2, extended to
every Lipschitz distortion strictly differentiable at `F(x)` for a.e. `x` and to general
exchangeable weights). Under the hypotheses of `distortionOfCDF_empiricalCDF_bootstrap_ae_asymVar`
and exchangeable weight laws satisfying the library's (3.7.8) with `n⁻¹ ∑ (wᵢ − w̄)² → τ²` in
probability, for `P^ℕ`-a.e. data sequence
`d_BL(Q_n ∘ (√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ)))⁻¹, N(0, τ² σ_F²)) → 0`. The bootstrap is consistent for the
limit `N(0, σ_F²)` of `√n (ρ_g(𝔽ₙ) − ρ_g(F))` exactly when `τ² σ_F² = σ_F²`, e.g. for `τ² = 1`. -/
theorem distortionOfCDF_empiricalCDF_exchBootstrap_ae_asymVar {φ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasStrictDerivAt g (d x) (cdf P x))
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * M)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - τ2|}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL ((Q n).map fun w => Real.sqrt n *
      (distortionOfCDF g (exchEmpiricalCDF n ω w) - distortionOfCDF g (empiricalCDF n ω)))
      (gaussianReal 0 (τ2 * distortionAsymVar g (cdf P)).toNNReal)) atTop (𝓝 0) := by
  have hDon := isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG
  have hX2 := memLp_id_of_weightedIndicator_le P hφ0 hw hG2 hG
  have hτ := nonneg_of_tendsto_measure_centredWeights hW2
  have hU := (uniformQuasiHadamardDiff_distortionFunctional_eval
    (isBoundedEval_boundedMeasurableEval volume) hg hw
    (monotone_cdf P).measurable.aestronglyMeasurable hF hd univ univ).uniformQuasiHadamardDirDiff
  have hS := ae_empiricalCDF_succ_mem_distortionSeqs P hφ0 hφr hGm hG2 hG hg hw hF
  have hρm : ∀ n ω, Measurable fun w : Fin n → ℝ => distortionOfCDF g (exchEmpiricalCDF n ω w) :=
    fun n ω => measurable_distortionOfCDF_exchEmpiricalCDF hg.continuous n ω
  obtain ⟨L, hL, -, hconv, hae⟩ := UniformQuasiHadamardDirDiff.empiricalCDF_exchBootstrap_ae P
    (fun t => (hφ0 t).ne') hφr hDon hG2 hG hU hS Q hQ hM hlay hmax hW2
    (fun _ _ _ => mem_univ _) hρm
  obtain ⟨L', hL', -, hconv', hstat, -⟩ := distortionOfCDF_empiricalCDF_bootstrap P hφ0 hφr hGm
    hG2 hG hg hw hF (hd.mono fun _ hx => hx.hasDerivAt)
  have : IsProbabilityMeasure L := hL
  have : IsProbabilityMeasure L' := hL'
  have hLL : L = L' := hconv.unique hconv'
  have hgauss := hstat.unique (distortionOfCDF_empiricalCDF_weakConv_asymVar P
    (measurable_of_continuousWithinAt_Ioi hφr) hφ0 hDon hg hw hF
    (hd.mono fun _ hx => hx.hasDerivAt.differentiableAt) hX2)
  set ρ' : BoundedMeasurable ℝ → ℝ := fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)
    with hρ'
  have hρc : Continuous ρ' := continuousOn_univ.1 hU.continuousOn
  have hlin : ∀ h, ρ' (√τ2 • h) = √τ2 * ρ' h := fun h => by
    simp only [hρ', map_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  have hlim : (L.map fun h => ρ' (√τ2 • h)) =
      gaussianReal 0 (τ2 * distortionAsymVar g (cdf P)).toNNReal := by
    have e : (fun h => ρ' (√τ2 • h)) = (fun y => √τ2 * y) ∘ ρ' := funext hlin
    rw [e, ← Measure.map_map (continuous_const_mul _).measurable hρc.measurable, hLL, hgauss,
      gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt hτ,
      Real.coe_toNNReal _ (distortionAsymVar_nonneg P hg hX2),
      Real.coe_toNNReal _ (mul_nonneg hτ (distortionAsymVar_nonneg P hg hX2))]
  rw [hlim] at hae
  exact hae

/-- **AVaR under exchangeable bootstrap weights** (Beutner and Zähle (2018), Theorem 1, (5),
p. 3, for exchangeable weights): for `0 < p ≤ 1` and `{F = p}` Lebesgue-null, under the weight
hypotheses of `avar_empiricalCDF_bootstrap_ae`, (i) if `n⁻¹ ∑ (wᵢ − w̄)² → 1` in probability, the
conditional law of `√n (AVaR_p(𝔽*ₙ) − AVaR_p(𝔽ₙ))` converges to `N(0, σ_F²)` in outer
probability; (ii) if `n⁻¹ ∑ (wᵢ − w̄)² → τ²`, it converges to `N(0, τ² σ_F²)` almost surely. -/
theorem avar_empiricalCDF_exchBootstrap_asymVar {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    (hw : Integrable fun t => (φ t)⁻¹) (hFp : volume {x | cdf P x = p} = 0)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * M)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - τ2|}) atTop (𝓝 0)) :
    (τ2 = 1 → ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
      dBL ((Q n).map fun w => Real.sqrt n *
        (distortionOfCDF (avarDistortion p) (exchEmpiricalCDF n ω w) -
          distortionOfCDF (avarDistortion p) (empiricalCDF n ω)))
        (gaussianReal 0 (distortionAsymVar (avarDistortion p) (cdf P)).toNNReal)}) atTop
      (𝓝 0)) ∧
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL ((Q n).map fun w => Real.sqrt n *
      (distortionOfCDF (avarDistortion p) (exchEmpiricalCDF n ω w) -
        distortionOfCDF (avarDistortion p) (empiricalCDF n ω)))
      (gaussianReal 0 (τ2 * distortionAsymVar (avarDistortion p) (cdf P)).toNNReal)) atTop
      (𝓝 0) := by
  have hg := lipschitzWith_avarDistortion hp
  have hF := integrable_distortion_cdf_sub_of_weightedIndicator_le P hφ0 hw hG2 hG hg
    (by simp [avarDistortion]) (min_eq_right ((one_le_div hp).2 hp1))
  have hae := measure_eq_zero_iff_ae_notMem.1 hFp
  refine ⟨fun hτ => ?_, distortionOfCDF_empiricalCDF_exchBootstrap_ae_asymVar P hφ0 hφr hGm hG2
    hG hg hw hF (hae.mono fun _ hx => hasStrictDerivAt_avarDistortion hp hx) Q hQ hM hlay hmax
    hW2⟩
  subst hτ
  exact distortionOfCDF_empiricalCDF_exchBootstrap_asymVar P hφ0 hφr hGm hG2 hG hg hw hF
    (hae.mono fun _ hx => (hasDerivAt_avarDistortion hp hx).differentiableAt) Q hQ hM hlay hmax
    hW2

/-- **The Bayesian bootstrap for AVaR** (Beutner and Zähle (2018), Theorem 1, (5), p. 3, scheme
S2; Beutner and Zähle (2016), Theorem 5.2 (b), p. 1195, with Corollary 4.2): weights
`Wᵢ = Yᵢ/Ȳ` (`bayesWeightLaw R`) for i.i.d. `Yᵢ ≥ 0` with law `R`, `m = E Y > 0` and
`∫₀^∞ R(Y > t)^{1/2} dt < ∞` (`lorentzNorm R 2 ≠ ∞`), and `τ² = E Y²/m² − 1 = Var Y/m²`. For
`0 < p ≤ 1` with `{F = p}` Lebesgue-null, under the weight hypotheses of
`avar_empiricalCDF_bootstrap_ae`: almost surely the conditional law of
`√n (AVaR_p(𝔽*ₙ) − AVaR_p(𝔽ₙ))` converges to `N(0, τ² σ_F²)`, and, when the standard deviation of
`Y` equals its mean (`E Y² = 2 m²`, BZ's normalization, so `τ² = 1`), to `N(0, σ_F²)` both almost
surely and in outer probability. Here `𝔽*ₙ = exchEmpiricalCDF`, which is `n⁻¹ ∑ Wᵢ 1_{Xᵢ ≤ ·}` when
`Ȳ ≠ 0` (`exchEmpiricalCDF_eq_of_sum_eq`); on `Ȳ = 0` (where `Yᵢ/Ȳ` is undefined) the library's
`bayesWeights` are `0` and `𝔽*ₙ = 𝔽ₙ`. -/
theorem avar_empiricalCDF_bayesBootstrap_asymVar {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    (hw : Integrable fun t => (φ t)⁻¹) (hFp : volume {x | cdf P x = p} = 0)
    (R : Measure ℝ) [IsProbabilityMeasure R] (hR0 : ∀ᵐ y ∂R, 0 ≤ y) (hm : 0 < ∫ x, x ∂R)
    (hR : lorentzNorm R 2 ≠ ∞) :
    (∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL ((bayesWeightLaw R n).map fun w =>
      Real.sqrt n * (distortionOfCDF (avarDistortion p) (exchEmpiricalCDF n ω w) -
        distortionOfCDF (avarDistortion p) (empiricalCDF n ω)))
      (gaussianReal 0 (((∫ x, x ^ 2 ∂R) / (∫ x, x ∂R) ^ 2 - 1) *
        distortionAsymVar (avarDistortion p) (cdf P)).toNNReal)) atTop (𝓝 0)) ∧
    ((∫ x, x ^ 2 ∂R) = 2 * (∫ x, x ∂R) ^ 2 →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL ((bayesWeightLaw R n).map fun w => Real.sqrt n *
          (distortionOfCDF (avarDistortion p) (exchEmpiricalCDF n ω w) -
            distortionOfCDF (avarDistortion p) (empiricalCDF n ω)))
          (gaussianReal 0 (distortionAsymVar (avarDistortion p) (cdf P)).toNNReal)}) atTop
        (𝓝 0)) ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL ((bayesWeightLaw R n).map fun w =>
        Real.sqrt n * (distortionOfCDF (avarDistortion p) (exchEmpiricalCDF n ω w) -
          distortionOfCDF (avarDistortion p) (empiricalCDF n ω)))
        (gaussianReal 0 (distortionAsymVar (avarDistortion p) (cdf P)).toNNReal)) atTop
        (𝓝 0)) := by
  obtain ⟨hQ, M, hM, hlay, hmax, hW2⟩ := bayesWeightLaw_conditions R hR0 hm hR
  have h := avar_empiricalCDF_exchBootstrap_asymVar P hp hp1 hφ0 hφr hGm hG2 hG hw hFp
    (bayesWeightLaw R) hQ hM hlay hmax hW2
  refine ⟨h.2, fun h2 => ?_⟩
  have hτ : (∫ x, x ^ 2 ∂R) / (∫ x, x ∂R) ^ 2 - 1 = 1 := by
    rw [h2, mul_div_assoc, div_self (pow_pos hm 2).ne']
    norm_num
  rw [hτ] at h
  refine ⟨h.1 rfl, ?_⟩
  simpa only [one_mul] using h.2

end ExchDistortion

/-! ### Non-vacuity: the Bayesian bootstrap of `AVaR_{1/2}` under the uniform law -/

section BayesWitness

/-- **Non-degenerate non-vacuity of the Bayesian bootstrap for AVaR**: for the uniform law on
`[0, 1]`, `φ(t) = (1 + |t|)²` (envelope `G = φ`), `p = 1/2` and Rubin's Bayesian bootstrap
(standard exponential `Yᵢ`, so `Wᵢ = Yᵢ/Ȳ` are uniform-Dirichlet weights and `τ² = 1`), every
hypothesis of `avar_empiricalCDF_bayesBootstrap_asymVar` is verified, `σ_F² = 5/48`, and the
conditional law of `√n (AVaR_{1/2}(𝔽*ₙ) − AVaR_{1/2}(𝔽ₙ))` converges to `N(0, 5/48)`, the limit
of `√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F))` (`avar_empiricalCDF_asymVar_unitUniform`), in outer
probability and almost surely. -/
theorem avar_empiricalCDF_bayesBootstrap_unitUniform :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw unitUniform {ω | ε <
      dBL ((bayesWeightLaw (expMeasure 1) n).map fun w => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (exchEmpiricalCDF n ω w) -
          distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
        (gaussianReal 0 (5 / 48 : ℝ).toNNReal)}) atTop (𝓝 0)) ∧
    ∀ᵐ ω ∂canonLaw unitUniform, Tendsto (fun n : ℕ =>
      dBL ((bayesWeightLaw (expMeasure 1) n).map fun w => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (exchEmpiricalCDF n ω w) -
          distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
        (gaussianReal 0 (5 / 48 : ℝ).toNNReal)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨-, hFp⟩ := unitUniform_avar_data
  have h := (avar_empiricalCDF_bayesBootstrap_asymVar unitUniform (by norm_num) (by norm_num)
    hpos (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform
    (abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono) hw hFp (expMeasure 1)
    ae_nonneg_expMeasure_one (by rw [integral_id_expMeasure_one]; norm_num)
    lorentzNorm_expMeasure_one_ne_top).2
    (by rw [integral_sq_expMeasure_one, integral_id_expMeasure_one]; norm_num)
  rw [distortionAsymVar_avar_unitUniform] at h
  exact h

end BayesWitness


/-! ### BZ16, Corollary 4.2 (ii): almost sure bootstrap hypothesis, conclusion in probability -/

section CorollaryTwo

/-- The right-continuous members of `B_m(ℝ)`. -/
def rightContBoundedMeasurable : Set (BoundedMeasurable ℝ) :=
  {h | ∀ s, ContinuousWithinAt (boundedMeasurableEval ℝ h) (Ioi s) s}

theorem abs_boundedMeasurableEval_sub_le (h h' : BoundedMeasurable ℝ) (u : ℝ) :
    |boundedMeasurableEval ℝ h u - boundedMeasurableEval ℝ h' u| ≤ dist h h' := by
  have := abs_apply_le_norm ((h - h' : BoundedMeasurable ℝ) : LInf ℝ) u
  rw [dist_eq_norm]
  simpa [boundedMeasurableEval_apply] using this

/-- `rightContBoundedMeasurable` is closed (uniform limits of right-continuous functions are
right-continuous). -/
theorem isClosed_rightContBoundedMeasurable : IsClosed rightContBoundedMeasurable := by
  refine isClosed_of_closure_subset fun h hh s => ?_
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨h', hh', hd⟩ := Metric.mem_closure_iff.1 hh (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hh' s) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {u} hu hus => ?_⟩
  have h1 := abs_le.1 (abs_boundedMeasurableEval_sub_le h h' u)
  have h2 := abs_le.1 (abs_boundedMeasurableEval_sub_le h h' s)
  have h3 := hδ' hu hus
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- `t ↦ 1_{x ≤ t}` is right-continuous. -/
theorem continuousWithinAt_indicator_Iic (x s : ℝ) :
    ContinuousWithinAt (fun t => (Iic t).indicator (fun _ => (1 : ℝ)) x) (Ioi s) s := by
  by_cases hs : x ≤ s
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun u hu => ?_) ?_
    · exact indicator_of_mem (show x ∈ Iic u from hs.trans (le_of_lt hu)) _
    · exact indicator_of_mem (show x ∈ Iic s from hs) _
  · push Not at hs
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hs)] with u hu
      exact indicator_of_notMem (show x ∉ Iic u from not_le.2 hu) _
    · exact indicator_of_notMem (show x ∉ Iic s from not_le.2 hs) _

/-- `𝔽ₙ` is right-continuous. -/
theorem continuousWithinAt_empiricalCDF (n : ℕ) (ω : ℕ → ℝ) (s : ℝ) :
    ContinuousWithinAt (empiricalCDF n ω) (Ioi s) s := by
  unfold empiricalCDF
  exact continuousWithinAt_const.mul (tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
    continuousWithinAt_indicator_Iic (ω i) s)

/-- `ω ↦ 𝔽ₙ(ω)(t)` is measurable. -/
theorem measurable_empiricalCDF_apply (n : ℕ) (t : ℝ) :
    Measurable fun ω : ℕ → ℝ => empiricalCDF n ω t := by
  unfold empiricalCDF
  exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    (measurable_const.indicator (measurableSet_Iic (a := t))).comp (measurable_pi_apply (i : ℕ)))

/-- **The sup norm on right-continuous members is a supremum over the rationals.** -/
theorem norm_eq_iSup_rat {z : BoundedMeasurable ℝ} (hz : z ∈ rightContBoundedMeasurable) :
    ‖z‖ = ⨆ q : ℚ, |boundedMeasurableEval ℝ z q| := by
  have hb : ∀ s, |boundedMeasurableEval ℝ z s| ≤ ‖z‖ := fun s =>
    abs_apply_le_norm (z : LInf ℝ) s
  have hbq : BddAbove (range fun q : ℚ => |boundedMeasurableEval ℝ z q|) :=
    ⟨‖z‖, by rintro _ ⟨q, rfl⟩; exact hb q⟩
  have hbr : BddAbove (range fun s : ℝ => |boundedMeasurableEval ℝ z s|) :=
    ⟨‖z‖, by rintro _ ⟨s, rfl⟩; exact hb s⟩
  have e : ‖z‖ = ⨆ s : ℝ, |boundedMeasurableEval ℝ z s| := by
    show ‖(z : LInf ℝ)‖ = _
    rw [lp.norm_eq_ciSup]
    rfl
  rw [e]
  refine le_antisymm (ciSup_le fun s => ?_) (ciSup_le fun q => le_ciSup hbr (q : ℝ))
  obtain ⟨q, hq, hqs⟩ := exists_rat_seq_tendsto_of_lt (lt_add_one s)
  have ht : Tendsto (fun m => |boundedMeasurableEval ℝ z (q m)|) atTop
      (𝓝 |boundedMeasurableEval ℝ z s|) :=
    ((hz s).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hq, Eventually.of_forall fun m => (hqs m).1⟩)).abs
  exact le_of_tendsto' ht fun m => le_ciSup hbq (q m)

/-- **Measurability of distances to right-continuous points**: if `Y(ω) ∈ B_m(ℝ)` is
right-continuous for every `ω` and `ω ↦ Y(ω)(q)` is measurable for every rational `q`, then
`ω ↦ ‖Y(ω) − t‖` is measurable for every right-continuous `t`. -/
theorem measurable_dist_of_mem_rightCont {Ω' : Type*} [MeasurableSpace Ω']
    {Y : Ω' → BoundedMeasurable ℝ} (hY : ∀ ω, Y ω ∈ rightContBoundedMeasurable)
    (hYm : ∀ q : ℚ, Measurable fun ω => boundedMeasurableEval ℝ (Y ω) q)
    {t : BoundedMeasurable ℝ} (ht : t ∈ rightContBoundedMeasurable) :
    Measurable fun ω => dist (Y ω) t := by
  have hsub : ∀ ω, Y ω - t ∈ rightContBoundedMeasurable := fun ω s => by
    simp only [map_sub]
    exact (hY ω s).sub (ht s)
  have e : (fun ω => dist (Y ω) t) = fun ω =>
      ⨆ q : ℚ, |boundedMeasurableEval ℝ (Y ω) q - boundedMeasurableEval ℝ t q| := by
    funext ω
    rw [dist_eq_norm, norm_eq_iSup_rat (hsub ω)]
    simp only [map_sub, Pi.sub_apply]
  rw [e]
  exact Measurable.iSup fun q => continuous_abs.measurable.comp ((hYm q).sub_const _)

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- The values of the Efron bootstrap process: `Ẑₙ(t) = φ(t) √n (𝔽*ₙ(t) − 𝔽ₙ(t))`. -/
theorem weightedBootProc_apply {φ G : ℝ → ℝ} (hφ : Measurable φ)
    (hG : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → ℝ)
    (I : Fin n → Fin n) (t : ℝ) :
    boundedMeasurableEval ℝ (weightedBootProc φ n ω I) t = weightedBootProcFun φ n ω I t := by
  rw [boundedMeasurableEval_apply, coe_weightedBootProc hφ hG, lInfPrecomp_apply,
    bootProcLInf_weightedIndicatorFn]

/-- **BZ16, Corollary 4.2 (ii), at the empirical distribution function, for Efron's bootstrap**:
the conclusion of `QuasiHadamardDiff.empiricalCDF_bootstrap` (bootstrap consistency in outer
probability for any quasi-Hadamard differentiable functional with linear derivative, without
uniform differentiability), obtained along BZ16's route: the almost sure bootstrap hypothesis
(f), (21) (their Theorem 5.2 (a); here `exists_weakConv_weightedEmpProc_and_ae_bootstrap`)
with the measurability in (f), and `QuasiHadamardDiff.conditionalDeltaMethod_unifLaw_ae`. The
measurability is verified on the closed set `rightContBoundedMeasurable` of right-continuous
members of `B_m(ℝ)`, which carries the limit `L` (every `φ √n (𝔽ₙ − F)` lies in it, portmanteau)
and on which distances are suprema over the rationals (`measurable_dist_of_mem_rightCont`). -/
theorem QuasiHadamardDiff.empiricalCDF_bootstrap_of_ae {φ : ℝ → ℝ} (hφ0 : ∀ t, φ t ≠ 0)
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
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n =>
          Real.sqrt n * (ρ (bootEmpiricalCDF n ω I) - ρ (empiricalCDF n ω))) (L.map ρ')})
        atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨L, hL, hcpt, hconv, hboot⟩ :=
    exists_weakConv_weightedEmpProc_and_ae_bootstrap P hφr hDon hG2 hG
  have : IsProbabilityMeasure L := hL
  have hB := hDon.1
  have hG' : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨t, rfl⟩ z; exact hG t z
  set RC := rightContBoundedMeasurable with hRC
  have hRCc : IsClosed RC := isClosed_rightContBoundedMeasurable
  -- the limit is carried by the right-continuous functions
  have hZRC : ∀ n ω, weightedEmpProc P φ n ω ∈ RC := fun n ω s => by
    have e : boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) =
        weightedEmpProcFun P φ n ω := funext (weightedEmpProc_apply P hφ hB n ω)
    rw [e]
    exact (hφr s).mul (continuousWithinAt_const.mul ((continuousWithinAt_empiricalCDF n ω s).sub
      (((cdf P).right_continuous s).mono Ioi_subset_Ici_self)))
  have hL1 : L RCᶜ = 0 := by
    have h1 : L RC = 1 := by
      refine le_antisymm prob_le_one ?_
      have := hconv.limsup_measure_le_of_isClosed hRCc
      have e : ∀ n : ℕ, (canonLaw P) {ω | weightedEmpProc P φ n ω ∈ RC} = 1 := fun n => by
        have : {ω | weightedEmpProc P φ n ω ∈ RC} = univ := eq_univ_of_forall (hZRC n)
        rw [this, measure_univ]
      simp only [e, limsup_const] at this
      exact this
    rw [prob_compl_eq_one_sub hRCc.measurableSet, h1, tsub_self]
  have hT : ∀ ρ₀ η : ℝ, 0 < ρ₀ → 0 < η → ∃ k : ℕ, ∃ s : Fin (k + 1) → BoundedMeasurable ℝ,
      (∀ j, s j ∈ RC) ∧ L (⋃ j, Metric.ball (s j) ρ₀)ᶜ ≤ ENNReal.ofReal η := by
    intro ρ₀ η hρ₀ hη
    refine exists_fin_net_measure_compl_le (fun η' hη' => ?_) hρ₀ hη
    obtain ⟨C, hC, hLC⟩ := hcpt η' hη'
    refine ⟨C ∩ RC, hC.inter_right hRCc, inter_subset_right.trans subset_closure, ?_⟩
    rw [compl_inter]
    exact (measure_union_le _ _).trans (by rw [hL1, add_zero]; exact hLC)
  have hIRC : ∀ n ω (I : Fin n → Fin n), weightedBootProc φ n ω I ∈ RC := fun n ω I s => by
    have e : boundedMeasurableEval ℝ (weightedBootProc φ n ω I) = weightedBootProcFun φ n ω I :=
      funext (weightedBootProc_apply hφ hG' n ω I)
    rw [e]
    exact (hφr s).mul (continuousWithinAt_const.mul
      ((continuousWithinAt_empiricalCDF n _ s).sub (continuousWithinAt_empiricalCDF n ω s)))
  have hdist : ∀ᶠ n in atTop, ∀ I : Fin n → Fin n, ∀ t ∈ RC,
      Measurable fun ω => dist (weightedBootProc φ n ω I) t := by
    refine Eventually.of_forall fun n I t ht => measurable_dist_of_mem_rightCont
      (fun ω => hIRC n ω I) (fun q => ?_) ht
    simp only [weightedBootProc_apply hφ hG', weightedBootProcFun, bootEmpiricalCDF_apply]
    refine measurable_const.mul (measurable_const.mul (Measurable.sub ?_
      (measurable_empiricalCDF_apply n q)))
    exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun j _ =>
      (measurable_const.indicator (measurableSet_Iic (a := (q : ℝ)))).comp
        (measurable_pi_apply (I j : ℕ)))
  have hcont : Continuous ρ' := continuousOn_univ.1 hρ.continuousOn
  have hcpt' : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ C ⊆ univ ∧ L Cᶜ ≤ ENNReal.ofReal η :=
    fun η hη => let ⟨C, hC, hLC⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hLC⟩
  have hZn : ∀ᶠ n in atTop, ∀ ω, weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
      (weightedEmpProc P φ n ω) = Real.sqrt n • (empiricalCDF n ω - cdf P) :=
    Eventually.of_forall fun n ω => weightedEmbedOf_weightedEmpProc P hφ hφ0 hB n ω
  have : ∀ n, Nonempty (Fin n → Fin n) := fun n => ⟨id⟩
  have key := hρ.conditionalDeltaMethod_unifLaw_ae hcont (fun _ _ _ _ => trivial)
    tendsto_sqrt_natCast_atTop_atTop (μ := canonLaw P) (W := fun n => Fin n → Fin n)
    (Pn := fun n ω => empiricalCDF n ω) (Ph := fun n ω I => bootEmpiricalCDF n ω I)
    (Eventually.of_forall fun n ω => hV n ω) (Eventually.of_forall fun n ω I => hV n _)
    (Zn := weightedEmpProc P φ) (Zh := fun n ω I => weightedBootProc φ n ω I) hZn
    (Eventually.of_forall fun n ω I => weightedEmbedOf_weightedBootProc hφ hφ0 hG' n ω I)
    hconv hcpt' hT hdist hboot
  exact ⟨L, hL, hcpt, hconv, by simpa only [smul_eq_mul] using key⟩

/-- **BZ16, §5.3 item 1), along their route**: the concave distortion risk measures of
`distortionOfCDF_empiricalCDF_concave_bootstrap` (possibly with unbounded derivative at `0`, so
without uniform differentiability), with Efron's bootstrap consistency obtained from the almost
sure hypothesis (f) and Corollary 4.2 (ii) (`QuasiHadamardDiff.empiricalCDF_bootstrap_of_ae`),
as in BZ16, pp. 1200–1201. -/
theorem distortionOfCDF_empiricalCDF_concave_bootstrap_of_ae {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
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
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
          (distortionOfCDF g (bootEmpiricalCDF n ω I) - distortionOfCDF g (empiricalCDF n ω)))
          (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) :=
  QuasiHadamardDiff.empiricalCDF_bootstrap_of_ae P (fun t => (hφ0 t).ne') hφr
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

end CorollaryTwo

end EmpiricalProcess
