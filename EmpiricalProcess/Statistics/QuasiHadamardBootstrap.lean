/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuasiHadamard

/-!
# The bootstrap delta method for quasi-Hadamard differentiable maps, and examples

E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard
differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16), and *A modified
functional delta method and its application to the estimation of risk functionals*,
J. Multivariate Anal. 101 (2010), 2452–2463 (BZ10). Encodings as in `Statistics/QuasiHadamard.lean`.

## Main declarations

* `QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive` — BZ16, Theorem 3.1 (ii)–(iii) in
  general form: a quasi-Hadamard directional derivative that is continuous on `E₀` and additive
  on a tangent set `C₀` closed under addition (no linearity, no subspace, `0 ∈ C₀` not needed),
  through `HadamardDirDiff.standardBootstrap_of_additive`; `QuasiHadamardTwoSidedDiff` and
  `QuasiHadamardDiff` versions `QuasiHadamardTwoSidedDiff.conditionalDeltaMethod_of_additive`,
  `QuasiHadamardDiff.conditionalDeltaMethod_of_continuous`. For general bootstrap weights (any
  weight law on any measurable space, as in
  `HadamardDirDiff.standardBootstrap_of_additive_weights`):
  `QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive_weights`.
* `QuasiHadamardDirDiff.conditionalDeltaMethod` — BZ16, Theorem 3.1 (ii)–(iii) (pp. 1188–1189),
  in outer probability, in the library's bootstrap model (uniform weights on a finite set `W_n`,
  as in `HadamardDiff.conditionalDeltaMethod`): a quasi-Hadamard *directionally* differentiable
  map whose derivative is a continuous linear map on `E₀` transfers bootstrap consistency in
  outer probability (BZ16, Definitions 2.2 and 2.3). `QuasiHadamardDiff.conditionalDeltaMethod`
  is the same for the two-sided notion. Both are special cases of the `_of_additive` form.
* Examples (BZ10, §2; the library's own instances):
  - `weightedEmbed`, `weightedIntegral`: for an integrable weight `w`, the space `C_w` of
    increments `V = w g` with `g` bounded continuous, normed by `‖V/w‖_∞ = ‖g‖_∞` (BZ10, p. 2454:
    `C_λ` with `‖V‖_λ = ‖V φ_λ‖_∞`, `w = 1/φ_λ`), and the continuous linear functional
    `g ↦ ∫ w g`.
  - `meanOfCDF` (the mean `∫ (1_{t ≥ 0} − F(t)) dt` of a distribution function `F`) and
    `quasiHadamardDiff_meanOfCDF`: the mean is quasi-Hadamard differentiable at every `F` with
    finite mean, tangentially to `C_w⟨C_w⟩`, for every integrable `w`, with derivative
    `g ↦ −∫ w g` (the case `g = id` of BZ10, Theorem 2.2, p. 2454);
    `quasiHadamardDiff_meanOfCDF_polyWeight` is the case `w = (1 + |t|)^{−λ}`, `λ > 1`, of BZ10.
  - `not_hadamardDirDiff_meanOfCDF_bcf` and `quasiHadamardDiff_meanOfCDF_bcf`: on the space
    `ℝ →ᵇ ℝ` with the sup norm, `v ↦ meanOfCDF (F + v)` (domain: integrable `v`) is not even
    Hadamard *directionally* differentiable at `0`, tangentially to `{0}`, but it is
    quasi-Hadamard differentiable at `0` along `g ↦ w g` (`polyWeightBCF`): the converse of
    `HadamardDirDiff.quasiHadamardDirDiff` fails. This is the phenomenon behind BZ10,
    pp. 2453–2455, but not their statement: the perturbations `F + t_n h_n` used here are not
    distribution functions, and the failure for a domain of distribution functions is not
    formalized.
  - `quasiHadamardDirDiff_max_meanOfCDF` and `not_quasiHadamardTwoSidedDiff_max_meanOfCDF`: the
    positive part of the mean at a mean-zero `F` is quasi-Hadamard directionally differentiable
    with the nonlinear derivative `g ↦ max(−∫ w g, 0)`, and is not quasi-Hadamard differentiable
    in the two-sided sense of BZ10 (hence not `QuasiHadamardDiff`,
    `not_quasiHadamardDiff_max_meanOfCDF`) for any candidate derivative.
* Application to the empirical distribution function with Efron's bootstrap (BZ16,
  Corollary 4.2 with Theorem 5.2 (a)), including distortion risk measures and AVaR:
  `Literature/DistortionBootstrap.lean` (`QuasiHadamardDiff.empiricalCDF_bootstrap`).

## Deviations and what is not formalized

* As in `HadamardDiff.conditionalDeltaMethod`: the bootstrap is the library's model (finite
  uniform weights; general weight laws in
  `QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive_weights`, which needs measurability
  of `w ↦ Ẑ_n(ω, w)` and `w ↦ φ(P̂_n(ω, w))` for each `ω`, in place of BZ16's (b), (e)),
  conditional weak convergence is convergence of `d_BL`, the conclusion is the
  in-outer-probability statement (BZ16, (17) and assertion (iii)); the derivative is continuous
  on `E₀` and additive on `C₀` (in the special cases `QuasiHadamardDirDiff.conditionalDeltaMethod`
  and `QuasiHadamardDiff.conditionalDeltaMethod`, a continuous linear map on `E₀`, which is
  equivalent to BZ16, Theorem 3.1 (d): a linear extension continuous at the points of the tangent
  subspace is continuous everywhere), apart from measurability; "`ξ` with values in a separable
  `E₀`" is used as "the limit is concentrated on compacts inside the tangent set `C₀`"; only
  `r_n → ∞`, and the representation and domain conditions are required for all large `n` only. The
  hypotheses (b), (e) (measurability) are not needed with outer probabilities.
* BZ16, Theorem 3.1 (ii) under the almost-sure bootstrap hypothesis (f) (BZ16, p. 1189, note that
  it is unclear whether (f) implies (f′)) is in `Statistics/QuasiHadamardBootstrapAE.lean`
  (`QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive_weights_ae`): (f) implies (f′) under
  the joint measurability of (f), in the form of measurable distances to the points of a set
  with finite nets carrying the limit, and Borel a.e.-measurable sections
  (`tendsto_measure_dBL_of_ae_tendsto`).
* **Directional derivatives.** BZ16 use linearity of the derivative in the step (39) (stated on p.
  1204, linearity invoked on p. 1205). Without linearity the conclusion fails in general: Fang and
  Santos (2019), Theorem 3.1, show that consistency of the standard bootstrap forces the derivative
  to be linear on the support of the limit (only the key step of that converse, without the Gaussian
  step, is formalized: `HadamardDirDiff.map_translate_eq_of_standardBootstrap`). What holds for a
  general directional derivative is the unconditional delta method
  (`QuasiHadamardDirDiff.deltaMethod`); the bootstrap theorem here accepts a directional
  quasi-Hadamard derivative provided it is continuous on `E₀` and additive on the tangent set
  (`QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive`); homogeneity is not needed.
* The examples use bounded *continuous* `g` (BZ10's tangent set `C_λ` of continuous functions),
  so the increments `h_n` in the definition range over `C_λ` rather than over the càdlàg space
  `D_λ` of BZ10. That the mean of a law with finite first moment equals `meanOfCDF` of its
  distribution function is standard and not formalized. Distortion functionals with a nonlinear
  distortion `g` (BZ10, Theorem 2.2 in general; Krätschmer, Schied and Zähle (2015), Theorem 2.7)
  and AVaR are in `Statistics/DistortionFunctional.lean`, for Lipschitz `g`; concave,
  possibly non-Lipschitz `g` (KSZ15, Theorem 2.7) is in `Literature/QuasiHadamardRisk.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

section Bootstrap

variable {V E₀ F : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **The bootstrap delta method for quasi-Hadamard directionally differentiable maps with an
additive derivative** (the general form of Beutner and Zähle (2016), Theorem 3.1 (ii)–(iii),
pp. 1188–1189, in outer probability). Model as in `QuasiHadamardDirDiff.conditionalDeltaMethod`.
Hypotheses: `φ` is quasi-Hadamard directionally differentiable at `P` tangentially to `C₀`
(BZ16's `C₀⟨V₀⟩`, with `V₀` encoded by `E₀` and `ι`; Definition C.3: increments `ε_n > 0`) with a
derivative `φ'` continuous on `E₀` and additive on `C₀`, where `C₀ + C₀ ⊆ C₀`; `r_n → ∞`; for all
large `n`, `P_n, P̂_n ∈ V_φ`, `r_n(P_n − P) = ι(Z_n)` and `r_n(P̂_n − P_n) = ι(Ẑ_n)`; `Z_n ⇝ L` with
`L` concentrated on compacts inside `C₀`; `P*(d_BL(law_M Ẑ_n, L) > ε) → 0`. Conclusion:
`P*(d_BL(law_M r_n(φ(P̂_n) − φ(P_n)), L ∘ φ'⁻¹) > ε) → 0`.

Generality. BZ16 assume (c)–(d) a quasi-Hadamard derivative on a subspace `C₀` with a continuous
*linear* extension to `E₀`, and use linearity in step (39), pp. 1204–1205. Here neither homogeneity
nor linearity off `C₀` is needed: additivity on `C₀` and continuity suffice, and `C₀` need only
be closed under addition (e.g. a convex cone). Limitation: `φ'` must be continuous on all of
`E₀`, not only on `C₀` (BZ16 (d) ask for a continuous linear extension; a continuous extension
of a map continuous on `C₀` is not constructed here). By Fang and Santos (2019),
Theorem 3.1, some such additivity is necessary for consistency of the standard bootstrap.

Proof: the pull-back `x ↦ φ(P + ι x)` is Hadamard directionally differentiable at `0`
tangentially to `C₀` (`quasiHadamardDirDiff_iff_hadamardDirDiff`), and, after shifting the index
past the finitely many exceptional `n`, `HadamardDirDiff.standardBootstrap_of_additive` applies
to `r_n⁻¹ Z_n` and `r_n⁻¹ (Z_n + Ẑ_n)`. -/
theorem QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive {φ : V → F} {Vφ : Set V}
    {P : V} {ι : E₀ →ₗ[ℝ] V} {C₀ : Set E₀} {φ' : E₀ → F}
    (hφ : QuasiHadamardDirDiff φ Vφ P ι C₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ C₀, ∀ y ∈ C₀, x + y ∈ C₀)
    (hlin : ∀ x ∈ C₀, ∀ y ∈ C₀, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → V} {Ph : ∀ n, Ω n → W n → V}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Vφ) (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Vφ)
    {Zn : ∀ n, Ω n → E₀} {Zh : ∀ n, Ω n → W n → E₀}
    (hZn : ∀ᶠ n in atTop, ∀ ω, ι (Zn n ω) = r n • (Pn n ω - P))
    (hZh : ∀ᶠ n in atTop, ∀ ω w, ι (Zh n ω w) = r n • (Ph n ω w - Pn n ω)) {L : Measure E₀}
    (hconv : WeakConv μ Zn atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => Zh n ω w) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) := by
  have hψ := quasiHadamardDirDiff_iff_hadamardDirDiff.1 hφ
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hr.eventually_gt_atTop 0).and (hPn.and (hPh.and (hZn.and hZh))))
  have hr0 : ∀ n, 0 < r (n + N) := fun n => (hN (n + N) (by omega)).1
  have e1 : ∀ n ω, P + ι ((r (n + N))⁻¹ • Zn (n + N) ω) = Pn (n + N) ω := fun n ω => by
    rw [map_smul, (hN (n + N) (by omega)).2.2.2.1 ω, inv_smul_smul₀ (hr0 n).ne',
      add_sub_cancel]
  have e2 : ∀ n ω w, P + ι ((r (n + N))⁻¹ • (Zn (n + N) ω + Zh (n + N) ω w)) =
      Ph (n + N) ω w := fun n ω w => by
    rw [map_smul, map_add, (hN (n + N) (by omega)).2.2.2.1 ω,
      (hN (n + N) (by omega)).2.2.2.2 ω w, ← smul_add, sub_add_sub_cancel',
      inv_smul_smul₀ (hr0 n).ne', add_sub_cancel]
  have e3 : ∀ n ω, r (n + N) • ((r (n + N))⁻¹ • Zn (n + N) ω - 0) = Zn (n + N) ω :=
    fun n ω => by rw [sub_zero, smul_inv_smul₀ (hr0 n).ne']
  have e4 : ∀ n ω w, r (n + N) • ((r (n + N))⁻¹ • (Zn (n + N) ω + Zh (n + N) ω w) -
      (r (n + N))⁻¹ • Zn (n + N) ω) = Zh (n + N) ω w :=
    fun n ω w => by rw [← smul_sub, add_sub_cancel_left, smul_inv_smul₀ (hr0 n).ne']
  have key := hψ.standardBootstrap_of_additive hφ' hadd hlin (Ω := fun n => Ω (n + N))
    (μ := fun n => μ (n + N)) (W := fun n => W (n + N))
    (Pn := fun n ω => (r (n + N))⁻¹ • Zn (n + N) ω)
    (Ph := fun n ω w => (r (n + N))⁻¹ • (Zn (n + N) ω + Zh (n + N) ω w))
    ((tendsto_add_atTop_iff_nat N).2 hr)
    (Eventually.of_forall fun n ω => by
      simp only [mem_ofPred_eq, e1]; exact (hN (n + N) (by omega)).2.1 ω)
    (Eventually.of_forall fun n ω w => by
      simp only [mem_ofPred_eq, e2]; exact (hN (n + N) (by omega)).2.2.1 ω w)
    (by simpa only [e3] using (weakConv_shift_iff N).2 hconv) hcpt
    (fun ε hε => by simpa only [e4] using (tendsto_add_atTop_iff_nat N).2 (hboot ε hε))
  intro ε hε
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  simpa only [e1, e2] using key ε hε

/-- **The bootstrap delta method for quasi-Hadamard directionally differentiable maps with an
additive derivative, general bootstrap weights** (the general form of Beutner and Zähle (2016),
Theorem 3.1 (ii)–(iii), pp. 1188–1189, in outer probability, whose bootstrap `P̂_n` is built from
the data and arbitrary weights). Model as in
`HadamardDirDiff.standardBootstrap_of_additive_weights`: the weights live on a measurable space
`W_n` with a probability law `ξ_n`, and conditional laws given the data `ω` are push-forwards of
`ξ_n`. Hypotheses as in `QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive`, except that
`P̂_n(ω, w) ∈ V_φ` and the representation `r_n(P̂_n − P_n) = ι(Ẑ_n)` are needed only for
`ξ_n`-almost every `w`, the bootstrap consistency is
`P*(d_BL(ξ_n ∘ Ẑ_n(ω, ·)⁻¹, L) > ε) → 0`, and, for all large `n` and every `ω`, `w ↦ Ẑ_n(ω, w)`
and `w ↦ φ(P̂_n(ω, w))` are `ξ_n`-a.e. measurable (BZ16's measurability conditions (b), (e) are
replaced by these). Conclusion:
`P*(d_BL(ξ_n ∘ (r_n(φ(P̂_n) − φ(P_n)))⁻¹, L ∘ φ'⁻¹) > ε) → 0`. Proof: as for the uniform-weight
form, through `HadamardDirDiff.standardBootstrap_of_additive_weights`. -/
theorem QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive_weights {φ : V → F}
    {Vφ : Set V} {P : V} {ι : E₀ →ₗ[ℝ] V} {C₀ : Set E₀} {φ' : E₀ → F}
    (hφ : QuasiHadamardDirDiff φ Vφ P ι C₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ C₀, ∀ y ∈ C₀, x + y ∈ C₀)
    (hlin : ∀ x ∈ C₀, ∀ y ∈ C₀, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ∀ n, Ω n → V} {Ph : ∀ n, Ω n → W n → V}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Vφ) (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂ξ n, Ph n ω w ∈ Vφ)
    {Zn : ∀ n, Ω n → E₀} {Zh : ∀ n, Ω n → W n → E₀}
    (hZn : ∀ᶠ n in atTop, ∀ ω, ι (Zn n ω) = r n • (Pn n ω - P))
    (hZh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂ξ n, ι (Zh n ω w) = r n • (Ph n ω w - Pn n ω))
    (hZhm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Zh n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φ (Ph n ω w)) (ξ n)) {L : Measure E₀}
    (hconv : WeakConv μ Zn atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => Zh n ω w) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop
      (𝓝 0) := by
  have hψ := quasiHadamardDirDiff_iff_hadamardDirDiff.1 hφ
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hr.eventually_gt_atTop 0).and
    (hPn.and (hPh.and (hZn.and (hZh.and (hZhm.and hφm))))))
  have hr0 : ∀ n, 0 < r (n + N) := fun n => (hN (n + N) (by omega)).1
  have e1 : ∀ n ω, P + ι ((r (n + N))⁻¹ • Zn (n + N) ω) = Pn (n + N) ω := fun n ω => by
    rw [map_smul, (hN (n + N) (by omega)).2.2.2.1 ω, inv_smul_smul₀ (hr0 n).ne',
      add_sub_cancel]
  have e2 : ∀ n ω, ∀ᵐ w ∂ξ (n + N), P + ι ((r (n + N))⁻¹ • (Zn (n + N) ω + Zh (n + N) ω w)) =
      Ph (n + N) ω w := fun n ω => by
    filter_upwards [(hN (n + N) (by omega)).2.2.2.2.1 ω] with w hw
    rw [map_smul, map_add, (hN (n + N) (by omega)).2.2.2.1 ω, hw, ← smul_add,
      sub_add_sub_cancel', inv_smul_smul₀ (hr0 n).ne', add_sub_cancel]
  have e3 : ∀ n ω, r (n + N) • ((r (n + N))⁻¹ • Zn (n + N) ω - 0) = Zn (n + N) ω :=
    fun n ω => by rw [sub_zero, smul_inv_smul₀ (hr0 n).ne']
  have e4 : ∀ n ω w, r (n + N) • ((r (n + N))⁻¹ • (Zn (n + N) ω + Zh (n + N) ω w) -
      (r (n + N))⁻¹ • Zn (n + N) ω) = Zh (n + N) ω w :=
    fun n ω w => by rw [← smul_sub, add_sub_cancel_left, smul_inv_smul₀ (hr0 n).ne']
  have key := hψ.standardBootstrap_of_additive_weights hφ' hadd hlin (Ω := fun n => Ω (n + N))
    (μ := fun n => μ (n + N)) (W := fun n => W (n + N)) (ξ := fun n => ξ (n + N))
    (Pn := fun n ω => (r (n + N))⁻¹ • Zn (n + N) ω)
    (Ph := fun n ω w => (r (n + N))⁻¹ • (Zn (n + N) ω + Zh (n + N) ω w))
    ((tendsto_add_atTop_iff_nat N).2 hr)
    (Eventually.of_forall fun n ω => by
      simp only [mem_ofPred_eq, e1]; exact (hN (n + N) (by omega)).2.1 ω)
    (Eventually.of_forall fun n ω => by
      filter_upwards [(hN (n + N) (by omega)).2.2.1 ω, e2 n ω] with w hw he
      simp only [he]; exact hw)
    (Eventually.of_forall fun n ω =>
      (show Continuous fun z : E₀ => (r (n + N))⁻¹ • (Zn (n + N) ω + z) by
        fun_prop).measurable.comp_aemeasurable ((hN (n + N) (by omega)).2.2.2.2.2.1 ω))
    (Eventually.of_forall fun n ω => ((hN (n + N) (by omega)).2.2.2.2.2.2 ω).congr
      ((e2 n ω).mono fun w hw => by simp only [hw]))
    (by simpa only [e3] using (weakConv_shift_iff N).2 hconv) hcpt
    (fun ε hε => by simpa only [e4] using (tendsto_add_atTop_iff_nat N).2 (hboot ε hε))
  intro ε hε
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hmap : ∀ n ω, (ξ (n + N)).map (fun w => r (n + N) •
      ((fun x => φ (P + ι x)) ((r (n + N))⁻¹ • (Zn (n + N) ω + Zh (n + N) ω w)) -
        (fun x => φ (P + ι x)) ((r (n + N))⁻¹ • Zn (n + N) ω))) =
      (ξ (n + N)).map (fun w => r (n + N) • (φ (Ph (n + N) ω w) - φ (Pn (n + N) ω))) :=
    fun n ω => Measure.map_congr ((e2 n ω).mono fun w hw => by simp only [hw, e1])
  simpa only [hmap] using key ε hε

/-- **The bootstrap delta method for quasi-Hadamard differentiable maps** (Beutner and Zähle
(2016), Theorem 3.1 (ii)–(iii), pp. 1188–1189, in outer probability). Model: the data live on
`Ω_n`; given the data `ω`, the bootstrap weights are uniform on a finite nonempty set `W_n`, so
the conditional law of `r_n(P̂_n − P_n)` is `unifLaw fun w => r_n(P̂_n(ω, w) − P_n(ω))`
(see `HadamardDiff.conditionalDeltaMethod`). Hypotheses: (c)–(d) `φ` is quasi-Hadamard
directionally differentiable at `P` tangentially to the subspace `C₀` of `E₀` (Definition C.3:
increments `ε_n > 0`), with a derivative that is a continuous linear map on `E₀` (equivalent to
BZ16's (d), a linear extension continuous at the points of the tangent subspace, since a linear
map continuous at one point is continuous); for all large `n`, `P_n, P̂_n ∈ V_φ`;
(a) `r_n(P_n − P) = ι(Z_n)` for all large `n`, with `Z_n ⇝ L` and `L` concentrated on compacts
inside `C₀`; (f′) `r_n(P̂_n − P_n) = ι(Ẑ_n)` for all large `n` and `P̂_n` is a bootstrap version
in outer probability (BZ16, Definition 2.2, (6)): `P*(d_BL(law_M Ẑ_n, L) > ε) → 0`. Conclusion:
`f(P̂_n)` is a bootstrap version in probability of `f(P_n)` (BZ16, Definition 2.3, (9), and
(17)), in outer probability: `P*(d_BL(law_M r_n(φ(P̂_n) − φ(P_n)), L ∘ φ'⁻¹) > ε) → 0`.

Only `r_n → ∞` is assumed (BZ16: `a_n > 0`, `a_n → ∞`). Deviations: see the module docstring.
The special case (a subspace `C₀`, a continuous linear derivative) of
`QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive`. -/
theorem QuasiHadamardDirDiff.conditionalDeltaMethod {φ : V → F} {Vφ : Set V} {P : V}
    {ι : E₀ →ₗ[ℝ] V} {C₀ : Submodule ℝ E₀} {φ' : E₀ →L[ℝ] F}
    (hφ : QuasiHadamardDirDiff φ Vφ P ι C₀ φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → V} {Ph : ∀ n, Ω n → W n → V}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Vφ) (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Vφ)
    {Zn : ∀ n, Ω n → E₀} {Zh : ∀ n, Ω n → W n → E₀}
    (hZn : ∀ᶠ n in atTop, ∀ ω, ι (Zn n ω) = r n • (Pn n ω - P))
    (hZh : ∀ᶠ n in atTop, ∀ ω w, ι (Zh n ω w) = r n • (Ph n ω w - Pn n ω)) {L : Measure E₀}
    (hconv : WeakConv μ Zn atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (C₀ : Set E₀) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => Zh n ω w) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.conditionalDeltaMethod_of_additive φ'.continuous
    (fun _ hx _ hy => C₀.add_mem hx hy) (fun x _ y _ => map_add φ' x y) hr hPn hPh hZn hZh hconv
    hcpt hboot

/-- **The bootstrap delta method** (Beutner and Zähle (2016), Theorem 3.1 (ii)–(iii);
Definitions 2.2–2.3) for the two-sided notion `QuasiHadamardDiff`; see
`QuasiHadamardDirDiff.conditionalDeltaMethod`. -/
theorem QuasiHadamardDiff.conditionalDeltaMethod {φ : V → F} {Vφ : Set V} {P : V}
    {ι : E₀ →ₗ[ℝ] V} {C₀ : Submodule ℝ E₀} {φ' : E₀ →L[ℝ] F}
    (hφ : QuasiHadamardDiff φ Vφ P ι C₀ φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → V} {Ph : ∀ n, Ω n → W n → V}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Vφ) (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Vφ)
    {Zn : ∀ n, Ω n → E₀} {Zh : ∀ n, Ω n → W n → E₀}
    (hZn : ∀ᶠ n in atTop, ∀ ω, ι (Zn n ω) = r n • (Pn n ω - P))
    (hZh : ∀ᶠ n in atTop, ∀ ω w, ι (Zh n ω w) = r n • (Ph n ω w - Pn n ω)) {L : Measure E₀}
    (hconv : WeakConv μ Zn atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (C₀ : Set E₀) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => Zh n ω w) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.quasiHadamardDirDiff.conditionalDeltaMethod hr hPn hPh hZn hZh hconv hcpt hboot

/-- **The bootstrap delta method** (Beutner and Zähle (2016), Theorem 3.1 (ii)–(iii)) for the
two-sided notion of Beutner and Zähle (2010), `QuasiHadamardTwoSidedDiff` (increments
`h_n ∈ ℝ ∖ {0}`, derivative not necessarily linear), with a derivative continuous on `E₀` and
additive on `C₀`, `C₀ + C₀ ⊆ C₀`; see
`QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive`. -/
theorem QuasiHadamardTwoSidedDiff.conditionalDeltaMethod_of_additive {φ : V → F} {Vφ : Set V}
    {P : V} {ι : E₀ →ₗ[ℝ] V} {C₀ : Set E₀} {φ' : E₀ → F}
    (hφ : QuasiHadamardTwoSidedDiff φ Vφ P ι C₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ C₀, ∀ y ∈ C₀, x + y ∈ C₀)
    (hlin : ∀ x ∈ C₀, ∀ y ∈ C₀, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → V} {Ph : ∀ n, Ω n → W n → V}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Vφ) (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Vφ)
    {Zn : ∀ n, Ω n → E₀} {Zh : ∀ n, Ω n → W n → E₀}
    (hZn : ∀ᶠ n in atTop, ∀ ω, ι (Zn n ω) = r n • (Pn n ω - P))
    (hZh : ∀ᶠ n in atTop, ∀ ω w, ι (Zh n ω w) = r n • (Ph n ω w - Pn n ω)) {L : Measure E₀}
    (hconv : WeakConv μ Zn atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => Zh n ω w) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.quasiHadamardDirDiff.conditionalDeltaMethod_of_additive hφ' hadd hlin hr hPn hPh hZn
    hZh hconv hcpt hboot

/-- **The bootstrap delta method** (Beutner and Zähle (2016), Theorem 3.1 (ii)–(iii)) for
`QuasiHadamardDiff` on a tangent set `C₀` closed under addition, with a derivative that is
merely continuous on `E₀` (its linearity on `C₀` is part of `QuasiHadamardDiff`; no linear
extension to `E₀` is needed); see `QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive`. -/
theorem QuasiHadamardDiff.conditionalDeltaMethod_of_continuous {φ : V → F} {Vφ : Set V}
    {P : V} {ι : E₀ →ₗ[ℝ] V} {C₀ : Set E₀} {φ' : E₀ → F}
    (hφ : QuasiHadamardDiff φ Vφ P ι C₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ C₀, ∀ y ∈ C₀, x + y ∈ C₀) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → V} {Ph : ∀ n, Ω n → W n → V}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Vφ) (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Vφ)
    {Zn : ∀ n, Ω n → E₀} {Zh : ∀ n, Ω n → W n → E₀}
    (hZn : ∀ᶠ n in atTop, ∀ ω, ι (Zn n ω) = r n • (Pn n ω - P))
    (hZh : ∀ᶠ n in atTop, ∀ ω w, ι (Zh n ω w) = r n • (Ph n ω w - Pn n ω)) {L : Measure E₀}
    (hconv : WeakConv μ Zn atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => Zh n ω w) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.quasiHadamardDirDiff.conditionalDeltaMethod_of_additive hφ' hadd hφ.isLinearOn.1 hr hPn
    hPh hZn hZh hconv hcpt hboot

end Bootstrap

section Affine

variable {V E₀ F : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Maps that are affine along `V₀`** (the library's criterion): if
`φ(θ + t ι(x)) − φ(θ) = t A(x)` whenever `θ + t ι(x) ∈ V_φ`, for a continuous linear map
`A : E₀ → F`, then `φ` is quasi-Hadamard differentiable at `θ` tangentially to every `C₀ ⊆ E₀`,
with derivative `A`. No continuity of `φ` on `V` (which carries no norm) is needed: only the
continuity of `A` for the norm of `E₀`. -/
theorem quasiHadamardDiff_of_add_smul {φ : V → F} {Vφ : Set V} {θ : V} {ι : E₀ →ₗ[ℝ] V}
    (C₀ : Set E₀) (A : E₀ →L[ℝ] F)
    (hA : ∀ (t : ℝ) (x : E₀), θ + t • ι x ∈ Vφ → φ (θ + t • ι x) - φ θ = t • A x) :
    QuasiHadamardDiff φ Vφ θ ι C₀ A where
  continuousOn := A.continuous.continuousOn
  isLinearOn := ⟨fun x _ y _ => map_add A x y, fun c x _ => map_smul A c x⟩
  tendsto := by
    intro t h h₀ _ ht _ hh hdom
    refine ((A.continuous.tendsto h₀).comp hh).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [hA _ _ (hdom n), smul_smul, inv_mul_cancel₀ (ht n), one_smul]

end Affine

section Weighted

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {ν : Measure α}

omit [MeasurableSpace α] [OpensMeasurableSpace α] in
/-- The increments `V = w g` with `g` bounded continuous: the linear map `g ↦ w g` from
`(α →ᵇ ℝ, ‖·‖_∞)` into the functions `α → ℝ`. With `w = 1/φ` for a weight `φ ≥ 1` this
encodes the normed subspace `C_φ = {V continuous : ‖V φ‖_∞ < ∞}` of Beutner and Zähle (2010),
p. 2454 (there `φ = φ_λ = (1 + |t|)^λ`), with `‖V‖_φ = ‖g‖_∞`. (The library's encoding.) -/
noncomputable def weightedEmbed (w : α → ℝ) : (α →ᵇ ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun g x := w x * g x
  map_add' g h := by
    funext x
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add]
  map_smul' c g := by
    funext x
    simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    ring

omit [MeasurableSpace α] [OpensMeasurableSpace α] in
theorem weightedEmbed_apply (w : α → ℝ) (g : α →ᵇ ℝ) (x : α) :
    weightedEmbed w g x = w x * g x := rfl

/-- For an integrable weight `w`, every increment `w g` is integrable. -/
theorem integrable_weightedEmbed {w : α → ℝ} (hw : Integrable w ν) (g : α →ᵇ ℝ) :
    Integrable (weightedEmbed w g) ν :=
  hw.mul_bdd g.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => g.norm_coe_le_norm x)

/-- The continuous linear functional `g ↦ ∫ w g dν` on `(α →ᵇ ℝ, ‖·‖_∞)`, of norm at most
`∫ |w| dν` (Beutner and Zähle (2010), proof of Theorem 2.2, p. 2455: `|ρ̇(V)| ≤ M ∫ φ⁻¹ ‖V‖_λ`). -/
noncomputable def weightedIntegral {w : α → ℝ} (hw : Integrable w ν) : (α →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, weightedEmbed w g x ∂ν
      map_add' := fun g h => by
        rw [map_add]
        exact integral_add (integrable_weightedEmbed hw g) (integrable_weightedEmbed hw h)
      map_smul' := fun c g => by
        rw [map_smul]
        exact integral_smul c _ }
    (∫ x, ‖w x‖ ∂ν) fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ x, weightedEmbed w g x ∂ν‖ ≤ ∫ x, ‖w x‖ * ‖g‖ ∂ν := by
            refine norm_integral_le_of_norm_le (hw.norm.mul_const _)
              (Eventually.of_forall fun x => ?_)
            rw [weightedEmbed_apply, norm_mul]
            exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _)
        _ = (∫ x, ‖w x‖ ∂ν) * ‖g‖ := integral_mul_const _ _

theorem weightedIntegral_apply {w : α → ℝ} (hw : Integrable w ν) (g : α →ᵇ ℝ) :
    weightedIntegral hw g = ∫ x, weightedEmbed w g x ∂ν := rfl

end Weighted

section Mean

/-- The mean of a distribution function `F` on `ℝ`, `∫ (1_{t ≥ 0} − F(t)) dt`
(`= ∫_0^∞ (1 − F) − ∫_{−∞}^0 F`), as a map on all functions `ℝ → ℝ` (Bochner integral,
`0` when the integrand is not integrable). This is the distortion functional of Beutner and
Zähle (2010), (1)–(2), p. 2453, with `g = id`, up to sign. (The identification with the mean of
the law of `F` is standard and not formalized.) -/
noncomputable def meanOfCDF (F : ℝ → ℝ) : ℝ :=
  ∫ t, ((Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - F t)

/-- The mean is affine along integrable increments: `meanOfCDF (F + v) = meanOfCDF F − ∫ v`
when `1_{[0,∞)} − F` and `v` are integrable. -/
theorem meanOfCDF_add {F v : ℝ → ℝ}
    (hF : Integrable (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - F t))
    (hv : Integrable v) : meanOfCDF (F + v) = meanOfCDF F - ∫ t, v t := by
  unfold meanOfCDF
  rw [← integral_sub hF hv]
  congr 1
  funext t
  simp only [Pi.add_apply]
  ring

/-- **The mean is quasi-Hadamard differentiable** (Beutner and Zähle (2010), Theorem 2.2,
p. 2454, for the distortion `g = id`; generalized from the weight `φ_λ⁻¹ = (1 + |t|)^{−λ}` to any
integrable weight `w`, as BZ10 suggest on p. 2455). For every `F` with `1_{[0,∞)} − F`
integrable (finite mean), `meanOfCDF` is quasi-Hadamard differentiable at `F`, with domain all of
`ℝ → ℝ`, tangentially to `C_w⟨C_w⟩` (`weightedEmbed w`, every tangent set), with the continuous
linear derivative `g ↦ −∫ w g`. -/
theorem quasiHadamardDiff_meanOfCDF {w : ℝ → ℝ} (hw : Integrable w) {F : ℝ → ℝ}
    (hF : Integrable (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - F t))
    (C₀ : Set (ℝ →ᵇ ℝ)) :
    QuasiHadamardDiff meanOfCDF univ F (weightedEmbed w) C₀ ⇑(-weightedIntegral hw) := by
  refine quasiHadamardDiff_of_add_smul C₀ _ fun t g _ => ?_
  rw [meanOfCDF_add hF (v := t • weightedEmbed w g) ((integrable_weightedEmbed hw g).smul t)]
  simp only [Pi.smul_apply, neg_apply, weightedIntegral_apply, smul_eq_mul]
  rw [integral_const_mul]
  ring

/-- The polynomial weight `(1 + |t|)^{−λ}` of Beutner and Zähle (2010), p. 2454
(`φ_λ(t) = (1 + |t|)^λ`), is integrable for `λ > 1`. -/
theorem integrable_polyWeight {lam : ℝ} (hlam : 1 < lam) :
    Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-lam)) :=
  integrable_one_add_norm (E := ℝ) (by simpa using hlam)

/-- **Beutner and Zähle (2010), Theorem 2.2** (p. 2454) for the mean (`g = id`, which satisfies
(a) and (b)), with their weight `φ_λ = (1 + |t|)^λ`, `λ > 1`: the mean is quasi-Hadamard
differentiable at every `F` with finite mean tangentially to `C_λ⟨C_λ⟩`, with derivative
`V ↦ −∫ V(t) dt`, here `g ↦ −∫ (1 + |t|)^{−λ} g(t) dt`. (BZ10's display (8) has `+∫ g′(F) V` with
their sign convention `ρ_g = −∫ x dg(F(x))`, the negative of the mean.) -/
theorem quasiHadamardDiff_meanOfCDF_polyWeight {lam : ℝ} (hlam : 1 < lam) {F : ℝ → ℝ}
    (hF : Integrable (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - F t)) :
    QuasiHadamardDiff meanOfCDF univ F (weightedEmbed fun t : ℝ => (1 + ‖t‖) ^ (-lam)) univ
      ⇑(-weightedIntegral (integrable_polyWeight hlam)) :=
  quasiHadamardDiff_meanOfCDF (integrable_polyWeight hlam) hF univ

/-- **The mean along bounded continuous perturbations is not Hadamard differentiable for the sup
norm** (the library's example of the phenomenon behind Beutner and Zähle (2010), pp. 2453–2455:
the classical functional delta method does "not cover the simplest L-statistic: the sample
mean"). For every `F` with finite mean, the map `v ↦ meanOfCDF (F + v)` on the bounded
continuous functions with the sup norm, with domain the integrable `v`, is not Hadamard
directionally differentiable at `0` even tangentially to `{0}`, for any candidate derivative:
along `t_n = 1/(n+1)` and the Gaussian bumps `h_n(x) = (n+1)^{−1} exp(−π x²/(n+1)⁴)`, which tend
to `0` uniformly, the difference quotients equal `−∫ h_n = −(n+1)`. The perturbed functions
`F + t_n h_n` are not distribution functions, so this is not BZ10's statement for a domain of
distribution functions (which is not formalized). Compare `quasiHadamardDiff_meanOfCDF_bcf`. -/
theorem not_hadamardDirDiff_meanOfCDF_bcf {F : ℝ → ℝ}
    (hF : Integrable (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - F t))
    (φ' : (ℝ →ᵇ ℝ) → ℝ) :
    ¬ HadamardDirDiff (fun v : ℝ →ᵇ ℝ => meanOfCDF (F + v)) {v | Integrable v} 0 {0} φ' := by
  intro hd
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ha
  set b : ℕ → ℝ := fun n => Real.pi / ((n : ℝ) + 1) ^ 4 with hb
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have hb0 : ∀ n, 0 < b n := fun n => by have := Real.pi_pos; positivity
  have hcont : ∀ n, Continuous fun x : ℝ => a n * Real.exp (-b n * x ^ 2) := fun n => by
    fun_prop
  have hbd : ∀ n (x : ℝ), ‖a n * Real.exp (-b n * x ^ 2)‖ ≤ a n := fun n x => by
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (ha0 n) (Real.exp_pos _))]
    refine mul_le_of_le_one_right (ha0 n).le (Real.exp_le_one_iff.2 ?_)
    have := hb0 n
    nlinarith [sq_nonneg x]
  set h : ℕ → ℝ →ᵇ ℝ := fun n =>
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont n) (a n) (hbd n) with hh
  have hcoe : ∀ n (x : ℝ), h n x = a n * Real.exp (-b n * x ^ 2) := fun _ _ => rfl
  have hint : ∀ n, Integrable (h n) := fun n =>
    (integrable_exp_neg_mul_sq (hb0 n)).const_mul (a n)
  have hval : ∀ n, ∫ x, h n x = (n : ℝ) + 1 := fun n => by
    simp only [hcoe]
    rw [integral_const_mul, integral_gaussian, hb]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_div_cancel₀ Real.pi_pos.ne', show ((n : ℝ) + 1) ^ 4 = (((n : ℝ) + 1) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), ha]
    field_simp
  have hh0 : Tendsto h atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (ha0 n).le _
  have hdom : ∀ n, (0 : ℝ →ᵇ ℝ) + a n • h n ∈ {v : ℝ →ᵇ ℝ | Integrable v} := fun n => by
    simp only [zero_add, mem_ofPred_eq, BoundedContinuousFunction.coe_smul]
    exact (hint n).smul (a n)
  have key := hd.tendsto a h 0 (mem_singleton 0) ha0 tendsto_one_div_add_atTop_nhds_zero_nat
    hh0 hdom
  have hq : ∀ n, (a n)⁻¹ • ((fun v : ℝ →ᵇ ℝ => meanOfCDF (F + v)) (0 + a n • h n) -
      (fun v : ℝ →ᵇ ℝ => meanOfCDF (F + v)) 0) = -((n : ℝ) + 1) := fun n => by
    simp only [zero_add, BoundedContinuousFunction.coe_zero, add_zero,
      BoundedContinuousFunction.coe_smul]
    change (a n)⁻¹ • (meanOfCDF (F + fun x => a n • h n x) - meanOfCDF F) = _
    rw [meanOfCDF_add hF (v := fun x => a n • h n x) ((hint n).smul (a n))]
    simp only [smul_eq_mul]
    rw [integral_const_mul, hval, sub_sub_cancel_left, mul_neg, ← mul_assoc,
      inv_mul_cancel₀ (ha0 n).ne', one_mul]
  simp only [hq] at key
  have hbot : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  exact not_tendsto_nhds_of_tendsto_atBot hbot _ key

/-- **The converse of `HadamardDirDiff.quasiHadamardDirDiff` fails on one space** (the library's
example, with `not_hadamardDirDiff_meanOfCDF_bcf`). On `D = (ℝ →ᵇ ℝ, ‖·‖_∞)`, for any bounded
continuous integrable weight `w` and any `F` with finite mean, the map `v ↦ meanOfCDF (F + v)` is
quasi-Hadamard differentiable at `0` (any domain, any tangent set) along the continuous linear map
`ι : g ↦ w g` of `D` into itself, with derivative `g ↦ −∫ w g`; whereas it is not Hadamard
directionally differentiable at `0` for the sup norm of `D`. (`ι` is continuous for the sup norm,
so the norm `‖g‖_∞` of the parameter is stronger than the sup norm `‖w g‖_∞` of the increment.) -/
theorem quasiHadamardDiff_meanOfCDF_bcf {w : ℝ →ᵇ ℝ} (hw : Integrable w) {F : ℝ → ℝ}
    (hF : Integrable (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - F t))
    (Vφ C₀ : Set (ℝ →ᵇ ℝ)) :
    QuasiHadamardDiff (fun v : ℝ →ᵇ ℝ => meanOfCDF (F + v)) Vφ 0
      (ContinuousLinearMap.mul ℝ (ℝ →ᵇ ℝ) w : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ)) C₀
      ⇑(-weightedIntegral hw) := by
  refine quasiHadamardDiff_of_add_smul C₀ _ fun t g _ => ?_
  have e : ⇑((0 : ℝ →ᵇ ℝ) + t •
      (ContinuousLinearMap.mul ℝ (ℝ →ᵇ ℝ) w : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ)) g) =
      t • weightedEmbed (⇑w) g := by
    funext x
    simp [weightedEmbed_apply]
  simp only [e, BoundedContinuousFunction.coe_zero, add_zero]
  rw [meanOfCDF_add hF (v := t • weightedEmbed (⇑w) g) ((integrable_weightedEmbed hw g).smul t)]
  simp only [Pi.smul_apply, neg_apply, weightedIntegral_apply, smul_eq_mul]
  rw [integral_const_mul]
  ring

/-- The polynomial weight `(1 + |t|)^{−λ}`, `λ ≥ 0`, as a bounded continuous function (norm at
most `1`), for `quasiHadamardDiff_meanOfCDF_bcf`. -/
noncomputable def polyWeightBCF {lam : ℝ} (hlam : 0 ≤ lam) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ => (1 + ‖t‖) ^ (-lam))
    ((continuous_const.add continuous_norm).rpow_const fun t =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖t‖).ne') 1
    fun t => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg t]) (by linarith)

/-- `polyWeightBCF` is integrable for `λ > 1`. -/
theorem integrable_polyWeightBCF {lam : ℝ} (hlam : 1 < lam) :
    Integrable (polyWeightBCF (zero_le_one.trans hlam.le)) :=
  integrable_polyWeight hlam

/-- The polynomial weight has positive integral. -/
theorem integral_polyWeight_pos {lam : ℝ} (hlam : 1 < lam) :
    0 < ∫ t : ℝ, (1 + ‖t‖) ^ (-lam) := by
  have hpos : ∀ t : ℝ, 0 < (1 + ‖t‖) ^ (-lam) := fun t =>
    Real.rpow_pos_of_pos (by positivity) _
  rw [integral_pos_iff_support_of_nonneg (fun t => (hpos t).le) (integrable_polyWeight hlam)]
  have : Function.support (fun t : ℝ => (1 + ‖t‖) ^ (-lam)) = univ :=
    Function.support_eq_univ fun t => (hpos t).ne'
  rw [this, Real.volume_univ]
  exact ENNReal.zero_lt_top

/-- **A directional but not differentiable example** (the library's illustration, combining the
mean with Fang and Santos (2019), Example 2.1): at a distribution function `F` with mean `0`, the
positive part of the mean, `F ↦ max(meanOfCDF F, 0)`, is quasi-Hadamard directionally
differentiable tangentially to `C_w⟨C_w⟩`, for any integrable weight `w`, with the nonlinear
derivative `g ↦ max(−∫ w g, 0)` (chain rule `QuasiHadamardDirDiff.comp` with
`hadamardDirDiff_max_zero`). -/
theorem quasiHadamardDirDiff_max_meanOfCDF {w : ℝ → ℝ} (hw : Integrable w) {F : ℝ → ℝ}
    (hF : Integrable (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - F t))
    (h0 : meanOfCDF F = 0) :
    QuasiHadamardDirDiff (fun G => max (meanOfCDF G) 0) univ F (weightedEmbed w) univ
      (fun g => max (-weightedIntegral hw g) 0) := by
  have hm := (quasiHadamardDiff_meanOfCDF hw hF univ).quasiHadamardDirDiff
  have hψ : HadamardDirDiff (fun θ : ℝ => max θ 0) univ (meanOfCDF F)
      (⇑(-weightedIntegral hw) '' univ) (maxZeroDeriv 0) := by
    rw [h0]; exact (hadamardDirDiff_max_zero 0).mono (subset_univ _)
  have := QuasiHadamardDirDiff.comp hψ hm (mapsTo_univ _ _)
  have hd : (maxZeroDeriv 0 ∘ ⇑(-weightedIntegral hw)) =
      fun g => max (-weightedIntegral hw g) 0 := by
    funext g
    simp [maxZeroDeriv]
  rw [hd] at this
  exact this

/-- The positive part of the mean at a mean-zero `F` is **not** quasi-Hadamard differentiable in
the two-sided sense of Beutner and Zähle (2010), Definition 2.1 (`QuasiHadamardTwoSidedDiff`),
tangentially to `C_w⟨C_w⟩`, for any integrable weight `w` with `∫ w ≠ 0` and any candidate
derivative: along `t_n = ±1/(n+1)` and the constant direction `g = −∫ w` the one-sided difference
quotients have the different limits `(∫ w)² > 0` and `0`. Hence
`QuasiHadamardDirDiff ⇏ QuasiHadamardTwoSidedDiff`. (The library's illustration.) -/
theorem not_quasiHadamardTwoSidedDiff_max_meanOfCDF {w : ℝ → ℝ} (hw : Integrable w)
    (hw0 : ∫ t, w t ≠ 0) {F : ℝ → ℝ}
    (hF : Integrable (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - F t))
    (h0 : meanOfCDF F = 0) (φ' : (ℝ →ᵇ ℝ) → ℝ) :
    ¬ QuasiHadamardTwoSidedDiff (fun G => max (meanOfCDF G) 0) univ F (weightedEmbed w) univ
      φ' := by
  intro hd
  set a : ℝ := ∫ t, w t with ha
  set c : ℝ := a ^ 2 with hc
  have hc0 : 0 < c := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 hw0))
  set g : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ (-a) with hg
  have hmean : ∀ s : ℝ, meanOfCDF (F + s • weightedEmbed w g) = s * c := fun s => by
    rw [meanOfCDF_add hF (v := s • weightedEmbed w g) ((integrable_weightedEmbed hw g).smul s),
      h0]
    simp only [Pi.smul_apply, weightedEmbed_apply, hg, BoundedContinuousFunction.const_apply,
      smul_eq_mul]
    rw [integral_const_mul, integral_mul_const, ← ha, hc]
    ring
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h1 := hd.tendsto (fun n => 1 / ((n : ℝ) + 1)) (fun _ => g) g trivial
    (fun n => (hpos n).ne') tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
    (fun _ => trivial)
  have h2 := hd.tendsto (fun n => -(1 / ((n : ℝ) + 1))) (fun _ => g) g trivial
    (fun n => neg_ne_zero.2 (hpos n).ne')
    (by have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg; rwa [neg_zero] at this)
    tendsto_const_nhds (fun _ => trivial)
  simp only [hmean, h0, max_self, sub_zero] at h1 h2
  have e1 : ∀ n : ℕ, (1 / ((n : ℝ) + 1))⁻¹ • max (1 / ((n : ℝ) + 1) * c) 0 = c := fun n => by
    rw [max_eq_left (mul_pos (hpos n) hc0).le, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (hpos n).ne', one_mul]
  have e2 : ∀ n : ℕ, (-(1 / ((n : ℝ) + 1)))⁻¹ • max (-(1 / ((n : ℝ) + 1)) * c) 0 = 0 :=
    fun n => by
      rw [max_eq_right (by nlinarith [mul_pos (hpos n) hc0]), smul_zero]
  simp only [e1] at h1
  simp only [e2] at h2
  have := (tendsto_nhds_unique h1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h2 tendsto_const_nhds)
  exact hc0.ne' this

/-- The positive part of the mean at a mean-zero `F` is not `QuasiHadamardDiff` tangentially to
`C_w⟨C_w⟩` for any integrable `w` with `∫ w ≠ 0` (for instance the polynomial weight,
`integral_polyWeight_pos`), for any candidate derivative; a fortiori from
`not_quasiHadamardTwoSidedDiff_max_meanOfCDF`. -/
theorem not_quasiHadamardDiff_max_meanOfCDF {w : ℝ → ℝ} (hw : Integrable w)
    (hw0 : ∫ t, w t ≠ 0) {F : ℝ → ℝ}
    (hF : Integrable (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - F t))
    (h0 : meanOfCDF F = 0) (φ' : (ℝ →ᵇ ℝ) → ℝ) :
    ¬ QuasiHadamardDiff (fun G => max (meanOfCDF G) 0) univ F (weightedEmbed w) univ φ' :=
  fun hd => not_quasiHadamardTwoSidedDiff_max_meanOfCDF hw hw0 hF h0 φ'
    hd.quasiHadamardTwoSidedDiff

end Mean

end EmpiricalProcess
