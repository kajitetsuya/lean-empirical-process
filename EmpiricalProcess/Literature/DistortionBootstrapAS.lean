/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DistortionBootstrap
import EmpiricalProcess.Statistics.QuasiHadamardUniform
import EmpiricalProcess.Bracketing.GlivenkoCantelli

/-!
# The almost sure bootstrap of distortion risk measures at the empirical distribution function

E. Beutner and H. Zähle, *Bootstrapping Average Value at Risk of single and collective risks*,
Risks 6 (2018), 96 (BZ18): Theorem 1 (p. 3), conclusion (5); Proposition 1 (pp. 6–7);
Appendix B.1, Definition A1 (pp. 20–21) and Theorem A4 (pp. 22–23); Appendix B.2,
Corollary A4 (p. 24) and Example A1 (pp. 24–25). E. Beutner and H. Zähle, *Functional
delta-method for the bootstrap of quasi-Hadamard differentiable functionals*, Electron. J. Stat.
10 (2016), 1181–1222
(BZ16), Corollary 4.2 (pp. 1190–1191) and Theorem 5.2 (a) (p. 1195). Definitions and encodings as
in `Literature/DistortionBootstrap.lean` (data `(ℝ^ℕ, P^ℕ)`, Efron's bootstrap by uniform index
vectors, `B_m(ℝ)`, `weightedEmbedOf`) and `Statistics/QuasiHadamardUniform.lean`
(`UniformQuasiHadamardDirDiff`, the almost sure bootstrap delta method).

## Main declarations

* `tendsto_quot_of_hasStrictDerivAt`, `distortionSeqs` and
  `uniformQuasiHadamardDiff_distortionFunctional_eval`: a Lipschitz distortion functional is
  uniformly quasi-Hadamard differentiable (linear derivative) with respect to the sequences
  `θ_n → F` a.e. (with `g ∘ θ_n − b` integrable), when `g` is strictly differentiable at `F(x)`
  for a.e. `x` (the analogue of BZ18, Proposition 1, for general Lipschitz `g`).
* `exists_weakConv_weightedEmpProc_and_ae_bootstrap`: the Efron bootstrap of the weighted
  empirical process converges almost surely (BZ16's hypothesis (f), which their Theorem 5.2 (a)
  supplies; here from van der Vaart and Wellner (2023), Theorem 3.7.2, in the library's form).
* `ae_ae_tendsto_empiricalCDF`: almost surely `𝔽ₙ(x) → F(x)` for a.e. `x`; with
  `integrable_distortion_sub_of_abs_sub_le` this is BZ18's condition (e) for
  `distortionSeqs`, for the shifted sequence `(𝔽_{n+1})_n`, which is how it enters hypothesis
  `hS` of `UniformQuasiHadamardDirDiff.empiricalCDF_bootstrap_ae`.
* `abs_cdf_sub_le_of_weightedIndicator_le`, `integrable_distortion_cdf_sub_of_weightedIndicator_le`:
  the envelope gives `∫ |g(F) − 1_{[0,∞)}| < ∞` when `g(0) = 0`, `g(1) = 1`.
* `UniformQuasiHadamardDirDiff.empiricalCDF_bootstrap_ae`: the almost sure bootstrap at `𝔽ₙ` for
  any uniformly quasi-Hadamard differentiable functional (BZ18, Corollary A4 with Example A1).
* `distortionOfCDF_empiricalCDF_bootstrap_ae`, `avar_empiricalCDF_bootstrap_ae` (BZ18,
  Theorem 1, conclusion (5), for Efron's bootstrap), with `hasStrictDerivAt_avarDistortion`.
* Witness, every hypothesis verified: `avar_empiricalCDF_bootstrap_ae_unitUniform` (uniform law
  on `[0, 1]`, `φ(t) = (1 + |t|)²`, `p = 1/2`).

## Literature inputs

None beyond the library: the almost sure bootstrap of the weighted empirical process is derived
from the library's almost sure bootstrap Donsker theorem
(`exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_donsker`), and the pointwise strong law from
`ae_tendsto_empDev`.

## Deviations

* Weights and envelopes as in `Literature/DistortionBootstrap.lean`: `φ > 0` right-continuous,
  a measurable envelope `G ∈ L₂(P)` of the weighted class, `∫ 1/φ < ∞`; BZ18, Theorem 1, take
  `φ ≥ 1` continuous with `∫ φ² dF < ∞` and `∫ 1/φ < ∞`. The `L₂` envelope follows from
  `∫ φ² dF < ∞` when `φ` is nonincreasing on `(−∞, 0]` and nondecreasing on `[0, ∞)` (then
  `G = φ`, `abs_weightedIndicator_le`); BZ18, Theorem 1, does not state this monotonicity (their
  Corollary 1 and Section 3 assume it).
* The set `S` of BZ18, Definition A1, is `distortionSeqs`: a.e. strongly measurable `θ_n` with
  `g ∘ θ_n − 1_{[0,∞)}` integrable and `θ_n → F` almost everywhere. BZ18, Proposition 1, use
  distribution functions with finite mean converging pointwise everywhere; when `g(0) = 0` and
  `g(1) = 1` every such sequence is in `distortionSeqs`, so the set is larger. The tangent space
  is `B_m(ℝ)` (bounded measurable, weighted), as in `Literature/DistortionBootstrap.lean`, in
  place of BZ18's càdlàg `D_φ`.
* The derivative condition is strict differentiability of `g` at `F(x)` for a.e. `x`
  (`HasStrictDerivAt`), which suffices for uniformity along moving base points; for AVaR it holds
  off the kink, so `{F = p}` Lebesgue-null suffices, as in BZ18, Theorem 1 ("`F` takes the value
  `α` only once"; see the module docstring of `Literature/DistortionBootstrap.lean` for the
  conversion between BZ18's upper-tail `R_α` and `avarDistortion p`).
* "Almost surely" is `∀ᵐ` for `P^ℕ`; conditional laws are exact uniform mixtures over Efron's
  index vectors, and `d_BL` is taken for the Borel σ-field of `B_m(ℝ)` (BZ18: open-ball
  σ-fields). The almost sure statement uses the rate `√(n + 1)` along `(𝔽_{n+1})_n` internally,
  so that the rate is positive for every index; accordingly BZ18's condition (e) enters as
  `(𝔽_{n+1})_n ∈ S` and the domain condition as `𝔽*_{n+1} ∈ V_ρ`. The conclusion is stated for
  `√n`.
* AVaR: the integrability of `g ∘ F − 1_{[0,∞)}` is derived from the envelope and `p ≤ 1`.
* The unconditional central limit theorem for `ρ_g(𝔽ₙ)` is not restated here (it is
  `distortionOfCDF_empiricalCDF_bootstrap` and `avar_empiricalCDF_bootstrap` of
  `Literature/DistortionBootstrap.lean`).

## Not formalized here

* BZ16, Corollary 4.2 (ii) (almost sure hypothesis (f), non-uniform differentiability,
  conclusion in probability) at `𝔽ₙ` is `QuasiHadamardDiff.empiricalCDF_bootstrap_of_ae` in
  `Literature/DistortionBootstrapExchangeable.lean`.
* The Bayesian bootstrap and other exchangeable weights (BZ16, Theorem 5.2 (b); BZ18, Theorem 1,
  scheme S2), almost surely and in outer probability, are in
  `Literature/DistortionBootstrapExchangeable.lean`
  (`avar_empiricalCDF_bayesBootstrap_asymVar`); the limits `N(0, σ_F²)` with BZ18's variance are
  in `Literature/DistortionAsymptoticVariance.lean`.
* Not formalized: concave distortions with unbounded derivative at `0` (Krätschmer, Schied and
  Zähle (2015), Theorem 2.7) in the uniform sense; dependent data (BZ18, Theorem 3); collective
  risks (BZ18, Theorem 2). (The identification of `L` with the weighted `F`-Brownian bridge is in
  `Literature/WeightedBrownianBridge.lean`.)
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped NNReal ENNReal

/-! ### Uniform quasi-Hadamard differentiability of distortion functionals -/

section Uniform

/-- **Difference quotients at moving base points under strict differentiability**: if `g` is
strictly differentiable at `a` with derivative `d`, `u_n → a`, `t_n → 0` with `t_n ≠ 0`, and
`v_n → v`, then `(g(u_n + t_n v_n) − g(u_n))/t_n → d v`. -/
theorem tendsto_quot_of_hasStrictDerivAt {g : ℝ → ℝ} {a d : ℝ} (hd : HasStrictDerivAt g d a)
    {u t v : ℕ → ℝ} {v₀ : ℝ} (hu : Tendsto u atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 0))
    (ht0 : ∀ n, t n ≠ 0) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => (t n)⁻¹ * (g (u n + t n * v n) - g (u n))) atTop (𝓝 (d * v₀)) := by
  have hp : Tendsto (fun n => (u n + t n * v n, u n)) atTop (𝓝 (a, a)) := by
    have : Tendsto (fun n => u n + t n * v n) atTop (𝓝 (a + 0 * v₀)) := hu.add (ht.mul hv)
    rw [zero_mul, add_zero] at this
    exact this.prodMk_nhds hu
  have hO := hd.hasStrictFDerivAt.isLittleO.comp_tendsto hp
  have hb : (fun n => t n * v n) =O[atTop] t := by
    simpa using (isBigO_refl t atTop).mul (hv.isBigO_one ℝ)
  have hO' : (fun n => g (u n + t n * v n) - g (u n) - t n * v n * d) =o[atTop] t := by
    refine (hO.congr' (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => ?_)).trans_isBigO hb
    · simp [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    · simp
  have h2 := hO'.tendsto_div_nhds_zero.add (hv.const_mul d)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  field_simp [ht0 n]
  ring

variable {α E₀ : Type*} [MeasurableSpace α] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {ν : Measure α} {e : E₀ →ₗ[ℝ] (α → ℝ)} {g : ℝ → ℝ} {K : ℝ≥0} {w F b : α → ℝ}

/-- The base sequences for uniform differentiability of the distortion functional
`∫ (g ∘ θ − b) dν`: the sequences of a.e. strongly measurable `θ_n` with `g ∘ θ_n − b`
integrable and `θ_n → F` `ν`-almost everywhere. (The library's choice of `S` in Beutner and
Zähle (2018), Definition A1 (i). Proposition 1 of BZ18, p. 6, uses the distribution functions
`G_n` with finite mean and `G_n → F` pointwise; with Lebesgue `ν`, `b = 1_{[0,∞)}` and a
Lipschitz `g` with `g(0) = 0`, `g(1) = 1`, every such sequence belongs to this set.) -/
def distortionSeqs (ν : Measure α) (g : ℝ → ℝ) (b F : α → ℝ) : Set (ℕ → α → ℝ) :=
  {θs | (∀ n, AEStronglyMeasurable (θs n) ν) ∧ (∀ n, Integrable (fun x => g (θs n x) - b x) ν) ∧
    ∀ᵐ x ∂ν, Tendsto (fun n => θs n x) atTop (𝓝 (F x))}

/-- A function `θ` within `|w| c` of `F` keeps `g ∘ θ − b` integrable (for `K`-Lipschitz `g`,
integrable `w` and `g ∘ F − b` integrable). -/
theorem integrable_distortion_sub_of_abs_sub_le (hg : LipschitzWith K g) (hw : Integrable w ν)
    (hFm : AEStronglyMeasurable F ν) (hF : Integrable (fun x => g (F x) - b x) ν) {θ : α → ℝ}
    (hθm : AEStronglyMeasurable θ ν) {c : ℝ} (hθ : ∀ x, |θ x - F x| ≤ |w x| * c) :
    Integrable (fun x => g (θ x) - b x) ν := by
  have h1 : Integrable (fun x => g (θ x) - g (F x)) ν := by
    refine Integrable.mono' ((hw.norm.mul_const c).const_mul (K : ℝ))
      ((hg.continuous.comp_aestronglyMeasurable hθm).sub
        (hg.continuous.comp_aestronglyMeasurable hFm)) (Eventually.of_forall fun x => ?_)
    have := hg.dist_le_mul (θ x) (F x)
    rw [Real.dist_eq, Real.dist_eq] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact this.trans (mul_le_mul_of_nonneg_left (hθ x) K.2)
  exact (h1.add hF).congr (Eventually.of_forall fun x => by simp)

/-- **Distortion functionals are uniformly quasi-Hadamard differentiable** (Beutner and Zähle
(2018), Proposition 1, pp. 6–7, for AVaR; here for every Lipschitz distortion, along a bounded
measurable evaluation). If `g` is `K`-Lipschitz and strictly differentiable at `F(x)` with
derivative `d(x)` for `ν`-a.e. `x`, `w` is integrable, `F` is a.e. strongly measurable and
`g ∘ F − b` is integrable, then `ρ_g = distortionFunctional ν g b` is uniformly quasi-Hadamard
differentiable with respect to `distortionSeqs ν g b F` (a.e. strongly measurable `θ_n` with
`g ∘ θ_n − b` integrable and `θ_n → F` a.e.; no restriction on `θ_n − F`), any domain, any
tangent set, with the continuous linear derivative `h ↦ ∫ d w e(h) dν`. Proof: dominated
convergence with the majorant `K |w| (‖h₀‖ + 1)` and
`tendsto_quot_of_hasStrictDerivAt` pointwise. -/
theorem uniformQuasiHadamardDiff_distortionFunctional_eval (he : IsBoundedEval ν e)
    (hg : LipschitzWith K g) (hw : Integrable w ν) (hFm : AEStronglyMeasurable F ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) {d : α → ℝ}
    (hd : ∀ᵐ x ∂ν, HasStrictDerivAt g (d x) (F x)) (Vφ : Set (α → ℝ)) (C₀ : Set E₀) :
    UniformQuasiHadamardDiff (distortionFunctional ν g b) Vφ (distortionSeqs ν g b F)
      (weightedEmbedOf w e) C₀ (fun h => ∫ x, d x * (w x * e h x) ∂ν) := by
  have hq := quasiHadamardDiff_distortionFunctional_eval he hg hw hFm hF
    (hd.mono fun x hx => hx.hasDerivAt) Vφ C₀
  refine ⟨hq.continuousOn, hq.isLinearOn, ?_⟩
  rintro θs ⟨hθm, hθi, hy0⟩ t h h₀ _ ht ht0 hh _
  have key : ∀ n, (t n)⁻¹ • (distortionFunctional ν g b (θs n + t n • weightedEmbedOf w e (h n)) -
      distortionFunctional ν g b (θs n)) =
      ∫ x, (t n)⁻¹ * (g (θs n x + t n * (w x * e (h n) x)) - g (θs n x)) ∂ν := fun n =>
    inv_smul_distortionFunctional_sub_eval he hg hw (hθm n) (hθi n) (t n) (h n)
  simp only [key]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (K : ℝ) * (‖w x‖ * (‖h₀‖ + 1)))
    (Eventually.of_forall fun n =>
      aestronglyMeasurable_distortion_quot_eval he hg hw.aestronglyMeasurable (hθm n) (t n) (h n))
    ?_ ((hw.norm.mul_const _).const_mul _) ?_
  · filter_upwards [hh.norm.eventually (gt_mem_nhds (lt_add_one ‖h₀‖))] with n hn
    refine Eventually.of_forall fun x => ?_
    have := abs_distortion_quot_sub_le hg (θs n x) (t n) (w x * e (h n) x) 0
    simp only [mul_zero, add_zero, sub_self, sub_zero] at this
    rw [abs_mul (w x)] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine this.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((he.abs_le (h n) x).trans hn.le) (abs_nonneg _)) K.2)
  · filter_upwards [hd, hy0] with x hx hu
    exact tendsto_quot_of_hasStrictDerivAt hx hu ht0 ht
      ((((he.continuous_apply x).tendsto h₀).comp hh).const_mul (w x))

end Uniform

/-! ### The almost sure Efron bootstrap of the weighted empirical process -/

section WeightedBootstrapAS

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Bootstrap weighted Donsker theorem, almost surely** (the almost sure form (f) of Beutner
and Zähle (2016), Corollary 4.2, supplied by their Theorem 5.2 (a), p. 1195; here derived from
van der Vaart and Wellner (2023), Theorem 3.7.2, in the library's form
`exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_donsker`). Under the hypotheses of
`exists_weakConv_weightedEmpProc_and_bootstrap`, there is a tight Borel probability law `L` on
`B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L` and `d_BL(law_I φ √n (𝔽*ₙ − 𝔽ₙ), L) → 0` almost surely. -/
theorem exists_weakConv_weightedEmpProc_and_ae_bootstrap {φ : ℝ → ℝ}
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    {G : ℝ → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ =>
        dBL (unifLaw fun I : Fin n → Fin n => weightedBootProc φ n ω I) L) atTop (𝓝 0) := by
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
  obtain ⟨ν, hν, hwν, hboot⟩ := exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_donsker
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
  refine ⟨L, hL, hcpt, hconv, ?_⟩
  filter_upwards [hboot] with ω hω
  refine squeeze_zero (fun _ => dBL_nonneg _ _) (fun n => ?_) hω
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

/-- **Pointwise strong law for the empirical distribution function**: almost surely,
`𝔽ₙ(x) → F(x)` for `ν`-almost every `x`, for every s-finite `ν` on `ℝ` (the strong law of large
numbers at each `x`, `ae_tendsto_empDev`, and Fubini, `ae_ae_comm`). -/
theorem ae_ae_tendsto_empiricalCDF (ν : Measure ℝ) [SFinite ν] :
    ∀ᵐ ω ∂canonLaw P, ∀ᵐ x ∂ν, Tendsto (fun n => empiricalCDF n ω x) atTop (𝓝 (cdf P x)) := by
  have hmeas : MeasurableSet {p : ℝ × (ℕ → ℝ) |
      Tendsto (fun n => empiricalCDF n p.2 p.1 - cdf P p.1) atTop (𝓝 0)} := by
    refine measurableSet_tendsto (𝓝 0) fun n => ?_
    have e : (fun p : ℝ × (ℕ → ℝ) => empiricalCDF n p.2 p.1 - cdf P p.1) = fun p =>
        (n : ℝ)⁻¹ * ∑ i : Fin n, (if p.2 i ≤ p.1 then (1 : ℝ) else 0) - cdf P p.1 := by
      funext p
      simp [empiricalCDF, indicator, mem_Iic]
    rw [e]
    have hi : ∀ i : Fin n, Measurable fun p : ℝ × (ℕ → ℝ) =>
        if p.2 i ≤ p.1 then (1 : ℝ) else 0 := fun i => Measurable.ite
      (measurableSet_le ((measurable_pi_apply (i : ℕ)).comp measurable_snd) measurable_fst)
      measurable_const measurable_const
    exact ((Finset.measurable_sum Finset.univ fun i _ => hi i).const_mul _).sub
      ((monotone_cdf P).measurable.comp measurable_fst)
  have hx : ∀ x : ℝ, ∀ᵐ ω ∂canonLaw P,
      Tendsto (fun n => empiricalCDF n ω x - cdf P x) atTop (𝓝 0) := by
    intro x
    have := ae_tendsto_empDev (μ := canonLaw P) (X := canonSample) measurable_canonSample
      (fun i j hij => (iIndepFun_canonSample P).indepFun hij) (identDistrib_canonSample P)
      (g := (Iic x).indicator fun _ => (1 : ℝ)) (measurable_const.indicator measurableSet_Iic)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
    filter_upwards [this] with ω hω
    refine hω.congr fun n => ?_
    rw [map_canonSample, empDev, empiricalCDF, integral_indicator_const _ measurableSet_Iic,
      cdf_eq_real, smul_eq_mul, mul_one, Finset.sum_range (fun i => (Iic x).indicator
        (fun _ => (1 : ℝ)) (canonSample i ω))]
    rfl
  have := (Measure.ae_ae_comm (μ := ν) (ν := canonLaw P) hmeas).1 (Eventually.of_forall hx)
  filter_upwards [this] with ω hω
  filter_upwards [hω] with x hx
  simpa using hx.add_const (cdf P x)

end WeightedBootstrapAS

/-! ### The almost sure bootstrap delta method at the empirical distribution function -/

section BootstrapDeltaMethodAS

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **The almost sure bootstrap for uniformly quasi-Hadamard differentiable functionals of the
empirical distribution function** (Beutner and Zähle (2018), Theorem A4 with Corollary A4,
p. 24, and Example A1, Efron's bootstrap; conclusion (5) of their Theorem 1, p. 3, in the
abstract form). Let `φ` be a right-continuous weight without zeros such that
`weightedIndicatorClass φ` is `P`-Donsker with an envelope `G ∈ L₂(P)`, and let
`ρ : (ℝ → ℝ) → ℝ` be uniformly quasi-Hadamard differentiable with respect to a set `S` of
sequences, along `h ↦ h/φ` from `B_m(ℝ)`, tangentially to all of `B_m(ℝ)`, with derivative `ρ̇`,
on a domain containing every bootstrap empirical distribution function. If almost surely
`(𝔽_{n+1})_n ∈ S` (BZ18's condition (e)), then for a tight law `L` with
`φ √n (𝔽ₙ − F) ⇝ L`, almost surely `d_BL(law_I √n (ρ(𝔽*ₙ) − ρ(𝔽ₙ)), L ∘ ρ̇⁻¹) → 0`. The index
shift in `(𝔽_{n+1})_n` keeps the rate `√(n + 1)` positive, as BZ18's `a_n > 0` requires. -/
theorem UniformQuasiHadamardDirDiff.empiricalCDF_bootstrap_ae {φ : ℝ → ℝ}
    (hφ0 : ∀ t, φ t ≠ 0) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t)
    (hDon : IsDonsker P (weightedIndicatorClass φ)) {G : ℝ → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)}
    {S : Set (ℕ → ℝ → ℝ)} {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : UniformQuasiHadamardDirDiff ρ Vρ S
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hV : ∀ (n : ℕ) ω I, bootEmpiricalCDF (n + 1) ω I ∈ Vρ)
    (hS : ∀ᵐ ω ∂canonLaw P, (fun n => empiricalCDF (n + 1) ω) ∈ S) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL (unifLaw fun I : Fin n → Fin n =>
        Real.sqrt n * (ρ (bootEmpiricalCDF n ω I) - ρ (empiricalCDF n ω))) (L.map ρ'))
        atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨L, hL, hcpt, hconv, hboot⟩ :=
    exists_weakConv_weightedEmpProc_and_ae_bootstrap P hφr hDon hG2 hG
  have hG' : ∀ f ∈ weightedIndicatorClass φ, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨t, rfl⟩ z; exact hG t z
  obtain ⟨s, hs, hLs⟩ := exists_isSeparable_measure_compl_eq_zero (D₀ := univ) fun η hη =>
    let ⟨C, hC, hLC⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hLC⟩
  have hr : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_sqrt_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have key := hρ.conditionalDeltaMethod_ae_unifLaw
    (r := fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) (fun n => Real.sqrt_pos.2 (by positivity))
    hr (μ := canonLaw P) (W := fun n => Fin (n + 1) → Fin (n + 1))
    (C := fun n ω => empiricalCDF (n + 1) ω) (T := fun n ω I => bootEmpiricalCDF (n + 1) ω I)
    (Z := fun n ω I => weightedBootProc φ (n + 1) ω I) hS
    (ae_of_all _ fun _ n I => hV n _ I)
    (ae_of_all _ fun ω n I => weightedEmbedOf_weightedBootProc hφ hφ0 hG' (n + 1) ω I)
    (μ₀ := L) (X₀ := id) measurable_id (fun _ => mem_univ _) ⟨s, hs, by simpa using hLs⟩
    (by
      filter_upwards [hboot] with ω hω
      rw [Measure.map_id]
      exact hω.comp (tendsto_add_atTop_nat 1))
  refine ⟨L, hL, hcpt, hconv, ?_⟩
  filter_upwards [key] with ω hω
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simpa [smul_eq_mul] using hω

/-- **The almost sure bootstrap for Lipschitz distortion risk measures at the empirical
distribution function** (Beutner and Zähle (2018), Theorem 1, conclusion (5), p. 3, for AVaR;
here for every Lipschitz distortion `g` strictly differentiable at `F(x)` for a.e. `x`). Let
`φ > 0` be right-continuous with `∫ 1/φ < ∞` and `G` a measurable envelope of
`weightedIndicatorClass φ` with `G ∈ L₂(P)`, let `g` be `K`-Lipschitz with `g ∘ F − 1_{[0,∞)}`
integrable and strictly differentiable at `F(x)` with derivative `d(x)` for a.e. `x`. Then for a
tight law `L` on `B_m(ℝ)` with `φ √n (𝔽ₙ − F) ⇝ L` and `ρ̇(h) = ∫ d(x) h(x)/φ(x) dx`, the Efron
bootstrap of `ρ_g(𝔽ₙ)` is consistent almost surely:
`d_BL(law_I √n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ)), L ∘ ρ̇⁻¹) → 0` for `P^ℕ`-a.e. data sequence. Uniform
differentiability (`uniformQuasiHadamardDiff_distortionFunctional_eval`) is with respect to the
sequences converging to `F` a.e. along `h ↦ h/φ`, and `(𝔽_{n+1})_n` is such a sequence almost
surely (`ae_ae_tendsto_empiricalCDF`). -/
theorem distortionOfCDF_empiricalCDF_bootstrap_ae {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasStrictDerivAt g (d x) (cdf P x)) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL (unifLaw fun I : Fin n → Fin n =>
        Real.sqrt n * (distortionOfCDF g (bootEmpiricalCDF n ω I) -
          distortionOfCDF g (empiricalCDF n ω)))
        (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  have hDon := isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG
  have hB := hDon.1
  refine UniformQuasiHadamardDirDiff.empiricalCDF_bootstrap_ae P (fun t => (hφ0 t).ne') hφr
    hDon hG2 hG
    (S := distortionSeqs volume g (fun t => (Ici (0 : ℝ)).indicator (fun _ => 1) t) (cdf P))
    (uniformQuasiHadamardDiff_distortionFunctional_eval
      (isBoundedEval_boundedMeasurableEval volume) hg hw
      (monotone_cdf P).measurable.aestronglyMeasurable hF hd univ univ).uniformQuasiHadamardDirDiff
    (fun _ _ _ => mem_univ _) ?_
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
  have aux : ∀ n : ℕ, AEStronglyMeasurable (empiricalCDF (n + 1) ω) volume ∧
      Integrable (fun x => g (empiricalCDF (n + 1) ω x) -
        (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x) volume := fun n =>
    ⟨(measurable_empiricalCDF (n + 1) ω).aestronglyMeasurable,
      integrable_distortion_sub_of_abs_sub_le hg hw
        (monotone_cdf P).measurable.aestronglyMeasurable hF
        (measurable_empiricalCDF (n + 1) ω).aestronglyMeasurable (hb n)⟩
  refine ⟨fun n => (aux n).1, fun n => (aux n).2, ?_⟩
  filter_upwards [hω] with x hx
  exact hx.comp (tendsto_add_atTop_nat 1)

/-- **The envelope bounds the distance of `F` from `1_{[0,∞)}`**: for `φ > 0` and an envelope
`G ∈ L₂(P)` of `weightedIndicatorClass φ`, `|F(t) − 1_{t ≥ 0}| ≤ (∫ G dP)/φ(t)`, since
`φ(t)(F(t) − 1_{t ≥ 0}) = ∫ f_t dP`. -/
theorem abs_cdf_sub_le_of_weightedIndicator_le {φ G : ℝ → ℝ} (hφ0 : ∀ t, 0 < φ t)
    (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) (t : ℝ) :
    |cdf P t - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t| ≤ (∫ x, G x ∂P) * (φ t)⁻¹ := by
  have hGi : Integrable G P := hG2.integrable one_le_two
  have e : φ t * (cdf P t - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) =
      ∫ x, weightedIndicator φ t x ∂P := by
    simp only [weightedIndicator]
    rw [integral_const_mul, integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (integrable_const _), integral_indicator_const _ measurableSet_Iic, integral_const,
      cdf_eq_real]
    simp
  have h1 : |∫ x, weightedIndicator φ t x ∂P| ≤ ∫ x, G x ∂P := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hG t x)
  rw [← e, abs_mul, abs_of_pos (hφ0 t)] at h1
  rw [le_mul_inv_iff₀ (hφ0 t), mul_comm]
  exact h1

/-- **`g ∘ F − 1_{[0,∞)}` is integrable** for a `K`-Lipschitz `g` with `g(0) = 0`, `g(1) = 1`,
when `φ > 0`, `∫ 1/φ < ∞` and `weightedIndicatorClass φ` has an envelope `G ∈ L₂(P)`
(`abs_cdf_sub_le_of_weightedIndicator_le`): `|g(F) − 1_{[0,∞)}| ≤ K (∫ G dP)/φ`. -/
theorem integrable_distortion_cdf_sub_of_weightedIndicator_le {φ G : ℝ → ℝ}
    (hφ0 : ∀ t, 0 < φ t) (hw : Integrable fun t => (φ t)⁻¹) (hG2 : MemLp G 2 P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hg0 : g 0 = 0) (hg1 : g 1 = 1) :
    Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
  refine Integrable.mono' ((hw.const_mul (∫ x, G x ∂P)).const_mul (K : ℝ))
    ((hg.continuous.measurable.comp (monotone_cdf P).measurable).sub
      (measurable_const.indicator measurableSet_Ici)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have hb : g ((Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) =
      (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
    by_cases ht : t ∈ Ici (0 : ℝ) <;> simp [ht, hg0, hg1]
  have := hg.dist_le_mul (cdf P t) ((Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t)
  rw [Real.dist_eq, Real.dist_eq, hb] at this
  rw [Real.norm_eq_abs]
  exact this.trans (mul_le_mul_of_nonneg_left
    (abs_cdf_sub_le_of_weightedIndicator_le P hφ0 hG2 hG t) K.2)

/-- `avarDistortion p` is strictly differentiable off the kink `p`. -/
theorem hasStrictDerivAt_avarDistortion {p u : ℝ} (hp : 0 < p) (hu : u ≠ p) :
    HasStrictDerivAt (avarDistortion p) (if u < p then p⁻¹ else 0) u := by
  rcases lt_or_gt_of_ne hu with hu | hu
  · rw [ite_eq_left hu]
    have := (hasStrictDerivAt_id u).div_const p
    rw [one_div] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hu] with y hy
    simp only [avarDistortion, id]
    exact (min_eq_left ((div_le_one hp).2 hy.le)).symm
  · rw [ite_eq_right (not_lt.2 hu.le)]
    refine (hasStrictDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hu] with y hy
    exact (min_eq_right ((one_le_div hp).2 hy.le)).symm

/-- **The almost sure bootstrap for AVaR at the empirical distribution function** (Beutner and
Zähle (2018), Theorem 1, conclusion (5), p. 3, Efron's bootstrap): as
`distortionOfCDF_empiricalCDF_bootstrap_ae` with `g = avarDistortion p`, `0 < p ≤ 1`, when
`{F = p}` is Lebesgue-null. The integrability of `g ∘ F − 1_{[0,∞)}` is derived from the
envelope (`integrable_distortion_cdf_sub_of_weightedIndicator_le`; for `p > 1` it fails, since
then `g(F(t)) − 1 → 1/p − 1 ≠ 0` as `t → ∞`) (BZ18: "`F` takes the value `α` only once"; see
the module docstring of `Literature/DistortionBootstrap.lean` for the conversion between BZ18's
upper-tail `R_α` and
the lower-tail `avarDistortion p`). -/
theorem avar_empiricalCDF_bootstrap_ae {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    (hw : Integrable fun t => (φ t)⁻¹)
    (hp1 : p ≤ 1) (hFp : volume {x | cdf P x = p} = 0) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL (unifLaw fun I : Fin n → Fin n =>
        Real.sqrt n * (distortionOfCDF (avarDistortion p) (bootEmpiricalCDF n ω I) -
          distortionOfCDF (avarDistortion p) (empiricalCDF n ω)))
        (L.map fun h => ∫ x, (if cdf P x < p then p⁻¹ else 0) *
          ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))) atTop (𝓝 0) :=
  distortionOfCDF_empiricalCDF_bootstrap_ae P hφ0 hφr hGm hG2 hG
    (lipschitzWith_avarDistortion hp) hw
    (integrable_distortion_cdf_sub_of_weightedIndicator_le P hφ0 hw hG2 hG
      (lipschitzWith_avarDistortion hp) (by simp [avarDistortion])
      (min_eq_right ((one_le_div hp).2 hp1)))
    ((measure_eq_zero_iff_ae_notMem.1 hFp).mono fun _ hx => hasStrictDerivAt_avarDistortion hp hx)

end BootstrapDeltaMethodAS

/-! ### Witness -/

section Witness

/-- **Non-vacuity of `avar_empiricalCDF_bootstrap_ae`** (and hence of
`distortionOfCDF_empiricalCDF_bootstrap_ae` and
`UniformQuasiHadamardDirDiff.empiricalCDF_bootstrap_ae`) for the uniform law on `[0, 1]`, the
weight `φ(t) = (1 + |t|)²` (envelope `G = φ`) and the level
`p = 1/2`: every hypothesis is verified, so the Efron bootstrap of the empirical `AVaR_{1/2}` is
consistent almost surely. -/
theorem avar_empiricalCDF_bootstrap_ae_unitUniform :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw unitUniform)
        (weightedEmpProc unitUniform fun t => (1 + |t|) ^ 2) atTop L ∧
      ∀ᵐ ω ∂canonLaw unitUniform, Tendsto (fun n : ℕ => dBL (unifLaw fun I : Fin n → Fin n =>
        Real.sqrt n * (distortionOfCDF (avarDistortion (1 / 2)) (bootEmpiricalCDF n ω I) -
          distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
        (L.map fun h => ∫ x, (if cdf unitUniform x < 1 / 2 then (1 / 2 : ℝ)⁻¹ else 0) *
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x))) atTop (𝓝 0) := by
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨-, hFp⟩ := unitUniform_avar_data
  exact avar_empiricalCDF_bootstrap_ae unitUniform (by norm_num) hpos
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform
    (abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono) hw (by norm_num) hFp

end Witness

end EmpiricalProcess
