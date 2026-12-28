/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess
import EmpiricalProcess.Statistics.QuantileMap
import EmpiricalProcess.Donsker.Sequential
import EmpiricalProcess.VC.Hulls
import EmpiricalProcess.VC.Permanence
import EmpiricalProcess.VC.Examples

/-!
# Existence of Brownian bridges and tied-down Brownian sheets with continuous paths

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023): the
`P`-Brownian bridge, display (2.1.2), p. 130, and Example 2.1.3 (empirical distribution
function), p. 131. The tied-down Brownian sheet with intensity a copula `C` is that of Gänssler
and Stute (1987), *Seminar on Empirical Processes*, §V, p. 52: a centered Gaussian process on
`[0, 1]²` with covariance `C(u ∧ u', v ∧ v') − C(u, v) C(u', v')`, vanishing on the lower
boundary.

The processes are constructed from the library's Donsker theorems, with no hypothesis taken from
the literature: the limit of the empirical process indexed by half-lines (bracketing,
`isDonskerL2_iicIndicatorClass`) or by lower-left quadrants of `ℝ²` (VC-subgraph class,
`isDonskerL2_of_vc`) is a tight Borel law on `ℓ^∞` whose coordinate process is a centered Gaussian
process with the covariance of the indicators; Lemma 1.5.9
(`totallyBounded_and_ae_uniformContinuous_truncDist`) and the Gaussian increments
(`truncDist_eq_gaussTrunc_of_weakConv`) give almost surely uniformly continuous paths in the index;
a modification on a null set makes every path continuous.

## Main results

* `IsCenteredGaussianProcess.exists_continuous_modification`: a centered Gaussian process with
  almost surely continuous paths has a modification with every path continuous.
* `isCenteredGaussianProcess_coord_of_marginals`, `ae_uniformContinuous_comp_of_weakConv`: the
  Donsker limit as a centered Gaussian process with kernel `cov_P(f, g)`, and uniform continuity
  of its paths along any index map along which `Var_P(f − g)` is uniformly small.
* `exists_continuous_cdfBridge`: the `F`-Brownian bridge on `ℝ`, covariance
  `F(s ∧ t) − F(s) F(t)`, for every law with uniformly continuous distribution function `F`.
* `exists_brownianBridge` (and `exists_isCenteredGaussianProcess_brownianBridge`): the standard
  Brownian bridge on `[0, 1]`, covariance `s ∧ t − s t`.
* `exists_continuous_bivariateCdfBridge`: the tied-down sheet on `ℝ²` with intensity any law `κ`
  whose marginal distribution functions are uniformly continuous, covariance
  `H(p ∧ p') − H(p) H(p')` with `H` the joint distribution function of `κ`.
* `exists_tiedDownBrownianSheet` (and `exists_isCenteredGaussianProcess_tiedDownSheet`): the
  tied-down Brownian sheet on `[0, 1]²` with intensity any law `κ` on `ℝ²` with uniform
  marginals on `[0, 1]` (that is, any copula `C(u, v) = κ((−∞, u] × (−∞, v])`), paths continuous
  and vanishing on the lower boundary.
* `exists_standardTiedDownBrownianSheet`: the independence copula, covariance
  `(u ∧ u')(v ∧ v') − u v u' v'`.
* `exists_completelyTuckedBrownianSheet`: covariance `(u ∧ u' − u u')(v ∧ v' − v v')`, paths
  continuous and vanishing on the whole boundary of `[0, 1]²`.

Every existence statement gives a probability space `(Ω, P)` with `Ω : Type`, measurable
coordinates, every path continuous, and either `IsCenteredGaussianProcess` or, in the
Mathlib-facing forms, Mathlib's `IsGaussianProcess` together with `E X_t = 0` and the covariance.

## Deviations and conventions

* The bridge and the sheet over a general law assume uniformly continuous (marginal)
  distribution functions. A continuous distribution function on `ℝ` is uniformly continuous, but
  that implication is not formalized here; for the uniform marginals of a copula the hypothesis
  is discharged (`uniformContinuous_cdf_volume_restrict_unitInterval`).
* A copula is encoded as a law `κ` on `ℝ²` whose marginals are the uniform law
  `volume.restrict [0, 1]`; its distribution function is `κ((−∞, u] × (−∞, v])`.
* Gänssler and Stute (1987) do not prove the continuity of the paths for an arbitrary copula
  (§V, p. 53, asserts C-tightness of the bivariate empirical process); here continuity is proved.

## Not formalized

* Brownian motion and Mathlib's `IsBrownianReal` are not constructed here; they are
  `exists_brownianMotion` and `exists_isBrownianReal` in
  `EmpiricalProcess.Probability.BrownianContinuous`.
* Uniqueness in law of the constructed processes is available through
  `eq_of_isCenteredGaussianProcess_coord` but is not restated.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

/-! ### Modifications of centered Gaussian processes -/

section Modification

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Covariance is unchanged when both variables are changed on null sets. -/
theorem covariance_congr_ae {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-- A modification of a centered Gaussian process with kernel `K` is a centered Gaussian process
with kernel `K`. -/
theorem IsCenteredGaussianProcess.congr {X Y : T → Ω → ℝ} {K : T → T → ℝ}
    (hX : IsCenteredGaussianProcess X K P) (h : ∀ t, X t =ᵐ[P] Y t) :
    IsCenteredGaussianProcess Y K P where
  isGaussianProcess := hX.isGaussianProcess.congr h
  integral_eq_zero t := by rw [← integral_congr_ae (h t)]; exact hX.integral_eq_zero t
  covariance_eq s t := by rw [← covariance_congr_ae (h s) (h t)]; exact hX.covariance_eq s t

/-- Reindexing a centered Gaussian process with kernel `K` along `e : S → T` gives a centered
Gaussian process with kernel `K(e s, e s')`. -/
theorem IsCenteredGaussianProcess.comp_right {S : Type*} {X : T → Ω → ℝ} {K : T → T → ℝ}
    (hX : IsCenteredGaussianProcess X K P) (e : S → T) :
    IsCenteredGaussianProcess (fun s => X (e s)) (fun s s' => K (e s) (e s')) P where
  isGaussianProcess := hX.isGaussianProcess.comp_right e
  integral_eq_zero s := hX.integral_eq_zero (e s)
  covariance_eq s s' := hX.covariance_eq (e s) (e s')

/-- **Modification on a null set.** If almost every path of a process with measurable coordinates
has a property `p` that the zero path also has, then a modification with measurable coordinates
has property `p` for every path. The modification sets the process to `0` on a measurable null
set. -/
theorem exists_modification_forall_of_ae {Y : T → Ω → ℝ} {p : (T → ℝ) → Prop} (hp0 : p 0)
    (hY : ∀ᵐ ω ∂P, p fun t => Y t ω) (hYm : ∀ t, Measurable (Y t)) :
    ∃ X : T → Ω → ℝ, (∀ t, Measurable (X t)) ∧ (∀ ω, p fun t => X t ω) ∧
      ∀ t, X t =ᵐ[P] Y t := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hY)
  refine ⟨fun t ω => if ω ∈ N then 0 else Y t ω,
    fun t => Measurable.ite hNm measurable_const (hYm t), fun ω => ?_, fun t => ?_⟩
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true]
      exact hp0
    · have h : ω ∉ {ω | ¬ p fun t => Y t ω} := fun h => hω (hN h)
      simp only [mem_ofPred_eq, not_not] at h
      simpa [hω] using h
  · have h : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [h] with ω hω
    simp [hω]

/-- **Continuous modification.** A centered Gaussian process with kernel `K`, measurable
coordinates and almost surely continuous paths has a modification with measurable coordinates,
every path continuous, which is again a centered Gaussian process with kernel `K`. -/
theorem IsCenteredGaussianProcess.exists_continuous_modification [TopologicalSpace T]
    {Y : T → Ω → ℝ} {K : T → T → ℝ} (hY : IsCenteredGaussianProcess Y K P)
    (hYm : ∀ t, Measurable (Y t)) (hc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω) :
    ∃ X : T → Ω → ℝ, (∀ t, Measurable (X t)) ∧ (∀ ω, Continuous fun t => X t ω) ∧
      IsCenteredGaussianProcess X K P ∧ ∀ t, X t =ᵐ[P] Y t := by
  obtain ⟨X, hXm, hXc, hXY⟩ :=
    exists_modification_forall_of_ae (p := Continuous) continuous_zero hc hYm
  exact ⟨X, hXm, hXc, hY.congr fun t => (hXY t).symm, hXY⟩

end Modification

/-! ### The limit of the empirical process -/

section Limit

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The Donsker limit is a centered Gaussian process.** If the finite-dimensional marginals of
`ν` on `ℓ^∞(𝓕)` are the centered normal laws with covariance `cov(f(X₀), g(X₀))` of the canonical
sample, then the coordinate process `f ↦ z(f)` under `ν` is a centered Gaussian process with
covariance kernel `cov_P(f, g)`. -/
theorem isCenteredGaussianProcess_coord_of_marginals {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hmarg : ∀ k (φ : Fin k → 𝓕) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : 𝒳 → ℝ)))) :
    IsCenteredGaussianProcess (fun f (z : LInf 𝓕) => z f)
      (fun f g => cov[(f : 𝒳 → ℝ), (g : 𝒳 → ℝ); P]) ν := by
  have hcov : ∀ k (φ : Fin k → 𝓕),
      empiricalCovMatrix (canonLaw P) canonSample (fun j => (φ j : 𝒳 → ℝ)) =
        Matrix.of fun j l => cov[(φ j : 𝒳 → ℝ), (φ l : 𝒳 → ℝ); P] := by
    intro k φ
    ext j l
    simp only [empiricalCovMatrix, Matrix.of_apply]
    have hm := (measurable_canonSample (𝒳 := 𝒳) 0).aemeasurable (μ := canonLaw P)
    rw [← covariance_map (h𝓕m _ (φ j).2).aestronglyMeasurable
      (h𝓕m _ (φ l).2).aestronglyMeasurable hm, map_canonSample]
  have hK : ∀ k (c : Fin k → 𝓕),
      (Matrix.of fun j l => cov[(c j : 𝒳 → ℝ), (c l : 𝒳 → ℝ); P]).PosSemidef :=
    fun k c => posSemidef_of_covariance (P := P) (f := fun f : 𝓕 => (f : 𝒳 → ℝ))
      (fun f => h2 f f.2) c
  refine isCenteredGaussianProcess_coord_of_map_coordVec_eq hK fun k c => ?_
  rw [← hcov]
  exact map_coordVec_eq (hmarg k c)

/-- **Uniformly continuous paths of a Donsker limit.** Let `ν` be the tight limit of the
empirical process in `ℓ^∞(𝓕)` and `e : S → 𝓕` a map from a pseudometric space such that the
variance `Var_P(e(s) − e(s'))` is small, uniformly, when `s` and `s'` are close. Then almost
every path `s ↦ z(e(s))` is uniformly continuous. -/
theorem ae_uniformContinuous_comp_of_weakConv {S : Type*} [PseudoMetricSpace S]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν)
    (e : S → 𝓕)
    (he : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s s', dist s s' < δ →
      Var[(e s : 𝒳 → ℝ) - (e s' : 𝒳 → ℝ); P] < ε) :
    ∀ᵐ z ∂ν, UniformContinuous fun s => z (e s) := by
  have hB := isPointwiseCenteredBounded_of_envelope hGi hG
  have hw' : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν := by
    have heq : (fun n (ω : ℕ → 𝒳) => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) =
        fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω) := by
      funext n ω
      ext f
      simp
    rw [heq]
    exact hw
  filter_upwards [(totallyBounded_and_ae_uniformContinuous_truncDist htight).2] with z hz
  let _ := truncPseudoMetric ν
  refine Metric.uniformContinuous_iff.2 fun η hη => ?_
  obtain ⟨δ', hδ', hd⟩ := Metric.uniformContinuous_iff.1 hz η hη
  obtain ⟨δ, hδ, hv⟩ := he (δ' ^ 2 / 4) (by positivity)
  refine ⟨δ, hδ, fun {a b} hab => ?_⟩
  have hdist : dist (e a) (e b) < δ' := by
    show truncDist ν (e a) (e b) < δ'
    rw [truncDist_eq_gaussTrunc_of_weakConv hB hw' (h𝓕m _ (e a).2) (h𝓕m _ (e b).2)
      (h2 _ (e a).2) (h2 _ (e b).2)]
    have hT := gaussTrunc_le (Var[(e a : 𝒳 → ℝ) - (e b : 𝒳 → ℝ); P]).toNNReal
      (a := δ' / 2) (by positivity)
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)] at hT
    have hva := hv a b hab
    have e1 : Var[(e a : 𝒳 → ℝ) - (e b : 𝒳 → ℝ); P] / (δ' / 2) < δ' ^ 2 / 4 / (δ' / 2) :=
      div_lt_div_of_pos_right hva (by positivity)
    have e2 : δ' ^ 2 / 4 / (δ' / 2) = δ' / 2 := by field_simp; ring
    linarith
  exact hd hdist

end Limit

/-! ### Indicator differences -/

section Indicator

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]

/-- `Var_P(1_A − 1_B) ≤ P(A \ B) + P(B \ A)`. -/
theorem variance_indicator_sub_le {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Var[A.indicator (fun _ => (1 : ℝ)) - B.indicator (fun _ => (1 : ℝ)); P] ≤
      P.real (A \ B) + P.real (B \ A) := by
  have hm : AEStronglyMeasurable
      (A.indicator (fun _ => (1 : ℝ)) - B.indicator (fun _ => (1 : ℝ))) P :=
    ((measurable_const.indicator hA).sub (measurable_const.indicator hB)).aestronglyMeasurable
  refine (variance_le_expectation_sq hm).trans (le_of_eq ?_)
  have hpt : (A.indicator (fun _ => (1 : ℝ)) - B.indicator (fun _ => (1 : ℝ))) ^ 2 =
      fun x => (A \ B).indicator (fun _ => (1 : ℝ)) x + (B \ A).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]
  rw [hpt, integral_add ((integrable_const 1).indicator (hA.diff hB))
    ((integrable_const 1).indicator (hB.diff hA)), integral_indicator_const _ (hA.diff hB),
    integral_indicator_const _ (hB.diff hA)]
  simp

/-- `P((−∞, s] \ (−∞, t]) ≤ |F(s) − F(t)|` for the distribution function `F` of `P`. -/
theorem measureReal_Iic_diff_Iic_le (P : Measure ℝ) [IsProbabilityMeasure P] (s t : ℝ) :
    P.real (Iic s \ Iic t) ≤ |cdf P s - cdf P t| := by
  rcases le_total s t with h | h
  · rw [sdiff_eq_empty.2 (Iic_subset_Iic.2 h), measureReal_empty]
    exact abs_nonneg _
  · rw [measureReal_sdiff (Iic_subset_Iic.2 h) measurableSet_Iic, cdf_eq_real, cdf_eq_real]
    exact le_abs_self _

end Indicator

/-! ### Brownian bridges -/

section Bridge

/-- `cov_P(1_{(−∞, s]}, 1_{(−∞, t]}) = F(s ∧ t) − F(s) F(t)` for the distribution function `F`
of `P`. -/
theorem covariance_iicFn (P : Measure ℝ) [IsProbabilityMeasure P] (s t : ℝ) :
    cov[(iicFn s : ℝ → ℝ), (iicFn t : ℝ → ℝ); P] = cdf P (min s t) - cdf P s * cdf P t := by
  have h := covariance_indicator_one (P := P) (measurableSet_Iic (a := s))
    (measurableSet_Iic (a := t))
  rw [Iic_inter_Iic, ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real] at h
  exact h

/-- **The `F`-Brownian bridge with continuous paths.** For a law `P` on `ℝ` with uniformly
continuous distribution function `F`, there is a process `(X_t)_{t ∈ ℝ}` on a probability space,
with measurable coordinates and every path continuous, which is a centered Gaussian process with
covariance `F(s ∧ t) − F(s) F(t)`. It is constructed as a continuous modification of the limit
of the empirical process indexed by half-lines, the `P`-Brownian bridge of van der Vaart and
Wellner (2023), display (2.1.2), p. 130, and Example 2.1.3, p. 131 (Donsker by Theorem 2.5.6,
p. 194). -/
theorem exists_continuous_cdfBridge (P : Measure ℝ) [IsProbabilityMeasure P]
    (hF : UniformContinuous (cdf P)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure Q ∧ (∀ t, Measurable (X t)) ∧ (∀ ω, Continuous fun t => X t ω) ∧
      IsCenteredGaussianProcess X (fun s t => cdf P (min s t) - cdf P s * cdf P t) Q := by
  have hGi : Integrable (fun _ : ℝ => (1 : ℝ)) P := integrable_const 1
  have hG : ∀ f ∈ iicIndicatorClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z :=
    fun _ hf z => abs_le_one_of_mem_iicIndicatorClass hf z
  have hm : ∀ f ∈ iicIndicatorClass, Measurable f :=
    fun _ hf => measurable_of_mem_iicIndicatorClass hf
  have h2 : ∀ f ∈ iicIndicatorClass, MemLp f 2 P := (isDonskerL2_iicIndicatorClass P).1
  obtain ⟨ν, hν, htight, hw, hmarg⟩ := (isDonskerL2_iicIndicatorClass P).exists_weakConv hm hGi hG
  have hcoord := (isCenteredGaussianProcess_coord_of_marginals hm h2 hmarg).comp_right iicFn
  have hY : IsCenteredGaussianProcess (fun t (z : LInf iicIndicatorClass) => z (iicFn t))
      (fun s t => cdf P (min s t) - cdf P s * cdf P t) ν :=
    ⟨hcoord.isGaussianProcess, hcoord.integral_eq_zero, fun s t => by
      rw [hcoord.covariance_eq s t]; exact covariance_iicFn P s t⟩
  have hc : ∀ᵐ z ∂ν, Continuous fun t => z (iicFn t) := by
    have hu := ae_uniformContinuous_comp_of_weakConv hm h2 hGi hG htight hw iicFn
      fun ε hε => by
        obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hF (ε / 3) (by positivity)
        refine ⟨δ, hδ, fun s s' hss' => ?_⟩
        have h1 := variance_indicator_sub_le (P := P) (measurableSet_Iic (a := s))
          (measurableSet_Iic (a := s'))
        have h3 := measureReal_Iic_diff_Iic_le P s s'
        have h4 := measureReal_Iic_diff_Iic_le P s' s
        have h5 := hd hss'
        rw [Real.dist_eq] at h5
        rw [abs_sub_comm] at h4
        exact h1.trans_lt (by linarith)
    filter_upwards [hu] with z hz using hz.continuous
  have hYm : ∀ t, Measurable fun z : LInf iicIndicatorClass => z (iicFn t) :=
    fun t => (continuous_apply_linf _).measurable
  obtain ⟨X, hXm, hXc, hX, -⟩ := hY.exists_continuous_modification hYm hc
  exact ⟨LInf iicIndicatorClass, inferInstance, ν, X, hν, hXm, hXc, hX⟩

/-- The uniform law on `[0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_unitInterval :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- The distribution function of the uniform law on `[0, 1]` is `x ↦ max (min x 1) 0`. -/
theorem cdf_volume_restrict_unitInterval (x : ℝ) :
    cdf (volume.restrict (Icc (0 : ℝ) 1)) x = max (min x 1) 0 := by
  have := isProbabilityMeasure_volume_restrict_unitInterval
  rw [cdf_eq_real, measureReal_restrict_apply measurableSet_Iic]
  have h : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [h, Real.volume_real_Icc, sub_zero]

/-- The distribution function of the uniform law on `[0, 1]` is uniformly continuous. -/
theorem uniformContinuous_cdf_volume_restrict_unitInterval :
    UniformContinuous (cdf (volume.restrict (Icc (0 : ℝ) 1))) := by
  have h : ⇑(cdf (volume.restrict (Icc (0 : ℝ) 1))) = fun x => max (min x 1) 0 :=
    funext cdf_volume_restrict_unitInterval
  rw [h]
  exact ((LipschitzWith.id.min_const 1).max_const 0).uniformContinuous

/-- On `[0, 1]`, the clamp `max (min x 1) 0` is the identity. -/
theorem max_min_one_zero_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : max (min x 1) 0 = x := by
  rw [min_eq_left hx.2, max_eq_left hx.1]

/-- **Existence of the standard Brownian bridge with continuous paths**, from Donsker's theorem
for the uniform empirical process: there is a process `(X_t)_{t ∈ [0, 1]}` on a probability space
`(Ω, P)`, with measurable coordinates and every path continuous, which is a centered Gaussian
process (all finite-dimensional laws Gaussian) with covariance `s ∧ t − s t`. -/
theorem exists_isCenteredGaussianProcess_brownianBridge :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Icc (0 : ℝ) 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧ (∀ ω, Continuous fun t => X t ω) ∧
      IsCenteredGaussianProcess X (fun s t => min (s : ℝ) t - s * t) P := by
  have := isProbabilityMeasure_volume_restrict_unitInterval
  obtain ⟨Ω, _, Q, X, hQ, hXm, hXc, hX⟩ :=
    exists_continuous_cdfBridge _ uniformContinuous_cdf_volume_restrict_unitInterval
  have hX' := hX.comp_right (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
  refine ⟨Ω, inferInstance, Q, fun t => X t, hQ, fun t => hXm t,
    fun ω => (hXc ω).comp continuous_subtypeVal,
    ⟨hX'.isGaussianProcess, hX'.integral_eq_zero, fun s t => ?_⟩⟩
  rw [hX'.covariance_eq]
  have hst : min (s : ℝ) t ∈ Icc (0 : ℝ) 1 := ⟨le_min s.2.1 t.2.1, (min_le_left _ _).trans s.2.2⟩
  simp only [cdf_volume_restrict_unitInterval, max_min_one_zero_of_mem_Icc s.2,
    max_min_one_zero_of_mem_Icc t.2, max_min_one_zero_of_mem_Icc hst]

/-- **Existence of the standard Brownian bridge with continuous paths** (Mathlib-facing form):
there is a process `(X_t)_{t ∈ [0, 1]}` on a probability space `(Ω, P)`, with measurable
coordinates and every path continuous, such that `X` is a Gaussian process (Mathlib's
`IsGaussianProcess`), `E X_t = 0` and `cov(X_s, X_t) = s ∧ t − s t`. -/
theorem exists_brownianBridge :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Icc (0 : ℝ) 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧ (∀ ω, Continuous fun t => X t ω) ∧
      IsGaussianProcess X P ∧ (∀ t, P[X t] = 0) ∧
      ∀ s t, cov[X s, X t; P] = min (s : ℝ) t - s * t := by
  obtain ⟨Ω, _, P, X, hP, hXm, hXc, hX⟩ := exists_isCenteredGaussianProcess_brownianBridge
  exact ⟨Ω, inferInstance, P, X, hP, hXm, hXc, hX.isGaussianProcess, hX.integral_eq_zero,
    hX.covariance_eq⟩

end Bridge

/-! ### Tied-down Brownian sheets -/

section Quadrant

/-- The class of lower-left quadrant indicators `1_{(−∞, u] × (−∞, v]}` on `ℝ²`. -/
noncomputable def quadIndicatorClass : Set (ℝ × ℝ → ℝ) :=
  range fun p : ℝ × ℝ => (Iic p.1 ×ˢ Iic p.2).indicator fun _ => (1 : ℝ)

/-- `1_{(−∞, u] × (−∞, v]}` as a member of `quadIndicatorClass`. -/
noncomputable def quadFn (p : ℝ × ℝ) : quadIndicatorClass := ⟨_, p, rfl⟩

theorem coe_quadFn (p : ℝ × ℝ) :
    (quadFn p : ℝ × ℝ → ℝ) = (Iic p.1 ×ˢ Iic p.2).indicator fun _ => (1 : ℝ) := rfl

instance : Nonempty quadIndicatorClass := ⟨quadFn 0⟩

theorem measurable_of_mem_quadIndicatorClass {f : ℝ × ℝ → ℝ} (hf : f ∈ quadIndicatorClass) :
    Measurable f := by
  obtain ⟨p, rfl⟩ := hf
  exact measurable_const.indicator (measurableSet_Iic.prod measurableSet_Iic)

theorem abs_le_one_of_mem_quadIndicatorClass {f : ℝ × ℝ → ℝ} (hf : f ∈ quadIndicatorClass)
    (z : ℝ × ℝ) : |f z| ≤ 1 := by
  obtain ⟨p, rfl⟩ := hf
  simp only [indicator]
  split_ifs <;> simp

/-- The quadrant indicators form a VC-subgraph class (`isVCClass_Iic`, `IsVCClass.prod` and
`isVCSubgraph_indicatorClass`). -/
theorem isVCClass_subgraph_quadIndicatorClass : IsVCClass (subgraph '' quadIndicatorClass) := by
  have h := isVCSubgraph_indicatorClass ((isVCClass_Iic (α := ℝ)).prod (isVCClass_Iic (α := ℝ)))
  refine IsVCClass.mono h (image_mono ?_)
  rintro _ ⟨p, rfl⟩
  exact ⟨Iic p.1 ×ˢ Iic p.2, ⟨Iic p.1, ⟨p.1, rfl⟩, Iic p.2, ⟨p.2, rfl⟩, rfl⟩, rfl⟩

/-- The quadrant indicators are pointwise measurable: the quadrants with rational corners
approximate every quadrant pointwise from outside. -/
theorem isPointwiseMeasurable_quadIndicatorClass : IsPointwiseMeasurable quadIndicatorClass := by
  refine ⟨fun _ hf => measurable_of_mem_quadIndicatorClass hf,
    range fun q : ℚ × ℚ => ((quadFn ((q.1 : ℝ), (q.2 : ℝ)) : quadIndicatorClass) : ℝ × ℝ → ℝ),
    ?_, countable_range _, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (quadFn _).2
  · rintro _ ⟨p, rfl⟩
    obtain ⟨a, -, ha, hta⟩ := Real.exists_seq_rat_strictAnti_tendsto p.1
    obtain ⟨b, -, hb, htb⟩ := Real.exists_seq_rat_strictAnti_tendsto p.2
    refine ⟨fun m => (quadFn ((a m : ℝ), (b m : ℝ)) : ℝ × ℝ → ℝ), fun m => ⟨(a m, b m), rfl⟩,
      fun x => ?_⟩
    have key : ∀ (c : ℕ → ℚ) (r y : ℝ), (∀ m, r < c m) →
        Tendsto (fun m => (c m : ℝ)) atTop (𝓝 r) → ∀ᶠ m in atTop, (y ≤ (c m : ℝ) ↔ y ≤ r) := by
      intro c r y hc htc
      rcases le_or_gt y r with h | h
      · exact Eventually.of_forall fun m => ⟨fun _ => h, fun _ => h.trans (hc m).le⟩
      · filter_upwards [htc.eventually (eventually_lt_nhds h)] with m hm
        exact ⟨fun h' => absurd h' (not_le.2 hm), fun h' => absurd h' (not_le.2 h)⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [key a p.1 x.1 ha hta, key b p.2 x.2 hb htb] with m h1 h2
    simp only [coe_quadFn, indicator, mem_prod, mem_Iic, h1, h2]

/-- `cov_κ(1_{(−∞, p]}, 1_{(−∞, p']}) = H(p ∧ p') − H(p) H(p')` for the joint distribution
function `H(u, v) = κ((−∞, u] × (−∞, v])`. -/
theorem covariance_quadFn (κ : Measure (ℝ × ℝ)) [IsProbabilityMeasure κ] (p p' : ℝ × ℝ) :
    cov[(quadFn p : ℝ × ℝ → ℝ), (quadFn p' : ℝ × ℝ → ℝ); κ] =
      κ.real (Iic (min p.1 p'.1) ×ˢ Iic (min p.2 p'.2)) -
        κ.real (Iic p.1 ×ˢ Iic p.2) * κ.real (Iic p'.1 ×ˢ Iic p'.2) := by
  have h := covariance_indicator_one (P := κ)
    (measurableSet_Iic.prod measurableSet_Iic : MeasurableSet (Iic p.1 ×ˢ Iic p.2))
    (measurableSet_Iic.prod measurableSet_Iic : MeasurableSet (Iic p'.1 ×ˢ Iic p'.2))
  rw [prod_inter_prod, Iic_inter_Iic, Iic_inter_Iic] at h
  exact h

/-- `κ(Q_p \ Q_{p'}) ≤ |F₁(u) − F₁(u')| + |F₂(v) − F₂(v')|` for quadrants `Q_p` with corners
`p = (u, v)`, `p' = (u', v')` and the marginal distribution functions `F₁`, `F₂` of `κ`. -/
theorem measureReal_quadrant_diff_le (κ : Measure (ℝ × ℝ)) [IsProbabilityMeasure κ]
    (p p' : ℝ × ℝ) :
    κ.real ((Iic p.1 ×ˢ Iic p.2) \ (Iic p'.1 ×ˢ Iic p'.2)) ≤
      |cdf (κ.map Prod.fst) p.1 - cdf (κ.map Prod.fst) p'.1| +
        |cdf (κ.map Prod.snd) p.2 - cdf (κ.map Prod.snd) p'.2| := by
  have hsub : (Iic p.1 ×ˢ Iic p.2) \ (Iic p'.1 ×ˢ Iic p'.2) ⊆
      Prod.fst ⁻¹' (Iic p.1 \ Iic p'.1) ∪ Prod.snd ⁻¹' (Iic p.2 \ Iic p'.2) := by
    intro x hx
    simp only [Set.mem_sdiff, mem_prod, mem_Iic, mem_union, mem_preimage] at hx ⊢
    tauto
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [← map_measureReal_apply measurable_fst (measurableSet_Iic.diff measurableSet_Iic),
    ← map_measureReal_apply measurable_snd (measurableSet_Iic.diff measurableSet_Iic)]
  exact add_le_add (measureReal_Iic_diff_Iic_le _ _ _) (measureReal_Iic_diff_Iic_le _ _ _)

/-- **The tied-down Brownian sheet with intensity `κ`, continuous paths.** For a law `κ` on `ℝ²`
whose marginal distribution functions are uniformly continuous, there is a process
`(X_p)_{p ∈ ℝ²}` on a probability space, with measurable coordinates and every path continuous,
which is a centered Gaussian process with covariance `H(p ∧ p') − H(p) H(p')`, where
`H(u, v) = κ((−∞, u] × (−∞, v])` and `p ∧ p'` is the coordinatewise minimum. It is constructed
as a continuous modification of the limit of the empirical process indexed by quadrants (van der
Vaart and Wellner (2023), display (2.1.2), p. 130, and Example 2.1.3, p. 131; Donsker by
Theorem 2.5.2, p. 192, and Theorem 2.6.8, p. 207). -/
theorem exists_continuous_bivariateCdfBridge (κ : Measure (ℝ × ℝ)) [IsProbabilityMeasure κ]
    (h₁ : UniformContinuous (cdf (κ.map Prod.fst)))
    (h₂ : UniformContinuous (cdf (κ.map Prod.snd))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (X : ℝ × ℝ → Ω → ℝ),
      IsProbabilityMeasure Q ∧ (∀ p, Measurable (X p)) ∧ (∀ ω, Continuous fun p => X p ω) ∧
      IsCenteredGaussianProcess X (fun p p' => κ.real (Iic (min p.1 p'.1) ×ˢ Iic (min p.2 p'.2)) -
        κ.real (Iic p.1 ×ˢ Iic p.2) * κ.real (Iic p'.1 ×ˢ Iic p'.2)) Q := by
  have hGi : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) κ := integrable_const 1
  have hG : ∀ f ∈ quadIndicatorClass, ∀ z, |f z| ≤ (fun _ : ℝ × ℝ => (1 : ℝ)) z :=
    fun _ hf z => abs_le_one_of_mem_quadIndicatorClass hf z
  have hm : ∀ f ∈ quadIndicatorClass, Measurable f :=
    fun _ hf => measurable_of_mem_quadIndicatorClass hf
  have hone : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 κ := memLp_const 1
  obtain ⟨𝓖, hsep⟩ := isPointwiseMeasurable_quadIndicatorClass.exists_isPointwiseSeparable hG hone
  have hD := isDonskerL2_of_vc isVCClass_subgraph_quadIndicatorClass hm measurable_const hG hone
    hsep
  have h2 : ∀ f ∈ quadIndicatorClass, MemLp f 2 κ := hD.1
  obtain ⟨ν, hν, htight, hw, hmarg⟩ := hD.exists_weakConv hm hGi hG
  have hcoord := (isCenteredGaussianProcess_coord_of_marginals hm h2 hmarg).comp_right quadFn
  have hY : IsCenteredGaussianProcess (fun p (z : LInf quadIndicatorClass) => z (quadFn p))
      (fun p p' => κ.real (Iic (min p.1 p'.1) ×ˢ Iic (min p.2 p'.2)) -
        κ.real (Iic p.1 ×ˢ Iic p.2) * κ.real (Iic p'.1 ×ˢ Iic p'.2)) ν :=
    ⟨hcoord.isGaussianProcess, hcoord.integral_eq_zero, fun p p' => by
      rw [hcoord.covariance_eq p p']; exact covariance_quadFn κ p p'⟩
  have hc : ∀ᵐ z ∂ν, Continuous fun p => z (quadFn p) := by
    have hu := ae_uniformContinuous_comp_of_weakConv hm h2 hGi hG htight hw quadFn
      fun ε hε => by
        obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.uniformContinuous_iff.1 h₁ (ε / 5) (by positivity)
        obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.uniformContinuous_iff.1 h₂ (ε / 5) (by positivity)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p p' hpp' => ?_⟩
        rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hpp'
        have h1 := variance_indicator_sub_le (P := κ)
          (measurableSet_Iic.prod measurableSet_Iic : MeasurableSet (Iic p.1 ×ˢ Iic p.2))
          (measurableSet_Iic.prod measurableSet_Iic : MeasurableSet (Iic p'.1 ×ˢ Iic p'.2))
        have h3 := measureReal_quadrant_diff_le κ p p'
        have h4 := measureReal_quadrant_diff_le κ p' p
        have e1 := hd₁ hpp'.1.1
        have e2 := hd₂ hpp'.2.2
        rw [Real.dist_eq] at e1 e2
        rw [abs_sub_comm (cdf (κ.map Prod.fst) p'.1), abs_sub_comm (cdf (κ.map Prod.snd) p'.2)]
          at h4
        exact h1.trans_lt (by linarith)
    filter_upwards [hu] with z hz using hz.continuous
  have hYm : ∀ p, Measurable fun z : LInf quadIndicatorClass => z (quadFn p) :=
    fun p => (continuous_apply_linf _).measurable
  obtain ⟨X, hXm, hXc, hX, -⟩ := hY.exists_continuous_modification hYm hc
  exact ⟨LInf quadIndicatorClass, inferInstance, ν, X, hν, hXm, hXc, hX⟩

end Quadrant

/-! ### Tied-down Brownian sheets on the unit square -/

section Copula

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A coordinate of a centered Gaussian process with zero variance vanishes almost surely. -/
theorem IsCenteredGaussianProcess.ae_eq_zero {X : T → Ω → ℝ} {K : T → T → ℝ}
    (hX : IsCenteredGaussianProcess X K P) {t : T} (ht : K t t = 0) : X t =ᵐ[P] 0 := by
  have h2 := (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hint : Integrable (fun ω => X t ω ^ 2) P := h2.integrable_sq
  have h0 : ∫ ω, X t ω ^ 2 ∂P = 0 := by
    have h := hX.covariance_eq t t
    rw [ht] at h
    unfold covariance at h
    rw [hX.integral_eq_zero t] at h
    simpa [sq] using h
  have h := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X t ω)) hint).1 h0
  filter_upwards [h] with ω hω
  simpa using hω

/-- If the first marginal of `κ` is the uniform law on `[0, 1]`, then `κ((−∞, 0] × s) = 0`. -/
theorem measureReal_Iic_zero_prod_eq_zero {κ : Measure (ℝ × ℝ)} [IsProbabilityMeasure κ]
    (hfst : κ.map Prod.fst = volume.restrict (Icc (0 : ℝ) 1)) (s : Set ℝ) :
    κ.real (Iic 0 ×ˢ s) = 0 := by
  have := isProbabilityMeasure_volume_restrict_unitInterval
  refine le_antisymm ?_ measureReal_nonneg
  calc κ.real (Iic 0 ×ˢ s) ≤ κ.real (Prod.fst ⁻¹' Iic 0) :=
        measureReal_mono (prod_subset_preimage_fst _ _)
    _ = (κ.map Prod.fst).real (Iic 0) :=
        (map_measureReal_apply measurable_fst measurableSet_Iic).symm
    _ = 0 := by rw [hfst, ← cdf_eq_real, cdf_volume_restrict_unitInterval]; simp

/-- If the second marginal of `κ` is the uniform law on `[0, 1]`, then `κ(s × (−∞, 0]) = 0`. -/
theorem measureReal_prod_Iic_zero_eq_zero {κ : Measure (ℝ × ℝ)} [IsProbabilityMeasure κ]
    (hsnd : κ.map Prod.snd = volume.restrict (Icc (0 : ℝ) 1)) (s : Set ℝ) :
    κ.real (s ×ˢ Iic 0) = 0 := by
  have := isProbabilityMeasure_volume_restrict_unitInterval
  refine le_antisymm ?_ measureReal_nonneg
  calc κ.real (s ×ˢ Iic 0) ≤ κ.real (Prod.snd ⁻¹' Iic 0) :=
        measureReal_mono (prod_subset_preimage_snd _ _)
    _ = (κ.map Prod.snd).real (Iic 0) :=
        (map_measureReal_apply measurable_snd measurableSet_Iic).symm
    _ = 0 := by rw [hsnd, ← cdf_eq_real, cdf_volume_restrict_unitInterval]; simp

/-- **Existence of the tied-down Brownian sheet with intensity a copula, with continuous paths.**
Let `κ` be a law on `ℝ²` whose two marginals are the uniform law on `[0, 1]`, and let
`C(u, v) = κ((−∞, u] × (−∞, v])` be its distribution function (a copula on `[0, 1]²`). There is a
process `(X_p)_{p ∈ [0, 1]²}` on a probability space, with measurable coordinates, every path
continuous and vanishing on the lower boundary (`X(0, t) = X(t, 0) = 0`), which is a centered
Gaussian process with covariance `C(u ∧ u', v ∧ v') − C(u, v) C(u', v')`. -/
theorem exists_isCenteredGaussianProcess_tiedDownSheet (κ : Measure (ℝ × ℝ))
    (hfst : κ.map Prod.fst = volume.restrict (Icc (0 : ℝ) 1))
    (hsnd : κ.map Prod.snd = volume.restrict (Icc (0 : ℝ) 1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ p, Measurable (X p)) ∧ (∀ ω, Continuous fun p => X p ω) ∧
      (∀ ω t, X (0, t) ω = 0 ∧ X (t, 0) ω = 0) ∧
      IsCenteredGaussianProcess X (fun p p' =>
        κ.real (Iic (min (p.1 : ℝ) p'.1) ×ˢ Iic (min (p.2 : ℝ) p'.2)) -
          κ.real (Iic (p.1 : ℝ) ×ˢ Iic (p.2 : ℝ)) *
            κ.real (Iic (p'.1 : ℝ) ×ˢ Iic (p'.2 : ℝ))) P := by
  have := isProbabilityMeasure_volume_restrict_unitInterval
  have : IsProbabilityMeasure κ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1
      (by rw [hfst]; infer_instance)
  have h₁ : UniformContinuous (cdf (κ.map Prod.fst)) := by
    rw [hfst]; exact uniformContinuous_cdf_volume_restrict_unitInterval
  have h₂ : UniformContinuous (cdf (κ.map Prod.snd)) := by
    rw [hsnd]; exact uniformContinuous_cdf_volume_restrict_unitInterval
  obtain ⟨Ω, _, Q, X, hQ, hXm, hXc, hX⟩ := exists_continuous_bivariateCdfBridge κ h₁ h₂
  let e : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ × ℝ := fun p => ((p.1 : ℝ), (p.2 : ℝ))
  have he : Continuous e := continuous_subtypeVal.prodMap continuous_subtypeVal
  have hY := hX.comp_right e
  -- the coordinates on the lower boundary vanish almost surely
  have hz : ∀ t : Icc (0 : ℝ) 1,
      (∀ᵐ ω ∂Q, X (e (0, t)) ω = 0) ∧ ∀ᵐ ω ∂Q, X (e (t, 0)) ω = 0 := by
    intro t
    refine ⟨?_, ?_⟩
    · have h := hY.ae_eq_zero (t := ((0 : Icc (0 : ℝ) 1), t)) (by
        simp only [e, Set.Icc.coe_zero, min_self]
        rw [measureReal_Iic_zero_prod_eq_zero hfst]; ring)
      filter_upwards [h] with ω hω using hω
    · have h := hY.ae_eq_zero (t := (t, (0 : Icc (0 : ℝ) 1))) (by
        simp only [e, Set.Icc.coe_zero, min_self]
        rw [measureReal_prod_Iic_zero_eq_zero hsnd]; ring)
      filter_upwards [h] with ω hω using hω
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) 1)
  have := hDc.to_subtype
  have hD : ∀ᵐ ω ∂Q, ∀ d : D, X (e (0, d)) ω = 0 ∧ X (e (d, 0)) ω = 0 :=
    ae_all_iff.2 fun d => (hz d).1.and (hz d).2
  have hp : ∀ᵐ ω ∂Q, (Continuous fun p => X (e p) ω) ∧
      ∀ t, X (e (0, t)) ω = 0 ∧ X (e (t, 0)) ω = 0 := by
    filter_upwards [hD] with ω hω
    have hc : Continuous fun p => X (e p) ω := (hXc ω).comp he
    refine ⟨hc, fun t => ⟨?_, ?_⟩⟩
    · have h := Continuous.ext_on hDd (hc.comp (continuous_const.prodMk continuous_id))
        continuous_const fun d hd => (hω ⟨d, hd⟩).1
      exact congrFun h t
    · have h := Continuous.ext_on hDd (hc.comp (continuous_id.prodMk continuous_const))
        continuous_const fun d hd => (hω ⟨d, hd⟩).2
      exact congrFun h t
  obtain ⟨Z, hZm, hZp, hZY⟩ := exists_modification_forall_of_ae
    (p := fun x : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ =>
      Continuous x ∧ ∀ t, x (0, t) = 0 ∧ x (t, 0) = 0)
    ⟨continuous_zero, fun _ => ⟨rfl, rfl⟩⟩ hp fun p => hXm (e p)
  exact ⟨Ω, inferInstance, Q, Z, hQ, hZm, fun ω => (hZp ω).1, fun ω t => (hZp ω).2 t,
    hY.congr fun p => (hZY p).symm⟩

/-- **Existence of the tied-down Brownian sheet with intensity a copula** (Mathlib-facing form).
For a law `κ` on `ℝ²` with uniform marginals on `[0, 1]` and distribution function
`C(u, v) = κ((−∞, u] × (−∞, v])`, there is a process `(X_p)_{p ∈ [0, 1]²}` on a probability space
`(Ω, P)`, with measurable coordinates, every path continuous and vanishing on the lower boundary,
such that `X` is a Gaussian process (Mathlib's `IsGaussianProcess`), `E X_p = 0` and
`cov(X_p, X_{p'}) = C(u ∧ u', v ∧ v') − C(u, v) C(u', v')` for `p = (u, v)`, `p' = (u', v')`. -/
theorem exists_tiedDownBrownianSheet (κ : Measure (ℝ × ℝ))
    (hfst : κ.map Prod.fst = volume.restrict (Icc (0 : ℝ) 1))
    (hsnd : κ.map Prod.snd = volume.restrict (Icc (0 : ℝ) 1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ p, Measurable (X p)) ∧ (∀ ω, Continuous fun p => X p ω) ∧
      (∀ ω t, X (0, t) ω = 0 ∧ X (t, 0) ω = 0) ∧
      IsGaussianProcess X P ∧ (∀ p, P[X p] = 0) ∧
      ∀ p p', cov[X p, X p'; P] =
        κ.real (Iic (min (p.1 : ℝ) p'.1) ×ˢ Iic (min (p.2 : ℝ) p'.2)) -
          κ.real (Iic (p.1 : ℝ) ×ˢ Iic (p.2 : ℝ)) * κ.real (Iic (p'.1 : ℝ) ×ˢ Iic (p'.2 : ℝ)) := by
  obtain ⟨Ω, _, P, X, hP, hXm, hXc, hX0, hX⟩ :=
    exists_isCenteredGaussianProcess_tiedDownSheet κ hfst hsnd
  exact ⟨Ω, inferInstance, P, X, hP, hXm, hXc, hX0, hX.isGaussianProcess, hX.integral_eq_zero,
    hX.covariance_eq⟩

/-- **The standard tied-down Brownian sheet** (independence copula `C(u, v) = u v`): there is a
process `(X_p)_{p ∈ [0, 1]²}` on a probability space `(Ω, P)`, with measurable coordinates, every
path continuous and vanishing on the lower boundary, such that `X` is a Gaussian process,
`E X_p = 0` and `cov(X_p, X_{p'}) = (u ∧ u')(v ∧ v') − u v u' v'`. -/
theorem exists_standardTiedDownBrownianSheet :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ p, Measurable (X p)) ∧ (∀ ω, Continuous fun p => X p ω) ∧
      (∀ ω t, X (0, t) ω = 0 ∧ X (t, 0) ω = 0) ∧
      IsGaussianProcess X P ∧ (∀ p, P[X p] = 0) ∧
      ∀ p p', cov[X p, X p'; P] =
        min (p.1 : ℝ) p'.1 * min (p.2 : ℝ) p'.2 - p.1 * p.2 * (p'.1 * p'.2) := by
  have := isProbabilityMeasure_volume_restrict_unitInterval
  set U := volume.restrict (Icc (0 : ℝ) 1)
  have hfst : (U.prod U).map Prod.fst = U := by rw [Measure.map_fst_prod]; simp
  have hsnd : (U.prod U).map Prod.snd = U := by rw [Measure.map_snd_prod]; simp
  obtain ⟨Ω, _, P, X, hP, hXm, hXc, hX0, hXg, hXi, hXc'⟩ :=
    exists_tiedDownBrownianSheet (U.prod U) hfst hsnd
  refine ⟨Ω, inferInstance, P, X, hP, hXm, hXc, hX0, hXg, hXi, fun p p' => ?_⟩
  have hU : ∀ a b : ℝ, (U.prod U).real (Iic a ×ˢ Iic b) = max (min a 1) 0 * max (min b 1) 0 :=
    fun a b => by
      rw [measureReal_prod_prod, ← cdf_eq_real, ← cdf_eq_real, cdf_volume_restrict_unitInterval,
        cdf_volume_restrict_unitInterval]
  have hm : ∀ a b : Icc (0 : ℝ) 1, min (a : ℝ) b ∈ Icc (0 : ℝ) 1 :=
    fun a b => ⟨le_min a.2.1 b.2.1, (min_le_left _ _).trans a.2.2⟩
  rw [hXc', hU, hU, hU, max_min_one_zero_of_mem_Icc (hm _ _), max_min_one_zero_of_mem_Icc (hm _ _),
    max_min_one_zero_of_mem_Icc p.1.2, max_min_one_zero_of_mem_Icc p.2.2,
    max_min_one_zero_of_mem_Icc p'.1.2, max_min_one_zero_of_mem_Icc p'.2.2]

/-- **The completely tucked Brownian sheet**: there is a process `(X_p)_{p ∈ [0, 1]²}` on a
probability space `(Ω, P)`, with measurable coordinates, every path continuous and vanishing on the
whole boundary of `[0, 1]²` (`X(0, t) = X(t, 0) = X(1, t) = X(t, 1) = 0`), such that `X` is a
Gaussian process, `E X_p = 0` and `cov(X_p, X_{p'}) = (u ∧ u' − u u')(v ∧ v' − v v')` for
`p = (u, v)`, `p' = (u', v')`. It is constructed as
`B(u, v) − u B(1, v) − v B(u, 1) + u v B(1, 1)` for the standard tied-down Brownian sheet `B`
(`exists_standardTiedDownBrownianSheet`). -/
theorem exists_completelyTuckedBrownianSheet :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ p, Measurable (X p)) ∧ (∀ ω, Continuous fun p => X p ω) ∧
      (∀ ω t, X (0, t) ω = 0 ∧ X (t, 0) ω = 0 ∧ X (1, t) ω = 0 ∧ X (t, 1) ω = 0) ∧
      IsGaussianProcess X P ∧ (∀ p, P[X p] = 0) ∧
      ∀ p p', cov[X p, X p'; P] =
        (min (p.1 : ℝ) p'.1 - p.1 * p'.1) * (min (p.2 : ℝ) p'.2 - p.2 * p'.2) := by
  obtain ⟨Ω, _, P, T, hP, hTm, hTc, hT0, hTg, hTi, hTc'⟩ := exists_standardTiedDownBrownianSheet
  let o : Icc (0 : ℝ) 1 := 1
  let pt : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Fin 4 → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
    fun p => ![p, (o, p.2), (p.1, o), (o, o)]
  let cf : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Fin 4 → ℝ :=
    fun p => ![1, -(p.1 : ℝ), -(p.2 : ℝ), (p.1 : ℝ) * p.2]
  let X : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Ω → ℝ := fun p ω => ∑ i, cf p i * T (pt p i) ω
  have hX : ∀ p, (fun ω => X p ω) = fun ω => T p ω - (p.1 : ℝ) * T (o, p.2) ω -
      (p.2 : ℝ) * T (p.1, o) ω + (p.1 : ℝ) * p.2 * T (o, o) ω := by
    intro p
    funext ω
    simp only [X, cf, pt, Fin.sum_univ_four]
    simp
    ring
  have h2 : ∀ q, MemLp (T q) 2 P := fun q => (hTg.hasGaussianLaw_eval q).memLp_two
  refine ⟨Ω, inferInstance, P, X, hP, fun p => ?_, fun ω => ?_, fun ω t => ?_, ?_, fun p => ?_,
    fun p p' => ?_⟩
  · show Measurable fun ω => X p ω
    rw [hX p]
    exact (((hTm p).sub ((hTm _).const_mul _)).sub ((hTm _).const_mul _)).add
      ((hTm _).const_mul _)
  · have hc := hTc ω
    have h : (fun p => X p ω) = fun p => T p ω - (p.1 : ℝ) * T (o, p.2) ω -
        (p.2 : ℝ) * T (p.1, o) ω + (p.1 : ℝ) * p.2 * T (o, o) ω :=
      funext fun p => congrFun (hX p) ω
    rw [h]
    fun_prop
  · have h := fun p => congrFun (hX p) ω
    have hA : ∀ t, T (0, t) ω = 0 := fun t => (hT0 ω t).1
    have hB : ∀ t, T (t, 0) ω = 0 := fun t => (hT0 ω t).2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp [o, hA, hB]
  · classical
    refine hTg.of_isGaussianProcess fun p => ⟨Finset.univ.image (pt p),
      { toFun := fun x => ∑ i, cf p i * x ⟨pt p i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        map_add' := ?_
        map_smul' := ?_ }, fun ω => rfl⟩
    · intro x y
      simp [mul_add, Finset.sum_add_distrib]
    · intro c x
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  · show ∫ ω, ∑ i, cf p i * T (pt p i) ω ∂P = 0
    rw [integral_finsetSum _ fun i _ => ((h2 _).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hTi]
  · show cov[fun ω => ∑ i, cf p i * T (pt p i) ω, fun ω => ∑ j, cf p' j * T (pt p' j) ω; P] = _
    rw [covariance_fun_sum_fun_sum (fun i => (h2 _).const_mul _) (fun j => (h2 _).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hTc', Fin.sum_univ_four]
    have hu : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hv : (p.2 : ℝ) ≤ 1 := p.2.2.2
    have hu' : (p'.1 : ℝ) ≤ 1 := p'.1.2.2
    have hv' : (p'.2 : ℝ) ≤ 1 := p'.2.2.2
    simp [cf, pt, o, min_eq_left hu, min_eq_left hv, min_eq_right hu', min_eq_right hv']
    ring

end Copula

end EmpiricalProcess
