/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ContiguousAlternativesCentered
import EmpiricalProcess.Statistics.GaussianNormContinuity

/-!
# Level and local power of the Kolmogorov–Smirnov test (Example 3.11.13)

van der Vaart and Wellner (2023), §3.11.1, Example 3.11.13 (p. 555). For a `P₀`-Donsker class `𝓕`
the test that rejects `H₀ : P = P₀` when `√n‖ℙₙ − P₀‖_𝓕 > c` has, along alternatives `Pₙ`
satisfying (3.11.10) with score `h`, local power `P*_{Pₙ}(√n‖ℙₙ − P₀‖_𝓕 > c) →
P(‖𝔾(f) + P₀fh‖_𝓕 > c)`, where `𝔾` is a tight `P₀`-Brownian bridge. With `c = c_α` the upper
`α`-quantile of `‖𝔾‖_𝓕` the test has asymptotic level `α`.

`tendsto_measure_norm_gt_of_differentiableInQuadraticMean` (in
`EmpiricalProcess.Statistics.ContiguousAlternativesCentered`) gives the one-sided bounds and the
limit when `‖𝔾 + P₀(·h)‖_𝓕` has no atom at `c`. This file proves that the atom condition holds
for every `c` as soon as `𝔾 ≢ 0`, which gives the book's statement in that case.

## Main results

* `map_add_absolutelyContinuous_of_weakConv_empProc`: the law of `𝔾 + P₀(·h)` is absolutely
  continuous with respect to the law of `𝔾`; it is the limit law `L(B) = E 1_B(𝔾) e^{𝔾h − P₀h²/2}`
  of Le Cam's third lemma (identified through its marginals, Example 3.11.8). The coordinates of
  `𝔾` are `N(0, Var_{P₀} f)` and its finite-dimensional marginals are centered normal.
* `tendsto_measure_norm_gt_of_differentiableInQuadraticMean_of_ne_dirac`: **Example 3.11.13** in
  the book's form when `𝔾 ≢ 0` (the law `ν` of `𝔾` is not `δ₀`): for every real `c` the local
  power converges to `P(‖𝔾 + P₀(·h)‖_𝓕 > c)`, and under the null hypothesis
  `P₀ⁿ(√n‖ℙₙ − P₀‖_𝓕 > c) → P(‖𝔾‖_𝓕 > c)` (asymptotic level `α` for `c` with
  `P(‖𝔾‖_𝓕 > c) = α`: since the law of `‖𝔾‖_𝓕` has no atoms, such a `c` exists for
  `0 < α < 1` and is the upper `α`-quantile `c_α`; that existence is not stated as a lemma).
* `tendsto_measure_norm_gt_of_differentiableInQuadraticMean_of_variance_pos`: the same with the
  explicit condition `Var_{P₀} f > 0` for some `f ∈ 𝓕`, which implies `𝔾 ≢ 0`.
* `tendsto_measure_norm_gt_linPath_singleton`: non-vacuity, with every hypothesis discharged and a
  nonzero shift.

## Deviations

* The null law `P₀` is written `P` and `F = 𝓕`. Example 3.11.13 assumes only that `𝓕` is
  `P`-Donsker; added here, from the hypotheses of Theorem 3.11.12 on which the example rests, are
  `‖P‖_𝓕 < ∞`, measurability of the members of `𝓕` and of `h`, and `𝓕 ⊆ L₂(P)`.
* The book states the limit without any condition. If `𝔾 ≡ 0` and `c = 0` it fails (atomless `P`,
  `𝓕 = {1_{{x}} : x ∈ 𝒳}` (measurable singletons), `h = 0`: the power is `1` and
  `P(‖𝔾‖_𝓕 > 0) = 0`; see
  `tendsto_measure_norm_gt_of_differentiableInQuadraticMean`). Here `𝔾 ≢ 0` is assumed, as
  `ν ≠ δ₀` or as `Var_P f > 0` for some `f ∈ 𝓕`; for `𝔾 ≡ 0` and `c ≠ 0` the limit holds as well
  (then `P(·h) = 0`, since each `f` is `P`-a.s. constant and `Ph = 0`, so the atom is at `0`)
  but is not stated.
* The continuity of the law of `‖𝔾 + P(·h)‖_𝓕` comes from the absolute continuity above and
  Corollary A.2.10 for the centered law of `𝔾` (`measure_norm_eq_eq_zero_of_isTight`), proved from
  the Ehrhard–Latała–Borell inequality (Proposition A.2.7). The book does not justify this step.
* Not formalized: the consistency of the test against fixed alternatives `P` with `𝓕` `P`-Donsker
  and `‖P − P₀‖_𝓕 > 0`, which the book asserts in the same example.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section Shift

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The shifted Brownian bridge is absolutely continuous with respect to the Brownian bridge**
(van der Vaart and Wellner (2023), Example 3.11.8 and Theorem 3.11.12, pp. 552–555). Let `𝓕` be a
pointwise centered-bounded class of measurable `L₂(P)` functions with `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` on
`(𝒳^∞, P^∞)`, `ν` tight, and let `h ∈ L₂(P)` be measurable with `Ph = 0` and `cv(f) = P(fh)`.
Then the law of `𝔾 + cv`, `𝔾 ~ ν`, is absolutely continuous with respect to `ν`. Also, the
coordinates of `ν` are `N(0, Var_P f)` and its finite-dimensional marginals are centered normal.

The proof identifies `ν(· − cv)` with the limit law `L(B) = E 1_B(𝔾) e^{𝔾h − Ph²/2}` of Le Cam's
third lemma through the marginals (`leCamLaw_map_coordVec_eq`) and the tightness of both laws, as
in the proof of `weakConv_empProc_of_lan`, but without the likelihood ratios: only the joint
limit of `(𝔾ₙ, 𝔾ₙh)` is used. -/
theorem map_add_absolutelyContinuous_of_weakConv_empProc {h : 𝒳 → ℝ} (hhm : Measurable h)
    (hh2 : MemLp h 2 P) (hh0 : ∫ x, h x ∂P = 0)
    {𝓕 : Set (𝒳 → ℝ)} (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hν : WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω))
      atTop ν)
    {cv : LInf 𝓕} (hcv : ∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P) :
    ν.map (· + cv) ≪ ν ∧
      (∀ k (c : Fin k → 𝓕), ∃ S : Matrix (Fin k) (Fin k) ℝ,
        ν.map (coordVec c) = multivariateGaussian 0 S) ∧
      ∀ f : 𝓕, ν.map (fun z => z f) = gaussianReal 0 (Var[(f : 𝒳 → ℝ); P]).toNNReal := by
  classical
  set H : Set (𝒳 → ℝ) := {h} with hH
  let h₀ : H := ⟨h, rfl⟩
  obtain ⟨hBh, νh, hνhp, hνht, hνhw⟩ := isDonsker_singleton (P := P) hhm hh2
  have hT𝓕 : AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop := hν.asymptoticallyTight_of_isTight hνt
  have hTH : AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hBh (seqTake n ω)) atTop :=
    hνhw.asymptoticallyTight_of_isTight hνht
  have hmem : ∀ g : H, (g : 𝒳 → ℝ) = h := fun g => g.2
  have hm : ∀ t : 𝓕 ⊕ H, Measurable (sumVal t) := by
    rintro (f | g)
    · exact hFm f f.2
    · show Measurable (g : 𝒳 → ℝ); rw [hmem g]; exact hhm
  have h2 : ∀ t : 𝓕 ⊕ H, MemLp (sumVal t) 2 P := by
    rintro (f | g)
    · exact hF2 f f.2
    · show MemLp (g : 𝒳 → ℝ) 2 P; rw [hmem g]; exact hh2
  have : Nonempty (𝓕 ⊕ H) := ⟨Sum.inr h₀⟩
  obtain ⟨ν', hν'p, hν't, hν'w, hν'm⟩ := exists_weakConv_sumLInf_empProc hB hBh hm h2 hT𝓕 hTH
  have hmp : MeasurePreserving (canonSample 0) (canonLaw P) P :=
    ⟨measurable_canonSample 0, map_canonSample P 0⟩
  set K : 𝓕 ⊕ H → 𝓕 ⊕ H → ℝ := fun a b =>
    cov[sumVal a ∘ canonSample 0, sumVal b ∘ canonSample 0; canonLaw P] with hKdef
  have hKs : ∀ a b, K a b = K b a := fun a b => covariance_comm _ _
  have hKpsd : ∀ k (c : Fin k → 𝓕 ⊕ H), (Matrix.of fun j l => K (c j) (c l)).PosSemidef :=
    fun k c => posSemidef_empiricalCovMatrix fun j => (h2 (c j)).comp_measurePreserving hmp
  have hmarg : ∀ k (c : Fin k → 𝓕 ⊕ H),
      ν'.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l)) :=
    hν'm
  have hKh : ∀ t : 𝓕 ⊕ H, K t (Sum.inr h₀) = ∫ x, sumVal t x * h x ∂P := fun t =>
    covariance_canonSample_of_integral_eq_zero (hm t) hhm (h2 t) hh2 hh0
  set s : ℝ := ∫ x, h x ^ 2 ∂P with hsdef
  have hs : K (Sum.inr h₀) (Sum.inr h₀) = s := by
    rw [hKh]; simp only [hsdef, sq]; rfl
  have hcvK : ∀ f : 𝓕, cv f = K (Sum.inl f) (Sum.inr h₀) := fun f => by rw [hcv, hKh]; rfl
  -- `ν` is the first marginal of `ν'`
  have hνeq : ν = ν'.map lInfInl := by
    have h1 := hν'w.map continuous_lInfInl
    have heq : (fun n (ω : ℕ → 𝒳) => lInfInl (sumLInf (empProcLInfOf P hB (seqTake n ω),
        empProcLInfOf P hBh (seqTake n ω)))) = fun n ω => empProcLInfOf P hB (seqTake n ω) := by
      funext n ω
      exact lInfInl_sumLInf _
    rw [heq] at h1
    exact WeakConv.unique hν h1
  have hmargν : ∀ k (c : Fin k → 𝓕), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => K (Sum.inl (c j)) (Sum.inl (c l))) := by
    intro k c
    rw [hνeq, Measure.map_map (continuous_coordVec c).measurable continuous_lInfInl.measurable]
    exact hmarg k (fun j => Sum.inl (c j))
  -- the coordinates of `ν`
  have hcoord : ∀ f : 𝓕, ν.map (fun z => z f) =
      gaussianReal 0 (Var[(f : 𝒳 → ℝ); P]).toNNReal := by
    intro f
    have h1 := map_apply_linf_eq_gaussianReal hKpsd hmarg (Sum.inl f)
    have hc : (fun z : LInf 𝓕 => z f) ∘ lInfInl = fun z : LInf (𝓕 ⊕ H) => z (Sum.inl f) := rfl
    have hKf : K (Sum.inl f) (Sum.inl f) = Var[(f : 𝒳 → ℝ); P] := by
      have hfm : Measurable (f : 𝒳 → ℝ) := hFm f f.2
      show cov[(f : 𝒳 → ℝ) ∘ canonSample 0, (f : 𝒳 → ℝ) ∘ canonSample 0; canonLaw P] = _
      rw [covariance_self (hfm.comp (measurable_canonSample 0)).aemeasurable,
        ← variance_map (by rw [map_canonSample P 0]; exact hfm.aemeasurable)
          (measurable_canonSample 0).aemeasurable, map_canonSample P 0]
    rw [hνeq, Measure.map_map (continuous_apply_linf f).measurable continuous_lInfInl.measurable,
      hc, h1, hKf]
  -- the Le Cam limit law `M`
  set M := ν'.map (tiltPair h₀ s) with hMdef
  have htm : Measurable (tiltPair (S := 𝓕) h₀ s) := (continuous_tiltPair h₀ s).measurable
  have : IsProbabilityMeasure M := inferInstance
  have hL : ∀ k (c : Fin k → 𝓕),
      (leCamLaw M).map (coordVec c) = ((ν'.map lInfInl).map (· + cv)).map (coordVec c) := by
    intro k c
    have := leCamLaw_map_coordVec_eq hKs hKpsd hmarg h₀ hcvK c
    rwa [hs] at this
  have hLp : IsProbabilityMeasure (leCamLaw M) := ⟨by
    have h0 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 0)) => m univ)
      (hL 0 Fin.elim0)
    simp only [Measure.map_apply (continuous_coordVec _).measurable MeasurableSet.univ,
      preimage_univ] at h0
    rw [h0, ← hνeq]
    exact measure_univ⟩
  have hLt := leCamLaw_isTight M fun ε hε => by
    obtain ⟨K, hK, hνK⟩ := hνt ε hε
    refine ⟨K, hK, hνK.trans (le_of_eq ?_)⟩
    rw [hνeq, Measure.map_apply continuous_lInfInl.measurable hK.isClosed.measurableSet, hMdef,
      Measure.map_apply htm (measurable_fst hK.isClosed.measurableSet)]
    congr 1
  have : IsProbabilityMeasure (ν.map (· + cv)) := inferInstance
  have hLeq : leCamLaw M = ν.map (· + cv) := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hLt (isTight_map_of_continuous hνt
      (continuous_id.add continuous_const)) fun k c => ?_
    rw [hνeq]
    exact hL k c
  -- absolute continuity of the Le Cam law
  have hac : leCamLaw M ≪ ν := by
    have h1 : (M.withDensity fun p => ENNReal.ofReal p.2) ≪ M :=
      withDensity_absolutelyContinuous _ _
    have h3 : M.map Prod.fst = ν := by
      rw [hMdef, Measure.map_map measurable_fst htm, hνeq]
      rfl
    have h2 := h1.map measurable_fst
    rw [h3] at h2
    exact h2
  exact ⟨hLeq ▸ hac, fun k c => ⟨_, hmargν k c⟩, hcoord⟩

end Shift

section PowerKS

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)] {h : 𝒳 → ℝ}

/-- **Example 3.11.13** (power of the Kolmogorov–Smirnov test, p. 555), in the book's form for a
non-degenerate Brownian bridge. Let `𝓕` be a `P`-Donsker class of measurable `L₂(P)` functions
with `‖P‖_𝓕 < ∞` (added to the example's `P`-Donsker hypothesis, from Theorem 3.11.12) and let
the alternatives `Pₙ` satisfy (3.11.10) with a measurable `h`. Let `ν` be the law of the tight
Brownian bridge `𝔾` (the null limit of `𝔾ₙ = √n(ℙₙ − P)`) and `cv = P(·h)`. If `ν ≠ δ₀`
(`𝔾 ≢ 0`), then for every real `c` the law of `‖𝔾 + cv‖_𝓕` has no atom at `c`, the local
power `Pₙⁿ(√n‖ℙₙ − P‖_𝓕 > c)` (an outer probability) converges to `P(‖𝔾 + P(·h)‖_𝓕 > c)`,
and under the null hypothesis `Pⁿ(√n‖ℙₙ − P‖_𝓕 > c) → P(‖𝔾‖_𝓕 > c)`: for `c = c_α` with
`P(‖𝔾‖_𝓕 > c_α) = α` (the upper `α`-quantile, which exists for `0 < α < 1` by this continuity)
the test has asymptotic level `α`. The null law `P₀` of the book is `P`. Without `𝔾 ≢ 0` the
book's statement fails for `c = 0` (see `tendsto_measure_norm_gt_of_differentiableInQuadraticMean`).
-/
theorem tendsto_measure_norm_gt_of_differentiableInQuadraticMean_of_ne_dirac
    (hhm : Measurable h) (hdqm : DifferentiableInQuadraticMean P Pn h) {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      (∀ f : 𝓕, ν.map (fun z => z f) = gaussianReal 0 (Var[(f : 𝒳 → ℝ); P]).toNNReal) ∧
      ∃ cv : LInf 𝓕, (∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P) ∧
      (ν ≠ Measure.dirac 0 → ∀ c : ℝ,
        ν.map (· + cv) {z | ‖z‖ = c} = 0 ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => Pn n) {y | c < ‖empProcLInfOf P hB y‖})
          atTop (𝓝 (ν.map (· + cv) {z | c < ‖z‖})) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {y | c < ‖empProcLInfOf P hB y‖})
          atTop (𝓝 (ν {z | c < ‖z‖}))) := by
  obtain ⟨hB, ν, hν, htight, hnull, cv, hcv, -, halt⟩ :=
    weakConv_empProc_of_differentiableInQuadraticMean hhm hdqm hD hFm hF2 hM
  have hh2 : MemLp h 2 P := memLp_two_of_differentiableInQuadraticMean hhm hdqm
  have hh0 : ∫ x, h x ∂P = 0 := integral_eq_zero_of_differentiableInQuadraticMean hhm hdqm
  obtain ⟨hac, hmarg, hcoord⟩ :=
    map_add_absolutelyContinuous_of_weakConv_empProc hhm hh2 hh0 hB hFm hF2 htight hnull hcv
  refine ⟨hB, ν, hν, htight, hnull, hcoord, cv, hcv, fun hne c => ?_⟩
  have h0 : ν {z | ‖z‖ = c} = 0 := measure_norm_eq_eq_zero_of_isTight htight hmarg hne c
  have hshift : ν.map (· + cv) {z | ‖z‖ = c} = 0 := hac h0
  have hnullpi : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun _ y => empProcLInfOf P hB y) atTop ν :=
    (weakConv_canonLaw_seqTake_iff P (X := fun _ y => empProcLInfOf P hB y)).1 hnull
  exact ⟨hshift, halt.tendsto_measure_norm_gt hshift, hnullpi.tendsto_measure_norm_gt h0⟩

/-- A law on `ℓ^∞(𝓕)` whose coordinate at `f` is `N(0, σ²)` with `σ² > 0` is not `δ₀`. -/
theorem ne_dirac_zero_of_map_eq_gaussianReal {T : Type*} {ν : Measure (LInf T)} {t : T}
    {v : ℝ≥0} (hv : v ≠ 0) (hνt : ν.map (fun z => z t) = gaussianReal 0 v) :
    ν ≠ Measure.dirac 0 := by
  intro h
  rw [h, Measure.map_dirac' (continuous_apply_linf t).measurable] at hνt
  have h1 := congrArg (fun m : Measure ℝ => m {0}) hνt
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  simp only [Measure.dirac_apply_of_mem (show (0 : LInf T) t ∈ ({0} : Set ℝ) from rfl),
    measure_singleton] at h1
  exact one_ne_zero h1

/-- **Example 3.11.13 with an explicit non-degeneracy condition** (p. 555): under the hypotheses
of `tendsto_measure_norm_gt_of_differentiableInQuadraticMean_of_ne_dirac`, if `Var_P f > 0` for
some `f ∈ 𝓕` (so that `𝔾 ≢ 0`), then for every real `c` the local power
`Pₙⁿ(√n‖ℙₙ − P‖_𝓕 > c)` converges to `P(‖𝔾 + P(·h)‖_𝓕 > c)`, and the size
`Pⁿ(√n‖ℙₙ − P‖_𝓕 > c)` converges to `P(‖𝔾‖_𝓕 > c)`; `ν` is the law of `𝔾`. -/
theorem tendsto_measure_norm_gt_of_differentiableInQuadraticMean_of_variance_pos
    (hhm : Measurable h) (hdqm : DifferentiableInQuadraticMean P Pn h) {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) (hvar : ∃ f ∈ 𝓕, 0 < Var[f; P]) :
    ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      ν ≠ Measure.dirac 0 ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf 𝓕, (∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P) ∧ ∀ c : ℝ,
        Tendsto (fun n => (Measure.pi fun _ : Fin n => Pn n) {y | c < ‖empProcLInfOf P hB y‖})
          atTop (𝓝 (ν.map (· + cv) {z | c < ‖z‖})) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {y | c < ‖empProcLInfOf P hB y‖})
          atTop (𝓝 (ν {z | c < ‖z‖})) := by
  obtain ⟨hB, ν, hν, -, hnull, hcoord, cv, hcv, hlim⟩ :=
    tendsto_measure_norm_gt_of_differentiableInQuadraticMean_of_ne_dirac hhm hdqm hD hFm hF2 hM
  obtain ⟨f, hf, hfv⟩ := hvar
  have hne : ν ≠ Measure.dirac 0 :=
    ne_dirac_zero_of_map_eq_gaussianReal (t := (⟨f, hf⟩ : 𝓕))
      (by simpa using hfv) (hcoord ⟨f, hf⟩)
  exact ⟨hB, ν, hν, hne, hnull, cv, hcv, fun c => ⟨(hlim hne c).2.1, (hlim hne c).2.2⟩⟩

end PowerKS

section Example

/-- **Non-vacuity of Example 3.11.13**
(`tendsto_measure_norm_gt_of_differentiableInQuadraticMean_of_variance_pos`), with every
hypothesis discharged: `P = ½(δ₀ + δ₁)` on `ℝ`, the path `dPₙ = (1 + g/√n) dP` with `g = −1` on
`(−∞, 1/2]` and `1` elsewhere (`Pg = 0`, `Pg² = 1`), and the class `𝓕 = {g}`, for which
`Var_P g = 1` and the shift is `cv(g) = Pg² = 1 ≠ 0`. -/
theorem tendsto_measure_norm_gt_linPath_singleton :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (g : ℝ → ℝ),
      ∃ hB : IsPointwiseCenteredBounded P {g}, ∃ ν : Measure (LInf ({g} : Set (ℝ → ℝ))),
      IsProbabilityMeasure ν ∧ ν ≠ Measure.dirac 0 ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf ({g} : Set (ℝ → ℝ)), cv ≠ 0 ∧
      (∀ f : ({g} : Set (ℝ → ℝ)), cv f = ∫ x, (f : ℝ → ℝ) x * g x ∂P) ∧ ∀ c : ℝ,
        Tendsto (fun n => (Measure.pi fun _ : Fin n => linPath P g n)
          {y | c < ‖empProcLInfOf P hB y‖}) atTop (𝓝 (ν.map (· + cv) {z | c < ‖z‖})) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {y | c < ‖empProcLInfOf P hB y‖})
          atTop (𝓝 (ν {z | c < ‖z‖})) := by
  obtain ⟨P, hP, g, hgm, hg1, hg0, hg2⟩ := exists_linPath_score_nontrivial
  have := isProbabilityMeasure_linPath hgm hg1 hg0
  have hgL2 : MemLp g 2 P := memLp_of_abs_le_one hgm hg1 2
  have hFm : ∀ f ∈ ({g} : Set (ℝ → ℝ)), Measurable f := fun f hf => by
    rw [mem_singleton_iff.1 hf]; exact hgm
  have hF2 : ∀ f ∈ ({g} : Set (ℝ → ℝ)), MemLp f 2 P := fun f hf => by
    rw [mem_singleton_iff.1 hf]; exact hgL2
  have hvarg : Var[g; P] = 1 := by
    rw [variance_eq_sub hgL2, hg0]
    simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact hg2
  have hdqm := differentiableInQuadraticMean_linPath (P := P) hgm hg1
  obtain ⟨hB, ν, hν, hne, hnull, cv, hcv, hlim⟩ :=
    tendsto_measure_norm_gt_of_differentiableInQuadraticMean_of_variance_pos hgm hdqm
      (isDonsker_singleton hgm hgL2) hFm hF2 (M := |∫ x, g x ∂P|)
      (fun f hf => by rw [mem_singleton_iff.1 hf]) ⟨g, rfl, by rw [hvarg]; exact one_pos⟩
  refine ⟨P, hP, g, hB, ν, hν, hne, hnull, cv, fun h0 => ?_, hcv, hlim⟩
  have h1 := hcv ⟨g, rfl⟩
  rw [h0] at h1
  have h2 : ∫ x, g x * g x ∂P = 1 := by simpa only [sq] using hg2
  simp only [FunLike.coe_zero, Pi.zero_apply] at h1
  rw [h2] at h1
  exact zero_ne_one h1

end Example

end EmpiricalProcess
