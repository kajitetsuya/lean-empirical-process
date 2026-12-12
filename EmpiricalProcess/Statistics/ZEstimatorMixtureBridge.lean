/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMixtureDonsker
import EmpiricalProcess.Statistics.ZEstimatorDeviation

/-!
# The mixture model: condition (3.3.2) through Lemma 3.3.5

Example 3.3.10 of van der Vaart and Wellner (2023), pp. 422–427, observes `(X, Y)` with `X`
drawn from the normal location mixture `p_{θ,η}(x) = ∫ φ((x − z)/θ)/θ dη(z)` and `Y` from `η`.
The estimating maps (p. 423) are `Ψₙ(θ, η) = (ℙₙℓ̇_{θ,η}, h ↦ ℙₙA_{θ,η}h − P_{θ,η}A_{θ,η}h)` and
`Ψ(θ, η) = (P₀ℓ̇_{θ,η}, h ↦ P₀A_{θ,η}h − P_{θ,η}A_{θ,η}h)` in `ℝ × ℓ^∞(H)`, so that (p. 424)
`√n(Ψₙ − Ψ)(θ, η) = (𝔾ₙℓ̇_{θ,η}, h ↦ 𝔾ₙA_{θ,η}h)`, the empirical process indexed by the scores
`{ℓ̇_{θ,η}} ∪ {A_{θ,η}h : h ∈ H}`. The book states that the stochastic condition (3.3.2) of
Theorem 3.3.1 holds once (3.3.11) holds, "in view of the discussion following the proof of
Theorem 3.3.1", that is, by Lemma 3.3.5. This file makes that step formal.

## Main results

* `gaussianMixtureScore`: the scores `ψ_{(θ,η),k}` indexed by `k ∈ Option lipUnitClass`, with
  `none ↦ ℓ̇_{θ,η}` (the `ℝ`-coordinate) and `some h ↦ A_{θ,η}h` (the `ℓ^∞(H)`-coordinates). The
  supremum over `Option lipUnitClass` is the max-norm of `ℝ × ℓ^∞(lipUnitClass)`.
* `tendsto_measure_empProc_gaussianMixtureScore_sub`: **Lemma 3.3.5 for the mixture scores**:
  for every random parameter `(θ̂ₙ, η̂ₙ)` in the parameter set with
  `|θ̂ₙ² − θ₀²| + lipUnitDist η̂ₙ η₀ → 0` in outer probability,
  `sup_k |𝔾ₙ(ψ_{(θ̂ₙ,η̂ₙ),k} − ψ_{(θ₀,η₀),k})| → 0` in outer probability under
  the true joint law `P₀ = P^X_{θ₀,η₀} ⊗ η₀` (`gaussianMixtureLaw v₀ η₀` times `η₀`).
* `tendsto_measure_gaussianMixture_sqrt_sub`: the same conclusion in the book's form
  `√n(Ψₙ − Ψ)(θ̂ₙ, η̂ₙ) − √n(Ψₙ − Ψ)(θ₀, η₀) → 0` in outer probability in `ℝ × ℓ^∞(H)`, written
  coordinatewise as `𝔾ₙψ_{(θ̂ₙ,η̂ₙ),k} − 𝔾ₙψ_{(θ₀,η₀),k}`, with the two coordinates separated in
  `tendsto_measure_gaussianMixture_sqrt_sub_fst_snd`.

This is the `o_{P*}(1)` form of (3.3.2), which is stronger than (3.3.2) itself
(`stochastic_condition_iid` derives (3.3.2) from it for a normed parameter).

## Conventions and deviations

* The scale enters through the variance `v = θ² ≥ v₁ > 0` (`ℝ≥0`); neighbourhoods in `θ > 0` and
  in `v > 0` coincide. The mixing laws are probability measures concentrated on `[−M, M]`; the book
  takes `Θ` and `𝒵` to be compact intervals (p. 422) and lets `η` range over "probability
  measures on a fixed interval" (p. 424). The conditions `v₁ ≤ v₀` and `η₀` on `[−M, M]` put
  the truth in the parameter set.
* `H` is `lipUnitClass` (values in `[0, 1]`, Lipschitz constant at most `1`), which contains the
  book's `H` and is contained in twice it, and the distance between mixing laws is `lipUnitDist`,
  within a factor `2` of the book's `‖η − η₀‖_H` (see `lipUnitClass` and `lipUnitDist`). The
  book's `‖θ − θ₀‖ + ‖η − η₀‖ → 0` is `|v − v₀| + lipUnitDist η η₀ → 0`.
* The parameter `(v, η)` lives in `ℝ≥0 × Measure ℝ`, not in a normed space; Lemma 3.3.5 is used
  in the form `tendsto_measure_empProc_sub_of_dev` for an arbitrary distance-to-`θ₀` function.
* The observations are the canonical i.i.d. sequence on `((Fin 1 → ℝ) × ℝ)^ℕ` under the product
  of `P₀ = P^X_{θ₀,η₀} ⊗ η₀`, the setting in which the library's Donsker predicate
  `IsDonskerL2` is stated.
* No measurability of `(θ̂ₙ, η̂ₙ)` is assumed; probabilities of arbitrary sets are outer measures.

## Not formalized

Consistency of `(θ̂ₙ, η̂ₙ)` (its discussion is omitted in the book), which enters here as the
hypothesis `hcons`. The remaining hypotheses of Theorem 3.3.1 are discharged, and the theorem is
assembled, in `EmpiricalProcess.Statistics.ZEstimatorMixtureNormality` (see also
`EmpiricalProcess.Statistics.ZEstimatorMixtureDerivative` for the exact identities behind the
derivative `Ψ̇₀`).
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal

section Bridge

/-- **The scores of the normal mixture model** (Example 3.3.10, pp. 423–424) as functions of the
observation `(x, y) ∈ (Fin 1 → ℝ) × ℝ`, indexed by `Option lipUnitClass`: `none` gives the
`θ`-score `ℓ̇_{θ,η}(x)` and `some h` gives `A_{θ,η}h(x, y) = B_{θ,η}h(x) + h(y)`. The parameter
is `(v, η)` with `v = θ²`. -/
noncomputable def gaussianMixtureScore (q : ℝ≥0 × Measure ℝ) :
    Option lipUnitClass → (Fin 1 → ℝ) × ℝ → ℝ
  | none => fun x => gaussianScaleScore q.1 q.2 (x.1 0)
  | some h => fun x =>
      mixtureScoreOperator (fun x z => gaussianPDFReal z q.1 x) q.2 h (x.1 0) + (h : ℝ → ℝ) x.2

/-- **The parameter set** of Example 3.3.10: variances `v ≥ v₁` and probability measures
concentrated on `[−M, M]`. -/
def gaussianMixtureParamSet (v₁ M : ℝ) : Set (ℝ≥0 × Measure ℝ) :=
  {q | v₁ ≤ q.1 ∧ IsProbabilityMeasure q.2 ∧ ∀ᵐ z ∂q.2, |z| ≤ M}

/-- **The distance to the truth** `(v₀, η₀)`: `|v − v₀| + lipUnitDist η η₀`. -/
noncomputable def gaussianMixtureDev (v₀ : ℝ≥0) (η₀ : Measure ℝ) (q : ℝ≥0 × Measure ℝ) : ℝ :=
  dist q.1 v₀ + lipUnitDist q.2 η₀

/-- Every score `ψ_{(v,η),k}` with `(v, η)` in the parameter set lies in the class
`gaussianMixtureScoreFullClass v₁ M` of (3.3.11) (Example 3.3.10, p. 424): the `θ`-score in its
first part, the scores `A_{v,η}h` in its second. -/
theorem gaussianMixtureScore_mem_fullClass {v₁ M : ℝ} {q : ℝ≥0 × Measure ℝ}
    (hq : q ∈ gaussianMixtureParamSet v₁ M) (k : Option lipUnitClass) :
    gaussianMixtureScore q k ∈ gaussianMixtureScoreFullClass v₁ M := by
  obtain ⟨hv, hP, hM⟩ := hq
  cases k with
  | none => exact Or.inl ⟨fun x => gaussianScaleScore q.1 q.2 (x 0), ⟨q.1, hv, q.2, hP, hM, rfl⟩,
      rfl⟩
  | some h => exact Or.inr ⟨q.1, hv, q.2, hP, hM, h, h.2, rfl⟩

variable (v₀ : ℝ≥0) [Fact (v₀ ≠ 0)] {η₀ : Measure ℝ} [IsProbabilityMeasure η₀] {v₁ M : ℝ}

/-- **Lemma 3.3.5 for the mixture scores** (Example 3.3.10, p. 424, with Lemma 3.3.5, p. 419):
under the true joint law `P₀ = P^X_{θ₀,η₀} ⊗ η₀` of `(X, Y)` (`P^X_{θ₀,η₀}` is
`gaussianMixtureLaw v₀ η₀`, the normal location mixture with variance
`v₀ = θ₀² ≠ 0` and mixing law `η₀` on `[−M, M]`), for every random parameter `(v̂ₙ, η̂ₙ)` with
`v̂ₙ ≥ v₁ > 0` and `η̂ₙ` a probability on `[−M, M]` such that
`|v̂ₙ − v₀| + lipUnitDist η̂ₙ η₀ → 0` in outer probability,
`sup_k |𝔾ₙ(ψ_{(v̂ₙ,η̂ₙ),k} − ψ_{(v₀,η₀),k})| → 0` in outer probability, the supremum over the
`θ`-score (`k = none`) and the scores `A h`, `h ∈ lipUnitClass`.

Proof: the scores lie in `gaussianMixtureScoreFullClass v₁ M`, which is Donsker under `Q`
(`isDonskerL2_gaussianMixtureScoreFullClass`, the Donsker part of (3.3.11)), so `𝔾ₙ` is
asymptotically `L₂(Q)`-equicontinuous on it; the `L₂`-continuity part of (3.3.11)
(`gaussianMixture_l2Continuity`) gives `sup_k ‖ψ_{(v,η),k} − ψ_{(v₀,η₀),k}‖_{Q,2} → 0`; then
`tendsto_measure_empProc_sub_of_dev`. -/
theorem tendsto_measure_empProc_gaussianMixtureScore_sub (hv₁ : 0 < v₁) (hv₁₀ : v₁ ≤ v₀)
    (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {θh : ℕ → (ℕ → (Fin 1 → ℝ) × ℝ) → ℝ≥0 × Measure ℝ}
    (hθ : ∀ n ω, θh n ω ∈ gaussianMixtureParamSet v₁ M)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | ε < gaussianMixtureDev v₀ η₀ (θh n ω)}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | ∃ k, x < |empProc ((gaussianMixtureLaw v₀ η₀).prod η₀)
        (gaussianMixtureScore (θh n ω) k - gaussianMixtureScore (v₀, η₀) k)
          (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have hM : 0 ≤ M := by
    obtain ⟨z₀, hz₀⟩ := hη₀.exists
    exact (abs_nonneg z₀).trans hz₀
  have hD := isDonskerL2_gaussianMixtureScoreFullClass v₀ hη₀ hv₁ hM
  have h0 : ((v₀, η₀) : ℝ≥0 × Measure ℝ) ∈ gaussianMixtureParamSet v₁ M :=
    ⟨hv₁₀, inferInstance, hη₀⟩
  refine tendsto_measure_empProc_sub_of_dev (gaussianMixtureDev v₀ η₀) one_pos
    (𝓕 := gaussianMixtureScoreFullClass v₁ M)
    (fun q hq _ k => gaussianMixtureScore_mem_fullClass hq k)
    (gaussianMixtureScore_mem_fullClass h0) hD.2.2 ?_ hθ hcons
  intro ε hε
  obtain ⟨ρ, hρ, H⟩ := gaussianMixture_l2Continuity v₀ hη₀ (pow_pos hε 2)
  refine ⟨ρ, hρ, fun q hq hqρ k => ?_⟩
  obtain ⟨hqv, hP, hqM⟩ := hq
  have hd1 : dist q.1 v₀ < ρ := by
    have := lipUnitDist_nonneg (η := q.2) (η₀ := η₀)
    unfold gaussianMixtureDev at hqρ
    linarith
  have hd2 : lipUnitDist q.2 η₀ < ρ := by
    have := dist_nonneg (x := q.1) (y := v₀)
    unfold gaussianMixtureDev at hqρ
    linarith
  obtain ⟨hA, hS⟩ := H q.1 q.2 hqM hd1 hd2
  have hmem : MemLp (gaussianMixtureScore q k - gaussianMixtureScore (v₀, η₀) k) 2
      ((gaussianMixtureLaw v₀ η₀).prod η₀) :=
    (hD.1 _ (gaussianMixtureScore_mem_fullClass ⟨hqv, hP, hqM⟩ k)).sub
      (hD.1 _ (gaussianMixtureScore_mem_fullClass h0 k))
  refine eLpNorm_two_lt_of_integral_sq_lt_sq hmem hε ?_
  cases k with
  | none => exact hS
  | some h => exact hA h h.2

/-- **The stochastic condition (3.3.2) for the mixture model, in the book's form** (p. 424):
`√n(Ψₙ − Ψ)(θ̂ₙ, η̂ₙ) − √n(Ψₙ − Ψ)(θ₀, η₀) → 0` in outer probability in `ℝ × ℓ^∞(H)`. Since
`√n(Ψₙ − Ψ)(θ, η)` has coordinates `𝔾ₙψ_{(θ,η),k}` (the `ℝ`-coordinate `k = none`, the
`ℓ^∞(H)`-coordinates `k = some h`), the event that the max-norm exceeds `x` is
`∃ k, x < |𝔾ₙψ_{(θ̂ₙ,η̂ₙ),k} − 𝔾ₙψ_{(θ₀,η₀),k}|`. Hypotheses as in
`tendsto_measure_empProc_gaussianMixtureScore_sub`. -/
theorem tendsto_measure_gaussianMixture_sqrt_sub (hv₁ : 0 < v₁) (hv₁₀ : v₁ ≤ v₀)
    (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {θh : ℕ → (ℕ → (Fin 1 → ℝ) × ℝ) → ℝ≥0 × Measure ℝ}
    (hθ : ∀ n ω, θh n ω ∈ gaussianMixtureParamSet v₁ M)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | ε < gaussianMixtureDev v₀ η₀ (θh n ω)}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | ∃ k, x < |empProc ((gaussianMixtureLaw v₀ η₀).prod η₀) (gaussianMixtureScore (θh n ω) k)
          (fun i : Fin n => canonSample i ω) - empProc ((gaussianMixtureLaw v₀ η₀).prod η₀)
          (gaussianMixtureScore (v₀, η₀) k) (fun i : Fin n => canonSample i ω)|}) atTop
        (𝓝 0) := by
  intro x hx
  have hM : 0 ≤ M := by
    obtain ⟨z₀, hz₀⟩ := hη₀.exists
    exact (abs_nonneg z₀).trans hz₀
  have hD := isDonskerL2_gaussianMixtureScoreFullClass v₀ hη₀ hv₁ hM
  have h0 : ((v₀, η₀) : ℝ≥0 × Measure ℝ) ∈ gaussianMixtureParamSet v₁ M :=
    ⟨hv₁₀, inferInstance, hη₀⟩
  have hint : ∀ q ∈ gaussianMixtureParamSet v₁ M, ∀ k,
      Integrable (gaussianMixtureScore q k) ((gaussianMixtureLaw v₀ η₀).prod η₀) :=
    fun q hq k => (hD.1 _ (gaussianMixtureScore_mem_fullClass hq k)).integrable one_le_two
  refine (tendsto_measure_empProc_gaussianMixtureScore_sub v₀ hv₁ hv₁₀ hη₀ hθ hcons x hx).congr
    fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  refine exists_congr fun k => ?_
  rw [empProc_sub (hint _ (hθ n ω) k) (hint _ h0 k)]

/-- **The two coordinates of the stochastic condition for the mixture model**: under the
hypotheses of `tendsto_measure_empProc_gaussianMixtureScore_sub`, the `ℝ`-coordinate
`𝔾ₙ(ℓ̇_{θ̂ₙ,η̂ₙ} − ℓ̇₀)` and the `ℓ^∞(H)`-coordinate `sup_{h ∈ H} |𝔾ₙ(A_{θ̂ₙ,η̂ₙ}h − A₀h)|`
both tend to `0` in outer probability. -/
theorem tendsto_measure_gaussianMixture_sqrt_sub_fst_snd (hv₁ : 0 < v₁) (hv₁₀ : v₁ ≤ v₀)
    (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {θh : ℕ → (ℕ → (Fin 1 → ℝ) × ℝ) → ℝ≥0 × Measure ℝ}
    (hθ : ∀ n ω, θh n ω ∈ gaussianMixtureParamSet v₁ M)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | ε < gaussianMixtureDev v₀ η₀ (θh n ω)}) atTop (𝓝 0)) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | x < |empProc ((gaussianMixtureLaw v₀ η₀).prod η₀)
        (fun q => gaussianScaleScore (θh n ω).1 (θh n ω).2 (q.1 0) -
          gaussianScaleScore v₀ η₀ (q.1 0)) (fun i : Fin n => canonSample i ω)|}) atTop
        (𝓝 0) ∧
    Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | ∃ h ∈ lipUnitClass, x < |empProc ((gaussianMixtureLaw v₀ η₀).prod η₀)
        (fun q => (mixtureScoreOperator (fun x z => gaussianPDFReal z (θh n ω).1 x) (θh n ω).2
          h (q.1 0) + h q.2) - (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h
          (q.1 0) + h q.2)) (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have H := tendsto_measure_empProc_gaussianMixtureScore_sub v₀ hv₁ hv₁₀ hη₀ hθ hcons x hx
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ⟨none, hω⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    obtain ⟨h, hh, hlt⟩ := hω
    exact ⟨some ⟨h, hh⟩, hlt⟩

end Bridge

section Examples

/-- The symmetric two-point law `(δ_{−a} + δ_a)/2`. -/
private noncomputable def symmTwoPoint (a : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-a) + Measure.dirac a)

private instance (a : ℝ) : IsProbabilityMeasure (symmTwoPoint a) :=
  ⟨by
    simp only [symmTwoPoint, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

private theorem ae_abs_le_symmTwoPoint {a M : ℝ} (ha : |a| ≤ M) :
    ∀ᵐ z ∂symmTwoPoint a, |z| ≤ M := by
  rw [ae_iff]
  have hm : MeasurableSet {z : ℝ | ¬ |z| ≤ M} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  have h1 : -a ∉ {z : ℝ | ¬ |z| ≤ M} := by simpa [abs_neg] using ha
  have h2 : a ∉ {z : ℝ | ¬ |z| ≤ M} := by simpa using ha
  simp only [symmTwoPoint, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hm,
    smul_eq_mul, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, mul_zero]

private theorem integral_symmTwoPoint {f : ℝ → ℝ} (a : ℝ) :
    ∫ z, f z ∂symmTwoPoint a = (f (-a) + f a) / 2 := by
  rw [symmTwoPoint, integral_smul_measure, integral_add_measure (integrable_dirac enorm_lt_top)
    (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private theorem lipUnitDist_symmTwoPoint_le (a b : ℝ) :
    lipUnitDist (symmTwoPoint a) (symmTwoPoint b) ≤ |a - b| := by
  have : Nonempty lipUnitClass := ⟨⟨_, one_mem_lipUnitClass⟩⟩
  refine ciSup_le fun h => ?_
  rw [integral_symmTwoPoint, integral_symmTwoPoint]
  have h1 := abs_sub_le_of_mem_lipUnitClass h.2 (-a) (-b)
  have h2 := abs_sub_le_of_mem_lipUnitClass h.2 a b
  rw [show -a - -b = -(a - b) by ring, abs_neg] at h1
  rw [show ((h : ℝ → ℝ) (-a) + (h : ℝ → ℝ) a) / 2 - ((h : ℝ → ℝ) (-b) + (h : ℝ → ℝ) b) / 2 =
    (((h : ℝ → ℝ) (-a) - (h : ℝ → ℝ) (-b)) + ((h : ℝ → ℝ) a - (h : ℝ → ℝ) b)) / 2 by ring,
    abs_div, abs_two]
  have := abs_add_le ((h : ℝ → ℝ) (-a) - (h : ℝ → ℝ) (-b)) ((h : ℝ → ℝ) a - (h : ℝ → ℝ) b)
  linarith

/-- The perturbed parameters `vₙ = 1 + 1/(n + 1)` and `ηₙ = (δ_{−aₙ} + δ_{aₙ})/2`,
`aₙ = 1 − 1/(n + 2)`, converging to `(1, (δ₋₁ + δ₁)/2)`. -/
private noncomputable def pertParam (n : ℕ) : ℝ≥0 × Measure ℝ :=
  (1 + ((n : ℝ≥0) + 1)⁻¹, symmTwoPoint (1 - ((n : ℝ) + 2)⁻¹))

private theorem pertParam_mem (n : ℕ) : pertParam n ∈ gaussianMixtureParamSet (1 / 2) 1 := by
  refine ⟨?_, (inferInstance : IsProbabilityMeasure (symmTwoPoint _)),
    ae_abs_le_symmTwoPoint ?_⟩
  · simp only [pertParam, NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast]
    have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  · have h0 : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
    have h1 : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    rw [abs_le]; constructor <;> linarith

private theorem gaussianMixtureDev_pertParam_le (n : ℕ) :
    gaussianMixtureDev 1 (symmTwoPoint 1) (pertParam n) ≤ 2 / ((n : ℝ) + 1) := by
  unfold gaussianMixtureDev
  have h1 : dist (pertParam n).1 1 = ((n : ℝ) + 1)⁻¹ := by
    simp only [pertParam, NNReal.dist_eq, NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv,
      NNReal.coe_natCast]
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  have h2 := lipUnitDist_symmTwoPoint_le (1 - ((n : ℝ) + 2)⁻¹) 1
  rw [show 1 - ((n : ℝ) + 2)⁻¹ - 1 = -((n : ℝ) + 2)⁻¹ by ring, abs_neg,
    abs_of_pos (by positivity)] at h2
  have h3 : ((n : ℝ) + 2)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  change dist (pertParam n).1 1 + lipUnitDist (symmTwoPoint (1 - ((n : ℝ) + 2)⁻¹))
    (symmTwoPoint 1) ≤ _
  rw [h1, div_eq_mul_inv]
  linarith

private instance : Fact ((1 : ℝ≥0) ≠ 0) := ⟨one_ne_zero⟩

/-- **Non-vacuity of `tendsto_measure_gaussianMixture_sqrt_sub`**: the true law is
`P₀ = P^X_{θ₀,η₀} ⊗ η₀` with `θ₀ = 1` and `η₀ = (δ₋₁ + δ₁)/2`, and the parameters `(θₙ², ηₙ)`
move with `n`:
`θₙ² = 1 + 1/(n + 1)` and `ηₙ = (δ_{−aₙ} + δ_{aₙ})/2` with `aₙ = 1 − 1/(n + 2)`. Every
hypothesis is discharged (`v₁ = 1/2`, `M = 1`; the distance to the truth is at most
`2/(n + 1)`, so consistency holds). -/
example : ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ =>
    canonLaw ((gaussianMixtureLaw 1 (symmTwoPoint 1)).prod (symmTwoPoint 1))
      {ω | ∃ k, x < |empProc ((gaussianMixtureLaw 1 (symmTwoPoint 1)).prod (symmTwoPoint 1))
        (gaussianMixtureScore (pertParam n) k) (fun i : Fin n => canonSample i ω) -
        empProc ((gaussianMixtureLaw 1 (symmTwoPoint 1)).prod (symmTwoPoint 1))
        (gaussianMixtureScore (1, symmTwoPoint 1) k) (fun i : Fin n => canonSample i ω)|})
      atTop (𝓝 0) := by
  refine tendsto_measure_gaussianMixture_sqrt_sub 1 (θh := fun n _ => pertParam n)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (ae_abs_le_symmTwoPoint (by norm_num))
    (fun n _ => pertParam_mem n) ?_
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle := gaussianMixtureDev_pertParam_le n
  have hlt : 2 / ((n : ℝ) + 1) < ε := by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    rw [show 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) by ring]
    linarith
  have hempty : {ω : ℕ → (Fin 1 → ℝ) × ℝ |
      ε < gaussianMixtureDev 1 (symmTwoPoint 1) (pertParam n)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    linarith
  rw [hempty, measure_empty]

end Examples

end ZEstimator

end EmpiricalProcess
