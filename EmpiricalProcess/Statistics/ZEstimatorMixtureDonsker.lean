/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMixtureScore
import EmpiricalProcess.Symmetrization.MultiplierCorollaries
import EmpiricalProcess.Donsker.Characterization

/-!
# The mixture model: condition (3.3.11) in full

Example 3.3.10 of van der Vaart and Wellner (2023), pp. 422–427, observes `(X, Y)` with `X`
drawn from the normal location mixture `p_{θ,η}(x) = ∫ φ((x − z)/θ)/θ dη(z)` and `Y` from `η`.
The `θ`-score is `ℓ̇_{θ,η}(x) = ∫ ℓ_θ(x | z) p_θ(x | z) dη(z) / p_{θ,η}(x)` with
`ℓ_θ(x | z) = ((x − z)²/θ² − 1)/θ`, and the `η`-scores are `A_{θ,η}h(x, y) = B_{θ,η}h(x) + h(y)`
with `B_{θ,η}h(x) = ∫ h(z) p_θ(x | z) dη(z) / p_{θ,η}(x)`, indexed by the class `H`, the
positive part of the unit ball of `C¹(𝒵)` for the norm `sup |h| + Lip(h)` of Section 2.7.1.
Condition (3.3.11) of Theorem 3.3.1 (via Lemma 3.3.5) asks that the class
`{ℓ̇_{θ,η}, A_{θ,η}h : h ∈ H}` over a neighbourhood of `(θ₀, η₀)` be Donsker under the true law,
and that these functions be continuous in `L₂` at `(θ₀, η₀)` uniformly in `h ∈ H`.
This file proves both parts, with `H` replaced by `lipUnitClass` (see Conventions).

## Main results

* `isDonskerL2_gaussianScaleScoreClass`: the `θ`-scores over all variances `v ≥ v₁ > 0` and all
  mixing laws on `[−M, M]` form a Donsker class under any law `P` of `X` with
  `∑ⱼ (|zⱼ| + 2)² P(cellⱼ)^{1/2} < ∞` (Theorem 2.10.27 with unit cells, `α = 1`); the true
  mixture law satisfies this (`isDonskerL2_gaussianScaleScoreClass_gaussianMixtureLaw`).
* `isDonskerL2_gaussianMixtureScoreFullClass_of_integrable`: the full class of (3.3.11) on the
  observation space of `(X, Y)` is Donsker under every law with `E(2 + |X|)⁸ < ∞` and
  `E(2 + |Y|)⁶ < ∞`; no independence is needed.
* `isDonskerL2_gaussianMixtureScoreFullClass`: the Donsker part of (3.3.11) under the true law
  `P₀ ⊗ η₀` of the example.
* `gaussianMixture_l2Continuity`: the `L₂`-continuity part of (3.3.11): for every `ε > 0` there
  is `ρ > 0` with `∫ (A_{θ,η}h − A₀h)² d(P₀ ⊗ η₀) < ε` for all `h ∈ lipUnitClass`
  and `∫ (ℓ̇_{θ,η} − ℓ̇₀)² d(P₀ ⊗ η₀) < ε` whenever `|θ² − θ₀²| < ρ` and `lipUnitDist η η₀ < ρ`,
  for all mixing laws `η` on `[−M, M]`.

## Conventions

* `X` takes values in `Fin 1 → ℝ`, the form used by the smooth-partition Donsker theorem; `Y`
  takes values in `ℝ`.
* The scale enters through the variance `v = θ²` (`gaussianPDFReal z v x = θ⁻¹φ((x − z)/θ)`);
  the `θ`-score is written as `gaussianScaleScore v η`, with `θ = √v`. Neighbourhoods in `θ > 0`
  and in `v > 0` coincide.
* The index class is `lipUnitClass`, the functions `h : ℝ → [0, 1]` with `Lip(h) ≤ 1`, in place
  of the book's `H` (`h ≥ 0`, `sup |h| + Lip(h) ≤ 1`). Then `lipUnitClass ⊇ H ⊇ ½ lipUnitClass`,
  so the Donsker and uniform-`L₂` statements over `lipUnitClass` are at least as strong as the
  book's, and `lipUnitDist η η₀ = sup_{h ∈ lipUnitClass} |∫ h dη − ∫ h dη₀|` lies between the
  book's `‖η − η₀‖_H` and twice it. The functions `h` are defined on `ℝ` rather than on `𝒵`;
  since all mixing laws live on `[−M, M]`, a Lipschitz `h` on `𝒵 ⊆ ℝ` with values in `[0, 1]`
  extends to `ℝ` (McShane extension, then clamping to `[0, 1]`) without changing any integral.
* All mixing laws are concentrated on a fixed interval `[−M, M]`, as in the book (`Θ` and `𝒵`
  compact intervals, p. 422; "probability measures on a fixed interval", p. 424).
* The continuity statement is in `ε`–`ρ` form with the squared `L₂` distance; it is equivalent
  to the `L₂`-continuity condition of (3.3.11). It is not stated in the `eLpNorm`, normed-parameter
  form of `tendsto_measure_empProc_sub`; the bridge to Lemma 3.3.5, through its form
  `tendsto_measure_empProc_sub_of_dev` for a parameter in an arbitrary set, is
  `tendsto_measure_empProc_gaussianMixtureScore_sub` in
  `EmpiricalProcess.Statistics.ZEstimatorMixtureBridge`.

## Findings

* The `θ`-scores are not bounded: on the unit cell at `zⱼ` they are bounded and Lipschitz with
  constants of order `(|zⱼ| + 2)²`, so Theorem 2.10.27 needs `∑ⱼ (|zⱼ| + 2)² P(cellⱼ)^{1/2} < ∞`,
  which follows from `E(2 + |X|)⁸ < ∞`; the normal mixture has all moments.
* The `L₂`-continuity proof uses a bound on `|B_{θ,η}h(x) − B₀h(x)|` that does not depend on
  `h ∈ lipUnitClass`: `(2C + L) min(1, 2e(x)/p₀(x))`, with `e(x)` controlled by `lipUnitDist`,
  `|θ − θ₀|`
  and `∫ |φ_θ(x − z) − φ_{θ₀}(x − z)| dη₀(z)`; this is the uniformity in `h` the book invokes.

## Not formalized

Consistency of `(θ̂ₙ, η̂ₙ)` (its discussion is omitted in the book). The asymptotic normality
of `θ̂ₙ` is in `EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`. The
compactness of `K` (on `C([−M, M])` instead of `C¹`), the injectivity of `I + K` and the
Schur-complement passage on differences of mixing laws are in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFredholmOperator`, and the continuous
invertibility of `Ψ̇₀` for the normal kernel on differences of embedded parameters is
`exists_invertibility_bound_gaussianMixture` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalInvertible`. The derivative `Ψ̇₀` as a
bounded linear map (omitted in the book) is `mixtureDerivCLM` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet`, and the Fréchet differentiability for the
normal kernel is `frechetDirDiff_gaussianMixture` in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalFrechet`.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Metric Filter Topology

open scoped NNReal ENNReal

section Classes

/-- **The index class** replacing the book's `H` (Example 3.3.10, p. 423): the functions
`h : ℝ → [0, 1]` with Lipschitz constant at most `1`. The book's `H` is the positive part of the
unit ball of `C¹(𝒵)` for the norm `sup |h| + Lip(h)` (Section 2.7.1), so
`lipUnitClass ⊇ H ⊇ ½ lipUnitClass` (after extending members of `H` from `𝒵` to `ℝ`). -/
def lipUnitClass : Set (ℝ → ℝ) := {h | (∀ z, h z ∈ Icc (0 : ℝ) 1) ∧ LipschitzWith 1 h}

theorem measurable_of_mem_lipUnitClass {h : ℝ → ℝ} (hh : h ∈ lipUnitClass) : Measurable h :=
  hh.2.continuous.measurable

theorem abs_le_one_of_mem_lipUnitClass {h : ℝ → ℝ} (hh : h ∈ lipUnitClass) (z : ℝ) :
    |h z| ≤ 1 := abs_le.2 ⟨by linarith [(hh.1 z).1], (hh.1 z).2⟩

theorem abs_sub_le_of_mem_lipUnitClass {h : ℝ → ℝ} (hh : h ∈ lipUnitClass) (a b : ℝ) :
    |h a - h b| ≤ |a - b| := by
  have := hh.2.dist_le_mul a b
  simpa [Real.dist_eq] using this

theorem one_mem_lipUnitClass : (fun _ => (1 : ℝ)) ∈ lipUnitClass :=
  ⟨fun _ => ⟨zero_le_one, le_rfl⟩, LipschitzWith.const' 1⟩

/-- **The `θ`-score of the normal location mixture** (Example 3.3.10, pp. 422–423):
`ℓ̇_{θ,η}(x) = ∫ ℓ_θ(x | z) p_θ(x | z) dη(z) / p_θ(x | η)` with the conditional score
`ℓ_θ(x | z) = ∂_θ log(φ((x − z)/θ)/θ) = ((x − z)²/θ² − 1)/θ`, written through the variance
`v = θ²` (so `θ = √v`). -/
noncomputable def gaussianScaleScore (v : ℝ≥0) (η : Measure ℝ) (x : ℝ) : ℝ :=
  (∫ z, ((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x ∂η) /
    mixtureDensity (fun x z => gaussianPDFReal z v x) η x

end Classes

section GaussianAux

/-- The normal density is at most `(2πv)^{−1/2}`. -/
private theorem gaussianPDFReal_le_inv_sqrt' (z : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal z v x ≤ (√(2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ (x - z) ^ 2 / (2 * v) := by positivity
  rw [neg_div]; linarith

private theorem measurable_gaussianPDFReal_left' (v : ℝ≥0) (x : ℝ) :
    Measurable fun z => gaussianPDFReal z v x := by
  simp only [gaussianPDFReal_def]; fun_prop

private theorem measurable_gaussianPDFReal_uncurry (v : ℝ≥0) :
    Measurable fun q : ℝ × ℝ => gaussianPDFReal q.2 v q.1 := by
  simp only [gaussianPDFReal_def]; fun_prop

variable {η : Measure ℝ} [IsProbabilityMeasure η]

private theorem integrable_gaussianPDFReal_left' (v : ℝ≥0) (x : ℝ) :
    Integrable (fun z => gaussianPDFReal z v x) η :=
  (integrable_const (√(2 * Real.pi * v))⁻¹).mono'
    (measurable_gaussianPDFReal_left' v x).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_le_inv_sqrt' z v x)

private theorem integrable_mul_gaussianPDFReal_left {c : ℝ → ℝ} (hc : Measurable c) {C : ℝ}
    (hC : ∀ z, |c z| ≤ C) (v : ℝ≥0) (x : ℝ) :
    Integrable (fun z => c z * gaussianPDFReal z v x) η :=
  (integrable_gaussianPDFReal_left' v x).bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC z)

end GaussianAux

section Clamp

/-- The clamp `z ↦ max(−M, min(M, z))` onto `[−M, M]`. -/
private noncomputable def clampM (M z : ℝ) : ℝ := max (-M) (min M z)

private theorem measurable_clampM (M : ℝ) : Measurable (clampM M) := by
  unfold clampM; fun_prop

private theorem abs_clampM_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |clampM M z| ≤ M := by
  unfold clampM
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private theorem clampM_eq {M z : ℝ} (hz : |z| ≤ M) : clampM M z = z := by
  unfold clampM
  rw [min_eq_right (abs_le.1 hz).2, max_eq_right (abs_le.1 hz).1]

private theorem abs_clampM_sub_le (M a b : ℝ) : |clampM M a - clampM M b| ≤ |a - b| := by
  unfold clampM
  have h1 := abs_max_sub_max_le_abs (min M a) (min M b) (-M)
  have h2 := abs_min_sub_min_le_max M a M b
  rw [max_comm, max_comm (min M b)] at h1
  simp only [sub_self, abs_zero] at h2
  exact h1.trans (h2.trans (max_le (abs_nonneg _) le_rfl))

end Clamp

section ScaleScore

variable {v : ℝ≥0} {η : Measure ℝ} [IsProbabilityMeasure η] {M : ℝ}

/-- **The `θ`-score in terms of mixture scores**: for `η` concentrated on `[−M, M]`,
`ℓ̇_{θ,η}(x) = ((x² − 2x B[z](x) + B[z²](x))/θ² − 1)/θ`, where `B = B_{θ,η}` and `z`, `z²` are
clamped to `[−M, M]` (they are bounded functions agreeing `η`-almost everywhere with `z`, `z²`).
This is `(E_x(x − Z)²/θ² − 1)/θ` for the conditional law of `Z` given `X = x`. -/
theorem gaussianScaleScore_eq (hv : v ≠ 0) (hη : ∀ᵐ z ∂η, |z| ≤ M) (x : ℝ) :
    gaussianScaleScore v η x =
      ((x ^ 2 - 2 * x * mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η
          (clampM M) x + mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η
          (fun z => clampM M z ^ 2) x) / v - 1) / √(v : ℝ) := by
  obtain ⟨z₀, hz₀⟩ := hη.exists
  have hM : 0 ≤ M := (abs_nonneg z₀).trans hz₀
  have hD := mixtureDensity_gaussianPDFReal_pos (η := η) hv x
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have hs : (0 : ℝ) < √(v : ℝ) := Real.sqrt_pos.2 hvpos
  set D := mixtureDensity (fun x z => gaussianPDFReal z v x) η x with hDdef
  have iφ := integrable_gaussianPDFReal_left' (η := η) v x
  have i1 := integrable_mul_gaussianPDFReal_left (η := η) (measurable_clampM M)
    (abs_clampM_le hM) v x
  have i2 := integrable_mul_gaussianPDFReal_left (η := η) ((measurable_clampM M).pow_const 2)
    (C := M ^ 2) (fun z => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampM_le hM z) 2) v x
  set N₁ := ∫ z, clampM M z * gaussianPDFReal z v x ∂η
  set N₂ := ∫ z, clampM M z ^ 2 * gaussianPDFReal z v x ∂η
  have hnum : ∫ z, ((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x ∂η =
      ((x ^ 2 * D - 2 * x * N₁ + N₂) / v - D) / √(v : ℝ) := by
    have hae : (fun z => ((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x) =ᵐ[η]
        fun z => (1 / (v * √(v : ℝ))) * ((x ^ 2 * gaussianPDFReal z v x -
          2 * x * (clampM M z * gaussianPDFReal z v x)) +
          clampM M z ^ 2 * gaussianPDFReal z v x) -
          (1 / √(v : ℝ)) * gaussianPDFReal z v x := by
      filter_upwards [hη] with z hz
      rw [clampM_eq hz]
      field_simp
      ring
    have hA : Integrable (fun z => x ^ 2 * gaussianPDFReal z v x -
        2 * x * (clampM M z * gaussianPDFReal z v x) +
        clampM M z ^ 2 * gaussianPDFReal z v x) η := ((iφ.const_mul _).sub (i1.const_mul _)).add i2
    have hA' : Integrable (fun z => x ^ 2 * gaussianPDFReal z v x -
        2 * x * (clampM M z * gaussianPDFReal z v x)) η := (iφ.const_mul _).sub (i1.const_mul _)
    rw [integral_congr_ae hae, integral_sub (hA.const_mul _) (iφ.const_mul _),
      integral_const_mul, integral_const_mul, integral_add hA' i2,
      integral_sub (iφ.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
    rw [hDdef, mixtureDensity]
    field_simp
    ring
  rw [gaussianScaleScore, hnum, mixtureScoreOperator, mixtureScoreOperator]
  change _ / D = ((x ^ 2 - 2 * x * (N₁ / D) + N₂ / D) / v - 1) / √(v : ℝ)
  field_simp

end ScaleScore

section Moments

/-- **Moments of the normal location mixture** (generalizing the sixth moment): for `η`
concentrated on `[−M, M]` and every `n`, `E(2 + |X|)ⁿ < ∞` under `P_{v,η}`. -/
theorem integrable_gaussianMixtureLaw_two_add_abs_pow (v : ℝ≥0) [hv : Fact (v ≠ 0)]
    {η : Measure ℝ} [IsProbabilityMeasure η] {M : ℝ} (hη : ∀ᵐ z ∂η, |z| ≤ M) (n : ℕ) :
    Integrable (fun x => (2 + |x 0|) ^ n) (gaussianMixtureLaw v η) := by
  obtain ⟨z₀, hz₀⟩ := hη.exists
  have hM : 0 ≤ M := (abs_nonneg z₀).trans hz₀
  have hfm : Measurable fun t : ℝ => ENNReal.ofReal ((2 + |t|) ^ n) := by fun_prop
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop),
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by
      simp only [Pi.zero_apply]; positivity)).2 ?_⟩
  set B : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal ((2 + M + |s|) ^ n) ∂gaussianReal 0 v with hB
  have hBt : B < ⊤ := by
    have h6 : MemLp (fun s : ℝ => s) (n : ℝ≥0) (gaussianReal 0 v) := memLp_id_gaussianReal n
    have h1 : MemLp (fun s : ℝ => 2 + M + ‖s‖) ((n : ℕ) : ℝ≥0∞) (gaussianReal 0 v) := by
      have := (memLp_const (2 + M)).add h6.norm
      simp only [ENNReal.coe_natCast] at this
      exact this
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [pow_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one, hB]
      exact ENNReal.one_lt_top
    have h2 := h1.integrable_norm_pow (by omega)
    refine (h2.congr (Eventually.of_forall fun s => ?_)).lintegral_lt_top
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have hinner : ∀ z, |z| ≤ M → ∫⁻ t, ENNReal.ofReal (gaussianPDFReal z v t) *
      ENNReal.ofReal ((2 + |t|) ^ n) ≤ B := by
    intro z hz
    have e1 : ∫⁻ t, ENNReal.ofReal (gaussianPDFReal z v t) * ENNReal.ofReal ((2 + |t|) ^ n) =
        ∫⁻ t, ENNReal.ofReal ((2 + |t|) ^ n) ∂gaussianReal z v := by
      rw [gaussianReal_of_var_ne_zero z hv.out,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF z v) hfm]
      rfl
    have e2 : gaussianReal z v = (gaussianReal 0 v).map (· + z) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [e1, e2, lintegral_map hfm (measurable_add_const z)]
    refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have := abs_add_le s z
    linarith
  have hD : ∀ t, ENNReal.ofReal (mixtureDensity (fun x z => gaussianPDFReal z v x) η t) =
      ∫⁻ z, ENNReal.ofReal (gaussianPDFReal z v t) ∂η := fun t =>
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_left' v t)
      (Eventually.of_forall fun z => gaussianPDFReal_nonneg z v t)
  have hDm : Measurable fun t =>
      ENNReal.ofReal (mixtureDensity (fun x z => gaussianPDFReal z v x) η t) :=
    ((isDensityKernel_gaussianPDFReal hv.out).measurable_mixtureDensity (η := η)).ennreal_ofReal
  have hjm : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (gaussianPDFReal q.2 v q.1) * ENNReal.ofReal ((2 + |q.1|) ^ n) := by
    simp only [gaussianPDFReal_def]; fun_prop
  have hfm' : Measurable fun x : Fin 1 → ℝ => ENNReal.ofReal ((2 + |x 0|) ^ n) :=
    hfm.comp (measurable_pi_apply 0)
  rw [gaussianMixtureLaw, lintegral_map hfm' measurable_const_fun_fin_one]
  dsimp only
  rw [lintegral_withDensity_eq_lintegral_mul _ hDm hfm]
  simp only [Pi.mul_apply, hD]
  simp_rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap hjm.aemeasurable]
  calc ∫⁻ z, (∫⁻ t, ENNReal.ofReal (gaussianPDFReal z v t) * ENNReal.ofReal ((2 + |t|) ^ n)) ∂η
      ≤ ∫⁻ _z, B ∂η := by
        refine lintegral_mono_ae ?_
        filter_upwards [hη] with z hz
        exact hinner z hz
    _ < ⊤ := by rw [lintegral_const, measure_univ, mul_one]; exact hBt

/-- **An eighth moment gives the tail condition with squared weights**: if `E(2 + |X|)⁸ < ∞`
under `P`, then `∑ⱼ (|zⱼ| + 2)² P[zⱼ, zⱼ + 1)^{1/2} < ∞` (Markov's inequality, as in
`summable_intCellWeight_of_integrable`). -/
theorem summable_intCellWeight_sq_of_integrable (P : Measure (Fin 1 → ℝ))
    [IsProbabilityMeasure P] (hm : Integrable (fun x => (2 + |x 0|) ^ 8) P) :
    Summable fun j => intCellWeight j ^ 2 * √(P (intCell j)).toReal := by
  set m : ℝ := ∫ x, (2 + |x 0|) ^ 8 ∂P with hmdef
  have hm0 : 0 ≤ m := integral_nonneg fun x => by positivity
  set u : ℤ → ℝ := fun n => 1 / |(n : ℝ) + 1 / 2| ^ (2 : ℝ) with hu
  have hus : Summable u := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 (by norm_num)
  have hus' : Summable fun j : ℕ => 4 * √m * u (Equiv.intEquivNat.symm j) :=
    ((Equiv.summable_iff Equiv.intEquivNat.symm).2 hus).mul_left (4 * √m)
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hus'
  set z : ℝ := ((Equiv.intEquivNat.symm j : ℤ) : ℝ) with hz
  set t : ℝ := |z| + 1 with ht
  have ht1 : 1 ≤ t := by have := abs_nonneg z; linarith
  have htpos : 0 < t := by linarith
  have hsub : intCell j ⊆ {x | t ^ 8 ≤ (2 + |x 0|) ^ 8} := by
    intro x hx
    have hx' : z ≤ x 0 ∧ x 0 < z + 1 := hx
    have : t ≤ 2 + |x 0| := by
      rw [ht]; cases abs_cases z <;> cases abs_cases (x 0) <;> linarith
    exact pow_le_pow_left₀ htpos.le this 8
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => by
    simp only [Pi.zero_apply]; positivity) hm (t ^ 8)
  have hP : (P (intCell j)).toReal ≤ m / t ^ 8 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ hmk
    gcongr
    exact measureReal_mono hsub
  have hsq : √(P (intCell j)).toReal ≤ √m / t ^ 4 := by
    calc √(P (intCell j)).toReal ≤ √(m / t ^ 8) := Real.sqrt_le_sqrt hP
      _ = √m / t ^ 4 := by
          rw [Real.sqrt_div hm0, show t ^ 8 = (t ^ 4) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  have habs : 0 < |z + 1 / 2| := by
    refine abs_pos.2 fun h0 => ?_
    have h2 : (2 : ℝ) * (Equiv.intEquivNat.symm j : ℤ) + 1 = 0 := by rw [← hz]; linarith
    have h3 : (2 : ℤ) * (Equiv.intEquivNat.symm j : ℤ) + 1 = 0 := by exact_mod_cast h2
    omega
  have hzt : |z + 1 / 2| ≤ t := by
    rw [ht]; cases abs_cases z <;> cases abs_cases (z + 1 / 2) <;> linarith
  have hut : 1 / t ^ 2 ≤ u (Equiv.intEquivNat.symm j) := by
    simp only [hu, ← hz]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact one_div_le_one_div_of_le (pow_pos habs 2) (pow_le_pow_left₀ habs.le hzt 2)
  have hW : intCellWeight j = t + 1 := by simp only [intCellWeight, ht, ← hz]; ring
  rw [hW]
  have hq : (t + 1) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
  calc (t + 1) ^ 2 * √(P (intCell j)).toReal ≤ (t + 1) ^ 2 * (√m / t ^ 4) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ 4 * t ^ 2 * (√m / t ^ 4) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = 4 * √m * (1 / t ^ 2) := by field_simp
    _ ≤ 4 * √m * u (Equiv.intEquivNat.symm j) :=
        mul_le_mul_of_nonneg_left hut (by positivity)

end Moments

section ScaleScoreDonsker

/-- The `θ`-score is measurable in `x`. -/
theorem measurable_gaussianScaleScore {v : ℝ≥0} (hv : v ≠ 0) (η : Measure ℝ)
    [IsProbabilityMeasure η] : Measurable (gaussianScaleScore v η) := by
  have h1 : Measurable fun q : ℝ × ℝ =>
      ((q.1 - q.2) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal q.2 v q.1 := by
    simp only [gaussianPDFReal_def]; fun_prop
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := η)).measurable.div
    ((isDensityKernel_gaussianPDFReal hv).measurable_mixtureDensity (η := η))

/-- The real-variable estimates behind `mem_jetClass_intCell_of_mem_gaussianScaleScoreClass`:
with `S(x) = x² − 2x g₁(x) + g₂(x)`, `|g₁| ≤ M`, `0 ≤ g₂ ≤ M²` and the Lipschitz bounds of the
mixture scores `g₁`, `g₂` on `[−R, R]`, the function `(S/v − 1)/√v` is bounded by `Kw²` and
Lipschitz with constant `Kw²` on `[−R, R]`, `w = R + 1`. -/
private theorem scaleScore_bounds {v₁ v M R x y g₁x g₁y g₂x g₂y : ℝ} (hv₁ : 0 < v₁)
    (hv : v₁ ≤ v) (hM : 0 ≤ M) (hR : 0 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (h1x : |g₁x| ≤ M) (h1y : |g₁y| ≤ M) (h2x : g₂x ∈ Icc 0 (M ^ 2))
    (hL1 : |g₁y - g₁x| ≤ 2 * M * ((R + M) / v) * |y - x|)
    (hL2 : |g₂y - g₂x| ≤ M ^ 2 * ((R + M) / v) * |y - x|) :
    |((x ^ 2 - 2 * x * g₁x + g₂x) / v - 1) / √v| ≤
        ((1 / (v₁ * √v₁)) * (1 + M) ^ 3 * (4 + 5 / v₁) + 1 / √v₁) * (R + 1) ^ 2 ∧
      |((y ^ 2 - 2 * y * g₁y + g₂y) / v - 1) / √v - ((x ^ 2 - 2 * x * g₁x + g₂x) / v - 1) / √v|
        ≤ ((1 / (v₁ * √v₁)) * (1 + M) ^ 3 * (4 + 5 / v₁) + 1 / √v₁) * (R + 1) ^ 2 * |y - x| := by
  have hvpos : 0 < v := hv₁.trans_le hv
  have hs₁ : 0 < √v₁ := Real.sqrt_pos.2 hv₁
  have hs : 0 < √v := Real.sqrt_pos.2 hvpos
  have hss : √v₁ ≤ √v := Real.sqrt_le_sqrt hv
  set a₁ := 1 / (v₁ * √v₁)
  set b₁ := 1 / √v₁
  set m := 1 + M
  set w := R + 1
  have hm1 : 1 ≤ m := by simp only [m]; linarith
  have hw1 : 1 ≤ w := by simp only [w]; linarith
  have ha₁ : 0 ≤ a₁ := by positivity
  have hb₁ : 0 ≤ b₁ := by positivity
  have hiv : 1 / v ≤ 1 / v₁ := one_div_le_one_div_of_le hv₁ hv
  have ha : 1 / (v * √v) ≤ a₁ :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul hv hss hs₁.le hvpos.le)
  have hb : 1 / √v ≤ b₁ := one_div_le_one_div_of_le hs₁ hss
  have hRM : R + M ≤ m * w := by simp only [m, w]; nlinarith
  have hRw : R ≤ w := by simp only [w]; linarith
  have hMm : M ≤ m := by simp only [m]; linarith
  have e : ∀ S : ℝ, (S / v - 1) / √v = 1 / (v * √v) * S - 1 / √v := fun S => by
    field_simp
  -- the bound
  have hSx : |x ^ 2 - 2 * x * g₁x + g₂x| ≤ (R + M) ^ 2 := by
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hxg : |2 * x * g₁x| ≤ 2 * R * M := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx two_pos.le) h1x (abs_nonneg _)
        (by positivity)
    rw [abs_le]; constructor <;>
      nlinarith [abs_le.1 hxg, h2x.1, h2x.2, sq_nonneg x, abs_nonneg x]
  constructor
  · rw [e]
    calc |1 / (v * √v) * (x ^ 2 - 2 * x * g₁x + g₂x) - 1 / √v|
        ≤ 1 / (v * √v) * (R + M) ^ 2 + 1 / √v := by
          refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_pos (by positivity)).le)
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left hSx (by positivity)
      _ ≤ a₁ * (m * w) ^ 2 + b₁ * w ^ 2 := by
          gcongr
          · exact hb.trans (le_mul_of_one_le_right hb₁ (one_le_pow₀ hw1))
      _ ≤ (a₁ * m ^ 3 * (4 + 5 / v₁) + b₁) * w ^ 2 := by
          have h4 : m ^ 2 ≤ m ^ 3 * (4 + 5 / v₁) := by
            have : 0 ≤ 5 / v₁ := by positivity
            have hm3 : m ^ 2 ≤ m ^ 3 := pow_le_pow_right₀ hm1 (by norm_num)
            nlinarith
          have h5 : a₁ * m ^ 2 * w ^ 2 ≤ a₁ * (m ^ 3 * (4 + 5 / v₁)) * w ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 ha₁) (by positivity)
          have e1 : (a₁ * m ^ 3 * (4 + 5 / v₁) + b₁) * w ^ 2 =
            a₁ * (m ^ 3 * (4 + 5 / v₁)) * w ^ 2 + b₁ * w ^ 2 := by ring
          have e2 : a₁ * (m * w) ^ 2 = a₁ * m ^ 2 * w ^ 2 := by ring
          linarith
  · rw [e, e]
    have hdiff : |(y ^ 2 - 2 * y * g₁y + g₂y) - (x ^ 2 - 2 * x * g₁x + g₂x)| ≤
        (2 * R + 2 * M + (4 * R * M + M ^ 2) * ((R + M) / v)) * |y - x| := by
      have hyx : |y ^ 2 - x ^ 2| ≤ 2 * R * |y - x| := by
        rw [show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
      have hprod : |y * g₁y - x * g₁x| ≤ M * |y - x| + R * (2 * M * ((R + M) / v) * |y - x|) := by
        rw [show y * g₁y - x * g₁x = (y - x) * g₁y + x * (g₁y - g₁x) by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1y (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul hx hL1 (abs_nonneg _) hR
      rw [show (y ^ 2 - 2 * y * g₁y + g₂y) - (x ^ 2 - 2 * x * g₁x + g₂x) =
        (y ^ 2 - x ^ 2) - 2 * (y * g₁y - x * g₁x) + (g₂y - g₂x) by ring]
      calc _ ≤ |y ^ 2 - x ^ 2| + |2 * (y * g₁y - x * g₁x)| + |g₂y - g₂x| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
        _ ≤ 2 * R * |y - x| + 2 * (M * |y - x| + R * (2 * M * ((R + M) / v) * |y - x|)) +
            M ^ 2 * ((R + M) / v) * |y - x| := by
            rw [abs_mul, abs_two]; gcongr
        _ = _ := by ring
    have hK : 2 * R + 2 * M + (4 * R * M + M ^ 2) * ((R + M) / v) ≤
        m ^ 3 * (4 + 5 / v₁) * w ^ 2 := by
      have hq : (R + M) / v ≤ m * w / v₁ := by
        rw [div_eq_mul_one_div, div_eq_mul_one_div (m * w)]
        exact mul_le_mul hRM hiv (by positivity) (by positivity)
      have h1 : 2 * R + 2 * M ≤ 4 * m ^ 3 * w ^ 2 := by
        have : m * w ≤ m ^ 3 * w ^ 2 := by
          have c1 : m ≤ m ^ 3 := by
            simpa using pow_le_pow_right₀ hm1 (show 1 ≤ 3 by norm_num)
          have c2 : w ≤ w ^ 2 := by
            simpa using pow_le_pow_right₀ hw1 (show 1 ≤ 2 by norm_num)
          exact mul_le_mul c1 c2 (by linarith) (by positivity)
        have : 0 ≤ m ^ 3 * w ^ 2 := by positivity
        linarith
      have h2 : 4 * R * M + M ^ 2 ≤ 5 * m ^ 2 * w := by
        have a1 : R * M ≤ w * m := mul_le_mul hRw hMm hM (by linarith)
        have a2 : M ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hM hMm 2
        have a3 : m ^ 2 ≤ m ^ 2 * w := le_mul_of_one_le_right (by positivity) hw1
        have a4 : w * m ≤ m ^ 2 * w := by
          have : m ≤ m ^ 2 := by simpa using pow_le_pow_right₀ hm1 (show 1 ≤ 2 by norm_num)
          nlinarith
        linarith
      have h3 : (4 * R * M + M ^ 2) * ((R + M) / v) ≤ 5 * m ^ 2 * w * (m * w / v₁) :=
        mul_le_mul h2 hq (by positivity) (by positivity)
      have h4 : 5 * m ^ 2 * w * (m * w / v₁) = m ^ 3 * (5 / v₁) * w ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      have h5 : m ^ 3 * (4 + 5 / v₁) * w ^ 2 = 4 * m ^ 3 * w ^ 2 + m ^ 3 * (5 / v₁) * w ^ 2 := by
        ring
      linarith
    calc |1 / (v * √v) * (y ^ 2 - 2 * y * g₁y + g₂y) - 1 / √v -
          (1 / (v * √v) * (x ^ 2 - 2 * x * g₁x + g₂x) - 1 / √v)|
        = 1 / (v * √v) * |(y ^ 2 - 2 * y * g₁y + g₂y) - (x ^ 2 - 2 * x * g₁x + g₂x)| := by
          rw [← abs_of_pos (show 0 < 1 / (v * √v) by positivity), ← abs_mul,
            abs_of_pos (show 0 < 1 / (v * √v) by positivity)]
          ring_nf
      _ ≤ a₁ * (m ^ 3 * (4 + 5 / v₁) * w ^ 2 * |y - x|) :=
          mul_le_mul ha (hdiff.trans (mul_le_mul_of_nonneg_right hK (abs_nonneg _)))
            (abs_nonneg _) ha₁
      _ ≤ (a₁ * m ^ 3 * (4 + 5 / v₁) + b₁) * w ^ 2 * |y - x| := by
          have : 0 ≤ b₁ * w ^ 2 * |y - x| := by positivity
          have e3 : (a₁ * m ^ 3 * (4 + 5 / v₁) + b₁) * w ^ 2 * |y - x| =
            a₁ * (m ^ 3 * (4 + 5 / v₁) * w ^ 2 * |y - x|) + b₁ * w ^ 2 * |y - x| := by ring
          linarith

/-- **The `θ`-scores of the normal location mixture** (Example 3.3.10, pp. 423–424): the
functions `x ↦ ℓ̇_{θ,η}(x 0)` on `Fin 1 → ℝ` over all `θ² = v ≥ v₁` and all probabilities `η`
concentrated on `[−M, M]`. -/
def gaussianScaleScoreClass (v₁ M : ℝ) : Set ((Fin 1 → ℝ) → ℝ) :=
  {f | ∃ v : ℝ≥0, v₁ ≤ v ∧ ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ (∀ᵐ z ∂η, |z| ≤ M) ∧
    f = fun x => gaussianScaleScore v η (x 0)}

/-- **Smoothness of the `θ`-scores on the unit cells**: on `[zⱼ, zⱼ + 1)` every member of
`gaussianScaleScoreClass v₁ M` is bounded by `K(|zⱼ| + 2)²` and Lipschitz with constant
`K(|zⱼ| + 2)²`, `K = (1 + M)³(4 + 5/v₁)/(v₁√v₁) + 1/√v₁`. Proof: `gaussianScaleScore_eq`, the
range and Lipschitz bounds of the mixture scores of the clamped `z` and `z²`
(`abs_mixtureScoreOperator_gaussian_sub_le`), and `scaleScore_bounds`. -/
theorem mem_jetClass_intCell_of_mem_gaussianScaleScoreClass {v₁ M : ℝ} (hv₁ : 0 < v₁)
    (hM : 0 ≤ M) {f : (Fin 1 → ℝ) → ℝ} (hf : f ∈ gaussianScaleScoreClass v₁ M) (j : ℕ) :
    f ∈ jetClass (intCell j) 0 1
      (((1 / (v₁ * √v₁)) * (1 + M) ^ 3 * (4 + 5 / v₁) + 1 / √v₁) * intCellWeight j ^ 2)
      (((1 / (v₁ * √v₁)) * (1 + M) ^ 3 * (4 + 5 / v₁) + 1 / √v₁) * intCellWeight j ^ 2) := by
  obtain ⟨v, hv1, η, hη, hηM, rfl⟩ := hf
  have hvpos : (0 : ℝ) < v := hv₁.trans_le hv1
  have hv : v ≠ 0 := fun h0 => by simp [h0] at hvpos
  set z : ℝ := ((Equiv.intEquivNat.symm j : ℤ) : ℝ) with hz
  have hW : intCellWeight j = (|z| + 1) + 1 := by simp only [intCellWeight, ← hz]; ring
  have hcell : ∀ x ∈ intCell j, |x 0| ≤ |z| + 1 := by
    intro x hx
    have hx' : z ≤ x 0 ∧ x 0 < z + 1 := hx
    rw [abs_le]; constructor <;> cases abs_cases z <;> linarith
  set p : ℝ → ℝ → ℝ := fun x z => gaussianPDFReal z v x
  have hpn : ∀ x z, 0 ≤ p x z := fun x z => gaussianPDFReal_nonneg z v x
  have hc1 : ∀ z, clampM M z ∈ Icc (-M) M := fun z => abs_le.1 (abs_clampM_le hM z)
  have hc2 : ∀ z, clampM M z ^ 2 ∈ Icc 0 (M ^ 2) := fun z =>
    ⟨sq_nonneg _, by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampM_le hM z) 2⟩
  have hm1 : Measurable (clampM M) := measurable_clampM M
  have hm2 : Measurable fun z => clampM M z ^ 2 := hm1.pow_const 2
  have hg1 : ∀ t, mixtureScoreOperator p η (clampM M) t ∈ Icc (-M) M := fun t =>
    mixtureScoreOperator_mem_Icc_of_pos (hpn t) (integrable_gaussianPDFReal_left' v t)
      (mixtureDensity_gaussianPDFReal_pos hv t) hm1.aestronglyMeasurable hc1
  have hg2 : ∀ t, mixtureScoreOperator p η (fun z => clampM M z ^ 2) t ∈ Icc 0 (M ^ 2) :=
    fun t => mixtureScoreOperator_mem_Icc_of_pos (hpn t) (integrable_gaussianPDFReal_left' v t)
      (mixtureDensity_gaussianPDFReal_pos hv t) hm2.aestronglyMeasurable hc2
  have hR : 0 ≤ |z| + 1 := by positivity
  have key : ∀ x ∈ intCell j, ∀ y ∈ intCell j, _ := fun x hx y hy =>
    scaleScore_bounds (v := v) hv₁ hv1 hM hR (hcell x hx) (hcell y hy)
      (abs_le.2 (hg1 (x 0))) (abs_le.2 (hg1 (y 0))) (hg2 (x 0))
      (by
        have := abs_mixtureScoreOperator_gaussian_sub_le hv hηM hm1 hc1 (hcell x hx) (hcell y hy)
        simpa only [sub_neg_eq_add, two_mul] using this)
      (by
        have := abs_mixtureScoreOperator_gaussian_sub_le hv hηM hm2 hc2 (hcell x hx) (hcell y hy)
        simpa only [sub_zero] using this)
  refine ⟨fun _ _ x => gaussianScaleScore v η (x 0), fun x _ => rfl, ?_, ?_⟩
  · intro n _ c x hx
    show |gaussianScaleScore v η (x 0)| ≤ _
    rw [gaussianScaleScore_eq hv hηM, hW]
    exact (key x hx x hx).1
  · intro k hk a x hx y hy
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [jetTaylor, Nat.sub_self, zero_add, Finset.sum_range_one, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.prod_univ_zero,
      Finset.sum_singleton, Nat.cast_zero, sub_zero, Real.rpow_one]
    have hn : |y 0 - x 0| ≤ ‖y - x‖ := by
      have := norm_le_pi_norm (y - x) 0
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    rw [gaussianScaleScore_eq hv hηM, gaussianScaleScore_eq hv hηM, hW]
    refine (key x hx y hy).2.trans (mul_le_mul_of_nonneg_left hn ?_)
    positivity

/-- **The `θ`-scores are Donsker** (the `ℓ̇_{θ,η}` part of (3.3.11), Example 3.3.10, p. 424):
for every law `P` on `Fin 1 → ℝ` with `∑ⱼ (|zⱼ| + 2)² P[zⱼ, zⱼ + 1)^{1/2} < ∞`, `v₁ > 0` and
`M ≥ 0`, `gaussianScaleScoreClass v₁ M` satisfies `IsDonskerL2 P` (Theorem 2.10.27 in the form
of Example 2.10.28, `d = 1`, `α = 1`, with cell constants growing like `(|zⱼ| + 2)²`). -/
theorem isDonskerL2_gaussianScaleScoreClass (P : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure P]
    {v₁ M : ℝ} (hv₁ : 0 < v₁) (hM : 0 ≤ M)
    (hP : Summable fun j => intCellWeight j ^ 2 * √(P (intCell j)).toReal) :
    IsDonskerL2 P (gaussianScaleScoreClass v₁ M) := by
  have hK : 0 ≤ (1 / (v₁ * √v₁)) * (1 + M) ^ 3 * (4 + 5 / v₁) + 1 / √v₁ := by positivity
  refine isDonskerL2_jetPartition P (X := intCell)
    (fun _ => measurableSet_Ico.preimage (measurable_pi_apply 0)) ?_ ?_ ?_
    (c := fun j _ => ((Equiv.intEquivNat.symm j : ℤ) : ℝ)) zero_le_one ?_
    (m := 0) (α := 1) (by norm_num) (by norm_num)
    (M := fun j => ((1 / (v₁ * √v₁)) * (1 + M) ^ 3 * (4 + 5 / v₁) + 1 / √v₁) *
      intCellWeight j ^ 2)
    (fun j => by positivity) ?_ ?_
    (fun f hf j => mem_jetClass_intCell_of_mem_gaussianScaleScoreClass hv₁ hM hf j)
  · intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => hij ?_
    rw [mem_intCell_iff] at hi hj
    exact Equiv.intEquivNat.symm.injective (hi.symm.trans hj)
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨Equiv.intEquivNat ⌊x 0⌋, ?_⟩
    rw [mem_intCell_iff, Equiv.symm_apply_apply]
  · intro j
    exact Convex.isPreconnected ((convex_Ico _ _).is_linear_preimage
      (f := fun x : Fin 1 → ℝ => x 0)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear)
  · intro j x hx i
    rw [Fin.fin_one_eq_zero i]
    have hx' := hx
    simp only [intCell, mem_preimage, mem_Ico] at hx'
    rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]
  · simpa only [mul_assoc] using hP.mul_left _
  · rintro f ⟨v, hv1, η, hη, -, rfl⟩
    have hv : v ≠ 0 := fun h0 => by
      have := hv₁.trans_le hv1
      simp [h0] at this
    exact (measurable_gaussianScaleScore hv η).comp (measurable_pi_apply 0)

/-- **The `θ`-part of (3.3.11) in the book's example**: under the normal location mixture law
`P₀ = P_{v₀,η₀}` with `η₀` concentrated on a compact interval, the `θ`-scores over all
`θ² ≥ v₁ > 0` and all `η` on `[−M, M]` form a `P₀`-Donsker class. -/
theorem isDonskerL2_gaussianScaleScoreClass_gaussianMixtureLaw (v₀ : ℝ≥0) [Fact (v₀ ≠ 0)]
    {η₀ : Measure ℝ} [IsProbabilityMeasure η₀] {M₀ : ℝ} (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M₀) {v₁ M : ℝ}
    (hv₁ : 0 < v₁) (hM : 0 ≤ M) :
    IsDonskerL2 (gaussianMixtureLaw v₀ η₀) (gaussianScaleScoreClass v₁ M) :=
  isDonskerL2_gaussianScaleScoreClass _ hv₁ hM
    (summable_intCellWeight_sq_of_integrable _
      (integrable_gaussianMixtureLaw_two_add_abs_pow v₀ hη₀ 8))

end ScaleScoreDonsker

section FullClass

private theorem cell_measurableSet (j : ℕ) : MeasurableSet (intCell j) :=
  measurableSet_Ico.preimage (measurable_pi_apply 0)

private theorem cell_pairwise_disjoint : Pairwise (Function.onFun Disjoint intCell) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hi hj => hij ?_
  rw [mem_intCell_iff] at hi hj
  exact Equiv.intEquivNat.symm.injective (hi.symm.trans hj)

private theorem cell_iUnion : ⋃ j, intCell j = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨Equiv.intEquivNat ⌊x 0⌋, ?_⟩
  rw [mem_intCell_iff, Equiv.symm_apply_apply]

private theorem cell_isPreconnected (j : ℕ) : IsPreconnected (intCell j) :=
  Convex.isPreconnected ((convex_Ico _ _).is_linear_preimage (f := fun x : Fin 1 → ℝ => x 0)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear)

private theorem cell_subset_box (j : ℕ) : ∀ x ∈ intCell j, ∀ i,
    |x i - (fun _ : Fin 1 => ((Equiv.intEquivNat.symm j : ℤ) : ℝ)) i| ≤ 1 := by
  intro x hx i
  rw [Fin.fin_one_eq_zero i]
  have hx' := hx
  simp only [intCell, mem_preimage, mem_Ico] at hx'
  rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]

/-- The class `lipUnitClass` as functions `x ↦ h(x 0)` on `Fin 1 → ℝ`. -/
def lipUnitClassFin : Set ((Fin 1 → ℝ) → ℝ) := (fun h x => h (x 0)) '' lipUnitClass

/-- **`lipUnitClass` is Donsker** under every law `Q` on `Fin 1 → ℝ` with
`∑ⱼ (|zⱼ| + 2) Q[zⱼ, zⱼ + 1)^{1/2} < ∞` (Theorem 2.10.27 in the form of Example 2.10.28 with
`d = 1`, `α = 1`; on each cell the members are bounded by `1` and `1`-Lipschitz). This gives the
`y`-part `h(y)` of `A_{θ,η}h` in (3.3.11). -/
theorem isDonskerL2_lipUnitClassFin (Q : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure Q]
    (hQ : Summable fun j => intCellWeight j * √(Q (intCell j)).toReal) :
    IsDonskerL2 Q lipUnitClassFin := by
  refine isDonskerL2_jetPartition Q (X := intCell) cell_measurableSet cell_pairwise_disjoint
    cell_iUnion cell_isPreconnected
    (c := fun j _ => ((Equiv.intEquivNat.symm j : ℤ) : ℝ)) zero_le_one cell_subset_box
    (m := 0) (α := 1) (by norm_num) (by norm_num) (M := intCellWeight)
    (fun j => by simp only [intCellWeight]; positivity) hQ ?_ ?_
  · rintro f ⟨h, hh, rfl⟩
    exact (measurable_of_mem_lipUnitClass hh).comp (measurable_pi_apply 0)
  · rintro f ⟨h, hh, rfl⟩ j
    have hw : 1 ≤ intCellWeight j := by
      simp only [intCellWeight]; linarith [abs_nonneg ((Equiv.intEquivNat.symm j : ℤ) : ℝ)]
    refine ⟨fun _ _ x => h (x 0), fun x _ => rfl, ?_, ?_⟩
    · intro n _ c x _
      exact (abs_le_one_of_mem_lipUnitClass hh _).trans hw
    · intro k hk a x hx y hy
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [jetTaylor, Nat.sub_self, zero_add, Finset.sum_range_one, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.prod_univ_zero,
        Finset.sum_singleton, Nat.cast_zero, sub_zero, Real.rpow_one]
      have hn : |y 0 - x 0| ≤ ‖y - x‖ := by
        have := norm_le_pi_norm (y - x) 0
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      calc |h (y 0) - h (x 0)| ≤ |y 0 - x 0| := abs_sub_le_of_mem_lipUnitClass hh _ _
        _ ≤ ‖y - x‖ := hn
        _ ≤ intCellWeight j * ‖y - x‖ := le_mul_of_one_le_left (norm_nonneg _) hw

/-- **The scores `A_{θ,η}h` on the product space** (Example 3.3.10, p. 423):
`(x, y) ↦ B_{θ,η}h(x 0) + h(y)` on `(Fin 1 → ℝ) × ℝ`, over all `θ² = v ≥ v₁`, all probabilities
`η` concentrated on `[−M, M]` and all `h ∈ lipUnitClass`. -/
def gaussianMixtureAScoreClass (v₁ M : ℝ) : Set ((Fin 1 → ℝ) × ℝ → ℝ) :=
  {f | ∃ v : ℝ≥0, v₁ ≤ v ∧ ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ (∀ᵐ z ∂η, |z| ≤ M) ∧
    ∃ h ∈ lipUnitClass, f = fun q =>
      mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h (q.1 0) + h q.2}

/-- **The class of (3.3.11)** (Example 3.3.10, p. 424):
`{ℓ̇_{θ,η}, A_{θ,η}h : h ∈ lipUnitClass}` over all `θ² = v ≥ v₁` and all `η` concentrated on
`[−M, M]`, as functions of the observation `(x, y)`. It contains the book's class for
`‖θ − θ₀‖ + ‖η − η₀‖ < δ` once `(θ₀ − δ)² ≥ v₁ > 0` and all mixing laws live on `[−M, M]`. -/
def gaussianMixtureScoreFullClass (v₁ M : ℝ) : Set ((Fin 1 → ℝ) × ℝ → ℝ) :=
  liftFstClass (gaussianScaleScoreClass v₁ M) ∪ gaussianMixtureAScoreClass v₁ M

/-- **(3.3.11), Donsker part, for a general law of `(X, Y)`** (Example 3.3.10, p. 424): if the
law `Q` of `(X, Y)` on `(Fin 1 → ℝ) × ℝ` has `E(2 + |X|)⁸ < ∞` and `E(2 + |Y|)⁶ < ∞`, then
`gaussianMixtureScoreFullClass v₁ M` is `Q`-Donsker for all `v₁ > 0`, `M ≥ 0`. No independence
of `X` and `Y` is needed. Proof: the `x`-classes (`θ`-scores and mixture scores) are Donsker
under the law of `X` (`isDonskerL2_gaussianScaleScoreClass`,
`isDonskerL2_gaussianMixtureScoreClass`), `lipUnitClass` is Donsker under the law of `Y`
(`isDonskerL2_lipUnitClassFin`); they lift to `(x, y)` along the measure-preserving coordinate
maps (`IsDonskerL2.comp_measurePreserving`), the sums `B_{θ,η}h(x) + g(y)` with `h` and `g`
chosen independently form a Donsker class (`IsDonskerL2.add`, constant envelope `2`), and a
finite union and a subclass of Donsker classes are Donsker. -/
theorem isDonskerL2_gaussianMixtureScoreFullClass_of_integrable
    (Q : Measure ((Fin 1 → ℝ) × ℝ)) [IsProbabilityMeasure Q] {v₁ M : ℝ} (hv₁ : 0 < v₁)
    (hM : 0 ≤ M) (hX : Integrable (fun q => (2 + |q.1 0|) ^ 8) Q)
    (hY : Integrable (fun q => (2 + |q.2|) ^ 6) Q) :
    IsDonskerL2 Q (gaussianMixtureScoreFullClass v₁ M) := by
  set c : ℝ → (Fin 1 → ℝ) := fun t _ => t
  have hcm : Measurable c := measurable_const_fun_fin_one
  set T : (Fin 1 → ℝ) × ℝ → (Fin 1 → ℝ) := fun q => c q.2
  have hTm : Measurable T := hcm.comp measurable_snd
  set PX := Q.map Prod.fst
  set PY := Q.map T
  have : IsProbabilityMeasure PX :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure PY :=
    (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 inferInstance
  have hXm : Integrable (fun x : Fin 1 → ℝ => (2 + |x 0|) ^ 8) PX :=
    (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      measurable_fst.aemeasurable).2 hX
  have hYm : Integrable (fun x : Fin 1 → ℝ => (2 + |x 0|) ^ 6) PY :=
    (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      hTm.aemeasurable).2 hY
  have hS2 := summable_intCellWeight_sq_of_integrable PX hXm
  have hS1 : Summable fun j => intCellWeight j * √(PX (intCell j)).toReal := by
    refine hS2.of_nonneg_of_le (fun j => by simp only [intCellWeight]; positivity) fun j => ?_
    have hw : 1 ≤ intCellWeight j := by
      simp only [intCellWeight]; linarith [abs_nonneg ((Equiv.intEquivNat.symm j : ℤ) : ℝ)]
    have : intCellWeight j ≤ intCellWeight j ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hT1 : MeasurePreserving Prod.fst Q PX := ⟨measurable_fst, rfl⟩
  have hT2 : MeasurePreserving T Q PY := ⟨hTm, rfl⟩
  have hBm : ∀ f ∈ gaussianMixtureScoreClass v₁ M, Measurable f := by
    rintro f ⟨v, hv1, η, hη, -, h, hh, -, rfl⟩
    have hv : v ≠ 0 := fun h0 => by
      have := hv₁.trans_le hv1
      simp [h0] at this
    exact ((isDensityKernel_gaussianPDFReal hv).measurable_mixtureScoreOperator (η := η)
      hh).comp (measurable_pi_apply 0)
  have hθ := (isDonskerL2_gaussianScaleScoreClass PX hv₁ hM hS2).comp_measurePreserving hT1
    (by
      rintro f ⟨v, hv1, η, hη, -, rfl⟩
      have hv : v ≠ 0 := fun h0 => by
        have := hv₁.trans_le hv1
        simp [h0] at this
      exact (measurable_gaussianScaleScore hv η).comp (measurable_pi_apply 0))
  have hB := (isDonskerL2_gaussianMixtureScoreClass PX hv₁ hM hS1).comp_measurePreserving hT1
    hBm
  have hYc := (isDonskerL2_lipUnitClassFin PY
    (summable_intCellWeight_of_integrable PY hYm)).comp_measurePreserving hT2
    (by
      rintro f ⟨h, hh, rfl⟩
      exact (measurable_of_mem_lipUnitClass hh).comp (measurable_pi_apply 0))
  have : Nonempty ↥((fun f => f ∘ Prod.fst) '' gaussianMixtureScoreClass v₁ M ∪
      (fun f => f ∘ T) '' lipUnitClassFin) :=
    ⟨⟨(fun x : Fin 1 → ℝ => (fun _ : ℝ => (1 : ℝ)) (x 0)) ∘ T,
      Or.inr ⟨_, ⟨_, one_mem_lipUnitClass, rfl⟩, rfl⟩⟩⟩
  have hsum := hB.add hYc (G := fun _ => 2)
    (by
      rintro f (⟨g, hg, rfl⟩ | ⟨g, ⟨h, hh, rfl⟩, rfl⟩)
      · exact (hBm g hg).comp measurable_fst
      · exact ((measurable_of_mem_lipUnitClass hh).comp (measurable_pi_apply 0)).comp hTm)
    (integrable_const _)
    (by
      rintro f (⟨g, ⟨v, -, η, -, -, h, -, h01, rfl⟩, rfl⟩ | ⟨g, ⟨h, hh, rfl⟩, rfl⟩) q
      · have := mixtureScoreOperator_mem_Icc (fun x z => gaussianPDFReal_nonneg z v x) η h01
          (q.1 0)
        simp only [Function.comp_apply]
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      · simp only [Function.comp_apply]
        linarith [abs_le_one_of_mem_lipUnitClass hh (q.2)])
  refine (hθ.union hsum).mono ?_
  rintro f (⟨g, hg, rfl⟩ | ⟨v, hv1, η, hη, hηM, h, hh, rfl⟩)
  · exact Or.inl ⟨g, hg, rfl⟩
  · refine Or.inr ⟨_, ⟨fun x => mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h
      (x 0), ⟨v, hv1, η, hη, hηM, h, measurable_of_mem_lipUnitClass hh, hh.1, rfl⟩, rfl⟩,
      _, ⟨fun x => h (x 0), ⟨h, hh, rfl⟩, rfl⟩, ?_⟩
    funext q
    rfl

/-- **(3.3.11), Donsker part, in the book's example** (Example 3.3.10, p. 424: "Theorem 2.10.27
implies that (3.3.11) is satisfied"): under the true law `P₀ ⊗ η₀` of `(X, Y)`, with `P₀` the
normal location mixture of variance `v₀ = θ₀² ≠ 0` and `η₀` concentrated on `[−M₀, M₀]`, the
class `{ℓ̇_{θ,η}, A_{θ,η}h : h ∈ lipUnitClass}` over all `θ² ≥ v₁ > 0` and all mixing laws on
`[−M, M]` is Donsker. -/
theorem isDonskerL2_gaussianMixtureScoreFullClass (v₀ : ℝ≥0) [Fact (v₀ ≠ 0)] {η₀ : Measure ℝ}
    [IsProbabilityMeasure η₀] {M₀ : ℝ} (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M₀) {v₁ M : ℝ} (hv₁ : 0 < v₁)
    (hM : 0 ≤ M) :
    IsDonskerL2 ((gaussianMixtureLaw v₀ η₀).prod η₀) (gaussianMixtureScoreFullClass v₁ M) := by
  refine isDonskerL2_gaussianMixtureScoreFullClass_of_integrable _ hv₁ hM
    ((integrable_gaussianMixtureLaw_two_add_abs_pow v₀ hη₀ 8).comp_fst η₀) ?_
  have : Integrable (fun t : ℝ => (2 + |t|) ^ 6) η₀ := by
    refine (integrable_const ((2 + M₀) ^ 6)).mono' (Measurable.aestronglyMeasurable
      (by fun_prop)) ?_
    filter_upwards [hη₀] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 6
  exact this.comp_snd _

end FullClass

section L2Continuity

/-- **The distance between mixing laws**: `sup_{h ∈ lipUnitClass} |∫ h dη − ∫ h dη₀|`. The book
(Example 3.3.10, p. 423) identifies `η` with `h ↦ ∫ h dη` in `ℓ^∞(H)`; since
`lipUnitClass ⊇ H ⊇ ½ lipUnitClass`, this distance lies between the book's `‖η − η₀‖_H` and
twice it. -/
noncomputable def lipUnitDist (η η₀ : Measure ℝ) : ℝ :=
  ⨆ h : lipUnitClass, |∫ z, (h : ℝ → ℝ) z ∂η - ∫ z, (h : ℝ → ℝ) z ∂η₀|

variable {η η₀ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure η₀]

private theorem integral_mem_Icc_of_mem_lipUnitClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hh : h ∈ lipUnitClass) : ∫ z, h z ∂μ ∈ Icc (0 : ℝ) 1 := by
  have hi : Integrable h μ := (integrable_const (1 : ℝ)).mono'
    (measurable_of_mem_lipUnitClass hh).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_lipUnitClass hh z)
  refine ⟨integral_nonneg fun z => (hh.1 z).1, ?_⟩
  calc ∫ z, h z ∂μ ≤ ∫ _z, (1 : ℝ) ∂μ :=
        integral_mono hi (integrable_const _) fun z => (hh.1 z).2
    _ = 1 := by simp

/-- `|∫ h dη − ∫ h dη₀| ≤ lipUnitDist η η₀` for every `h ∈ lipUnitClass`. -/
theorem abs_integral_sub_le_lipUnitDist {h : ℝ → ℝ} (hh : h ∈ lipUnitClass) :
    |∫ z, h z ∂η - ∫ z, h z ∂η₀| ≤ lipUnitDist η η₀ := by
  refine le_ciSup (f := fun h : lipUnitClass =>
    |∫ z, (h : ℝ → ℝ) z ∂η - ∫ z, (h : ℝ → ℝ) z ∂η₀|) ⟨1, ?_⟩ ⟨h, hh⟩
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  have h1 := integral_mem_Icc_of_mem_lipUnitClass η hg
  have h2 := integral_mem_Icc_of_mem_lipUnitClass η₀ hg
  simp only
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem lipUnitDist_nonneg : 0 ≤ lipUnitDist η η₀ :=
  (abs_nonneg _).trans (abs_integral_sub_le_lipUnitDist (η := η) (η₀ := η₀) one_mem_lipUnitClass)

/-- **Bounded Lipschitz test functions**: if `|∫ h dη − ∫ h dη₀| ≤ δ` for every `h ∈ lipUnitClass`,
then `|∫ f dη − ∫ f dη₀| ≤ 2Kδ` for every `f` with `|f| ≤ K` and Lipschitz constant `K`
(apply the hypothesis to `(f + K)/(2K) ∈ lipUnitClass`). -/
theorem abs_integral_sub_le_of_lipschitz {δ : ℝ}
    (hδ : ∀ h ∈ lipUnitClass, |∫ z, h z ∂η - ∫ z, h z ∂η₀| ≤ δ) {f : ℝ → ℝ} {K : ℝ}
    (hfb : ∀ z, |f z| ≤ K) (hfl : ∀ a b, |f a - f b| ≤ K * |a - b|) :
    |∫ z, f z ∂η - ∫ z, f z ∂η₀| ≤ 2 * K * δ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hfb 0)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ _ one_mem_lipUnitClass)
  rcases hK0.eq_or_lt with hK | hK
  · have hf0 : f = fun _ => 0 := funext fun z => abs_nonpos_iff.1 (hK ▸ hfb z)
    subst hf0
    simp only [integral_zero, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg two_pos.le hK0) hδ0
  have hfc : Continuous f := (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun a b => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK.le]; exact hfl a b).continuous
  have hfi : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], Integrable f μ := fun μ _ =>
    (integrable_const K).mono' hfc.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hfb z)
  set g : ℝ → ℝ := fun z => (f z + K) / (2 * K) with hgdef
  have hg : g ∈ lipUnitClass := by
    refine ⟨fun z => ⟨div_nonneg (by linarith [(abs_le.1 (hfb z)).1]) (by positivity),
      (div_le_one (by positivity)).2 (by linarith [(abs_le.1 (hfb z)).2])⟩,
      LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have e : g a - g b = (f a - f b) / (2 * K) := by simp only [hgdef]; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * K), div_le_iff₀ (by positivity)]
    have := hfl a b
    nlinarith [abs_nonneg (a - b)]
  have e : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ∫ z, g z ∂μ = (∫ z, f z ∂μ + K) / (2 * K) := fun μ _ => by
    simp only [hgdef]
    rw [integral_div, integral_add (hfi μ) (integrable_const K)]
    simp
  have := hδ g hg
  rw [e, e, show (∫ z, f z ∂η + K) / (2 * K) - (∫ z, f z ∂η₀ + K) / (2 * K) =
    (∫ z, f z ∂η - ∫ z, f z ∂η₀) / (2 * K) by ring, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * K), div_le_iff₀ (by positivity)] at this
  linarith

/-- The constant `(2πv)^{−1/2}` bounding the normal density. -/
private noncomputable def gc (v : ℝ≥0) : ℝ := (√(2 * Real.pi * v))⁻¹

private theorem gc_nonneg (v : ℝ≥0) : 0 ≤ gc v := by unfold gc; positivity

/-- **The normal density is Lipschitz in its mean**, uniformly in `x`:
`|φ_{a,v}(x) − φ_{b,v}(x)| ≤ (2πv)^{−1/2}(1 + 1/v)|a − b|`. -/
private theorem abs_gaussianPDFReal_sub_le {v : ℝ≥0} (hv : v ≠ 0) (x a b : ℝ) :
    |gaussianPDFReal a v x - gaussianPDFReal b v x| ≤ gc v * (1 + 1 / v) * |a - b| := by
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have hd : ∀ z, HasDerivAt (fun z => gaussianPDFReal z v x)
      (gaussianPDFReal z v x * ((x - z) / v)) z := by
    intro z
    have h1 : HasDerivAt (fun y => -(x - y) ^ 2 / (2 * (v : ℝ))) ((x - z) / v) z := by
      have := (((hasDerivAt_id' z).const_sub x).pow 2).neg.div_const (2 * (v : ℝ))
      convert this using 1
      field_simp
      ring
    have e : (fun z => gaussianPDFReal z v x) =
        fun y => gc v * Real.exp (-(x - y) ^ 2 / (2 * (v : ℝ))) := by
      funext y; rw [gaussianPDFReal_def, gc]
    rw [e]
    convert h1.exp.const_mul (gc v) using 1
    rw [gaussianPDFReal_def, gc]; ring
  have hb : ∀ z, ‖gaussianPDFReal z v x * ((x - z) / v)‖ ≤ gc v * (1 + 1 / v) := by
    intro z
    set s : ℝ := (x - z) ^ 2 / (2 * v) with hs
    have hs0 : 0 ≤ s := by positivity
    have hφ : gaussianPDFReal z v x = gc v * Real.exp (-s) := by
      rw [gaussianPDFReal_def, gc, hs]; simp only [neg_div]
    have he : Real.exp (-s) * (1 + s) ≤ 1 := by
      have := Real.add_one_le_exp s
      calc Real.exp (-s) * (1 + s) ≤ Real.exp (-s) * Real.exp s :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hu : |x - z| / v ≤ (1 + 1 / v) * (1 + s) := by
      have h2 : |x - z| ≤ (1 + (x - z) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|x - z| - 1), sq_abs (x - z)]
      rw [hs, div_le_iff₀ hvpos]
      have : (1 + 1 / (v : ℝ)) * (1 + (x - z) ^ 2 / (2 * v)) * v =
          v + 1 + (x - z) ^ 2 / 2 + (x - z) ^ 2 / (2 * v) := by
        field_simp; ring
      rw [this]
      have : 0 ≤ (x - z) ^ 2 / (2 * v) := by positivity
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, hφ, abs_mul, abs_of_nonneg (gc_nonneg v),
      abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hvpos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (gc_nonneg v)
    calc Real.exp (-s) * (|x - z| / v) ≤ Real.exp (-s) * ((1 + 1 / v) * (1 + s)) :=
          mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
      _ = (1 + 1 / v) * (Real.exp (-s) * (1 + s)) := by ring
      _ ≤ (1 + 1 / v) * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 1 + 1 / v := mul_one _
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => gaussianPDFReal z v x)
    (s := univ) (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => hb z) convex_univ
    (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs] using this

end L2Continuity

section L2Bounds

/-- The pointwise error term `e(v, δ, x) = 2(2πv)^{−1/2}(2 + 1/v)|δ| + ∫ |φ_{z,v}(x) −
φ_{z,v₀}(x)| dη₀(z)`. -/
private noncomputable def mixErr (v₀ v : ℝ≥0) (η₀ : Measure ℝ) (δ x : ℝ) : ℝ :=
  2 * (gc v * (2 + 1 / v)) * |δ| + ∫ z, |gaussianPDFReal z v x - gaussianPDFReal z v₀ x| ∂η₀

/-- The pointwise gap `min(1, 2e(v, δ, x)/p_{v₀}(x | η₀))`. -/
private noncomputable def mixGap (v₀ v : ℝ≥0) (η₀ : Measure ℝ) (δ x : ℝ) : ℝ :=
  min 1 (2 * mixErr v₀ v η₀ δ x / mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x)

private theorem mixErr_nonneg (v₀ v : ℝ≥0) (η₀ : Measure ℝ) (δ x : ℝ) :
    0 ≤ mixErr v₀ v η₀ δ x := by
  unfold mixErr
  have := gc_nonneg v
  have : 0 ≤ ∫ z, |gaussianPDFReal z v x - gaussianPDFReal z v₀ x| ∂η₀ :=
    integral_nonneg fun _ => abs_nonneg _
  positivity

private theorem mixGap_nonneg (v₀ v : ℝ≥0) (η₀ : Measure ℝ) [IsProbabilityMeasure η₀]
    (hv₀ : v₀ ≠ 0) (δ x : ℝ) : 0 ≤ mixGap v₀ v η₀ δ x :=
  le_min zero_le_one (div_nonneg (mul_nonneg two_pos.le (mixErr_nonneg _ _ _ _ _))
    (mixtureDensity_gaussianPDFReal_pos hv₀ x).le)

private theorem mixGap_le_one (v₀ v : ℝ≥0) (η₀ : Measure ℝ) (δ x : ℝ) :
    mixGap v₀ v η₀ δ x ≤ 1 := min_le_left _ _

variable {η η₀ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure η₀]

/-- The numerators: `|∫ h φ_{·,v}(x) dη − ∫ h φ_{·,v₀}(x) dη₀| ≤ (C + L) e(v, δ, x)` for `|h| ≤ C`
with Lipschitz constant `L`. -/
private theorem abs_integral_mul_gaussian_sub_le {v v₀ : ℝ≥0} (hv : v ≠ 0) {δ : ℝ}
    (hδ : ∀ h ∈ lipUnitClass, |∫ z, h z ∂η - ∫ z, h z ∂η₀| ≤ δ) {h : ℝ → ℝ}
    (hm : Measurable h) {C L : ℝ} (hC : ∀ z, |h z| ≤ C) (hL0 : 0 ≤ L)
    (hL : ∀ a b, |h a - h b| ≤ L * |a - b|) (x : ℝ) :
    |∫ z, h z * gaussianPDFReal z v x ∂η - ∫ z, h z * gaussianPDFReal z v₀ x ∂η₀| ≤
      (C + L) * mixErr v₀ v η₀ δ x := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hc0 := gc_nonneg v
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have hφb : ∀ z, |gaussianPDFReal z v x| ≤ gc v := fun z => by
    rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; exact gaussianPDFReal_le_inv_sqrt' z v x
  set K := (C + L) * (gc v * (2 + 1 / v)) with hK
  have hfb : ∀ z, |h z * gaussianPDFReal z v x| ≤ K := fun z => by
    rw [abs_mul]
    calc |h z| * |gaussianPDFReal z v x| ≤ C * gc v :=
          mul_le_mul (hC z) (hφb z) (abs_nonneg _) hC0
      _ ≤ K := by
          rw [hK]
          have : 0 ≤ 1 / (v : ℝ) := by positivity
          nlinarith [mul_nonneg hL0 hc0, mul_nonneg hC0 hc0, mul_nonneg (mul_nonneg hC0 hc0) this,
            mul_nonneg (mul_nonneg hL0 hc0) this]
  have hfl : ∀ a b, |h a * gaussianPDFReal a v x - h b * gaussianPDFReal b v x| ≤
      K * |a - b| := fun a b => by
    have e : h a * gaussianPDFReal a v x - h b * gaussianPDFReal b v x =
        h a * (gaussianPDFReal a v x - gaussianPDFReal b v x) +
          gaussianPDFReal b v x * (h a - h b) := by ring
    have h1 : |h a * (gaussianPDFReal a v x - gaussianPDFReal b v x)| ≤
        C * (gc v * (1 + 1 / v) * |a - b|) := by
      rw [abs_mul]
      exact mul_le_mul (hC a) (abs_gaussianPDFReal_sub_le hv x a b) (abs_nonneg _) hC0
    have h2 : |gaussianPDFReal b v x * (h a - h b)| ≤ gc v * (L * |a - b|) := by
      rw [abs_mul]
      exact mul_le_mul (hφb b) (hL a b) (abs_nonneg _) hc0
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [hK]
    have : 0 ≤ 1 / (v : ℝ) := by positivity
    have hab := abs_nonneg (a - b)
    nlinarith [mul_nonneg (mul_nonneg hL0 hc0) hab, mul_nonneg (mul_nonneg hC0 hc0) hab,
      mul_nonneg (mul_nonneg (mul_nonneg hL0 hc0) this) hab]
  have h1 := abs_integral_sub_le_of_lipschitz hδ hfb hfl
  have hφi : ∀ (w : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Integrable (fun z => gaussianPDFReal z w x) μ := fun w μ _ =>
    (integrable_const (√(2 * Real.pi * w))⁻¹).mono'
      (measurable_gaussianPDFReal_left' w x).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        exact gaussianPDFReal_le_inv_sqrt' z w x)
  have hhφ : ∀ (w : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Integrable (fun z => h z * gaussianPDFReal z w x) μ := fun w μ _ =>
    (hφi w μ).bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC z)
  have h2 : |∫ z, h z * gaussianPDFReal z v x ∂η₀ - ∫ z, h z * gaussianPDFReal z v₀ x ∂η₀| ≤
      C * ∫ z, |gaussianPDFReal z v x - gaussianPDFReal z v₀ x| ∂η₀ := by
    rw [← integral_sub (hhφ v η₀) (hhφ v₀ η₀), ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (((hφi v η₀).sub (hφi v₀ η₀)).abs.const_mul C)
      (Eventually.of_forall fun z => ?_))
    simp only
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _)
  have hI : 0 ≤ ∫ z, |gaussianPDFReal z v x - gaussianPDFReal z v₀ x| ∂η₀ :=
    integral_nonneg fun _ => abs_nonneg _
  calc _ ≤ |∫ z, h z * gaussianPDFReal z v x ∂η - ∫ z, h z * gaussianPDFReal z v x ∂η₀| +
        |∫ z, h z * gaussianPDFReal z v x ∂η₀ - ∫ z, h z * gaussianPDFReal z v₀ x ∂η₀| :=
        abs_sub_le _ _ _
    _ ≤ 2 * K * δ + C * ∫ z, |gaussianPDFReal z v x - gaussianPDFReal z v₀ x| ∂η₀ :=
        add_le_add h1 h2
    _ ≤ (C + L) * mixErr v₀ v η₀ δ x := by
        unfold mixErr
        rw [hK]
        have hδa : δ ≤ |δ| := le_abs_self δ
        have hK0 : 0 ≤ (C + L) * (gc v * (2 + 1 / v)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hδa hK0, mul_nonneg hL0 hI]

/-- **The pointwise continuity estimate for the mixture scores**: for `|h| ≤ C` with Lipschitz
constant `L`, `|B_{v,η}h(x) − B_{v₀,η₀}h(x)| ≤ (2C + L) min(1, 2e(v, δ, x)/p_{v₀}(x | η₀))`. -/
private theorem abs_mixtureScoreOperator_sub_le_mixGap {v v₀ : ℝ≥0} (hv : v ≠ 0)
    (hv₀ : v₀ ≠ 0) {δ : ℝ} (hδ : ∀ h ∈ lipUnitClass, |∫ z, h z ∂η - ∫ z, h z ∂η₀| ≤ δ)
    {h : ℝ → ℝ} (hm : Measurable h) {C L : ℝ} (hC : ∀ z, |h z| ≤ C) (hL0 : 0 ≤ L)
    (hL : ∀ a b, |h a - h b| ≤ L * |a - b|) (x : ℝ) :
    |mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h x -
        mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x| ≤
      (2 * C + L) * mixGap v₀ v η₀ δ x := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hEN := abs_integral_mul_gaussian_sub_le (η := η) (η₀ := η₀) (v₀ := v₀) hv hδ hm hC hL0
    hL x
  have hED := abs_integral_mul_gaussian_sub_le (η := η) (η₀ := η₀) (v₀ := v₀) hv hδ
    (h := fun _ => 1) measurable_const (C := 1) (fun _ => by simp) le_rfl
    (fun a b => by simp) x
  simp only [one_mul, add_zero] at hED
  have hB := (isDensityKernel_gaussianPDFReal hv).abs_mixtureScoreOperator_le (η := η) hC x
  have hB₀ := (isDensityKernel_gaussianPDFReal hv₀).abs_mixtureScoreOperator_le (η := η₀) hC x
  have hD := mixtureDensity_gaussianPDFReal_pos (η := η) hv x
  have hD₀ := mixtureDensity_gaussianPDFReal_pos (η := η₀) hv₀ x
  have he := mixErr_nonneg v₀ v η₀ δ x
  set e := mixErr v₀ v η₀ δ x
  set D := mixtureDensity (fun x z => gaussianPDFReal z v x) η x with hDdef
  set D₀ := mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x with hD₀def
  set N := ∫ z, h z * gaussianPDFReal z v x ∂η
  set N₀ := ∫ z, h z * gaussianPDFReal z v₀ x ∂η₀
  have hBdef : mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h x = N / D := rfl
  have hB₀def : mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x = N₀ / D₀ := rfl
  have hEDD : |D - D₀| ≤ e := hED
  rw [hB₀def] at hB₀
  rw [hBdef] at hB
  rw [hBdef, hB₀def]
  unfold mixGap
  rw [← hD₀def]
  by_cases hcase : 2 * e ≤ D₀
  · have hmin : min 1 (2 * e / D₀) = 2 * e / D₀ :=
      min_eq_right ((div_le_one hD₀).2 hcase)
    rw [hmin]
    have hDlow : D₀ / 2 ≤ D := by linarith [(abs_le.1 hEDD).1]
    have hkey : N / D - N₀ / D₀ = ((N - N₀) - N₀ / D₀ * (D - D₀)) / D := by
      field_simp; ring
    rw [hkey, abs_div, abs_of_pos hD]
    have hnum : |(N - N₀) - N₀ / D₀ * (D - D₀)| ≤ (2 * C + L) * e := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul hB₀ hEDD (abs_nonneg _) hC0
      nlinarith
    calc |(N - N₀) - N₀ / D₀ * (D - D₀)| / D ≤ (2 * C + L) * e / D :=
          div_le_div_of_nonneg_right hnum hD.le
      _ ≤ (2 * C + L) * e / (D₀ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDlow
      _ = (2 * C + L) * (2 * e / D₀) := by field_simp
  · push Not at hcase
    have hmin : min 1 (2 * e / D₀) = 1 := min_eq_left ((one_le_div hD₀).2 hcase.le)
    rw [hmin, mul_one]
    calc |N / D - N₀ / D₀| ≤ |N / D| + |N₀ / D₀| := abs_sub _ _
      _ ≤ 2 * C + L := by linarith

/-- The `θ`-score through the constants `a(v) = 1/(v√v)`, `b(v) = 1/√v`. -/
private theorem scaleScore_eq_ab {v : ℝ≥0} (S : ℝ) :
    (S / v - 1) / √(v : ℝ) = 1 / (v * √(v : ℝ)) * S - 1 / √(v : ℝ) := by
  rcases eq_or_ne (v : ℝ) 0 with h | h
  · simp [h]
  · have : √(v : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne v.2 (Ne.symm h))
    field_simp

/-- **The pointwise continuity estimate for the `θ`-scores**: for `η`, `η₀` concentrated on
`[−M, M]`, `|ℓ̇_{v,η}(x) − ℓ̇_{v₀,η₀}(x)| ≤ (|x| + M)²|a(v) − a(v₀)| + |b(v) − b(v₀)| +
a(v₀)(2|x|(2M + 1) + 2M² + 2M) min(1, 2e(v, δ, x)/p_{v₀}(x | η₀))`. -/
private theorem abs_gaussianScaleScore_sub_le {v v₀ : ℝ≥0} (hv : v ≠ 0) (hv₀ : v₀ ≠ 0)
    {M : ℝ} (hη : ∀ᵐ z ∂η, |z| ≤ M) (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {δ : ℝ}
    (hδ : ∀ h ∈ lipUnitClass, |∫ z, h z ∂η - ∫ z, h z ∂η₀| ≤ δ) (x : ℝ) :
    |gaussianScaleScore v η x - gaussianScaleScore v₀ η₀ x| ≤
      (|x| + M) ^ 2 * |1 / (v * √(v : ℝ)) - 1 / (v₀ * √(v₀ : ℝ))| +
        |1 / √(v : ℝ) - 1 / √(v₀ : ℝ)| +
        1 / (v₀ * √(v₀ : ℝ)) * (2 * |x| * (2 * M + 1) + (2 * M ^ 2 + 2 * M)) *
          mixGap v₀ v η₀ δ x := by
  obtain ⟨z₀, hz₀⟩ := hη.exists
  have hM : 0 ≤ M := (abs_nonneg z₀).trans hz₀
  have hm1 : Measurable (clampM M) := measurable_clampM M
  have hm2 : Measurable fun z => clampM M z ^ 2 := hm1.pow_const 2
  have hC1 : ∀ z, |clampM M z| ≤ M := abs_clampM_le hM
  have hC2 : ∀ z, |clampM M z ^ 2| ≤ M ^ 2 := fun z => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC1 z) 2
  have hL1 : ∀ a b, |clampM M a - clampM M b| ≤ 1 * |a - b| := fun a b => by
    rw [one_mul]; exact abs_clampM_sub_le M a b
  have hL2 : ∀ a b, |clampM M a ^ 2 - clampM M b ^ 2| ≤ (2 * M) * |a - b| := fun a b => by
    rw [sq_sub_sq, abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans (by linarith [hC1 a, hC1 b]))
      (abs_clampM_sub_le M a b) (abs_nonneg _) (by positivity)
  have d1 := abs_mixtureScoreOperator_sub_le_mixGap (η := η) (η₀ := η₀) hv hv₀ hδ hm1 hC1
    zero_le_one hL1 x
  have d2 := abs_mixtureScoreOperator_sub_le_mixGap (η := η) (η₀ := η₀) hv hv₀ hδ hm2 hC2
    (by positivity) hL2 x
  have hc1 : ∀ z, clampM M z ∈ Icc (-M) M := fun z => abs_le.1 (hC1 z)
  have hc2 : ∀ z, clampM M z ^ 2 ∈ Icc 0 (M ^ 2) := fun z => ⟨sq_nonneg _, (abs_le.1 (hC2 z)).2⟩
  have hg1 := mixtureScoreOperator_mem_Icc_of_pos (fun z => gaussianPDFReal_nonneg z v x)
    (integrable_gaussianPDFReal_left' (η := η) v x) (mixtureDensity_gaussianPDFReal_pos hv x)
    hm1.aestronglyMeasurable hc1
  have hg2 := mixtureScoreOperator_mem_Icc_of_pos (fun z => gaussianPDFReal_nonneg z v x)
    (integrable_gaussianPDFReal_left' (η := η) v x) (mixtureDensity_gaussianPDFReal_pos hv x)
    hm2.aestronglyMeasurable hc2
  rw [gaussianScaleScore_eq hv hη, gaussianScaleScore_eq hv₀ hη₀, scaleScore_eq_ab,
    scaleScore_eq_ab]
  set g₁ := mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η (clampM M) x
  set g₂ := mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η (fun z => clampM M z ^ 2) x
  set g₁' := mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ (clampM M) x
  set g₂' := mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀
    (fun z => clampM M z ^ 2) x
  set a := 1 / (v * √(v : ℝ))
  set a₀ := 1 / (v₀ * √(v₀ : ℝ))
  set b := 1 / √(v : ℝ)
  set b₀ := 1 / √(v₀ : ℝ)
  set G := mixGap v₀ v η₀ δ x
  have ha₀ : 0 ≤ a₀ := by positivity
  have hS : |x ^ 2 - 2 * x * g₁ + g₂| ≤ (|x| + M) ^ 2 := by
    have hxg : |2 * x * g₁| ≤ 2 * |x| * M := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_le.2 hg1) (by positivity)
    rw [abs_le]; constructor <;>
      nlinarith [abs_le.1 hxg, hg2.1, hg2.2, sq_abs x, abs_nonneg x]
  have hSS : |(x ^ 2 - 2 * x * g₁ + g₂) - (x ^ 2 - 2 * x * g₁' + g₂')| ≤
      (2 * |x| * (2 * M + 1) + (2 * M ^ 2 + 2 * M)) * G := by
    rw [show (x ^ 2 - 2 * x * g₁ + g₂) - (x ^ 2 - 2 * x * g₁' + g₂') =
      -(2 * x) * (g₁ - g₁') + (g₂ - g₂') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left d1 (by positivity : (0 : ℝ) ≤ 2 * |x|)
    nlinarith
  rw [show a * (x ^ 2 - 2 * x * g₁ + g₂) - b - (a₀ * (x ^ 2 - 2 * x * g₁' + g₂') - b₀) =
    (a - a₀) * (x ^ 2 - 2 * x * g₁ + g₂) +
      a₀ * ((x ^ 2 - 2 * x * g₁ + g₂) - (x ^ 2 - 2 * x * g₁' + g₂')) - (b - b₀) by ring]
  have h3 : |(a - a₀) * (x ^ 2 - 2 * x * g₁ + g₂) +
      a₀ * ((x ^ 2 - 2 * x * g₁ + g₂) - (x ^ 2 - 2 * x * g₁' + g₂'))| ≤
      |a - a₀| * |x ^ 2 - 2 * x * g₁ + g₂| +
        a₀ * |(x ^ 2 - 2 * x * g₁ + g₂) - (x ^ 2 - 2 * x * g₁' + g₂')| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha₀]
  have t1 := mul_le_mul_of_nonneg_left hS (abs_nonneg (a - a₀))
  have t2 := mul_le_mul_of_nonneg_left hSS ha₀
  have t3 := abs_sub ((a - a₀) * (x ^ 2 - 2 * x * g₁ + g₂) +
      a₀ * ((x ^ 2 - 2 * x * g₁ + g₂) - (x ^ 2 - 2 * x * g₁' + g₂'))) (b - b₀)
  nlinarith

end L2Bounds

section L2Limit

variable {η₀ : Measure ℝ} [IsProbabilityMeasure η₀]

private theorem continuousAt_coe_nnreal (v₀ : ℝ≥0) : ContinuousAt (fun v : ℝ≥0 => (v : ℝ)) v₀ :=
  NNReal.continuous_coe.continuousAt

private theorem coe_ne_zero_of_ne {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) : (v₀ : ℝ) ≠ 0 := by
  exact_mod_cast hv₀

private theorem continuousAt_gc {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) : ContinuousAt gc v₀ := by
  have hpos : (0 : ℝ) < v₀ := lt_of_le_of_ne v₀.2 (Ne.symm (coe_ne_zero_of_ne hv₀))
  have h1 : ContinuousAt (fun v : ℝ≥0 => √(2 * Real.pi * v)) v₀ :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul (continuousAt_coe_nnreal v₀))
  exact h1.inv₀ (Real.sqrt_ne_zero'.2 (by positivity))

private theorem continuousAt_gaussianPDFReal_var {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (z x : ℝ) :
    ContinuousAt (fun v : ℝ≥0 => gaussianPDFReal z v x) v₀ := by
  have e : (fun v : ℝ≥0 => gaussianPDFReal z v x) =
      fun v => gc v * Real.exp (-(x - z) ^ 2 / (2 * (v : ℝ))) := by
    funext v; rw [gaussianPDFReal_def, gc]
  rw [e]
  exact (continuousAt_gc hv₀).mul (continuousAt_const.div (continuousAt_const.mul
    (continuousAt_coe_nnreal v₀)) (mul_ne_zero two_ne_zero (coe_ne_zero_of_ne hv₀))).rexp

private theorem tendsto_integral_abs_gaussianPDFReal_sub {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (x : ℝ) :
    Tendsto (fun v : ℝ≥0 => ∫ z, |gaussianPDFReal z v x - gaussianPDFReal z v₀ x| ∂η₀) (𝓝 v₀)
      (𝓝 0) := by
  have hev : ∀ᶠ v in 𝓝 v₀, gc v < gc v₀ + 1 :=
    (continuousAt_gc hv₀).tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have := tendsto_integral_filter_of_dominated_convergence (μ := η₀) (l := 𝓝 v₀)
    (F := fun v z => |gaussianPDFReal z v x - gaussianPDFReal z v₀ x|) (f := fun _ => 0)
    (fun _ => 2 * gc v₀ + 1)
    (Eventually.of_forall fun v => Measurable.aestronglyMeasurable
      (continuous_abs.measurable.comp ((measurable_gaussianPDFReal_left' v x).sub
        (measurable_gaussianPDFReal_left' v₀ x))))
    (hev.mono fun v hv => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      have h1 := gaussianPDFReal_le_inv_sqrt' z v x
      have h2 := gaussianPDFReal_le_inv_sqrt' z v₀ x
      change _ ≤ gc v at h1
      change _ ≤ gc v₀ at h2
      linarith)
    (integrable_const _)
    (Eventually.of_forall fun z => by
      have h := ((continuousAt_gaussianPDFReal_var hv₀ z x).tendsto.sub_const
        (gaussianPDFReal z v₀ x)).abs
      simpa only [sub_self, abs_zero] using h)
  simpa only [integral_zero] using this

private theorem tendsto_mixErr {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (x : ℝ) :
    Tendsto (fun p : ℝ≥0 × ℝ => mixErr v₀ p.1 η₀ p.2 x) (𝓝 v₀ ×ˢ 𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun v : ℝ≥0 => gc v * (2 + 1 / (v : ℝ))) v₀ :=
    (continuousAt_gc hv₀).mul (continuousAt_const.add (continuousAt_const.div
      (continuousAt_coe_nnreal v₀) (coe_ne_zero_of_ne hv₀)))
  have h1 : Tendsto (fun p : ℝ≥0 × ℝ => 2 * (gc p.1 * (2 + 1 / (p.1 : ℝ))) * |p.2|)
      (𝓝 v₀ ×ˢ 𝓝 0) (𝓝 (2 * (gc v₀ * (2 + 1 / (v₀ : ℝ))) * |(0 : ℝ)|)) :=
    ((hc.tendsto.comp tendsto_fst).const_mul 2).mul
      ((continuous_abs.tendsto 0).comp tendsto_snd)
  have h2 := (tendsto_integral_abs_gaussianPDFReal_sub (η₀ := η₀) hv₀ x).comp
    (tendsto_fst (f := 𝓝 v₀) (g := 𝓝 (0 : ℝ)))
  have := h1.add h2
  simp only [abs_zero, mul_zero, zero_add] at this
  exact this

private theorem tendsto_mixGap {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (x : ℝ) :
    Tendsto (fun p : ℝ≥0 × ℝ => mixGap v₀ p.1 η₀ p.2 x) (𝓝 v₀ ×ˢ 𝓝 0) (𝓝 0) := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).min (((tendsto_mixErr (η₀ := η₀) hv₀ x).const_mul
    2).div_const (mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x))
  simp only [mul_zero, zero_div] at this
  rw [min_eq_right zero_le_one] at this
  exact this

private theorem measurable_mixGap (v₀ v : ℝ≥0) (hv₀ : v₀ ≠ 0) (δ : ℝ) :
    Measurable (mixGap v₀ v η₀ δ) := by
  have h1 : Measurable fun q : ℝ × ℝ =>
      |gaussianPDFReal q.2 v q.1 - gaussianPDFReal q.2 v₀ q.1| := by
    simp only [gaussianPDFReal_def]; fun_prop
  have h2 : Measurable fun x => mixErr v₀ v η₀ δ x :=
    measurable_const.add (h1.stronglyMeasurable.integral_prod_right' (ν := η₀)).measurable
  exact measurable_const.min ((measurable_const.mul h2).div
    ((isDensityKernel_gaussianPDFReal hv₀).measurable_mixtureDensity (η := η₀)))

/-- The bound of `abs_gaussianScaleScore_sub_le`. -/
private noncomputable def scaleGap (v₀ v : ℝ≥0) (η₀ : Measure ℝ) (M δ x : ℝ) : ℝ :=
  (|x| + M) ^ 2 * |1 / (v * √(v : ℝ)) - 1 / (v₀ * √(v₀ : ℝ))| +
    |1 / √(v : ℝ) - 1 / √(v₀ : ℝ)| +
    1 / (v₀ * √(v₀ : ℝ)) * (2 * |x| * (2 * M + 1) + (2 * M ^ 2 + 2 * M)) * mixGap v₀ v η₀ δ x

private theorem tendsto_scaleGap {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (M x : ℝ) :
    Tendsto (fun p : ℝ≥0 × ℝ => scaleGap v₀ p.1 η₀ M p.2 x) (𝓝 v₀ ×ˢ 𝓝 0) (𝓝 0) := by
  have hpos : (0 : ℝ) < v₀ := lt_of_le_of_ne v₀.2 (Ne.symm (coe_ne_zero_of_ne hv₀))
  have hs : ContinuousAt (fun v : ℝ≥0 => √(v : ℝ)) v₀ :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_coe_nnreal v₀)
  have hsne : √(v₀ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hpos
  have ha : ContinuousAt (fun v : ℝ≥0 => 1 / ((v : ℝ) * √(v : ℝ))) v₀ :=
    continuousAt_const.div ((continuousAt_coe_nnreal v₀).mul hs)
      (mul_ne_zero (coe_ne_zero_of_ne hv₀) hsne)
  have hb : ContinuousAt (fun v : ℝ≥0 => 1 / √(v : ℝ)) v₀ := continuousAt_const.div hs hsne
  have t1 := ((ha.tendsto.sub_const (1 / ((v₀ : ℝ) * √(v₀ : ℝ)))).abs.const_mul
    ((|x| + M) ^ 2)).comp (tendsto_fst (f := 𝓝 v₀) (g := 𝓝 (0 : ℝ)))
  have t2 := ((hb.tendsto.sub_const (1 / √(v₀ : ℝ))).abs).comp
    (tendsto_fst (f := 𝓝 v₀) (g := 𝓝 (0 : ℝ)))
  have t3 := (tendsto_mixGap (η₀ := η₀) hv₀ x).const_mul
    (1 / (v₀ * √(v₀ : ℝ)) * (2 * |x| * (2 * M + 1) + (2 * M ^ 2 + 2 * M)))
  have := (t1.add t2).add t3
  simp only [sub_self, abs_zero, mul_zero, add_zero] at this
  exact this

private theorem measurable_scaleGap (v₀ v : ℝ≥0) (hv₀ : v₀ ≠ 0) (M δ : ℝ) :
    Measurable (scaleGap v₀ v η₀ M δ) := by
  unfold scaleGap
  have := measurable_mixGap (η₀ := η₀) v₀ v hv₀ δ
  fun_prop

/-- The square-integrable majorant of `scaleGap` near `v₀`: `C(2 + |x|)²`. -/
private theorem scaleGap_le {v₀ v : ℝ≥0} (hv₀ : v₀ ≠ 0) {M : ℝ} (hM : 0 ≤ M) (δ x : ℝ)
    (ha : |1 / (v * √(v : ℝ)) - 1 / (v₀ * √(v₀ : ℝ))| ≤ 1)
    (hb : |1 / √(v : ℝ) - 1 / √(v₀ : ℝ)| ≤ 1) :
    scaleGap v₀ v η₀ M δ x ≤
      ((1 + M) ^ 2 + 1 + 1 / (v₀ * √(v₀ : ℝ)) * (2 * M ^ 2 + 6 * M + 2)) * (2 + |x|) ^ 2 := by
  have hg := mixGap_le_one v₀ v η₀ δ x
  have hg0 := mixGap_nonneg v₀ v η₀ hv₀ δ x
  have ha₀ : 0 ≤ 1 / ((v₀ : ℝ) * √(v₀ : ℝ)) := by positivity
  set a₀ := 1 / ((v₀ : ℝ) * √(v₀ : ℝ))
  set t := |x|
  have ht : 0 ≤ t := abs_nonneg x
  have hK : 0 ≤ 2 * t * (2 * M + 1) + (2 * M ^ 2 + 2 * M) := by positivity
  have h1 : (t + M) ^ 2 ≤ (1 + M) ^ 2 * (2 + t) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h2 : 1 ≤ (2 + t) ^ 2 := by nlinarith
  have h3 : 2 * t * (2 * M + 1) + (2 * M ^ 2 + 2 * M) ≤
      (2 * M ^ 2 + 6 * M + 2) * (2 + t) ^ 2 := by
    have h4 : t ≤ (2 + t) ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * M + 2)
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * M ^ 2 + 2 * M)
    nlinarith
  unfold scaleGap
  calc (t + M) ^ 2 * |1 / (v * √(v : ℝ)) - a₀| + |1 / √(v : ℝ) - 1 / √(v₀ : ℝ)| +
        a₀ * (2 * t * (2 * M + 1) + (2 * M ^ 2 + 2 * M)) * mixGap v₀ v η₀ δ x
      ≤ (t + M) ^ 2 * 1 + 1 + a₀ * (2 * t * (2 * M + 1) + (2 * M ^ 2 + 2 * M)) * 1 := by
        gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h3 ha₀]

end L2Limit

section L2Final

private theorem tendsto_abs_scaleConst_sub {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    Tendsto (fun v : ℝ≥0 => |1 / (v * √(v : ℝ)) - 1 / (v₀ * √(v₀ : ℝ))|) (𝓝 v₀) (𝓝 0) ∧
      Tendsto (fun v : ℝ≥0 => |1 / √(v : ℝ) - 1 / √(v₀ : ℝ)|) (𝓝 v₀) (𝓝 0) := by
  have hpos : (0 : ℝ) < v₀ := lt_of_le_of_ne v₀.2 (Ne.symm (coe_ne_zero_of_ne hv₀))
  have hs : ContinuousAt (fun v : ℝ≥0 => √(v : ℝ)) v₀ :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_coe_nnreal v₀)
  have hsne : √(v₀ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hpos
  have ha : ContinuousAt (fun v : ℝ≥0 => 1 / ((v : ℝ) * √(v : ℝ))) v₀ :=
    continuousAt_const.div ((continuousAt_coe_nnreal v₀).mul hs)
      (mul_ne_zero (coe_ne_zero_of_ne hv₀) hsne)
  have hb : ContinuousAt (fun v : ℝ≥0 => 1 / √(v : ℝ)) v₀ := continuousAt_const.div hs hsne
  constructor
  · simpa only [sub_self, abs_zero] using (ha.tendsto.sub_const (1 / ((v₀ : ℝ) * √(v₀ : ℝ)))).abs
  · simpa only [sub_self, abs_zero] using (hb.tendsto.sub_const (1 / √(v₀ : ℝ))).abs

/-- **The `L₂`-continuity condition of (3.3.11)** (Example 3.3.10, p. 424):
`sup_{h ∈ lipUnitClass} P₀(A_{θ,η}h − A₀h)² + P₀(ℓ̇_{θ,η} − ℓ̇₀)² → 0` as `θ → θ₀` and
`η → η₀` in the distance `lipUnitDist` (equivalent to the book's `‖η − η₀‖_H`), in `ε`–`ρ` form,
for the normal location mixture with the true law `P₀ ⊗ η₀`, variance `v₀ = θ₀² ≠ 0` and all
mixing laws concentrated on `[−M, M]`.
Here `A_{θ,η}h(x, y) = B_{θ,η}h(x) + h(y)`, so `A_{θ,η}h − A₀h = B_{θ,η}h − B₀h`.

Proof: for `|h| ≤ C` with Lipschitz constant `L`, `|B_{θ,η}h(x) − B₀h(x)|` is at most
`(2C + L) min(1, 2e/p₀(x))` with `e = c(θ) lipUnitDist η η₀ + ∫ |φ_θ(x − z) − φ_{θ₀}(x − z)| dη₀(z)`
(the test function `z ↦ h(z)φ_θ(x − z)` is bounded and Lipschitz uniformly in `x`), a bound
free of `h` that tends to `0` for each `x`; the `θ`-score is a polynomial in `x` and the mixture
scores of the clamped `z`, `z²`; dominated convergence (Gaussian moments of order `4`) finishes.
The book cites the dominated convergence theorem and pointwise convergence uniformly in `h`. -/
theorem gaussianMixture_l2Continuity (v₀ : ℝ≥0) [hv₀f : Fact (v₀ ≠ 0)] {η₀ : Measure ℝ}
    [IsProbabilityMeasure η₀] {M : ℝ} (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ (v : ℝ≥0) (η : Measure ℝ) [IsProbabilityMeasure η], (∀ᵐ z ∂η, |z| ≤ M) →
      dist v v₀ < ρ → lipUnitDist η η₀ < ρ →
      (∀ h ∈ lipUnitClass, ∫ q, ((mixtureScoreOperator (fun x z => gaussianPDFReal z v x) η h
          (q.1 0) + h q.2) - (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h
          (q.1 0) + h q.2)) ^ 2 ∂((gaussianMixtureLaw v₀ η₀).prod η₀) < ε) ∧
      ∫ q, (gaussianScaleScore v η (q.1 0) - gaussianScaleScore v₀ η₀ (q.1 0)) ^ 2
        ∂((gaussianMixtureLaw v₀ η₀).prod η₀) < ε := by
  have hv₀ : v₀ ≠ 0 := hv₀f.out
  obtain ⟨z₀, hz₀⟩ := hη₀.exists
  have hM : 0 ≤ M := (abs_nonneg z₀).trans hz₀
  set H₀ := (gaussianMixtureLaw v₀ η₀).prod η₀
  have hfst : Measurable fun q : (Fin 1 → ℝ) × ℝ => q.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have hgap1 : ∀ v δ x, |mixGap v₀ v η₀ δ x| ≤ 1 := fun v δ x => by
    have h0 := mixGap_nonneg v₀ v η₀ hv₀ δ x
    rw [abs_of_nonneg h0]
    exact mixGap_le_one v₀ v η₀ δ x
  -- the `A`-part
  have hΦ : Tendsto (fun p : ℝ≥0 × ℝ => ∫ q, mixGap v₀ p.1 η₀ p.2 (q.1 0) ^ 2 ∂H₀)
      (𝓝 v₀ ×ˢ 𝓝 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := H₀) (l := 𝓝 v₀ ×ˢ 𝓝 0)
      (F := fun p q => mixGap v₀ p.1 η₀ p.2 (q.1 0) ^ 2) (f := fun _ => 0) (fun _ => 1)
      (Eventually.of_forall fun p =>
        (((measurable_mixGap v₀ p.1 hv₀ p.2).comp hfst).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun p => Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hgap1 _ _ _))
      (integrable_const 1)
      (Eventually.of_forall fun q => by
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          (tendsto_mixGap (η₀ := η₀) hv₀ (q.1 0)).pow 2)
    simpa only [integral_zero] using this
  -- the `θ`-part
  set Cst := (1 + M) ^ 2 + 1 + 1 / ((v₀ : ℝ) * √(v₀ : ℝ)) * (2 * M ^ 2 + 6 * M + 2)
  have hbar : Integrable (fun q : (Fin 1 → ℝ) × ℝ => (Cst * (2 + |q.1 0|) ^ 2) ^ 2) H₀ := by
    have h4 := ((integrable_gaussianMixtureLaw_two_add_abs_pow v₀ hη₀ 4).comp_fst η₀).const_mul
      (Cst ^ 2)
    refine h4.congr (Eventually.of_forall fun q => ?_)
    simp only
    ring
  have hscale := tendsto_abs_scaleConst_sub hv₀
  have hev1 : ∀ᶠ p : ℝ≥0 × ℝ in 𝓝 v₀ ×ˢ 𝓝 0,
      |1 / (p.1 * √(p.1 : ℝ)) - 1 / (v₀ * √(v₀ : ℝ))| ≤ 1 ∧
        |1 / √(p.1 : ℝ) - 1 / √(v₀ : ℝ)| ≤ 1 :=
    tendsto_fst.eventually ((hscale.1.eventually (ge_mem_nhds zero_lt_one)).and
      (hscale.2.eventually (ge_mem_nhds zero_lt_one)))
  have hsg0 : ∀ v δ x, 0 ≤ scaleGap v₀ v η₀ M δ x := fun v δ x => by
    unfold scaleGap
    have := mixGap_nonneg v₀ v η₀ hv₀ δ x
    positivity
  have hΨ : Tendsto (fun p : ℝ≥0 × ℝ => ∫ q, scaleGap v₀ p.1 η₀ M p.2 (q.1 0) ^ 2 ∂H₀)
      (𝓝 v₀ ×ˢ 𝓝 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := H₀) (l := 𝓝 v₀ ×ˢ 𝓝 0)
      (F := fun p q => scaleGap v₀ p.1 η₀ M p.2 (q.1 0) ^ 2) (f := fun _ => 0)
      (fun q => (Cst * (2 + |q.1 0|) ^ 2) ^ 2)
      (Eventually.of_forall fun p =>
        (((measurable_scaleGap v₀ p.1 hv₀ M p.2).comp hfst).pow_const 2).aestronglyMeasurable)
      (hev1.mono fun p hp => Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (hsg0 _ _ _) (scaleGap_le hv₀ hM p.2 (q.1 0) hp.1 hp.2) 2)
      hbar
      (Eventually.of_forall fun q => by
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          (tendsto_scaleGap (η₀ := η₀) hv₀ M (q.1 0)).pow 2)
    simpa only [integral_zero] using this
  have hne : ∀ᶠ p : ℝ≥0 × ℝ in 𝓝 v₀ ×ˢ 𝓝 0, p.1 ≠ 0 :=
    tendsto_fst.eventually (eventually_ne_nhds hv₀)
  have hP := ((hΦ.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 9 by positivity))).and
    ((hΨ.eventually (gt_mem_nhds hε)).and (hev1.and hne)))
  rw [← nhds_prod_eq] at hP
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨ρ, hρ, fun v η _ hη hv hd => ?_⟩
  set δ := lipUnitDist η η₀
  have hδ0 : 0 ≤ δ := lipUnitDist_nonneg
  obtain ⟨hΦε, hΨε, ⟨ha1, hb1⟩, hv0⟩ := hball (y := (v, δ)) (by
    rw [Prod.dist_eq]
    refine max_lt hv ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]
    exact hd)
  have hδ : ∀ h ∈ lipUnitClass, |∫ z, h z ∂η - ∫ z, h z ∂η₀| ≤ δ := fun h hh =>
    abs_integral_sub_le_lipUnitDist hh
  have hgapi : Integrable (fun q : (Fin 1 → ℝ) × ℝ => mixGap v₀ v η₀ δ (q.1 0) ^ 2) H₀ :=
    (integrable_const (1 : ℝ)).mono'
      (((measurable_mixGap v₀ v hv₀ δ).comp hfst).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hgap1 _ _ _))
  constructor
  · intro h hh
    have hL : ∀ a b, |h a - h b| ≤ 1 * |a - b| := fun a b => by
      rw [one_mul]; exact abs_sub_le_of_mem_lipUnitClass hh a b
    calc _ ≤ ∫ q, 9 * mixGap v₀ v η₀ δ (q.1 0) ^ 2 ∂H₀ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun q => sq_nonneg _)
            (hgapi.const_mul 9) (Eventually.of_forall fun q => ?_)
          have hb := abs_mixtureScoreOperator_sub_le_mixGap (η := η) (η₀ := η₀) hv0 hv₀ hδ
            (measurable_of_mem_lipUnitClass hh) (abs_le_one_of_mem_lipUnitClass hh) zero_le_one
            hL (q.1 0)
          have hg0 := mixGap_nonneg v₀ v η₀ hv₀ δ (q.1 0)
          simp only
          rw [show ∀ a b c : ℝ, (a + c) - (b + c) = a - b from fun a b c => by ring, ← sq_abs]
          calc _ ≤ ((2 * 1 + 1) * mixGap v₀ v η₀ δ (q.1 0)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hb 2
            _ = 9 * mixGap v₀ v η₀ δ (q.1 0) ^ 2 := by ring
      _ = 9 * ∫ q, mixGap v₀ v η₀ δ (q.1 0) ^ 2 ∂H₀ := integral_const_mul _ _
      _ < ε := by linarith
  · calc _ ≤ ∫ q, scaleGap v₀ v η₀ M δ (q.1 0) ^ 2 ∂H₀ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun q => sq_nonneg _)
            ((hbar.mono' (((measurable_scaleGap v₀ v hv₀ M δ).comp hfst).pow_const
              2).aestronglyMeasurable (Eventually.of_forall fun q => by
                rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                exact pow_le_pow_left₀ (hsg0 _ _ _) (scaleGap_le hv₀ hM δ (q.1 0) ha1 hb1) 2)))
            (Eventually.of_forall fun q => ?_)
          simp only
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_gaussianScaleScore_sub_le hv0 hv₀ hη hη₀ hδ (q.1 0)) 2
      _ < ε := hΨε

end L2Final

section Examples

/-- The mixing law `(δ₋₁ + δ₁)/2`. -/
private noncomputable def twoPointMix : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1)

private instance : IsProbabilityMeasure twoPointMix :=
  ⟨by
    simp only [twoPointMix, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

private theorem ae_abs_le_one_twoPointMix : ∀ᵐ z ∂twoPointMix, |z| ≤ 1 := by
  rw [ae_iff]
  have hm : MeasurableSet {z : ℝ | ¬ |z| ≤ 1} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  simp only [twoPointMix, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply' _ hm, smul_eq_mul]
  simp

/-- The truncation `z ↦ min(1, max(0, z))`, a non-constant member of `lipUnitClass`. -/
private theorem clamp01_mem_lipUnitClass :
    (fun z : ℝ => min 1 (max 0 z)) ∈ lipUnitClass := by
  refine ⟨fun z => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  exact (LipschitzWith.const_min (LipschitzWith.id.const_max 0) 1)

/-- **Non-vacuity of `isDonskerL2_gaussianMixtureScoreFullClass`**: the true law of `(X, Y)` is
`P₀ ⊗ η₀` with `η₀ = (δ₋₁ + δ₁)/2` and `P₀ = (N(−1, 1) + N(1, 1))/2`. -/
example : IsDonskerL2 ((gaussianMixtureLaw 1 twoPointMix).prod twoPointMix)
    (gaussianMixtureScoreFullClass 1 1) :=
  isDonskerL2_gaussianMixtureScoreFullClass 1 ae_abs_le_one_twoPointMix one_pos zero_le_one

/-- **Non-vacuity**: a genuine `θ`-score of the two-point mixture lies in the class. -/
example : (fun x : Fin 1 → ℝ => gaussianScaleScore 1 twoPointMix (x 0)) ∈
    gaussianScaleScoreClass 1 1 :=
  ⟨1, by simp, twoPointMix, inferInstance, ae_abs_le_one_twoPointMix, rfl⟩

/-- **Non-vacuity**: a genuine `η`-score `A_{θ,η}h(x, y) = B_{θ,η}h(x) + h(y)` with a
non-constant `h ∈ lipUnitClass` lies in the full class. -/
example : (fun q : (Fin 1 → ℝ) × ℝ =>
    mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) twoPointMix
      (fun z => min 1 (max 0 z)) (q.1 0) + min 1 (max 0 q.2)) ∈
    gaussianMixtureScoreFullClass 1 1 :=
  Or.inr ⟨1, by simp, twoPointMix, inferInstance, ae_abs_le_one_twoPointMix, _,
    clamp01_mem_lipUnitClass, rfl⟩

theorem lipUnitDist_self (η : Measure ℝ) : lipUnitDist η η = 0 := by
  simp [lipUnitDist]

/-- **Non-vacuity of `gaussianMixture_l2Continuity`** at the two-point mixture, instantiated at
the centre `θ = θ₀ = 1`, `η = η₀` (where `lipUnitDist η₀ η₀ = 0 < ρ`) with `ε = 1`. This checks
that the hypotheses of the theorem can be met; it does not exercise a perturbed mixing law. -/
example : ∀ h ∈ lipUnitClass,
    ∫ q, ((mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) twoPointMix h (q.1 0) + h q.2)
      - (mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) twoPointMix h (q.1 0) + h q.2))
        ^ 2 ∂((gaussianMixtureLaw 1 twoPointMix).prod twoPointMix) < 1 := by
  obtain ⟨ρ, hρ, H⟩ := gaussianMixture_l2Continuity 1 ae_abs_le_one_twoPointMix one_pos
  exact (H 1 twoPointMix ae_abs_le_one_twoPointMix (by simpa using hρ)
    (by rw [lipUnitDist_self]; exact hρ)).1

end Examples


end ZEstimator

end EmpiricalProcess
