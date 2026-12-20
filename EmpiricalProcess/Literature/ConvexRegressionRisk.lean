/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegressionChatterjee
import EmpiricalProcess.Probability.GaussianConcentration
import EmpiricalProcess.Literature.BednorzLatala

/-!
# Kur, Gao, Guntuboyina and Sen (2024): risk bounds from the localized Gaussian supremum

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, and its Supplementary Material.
Every LSE rate result of the paper (Theorems 3.1 and 3.3–3.6) is obtained by bounding
`G_f(t, 𝓕) = E sup {⟨ξ, g − f⟩ₙ : g ∈ 𝓕, ℓ_{Pₙ}(f, g) ≤ t}` (displays (36), p. 2804, and (44),
p. 2807) from above and below and feeding the bounds into Chatterjee's theorem (Theorem 4.1,
p. 2802) through (28) and (29) (p. 2803). This file proves that step, in the fixed-design
model `Yᵢ = f₀(xᵢ) + ξᵢ`, `ξᵢ` i.i.d. `N(0, σ²)`, for an arbitrary design `x` and class `F`:
from bounds on `G` it gives explicit, non-asymptotic bounds on the risk
`E ℓ²_{Pₙ}(f̂, f₀)` of any least squares estimator.

## Main results

* `lintegral_exp_mul_linSup_sub_le`, `measure_le_abs_linSup_sub_le`: Borell-type
  concentration (Maurey–Pisier constant) of `sup_{h ∈ S} ⟨h, Z⟩`, `Z ~ N(0, I)`, for an
  arbitrary bounded nonempty `S ⊆ ℝ^κ`, extending the finite-index bound
  `GaussianConcentration.lintegral_exp_mul_vmax_sub_le`.
* `measure_le_abs_localSupReal_sub_le`: `P(|M_ξ(t) − G(t)| ≥ s) ≤ 2 exp(−2ns²/(π²σ²t²))` for the
  localized supremum `M_ξ(t)` (`ConvexRegression.localSupReal`).
* `concaveOn_expectedLocalSup`, `eq_of_isMaxOn_expectedLocalSup_sub`: for convex `F ∋ f₀`,
  `G(·)` and `H(·) = G(·) − (·)²/2` are concave on `[0, ∞)` and `H` has at most one maximizer
  (Theorem 4.1, first assertions).
* `noiseLaw_lt_empNorm_le`: the upper tail `P(ℓ_{Pₙ}(f̂, f₀) > t)` (upper half of (26)).
* `ofReal_sq_mul_le_fixedDesignRisk`: **risk lower bound** from a gap
  `G(t₁) + 2s ≤ G(t₀) − t₀²/2` (lower halves of (26)–(27) via (29)); its corollaries
  `ofReal_le_fixedDesignRisk_of_le_mul` and `ofReal_le_fixedDesignRisk_of_linear` are the
  argument of the proof of Theorem 3.6 (Supplement, Section C.4, pp. 26–27): if `B² ≤ G(B)` and
  `G(t) ≤ A t` on `[0, B]`, then `E ℓ²_{Pₙ}(f̂, f₀) ≥ (B²/(8A))² (1 − 4 e^{−nB²/(32π²σ²)})`.
* `fixedDesignRisk_le_of_forall_le`: **risk upper bound**: if `G(t) ≤ t²/4` for `t ≥ τ`, then
  `E ℓ²_{Pₙ}(f̂, f₀) ≤ τ² + 16π²σ²/n` (upper halves of (26)–(27) via (28)); for convex `F` one
  radius suffices (`fixedDesignRisk_le_of_le`); and `fixedDesignRisk_le_of_le_mul_add` turns the
  `d ≥ 5` shape `G(t) ≤ K(t + L)` of Lemma 4.7, display (45), into
  `E ℓ²_{Pₙ}(f̂, f₀) ≤ (4K + 2√(KL))² + 16π²σ²/n`.
* Non-vacuity in the saturated model (all functions on the design points):
  `isLSE_univ_id`, `mul_le_expectedLocalSup_univ` (`G(t) ≥ tσ√(2/π)`), and two examples: a
  positive risk lower bound for `n = 2000`, `σ = 1`, and a finite risk upper bound.

## Deviations

* **Constants.** Gaussian concentration is used with the Maurey–Pisier constant (exponent
  `2s²/(π²ρ²)` instead of Borell's `s²/(2ρ²)`); the paper's Theorem 4.1 has unspecified
  constants `c, C`, so only the explicit constants here differ.
* **Theorem 4.1 is replaced, not formalized as stated.** The paper bounds the risk by
  `t_f(𝓕)²` up to `Cσ²/n` (display (27)); here the risk is bounded directly from the bounds on
  `G` that the paper feeds into (28)–(29): from below at `t₁ = b/(4A)` via the pathwise (29), and
  from above via the pathwise (28) and the layer-cake formula. The existence of the maximizer
  `t_f(𝓕)` and the two-sided bound (26) around it are not formalized.
* **Generality.** No convexity is needed for the lower bounds (only `f₀ ∈ F`) and only star shape
  for the upper bounds; the design is arbitrary. The least squares selection `est` need not be
  measurable: `fixedDesignRisk` is a lower Lebesgue integral, bounded below on a measurable
  event and above through a measurable minorant with the same integral (and tail events are
  measured by the outer measure). The upper bounds are therefore bounds on the lower integral,
  which for a non-measurable estimator can be smaller than the outer expectation.
* `σ > 0` and `n > 0` are assumed where the bounds divide by them.

## What is not done

The inputs that make these bounds into the paper's rates are not proved and enter only as the
hypotheses on `G`: the bracketing entropy bound for convex functions (Theorem 4.5) and Lemma 4.2,
the entropy bounds (46) and (48) from Theorem 4.11 and Lemmas 4.7–4.8 (upper bounds on `G` via
Dudley's bound), the metric entropy lower bounds (Lemmas 4.6 and 4.10) and Lemmas 4.3 and 4.9 (lower
bounds on `G` via Sudakov minoration), and the piecewise affine approximation `f̃ₖ` of
Lemma 3.2 (Lemma 4.9 is proved by a direct sign-flip argument in place of Sudakov minoration,
Lemma 4.10 by tangent-plane perturbations and a Varshamov–Gilbert packing, and a tangent-plane
form of Lemma 3.2, in `ConvexRegressionLowerBound.lean`). Consequently the concrete
Theorems 3.3–3.6 (fixed design) are derived at most conditionally on (46) or (48), and the
random-design Theorem 3.1 (which also compares `ℓ_P` with `ℓ_{Pₙ}`, Lemma 4.4 and Supplement
Section B) is not addressed beyond the conditional `ConvexRegression.lse_minimax_suboptimal`.
Dudley's entropy bound itself, and its combination with Bronštein's entropy bound into an
unconditional rate for the least squares estimator over `C^B_L(Ω)` (`d ≥ 5`, any design), are
in `Literature/ConvexRegressionChaining.lean`.
-/

namespace EmpiricalProcess.ConvexRegression

open MeasureTheory ProbabilityTheory Set Filter Real
open GaussianApprox GaussianComparison GaussianConcentration
open scoped ENNReal NNReal Topology Matrix

/-! ### Concentration of the supremum of a bounded family of Gaussian linear forms -/

section LinSup

variable {κ : Type*} [Fintype κ]

/-- `sup_{h ∈ S} ∑ₖ hₖ zₖ`, the supremum of the linear forms `z ↦ ⟨h, z⟩` over `h ∈ S`. -/
noncomputable def linSup (S : Set (κ → ℝ)) (z : κ → ℝ) : ℝ :=
  sSup ((fun h => ∑ k, h k * z k) '' S)

/-- Cauchy–Schwarz: `|⟨h, z⟩| ≤ |ρ| ‖z‖` when `‖h‖ ≤ |ρ|` (Euclidean norms). -/
theorem abs_sum_mul_le {ρ : ℝ} {h : κ → ℝ} (hh : ∑ k, h k ^ 2 ≤ ρ ^ 2) (z : κ → ℝ) :
    |∑ k, h k * z k| ≤ |ρ| * √(∑ k, z k ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ h z
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => -h k) z
  simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h2
  have h3 : √(∑ k, h k ^ 2) ≤ |ρ| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hh
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (∑ k, z k ^ 2))
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {S : Set (κ → ℝ)} {ρ : ℝ}

theorem bddAbove_image_sum_mul (hρ : ∀ h ∈ S, ∑ k, h k ^ 2 ≤ ρ ^ 2) (z : κ → ℝ) :
    BddAbove ((fun h => ∑ k, h k * z k) '' S) :=
  ⟨|ρ| * √(∑ k, z k ^ 2), by
    rintro _ ⟨h, hh, rfl⟩
    exact (le_abs_self _).trans (abs_sum_mul_le (hρ h hh) z)⟩

theorem le_linSup (hρ : ∀ h ∈ S, ∑ k, h k ^ 2 ≤ ρ ^ 2) {h : κ → ℝ} (hh : h ∈ S)
    (z : κ → ℝ) : ∑ k, h k * z k ≤ linSup S z :=
  le_csSup (bddAbove_image_sum_mul hρ z) ⟨h, hh, rfl⟩

theorem abs_linSup_le (hS : S.Nonempty) (hρ : ∀ h ∈ S, ∑ k, h k ^ 2 ≤ ρ ^ 2) (z : κ → ℝ) :
    |linSup S z| ≤ |ρ| * √(∑ k, z k ^ 2) := by
  obtain ⟨h₀, hh₀⟩ := hS
  refine abs_le.2 ⟨?_, ?_⟩
  · have := abs_sum_mul_le (hρ h₀ hh₀) z
    have := le_linSup hρ hh₀ z
    linarith [neg_abs_le (∑ k, h₀ k * z k)]
  · exact csSup_le (Set.Nonempty.image _ ⟨h₀, hh₀⟩) fun _ ⟨h, hh, e⟩ =>
      e ▸ (le_abs_self _).trans (abs_sum_mul_le (hρ h hh) z)

/-- The Euclidean norm `(∑ₖ zₖ²)^{1/2}` is integrable under `N(0, I)`. -/
theorem integrable_sqrt_sum_sq : Integrable (fun z : κ → ℝ => √(∑ k, z k ^ 2)) (gaussPi κ) := by
  have h := (integrable_map_equiv (MeasurableEquiv.toLp 2 (κ → ℝ))
    (fun y : EuclideanSpace ℝ κ => ‖y‖)).1 (by
      rw [MeasurableEquiv.coe_toLp, map_pi_eq_stdGaussian]
      exact integrable_norm_stdGaussian)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

/-- The finite maxima `max_{j ≤ N} ⟨u_j, z⟩` along a sequence `u` in `S`. -/
noncomputable def finMaxSeq (u : ℕ → κ → ℝ) (N : ℕ) (z : κ → ℝ) : ℝ :=
  vmax ((Matrix.of fun (j : Fin (N + 1)) k => u j k) *ᵥ z)

theorem finMaxSeq_apply_eq (u : ℕ → κ → ℝ) (N : ℕ) (z : κ → ℝ) (j : Fin (N + 1)) :
    ((Matrix.of fun (j : Fin (N + 1)) k => u j k) *ᵥ z) j = ∑ k, u j k * z k := by
  simp [Matrix.mulVec, dotProduct]

theorem continuous_finMaxSeq (u : ℕ → κ → ℝ) (N : ℕ) : Continuous (finMaxSeq u N) :=
  continuous_vmax.comp (continuous_mulVec _)

theorem finMaxSeq_le_linSup (hρ : ∀ h ∈ S, ∑ k, h k ^ 2 ≤ ρ ^ 2) {u : ℕ → κ → ℝ}
    (hu : ∀ j, u j ∈ S) (N : ℕ) (z : κ → ℝ) : finMaxSeq u N z ≤ linSup S z := by
  unfold finMaxSeq
  exact Finset.sup'_le _ _ fun j _ => by
    rw [finMaxSeq_apply_eq]
    exact le_linSup hρ (hu j) z

theorem le_finMaxSeq (u : ℕ → κ → ℝ) {N : ℕ} {j : ℕ} (hj : j ≤ N) (z : κ → ℝ) :
    ∑ k, u j k * z k ≤ finMaxSeq u N z := by
  have h := le_vmax ((Matrix.of fun (i : Fin (N + 1)) k => u i k) *ᵥ z) ⟨j, by omega⟩
  rwa [finMaxSeq_apply_eq] at h

theorem monotone_finMaxSeq (u : ℕ → κ → ℝ) (z : κ → ℝ) :
    Monotone fun N => finMaxSeq u N z := by
  refine monotone_nat_of_le_succ fun N => ?_
  show vmax _ ≤ _
  refine Finset.sup'_le _ _ fun j _ => ?_
  rw [finMaxSeq_apply_eq]
  exact le_finMaxSeq u (by omega) z

/-- Along a dense sequence of `S`, the finite maxima increase to `sup_{h ∈ S} ⟨h, z⟩`. -/
theorem tendsto_finMaxSeq (hρ : ∀ h ∈ S, ∑ k, h k ^ 2 ≤ ρ ^ 2) {u : ℕ → S}
    (hu : DenseRange u) (z : κ → ℝ) :
    Tendsto (fun N => finMaxSeq (fun j => (u j : κ → ℝ)) N z) atTop (𝓝 (linSup S z)) := by
  set v : ℕ → κ → ℝ := fun j => (u j : κ → ℝ)
  have hv : ∀ j, v j ∈ S := fun j => (u j).2
  have hbdd : BddAbove (range fun N => finMaxSeq v N z) :=
    ⟨linSup S z, by rintro _ ⟨N, rfl⟩; exact finMaxSeq_le_linSup hρ hv N z⟩
  have hlim := tendsto_atTop_ciSup (monotone_finMaxSeq v z) hbdd
  have hS : S.Nonempty := ⟨v 0, hv 0⟩
  convert hlim using 2
  refine le_antisymm (csSup_le (hS.image _) ?_) (ciSup_le fun N => finMaxSeq_le_linSup hρ hv N z)
  rintro _ ⟨h, hh, rfl⟩
  refine hu.induction_on (p := fun s : S => ∑ k, (s : κ → ℝ) k * z k ≤ ⨆ N, finMaxSeq v N z)
    ⟨h, hh⟩ (isClosed_le ?_ continuous_const) fun j => ?_
  · exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_subtypeVal).mul continuous_const
  · exact (le_finMaxSeq v le_rfl z).trans (le_ciSup hbdd j)

theorem measurable_linSup (hS : S.Nonempty) (hρ : ∀ h ∈ S, ∑ k, h k ^ 2 ≤ ρ ^ 2) :
    Measurable (linSup S) := by
  have : Nonempty S := hS.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
  exact measurable_of_tendsto_metrizable (fun N => (continuous_finMaxSeq _ N).measurable)
    (tendsto_pi_nhds.2 fun z => tendsto_finMaxSeq hρ hu z)

theorem integrable_linSup (hS : S.Nonempty) (hρ : ∀ h ∈ S, ∑ k, h k ^ 2 ≤ ρ ^ 2) :
    Integrable (linSup S) (gaussPi κ) := by
  refine (integrable_sqrt_sum_sq.const_mul |ρ|).mono'
    (measurable_linSup hS hρ).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_linSup_le hS hρ z

/-- **Moment generating function of a Gaussian supremum.** Let `S ⊆ ℝ^κ` be nonempty with
`∑ₖ hₖ² ≤ ρ²` for `h ∈ S`, and `Z ~ N(0, I)`. Then `F(Z) = sup_{h ∈ S} ⟨h, Z⟩` satisfies
`E exp(r (F − E F)) ≤ exp(π² r² ρ² / 8)` for every real `r`.

This extends the finite-index bound `GaussianConcentration.lintegral_exp_mul_vmax_sub_le`
(Maurey–Pisier constant) to an arbitrary bounded index set, through the finite maxima along a
dense sequence of `S`, dominated convergence for the means and Fatou's lemma. It is Borell's
inequality (van der Vaart and Wellner (2023), Proposition A.2.1, p. 603) for the Gaussian
process `h ↦ ⟨h, Z⟩` on `S`, with `σ` replaced by `(π/2) σ`. (Proposition A.2.1 concerns
`sup_t |X_t|`; it matches this statement after passing from `S` to `S ∪ (−S)`.) -/
theorem lintegral_exp_mul_linSup_sub_le (hS : S.Nonempty)
    (hρ : ∀ h ∈ S, ∑ k, h k ^ 2 ≤ ρ ^ 2) (r : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (r * (linSup S z - ∫ y, linSup S y ∂gaussPi κ)))
        ∂gaussPi κ
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * ρ ^ 2 / 8)) := by
  have : Nonempty S := hS.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
  set v : ℕ → κ → ℝ := fun j => (u j : κ → ℝ)
  have hv : ∀ j, v j ∈ S := fun j => (u j).2
  set M : ℕ → (κ → ℝ) → ℝ := fun N => finMaxSeq v N
  have hlim : ∀ z, Tendsto (fun N => M N z) atTop (𝓝 (linSup S z)) :=
    fun z => tendsto_finMaxSeq hρ hu z
  -- the means converge
  have hbound : ∀ N z, ‖M N z‖ ≤ |ρ| * √(∑ k, z k ^ 2) := by
    intro N z
    rw [Real.norm_eq_abs]
    refine abs_le.2 ⟨?_, ?_⟩
    · have h1 := le_finMaxSeq v (Nat.zero_le N) z
      have h2 := abs_sum_mul_le (hρ _ (hv 0)) z
      linarith [neg_abs_le (∑ k, v 0 k * z k)]
    · exact (finMaxSeq_le_linSup hρ hv N z).trans ((le_abs_self _).trans (abs_linSup_le hS hρ z))
  have hmean : Tendsto (fun N => ∫ z, M N z ∂gaussPi κ) atTop
      (𝓝 (∫ z, linSup S z ∂gaussPi κ)) :=
    tendsto_integral_of_dominated_convergence (fun z => |ρ| * √(∑ k, z k ^ 2))
      (fun N => (continuous_finMaxSeq v N).aestronglyMeasurable)
      (integrable_sqrt_sum_sq.const_mul |ρ|) (fun N => ae_of_all _ (hbound N))
      (ae_of_all _ hlim)
  -- Fatou
  have hpt : ∀ z, Tendsto
      (fun N => ENNReal.ofReal (Real.exp (r * (M N z - ∫ y, M N y ∂gaussPi κ)))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (r * (linSup S z - ∫ y, linSup S y ∂gaussPi κ))))) :=
    fun z => (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul ((hlim z).sub hmean)))
  have hmeas : ∀ N, Measurable fun z =>
      ENNReal.ofReal (Real.exp (r * (M N z - ∫ y, M N y ∂gaussPi κ))) := fun N =>
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((continuous_const.mul ((continuous_finMaxSeq v N).sub continuous_const)).measurable))
  have hN : ∀ N, ∫⁻ z, ENNReal.ofReal (Real.exp (r * (M N z - ∫ y, M N y ∂gaussPi κ)))
      ∂gaussPi κ ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * ρ ^ 2 / 8)) := fun N =>
    lintegral_exp_mul_vmax_sub_le _ (fun j => by
      simpa [Matrix.of_apply] using hρ _ (hv j)) r
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (r * (linSup S z - ∫ y, linSup S y ∂gaussPi κ)))
        ∂gaussPi κ
      = ∫⁻ z, liminf (fun N => ENNReal.ofReal
          (Real.exp (r * (M N z - ∫ y, M N y ∂gaussPi κ)))) atTop ∂gaussPi κ :=
        lintegral_congr fun z => ((hpt z).liminf_eq).symm
    _ ≤ liminf (fun N => ∫⁻ z, ENNReal.ofReal
          (Real.exp (r * (M N z - ∫ y, M N y ∂gaussPi κ))) ∂gaussPi κ) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * ρ ^ 2 / 8)) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hN)

/-- **Borell-type concentration of a Gaussian supremum** (Maurey–Pisier constant): for `S` as
in `lintegral_exp_mul_linSup_sub_le` and `s ≥ 0`,
`P(|F − E F| ≥ s) ≤ 2 exp(−2 s² / (π² ρ²))`. Van der Vaart and Wellner (2023),
Proposition A.2.1, second inequality (p. 603), for the process `h ↦ ⟨h, Z⟩` on `S`, with
exponent `2s²/(π²ρ²)` in place of the book's `s²/(2ρ²)`. (The book's statement concerns
`sup_t |X_t|`; it matches this one after passing from `S` to `S ∪ (−S)`.) -/
theorem measure_le_abs_linSup_sub_le (hS : S.Nonempty) (hρ : ∀ h ∈ S, ∑ k, h k ^ 2 ≤ ρ ^ 2)
    {s : ℝ} (hs : 0 ≤ s) :
    gaussPi κ {z | s ≤ |linSup S z - ∫ y, linSup S y ∂gaussPi κ|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * s ^ 2 / (π ^ 2 * ρ ^ 2)))) := by
  have hX : AEMeasurable (fun z => linSup S z - ∫ y, linSup S y ∂gaussPi κ) (gaussPi κ) :=
    ((measurable_linSup hS hρ).sub measurable_const).aemeasurable
  have hK : 0 ≤ π ^ 2 * ρ ^ 2 / 8 := by positivity
  have h := measure_le_abs_le_of_lintegral_exp_le hX hK (fun r => by
    have := lintegral_exp_mul_linSup_sub_le hS hρ r
    convert this using 5; ring) hs
  convert h using 4
  ring

end LinSup


/-! ### The Gaussian errors and the expected localized supremum -/

section Noise

variable {𝒳 : Type*} {n : ℕ} {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ : 𝒳 → ℝ} {σ : ℝ}

instance isProbabilityMeasure_noiseLaw (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (noiseLaw n σ) := by
  unfold noiseLaw
  infer_instance

theorem measurable_const_mul_pi (σ : ℝ) :
    Measurable (fun z : Fin n → ℝ => fun i => σ * z i) :=
  (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable

/-- `N(0, σ² I)` is the image of `N(0, I)` under `z ↦ σ z`. -/
theorem noiseLaw_eq_map (n : ℕ) (σ : ℝ) :
    noiseLaw n σ = (gaussPi (Fin n)).map (fun z i => σ * z i) := by
  have hmap : ∀ _i : Fin n, (gaussianReal 0 1).map (fun y => σ * y) =
      gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
    intro _
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [sq_nonneg]
  have : ∀ i : Fin n, SigmaFinite ((gaussianReal 0 1).map (fun y => σ * y)) := fun i => by
    rw [hmap i]
    infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun (_ : Fin n) (y : ℝ) => σ * y) fun _ => (measurable_const_mul σ).aemeasurable
  rw [gaussPi, h, noiseLaw]
  congr 1
  funext i
  exact (hmap i).symm

theorem integral_noiseLaw {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    ∫ ξ, f ξ ∂noiseLaw n σ = ∫ z, f (fun i => σ * z i) ∂gaussPi (Fin n) := by
  rw [noiseLaw_eq_map, integral_map (measurable_const_mul_pi σ).aemeasurable
    hf.aestronglyMeasurable]

/-- The scaled differences `(σ n⁻¹ (g(xᵢ) − f₀(xᵢ)))ᵢ` over `g ∈ F` with
`ℓ_{Pₙ}(g, f₀) ≤ t`. -/
noncomputable def scaledLocalSet (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ) (σ t : ℝ) :
    Set (Fin n → ℝ) :=
  (fun g i => σ * (n : ℝ)⁻¹ * (g (x i) - f₀ (x i))) '' {g | g ∈ F ∧ empNorm x g f₀ ≤ t}

theorem localSupReal_const_mul (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ) (σ t : ℝ)
    (z : Fin n → ℝ) :
    localSupReal F x f₀ (fun i => σ * z i) t = linSup (scaledLocalSet F x f₀ σ t) z := by
  unfold localSupReal localValues linSup scaledLocalSet
  rw [Set.image_image]
  refine congrArg sSup (Set.image_congr fun g _ => ?_)
  simp only [empInner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem scaledLocalSet_nonempty (h₀ : f₀ ∈ F) {t : ℝ} (ht : 0 ≤ t) :
    (scaledLocalSet F x f₀ σ t).Nonempty :=
  ⟨_, f₀, ⟨h₀, by rw [empNorm_self]; exact ht⟩, rfl⟩

theorem sum_sq_le_of_mem_scaledLocalSet {t : ℝ} {h : Fin n → ℝ}
    (hh : h ∈ scaledLocalSet F x f₀ σ t) :
    ∑ i, h i ^ 2 ≤ (σ * t * √((n : ℝ)⁻¹)) ^ 2 := by
  obtain ⟨g, ⟨-, hgt⟩, rfl⟩ := hh
  have hl : empSq x g f₀ ≤ t ^ 2 := by
    rw [← sq_empNorm]
    exact pow_le_pow_left₀ (empNorm_nonneg _ _ _) hgt 2
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  calc ∑ i, (σ * (n : ℝ)⁻¹ * (g (x i) - f₀ (x i))) ^ 2 = σ ^ 2 * (n : ℝ)⁻¹ * empSq x g f₀ := by
        simp only [empSq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ σ ^ 2 * (n : ℝ)⁻¹ * t ^ 2 := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hn]; ring

/-- `G_{f₀}(t, F) = E sup {⟨ξ, g − f₀⟩ₙ : g ∈ F, ℓ_{Pₙ}(g, f₀) ≤ t}` for `ξ ~ N(0, σ² I)`
(displays (36), p. 2804, and (44), p. 2807; in random design, display (32), p. 2803, given the
design). -/
noncomputable def expectedLocalSup (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ) (σ t : ℝ) :
    ℝ :=
  ∫ ξ, localSupReal F x f₀ ξ t ∂noiseLaw n σ

theorem integrable_localSupReal (h₀ : f₀ ∈ F) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ξ => localSupReal F x f₀ ξ t) (noiseLaw n σ) := by
  rw [noiseLaw_eq_map, integrable_map_measure
    (continuous_localSupReal h₀ ht).aestronglyMeasurable
    (measurable_const_mul_pi σ).aemeasurable]
  have e : ((fun ξ => localSupReal F x f₀ ξ t) ∘ fun z i => σ * z i) =
      linSup (scaledLocalSet F x f₀ σ t) :=
    funext fun z => localSupReal_const_mul F x f₀ σ t z
  rw [e]
  exact integrable_linSup (scaledLocalSet_nonempty h₀ ht)
    fun h hh => sum_sq_le_of_mem_scaledLocalSet hh

/-- **Gaussian concentration of the localized supremum** (the concentration step inside
Chatterjee's proof of Theorem 4.1, p. 2802, with the Maurey–Pisier constant): for `f₀ ∈ F`,
`t ≥ 0`, `s ≥ 0`, `P(|M_ξ(t) − G_{f₀}(t, F)| ≥ s) ≤ 2 exp(−2 n s² / (π² σ² t²))`. The process
`g ↦ ⟨ξ, g − f₀⟩ₙ` on `{ℓ_{Pₙ}(g, f₀) ≤ t}` has standard deviations at most `σ t / √n`. -/
theorem measure_le_abs_localSupReal_sub_le (h₀ : f₀ ∈ F) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    noiseLaw n σ {ξ | s ≤ |localSupReal F x f₀ ξ t - expectedLocalSup F x f₀ σ t|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * n * s ^ 2 / (π ^ 2 * σ ^ 2 * t ^ 2)))) := by
  have hM := continuous_localSupReal (F := F) (x := x) (f₀ := f₀) h₀ ht
  have hset : MeasurableSet
      {ξ | s ≤ |localSupReal F x f₀ ξ t - expectedLocalSup F x f₀ σ t|} :=
    measurableSet_le measurable_const (continuous_abs.comp (hM.sub continuous_const)).measurable
  set S := scaledLocalSet F x f₀ σ t
  have hE : expectedLocalSup F x f₀ σ t = ∫ z, linSup S z ∂gaussPi (Fin n) := by
    rw [expectedLocalSup, integral_noiseLaw hM]
    exact integral_congr_ae (ae_of_all _ fun z => localSupReal_const_mul F x f₀ σ t z)
  have hpre : (fun z : Fin n → ℝ => fun i => σ * z i) ⁻¹'
      {ξ | s ≤ |localSupReal F x f₀ ξ t - expectedLocalSup F x f₀ σ t|} =
      {z | s ≤ |linSup S z - ∫ y, linSup S y ∂gaussPi (Fin n)|} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, localSupReal_const_mul, hE, S]
  rw [noiseLaw_eq_map, Measure.map_apply (measurable_const_mul_pi σ) hset, hpre]
  refine (measure_le_abs_linSup_sub_le (scaledLocalSet_nonempty h₀ ht)
    (fun h hh => sum_sq_le_of_mem_scaledLocalSet hh) hs).trans_eq ?_
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  rw [mul_pow, mul_pow, Real.sq_sqrt hn]
  congr 4
  ring_nf
  simp only [inv_inv]
  ring

theorem expectedLocalSup_zero (h₀ : f₀ ∈ F) : expectedLocalSup F x f₀ σ 0 = 0 := by
  simp [expectedLocalSup, localSupReal_zero h₀]

theorem expectedLocalSup_nonneg (h₀ : f₀ ∈ F) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ expectedLocalSup F x f₀ σ t :=
  integral_nonneg fun _ => localSupReal_nonneg h₀ ht

/-- **Concavity of `G` and `H`** (Theorem 4.1, p. 2802: "`H_f(·, 𝓕)` is a concave function on
`[0, ∞)`"): for a convex class `F ∋ f₀`, `t ↦ G_{f₀}(t, F)` is concave on `[0, ∞)`, hence so is
`H_{f₀}(t, F) = G_{f₀}(t, F) − t²/2`. -/
theorem concaveOn_expectedLocalSup (hF : Convex ℝ F) (h₀ : f₀ ∈ F) :
    ConcaveOn ℝ (Ici 0) (expectedLocalSup F x f₀ σ) := by
  refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab => ?_⟩
  rw [mem_Ici] at hs ht
  have hst : 0 ≤ a * s + b * t := by positivity
  simp only [smul_eq_mul, expectedLocalSup]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_localSupReal h₀ hs).const_mul a) ((integrable_localSupReal h₀ ht).const_mul b)]
  refine integral_mono (((integrable_localSupReal h₀ hs).const_mul a).add
    ((integrable_localSupReal h₀ ht).const_mul b)) (integrable_localSupReal h₀ hst) fun ξ => ?_
  have := (concaveOn_localSupReal (x := x) (ξ := ξ) hF h₀).2 (mem_Ici.2 hs) (mem_Ici.2 ht) ha hb
    hab
  simpa only [smul_eq_mul] using this

/-- **Uniqueness of `t_f(𝓕)`** (Theorem 4.1, p. 2802): for a convex class `F ∋ f₀`,
`t ↦ G_{f₀}(t, F) − t²/2` has at most one maximizer on `[0, ∞)`. -/
theorem eq_of_isMaxOn_expectedLocalSup_sub (hF : Convex ℝ F) (h₀ : f₀ ∈ F) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hms : IsMaxOn (fun t => expectedLocalSup F x f₀ σ t - t ^ 2 / 2) (Ici 0) s)
    (hmr : IsMaxOn (fun t => expectedLocalSup F x f₀ σ t - t ^ 2 / 2) (Ici 0) r) : s = r :=
  eq_of_isMaxOn_sub_sq (concaveOn_expectedLocalSup hF h₀) hs hr hms hmr

theorem noiseNorm_const_mul (σ : ℝ) (z : Fin n → ℝ) :
    noiseNorm (fun i => σ * z i) = |σ| * √((n : ℝ)⁻¹) * √(∑ i, z i ^ 2) := by
  have e : (n : ℝ)⁻¹ * ∑ i, (σ * z i) ^ 2 = σ ^ 2 * (n : ℝ)⁻¹ * ∑ i, z i ^ 2 := by
    simp only [mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [noiseNorm, e, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg σ),
    Real.sqrt_sq_eq_abs]

theorem continuous_noiseNorm : Continuous (noiseNorm : (Fin n → ℝ) → ℝ) :=
  Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2))

theorem integrable_noiseNorm : Integrable (noiseNorm : (Fin n → ℝ) → ℝ) (noiseLaw n σ) := by
  rw [noiseLaw_eq_map, integrable_map_measure continuous_noiseNorm.aestronglyMeasurable
    (measurable_const_mul_pi σ).aemeasurable]
  have e : (noiseNorm ∘ fun z : Fin n → ℝ => fun i => σ * z i) =
      fun z => |σ| * √((n : ℝ)⁻¹) * √(∑ i, z i ^ 2) :=
    funext fun z => noiseNorm_const_mul σ z
  rw [e]
  exact integrable_sqrt_sum_sq.const_mul _

/-- The trivial linear bound `G_{f₀}(t, F) ≤ (E ‖ξ‖ₙ) t` (Cauchy–Schwarz). -/
theorem expectedLocalSup_le_mul (h₀ : f₀ ∈ F) {t : ℝ} (ht : 0 ≤ t) :
    expectedLocalSup F x f₀ σ t ≤ (∫ ξ, noiseNorm ξ ∂noiseLaw n σ) * t := by
  rw [expectedLocalSup, ← integral_mul_const]
  exact integral_mono (integrable_localSupReal h₀ ht) (integrable_noiseNorm.mul_const t)
    fun ξ => localSupReal_le_mul h₀ ht

end Noise


/-! ### Tail bounds and risk bounds for the least squares estimator -/

section Risk

variable {𝒳 : Type*} {n : ℕ} {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ : 𝒳 → ℝ} {σ : ℝ}
  {est : (Fin n → ℝ) → 𝒳 → ℝ}

/-- **Upper tail of the least squares loss** (the upper half of (26) in Theorem 4.1, p. 2802,
through (28)): for `F` star-shaped about `f₀`, any least squares selection `est` over `F`,
`t > 0` and `G_{f₀}(t, F) ≤ t²/2`,
`P(ℓ_{Pₙ}(f̂, f₀) > t) ≤ 2 exp(−2n (t²/2 − G_{f₀}(t, F))² / (π² σ² t²))`.
The event need not be measurable (`noiseLaw` is applied as an outer measure). -/
theorem noiseLaw_lt_empNorm_le (hstar : StarConvex ℝ f₀ F) (hlse : ∀ Y, IsLSE F x Y (est Y))
    {t : ℝ} (ht : 0 < t) (hG : expectedLocalSup F x f₀ σ t ≤ t ^ 2 / 2) :
    noiseLaw n σ {ξ | t < empNorm x (est (response x f₀ ξ)) f₀} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * n * (t ^ 2 / 2 - expectedLocalSup F x f₀ σ t) ^ 2 /
        (π ^ 2 * σ ^ 2 * t ^ 2)))) := by
  have h₀ : f₀ ∈ F := by simpa using hstar (hlse 0).1 zero_le_one le_rfl (add_zero (1 : ℝ))
  refine (measure_mono fun ξ hξ => ?_).trans
    (measure_le_abs_localSupReal_sub_le (x := x) h₀ ht.le (by linarith))
  simp only [mem_ofPred_eq] at hξ ⊢
  have hM : t ^ 2 / 2 < localSupReal F x f₀ ξ t := by
    by_contra hle
    push Not at hle
    exact (not_le.2 hξ) (empNorm_le_of_forall_empInner_le hstar (hlse _) ht fun g hg hgt =>
      (le_localSupReal hg hgt).trans hle)
  exact (by linarith : t ^ 2 / 2 - expectedLocalSup F x f₀ σ t ≤
    localSupReal F x f₀ ξ t - expectedLocalSup F x f₀ σ t).trans (le_abs_self _)

/-- **Risk lower bound from the localized supremum** (the lower halves of (26)–(27) in
Theorem 4.1, p. 2802, through (29), in the form used in the proof of Theorem 3.6, Supplement,
Section C.4, pp. 26–27). Let `f₀ ∈ F`, `est` a least squares selection over `F`, `t₀, t₁ ≥ 0`,
`s ≥ 0` and `G(t₁) + 2s ≤ G(t₀) − t₀²/2` with `G = G_{f₀}(·, F)`. Then
`E ℓ²_{Pₙ}(f̂, f₀) ≥ t₁² (1 − 2 e^{−2ns²/(π²σ²t₁²)} − 2 e^{−2ns²/(π²σ²t₀²)})`.

The proof replaces Chatterjee's two-sided bound (27) by the pathwise (29)
(`lt_empNorm_of_localSupReal_lt`) and Gaussian concentration of `M_ξ(t₀)` and `M_ξ(t₁)`; no
convexity of `F` is needed, and the estimator need not be measurable (the lower integral is
bounded from below on a measurable event). -/
theorem ofReal_sq_mul_le_fixedDesignRisk (h₀ : f₀ ∈ F) (hlse : ∀ Y, IsLSE F x Y (est Y))
    {t₀ t₁ s : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (hs : 0 ≤ s)
    (hgap : expectedLocalSup F x f₀ σ t₁ + 2 * s ≤ expectedLocalSup F x f₀ σ t₀ - t₀ ^ 2 / 2) :
    ENNReal.ofReal (t₁ ^ 2) * (1 - ENNReal.ofReal
        (2 * Real.exp (-(2 * n * s ^ 2 / (π ^ 2 * σ ^ 2 * t₁ ^ 2))) +
          2 * Real.exp (-(2 * n * s ^ 2 / (π ^ 2 * σ ^ 2 * t₀ ^ 2)))))
      ≤ fixedDesignRisk x σ est f₀ := by
  set G := expectedLocalSup F x f₀ σ
  set A := {ξ : Fin n → ℝ |
    localSupReal F x f₀ ξ t₁ < localSupReal F x f₀ ξ t₀ - t₀ ^ 2 / 2}
  have hA : MeasurableSet A := measurableSet_lt (continuous_localSupReal h₀ ht₁).measurable
    ((continuous_localSupReal h₀ ht₀).measurable.sub measurable_const)
  have hc : Aᶜ ⊆ {ξ | s ≤ |localSupReal F x f₀ ξ t₁ - G t₁|} ∪
      {ξ | s ≤ |localSupReal F x f₀ ξ t₀ - G t₀|} := by
    intro ξ hξ
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt, mem_union] at hξ ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have := abs_lt.1 h1
    have := abs_lt.1 h2
    linarith
  have hμc : noiseLaw n σ Aᶜ ≤ ENNReal.ofReal
      (2 * Real.exp (-(2 * n * s ^ 2 / (π ^ 2 * σ ^ 2 * t₁ ^ 2))) +
        2 * Real.exp (-(2 * n * s ^ 2 / (π ^ 2 * σ ^ 2 * t₀ ^ 2)))) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_mono hc).trans ((measure_union_le _ _).trans (add_le_add
      (measure_le_abs_localSupReal_sub_le (x := x) h₀ ht₁ hs)
      (measure_le_abs_localSupReal_sub_le (x := x) h₀ ht₀ hs)))
  have hμA : 1 - ENNReal.ofReal
      (2 * Real.exp (-(2 * n * s ^ 2 / (π ^ 2 * σ ^ 2 * t₁ ^ 2))) +
        2 * Real.exp (-(2 * n * s ^ 2 / (π ^ 2 * σ ^ 2 * t₀ ^ 2)))) ≤ noiseLaw n σ A := by
    calc _ ≤ 1 - noiseLaw n σ Aᶜ := tsub_le_tsub_left hμc 1
      _ = noiseLaw n σ A := by
        rw [prob_compl_eq_one_sub hA, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  calc _ ≤ ENNReal.ofReal (t₁ ^ 2) * noiseLaw n σ A := mul_le_mul_of_nonneg_left hμA bot_le
    _ = ∫⁻ ξ, A.indicator (fun _ => ENNReal.ofReal (t₁ ^ 2)) ξ ∂noiseLaw n σ :=
        (lintegral_indicator_const hA _).symm
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (empSq x (est (response x f₀ ξ)) f₀) ∂noiseLaw n σ :=
        lintegral_mono fun ξ => by
          by_cases hξ : ξ ∈ A
          · rw [indicator_of_mem hξ]
            have hlt := lt_empNorm_of_localSupReal_lt h₀ (hlse (response x f₀ ξ)) ht₀ hξ
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_empNorm]
            exact pow_le_pow_left₀ ht₁ hlt.le 2
          · rw [indicator_of_notMem hξ]
            exact bot_le
    _ = fixedDesignRisk x σ est f₀ := rfl

/-- **Risk lower bound from a gap and a linear upper bound** (the argument of the proof of
Theorem 3.6, Supplement, Section C.4, p. 27, with Theorem 4.1 replaced by
`ofReal_sq_mul_le_fixedDesignRisk`). Let `f₀ ∈ F`, `est` a least squares selection over `F`,
`σ > 0`, `n > 0`, `t₀ > 0`, `b > 0` with `b ≤ G(t₀) − t₀²/2` and `G(t) ≤ A t` on `[0, t₀]`,
`G = G_{f₀}(·, F)`. Then
`E ℓ²_{Pₙ}(f̂, f₀) ≥ (b/(4A))² (1 − 4 exp(−n b² / (8 π² σ² t₀²)))`.
(The paper derives `t_f ≥ b/A` up to constants and invokes (27); here the loss itself is
bounded below at `t₁ = b/(4A)`.) -/
theorem ofReal_le_fixedDesignRisk_of_le_mul (h₀ : f₀ ∈ F) (hlse : ∀ Y, IsLSE F x Y (est Y))
    (hσ : 0 < σ) (hn : 0 < n) {A b t₀ : ℝ} (ht₀ : 0 < t₀) (hb : 0 < b)
    (hlow : b ≤ expectedLocalSup F x f₀ σ t₀ - t₀ ^ 2 / 2)
    (hup : ∀ t, 0 ≤ t → t ≤ t₀ → expectedLocalSup F x f₀ σ t ≤ A * t) :
    ENNReal.ofReal ((b / (4 * A)) ^ 2 *
        (1 - 4 * Real.exp (-(n * b ^ 2 / (8 * π ^ 2 * σ ^ 2 * t₀ ^ 2)))))
      ≤ fixedDesignRisk x σ est f₀ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hAt : b ≤ A * t₀ := by
    have := hup t₀ ht₀.le le_rfl
    nlinarith [sq_nonneg t₀]
  have hA : 0 < A := by
    by_contra h
    push Not at h
    nlinarith
  set t₁ := b / (4 * A) with ht₁_def
  have ht₁ : 0 < t₁ := by positivity
  have hAt₁ : A * t₁ = b / 4 := by
    rw [ht₁_def]
    field_simp
  have ht₁₀ : t₁ ≤ t₀ := by
    rw [ht₁_def, div_le_iff₀ (by positivity)]
    nlinarith
  have hGt₁ := hup t₁ ht₁.le ht₁₀
  have h := ofReal_sq_mul_le_fixedDesignRisk (s := b / 4) (σ := σ) (est := est) h₀ hlse ht₀.le
    ht₁.le (by positivity) (by linarith)
  refine le_trans ?_ h
  set e₀ := Real.exp (-(2 * n * (b / 4) ^ 2 / (π ^ 2 * σ ^ 2 * t₀ ^ 2)))
  set e₁ := Real.exp (-(2 * n * (b / 4) ^ 2 / (π ^ 2 * σ ^ 2 * t₁ ^ 2)))
  have he : e₁ ≤ e₀ := Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by gcongr)))
  have he₀ : e₀ = Real.exp (-(n * b ^ 2 / (8 * π ^ 2 * σ ^ 2 * t₀ ^ 2))) := by
    simp only [e₀]
    congr 2
    ring
  rw [← he₀, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  calc ENNReal.ofReal (1 - 4 * e₀) ≤ ENNReal.ofReal (1 - (2 * e₁ + 2 * e₀)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = 1 - ENNReal.ofReal (2 * e₁ + 2 * e₀) := by
        rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

/-- **The lower bound of Theorem 3.6 from linear bounds on `G`** (Supplement, Section C.4,
pp. 26–27, which combines Lemma 4.9's lower bound (50) at one radius with the upper bound
(49)). If `B² ≤ G(B)` for some `B > 0` and `G(t) ≤ A t` on `[0, B]`, with `G = G_{f₀}(·, F)`,
then `E ℓ²_{Pₙ}(f̂, f₀) ≥ (B²/(8A))² (1 − 4 exp(−n B² / (32 π² σ²)))`.

In the paper, for `f₀ = f̃ₖ`, `B = c_d σ (k/n)^{2/d}` and
`A = C_d σ (log n)^{2(d+1)/d} (k/n)^{2/d}`; (50) at `t = B` gives `B² ≤ G(B)`, (49) gives the
linear upper bound, and the conclusion is (25). The inputs (49) and (50) themselves
(bracketing entropy of convex functions, Theorem 4.5 and Lemma 4.8; the metric entropy lower
bound, Lemma 4.10, and Sudakov minoration) are not proved here and enter only through `hlow`
and `hup`; (50) is proved in `ConvexRegressionLowerBound.lean`
(`mul_le_expectedLocalSup_convexClass`). -/
theorem ofReal_le_fixedDesignRisk_of_linear (h₀ : f₀ ∈ F) (hlse : ∀ Y, IsLSE F x Y (est Y))
    (hσ : 0 < σ) (hn : 0 < n) {A B : ℝ} (hB : 0 < B)
    (hlow : B * B ≤ expectedLocalSup F x f₀ σ B)
    (hup : ∀ t, 0 ≤ t → t ≤ B → expectedLocalSup F x f₀ σ t ≤ A * t) :
    ENNReal.ofReal ((B ^ 2 / (8 * A)) ^ 2 *
        (1 - 4 * Real.exp (-(n * B ^ 2 / (32 * π ^ 2 * σ ^ 2)))))
      ≤ fixedDesignRisk x σ est f₀ := by
  have h := ofReal_le_fixedDesignRisk_of_le_mul (b := B ^ 2 / 2) (est := est) h₀ hlse hσ hn hB
    (by positivity) (by nlinarith) hup
  have e1 : B ^ 2 / 2 / (4 * A) = B ^ 2 / (8 * A) := by ring
  have e2 : (n : ℝ) * (B ^ 2 / 2) ^ 2 / (8 * π ^ 2 * σ ^ 2 * B ^ 2) =
      n * B ^ 2 / (32 * π ^ 2 * σ ^ 2) := by
    field_simp
    ring
  rwa [e1, e2] at h

/-- **Risk upper bound from the localized supremum** (Theorem 4.1, upper halves of (26)–(27),
through (28), p. 2803): for `F` star-shaped about `f₀`, any least squares selection `est` over
`F`, `σ > 0`, `n > 0` and `τ ≥ 0` with `G_{f₀}(t, F) ≤ t²/4` for all `t ≥ τ` (`t > 0`),
`E ℓ²_{Pₙ}(f̂, f₀) ≤ τ² + 16 π² σ² / n`.

The paper's (27) reads `E ℓ²_{Pₙ} ≤ 2 t_f² + C σ²/n`; here the threshold `τ` replaces `t_f`.
Only star shape is used, and the estimator need not be measurable: the lower integral is
bounded through a measurable minorant with the same integral. The bound is on the lower
integral, which for a non-measurable estimator can be smaller than the outer expectation. -/
theorem fixedDesignRisk_le_of_forall_le (hstar : StarConvex ℝ f₀ F)
    (hlse : ∀ Y, IsLSE F x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hG : ∀ t, τ ≤ t → 0 < t → expectedLocalSup F x f₀ σ t ≤ t ^ 2 / 4) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal (τ ^ 2 + 16 * π ^ 2 * σ ^ 2 / n) := by
  set μ := noiseLaw n σ
  set q : (Fin n → ℝ) → ℝ := fun ξ => empSq x (est (response x f₀ ξ)) f₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set c : ℝ := n / (8 * π ^ 2 * σ ^ 2) with hc_def
  have hc : 0 < c := by positivity
  -- the tail bound
  have htail : ∀ u, τ ^ 2 < u → μ {ξ | u < q ξ} ≤ ENNReal.ofReal (2 * Real.exp (-c * u)) := by
    intro u hu
    have hu0 : 0 < u := (sq_nonneg τ).trans_lt hu
    set t := √u with ht_def
    have ht : 0 < t := Real.sqrt_pos.2 hu0
    have hτt : τ ≤ t := by
      rw [← Real.sqrt_sq hτ]
      exact Real.sqrt_le_sqrt hu.le
    have hGt := hG t hτt ht
    have htu : t ^ 2 = u := Real.sq_sqrt hu0.le
    have hsub : {ξ | u < q ξ} ⊆ {ξ | t < empNorm x (est (response x f₀ ξ)) f₀} := by
      intro ξ hξ
      simp only [mem_ofPred_eq] at hξ ⊢
      exact Real.sqrt_lt_sqrt hu0.le hξ
    refine (measure_mono hsub).trans ((noiseLaw_lt_empNorm_le hstar hlse ht
      (by nlinarith)).trans (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    rw [neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have hd : t ^ 2 / 4 ≤ t ^ 2 / 2 - expectedLocalSup F x f₀ σ t := by linarith
    have hsq : (t ^ 2 / 4) ^ 2 ≤ (t ^ 2 / 2 - expectedLocalSup F x f₀ σ t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd 2
    have e : c * u * (π ^ 2 * σ ^ 2 * t ^ 2) = n * (t ^ 2) ^ 2 / 8 := by
      rw [← htu, hc_def]
      field_simp
    rw [e]
    nlinarith
  -- a measurable minorant with the same lower integral
  obtain ⟨g, hgm, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq μ
    (fun ξ => ENNReal.ofReal (q ξ))
  have hgfin : ∀ ξ, g ξ ≠ ⊤ := fun ξ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgle ξ)
  set g' : (Fin n → ℝ) → ℝ := fun ξ => (g ξ).toReal
  have hg'q : ∀ ξ, g' ξ ≤ q ξ := fun ξ => by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgle ξ)
    rwa [ENNReal.toReal_ofReal (empSq_nonneg _ _ _)] at this
  have hlayer : ∫⁻ ξ, g ξ ∂μ = ∫⁻ u in Ioi 0, μ {ξ | u < g' ξ} := by
    rw [← lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun ξ => ENNReal.toReal_nonneg)
      hgm.ennreal_toReal.aemeasurable]
    exact lintegral_congr fun ξ => (ENNReal.ofReal_toReal (hgfin ξ)).symm
  set h : ℝ → ℝ≥0∞ := fun u =>
    (Iic (τ ^ 2)).indicator (fun _ => 1) u + ENNReal.ofReal (2 * Real.exp (-c * u))
  have hpt : ∀ u ∈ Ioi (0 : ℝ), μ {ξ | u < g' ξ} ≤ h u := by
    intro u _
    have hsub : {ξ | u < g' ξ} ⊆ {ξ | u < q ξ} := fun ξ hξ => lt_of_lt_of_le hξ (hg'q ξ)
    by_cases huτ : u ≤ τ ^ 2
    · calc μ {ξ | u < g' ξ} ≤ 1 := prob_le_one
        _ = (Iic (τ ^ 2)).indicator (fun _ => (1 : ℝ≥0∞)) u := by
            rw [indicator_of_mem (mem_Iic.2 huτ)]
        _ ≤ h u := le_self_add
    · push Not at huτ
      calc μ {ξ | u < g' ξ} ≤ μ {ξ | u < q ξ} := measure_mono hsub
        _ ≤ ENNReal.ofReal (2 * Real.exp (-c * u)) := htail u huτ
        _ ≤ h u := le_add_self
  have hint : ∫⁻ u in Ioi 0, h u =
      ENNReal.ofReal (τ ^ 2) + ENNReal.ofReal (16 * π ^ 2 * σ ^ 2 / n) := by
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic)]
    congr 1
    · rw [lintegral_indicator_const measurableSet_Iic, one_mul,
        Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero]
    · have hI : IntegrableOn (fun u => 2 * Real.exp (-c * u)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).const_mul 2
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun u => by positivity),
        integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc), hc_def]
      congr 1
      field_simp
      norm_num
  calc fixedDesignRisk x σ est f₀ = ∫⁻ ξ, ENNReal.ofReal (q ξ) ∂μ := rfl
    _ = ∫⁻ ξ, g ξ ∂μ := hgeq
    _ = ∫⁻ u in Ioi 0, μ {ξ | u < g' ξ} := hlayer
    _ ≤ ∫⁻ u in Ioi 0, h u := setLIntegral_mono' measurableSet_Ioi hpt
    _ = _ := hint
    _ = ENNReal.ofReal (τ ^ 2 + 16 * π ^ 2 * σ ^ 2 / n) :=
        (ENNReal.ofReal_add (sq_nonneg _) (by positivity)).symm

/-- **Risk upper bound at one radius for a convex class** ((28) with the concavity of
Theorem 4.1, p. 2803): for a convex class `F ∋ f₀`, if `G_{f₀}(τ, F) ≤ τ²/4` for one `τ > 0`,
then `E ℓ²_{Pₙ}(f̂, f₀) ≤ τ² + 16 π² σ² / n`. -/
theorem fixedDesignRisk_le_of_le (hF : Convex ℝ F) (h₀ : f₀ ∈ F)
    (hlse : ∀ Y, IsLSE F x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    (hG : expectedLocalSup F x f₀ σ τ ≤ τ ^ 2 / 4) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal (τ ^ 2 + 16 * π ^ 2 * σ ^ 2 / n) := by
  refine fixedDesignRisk_le_of_forall_le (hF.starConvex h₀) hlse hσ hn hτ.le fun t hτt ht => ?_
  have hc := mul_le_mul_of_concaveOn_Ici (concaveOn_expectedLocalSup (x := x) (σ := σ) hF h₀)
    (by rw [expectedLocalSup_zero h₀]) hτ.le hτt
  have h1 := mul_le_mul_of_nonneg_left hG ht.le
  have h2 := mul_le_mul_of_nonneg_left hτt (mul_nonneg hτ.le ht.le)
  have : τ * expectedLocalSup F x f₀ σ t ≤ τ * (t ^ 2 / 4) := by nlinarith
  exact le_of_mul_le_mul_left this hτ

/-- **The rate from a bound `G(t) ≤ K (t + L)`** (the shape of Lemma 4.7 for `d ≥ 5`, display
(45), p. 2807, from which the paper derives the `d ≥ 5` case of Theorem 3.3): for `F`
star-shaped about `f₀` and `G_{f₀}(t, F) ≤ K (t + L)` for all `t > 0` (`K, L ≥ 0`),
`E ℓ²_{Pₙ}(f̂, f₀) ≤ (4K + 2√(KL))² + 16 π² σ² / n ≤ 32K² + 8KL + 16 π² σ² / n`. For `d ≥ 5`,
(45) has `K = C_d σ ((log n)^{F/2}/√n)^{4/d}` (with `F` the number of slabs in (14), not the
class, and `L` the `ℓ_{Pₙ}`-distance from `f₀` to the affine functions); then `8KL` is the
`d ≥ 5` rate of (21) and `32K²` the second term of the paper's bound in its proof of
Theorem 3.3 (Supplement, Section C.1). The bound (45) itself (the metric entropy bound (46)
and Dudley's entropy bound) is not proved here. -/
theorem fixedDesignRisk_le_of_le_mul_add (hstar : StarConvex ℝ f₀ F)
    (hlse : ∀ Y, IsLSE F x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {K L : ℝ} (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hG : ∀ t, 0 < t → expectedLocalSup F x f₀ σ t ≤ K * (t + L)) :
    fixedDesignRisk x σ est f₀ ≤
      ENNReal.ofReal ((4 * K + 2 * √(K * L)) ^ 2 + 16 * π ^ 2 * σ ^ 2 / n) := by
  refine fixedDesignRisk_le_of_forall_le hstar hlse hσ hn (by positivity) fun t hτt ht =>
    (hG t ht).trans ?_
  have hr0 : 0 ≤ √(K * L) := Real.sqrt_nonneg _
  have hr : √(K * L) ^ 2 = K * L := Real.sq_sqrt (mul_nonneg hK hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hτt) (by positivity : 0 ≤ t + 2 * √(K * L)),
    mul_nonneg hK hr0]

end Risk


/-! ### Non-vacuity: the saturated model -/

section Examples

/-- In the saturated model (all functions on the design `Fin n`, design `x = id`), `Y` itself is
a least squares estimator. -/
theorem isLSE_univ_id {n : ℕ} (Y : Fin n → ℝ) :
    IsLSE (univ : Set (Fin n → ℝ)) id Y Y :=
  ⟨mem_univ _, fun g _ => by
    simp only [sumSq, id, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _⟩

/-- In the saturated model, `M_ξ(t) ≥ t n⁻¹ ∑ᵢ |ξᵢ|` (take `g(i) = ± t` with the sign of
`ξᵢ`). -/
theorem mul_sum_abs_le_localSupReal_univ {n : ℕ} (hn : 0 < n) (ξ : Fin n → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    t * ((n : ℝ)⁻¹ * ∑ i, |ξ i|) ≤ localSupReal univ id (0 : Fin n → ℝ) ξ t := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set g : Fin n → ℝ := fun i => if 0 ≤ ξ i then t else -t
  have hg2 : ∀ i, (g (id i) - (0 : Fin n → ℝ) (id i)) ^ 2 = t ^ 2 := fun i => by
    simp only [g, id, Pi.zero_apply, sub_zero]
    split_ifs <;> ring
  have hg : empNorm id g 0 = t := by
    rw [empNorm, empSq, Finset.sum_congr rfl fun i _ => hg2 i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn'.ne',
      Real.sqrt_sq ht]
  have hv : empInner id ξ (fun z => g z - (0 : Fin n → ℝ) z) =
      t * ((n : ℝ)⁻¹ * ∑ i, |ξ i|) := by
    simp only [empInner, id, Pi.zero_apply, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]
    split_ifs with h
    · rw [abs_of_nonneg h]
      ring
    · rw [abs_of_neg (not_le.1 h)]
      ring
  rw [← hv]
  exact le_localSupReal (mem_univ _) hg.le

theorem integrable_abs_noiseLaw {n : ℕ} (σ : ℝ) (i : Fin n) :
    Integrable (fun ξ : Fin n → ℝ => |ξ i|) (noiseLaw n σ) := by
  rw [noiseLaw_eq_map, integrable_map_measure
    (continuous_apply i).abs.aestronglyMeasurable
    (measurable_const_mul_pi σ).aemeasurable]
  refine (integrable_sqrt_sum_sq.const_mul |σ|).mono'
    ((continuous_abs.comp (continuous_apply i)).comp
      (continuous_pi fun j => continuous_const.mul (continuous_apply j))).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ?_) (abs_nonneg σ)
  exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- `E|ξᵢ| = σ √(2/π)` for `ξᵢ ~ N(0, σ²)`, `σ ≥ 0`. -/
theorem integral_abs_noiseLaw {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (i : Fin n) :
    ∫ ξ, |ξ i| ∂noiseLaw n σ = σ * √(2 / π) := by
  rw [integral_noiseLaw (continuous_apply i).abs]
  simp only [abs_mul, abs_of_nonneg hσ]
  rw [integral_const_mul]
  congr 1
  have h := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  rw [← BednorzLatala.integral_abs_gaussianReal, ← h.map_eq,
    integral_map h.measurable.aemeasurable continuous_abs.aestronglyMeasurable]

/-- In the saturated model, `G_0(t, ℝⁿ) ≥ t σ √(2/π)`. -/
theorem mul_le_expectedLocalSup_univ {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) {t : ℝ}
    (ht : 0 ≤ t) :
    t * (σ * √(2 / π)) ≤ expectedLocalSup univ id (0 : Fin n → ℝ) σ t := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hint := integrable_abs_noiseLaw (n := n) σ
  have hlow : ∫ ξ, t * ((n : ℝ)⁻¹ * ∑ i, |ξ i|) ∂noiseLaw n σ = t * (σ * √(2 / π)) := by
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    simp only [integral_abs_noiseLaw hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hn'.ne']
  rw [← hlow]
  exact integral_mono (((integrable_finsetSum _ fun i _ => hint i).const_mul _).const_mul _)
    (integrable_localSupReal (mem_univ _) ht) fun ξ => mul_sum_abs_le_localSupReal_univ hn ξ ht

/-- **Non-vacuity of the risk lower bound** (`ofReal_le_fixedDesignRisk_of_linear`): in the
saturated model with `n = 2000` design points and `σ = 1`, the hypotheses hold with
`B = √(2/π)` and `A = E ‖ξ‖ₙ`, and the conclusion is a positive lower bound on the risk. -/
example : 0 < fixedDesignRisk (id : Fin 2000 → Fin 2000) 1 (fun Y => Y) 0 := by
  set B : ℝ := √(2 / π)
  set A : ℝ := ∫ ξ, noiseNorm ξ ∂noiseLaw 2000 1
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hB2 : B ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  have hlow : B * B ≤ expectedLocalSup univ id (0 : Fin 2000 → ℝ) 1 B := by
    have h := mul_le_expectedLocalSup_univ (n := 2000) (by norm_num) zero_le_one hB.le
    rwa [one_mul] at h
  have hup : ∀ t, 0 ≤ t → t ≤ B → expectedLocalSup univ id (0 : Fin 2000 → ℝ) 1 t ≤ A * t :=
    fun t ht _ => expectedLocalSup_le_mul (mem_univ _) ht
  have hA : 0 < A := by
    have := hup B hB.le le_rfl
    nlinarith
  have h := ofReal_le_fixedDesignRisk_of_linear (est := fun Y => Y) (mem_univ _)
    (fun Y => isLSE_univ_id Y) one_pos (by norm_num) hB hlow hup
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos (by positivity) ?_)) h
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have hX : (3 : ℝ) < (2000 : ℕ) * B ^ 2 / (32 * π ^ 2 * 1 ^ 2) := by
    rw [hB2, lt_div_iff₀ (by positivity)]
    have h3 : π ^ 3 < 3.15 ^ 3 := pow_lt_pow_left₀ hπ hπ0.le (by norm_num)
    have e : ((2000 : ℕ) : ℝ) * (2 / π) = 4000 / π := by push_cast; ring
    rw [e, lt_div_iff₀ hπ0]
    nlinarith
  have he : Real.exp (-((2000 : ℕ) * B ^ 2 / (32 * π ^ 2 * 1 ^ 2))) < 1 / 4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp ((2000 : ℕ) * B ^ 2 / (32 * π ^ 2 * 1 ^ 2))]
  linarith

/-- **Non-vacuity of the risk upper bound** (`fixedDesignRisk_le_of_le_mul_add`): in the
saturated model with `σ = 1` and two design points, the hypotheses hold with
`K = E ‖ξ‖ₙ` and `L = 0`, and the conclusion is a finite bound on the risk. -/
example : fixedDesignRisk (id : Fin 2 → Fin 2) 1 (fun Y => Y) 0 < ⊤ := by
  set K : ℝ := ∫ ξ, noiseNorm ξ ∂noiseLaw 2 1
  have hK : 0 ≤ K := integral_nonneg fun ξ => noiseNorm_nonneg ξ
  have h := fixedDesignRisk_le_of_le_mul_add (est := fun Y => Y) (L := 0)
    (convex_univ.starConvex (mem_univ (0 : Fin 2 → ℝ))) (fun Y => isLSE_univ_id Y) one_pos
    (by norm_num) hK le_rfl fun t ht => by
      rw [add_zero]
      exact expectedLocalSup_le_mul (mem_univ _) ht.le
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

end Examples

end EmpiricalProcess.ConvexRegression
