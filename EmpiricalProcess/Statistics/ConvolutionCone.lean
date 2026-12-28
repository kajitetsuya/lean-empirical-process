/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionGeneral

/-!
# The convolution theorem for experiments indexed by a convex cone (Problem 3.12.1)

van der Vaart and Wellner (2023), §3.12, Problems and Complements 1 (p. 568): the convolution
theorem (Theorem 3.12.2, p. 561) remains valid if the index set of the experiments is not a
linear space but contains a convex cone with the same closed linear span.

## Set-up

`H` is a real inner product space and the experiments `Pₙ,ₕ` are indexed by a set `S ⊆ H`
with `0 ∈ S`; the measures `Pₙ,ₕ` for `h ∉ S` play no role. Asymptotic normality, regularity of
the parameters and regularity of the estimators are required only on `S`
(`AsymptoticallyNormalOn`, `RegularParameterOn`, `RegularEstimatorOn`; for `S = H` they are the
definitions of `EmpiricalProcess.Statistics.Convolution`). The derivative `κ̇ : H → B` is
continuous linear on `H`. The ambient `H` is any real inner product space containing `S` in
which `S` contains a set `C` with dense linear span; completeness is not required (the linear
span of `S` itself is allowed). In the book the adjoint `κ̇*` maps into the completion of the
linear span of the index set; here `‖κ̇*b‖` is written as the operator norm of `b ∘ κ̇` on `H`,
which is the same number by density of `span C`.

## Main results

* `convolutionConclusion_of_convexCone` (**Problem 3.12.1, convolution theorem**): if `S`
  contains a convex cone `C` with `span C` dense in `H`, the limit law `L` of `rₙ(Tₙ − κₙ(0))`
  is the law of `G + W` for independent tight Borel `G`, `W` with `b(G) ~ N(0, ‖b ∘ κ̇‖²)` and
  `G` concentrated on the closure of `κ̇(H)` (`ConvolutionConclusion κ̇ L`). Here `B` is any
  real normed space with its Borel σ-field and the estimators need not be measurable.
* `convolutionConclusion_of_regularEstimatorOn`: the same under the weaker hypothesis that every
  finite family `h₁, …, hₘ ∈ C` has a nonempty open set of coefficients `a ∈ ℝᵐ` with
  `∑ⱼ aⱼhⱼ ∈ S`. Besides convex cones (`coeffOpen_of_convexCone`, the positive orthant) this
  covers index sets that are neighbourhoods of `0` (`coeffOpen_of_mem_nhds`, with `C = H`).
* `convolutionConclusion_of_measurable_on`,
  `convolutionConclusion_of_asymptoticallyNormalOn_of_measurable`: the separable Banach,
  measurable case, from which the general case is derived.
* Ingredients: `tilt_of_weakConv_on` (the tilted identity (3.12.3) for directions in `S`, by Le
  Cam's third lemma), `tilt_of_tilt_on_isOpen` (analytic continuation of the tilted identity
  from an open set of coefficients to all of `ℝᵐ`), `exists_conv_gaussian_of_isOpen_coeff`
  (the finite stage `L = W_F ∗ γ_F` over the span `F` of finitely many directions),
  `tendsto_norm_comp_span_finset`, `AsymptoticallyNormalOn.contiguous`.
* Non-vacuity: the half Gaussian shift (`N(h, 1)` for `h ≥ 0`, an unrelated law for `h < 0`)
  indexed by the cone `[0, ∞)` with the estimator `Tₙ(x) = x`, which is regular on the cone
  but not on `ℝ` (`not_regularEstimator_halfGaussianShift`).

## Route

The book's hint refers to van der Vaart (1988). The argument here is the library's own. For
directions `h₁, …, hₘ ∈ C` the tilted identity of part (a) of the proof of Theorem 3.12.2 holds
for every `a` in the positive orthant, since `∑ⱼ aⱼhⱼ ∈ C` there. Both sides are entire along
every complex line in `a` (the joint limit of the log-likelihoods is Gaussian, so it has
exponential moments of all orders), hence the identity holds for all `a ∈ ℝᵐ`. Written in an
orthonormal basis `eᵢ = ∑ⱼ Aᵢⱼhⱼ` of the span, it is the identity used in the linear case, which
gives the finite stage. The stages are indexed by the finite subsets of `C`, directed by
inclusion; their Gaussian factors have variances `‖(b ∘ κ̇)|_{span s}‖² → ‖b ∘ κ̇‖²` by density
of `span C`, and the limit is taken as in part (b) of the book's proof. The nonseparable,
non-measurable case follows the route of `convolutionConclusion_of_regularEstimator` (weighted
`ℓ²` coordinates and Borel left inverses), with this file's separable theorem in place of the
linear one.

## Minimax half

The minimax half of Problem 3.12.1 (Theorem 3.12.5 for experiments indexed by a convex cone) is
`lintegral_le_iSup_liminf_of_convexCone` in `EmpiricalProcess.Statistics.LocalMinimaxCone`,
with Gaussian priors centered deep inside the cone.
-/

universe u

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped ENNReal NNReal

section Continuation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}

/-- **Analytic continuation of the tilted identity from an open set of directions.** Let
`Z : Ω → B` and `Δ : Ω → ℝᵏ` be measurable with `exp(∑ⱼ aⱼΔⱼ)` integrable for every `a`, and let
`h₁, …, hₖ ∈ H`, `K₁, …, Kₖ ∈ B` and a law `L`. If for every `a` in a nonempty open set `U` and
every `b ∈ B*`
`E exp(i b(Z)) exp(∑ⱼ aⱼΔⱼ − ½‖∑ⱼ aⱼhⱼ‖²) = φ_L(b) exp(i b(∑ⱼ aⱼKⱼ))`,
then the same holds for every `a ∈ ℝᵏ`. Along the line `a₀ + s(a − a₀)` both sides are entire
in `s` (`analyticOnNhd_integral_cexp_mul_I_mul_cexp` for the measure with density
`exp(∑ⱼ a₀ⱼΔⱼ)`), and they agree for real `s` near `0`. -/
theorem tilt_of_tilt_on_isOpen [IsFiniteMeasure μ] {Z : Ω → B} {Δ : Ω → Fin k → ℝ}
    (hZ : Measurable Z) (hΔ : Measurable Δ)
    (hint : ∀ a : Fin k → ℝ, Integrable (fun ω => Real.exp (∑ j, a j * Δ ω j)) μ)
    (hs : Fin k → H) (K : Fin k → B) (L : Measure B) {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {a₀ : Fin k → ℝ} (ha₀ : a₀ ∈ U)
    (h : ∀ a ∈ U, ∀ b : StrongDual ℝ B,
      ∫ ω, cexp (b (Z ω) * I) *
          cexp ((∑ j, a j * Δ ω j - ‖∑ j, a j • hs j‖ ^ 2 / 2 : ℝ)) ∂μ =
        charFunDual L b * cexp (b (∑ j, a j • K j) * I))
    (a : Fin k → ℝ) (b : StrongDual ℝ B) :
    ∫ ω, cexp (b (Z ω) * I) *
        cexp ((∑ j, a j * Δ ω j - ‖∑ j, a j • hs j‖ ^ 2 / 2 : ℝ)) ∂μ =
      charFunDual L b * cexp (b (∑ j, a j • K j) * I) := by
  set d : Fin k → ℝ := a - a₀ with hd
  set w : Ω → ℝ≥0 := fun ω => Real.toNNReal (Real.exp (∑ j, a₀ j * Δ ω j)) with hw
  have hwc : ∀ ω, (w ω : ℝ) = Real.exp (∑ j, a₀ j * Δ ω j) := fun ω =>
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hΔj : ∀ j, Measurable fun ω => Δ ω j := fun j => (measurable_pi_apply j).comp hΔ
  have hlinm : ∀ c : Fin k → ℝ, Measurable fun ω => ∑ j, c j * Δ ω j := fun c =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul (hΔj j)
  have hwm : Measurable w := (Real.measurable_exp.comp (hlinm a₀)).real_toNNReal
  set ρ : Measure Ω := μ.withDensity fun ω => (w ω : ℝ≥0∞) with hρ
  have hρfin : IsFiniteMeasure ρ := by
    refine isFiniteMeasure_withDensity ?_
    have := (hint a₀).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at this
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) this)
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    rfl
  set X : Ω → ℝ := fun ω => b (Z ω) with hX
  set V : Ω → ℝ := fun ω => ∑ j, d j * Δ ω j with hV
  have hXm : Measurable X := b.continuous.measurable.comp hZ
  have hVm : Measurable V := hlinm d
  have hsplit : ∀ (s : ℝ) ω, ∑ j, (a₀ j + s * d j) * Δ ω j =
      ∑ j, a₀ j * Δ ω j + s * V ω := by
    intro s ω
    simp only [hV, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hintρ : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * V ω)) ρ := by
    intro t
    rw [hρ, integrable_withDensity_iff_integrable_smul hwm]
    refine (hint (fun j => a₀ j + t * d j)).congr (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [NNReal.smul_def, hwc, smul_eq_mul, hsplit t ω, Real.exp_add]
  set u : H := ∑ j, a₀ j • hs j with hu
  set v : H := ∑ j, d j • hs j with hv
  have hvec : ∀ s : ℝ, ∑ j, (a₀ j + s * d j) • hs j = u + s • v := by
    intro s
    simp only [hu, hv, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, add_smul]
  have hnorm : ∀ s : ℝ, ‖u + s • v‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * s * inner ℝ u v + s ^ 2 * ‖v‖ ^ 2 := by
    intro s
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  set β₀ : ℝ := b (∑ j, a₀ j • K j) with hβ₀
  set β₁ : ℝ := b (∑ j, d j • K j) with hβ₁
  have hbK : ∀ s : ℝ, b (∑ j, (a₀ j + s * d j) • K j) = β₀ + s * β₁ := by
    intro s
    simp only [hβ₀, hβ₁, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set φ := charFunDual L b with hφ
  let F : ℂ → ℂ := fun z => ∫ ω, cexp (X ω * I) * cexp (z * V ω) ∂ρ
  let G : ℂ → ℂ := fun z => φ * cexp ((β₀ : ℂ) * I + z * β₁ * I +
    ((‖u‖ ^ 2 : ℝ) + 2 * z * (inner ℝ u v : ℝ) + z ^ 2 * (‖v‖ ^ 2 : ℝ)) / 2)
  have hF : AnalyticOnNhd ℂ F univ := analyticOnNhd_integral_cexp_mul_I_mul_cexp hXm hVm hintρ
  have hG : AnalyticOnNhd ℂ G univ :=
    (Differentiable.differentiableOn (by fun_prop)).analyticOnNhd isOpen_univ
  -- `F(s)` rewritten as an integral against `μ`
  have hFμ : ∀ s : ℝ, F s * cexp ((-(‖u + s • v‖ ^ 2 / 2) : ℝ)) =
      ∫ ω, cexp (b (Z ω) * I) * cexp ((∑ j, (a₀ j + s * d j) * Δ ω j -
        ‖∑ j, (a₀ j + s * d j) • hs j‖ ^ 2 / 2 : ℝ)) ∂μ := by
    intro s
    simp only [F, hρ]
    rw [integral_withDensity_eq_integral_smul hwm, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [NNReal.smul_def, hwc, Complex.real_smul, hvec s, hsplit s ω, Complex.ofReal_exp]
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hGs : ∀ s : ℝ, G s * cexp ((-(‖u + s • v‖ ^ 2 / 2) : ℝ)) =
      φ * cexp (b (∑ j, (a₀ j + s * d j) • K j) * I) := by
    intro s
    simp only [G, hbK s, hnorm s]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hreal : ∀ s : ℝ, (fun j => a₀ j + s * d j) ∈ U → F s = G s := by
    intro s hsU
    have h1 := h _ hsU b
    rw [← hFμ s, ← hGs s] at h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = G z := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hu' : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp h0
        rw [ofReal_zero] at this
        exact this
      · simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]
        positivity
    have hline : Continuous fun s : ℝ => (fun j => a₀ j + s * d j) := by fun_prop
    have hU0 : ∀ᶠ s in 𝓝 (0 : ℝ), (fun j => a₀ j + s * d j) ∈ U := by
      refine hline.continuousAt.preimage_mem_nhds ?_
      simpa using hU.mem_nhds ha₀
    have hev : ∀ᶠ n : ℕ in atTop, F (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) =
        G (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) :=
      (h0.eventually hU0).mono fun n hn => hreal _ hn
    exact hu'.frequently hev.frequently
  have hFG : F = G := hF.eq_of_frequently_eq hG hfreq
  have h1 := hFμ 1
  rw [hFG, hGs 1] at h1
  have ha : ∀ j, a₀ j + 1 * d j = a j := fun j => by simp [hd]
  simp only [ha] at h1
  exact h1.symm

end Continuation

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Asymptotic normality on an index set `S ⊆ H`** (p. 559, with the index set of Problem
3.12.1, p. 568): the experiments `(Pₙ,ₕ : h ∈ S)` are indexed by a subset `S` of a real inner
product space `H` (containing `0`, the base point `Pₙ,₀`), and there are processes `Δₙ,ₕ` with
`dPₙ,ₕ/dPₙ,₀ = exp(Δₙ,ₕ − ½‖h‖²)` `Pₙ,₀`-almost surely on `{dPₙ,ₕ/dPₙ,₀ > 0}`,
`Pₙ,₀(dPₙ,ₕ/dPₙ,₀ = 0) → 0`, and, for every finite family `h₁, …, hₖ ∈ S`, `(Δₙ,ₕⱼ)ⱼ ⇝` a
centered Gaussian law on `ℝᵏ` with covariance `⟨hᵢ, hⱼ⟩` under `Pₙ,₀`. For `S = H` this is
`AsymptoticallyNormal` (`asymptoticallyNormalOn_univ_iff`). The measures `Pₙ,ₕ` for `h ∉ S`
play no role. -/
def AsymptoticallyNormalOn (P : ∀ n, H → Measure (𝒳 n)) (S : Set H) : Prop :=
  ∃ Δ : ∀ n, H → 𝒳 n → ℝ,
    (∀ n, ∀ h ∈ S, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2)) ∧
    (∀ h ∈ S, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
      (𝓝 0)) ∧
    ∀ (k : ℕ) (hs : Fin k → H), (∀ j, hs j ∈ S) → ∃ ν : Measure (Fin k → ℝ),
      IsProbabilityMeasure ν ∧ WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2)

/-- **Regular parameters on an index set `S`** (p. 559): `rₙ(κₙ(h) − κₙ(0)) → κ̇(h)` for
every `h ∈ S`, with `κ̇ : H → B` continuous linear on the ambient space. -/
def RegularParameterOn (S : Set H) (κ : ∀ _ : ℕ, H → B) (κdot : H →L[ℝ] B)
    (r : ℕ → B →ₗ[ℝ] B) : Prop :=
  ∀ h ∈ S, Tendsto (fun n => r n (κ n h - κ n 0)) atTop (𝓝 (κdot h))

/-- **Regular estimators on an index set `S`** (p. 560): `rₙ(Tₙ − κₙ(h)) ⇝ L` under `Pₙ,ₕ` for
every `h ∈ S`, for a fixed tight probability law `L`. -/
def RegularEstimatorOn (S : Set H) (P : ∀ n, H → Measure (𝒳 n)) (κ : ∀ _ : ℕ, H → B)
    (r : ℕ → B →ₗ[ℝ] B) (T : ∀ n, 𝒳 n → B) (L : Measure B) : Prop :=
  IsProbabilityMeasure L ∧ IsTightMeasureSet {L} ∧
    ∀ h ∈ S, WeakConv (fun n => P n h) (fun n x => r n (T n x - κ n h)) atTop L

/-- On the whole space, asymptotic normality on `S = H` is `AsymptoticallyNormal`. -/
theorem asymptoticallyNormalOn_univ_iff {P : ∀ n, H → Measure (𝒳 n)} :
    AsymptoticallyNormalOn P univ ↔ AsymptoticallyNormal P := by
  constructor
  · rintro ⟨Δ, h1, h2, h3⟩
    exact ⟨Δ, fun n h => h1 n h trivial, fun h => h2 h trivial,
      fun k hs => h3 k hs fun _ => trivial⟩
  · rintro ⟨Δ, h1, h2, h3⟩
    exact ⟨Δ, fun n h _ => h1 n h, fun h _ => h2 h, fun k hs _ => h3 k hs⟩

omit [MeasurableSpace B] in
/-- On the whole space, regularity of parameters on `S = H` is `RegularParameter`. -/
theorem regularParameterOn_univ_iff {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B}
    {r : ℕ → B →ₗ[ℝ] B} : RegularParameterOn univ κ κdot r ↔ RegularParameter κ κdot r :=
  ⟨fun h g => h g trivial, fun h g _ => h g⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- On the whole space, regularity of estimators on `S = H` is `RegularEstimator`. -/
theorem regularEstimatorOn_univ_iff {P : ∀ n, H → Measure (𝒳 n)} {κ : ∀ _ : ℕ, H → B}
    {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B} {L : Measure B} :
    RegularEstimatorOn univ P κ r T L ↔ RegularEstimator P κ r T L :=
  ⟨fun h => ⟨h.1, h.2.1, fun g => h.2.2 g trivial⟩, fun h => ⟨h.1, h.2.1, fun g _ => h.2.2 g⟩⟩

/-- Asymptotic normality on `S` passes to subsets of `S`. -/
theorem AsymptoticallyNormalOn.mono {P : ∀ n, H → Measure (𝒳 n)} {S S' : Set H}
    (h : AsymptoticallyNormalOn P S) (hS : S' ⊆ S) : AsymptoticallyNormalOn P S' := by
  obtain ⟨Δ, h1, h2, h3⟩ := h
  exact ⟨Δ, fun n g hg => h1 n g (hS hg), fun g hg => h2 g (hS hg),
    fun k hs hsS => h3 k hs fun j => hS (hsS j)⟩

/-- The processes of an experiment that is asymptotically normal on `S` can be taken
measurable: `Δₙ,ₕ = log dPₙ,ₕ/dPₙ,₀ + ½‖h‖²` on `{dPₙ,ₕ/dPₙ,₀ > 0}` and `0` elsewhere (the
argument of `exists_measurable_of_asymptoticallyNormal`, restricted to `S`). -/
theorem exists_measurable_of_asymptoticallyNormalOn {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} (hAN : AsymptoticallyNormalOn P S) :
    ∃ Δ : ∀ n, H → 𝒳 n → ℝ, (∀ n h, Measurable (Δ n h)) ∧
      (∀ n, ∀ h ∈ S, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
        likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2)) ∧
      (∀ h ∈ S, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
        (𝓝 0)) ∧
      ∀ (k : ℕ) (hs : Fin k → H), (∀ j, hs j ∈ S) → ∃ ν : Measure (Fin k → ℝ),
        IsProbabilityMeasure ν ∧ WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
        ∀ a : Fin k → ℝ,
          ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2) := by
  obtain ⟨Δ, hLR, hLR0, hΔ⟩ := hAN
  let Δ' : ∀ n, H → 𝒳 n → ℝ := fun n h x =>
    if 0 < likelihoodRatio (P n h) (P n 0) x then
      Real.log (likelihoodRatio (P n h) (P n 0) x) + ‖h‖ ^ 2 / 2 else 0
  have hagree : ∀ n h x, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2) →
      Δ' n h x = Δ n h x := by
    intro n h x hpos heq
    simp only [Δ', hpos, ↓reduceIte]
    rw [heq, Real.log_exp]
    ring
  refine ⟨Δ', fun n h => ?_, fun n h _ => Eventually.of_forall fun x hpos => ?_, hLR0,
    fun k hs hsS => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const (measurable_likelihoodRatio _ _))
      ((measurable_likelihoodRatio _ _).log.add_const _) measurable_const
  · simp only [Δ', hpos, ↓reduceIte, add_sub_cancel_right, Real.exp_log hpos]
  obtain ⟨ν, hν, hconv, hlaw⟩ := hΔ k hs hsS
  refine ⟨ν, hν, hconv.of_distTendstoOuterProb fun ε hε => ?_, hlaw⟩
  set A : ∀ n, Fin k → Set (𝒳 n) := fun n j =>
    {x | likelihoodRatio (P n (hs j)) (P n 0) x = 0} with hA
  set N : ∀ n, Fin k → Set (𝒳 n) := fun n j =>
    {x | ¬(0 < likelihoodRatio (P n (hs j)) (P n 0) x →
      likelihoodRatio (P n (hs j)) (P n 0) x = Real.exp (Δ n (hs j) x - ‖hs j‖ ^ 2 / 2))}
    with hN
  have hbound : ∀ n, P n 0 {x | ε < dist (fun j => Δ n (hs j) x) (fun j => Δ' n (hs j) x)} ≤
      ∑ j, P n 0 (A n j) := by
    intro n
    calc _ ≤ P n 0 (⋃ j, (A n j ∪ N n j)) := by
          refine measure_mono fun x hx => ?_
          by_contra hc
          simp only [mem_iUnion, mem_union, not_exists, not_or, hA, hN, mem_ofPred_eq,
            not_not] at hc
          have heq : (fun j => Δ n (hs j) x) = fun j => Δ' n (hs j) x := funext fun j =>
            (hagree n (hs j) x (lt_of_le_of_ne (likelihoodRatio_nonneg _ _ _)
              (Ne.symm (hc j).1)) ((hc j).2 (lt_of_le_of_ne (likelihoodRatio_nonneg _ _ _)
              (Ne.symm (hc j).1)))).symm
          simp only [mem_ofPred_eq, heq, dist_self] at hx
          exact lt_irrefl _ (hε.trans hx)
      _ ≤ ∑ j, P n 0 (A n j ∪ N n j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j, (P n 0 (A n j) + P n 0 (N n j)) :=
          Finset.sum_le_sum fun j _ => measure_union_le _ _
      _ = ∑ j, P n 0 (A n j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show P n 0 (N n j) = 0 from ae_iff.1 (hLR n (hs j) (hsS j)), add_zero]
  have hsum : Tendsto (fun n => ∑ j, P n 0 (A n j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => hLR0 (hs j) (hsS j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    hbound

end Definitions

section Tilt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **The tilted identity (3.12.3) along directions in `S`** (proof of Theorem 3.12.2,
part (a), p. 561, for experiments indexed by `S`). Let the experiments be asymptotically normal
on `S` (in components), the parameters and estimators regular on `S`, and `h₁, …, hₖ ∈ S`
(not necessarily orthonormal). If along a subnet `l ≤ atTop`
`(rₙ(Tₙ − κₙ(0)), Δₙ,h₁, …, Δₙ,hₖ) ⇝ M` under `Pₙ,₀`, then for every `a ∈ ℝᵏ` with
`∑ⱼ aⱼhⱼ ∈ S` and every `b ∈ B*`, with `(Z, Δ) ~ M`,
`E exp(i b(Z)) exp(∑ⱼ aⱼΔⱼ − ½‖∑ⱼ aⱼhⱼ‖²) = φ_L(b) exp(i b(∑ⱼ aⱼκ̇(hⱼ)))`.
The proof is that of `tiltIdentity_of_weakConv` (Le Cam's third lemma), which uses the
experiments only at `0` and at the points `hⱼ` and `∑ⱼ aⱼhⱼ`. -/
theorem tilt_of_weakConv_on {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n, ∀ h ∈ S, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h ∈ S, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0})
      atTop (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), (∀ j, hs j ∈ S) → ∃ ν : Measure (Fin k → ℝ),
      IsProbabilityMeasure ν ∧ WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimatorOn S P κ r T L) {k : ℕ} {hs : Fin k → H} (hsS : ∀ j, hs j ∈ S)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {M : Measure (B × (Fin k → ℝ))}
    [IsProbabilityMeasure M]
    (hM : WeakConv (fun n => P n 0) (fun n x => (r n (T n x - κ n 0), fun j => Δ n (hs j) x))
      l M) {a : Fin k → ℝ} (ha : ∑ j, a j • hs j ∈ S) (b : StrongDual ℝ B) :
    ∫ p, cexp (b p.1 * I) * cexp ((∑ j, a j * p.2 j - ‖∑ j, a j • hs j‖ ^ 2 / 2 : ℝ)) ∂M =
      charFunDual L b * cexp (b (∑ j, a j • κdot (hs j)) * I) := by
  have : IsProbabilityMeasure L := hRE.1
  set h : H := ∑ j, a j • hs j with hh
  -- Step 1: `Δₙ,ₕ − ∑ aⱼΔₙ,hⱼ → 0` in outer probability under `Pₙ,₀`
  have hD : DistTendstoOuterProb (fun n => P n 0)
      (fun n x => Δ n h x - ∑ j, a j * Δ n (hs j) x) (fun _ _ => (0 : ℝ)) atTop := by
    obtain ⟨ν', -, hconv', hlaw'⟩ := hΔ (k + 1) (Fin.cons h hs) (fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using ha
      · simpa using hsS i)
    set a' : Fin (k + 1) → ℝ := Fin.cons 1 (-a) with ha'
    have hg : Continuous fun y : Fin (k + 1) → ℝ => ∑ j, a' j * y j := by fun_prop
    have h1 := hconv'.map hg
    have h0 : ‖∑ j, a' j • (Fin.cons h hs : Fin (k + 1) → H) j‖₊ ^ 2 = 0 := by
      simp [Fin.sum_univ_succ, ha', hh]
    rw [hlaw', h0, gaussianReal_zero_var] at h1
    refine (weakConv_dirac_iff (0 : ℝ)).1 ?_
    convert h1 using 1
    funext n x
    simp [Fin.sum_univ_succ, ha', sub_eq_add_neg]
  -- Step 2: `(Zₙ, exp(Δₙ,ₕ − ½‖h‖²)) ⇝ M ∘ g₁⁻¹` under `Pₙ,₀`, by Slutsky's lemma
  set g₁ : B × (Fin k → ℝ) → B × ℝ := fun p => (p.1, Real.exp (∑ j, a j * p.2 j - ‖h‖ ^ 2 / 2))
    with hg₁def
  have hg₁ : Continuous g₁ := by fun_prop
  have h2 : WeakConv (fun n => P n 0)
      (fun n x => (r n (T n x - κ n 0), Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))) l (M.map g₁) := by
    have := weakConv_map_prod_const hM (fun ε hε => (hD ε hε).mono_left hl)
      (h := fun p : (B × (Fin k → ℝ)) × ℝ =>
        (p.1.1, Real.exp (∑ j, a j * p.1.2 j + p.2 - ‖h‖ ^ 2 / 2))) (by fun_prop)
    convert this using 1
    · funext n x
      simp
    · simp [hg₁def]
  -- Step 3: the same with the likelihood ratio, which differs on a set of vanishing probability
  have h3 : WeakConv (fun n => P n 0)
      (fun n x => (r n (T n x - κ n 0), likelihoodRatio (P n h) (P n 0) x)) l (M.map g₁) := by
    refine h2.of_distTendstoOuterProb fun ε hε => ?_
    have hbound : ∀ n, P n 0 {x | ε < dist (r n (T n x - κ n 0), Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
        (r n (T n x - κ n 0), likelihoodRatio (P n h) (P n 0) x)} ≤
        P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0} := by
      intro n
      have hae := hLR n h ha
      rw [ae_iff] at hae
      calc _ ≤ P n 0 ({x | likelihoodRatio (P n h) (P n 0) x = 0} ∪
            {x | ¬(0 < likelihoodRatio (P n h) (P n 0) x →
              likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))}) := by
            refine measure_mono fun x hx => ?_
            by_contra hc
            simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
            obtain ⟨hne, himp⟩ := hc
            have hpos : 0 < likelihoodRatio (P n h) (P n 0) x :=
              lt_of_le_of_ne (likelihoodRatio_nonneg _ _ _) (Ne.symm hne)
            simp only [mem_ofPred_eq, himp hpos, dist_self] at hx
            exact lt_irrefl _ (hε.trans hx)
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [hae, add_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hLR0 h ha).mono_left hl)
      (fun _ => bot_le) hbound
  -- Step 4: contiguity from log-normality (Example 3.11.6)
  obtain ⟨ν, hν, hνconv, hνlaw⟩ := hΔ k hs hsS
  have hsnd : M.map Prod.snd = ν :=
    WeakConv.unique (hM.map continuous_snd) fun f => (hνconv f).mono_left hl
  have hVlaw : (M.map g₁).map Prod.snd =
      (gaussianReal (-((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) (‖h‖₊ ^ 2)).map Real.exp := by
    rw [Measure.map_map measurable_snd hg₁.measurable]
    have : (Prod.snd ∘ g₁) = Real.exp ∘ (fun t => t - ‖h‖ ^ 2 / 2) ∘
        (fun y : Fin k → ℝ => ∑ j, a j * y j) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map Real.measurable_exp (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop)
      measurable_snd, hsnd, hνlaw, gaussianReal_map_sub_const]
    congr 2
    simp only [NNReal.coe_pow, coe_nnNorm, zero_sub]
    ring
  have hcontig : Contiguous (fun n => P n h) (fun n => P n 0) l := by
    have h3' : WeakConv (fun n => P n 0) (fun n => likelihoodRatio (P n h) (P n 0)) l
        ((M.map g₁).map Prod.snd) := by
      have := h3.map continuous_snd
      simpa only using this
    rw [hVlaw] at h3'
    have := contiguous_of_logNormal h3'
    exact (this.2.2 rfl).2
  -- Step 5: Le Cam's third lemma
  have hLC := hcontig.leCam_third h3
  have := hLC.1
  -- Step 6: regularity of the estimators and the parameters
  have h6 : WeakConv (fun n => P n h) (fun n x => r n (T n x - κ n 0)) l
      (L.map (· + κdot h)) := by
    have hreg : WeakConv (fun n => P n h) (fun n x => r n (T n x - κ n h)) l L :=
      fun f => (hRE.2.2 h ha f).mono_left hl
    have := weakConv_add_const (Y := fun n _ => r n (κ n h - κ n 0)) (c := κdot h) hreg
      (fun ε hε => by
        have hev : ∀ᶠ n in l, dist (r n (κ n h - κ n 0)) (κdot h) < ε :=
          ((hRP h ha).mono_left hl).eventually (Metric.ball_mem_nhds _ hε)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        have : {ω : 𝒳 n | ε < dist (r n (κ n h - κ n 0)) (κdot h)} = ∅ := by
          ext ω
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact hn.le
        rw [this, measure_empty])
    convert this using 1
    funext n x
    rw [← map_add, sub_add_sub_cancel]
  -- Step 7: uniqueness of the limit
  have h7 : leCamLaw (M.map g₁) = L.map (· + κdot h) := WeakConv.unique hLC.2 h6
  -- Step 8: test against `exp(i b(·))`
  have h8 := congrArg (fun m => charFunDual m b) h7
  rw [charFunDual_map_add_const, charFunDual_apply, leCamLaw,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_map hg₁.measurable.aemeasurable (by fun_prop)] at h8
  convert h8 using 1
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hg₁def, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
      Complex.ofReal_exp]
    rw [mul_comm]
  · simp [hh, map_sum, map_smul]

end Tilt

section Stage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [CompleteSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **The finite stage for experiments indexed by `S`** (proof of Theorem 3.12.2, part (a) and
the first paragraph of part (b), pp. 561–562, under the hypothesis of Problem 3.12.1). Let
`h₁, …, hₘ ∈ S` and let `U ⊆ ℝᵐ` be a nonempty open set with `∑ⱼ aⱼhⱼ ∈ S` for `a ∈ U` (for a
convex cone `C ⊆ S` and `hⱼ ∈ C`, the positive orthant). Under the hypotheses of
`tilt_of_weakConv_on` (separable Banach `B`, measurable `rₙ(Tₙ − κₙ(0))` and `Δₙ,ₕ`), with `F`
the span of `h₁, …, hₘ`: `L = W_F ∗ γ_F` for laws with `b(γ_F) ~ N(0, ‖(b ∘ κ̇)|_F‖²)` and
`γ_F` concentrated on the closure of `κ̇(H)`.

The tilted identity holds for `a ∈ U` (`tilt_of_weakConv_on`), hence for all `a`
(`tilt_of_tilt_on_isOpen`); rewritten in an orthonormal basis `eᵢ = ∑ⱼ Aᵢⱼhⱼ` of `F` it is the
identity `TiltIdentity` of the linear case, and `eq_conv_of_tiltIdentity` applies. -/
theorem exists_conv_gaussian_of_isOpen_coeff {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} (hS0 : (0 : H) ∈ S)
    {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n, ∀ h ∈ S, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h ∈ S, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0})
      atTop (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), (∀ j, hs j ∈ S) → ∃ ν : Measure (Fin k → ℝ),
      IsProbabilityMeasure ν ∧ WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    (hΔm : ∀ n h, Measurable (Δ n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimatorOn S P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {m : ℕ} (hs : Fin m → H) (hsS : ∀ j, hs j ∈ S) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hUne : U.Nonempty) (hUS : ∀ a ∈ U, ∑ j, a j • hs j ∈ S) :
    ∃ γ W : Measure B, IsProbabilityMeasure γ ∧ IsProbabilityMeasure W ∧ L = W ∗ γ ∧
      (∀ b : StrongDual ℝ B, γ.map b =
        gaussianReal 0 (‖(b.comp κdot).comp (Submodule.span ℝ (range hs)).subtypeL‖₊ ^ 2)) ∧
      γ (closure (range κdot))ᶜ = 0 := by
  have : IsProbabilityMeasure L := hRE.1
  obtain ⟨a₀, ha₀⟩ := hUne
  obtain ⟨ν, hν, hνconv, hνlaw⟩ := hΔ m hs hsS
  obtain ⟨Uf, hUf, M, hM, hMconv⟩ := exists_weakConv_prodMk_ultrafilter hZ
    (fun n => measurable_pi_iff.2 fun j => hΔm n (hs j)) (hRE.2.2 0 hS0) hνconv
  have hsnd : M.map Prod.snd = ν :=
    WeakConv.unique (hMconv.map continuous_snd) fun f => (hνconv f).mono_left hUf
  have hgauss : ∀ a : Fin m → ℝ, M.map (fun p => ∑ j, a j * p.2 j) =
      gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2) := by
    intro a
    have : (fun p : B × (Fin m → ℝ) => ∑ j, a j * p.2 j) =
        (fun y : Fin m → ℝ => ∑ j, a j * y j) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (by fun_prop) measurable_snd, hsnd, hνlaw]
  have hint : ∀ a : Fin m → ℝ, Integrable (fun p : B × (Fin m → ℝ) =>
      Real.exp (∑ j, a j * p.2 j)) M := by
    intro a
    have hm : Measurable fun p : B × (Fin m → ℝ) => ∑ j, a j * p.2 j := by fun_prop
    have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := ‖∑ j, a j • hs j‖₊ ^ 2) 1
    rw [← hgauss a, integrable_map_measure (by fun_prop) hm.aemeasurable] at h1
    simpa [Function.comp_def] using h1
  have htall := tilt_of_tilt_on_isOpen (μ := M) measurable_fst measurable_snd hint hs
    (fun j => κdot (hs j)) L hU ha₀
    (fun a ha b => tilt_of_weakConv_on hLR hLR0 hΔ hRP hRE hsS hUf hMconv (hUS a ha) b)
  -- an orthonormal basis of the span, written in the directions `hⱼ`
  set F : Submodule ℝ H := Submodule.span ℝ (range hs) with hF
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_range hs)
  set e := stdOrthonormalBasis ℝ F with he
  set k := Module.finrank ℝ F with hk
  choose A hA using fun i : Fin k =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (show ((e i : F) : H) ∈ F from (e i).2)
  set es : Fin k → H := fun i => ((e i : F) : H) with hesdef
  have hes : Orthonormal ℝ es := e.orthonormal.comp_linearIsometry F.subtypeₗᵢ
  set Δ' : B × (Fin m → ℝ) → Fin k → ℝ := fun p i => ∑ j, A i j * p.2 j with hΔ'def
  have hΔ'm : Measurable Δ' := measurable_pi_iff.2 fun i => by fun_prop
  set coef : (Fin k → ℝ) → Fin m → ℝ := fun c j => ∑ i, c i * A i j with hcoef
  have hcoefΔ : ∀ (c : Fin k → ℝ) (p : B × (Fin m → ℝ)),
      ∑ j, coef c j * p.2 j = ∑ i, c i * Δ' p i := by
    intro c p
    simp only [hcoef, hΔ'def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcoefh : ∀ c : Fin k → ℝ, ∑ j, coef c j • hs j = ∑ i, c i • es i := by
    intro c
    simp only [hcoef, Finset.sum_smul, hesdef, ← hA, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have hnorm : ∀ c : Fin k → ℝ, ‖∑ j, coef c j • hs j‖ ^ 2 = ∑ i, c i ^ 2 := fun c => by
    rw [hcoefh, norm_sum_smul_sq_of_orthonormal hes]
  have hκ : ∀ c : Fin k → ℝ, ∑ j, coef c j • κdot (hs j) = ∑ i, c i • κdot (es i) := by
    intro c
    have := congrArg κdot (hcoefh c)
    simpa only [map_sum, map_smul] using this
  have hT : TiltIdentity M Prod.fst Δ' (fun i => κdot (es i)) L := by
    intro c b
    have h1 := htall (coef c) b
    simp only [hcoefΔ c, hnorm c, hκ c] at h1
    exact h1
  have hlaw : ∀ c : Fin k → ℝ, M.map (fun p => ∑ i, c i * Δ' p i) =
      gaussianReal 0 ⟨∑ i, c i ^ 2, by positivity⟩ := by
    intro c
    have : (fun p : B × (Fin m → ℝ) => ∑ i, c i * Δ' p i) =
        fun p => ∑ j, coef c j * p.2 j := funext fun p => (hcoefΔ c p).symm
    rw [this, hgauss (coef c)]
    congr 1
    ext
    simp only [NNReal.coe_pow, coe_nnNorm]
    exact hnorm c
  have hm : Measurable fun p : B × (Fin m → ℝ) => ∑ i, Δ' p i • κdot (es i) :=
    (continuous_sum_smul _).measurable.comp hΔ'm
  have hL := eq_conv_of_tiltIdentity measurable_fst hΔ'm hT _
    (charFunDual_map_sum_smul hΔ'm hlaw _)
  refine ⟨_, _, inferInstance, inferInstance, hL, fun b => ?_, ?_⟩
  · rw [Measure.map_map b.continuous.measurable hm]
    have h2 : (b ∘ fun p : B × (Fin m → ℝ) => ∑ i, Δ' p i • κdot (es i)) =
        fun p => ∑ i, b (κdot (es i)) * Δ' p i := by
      funext p
      simp [map_sum, map_smul, mul_comm]
    rw [h2, hlaw]
    congr 1
    ext
    simp only [NNReal.coe_pow, coe_nnNorm]
    rw [e.norm_dual]
    rfl
  · rw [Measure.map_apply hm isClosed_closure.measurableSet.compl]
    refine measure_mono_null (fun p hp => ?_) measure_empty
    have hr : (∑ i, Δ' p i • κdot (es i)) ∈ range κdot :=
      ⟨∑ i, Δ' p i • es i, by simp [map_sum, map_smul]⟩
    exact hp (subset_closure hr)

end Stage

section Cone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive combinations of elements of a convex cone lie in the cone, or vanish (empty
family). -/
theorem sum_smul_mem_convexCone_or_eq_zero (C : ConvexCone ℝ H) :
    ∀ {m : ℕ} (hs : Fin m → H), (∀ j, hs j ∈ C) → ∀ a : Fin m → ℝ, (∀ j, 0 < a j) →
      (∑ j, a j • hs j ∈ C ∨ ∑ j, a j • hs j = 0)
  | 0, _, _, _, _ => Or.inr (by simp)
  | m + 1, hs, hC, a, ha => by
    rw [Fin.sum_univ_succ]
    have h0 : a 0 • hs 0 ∈ C := C.smul_mem (ha 0) (hC 0)
    rcases sum_smul_mem_convexCone_or_eq_zero C (fun j => hs j.succ) (fun j => hC j.succ)
      (fun j => a j.succ) (fun j => ha j.succ) with h | h
    · exact Or.inl (C.add_mem h0 h)
    · left
      rw [h, add_zero]
      exact h0

/-- The norm of a continuous linear functional on `H` is the limit of the norms of its
restrictions to the spans of the finite subsets of a set `C` whose span is dense, directed by
inclusion. -/
theorem tendsto_norm_comp_span_finset (f : StrongDual ℝ H) {C : Set H}
    (hC : Dense (Submodule.span ℝ C : Set H)) :
    Tendsto (fun s : {s : Finset H // (s : Set H) ⊆ C} =>
      ‖f.comp (Submodule.span ℝ (s.1 : Set H)).subtypeL‖) atTop (𝓝 ‖f‖) := by
  classical
  have hle : ∀ F : Submodule ℝ H, ‖f.comp F.subtypeL‖ ≤ ‖f‖ := fun F =>
    (f.comp F.subtypeL).opNorm_le_bound (norm_nonneg _) fun x => by
      simpa using f.le_opNorm (x : H)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun s =>
    (hle _).trans_lt ha⟩
  obtain ⟨x, hx1, hax⟩ := f.exists_lt_apply_of_lt_opNorm ha
  have hopen : IsOpen {y : H | ‖y‖ < 1 ∧ a < ‖f y‖} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_norm.comp f.continuous))
  obtain ⟨y, ⟨hy1, hay⟩, hyC⟩ := hC.inter_open_nonempty _ hopen ⟨x, hx1, hax⟩
  obtain ⟨t, htC, hyt⟩ := Submodule.mem_span_finite_of_mem_span (SetLike.mem_coe.1 hyC)
  filter_upwards [eventually_ge_atTop (⟨t, htC⟩ : {s : Finset H // (s : Set H) ⊆ C})] with s hs
  have hys : y ∈ Submodule.span ℝ (s.1 : Set H) :=
    Submodule.span_mono (Finset.coe_subset.2 hs) hyt
  calc a < ‖f y‖ := hay
    _ = ‖(f.comp (Submodule.span ℝ (s.1 : Set H)).subtypeL) ⟨y, hys⟩‖ := rfl
    _ ≤ ‖f.comp (Submodule.span ℝ (s.1 : Set H)).subtypeL‖ * ‖(⟨y, hys⟩ :
          Submodule.span ℝ (s.1 : Set H))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖f.comp (Submodule.span ℝ (s.1 : Set H)).subtypeL‖ :=
          mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hy1.le

end Cone

section Separable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [CompleteSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **The convolution theorem for experiments indexed by a set `S` (separable, measurable
case)** (Theorem 3.12.2, p. 561, in the setting of Problem 3.12.1, p. 568). Let `S ⊆ H`
contain `0` and a set `C` whose linear span is dense in `H`, such that for every finite family
`h₁, …, hₘ ∈ C` the coefficients `a` with `∑ⱼ aⱼhⱼ ∈ S` contain a nonempty open subset of
`ℝᵐ` (for instance `C` a convex cone, `coeffOpen_of_convexCone`, or `S` a neighbourhood of
`0`). Let `B` be a separable Banach space, the experiments asymptotically normal on `S` (in
components, with measurable `Δₙ,ₕ`), the parameters and estimators regular on `S` and the maps
`rₙ(Tₙ − κₙ(0))` measurable. Then `L` satisfies `ConvolutionConclusion κ̇ L`: `L` is the law of
`G + W` with `G`, `W` independent, tight and Borel, `b(G) ~ N(0, ‖b ∘ κ̇‖²)` and `G`
concentrated on the closure of `κ̇(H)`.

`H` is any real inner product space containing `S` (completeness is not required; the linear
span of `S` is allowed); the density of `span C` is the book's requirement that the cone and the
index set have the same closed linear span. In the book `κ̇*` maps into the completion of that
span; `‖b ∘ κ̇‖` on `H` is the same norm. The finite stages are indexed by the finite subsets
of `C` (`exists_conv_gaussian_of_isOpen_coeff`) and have a limit along this net
(`exists_conv_gaussian_of_tendsto`, `tendsto_norm_comp_span_finset`). -/
theorem convolutionConclusion_of_measurable_on {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} (hS0 : (0 : H) ∈ S) {C : Set H}
    (hCS : C ⊆ S) (hCd : Dense (Submodule.span ℝ C : Set H))
    (hcoef : ∀ (m : ℕ) (hs : Fin m → H), (∀ j, hs j ∈ C) → ∃ U : Set (Fin m → ℝ),
      IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U, ∑ j, a j • hs j ∈ S)
    {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n, ∀ h ∈ S, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h ∈ S, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0})
      atTop (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), (∀ j, hs j ∈ S) → ∃ ν : Measure (Fin k → ℝ),
      IsProbabilityMeasure ν ∧ WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    (hΔm : ∀ n h, Measurable (Δ n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimatorOn S P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) :
    ConvolutionConclusion κdot L := by
  classical
  have : IsProbabilityMeasure L := hRE.1
  let D := {s : Finset H // (s : Set H) ⊆ C}
  have : Nonempty D := ⟨⟨∅, by simp⟩⟩
  have : IsDirected D (· ≤ ·) := ⟨fun a b =>
    ⟨⟨a.1 ∪ b.1, by rw [Finset.coe_union]; exact union_subset a.2 b.2⟩,
      show a.1 ⊆ a.1 ∪ b.1 from Finset.subset_union_left,
      show b.1 ⊆ a.1 ∪ b.1 from Finset.subset_union_right⟩⟩
  have hstage : ∀ s : D, ∃ γ W : Measure B, IsProbabilityMeasure γ ∧ IsProbabilityMeasure W ∧
      L = W ∗ γ ∧ (∀ b : StrongDual ℝ B, γ.map b =
        gaussianReal 0 (‖(b.comp κdot).comp (Submodule.span ℝ (s.1 : Set H)).subtypeL‖₊ ^ 2)) ∧
      γ (closure (range κdot))ᶜ = 0 := fun s => by
    set hs : Fin s.1.card → H := fun j => (s.1.equivFin.symm j : H) with hhs
    have hr : range hs = (s.1 : Set H) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact (s.1.equivFin.symm j).2
      · intro hx
        exact ⟨s.1.equivFin ⟨x, hx⟩, by simp [hhs]⟩
    have hsC : ∀ j, hs j ∈ C := fun j => s.2 (s.1.equivFin.symm j).2
    obtain ⟨U, hU, hUne, hUS⟩ := hcoef _ hs hsC
    have := exists_conv_gaussian_of_isOpen_coeff hS0 hLR hLR0 hΔ hΔm hRP hRE hZ hs
      (fun j => hCS (hsC j)) hU hUne hUS
    rwa [hr] at this
  choose γ W hγp hWp hconv hγ hγC using hstage
  have hv : ∀ b : StrongDual ℝ B, Tendsto (fun s : D =>
      ‖(b.comp κdot).comp (Submodule.span ℝ (s.1 : Set H)).subtypeL‖₊ ^ 2)
      atTop (𝓝 (‖b.comp κdot‖₊ ^ 2)) := fun b => by
    rw [← NNReal.tendsto_coe]
    simpa using (tendsto_norm_comp_span_finset (b.comp κdot) hCd).pow 2
  obtain ⟨γ₀, W₀, hγ₀, hW₀, hL, hG, hC⟩ :=
    exists_conv_gaussian_of_tendsto (l := atTop) hconv hγ hv isClosed_closure hγC
  refine ⟨B × B, inferInstance, γ₀.prod W₀, Prod.fst, Prod.snd, inferInstance,
    ⟨measurable_fst, ?_, fun b => ?_⟩, measurable_snd, ?_, ?_,
    (measurable_fst.add measurable_snd).aemeasurable, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact isTightMeasureSet_singleton
  · rw [show (fun ω : B × B => b ω.1) = b ∘ Prod.fst from rfl,
      ← Measure.map_map b.continuous.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, hG b]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact isTightMeasureSet_singleton
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ,
      measure_univ, one_smul, one_smul]
    exact Measure.map_id
  · rw [hL, Measure.conv_comm]
    rfl
  · have hS : MeasurableSet (closure (range κdot)) := isClosed_closure.measurableSet
    have h1 : ∀ᵐ x ∂γ₀, x ∈ closure (range κdot) := ae_iff.2 hC
    have h2 : (γ₀.prod W₀).map Prod.fst = γ₀ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← h2] at h1
    exact (ae_map_iff measurable_fst.aemeasurable hS).1 h1

/-- The same with `AsymptoticallyNormalOn P S` as hypothesis (the processes are made measurable
by `exists_measurable_of_asymptoticallyNormalOn`). -/
theorem convolutionConclusion_of_asymptoticallyNormalOn_of_measurable
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H}
    (hS0 : (0 : H) ∈ S) {C : Set H} (hCS : C ⊆ S) (hCd : Dense (Submodule.span ℝ C : Set H))
    (hcoef : ∀ (m : ℕ) (hs : Fin m → H), (∀ j, hs j ∈ C) → ∃ U : Set (Fin m → ℝ),
      IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U, ∑ j, a j • hs j ∈ S)
    (hAN : AsymptoticallyNormalOn P S) {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B}
    {r : ℕ → B →ₗ[ℝ] B} (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hRE : RegularEstimatorOn S P κ r T L)
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) :
    ConvolutionConclusion κdot L := by
  obtain ⟨Δ, hΔm, hLR, hLR0, hΔ⟩ := exists_measurable_of_asymptoticallyNormalOn hAN
  exact convolutionConclusion_of_measurable_on hS0 hCS hCd hcoef hLR hLR0 hΔ hΔm hRP hRE hZ

end Separable

section ConeCoeff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a convex cone `C` and `0 ∈ S ⊇ C`, the positive orthant is a nonempty open set of
coefficients `a` with `∑ⱼ aⱼhⱼ ∈ S` for every finite family `hⱼ ∈ C`. -/
theorem coeffOpen_of_convexCone (C : ConvexCone ℝ H) {S : Set H} (hS0 : (0 : H) ∈ S)
    (hCS : (C : Set H) ⊆ S) (m : ℕ) (hs : Fin m → H) (hsC : ∀ j, hs j ∈ (C : Set H)) :
    ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U, ∑ j, a j • hs j ∈ S := by
  refine ⟨Set.pi univ fun _ => Ioi 0, isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi,
    ⟨fun _ => 1, fun _ _ => show (0 : ℝ) < 1 from zero_lt_one⟩, fun a ha => ?_⟩
  rcases sum_smul_mem_convexCone_or_eq_zero C hs hsC a (fun j => ha j trivial) with h | h
  · exact hCS h
  · rw [h]
    exact hS0

/-- If `S` is a neighbourhood of `0`, every finite family of directions has an open set of
coefficients (a neighbourhood of `0 ∈ ℝᵐ`) with `∑ⱼ aⱼhⱼ ∈ S`. -/
theorem coeffOpen_of_mem_nhds {S : Set H} (hS : S ∈ 𝓝 (0 : H)) (m : ℕ) (hs : Fin m → H) :
    ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U, ∑ j, a j • hs j ∈ S := by
  obtain ⟨V, hVS, hV, hV0⟩ := mem_nhds_iff.1 hS
  have hc : Continuous fun a : Fin m → ℝ => ∑ j, a j • hs j := continuous_sum_smul hs
  refine ⟨(fun a : Fin m → ℝ => ∑ j, a j • hs j) ⁻¹' V, hV.preimage hc, ⟨0, by simpa using hV0⟩,
    fun a ha => hVS ha⟩

end ConeCoeff

noncomputable local instance measurableSpace_lpTwo_convCone :
    MeasurableSpace (lp (fun _ : ℕ => ℝ) 2) := borel _

local instance borelSpace_lpTwo_convCone : BorelSpace (lp (fun _ : ℕ => ℝ) 2) := ⟨rfl⟩

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Contiguity on `S`** (p. 559, with Example 3.11.6, p. 552): if the experiments are
asymptotically normal on `S`, then `Pₙ,ₕ ◁ Pₙ,₀` for every `h ∈ S`. The proof is that of
`AsymptoticallyNormal.contiguous`. -/
theorem AsymptoticallyNormalOn.contiguous {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} (hAN : AsymptoticallyNormalOn P S)
    {h : H} (hh : h ∈ S) : Contiguous (fun n => P n h) (fun n => P n 0) atTop := by
  obtain ⟨Δ, hLR, hLR0, hΔ⟩ := hAN
  obtain ⟨ν, hν, hconv, hlaw⟩ := hΔ 1 ![h] (fun j => by fin_cases j; simpa using hh)
  have hl := hlaw ![1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, one_mul, one_smul] at hl
  have h1 : WeakConv (fun n => P n 0) (fun n x => Real.exp (Δ n h x - ‖h‖ ^ 2 / 2)) atTop
      ((gaussianReal (-((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) (‖h‖₊ ^ 2)).map Real.exp) := by
    have := hconv.map (g := fun y : Fin 1 → ℝ => Real.exp (y 0 - ‖h‖ ^ 2 / 2)) (by fun_prop)
    convert this using 1
    · funext n x
      rfl
    have hcomp : (fun y : Fin 1 → ℝ => Real.exp (y 0 - ‖h‖ ^ 2 / 2)) =
        Real.exp ∘ (fun t => t - ‖h‖ ^ 2 / 2) ∘ (fun y : Fin 1 → ℝ => y 0) := rfl
    rw [hcomp, ← Measure.map_map Real.measurable_exp (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hl, gaussianReal_map_sub_const]
    congr 2
    simp only [NNReal.coe_pow, coe_nnNorm, zero_sub]
    ring
  have h2 : WeakConv (fun n => P n 0) (fun n => likelihoodRatio (P n h) (P n 0)) atTop
      ((gaussianReal (-((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) (‖h‖₊ ^ 2)).map Real.exp) := by
    have : IsProbabilityMeasure
        ((gaussianReal (-((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) (‖h‖₊ ^ 2)).map Real.exp) :=
      inferInstance
    refine h1.of_distTendstoOuterProb fun ε hε => ?_
    have hbound : ∀ n, P n 0 {x | ε < dist (Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
        (likelihoodRatio (P n h) (P n 0) x)} ≤
        P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0} := by
      intro n
      have hae := hLR n h hh
      rw [ae_iff] at hae
      calc _ ≤ P n 0 ({x | likelihoodRatio (P n h) (P n 0) x = 0} ∪
            {x | ¬(0 < likelihoodRatio (P n h) (P n 0) x →
              likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))}) := by
            refine measure_mono fun x hx => ?_
            by_contra hc
            simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
            obtain ⟨hne, himp⟩ := hc
            have hpos : 0 < likelihoodRatio (P n h) (P n 0) x :=
              lt_of_le_of_ne (likelihoodRatio_nonneg _ _ _) (Ne.symm hne)
            simp only [mem_ofPred_eq, himp hpos, dist_self] at hx
            exact lt_irrefl _ (hε.trans hx)
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [hae, add_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLR0 h hh)
      (fun _ => bot_le) hbound
  exact ((contiguous_of_logNormal h2).2.2 rfl).2

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

/-- **Transfer to a separable Banach space on `S`**: the analogue of
`convolutionConclusion_map_of_approx` for experiments indexed by `S`. If `Ψ : B → E` is
continuous linear into a separable Banach space and measurable `Yₙ` approximate
`Ψ(rₙ(Tₙ − κₙ(0)))` in `Pₙ,₀`-outer probability, then `ConvolutionConclusion (Ψ ∘ κ̇) (L ∘ Ψ⁻¹)`
holds. -/
theorem convolutionConclusion_map_of_approx_on {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} (hS0 : (0 : H) ∈ S) {C : Set H}
    (hCS : C ⊆ S) (hCd : Dense (Submodule.span ℝ C : Set H))
    (hcoef : ∀ (m : ℕ) (hs : Fin m → H), (∀ j, hs j ∈ C) → ∃ U : Set (Fin m → ℝ),
      IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U, ∑ j, a j • hs j ∈ S)
    (hAN : AsymptoticallyNormalOn P S) {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B}
    {r : ℕ → B →ₗ[ℝ] B} (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hRE : RegularEstimatorOn S P κ r T L) (Ψ : B →L[ℝ] E) {Y : ∀ n, 𝒳 n → E}
    (hYm : ∀ n, Measurable (Y n))
    (hY : DistTendstoOuterProb (fun n => P n 0) Y (fun n x => Ψ (r n (T n x - κ n 0))) atTop) :
    ConvolutionConclusion (Ψ.comp κdot) (L.map Ψ) := by
  have hL : IsProbabilityMeasure L := hRE.1
  have hΨm : Measurable Ψ := Ψ.continuous.measurable
  have : IsProbabilityMeasure (L.map Ψ) := inferInstance
  refine convolutionConclusion_of_asymptoticallyNormalOn_of_measurable (B := E) hS0 hCS hCd
    hcoef hAN
    (κ := fun n h => Ψ (r n (κ n h))) (κdot := Ψ.comp κdot) (r := fun _ => LinearMap.id)
    (fun h hh => ?_) (T := fun n x => Y n x + Ψ (r n (κ n 0))) (L := L.map Ψ)
    ⟨inferInstance, ?_, fun h hh => ?_⟩ (fun n => ?_)
  · refine ((Ψ.continuous.tendsto _).comp (hRP h hh)).congr fun n => ?_
    simp [map_sub]
  · simpa using hRE.2.1.map Ψ.continuous
  · have hbase := (hRE.2.2 h hh).map Ψ.continuous
    refine hbase.of_distTendstoOuterProb fun ε hε => ?_
    have h1 := (hAN.contiguous hh).tendsto_measure le_rfl _ (hY ε hε)
    refine h1.congr fun n => ?_
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg (Y n x - _)]
    simp only [map_sub, LinearMap.id_apply]
    abel_nf
  · simpa using hYm n

/-- **Problem 3.12.1, the convolution theorem** (p. 568, with Theorem 3.12.2, p. 561), for any
real normed space `B` with its Borel σ-field and arbitrary (not necessarily measurable)
estimators. Let the experiments `(Pₙ,ₕ : h ∈ S)` be indexed by a set `S ∋ 0` of a real inner
product space `H` and be asymptotically normal on `S`, the parameters and estimators regular on
`S`, and let `S` contain a set `C` whose linear span is dense in `H` such that every finite
family in `C` has a nonempty open set of coefficients `a` with `∑ⱼ aⱼhⱼ ∈ S` (a convex cone
`C ⊆ S`, `convolutionConclusion_of_convexCone`). Then the limit law `L` of `rₙ(Tₙ − κₙ(0))`
satisfies `ConvolutionConclusion κ̇ L`.

The proof is the route of `convolutionConclusion_of_regularEstimator` (weighted `ℓ²`
coordinates and Borel left inverses), with the separable measurable case supplied by
`convolutionConclusion_of_measurable_on`. -/
theorem convolutionConclusion_of_regularEstimatorOn {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} (hS0 : (0 : H) ∈ S) {C : Set H}
    (hCS : C ⊆ S) (hCd : Dense (Submodule.span ℝ C : Set H))
    (hcoef : ∀ (m : ℕ) (hs : Fin m → H), (∀ j, hs j ∈ C) → ∃ U : Set (Fin m → ℝ),
      IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U, ∑ j, a j • hs j ∈ S)
    (hAN : AsymptoticallyNormalOn P S) {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B}
    {r : ℕ → B →ₗ[ℝ] B} (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hRE : RegularEstimatorOn S P κ r T L) :
    ConvolutionConclusion κdot L := by
  classical
  have hL : IsProbabilityMeasure L := hRE.1
  set Z : ∀ n, 𝒳 n → B := fun n x => r n (T n x - κ n 0) with hZdef
  have hZ : WeakConv (fun n => P n 0) Z atTop L := hRE.2.2 0 hS0
  -- step 1: compacts carrying `L`
  have htight := hRE.2.1
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  choose K' hK'c hK'L using fun j : ℕ =>
    htight (((j : ℝ≥0∞) + 1)⁻¹) (ENNReal.inv_pos.2 (by simp))
  set K : ℕ → Set B := fun N => ⋃ j ∈ Finset.range (N + 1), K' j with hK
  have hKc : ∀ N, IsCompact (K N) := fun N =>
    (Finset.range (N + 1)).isCompact_biUnion fun j _ => hK'c j
  have hKmono : Monotone K := fun N N' h =>
    biUnion_subset_biUnion_left fun j hj =>
      Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le (by omega))
  have hKL : L (⋃ N, K N)ᶜ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    calc L (⋃ N, K N)ᶜ ≤ L (K' j)ᶜ := by
          refine measure_mono (compl_subset_compl.2 ?_)
          exact (subset_biUnion_of_mem (Finset.mem_range.2 (Nat.lt_succ_self j))).trans
            (subset_iUnion K j)
      _ ≤ ((j : ℝ≥0∞) + 1)⁻¹ := hK'L j L rfl
      _ ≤ ε := (ENNReal.inv_le_inv.2 le_self_add).trans hj.le
      _ ≤ 0 + ε := by rw [zero_add]
  have hKae : ∀ᵐ x ∂L, x ∈ ⋃ N, K N :=
    (measure_eq_zero_iff_ae_notMem.1 hKL).mono fun x hx => not_not.1 hx
  set half : Set B → Set B := fun S => (fun p : B × B => (1 / 2 : ℝ) • (p.1 - p.2)) '' (S ×ˢ S)
    with hhalf
  set Hc : ℕ → Set B := fun N => half (K N) with hHc
  set KH : ℕ → Set B := fun N => (fun p : B × B => p.1 - p.2) '' (K N ×ˢ Hc N) with hKH
  set En : ℕ → Set B := fun N => K N ∪ Hc N ∪ KH N with hEn
  have hHcc : ∀ N, IsCompact (Hc N) := fun N => ((hKc N).prod (hKc N)).image (by fun_prop)
  have hKHc : ∀ N, IsCompact (KH N) := fun N => ((hKc N).prod (hHcc N)).image (by fun_prop)
  have hEc : ∀ N, IsCompact (En N) := fun N => ((hKc N).union (hHcc N)).union (hKHc N)
  have hHmono : Monotone Hc := fun N N' h => image_mono (prod_mono (hKmono h) (hKmono h))
  have hEmono : Monotone En := fun N N' h =>
    union_subset_union (union_subset_union (hKmono h) (hHmono h))
      (image_mono (prod_mono (hKmono h) (hHmono h)))
  set D := ⋃ N, En N with hD
  have hKD : ∀ N, K N ⊆ D := fun N =>
    subset_union_left.trans (subset_union_left.trans (subset_iUnion En N))
  have hHD : ∀ N, Hc N ⊆ D := fun N =>
    subset_union_right.trans (subset_union_left.trans (subset_iUnion En N))
  have hKHD : ∀ N, KH N ⊆ D := fun N => subset_union_right.trans (subset_iUnion En N)
  -- the separating functionals and `Ψ`
  have hDsep : TopologicalSpace.IsSeparable D :=
    TopologicalSpace.IsSeparable.iUnion fun N => (hEc N).isSeparable
  obtain ⟨a, ha⟩ := exists_seq_dual_separating (hDsep.span (R := ℝ))
  set Ψ := weightedCoordMap a with hΨ
  have hinj : ∀ y ∈ Submodule.span ℝ D, ∀ y' ∈ Submodule.span ℝ D, Ψ y = Ψ y' → y = y' := by
    intro y hy y' hy' h
    exact sub_eq_zero.1 (ha _ (Submodule.sub_mem _ hy hy') ((weightedCoordMap_eq_iff a y y').1 h))
  obtain ⟨ι, hιm, hι⟩ := exists_measurable_leftInvOn Ψ.continuous hEc fun y hy y' hy' h =>
    hinj y (Submodule.subset_span hy) y' (Submodule.subset_span hy') h
  -- step 2: the decomposition in `ℝ × ℓ²` for every `b`
  have hstage : ∀ b : StrongDual ℝ B, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (G W : Ω → ℝ × lp (fun _ : ℕ => ℝ) 2), IsProbabilityMeasure μ ∧ Measurable G ∧
      Measurable W ∧ IndepFun G W μ ∧
      (∀ c : StrongDual ℝ (ℝ × lp (fun _ : ℕ => ℝ) 2), μ.map (fun ω => c (G ω)) =
        gaussianReal 0 (‖c.comp ((b.prod Ψ).comp κdot)‖₊ ^ 2)) ∧
      μ.map (fun ω => G ω + W ω) = L.map (b.prod Ψ) ∧
      (∀ᵐ ω ∂μ, G ω ∈ (b.prod Ψ) '' D) ∧ (∀ᵐ ω ∂μ, W ω ∈ (b.prod Ψ) '' D) := by
    intro b
    set Ψb : B →L[ℝ] ℝ × lp (fun _ : ℕ => ℝ) 2 := b.prod Ψ with hΨb
    obtain ⟨Y, hYm, hY⟩ := exists_measurable_approx_prod_weightedCoordMap hZ a b
    obtain ⟨Ω, _, μ, G, W, hμ, hG, hWm, -, hind, -, hlaw, -⟩ :=
      convolutionConclusion_map_of_approx_on hS0 hCS hCd hcoef hAN hRP hRE Ψb hYm hY
    have hGm := hG.1
    have hsumm : Measurable fun ω => G ω + W ω := hGm.add hWm
    have hΨbm : Measurable Ψb := Ψb.continuous.measurable
    -- `G + W ∈ Ψ_b(K∞)` almost surely
    set A : Set (ℝ × lp (fun _ : ℕ => ℝ) 2) := ⋃ N, Ψb '' K N with hA
    have hAm : MeasurableSet A :=
      MeasurableSet.iUnion fun N => ((hKc N).image Ψb.continuous).isClosed.measurableSet
    have hGW : ∀ᵐ ω ∂μ, G ω + W ω ∈ A := by
      refine ae_of_ae_map hsumm.aemeasurable ?_
      rw [hlaw, ae_map_iff hΨbm.aemeasurable (p := fun y => y ∈ A) hAm]
      filter_upwards [hKae] with x hx
      obtain ⟨N, hN⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨N, x, hN, rfl⟩
    -- symmetry of `G`
    have hsymm : (μ.map G).map Neg.neg = μ.map G := by
      have : IsProbabilityMeasure (μ.map G) := inferInstance
      refine map_neg_eq_self_of_map_eq_gaussianReal (v := fun c =>
        ‖c.comp (Ψb.comp κdot)‖₊ ^ 2) fun c => ?_
      rw [Measure.map_map c.continuous.measurable hGm]
      exact hG.2.2 c
    set M : Set (ℝ × lp (fun _ : ℕ => ℝ) 2) := ⋃ N, Ψb '' Hc N with hM
    have hMm : MeasurableSet M :=
      MeasurableSet.iUnion fun N => ((hHcc N).image Ψb.continuous).isClosed.measurableSet
    have hGM : ∀ᵐ ω ∂μ, G ω ∈ M := by
      refine ae_mem_of_add_mem_of_indepFun hGm hWm hind hsymm hAm hMm ?_ hGW
      intro a₁ ha₁ a₂ ha₂
      obtain ⟨N₁, k₁, hk₁, rfl⟩ := mem_iUnion.1 ha₁
      obtain ⟨N₂, k₂, hk₂, rfl⟩ := mem_iUnion.1 ha₂
      refine mem_iUnion.2 ⟨max N₁ N₂, (1 / 2 : ℝ) • (k₁ - k₂), ⟨(k₁, k₂),
        ⟨hKmono (le_max_left _ _) hk₁, hKmono (le_max_right _ _) hk₂⟩, rfl⟩, ?_⟩
      simp [map_sub]
    refine ⟨Ω, inferInstance, μ, G, W, hμ, hGm, hWm, hind, hG.2.2, hlaw, ?_, ?_⟩
    · filter_upwards [hGM] with ω hω
      obtain ⟨N, y, hy, hyω⟩ := mem_iUnion.1 hω
      exact ⟨y, hHD N hy, hyω⟩
    · filter_upwards [hGM, hGW] with ω hω hω'
      obtain ⟨N, y, hy, hyω⟩ := mem_iUnion.1 hω
      obtain ⟨N', k, hk, hkω⟩ := mem_iUnion.1 hω'
      refine ⟨k - y, hKHD (max N N') ⟨(k, y), ⟨hKmono (le_max_right _ _) hk,
        hHmono (le_max_left _ _) hy⟩, rfl⟩, ?_⟩
      rw [map_sub, hyω, hkω, add_sub_cancel_left]
  -- step 3: the base decomposition (`b = 0`)
  obtain ⟨Ω, _, μ, G₀, W₀, hμ, hG₀m, hW₀m, hind₀, hG₀law, hlaw₀, hG₀D, hW₀D⟩ := hstage 0
  set π2 : ℝ × lp (fun _ : ℕ => ℝ) 2 → lp (fun _ : ℕ => ℝ) 2 := Prod.snd
  have hπ2m : Measurable π2 := measurable_snd
  set G : Ω → B := fun ω => ι (G₀ ω).2 with hGdef
  set W : Ω → B := fun ω => ι (W₀ ω).2 with hWdef
  have hGm : Measurable G := hιm.comp (measurable_snd.comp hG₀m)
  have hWm : Measurable W := hιm.comp (measurable_snd.comp hW₀m)
  have hprod0 : ∀ y, ((0 : StrongDual ℝ B).prod Ψ) y = (0, Ψ y) := fun y => rfl
  have hGD : ∀ᵐ ω ∂μ, G ω ∈ D ∧ Ψ (G ω) = (G₀ ω).2 := by
    filter_upwards [hG₀D] with ω hω
    obtain ⟨y, hy, hyω⟩ := hω
    have e : (G₀ ω).2 = Ψ y := by rw [← hyω]; rfl
    show ι (G₀ ω).2 ∈ D ∧ Ψ (ι (G₀ ω).2) = (G₀ ω).2
    rw [e, hι y hy]
    exact ⟨hy, rfl⟩
  have hWD : ∀ᵐ ω ∂μ, W ω ∈ D ∧ Ψ (W ω) = (W₀ ω).2 := by
    filter_upwards [hW₀D] with ω hω
    obtain ⟨y, hy, hyω⟩ := hω
    have e : (W₀ ω).2 = Ψ y := by rw [← hyω]; rfl
    show ι (W₀ ω).2 ∈ D ∧ Ψ (ι (W₀ ω).2) = (W₀ ω).2
    rw [e, hι y hy]
    exact ⟨hy, rfl⟩
  -- the sum
  have hsum0 : Measurable fun ω => G₀ ω + W₀ ω := hG₀m.add hW₀m
  have hGW0 : ∀ᵐ ω ∂μ, ∃ N, ∃ k ∈ K N, G₀ ω + W₀ ω = (0, Ψ k) := by
    refine ae_of_ae_map hsum0.aemeasurable
      (p := fun z => ∃ N, ∃ k ∈ K N, z = (0, Ψ k)) ?_
    have hAm : MeasurableSet (⋃ N, ((0 : StrongDual ℝ B).prod Ψ) '' K N) :=
      MeasurableSet.iUnion fun N =>
        ((hKc N).image ((0 : StrongDual ℝ B).prod Ψ).continuous).isClosed.measurableSet
    have := (ae_map_iff ((0 : StrongDual ℝ B).prod Ψ).continuous.measurable.aemeasurable
      hAm).2 (hKae.mono fun x hx => by
        obtain ⟨N, hN⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨N, x, hN, rfl⟩)
    rw [hlaw₀]
    filter_upwards [this] with z hz
    obtain ⟨N, k, hk, rfl⟩ := mem_iUnion.1 hz
    exact ⟨N, k, hk, hprod0 k⟩
  have hsum : (fun ω => G ω + W ω) =ᵐ[μ] fun ω => ι (G₀ ω + W₀ ω).2 := by
    filter_upwards [hGD, hWD, hGW0] with ω hG hW ⟨N, k, hk, hkω⟩
    rw [hkω, hι k (hKD N hk)]
    refine hinj _ (Submodule.add_mem _ (Submodule.subset_span hG.1)
      (Submodule.subset_span hW.1)) _ (Submodule.subset_span (hKD N hk)) ?_
    rw [map_add, hG.2, hW.2, ← Prod.snd_add, hkω]
  have hsumm : AEMeasurable (fun ω => G ω + W ω) μ :=
    (hιm.comp (measurable_snd.comp hsum0)).aemeasurable.congr hsum.symm
  have hlaw : μ.map (fun ω => G ω + W ω) = L := by
    rw [Measure.map_congr hsum]
    have e1 : (fun ω => ι (G₀ ω + W₀ ω).2) = (ι ∘ Prod.snd) ∘ fun ω => G₀ ω + W₀ ω := rfl
    rw [e1, ← Measure.map_map (hιm.comp measurable_snd) hsum0, hlaw₀,
      Measure.map_map (hιm.comp measurable_snd)
        ((0 : StrongDual ℝ B).prod Ψ).continuous.measurable]
    conv_rhs => rw [← Measure.map_id (μ := L)]
    refine Measure.map_congr ?_
    filter_upwards [hKae] with x hx
    obtain ⟨N, hN⟩ := mem_iUnion.1 hx
    show ι (Ψ x) = x
    exact hι x (hKD N hN)
  -- tightness
  have hEunion : ∀ {F : Ω → B}, Measurable F → (∀ᵐ ω ∂μ, F ω ∈ D) →
      IsTightMeasureSet {μ.map F} := fun {F} hF hFD => by
    have : IsProbabilityMeasure (μ.map F) := inferInstance
    refine isTightMeasureSet_singleton_of_measure_compl_iUnion hEc hEmono ?_
    rw [Measure.map_apply hF (MeasurableSet.iUnion fun N =>
      (hEc N).isClosed.measurableSet).compl]
    exact ae_iff.1 hFD
  have hGt := hEunion hGm (hGD.mono fun ω h => h.1)
  have hWt := hEunion hWm (hWD.mono fun ω h => h.1)
  -- step 4: the Gaussian marginals
  have hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2) := by
    intro b
    obtain ⟨Ωb, _, μb, Gb, Wb, hμb, hGbm, -, -, hGblaw, -, hGbD, -⟩ := hstage b
    have hsnd : μb.map (fun ω => (Gb ω).2) = μ.map (fun ω => (G₀ ω).2) := by
      have : IsProbabilityMeasure (μb.map fun ω => (Gb ω).2) :=
        inferInstance
      have : IsProbabilityMeasure (μ.map fun ω => (G₀ ω).2) :=
        inferInstance
      refine Measure.ext_of_charFunDual (funext fun c => ?_)
      rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
        Measure.map_map c.continuous.measurable
          (by exact measurable_snd.comp hGbm : Measurable fun ω => (Gb ω).2),
        Measure.map_map c.continuous.measurable
          (by exact measurable_snd.comp hG₀m : Measurable fun ω => (G₀ ω).2)]
      have h1 := hGblaw (c.comp (ContinuousLinearMap.snd ℝ ℝ (lp (fun _ : ℕ => ℝ) 2)))
      have h2 := hG₀law (c.comp (ContinuousLinearMap.snd ℝ ℝ (lp (fun _ : ℕ => ℝ) 2)))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h1 h2
      have e : ∀ b' : StrongDual ℝ B,
          (c.comp (ContinuousLinearMap.snd ℝ ℝ (lp (fun _ : ℕ => ℝ) 2))).comp
            ((b'.prod Ψ).comp κdot) = c.comp (Ψ.comp κdot) := fun b' => by
        ext h
        rfl
      rw [e] at h1 h2
      simp only [Function.comp_def]
      rw [h1, h2]
    have hfst : (fun ω => (Gb ω).1) =ᵐ[μb] fun ω => b (ι (Gb ω).2) := by
      filter_upwards [hGbD] with ω ⟨y, hy, hyω⟩
      rw [← hyω]
      simp only [ContinuousLinearMap.prod_apply]
      rw [hι y hy]
    have h1 := hGblaw (ContinuousLinearMap.fst ℝ ℝ (lp (fun _ : ℕ => ℝ) 2))
    have e : (ContinuousLinearMap.fst ℝ ℝ (lp (fun _ : ℕ => ℝ) 2)).comp ((b.prod Ψ).comp κdot) =
        b.comp κdot := by
      ext h
      rfl
    rw [e] at h1
    simp only [ContinuousLinearMap.coe_fst'] at h1
    rw [← h1, Measure.map_congr hfst]
    have hbι : Measurable fun z : lp (fun _ : ℕ => ℝ) 2 => b (ι z) :=
      b.continuous.measurable.comp hιm
    have e2 : (fun ω => b (ι (Gb ω).2)) = (fun z => b (ι z)) ∘ fun ω => (Gb ω).2 := rfl
    have e3 : (fun ω => b (G ω)) = (fun z => b (ι z)) ∘ fun ω => (G₀ ω).2 := rfl
    rw [e2, e3, ← Measure.map_map hbι
        (by exact measurable_snd.comp hGbm : Measurable fun ω => (Gb ω).2),
      ← Measure.map_map hbι
        (by exact measurable_snd.comp hG₀m : Measurable fun ω => (G₀ ω).2), hsnd]
  -- step 5: the support
  set V := closure (range κdot) with hV
  have hVconv : Convex ℝ V := by
    rw [hV]
    have : range κdot = ((LinearMap.range (κdot : H →ₗ[ℝ] B) : Submodule ℝ B) : Set B) := by
      ext; simp
    rw [this]
    exact (Submodule.convex _).closure
  have hVne : V.Nonempty := ⟨0, subset_closure ⟨0, map_zero κdot⟩⟩
  have hsep : ∀ y ∉ V, ∃ b : StrongDual ℝ B, (∀ h, b (κdot h) = 0) ∧ b y ≠ 0 := by
    intro y hy
    obtain ⟨f, c, hfV, hfy⟩ := geometric_hahn_banach_closed_point hVconv isClosed_closure hy
    have hc : 0 < c := by simpa using hfV 0 (subset_closure ⟨0, map_zero κdot⟩)
    refine ⟨f, fun h => ?_, fun h0 => by linarith⟩
    by_contra hne
    have := hfV (κdot (((c + 1) / f (κdot h)) • h)) (subset_closure ⟨_, rfl⟩)
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have hnull : ∀ b : StrongDual ℝ B, (∀ h, b (κdot h) = 0) → ∀ᵐ ω ∂μ, b (G ω) = 0 := by
    intro b hb
    have hb0 : b.comp κdot = 0 := ContinuousLinearMap.ext hb
    have := hGlaw b
    have e : ((0 : ℝ≥0) ^ 2) = 0 := by norm_num
    rw [hb0, nnNorm_zero, e, gaussianReal_zero_var] at this
    have hm : Measurable fun ω => b (G ω) := b.continuous.measurable.comp hGm
    refine ae_of_ae_map hm.aemeasurable (p := fun t : ℝ => t = 0) ?_
    rw [this, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  have hC : ∀ N m : ℕ, ∀ᵐ ω ∂μ,
      G ω ∉ En N ∩ {y | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist y V} := by
    intro N m
    set C := En N ∩ {y | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist y V} with hCdef
    have hCc : IsCompact C :=
      (hEc N).inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt V))
    have hCV : ∀ y ∈ C, y ∉ V := fun y hy hyV => by
      have : ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist y V := hy.2
      rw [Metric.infDist_zero_of_mem hyV] at this
      exact absurd this (not_le.2 (by positivity))
    choose! bs hbs0 hbsy using fun y (hy : y ∈ C) => hsep y (hCV y hy)
    obtain ⟨t, ht⟩ := hCc.elim_finite_subcover (fun y : C => {z | bs y z ≠ 0})
      (fun y => isOpen_ne_fun (bs y).continuous continuous_const)
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hbsy y hy⟩)
    have hall : ∀ᵐ ω ∂μ, ∀ y ∈ t, bs y (G ω) = 0 :=
      (Finset.eventually_all t).2 fun y _ => hnull (bs y) (hbs0 y y.2)
    filter_upwards [hall] with ω hω hωC
    obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (ht hωC)
    exact hy (hω y hyt)
  have hsupp : ∀ᵐ ω ∂μ, G ω ∈ V := by
    have hall := ae_all_iff.2 fun N => ae_all_iff.2 fun m => hC N m
    filter_upwards [hall, hGD] with ω hω hωD
    by_contra hωV
    obtain ⟨N, hN⟩ := mem_iUnion.1 hωD.1
    have hpos := (isClosed_closure.notMem_iff_infDist_pos hVne).1 hωV
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    refine hω N m ⟨hN, ?_⟩
    simpa [one_div] using hm.le
  -- assembly
  exact convolutionConclusion_of_exists hμ ⟨hGm, hGt, hGlaw⟩ hWm hWt
    (hind₀.comp (hιm.comp measurable_snd) (hιm.comp measurable_snd)) hsumm hlaw hsupp

/-- **Problem 3.12.1, the convolution theorem for a convex cone** (p. 568): if the index set
`S ∋ 0` contains a convex cone `C` whose linear span is dense in `H` (the book: a convex cone
with the same closed linear span as the index set, `H` being that closed span), then the
convolution theorem holds for experiments that are asymptotically normal on `S` and regular
parameters and estimators on `S`: `L` is the law of `G + W` for independent tight Borel `G`,
`W` with `b(G) ~ N(0, ‖b ∘ κ̇‖²)` and `G` concentrated on the closure of `κ̇(H)`. -/
theorem convolutionConclusion_of_convexCone {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} (hS0 : (0 : H) ∈ S)
    (C : ConvexCone ℝ H) (hCS : (C : Set H) ⊆ S)
    (hCd : Dense (Submodule.span ℝ (C : Set H) : Set H))
    (hAN : AsymptoticallyNormalOn P S) {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B}
    {r : ℕ → B →ₗ[ℝ] B} (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hRE : RegularEstimatorOn S P κ r T L) :
    ConvolutionConclusion κdot L :=
  convolutionConclusion_of_regularEstimatorOn hS0 hCS hCd
    (coeffOpen_of_convexCone C hS0 hCS) hAN hRP hRE

end General

section Congr

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- Asymptotic normality on `S` depends only on the measures `Pₙ,ₕ`, `h ∈ S` (and `0 ∈ S`). -/
theorem AsymptoticallyNormalOn.congr {P Q : ∀ n, H → Measure (𝒳 n)} {S : Set H}
    (h : AsymptoticallyNormalOn P S) (hS0 : (0 : H) ∈ S) (hPQ : ∀ n, ∀ g ∈ S, P n g = Q n g) :
    AsymptoticallyNormalOn Q S := by
  obtain ⟨Δ, h1, h2, h3⟩ := h
  have h0 : (fun n => Q n 0) = fun n => P n 0 := funext fun n => (hPQ n 0 hS0).symm
  refine ⟨Δ, fun n g hg => ?_, fun g hg => ?_, fun k hs hsS => ?_⟩
  · rw [← hPQ n g hg, ← hPQ n 0 hS0]
    exact h1 n g hg
  · have := h2 g hg
    simp only [hPQ _ g hg, hPQ _ 0 hS0] at this
    exact this
  · obtain ⟨ν, hν, hw, hl⟩ := h3 k hs hsS
    refine ⟨ν, hν, ?_, hl⟩
    rw [h0]
    exact hw

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Regularity of estimators on `S` depends only on the measures `Pₙ,ₕ`, `h ∈ S`. -/
theorem RegularEstimatorOn.congr {P Q : ∀ n, H → Measure (𝒳 n)} {S : Set H}
    {κ : ∀ _ : ℕ, H → B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (h : RegularEstimatorOn S P κ r T L) (hPQ : ∀ n, ∀ g ∈ S, P n g = Q n g) :
    RegularEstimatorOn S Q κ r T L := by
  refine ⟨h.1, h.2.1, fun g hg => ?_⟩
  have : (fun n => Q n g) = fun n => P n g := funext fun n => (hPQ n g hg).symm
  rw [this]
  exact h.2.2 g hg

end Congr

section Example

/-- Experiments on `ℝ` that are a Gaussian shift `N(h, 1)` for `h ≥ 0` and an unrelated law
`N(−h, 2)` for `h < 0`. -/
noncomputable def halfGaussianShift (_ : ℕ) (h : ℝ) : Measure ℝ :=
  if 0 ≤ h then gaussianReal h 1 else gaussianReal (-h) 2

instance (n : ℕ) (h : ℝ) : IsProbabilityMeasure (halfGaussianShift n h) := by
  unfold halfGaussianShift
  split_ifs <;> infer_instance

theorem halfGaussianShift_of_nonneg {n : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    halfGaussianShift n h = gaussianReal h 1 := by simp [halfGaussianShift, hh]

/-- The estimator `Tₙ(x) = x` of `κₙ(h) = h` is regular on the half line `[0, ∞)` for the half
Gaussian shift, with limit law `N(0, 1)`. -/
theorem regularEstimatorOn_halfGaussianShift :
    RegularEstimatorOn (Ici 0) halfGaussianShift (fun _ h => h)
      (fun _ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun _ x => x) (gaussianReal 0 1) := by
  refine ⟨inferInstance, isTightMeasureSet_singleton, fun h hh f => ?_⟩
  have hm : Measurable fun x : ℝ => x - h := measurable_id.sub_const h
  have hc : outerExp (halfGaussianShift 0 h) (fun x => f (x - h)) =
      ∫ y, f y ∂gaussianReal 0 1 := by
    rw [halfGaussianShift_of_nonneg hh, outerExp_eq_integral
      (isBoundedMap_comp f (fun x : ℝ => x - h)) (f.continuous.measurable.comp hm)]
    rw [show (0 : ℝ) = h - h from (sub_self h).symm, ← gaussianReal_map_sub_const h,
      integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_const_nhds.congr fun n => by
    simpa [halfGaussianShift_of_nonneg hh] using hc.symm

/-- The half Gaussian shift is asymptotically normal on the half line `[0, ∞)`. -/
theorem asymptoticallyNormalOn_halfGaussianShift :
    AsymptoticallyNormalOn halfGaussianShift (Ici 0) :=
  ((asymptoticallyNormalOn_univ_iff.2 asymptoticallyNormal_gaussianShift).mono
    (subset_univ _)).congr (mem_Ici.2 le_rfl) fun _ _ hg =>
    (halfGaussianShift_of_nonneg hg).symm

/-- The estimator `Tₙ(x) = x` is not regular on all of `ℝ` for the half Gaussian shift, for any
limit law `L`: at `h = 0` the law of `Tₙ − κₙ(0)` is `N(0, 1)`, which forces `L = N(0, 1)`, and
at `h = −1` it is `N(2, 2)`. So the convolution theorem for linear index sets does not apply;
Problem 3.12.1 does. -/
theorem not_regularEstimator_halfGaussianShift (L : Measure ℝ) :
    ¬ RegularEstimator halfGaussianShift (fun _ h => h) (fun _ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      (fun _ x => x) L := by
  intro h
  have : IsProbabilityMeasure L := h.1
  have hL : L = gaussianReal 0 1 := by
    have h0 : WeakConv (fun _ : ℕ => halfGaussianShift 0 0) (fun _ x => x - 0) atTop L := by
      simpa [halfGaussianShift] using h.2.2 0
    have hlaw0 : WeakConv (fun _ : ℕ => halfGaussianShift 0 0) (fun _ x => x - 0) atTop
        (gaussianReal 0 1) := by
      intro f
      refine tendsto_const_nhds.congr fun _ => ?_
      have hP : halfGaussianShift 0 0 = gaussianReal 0 1 := by simp [halfGaussianShift]
      simp only [sub_zero]
      rw [hP, outerExp_eq_integral (isBoundedMap_comp f _) f.continuous.measurable]
    exact WeakConv.unique h0 hlaw0
  subst hL
  have h1 := h.2.2 (-1)
  have hlaw : WeakConv (fun _ : ℕ => halfGaussianShift 0 (-1)) (fun _ x => x - -1) atTop
      ((gaussianReal 1 2).map fun x => x - -1) := by
    intro f
    have hm : Measurable fun x : ℝ => x - -1 := measurable_id.sub_const _
    refine tendsto_const_nhds.congr fun _ => ?_
    have hP : halfGaussianShift 0 (-1) = gaussianReal 1 2 := by
      simp [halfGaussianShift]
    rw [hP, outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp hm),
      integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  have h2 : WeakConv (fun _ : ℕ => halfGaussianShift 0 (-1)) (fun _ x => x - -1) atTop
      (gaussianReal 0 1) := by
    simpa [halfGaussianShift] using h1
  have h3 := WeakConv.unique h2 hlaw
  rw [gaussianReal_map_sub_const] at h3
  have h4 := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ) h3
  simp only [integral_id_gaussianReal] at h4
  norm_num at h4

/-- Non-vacuity of `convolutionConclusion_of_convexCone`: for the half Gaussian shift indexed
by the half line `S = [0, ∞)` (the convex cone of nonnegative reals, whose span is `ℝ`), the
parameter `κₙ(h) = h` and the regular estimator `Tₙ(x) = x`, the limit law `N(0, 1)` is
`law(G + W)` with `G ~ N(0, 1)`. The experiments are not asymptotically normal on `ℝ` with
this estimator regular (`not_regularEstimator_halfGaussianShift`). -/
example : ConvolutionConclusion (ContinuousLinearMap.id ℝ ℝ) (gaussianReal 0 1) := by
  refine convolutionConclusion_of_convexCone (S := Ici 0) (mem_Ici.2 le_rfl)
    (ConvexCone.positive ℝ ℝ) (fun x hx => hx) ?_ asymptoticallyNormalOn_halfGaussianShift
    (κ := fun _ h => h) (r := fun _ => LinearMap.id) (fun h _ => by simp)
    regularEstimatorOn_halfGaussianShift
  have h1 : (1 : ℝ) ∈ Submodule.span ℝ ((ConvexCone.positive ℝ ℝ : ConvexCone ℝ ℝ) : Set ℝ) :=
    Submodule.subset_span (show (0 : ℝ) ≤ 1 from zero_le_one)
  have htop : Submodule.span ℝ ((ConvexCone.positive ℝ ℝ : ConvexCone ℝ ℝ) : Set ℝ) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have := Submodule.smul_mem _ x h1
    simpa using this
  rw [htop, Submodule.top_coe]
  exact dense_univ

end Example

end EmpiricalProcess
