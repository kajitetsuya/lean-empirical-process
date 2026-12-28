/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov

/-!
# Closed-form covariances: Nelson–Aalen and Kaplan–Meier

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Example 3.10.20 (Nelson–Aalen, pp. 529–530) and Example 3.10.33 (Kaplan–Meier, p. 540),
continuing `Statistics/DeltaMethodExamplesCov.lean`, where the finite-dimensional laws of the
Nelson–Aalen limit are identified as `N(0, (cov(φ_{t_j}, φ_{t_l}))_{jl})` for the influence
functions `φ_t = naInfl P τ t`.

## Setting and notation

`P` is any law of `(Z, Δ)` on `ℝ × Bool` and `τ` a point with `H̄(τ) = P(Z ≥ τ) > 0`; atoms and
ties are allowed. `H̄(u ∧ τ) = (censPair P τ).2 u`, `ν_τ = censUncMeasure P τ` is the law of the
uncensored times up to `τ` (the Stieltjes measure of `H^{uc}(· ∧ τ)`), `dΛ = dν_τ / H̄`, and
`ΔΛ(u) = ν_τ{u} / H̄(u ∧ τ)` (`naJump`).

## Main declarations

* **Weighted influence functions** (`naInflW P τ w t`): for a bounded measurable weight `w`,
  `ψ^w_t(z, δ) = δ 1{z ≤ t ∧ τ} w(z)/H̄(z) − ∫_{(−∞, t]} 1{z ≥ u ∧ τ} w(u)/H̄(u ∧ τ)² dν_τ(u)`,
  the integral `∫_{(−∞, t]} w dφ_·` of `w` against the Nelson–Aalen influence function as a
  function of the time index (`naInflW_one`: `w = 1` gives `naInfl`). `integral_naInflW`
  (`P ψ^w_t = 0`), `naInflW_mul_sub_eq` (the martingale property, pointwise),
  `integral_naInflW_mul_of_le`, `covariance_naInflW_eq` (`cov(ψ^w_s, ψ^w_t) = E (ψ^w_{s∧t})²`),
  `integral_naInflW_sq` (`E (ψ^w_t)² = ∫_{(−∞, t]} w² (1 − ΔΛ) dν_τ / H̄²`, `naVarW`), and
  **`covariance_naInflW`**: `cov(ψ^w_s, ψ^w_t) = naVarW P τ w (s ∧ t)`.
* **Example 3.10.20**: `covariance_naInfl` (`cov(φ_s, φ_t) = C(s ∧ t)`), `variance_naInfl`
  (`var φ_t = C(t)`), with `C(t) = ∫_{(−∞, t]} (1 − ΔΛ) dν_τ / H̄² = ∫_{(−∞, t ∧ τ]} (1 − ΔΛ) dΛ/H̄`
  (`naVar`, the book's `C`, p. 530); **`weakConv_nelsonAalen_censored_marginals_naVar`**: the
  finite-dimensional laws of the Nelson–Aalen limit are `N(0, (C(t_j ∧ t_l))_{jl})`.
* **Example 3.10.33**: `kmWeight` (`1/(1 − ΔΛ)`, read as `0` where `ΔΛ = 1`), `kmInfl` (the
  influence function `κ_t = −S(t) ψ^{1/(1−ΔΛ)}_t`, `S = kaplanMeierMap (censPair P τ)`; that the
  Kaplan–Meier derivative at the empirical pair is `n⁻¹ Σ_i κ_t(Z_i, Δ_i)` is
  `prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair` in `Statistics/KaplanMeierLimit.lean`),
  `greenwoodInt`
  (`∫_{(−∞, t]} dν_τ / ((1 − ΔΛ) H̄²)`), `abs_kmWeight_le` (the weight is bounded),
  `integral_kmInfl`, `memLp_kmInfl`, and **`covariance_kmInfl`**: the Greenwood form
  `cov(κ_s, κ_t) = S(s) S(t) ∫_{(−∞, s ∧ t]} dΛ / ((1 − ΔΛ) H̄)` of p. 540.
* Tools: `censUncMeasure_Ioi`, `ae_censUncMeasure_le` (`ν_τ` lives on `(−∞, τ]`),
  `censUncMeasure_real_singleton`, `measurable_censUncMeasure_real_singleton`, `naJump`,
  `integral_ite_censUnc` (`E[1{δ = 1, z ≤ t ∧ τ} f(z)] = ∫_{(−∞, t]} f dν_τ`),
  `integral_ite_le_fst`.
* Non-vacuity: `twoAtomLaw` (`Z` uniform on `{0, 1}`, uncensored, `τ = 1`), for which
  `ΔΛ(0) = 1/2` (`naJump_twoAtomLaw`), `C(0) = 1/4` (`naVar_twoAtomLaw`,
  `variance_naInfl_twoAtomLaw`; without the factor `1 − ΔΛ` one would get `1/2`), and the
  Greenwood integral at `0` is `1` (`greenwoodInt_twoAtomLaw`, `covariance_kmInfl_twoAtomLaw`);
  and instances of the closed-form marginals theorem and of `covariance_kmInfl` for a point mass
  and for a uniform law.

## Method

The covariance is computed directly from the influence functions, without martingale theory.
For `s ≤ t` the increment `ψ^w_t − ψ^w_s` vanishes where `z ≤ s ∧ τ`, and `ψ^w_s` is the constant
`−∫_{(−∞, s]} w dν_τ / H̄²` where `z > s ∧ τ`; so `ψ^w_s (ψ^w_t − ψ^w_s)` is a constant multiple of
the centered `ψ^w_t − ψ^w_s`, and `cov(ψ^w_s, ψ^w_t) = E (ψ^w_s)²`. For the variance, write
`ψ^w_t = a − b` (jump part and compensator part). Then `E a² = ∫ w²/H̄² dν_τ`, and Fubini writes
`E ab = ∫∫ F` and `E b² = ∫∫ H̄(u ∨ v) k(u) k(v)` over `ν_τ ⊗ ν_τ` (`k = w/H̄²`,
`F(v, u) = 1{u ≤ v} w(v) k(u)/H̄(v)`). The pointwise identity
`H̄(u ∨ v) k(u) k(v) = F(u, v) + F(v, u) − 1{u = v} w(u)²/H̄(u)³` and the symmetry of
`ν_τ ⊗ ν_τ` give `E (a − b)² = ∫ w²/H̄² dν_τ − ∫ w² ν_τ{u}/H̄³ dν_τ(u)`; the diagonal term
produces the factor `1 − ΔΛ`. For `w = 1/(1 − ΔΛ)`, `w²(1 − ΔΛ) = 1/(1 − ΔΛ)` gives Greenwood.

## Deviations from the book and generality

* Laws with atoms and ties are allowed throughout. The factor `1 − ΔΛ` in `C` is the one the
  book writes on p. 530.
* The book assumes `H(τ) < 1`, i.e. `P(Z > τ) > 0`, which forces `ΔΛ(τ) < 1`. Here only
  `H̄(τ) = P(Z ≥ τ) > 0` is assumed, a genuine weakening. Under it `ΔΛ(τ) = 1` is possible (all
  mass at or after `τ` is an uncensored atom at `τ`), and this weakening is the only reason the
  case arises; then `1/(1 − ΔΛ(τ))` is read as `0` (Lean's `0⁻¹ = 0`), `S(τ) = 0`, and the
  Greenwood formula is stated with this convention.
* Distributions are on all of `ℝ`, stopped at `τ`; the book's `[0, s ∧ t]` corresponds to
  `(−∞, s ∧ t ∧ τ]`, since `ν_τ` lives on `(−∞, τ]` (`ae_censUncMeasure_le`).
* The jump term of `naInflW` evaluates `H̄` at `z ∧ τ` (`(censPair P τ).2 z`); this is `H̄(z)`
  wherever the term is nonzero, since it is used only for `z ≤ t ∧ τ`.
* The weighted family `naInflW` is not in the book; it is introduced so that the Nelson–Aalen and
  Kaplan–Meier covariances come from one computation.

## Open items

* The identification of the Kaplan–Meier limit as a process,
  `S(t) ∫_{(0, t]} (1 − ΔΛ)⁻¹ dZ` with `Z` the Nelson–Aalen limit (p. 540), beyond its
  finite-dimensional laws. Those laws, `N(0, (S(t_j) S(t_l) greenwoodInt (t_j ∧ t_l))_{jl})`,
  are `weakConv_kaplanMeier_censored_marginals` in `Statistics/KaplanMeierLimit.lean`, through
  `prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair` and `covariance_kmInfl`. The limit law
  itself is tight with a centered Gaussian coordinate process with the Greenwood kernel
  (`weakConv_kaplanMeier_censored_gaussianProcess` in
  `Statistics/DeltaMethodLimitProcess.lean`), hence the unique such tight law on `ℓ^∞(ℝ)`
  (`eq_of_isCenteredGaussianProcess_coord`); the pathwise integral form is not formalized.
* The identification of the Nelson–Aalen limit with the law on `ℓ^∞(ℝ)` of a version of
  `𝔹 ∘ C`. `Statistics/DeltaMethodLimitProcess.lean` shows that the limit law is tight with
  a centered Gaussian coordinate process with kernel `C(s ∧ t)`
  (`weakConv_nelsonAalen_censored_gaussianProcess`), hence the unique such tight law
  (`eq_of_isCenteredGaussianProcess_coord`), and that its finite-dimensional laws are those
  of `𝔹 ∘ C` for every pre-Brownian motion `𝔹` (`map_coordVec_eq_brownian_naVar`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Elementary bounds -/

private theorem integrable_of_abs_le_covKM {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {c : ℝ} (h : ∀ x, |f x| ≤ c) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable c
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

private theorem abs_mul_le_covKM {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem abs_ite_one_le_covKM (p : Prop) [Decidable p] :
    |(if p then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp

/-! ### The law of the uncensored times and the hazard jumps -/

section Hazard

variable (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P] (τ : ℝ)

omit [IsProbabilityMeasure P] in
/-- `ν_τ` does not charge `(τ, ∞)`. -/
theorem censUncMeasure_Ioi : censUncMeasure P τ (Ioi τ) = 0 := by
  rw [censUncMeasure, Measure.map_apply measurable_fst measurableSet_Ioi,
    Measure.restrict_apply (measurable_fst measurableSet_Ioi)]
  have : Prod.fst ⁻¹' Ioi τ ∩ censUncSet τ = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx =>
      not_le.2 (show τ < x.1 from hx.1) (show x.1 ≤ τ from hx.2.1)
  rw [this, measure_empty]

omit [IsProbabilityMeasure P] in
theorem ae_censUncMeasure_le : ∀ᵐ u ∂censUncMeasure P τ, u ≤ τ :=
  ae_iff.2 (measure_mono_null (fun _ hu => not_le.1 hu) (censUncMeasure_Ioi P τ))

omit [IsProbabilityMeasure P] in
/-- The atoms of `ν_τ`: `ν_τ{u} = P(Z = u, Z ≤ τ, Δ = 1)`. -/
theorem censUncMeasure_real_singleton (u : ℝ) :
    (censUncMeasure P τ).real {u} = P.real (Prod.fst ⁻¹' {u} ∩ censUncSet τ) := by
  rw [measureReal_def, measureReal_def, censUncMeasure,
    Measure.map_apply measurable_fst (measurableSet_singleton u),
    Measure.restrict_apply (measurable_fst (measurableSet_singleton u))]

theorem measurable_censUncMeasure_real_singleton :
    Measurable fun u => (censUncMeasure P τ).real {u} := by
  have e : (fun u => (censUncMeasure P τ).real {u}) = fun u =>
      (censUncMeasure P τ).real (Iic u) - (censUncMeasure P τ).real (Iio u) := funext fun u => by
    rw [show ({u} : Set ℝ) = Iic u \ Iio u from Iic_sdiff_Iio_same.symm,
      measureReal_sdiff Iio_subset_Iic_self measurableSet_Iio]
  rw [e]
  exact (Monotone.measurable fun a b hab => measureReal_mono (Iic_subset_Iic.2 hab)).sub
    (Monotone.measurable fun a b hab => measureReal_mono (Iio_subset_Iio hab))

/-- **The jumps of the cumulative hazard** `ΔΛ(u) = ν_τ{u} / H̄(u ∧ τ)` (of the Nelson–Aalen map of
the population pair stopped at `τ`, `Λ(t) = ∫_{(−∞, t]} dν_τ / H̄`). -/
noncomputable def naJump (u : ℝ) : ℝ :=
  (censUncMeasure P τ).real {u} / (censPair P τ).2 u

theorem measurable_naJump : Measurable (naJump P τ) :=
  (measurable_censUncMeasure_real_singleton P τ).div (measurable_censPair_snd P τ)

omit [IsProbabilityMeasure P] in
/-- `E[1{δ = 1, z ≤ t ∧ τ} f(z)] = ∫_{(−∞, t]} f dν_τ`. -/
theorem integral_ite_censUnc (t : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, (if x.2 = true ∧ x.1 ≤ min t τ then f x.1 else 0) ∂P =
      ∫ u in Iic t, f u ∂censUncMeasure P τ := by
  have e1 : (fun x : ℝ × Bool => if x.2 = true ∧ x.1 ≤ min t τ then f x.1 else 0) =
      (censUncSet (min t τ)).indicator fun x => f x.1 := funext fun x => by
    simp only [indicator, censUncSet, mem_prod, mem_Iic, mem_singleton_iff, and_comm]
  rw [e1, integral_indicator (measurableSet_censUncSet _), censUncMeasure,
    setIntegral_map measurableSet_Iic hf.aestronglyMeasurable measurable_fst.aemeasurable,
    Measure.restrict_restrict (measurable_fst measurableSet_Iic)]
  congr 2
  ext x
  simp only [censUncSet, mem_prod, mem_Iic, mem_singleton_iff, mem_inter_iff, mem_preimage,
    le_min_iff]
  tauto

omit [IsProbabilityMeasure P] in
/-- `E 1{z ≥ a} = P(Z ≥ a)`. -/
theorem integral_ite_le_fst (a : ℝ) :
    ∫ x, (if a ≤ x.1 then (1 : ℝ) else 0) ∂P = P.real (censRiskSet a) := by
  have hind : (fun x : ℝ × Bool => if a ≤ x.1 then (1 : ℝ) else 0) =
      (censRiskSet a).indicator 1 := funext fun x => by
    simp only [indicator, censRiskSet, mem_prod, mem_Ici, mem_univ, and_true, Pi.one_apply]
  rw [hind, integral_indicator_one (measurableSet_censRiskSet _)]

end Hazard

/-! ### Weighted Nelson–Aalen influence functions -/

section Weighted

variable (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P] (τ : ℝ)

/-- **The weighted Nelson–Aalen influence function** `∫_{(−∞, t]} w dφ_·(z, δ)`:
`ψ^w_t(z, δ) = δ 1{z ≤ t ∧ τ} w(z)/H̄(z) − ∫_{(−∞, t]} 1{z ≥ u ∧ τ} w(u)/H̄(u ∧ τ)² dν_τ(u)`.
For `w = 1` it is `naInfl` (`naInflW_one`); for `w = 1/(1 − ΔΛ)` and the factor `−S(t)` it is the
explicit candidate Kaplan–Meier influence function (`kmInfl`). The jump term evaluates `H̄` at
`z ∧ τ`, which is `H̄(z)` since it is used only for `z ≤ t ∧ τ`. -/
noncomputable def naInflW (w : ℝ → ℝ) (t : ℝ) (x : ℝ × Bool) : ℝ :=
  (if x.2 = true ∧ x.1 ≤ min t τ then w x.1 * ((censPair P τ).2 x.1)⁻¹ else 0) -
    ∫ u in Iic t, (if min u τ ≤ x.1 then (1 : ℝ) else 0) *
      (w u * (((censPair P τ).2 u) ^ 2)⁻¹) ∂censUncMeasure P τ

omit [IsProbabilityMeasure P] in
theorem naInflW_one : naInflW P τ (fun _ => 1) = naInfl P τ := by
  funext t x
  simp only [naInflW, naInfl, one_mul]

/-- The weighted variance `∫_{(−∞, t]} w² (1 − ΔΛ) dν_τ / H̄²`, i.e. `∫ w² (1 − ΔΛ) dΛ / H̄`. -/
noncomputable def naVarW (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Iic t, w u ^ 2 * (1 - naJump P τ u) * (((censPair P τ).2 u) ^ 2)⁻¹
    ∂censUncMeasure P τ

/-- **The variance function of the Nelson–Aalen limit** (the book's `C(t)`, p. 530, with the
factor `1 − ΔΛ`): `C(t) = ∫_{(−∞, t]} (1 − ΔΛ) dν_τ / H̄² = ∫_{(−∞, t ∧ τ]} (1 − ΔΛ) dΛ / H̄`. -/
noncomputable def naVar (t : ℝ) : ℝ :=
  ∫ u in Iic t, (1 - naJump P τ u) * (((censPair P τ).2 u) ^ 2)⁻¹ ∂censUncMeasure P τ

omit [IsProbabilityMeasure P] in
theorem naVarW_one : naVarW P τ (fun _ => 1) = naVar P τ := by
  funext t
  simp only [naVarW, naVar, one_pow, one_mul]

variable {w : ℝ → ℝ}

theorem measurable_naInflW_integrand (hw : Measurable w) :
    Measurable fun p : ℝ × ℝ =>
      (if min p.2 τ ≤ p.1 then (1 : ℝ) else 0) * (w p.2 * (((censPair P τ).2 p.2) ^ 2)⁻¹) :=
  (Measurable.ite (measurableSet_le (measurable_snd.min measurable_const) measurable_fst)
    measurable_const measurable_const).mul
    ((hw.comp measurable_snd).mul
      (((measurable_censPair_snd P τ).comp measurable_snd).pow_const 2).inv)

theorem measurable_naInflW_jump (hw : Measurable w) (t : ℝ) :
    Measurable fun x : ℝ × Bool =>
      if x.2 = true ∧ x.1 ≤ min t τ then w x.1 * ((censPair P τ).2 x.1)⁻¹ else 0 :=
  Measurable.ite (((measurableSet_singleton true).preimage measurable_snd).inter
      (measurableSet_le measurable_fst measurable_const))
    ((hw.comp measurable_fst).mul ((measurable_censPair_snd P τ).comp measurable_fst).inv)
    measurable_const

theorem measurable_naInflW_comp (hw : Measurable w) (t : ℝ) :
    Measurable fun z : ℝ => ∫ u in Iic t, (if min u τ ≤ z then (1 : ℝ) else 0) *
      (w u * (((censPair P τ).2 u) ^ 2)⁻¹) ∂censUncMeasure P τ :=
  ((measurable_naInflW_integrand P τ hw).stronglyMeasurable.integral_prod_right'
    (ν := (censUncMeasure P τ).restrict (Iic t))).measurable

theorem measurable_naInflW (hw : Measurable w) (t : ℝ) : Measurable (naInflW P τ w t) :=
  (measurable_naInflW_jump P τ hw t).sub ((measurable_naInflW_comp P τ hw t).comp measurable_fst)

variable {P τ} (hτ : 0 < P.real (censRiskSet τ)) {C : ℝ}
include hτ

theorem abs_inv_censPair_snd_le (u : ℝ) :
    |((censPair P τ).2 u)⁻¹| ≤ (P.real (censRiskSet τ))⁻¹ := by
  rw [abs_inv, abs_of_pos (censPair_snd_pos hτ _)]
  exact inv_anti₀ hτ (le_stopLInf_censAtRisk P τ _)

theorem abs_inv_cube_censPair_snd_le (u : ℝ) :
    |(((censPair P τ).2 u) ^ 3)⁻¹| ≤ (P.real (censRiskSet τ))⁻¹ ^ 3 := by
  rw [abs_inv, abs_pow, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hτ.le (censPair_hB u) 3)

theorem abs_naInflW_integrand_le (hC : ∀ u, |w u| ≤ C) (z u : ℝ) :
    |(if min u τ ≤ z then (1 : ℝ) else 0) * (w u * (((censPair P τ).2 u) ^ 2)⁻¹)| ≤
      1 * (C * (P.real (censRiskSet τ))⁻¹ ^ 2) :=
  abs_mul_le_covKM (abs_ite_one_le_covKM _)
    (abs_mul_le_covKM (hC u) (abs_inv_sq_censPair_snd_le hτ u))

theorem abs_naInflW_jump_le (hC : ∀ u, |w u| ≤ C) (t : ℝ) (x : ℝ × Bool) :
    |(if x.2 = true ∧ x.1 ≤ min t τ then w x.1 * ((censPair P τ).2 x.1)⁻¹ else 0)| ≤
      C * (P.real (censRiskSet τ))⁻¹ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  split_ifs
  · exact abs_mul_le_covKM (hC _) (abs_inv_censPair_snd_le hτ _)
  · rw [abs_zero]; exact mul_nonneg hC0 (inv_nonneg.2 hτ.le)

theorem abs_naInflW_comp_le (hC : ∀ u, |w u| ≤ C) (t z : ℝ) :
    |∫ u in Iic t, (if min u τ ≤ z then (1 : ℝ) else 0) *
      (w u * (((censPair P τ).2 u) ^ 2)⁻¹) ∂censUncMeasure P τ| ≤
      1 * (C * (P.real (censRiskSet τ))⁻¹ ^ 2) *
        ((censUncMeasure P τ).restrict (Iic t)).real univ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs]; exact abs_naInflW_integrand_le hτ hC z u)

theorem abs_naInflW_le (hC : ∀ u, |w u| ≤ C) (t : ℝ) (x : ℝ × Bool) :
    |naInflW P τ w t x| ≤ C * (P.real (censRiskSet τ))⁻¹ +
      1 * (C * (P.real (censRiskSet τ))⁻¹ ^ 2) *
        ((censUncMeasure P τ).restrict (Iic t)).real univ :=
  (abs_sub _ _).trans (add_le_add (abs_naInflW_jump_le hτ hC t x)
    (abs_naInflW_comp_le hτ hC t x.1))

theorem memLp_naInflW (hw : Measurable w) (hC : ∀ u, |w u| ≤ C) (t : ℝ) :
    MemLp (naInflW P τ w t) 2 P :=
  MemLp.of_bound (measurable_naInflW P τ hw t).aestronglyMeasurable _
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_naInflW_le hτ hC t x)

omit hτ in
/-- `E 1{z ≥ u ∧ τ} = H̄(u ∧ τ)`. -/
theorem integral_ite_le_fst_censPair (u : ℝ) :
    ∫ x, (if min u τ ≤ x.1 then (1 : ℝ) else 0) ∂P = (censPair P τ).2 u := by
  rw [integral_ite_le_fst, censPair_snd_apply]

/-- **The weighted influence functions are centered**: `P ψ^w_t = 0` (Fubini). -/
theorem integral_naInflW (hw : Measurable w) (hC : ∀ u, |w u| ≤ C) (t : ℝ) :
    ∫ x, naInflW P τ w t x ∂P = 0 := by
  set μ := (censUncMeasure P τ).restrict (Iic t) with hμ
  set g : ℝ × ℝ → ℝ := fun p => (if min p.2 τ ≤ p.1 then (1 : ℝ) else 0) *
    (w p.2 * (((censPair P τ).2 p.2) ^ 2)⁻¹) with hg
  have hgm : Measurable g := measurable_naInflW_integrand P τ hw
  have i1 := integrable_of_abs_le_covKM (μ := P) (measurable_naInflW_jump P τ hw t)
    (abs_naInflW_jump_le hτ hC t)
  have i2 : Integrable (fun x : ℝ × Bool => ∫ u, g (x.1, u) ∂μ) P :=
    integrable_of_abs_le_covKM ((measurable_naInflW_comp P τ hw t).comp measurable_fst)
      (fun x => abs_naInflW_comp_le hτ hC t x.1)
  have hGi : Integrable (uncurry fun (x : ℝ × Bool) (u : ℝ) => g (x.1, u)) (P.prod μ) :=
    integrable_of_abs_le_covKM (hgm.comp (measurable_fst.fst.prodMk measurable_snd))
      fun p => abs_naInflW_integrand_le hτ hC p.1.1 p.2
  rw [show (∫ x, naInflW P τ w t x ∂P) = ∫ x, ((if x.2 = true ∧ x.1 ≤ min t τ then
      w x.1 * ((censPair P τ).2 x.1)⁻¹ else 0) - ∫ u, g (x.1, u) ∂μ) ∂P from rfl,
    integral_sub i1 i2, sub_eq_zero,
    integral_ite_censUnc P τ t (f := fun z => w z * ((censPair P τ).2 z)⁻¹)
      (hw.mul (measurable_censPair_snd P τ).inv),
    integral_integral_swap (f := fun (x : ℝ × Bool) (u : ℝ) => g (x.1, u)) hGi]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hg]
  rw [integral_mul_const, integral_ite_le_fst_censPair]
  have h0 := (censPair_snd_pos hτ u).ne'
  field_simp

omit [IsProbabilityMeasure P] hτ in
/-- **The martingale property**, pointwise: for `s ≤ t`, `ψ^w_s · (ψ^w_t − ψ^w_s) =
−c_s (ψ^w_t − ψ^w_s)` with `c_s = ∫_{(−∞, s]} w dν_τ / H̄²` (the increment vanishes if `z ≤ s ∧ τ`,
and `ψ^w_s = −c_s` otherwise). -/
theorem naInflW_mul_sub_eq {s t : ℝ} (hst : s ≤ t) (x : ℝ × Bool) :
    naInflW P τ w s x * (naInflW P τ w t x - naInflW P τ w s x) =
      -(∫ u in Iic s, w u * (((censPair P τ).2 u) ^ 2)⁻¹ ∂censUncMeasure P τ) *
        (naInflW P τ w t x - naInflW P τ w s x) := by
  by_cases hz : x.1 ≤ min s τ
  · have hzt : x.1 ≤ min t τ := hz.trans (min_le_min_right τ hst)
    have hI : ∫ u in Iic t, (if min u τ ≤ x.1 then (1 : ℝ) else 0) *
          (w u * (((censPair P τ).2 u) ^ 2)⁻¹) ∂censUncMeasure P τ =
        ∫ u in Iic s, (if min u τ ≤ x.1 then (1 : ℝ) else 0) *
          (w u * (((censPair P τ).2 u) ^ 2)⁻¹) ∂censUncMeasure P τ := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
      refine integral_congr_ae ((ae_censUncMeasure_le P τ).mono fun u hu => ?_)
      simp only [indicator_apply, mem_Iic, min_eq_left hu]
      by_cases hux : u ≤ x.1
      · have hus : u ≤ s := hux.trans (hz.trans (min_le_left _ _))
        simp [hux, hus, hus.trans hst]
      · simp [hux]
    have h0 : naInflW P τ w t x - naInflW P τ w s x = 0 := by
      simp only [naInflW]
      rw [hI]
      by_cases hd : x.2 = true
      · simp [hd, hz, hzt]
      · simp [hd]
    rw [h0, mul_zero, mul_zero]
  · have hs : naInflW P τ w s x =
        -(∫ u in Iic s, w u * (((censPair P τ).2 u) ^ 2)⁻¹ ∂censUncMeasure P τ) := by
      simp only [naInflW]
      have hnc : ¬ (x.2 = true ∧ x.1 ≤ min s τ) := fun h => hz h.2
      simp only [hnc, ↓reduceIte, zero_sub, neg_inj]
      refine setIntegral_congr_fun measurableSet_Iic fun u hu => ?_
      have : min u τ ≤ x.1 := (min_le_min_right τ (show u ≤ s from hu)).trans (not_le.1 hz).le
      simp only [this, ↓reduceIte, one_mul]
    rw [hs]

/-- For `s ≤ t`, `E ψ^w_s ψ^w_t = E (ψ^w_s)²`. -/
theorem integral_naInflW_mul_of_le (hw : Measurable w) (hC : ∀ u, |w u| ≤ C) {s t : ℝ}
    (hst : s ≤ t) :
    ∫ x, naInflW P τ w s x * naInflW P τ w t x ∂P = ∫ x, naInflW P τ w s x ^ 2 ∂P := by
  have hs2 := memLp_naInflW hτ hw hC s
  have ht2 := memLp_naInflW hτ hw hC t
  set c := ∫ u in Iic s, w u * (((censPair P τ).2 u) ^ 2)⁻¹ ∂censUncMeasure P τ
  have e : ∀ x, naInflW P τ w s x * naInflW P τ w t x =
      naInflW P τ w s x ^ 2 + -c * (naInflW P τ w t x - naInflW P τ w s x) := fun x => by
    rw [← naInflW_mul_sub_eq hst x]; ring
  have iD : Integrable (fun x => -c * (naInflW P τ w t x - naInflW P τ w s x)) P :=
    ((ht2.integrable one_le_two).sub (hs2.integrable one_le_two)).const_mul _
  simp_rw [e]
  rw [integral_add hs2.integrable_sq iD, integral_const_mul,
    integral_sub (ht2.integrable one_le_two) (hs2.integrable one_le_two),
    integral_naInflW hτ hw hC, integral_naInflW hτ hw hC, sub_self, mul_zero, add_zero]

/-- **The covariance of the weighted influence functions is a function of `s ∧ t`**:
`cov(ψ^w_s, ψ^w_t) = E (ψ^w_{s ∧ t})²`. -/
theorem covariance_naInflW_eq (hw : Measurable w) (hC : ∀ u, |w u| ≤ C) (s t : ℝ) :
    cov[naInflW P τ w s, naInflW P τ w t; P] = ∫ x, naInflW P τ w (min s t) x ^ 2 ∂P := by
  have key : ∀ s t : ℝ, s ≤ t →
      cov[naInflW P τ w s, naInflW P τ w t; P] = ∫ x, naInflW P τ w s x ^ 2 ∂P :=
    fun s t hst => by
      simp only [covariance, integral_naInflW hτ hw hC, sub_zero]
      exact integral_naInflW_mul_of_le hτ hw hC hst
  rcases le_total s t with h | h
  · rw [min_eq_left h]; exact key s t h
  · rw [min_eq_right h, covariance_comm]; exact key t s h

/-- **The variance of the weighted influence function**:
`E (ψ^w_t)² = ∫_{(−∞, t]} w² (1 − ΔΛ) dν_τ / H̄²` (`naVarW`). Proof: expand the square;
`E a² = ∫ w²/H̄² dν_τ` for the jump part `a`, and Fubini turns `E ab` and `E b²` into integrals
over `ν_τ ⊗ ν_τ` whose difference `E b² − 2 E ab` is minus the diagonal term
`∫∫_{u = v} w²/H̄³ = ∫ w² ΔΛ / H̄² dν_τ`. -/
theorem integral_naInflW_sq (hw : Measurable w) (hC : ∀ u, |w u| ≤ C) (t : ℝ) :
    ∫ x, naInflW P τ w t x ^ 2 ∂P = naVarW P τ w t := by
  classical
  set ν := censUncMeasure P τ with hνdef
  set μ := ν.restrict (Iic t) with hμ
  set H : ℝ → ℝ := ⇑(censPair P τ).2 with hH
  set δ := P.real (censRiskSet τ) with hδ
  have hHpos : ∀ u, 0 < H u := censPair_snd_pos hτ
  have hHm : Measurable H := measurable_censPair_snd P τ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set k : ℝ → ℝ := fun u => w u * (H u ^ 2)⁻¹ with hk
  have hkm : Measurable k := hw.mul (hHm.pow_const 2).inv
  have hkb : ∀ u, |k u| ≤ C * δ⁻¹ ^ 2 := fun u =>
    abs_mul_le_covKM (hC u) (abs_inv_sq_censPair_snd_le hτ u)
  set v : ℝ → ℝ := fun u => w u * (H u)⁻¹ with hv
  have hvm : Measurable v := hw.mul hHm.inv
  have hvb : ∀ u, |v u| ≤ C * δ⁻¹ := fun u =>
    abs_mul_le_covKM (hC u) (abs_inv_censPair_snd_le hτ u)
  set g : ℝ × ℝ → ℝ := fun p => (if min p.2 τ ≤ p.1 then (1 : ℝ) else 0) * k p.2 with hg
  have hgm : Measurable g := measurable_naInflW_integrand P τ hw
  have hgb : ∀ p, |g p| ≤ 1 * (C * δ⁻¹ ^ 2) := fun p =>
    abs_naInflW_integrand_le hτ hC p.1 p.2
  set a : ℝ × Bool → ℝ := fun x => if x.2 = true ∧ x.1 ≤ min t τ then v x.1 else 0 with ha
  have ham : Measurable a := measurable_naInflW_jump P τ hw t
  have hab : ∀ x, |a x| ≤ C * δ⁻¹ := abs_naInflW_jump_le hτ hC t
  set B : ℝ → ℝ := fun z => ∫ u, g (z, u) ∂μ with hB
  have hBm : Measurable B := measurable_naInflW_comp P τ hw t
  have hBb : ∀ z, |B z| ≤ 1 * (C * δ⁻¹ ^ 2) * μ.real univ := abs_naInflW_comp_le hτ hC t
  have hψ : ∀ x, naInflW P τ w t x = a x - B x.1 := fun x => rfl
  -- integrability on `P`
  have iaa : Integrable (fun x => a x * a x) P :=
    integrable_of_abs_le_covKM (ham.mul ham) fun x => abs_mul_le_covKM (hab x) (hab x)
  have iaB : Integrable (fun x => a x * B x.1) P :=
    integrable_of_abs_le_covKM (ham.mul (hBm.comp measurable_fst)) fun x =>
      abs_mul_le_covKM (hab x) (hBb x.1)
  have iBB : Integrable (fun x => B x.1 * B x.1) P :=
    integrable_of_abs_le_covKM ((hBm.comp measurable_fst).mul (hBm.comp measurable_fst))
      fun x => abs_mul_le_covKM (hBb x.1) (hBb x.1)
  have hexp : ∀ x, naInflW P τ w t x ^ 2 = a x * a x - 2 * (a x * B x.1) + B x.1 * B x.1 :=
    fun x => by rw [hψ]; ring
  have i2 : Integrable (fun x => 2 * (a x * B x.1)) P := iaB.const_mul 2
  have i12 : Integrable (fun x => a x * a x - 2 * (a x * B x.1)) P := iaa.sub i2
  simp_rw [hexp]
  rw [integral_add i12 iBB, integral_sub iaa i2, integral_const_mul]
  -- the jump part
  have T1 : ∫ x, a x * a x ∂P = ∫ u, v u * v u ∂μ := by
    refine Eq.trans ?_ (integral_ite_censUnc P τ t (f := fun u => v u * v u) (hvm.mul hvm))
    congr 1
    funext x
    simp only [ha]
    split_ifs <;> simp
  -- the functions on `ν_τ ⊗ ν_τ`
  set F : ℝ × ℝ → ℝ := fun p => (if p.2 ≤ p.1 then (1 : ℝ) else 0) * (v p.1 * k p.2) with hF
  have hFm : Measurable F :=
    (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
      measurable_const).mul ((hvm.comp measurable_fst).mul (hkm.comp measurable_snd))
  have hFb : ∀ p, |F p| ≤ 1 * (C * δ⁻¹ * (C * δ⁻¹ ^ 2)) := fun p =>
    abs_mul_le_covKM (abs_ite_one_le_covKM _) (abs_mul_le_covKM (hvb _) (hkb _))
  have iF : Integrable F (μ.prod μ) := integrable_of_abs_le_covKM hFm hFb
  have iFs : Integrable (fun p => F p.swap) (μ.prod μ) :=
    integrable_of_abs_le_covKM (hFm.comp measurable_swap) fun p => hFb _
  set D : ℝ × ℝ → ℝ := fun p => (if p.1 = p.2 then (1 : ℝ) else 0) *
    (w p.1 ^ 2 * (H p.1 ^ 3)⁻¹) with hD
  have hDm : Measurable D :=
    (Measurable.ite (measurableSet_diagonal (α := ℝ)) measurable_const measurable_const).mul
      ((hw.comp measurable_fst).pow_const 2 |>.mul ((hHm.comp measurable_fst).pow_const 3).inv)
  have hDb : ∀ p, |D p| ≤ 1 * (C ^ 2 * δ⁻¹ ^ 3) := fun p =>
    abs_mul_le_covKM (abs_ite_one_le_covKM _) (abs_mul_le_covKM
      (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2)
      (abs_inv_cube_censPair_snd_le hτ _))
  have iD : Integrable D (μ.prod μ) := integrable_of_abs_le_covKM hDm hDb
  have hae2 : ∀ᵐ p ∂μ.prod μ, p.2 ≤ τ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (ae_censUncMeasure_le P τ))
  -- the cross term
  have T2 : ∫ x, a x * B x.1 ∂P = ∫ p, F p ∂μ.prod μ := by
    have e : (fun x => a x * B x.1) = fun x =>
        if x.2 = true ∧ x.1 ≤ min t τ then v x.1 * B x.1 else 0 := funext fun x => by
      simp only [ha]; split_ifs <;> simp
    rw [e]
    have iFab : Integrable (fun p : ℝ × ℝ => v p.1 * g p) (μ.prod μ) :=
      integrable_of_abs_le_covKM ((hvm.comp measurable_fst).mul hgm) fun p =>
        abs_mul_le_covKM (hvb _) (hgb _)
    have h1 : ∫ u, v u * B u ∂μ = ∫ p, v p.1 * g p ∂μ.prod μ := by
      rw [integral_prod _ iFab]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hB]
      rw [integral_const_mul]
    refine (integral_ite_censUnc P τ t (f := fun z => v z * B z) (hvm.mul hBm)).trans
      (h1.trans ?_)
    refine integral_congr_ae (hae2.mono fun p hp => ?_)
    simp only [hg, hF, min_eq_left hp]
    ring
  -- the square of the compensator
  have hmax : ∀ u v' : ℝ, max (min u τ) (min v' τ) = min (max u v') τ := fun u v' =>
    (Monotone.map_max (f := fun a => min a τ) fun a b h => min_le_min_right τ h).symm
  have hind : ∀ z u v' : ℝ, g (z, u) * g (z, v') =
      (if min (max u v') τ ≤ z then (1 : ℝ) else 0) * (k u * k v') := fun z u v' => by
    rw [← hmax]
    simp only [hg]
    by_cases h1 : min u τ ≤ z <;> by_cases h2 : min v' τ ≤ z <;>
      simp only [h1, h2, max_le_iff, and_self, and_true, and_false,
        ↓reduceIte, one_mul, zero_mul, mul_zero]
  have T3 : ∫ x, B x.1 * B x.1 ∂P = ∫ p, H (max p.1 p.2) * (k p.1 * k p.2) ∂μ.prod μ := by
    have e : ∀ z, B z * B z = ∫ p, g (z, p.1) * g (z, p.2) ∂μ.prod μ := fun z =>
      (integral_prod_mul (fun u => g (z, u)) (fun u => g (z, u))).symm
    simp_rw [e]
    have hint : Integrable (uncurry fun (x : ℝ × Bool) (p : ℝ × ℝ) =>
        g (x.1, p.1) * g (x.1, p.2)) (P.prod (μ.prod μ)) :=
      integrable_of_abs_le_covKM
        ((hgm.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
          (hgm.comp (measurable_fst.fst.prodMk measurable_snd.snd)))
        fun q => abs_mul_le_covKM (hgb _) (hgb _)
    rw [integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hind]
    rw [integral_mul_const, integral_ite_le_fst_censPair]
  -- the pointwise identity on `ν_τ ⊗ ν_τ`
  have hpt : ∀ p : ℝ × ℝ, H (max p.1 p.2) * (k p.1 * k p.2) = F p + F p.swap - D p := by
    rintro ⟨u, v'⟩
    have hu := (hHpos u).ne'
    have hv' := (hHpos v').ne'
    rcases lt_trichotomy u v' with h | rfl | h
    · simp only [hF, hD, hk, hv, Prod.swap, max_eq_right h.le, not_le.2 h,
        h.le, h.ne, ↓reduceIte]
      field_simp
      ring
    · simp only [hF, hD, hk, hv, Prod.swap, max_self, le_refl, ↓reduceIte]
      field_simp
      ring
    · simp only [hF, hD, hk, hv, Prod.swap, max_eq_left h.le, not_le.2 h,
        h.le, h.ne', ↓reduceIte]
      field_simp
      ring
  have T3' : ∫ p, H (max p.1 p.2) * (k p.1 * k p.2) ∂μ.prod μ =
      2 * ∫ p, F p ∂μ.prod μ - ∫ p, D p ∂μ.prod μ := by
    have iFF : Integrable (fun p => F p + F p.swap) (μ.prod μ) := iF.add iFs
    simp_rw [hpt]
    rw [integral_sub iFF iD, integral_add iF iFs,
      integral_prod_swap (μ := μ) (ν := μ) F]
    ring
  rw [T1, T2, T3, T3', integral_prod D iD]
  -- the diagonal term
  have iDi : Integrable (fun u => ∫ v', D (u, v') ∂μ) μ := iD.integral_prod_left
  have ivv : Integrable (fun u => v u * v u) μ :=
    integrable_of_abs_le_covKM (hvm.mul hvm) fun u => abs_mul_le_covKM (hvb u) (hvb u)
  have hfin : ∫ u, v u * v u ∂μ - 2 * ∫ p, F p ∂μ.prod μ +
      (2 * ∫ p, F p ∂μ.prod μ - ∫ u, ∫ v', D (u, v') ∂μ ∂μ) =
      ∫ u, (v u * v u - ∫ v', D (u, v') ∂μ) ∂μ := by
    rw [integral_sub ivv iDi]; ring
  rw [hfin, naVarW]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun u hu => ?_)
  have hdiag : ∫ v', D (u, v') ∂μ = w u ^ 2 * (H u ^ 3)⁻¹ * ν.real {u} := by
    have e : (fun v' => D (u, v')) =
        fun v' => ({u} : Set ℝ).indicator 1 v' * (w u ^ 2 * (H u ^ 3)⁻¹) := funext fun v' => by
      simp only [hD, indicator, mem_singleton_iff, Pi.one_apply, eq_comm]
    rw [e, integral_mul_const, integral_indicator_one (measurableSet_singleton u), mul_comm,
      measureReal_def, measureReal_def, hμ, Measure.restrict_apply (measurableSet_singleton u),
      inter_eq_left.2 (singleton_subset_iff.2 hu)]
  show v u * v u - ∫ v', D (u, v') ∂μ =
    w u ^ 2 * (1 - naJump P τ u) * (((censPair P τ).2 u) ^ 2)⁻¹
  rw [hdiag, naJump]
  have h0 := (hHpos u).ne'
  simp only [hv, hH] at h0 ⊢
  field_simp
  ring

/-- **The closed-form covariance of the weighted influence functions**:
`cov(ψ^w_s, ψ^w_t) = ∫_{(−∞, s ∧ t]} w² (1 − ΔΛ) dν_τ / H̄²`. -/
theorem covariance_naInflW (hw : Measurable w) (hC : ∀ u, |w u| ≤ C) (s t : ℝ) :
    cov[naInflW P τ w s, naInflW P τ w t; P] = naVarW P τ w (min s t) := by
  rw [covariance_naInflW_eq hτ hw hC, integral_naInflW_sq hτ hw hC]

end Weighted

/-! ### Example 3.10.20: the closed-form Nelson–Aalen covariance -/

section NelsonAalen

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}
  (hτ : 0 < P.real (censRiskSet τ))
include hτ

/-- **The covariance of the Nelson–Aalen influence functions** (Example 3.10.20, p. 530):
`cov(φ_s, φ_t) = C(s ∧ t)` with `C(t) = ∫_{(−∞, t]} (1 − ΔΛ) dν_τ / H̄²` (`naVar`), for any law
of `(Z, Δ)` with `H̄(τ) > 0` (atoms and ties allowed). -/
theorem covariance_naInfl (s t : ℝ) :
    cov[naInfl P τ s, naInfl P τ t; P] = naVar P τ (min s t) := by
  have h := covariance_naInflW hτ (w := fun _ => (1 : ℝ)) (C := 1) measurable_const
    (fun _ => by simp) s t
  rwa [naInflW_one, naVarW_one] at h

/-- `var φ_t = C(t)`. -/
theorem variance_naInfl (t : ℝ) : Var[naInfl P τ t; P] = naVar P τ t := by
  rw [← covariance_self (measurable_naInfl t).aemeasurable, covariance_naInfl hτ, min_self]

/-- **Example 3.10.20 (Nelson–Aalen), the finite-dimensional laws in closed form**: under the
hypotheses of `weakConv_nelsonAalen_censored_marginals`, `(Z(t_1), …, Z(t_k))` is
`N(0, (C(t_j ∧ t_l))_{jl})` with `C(t) = ∫_{(−∞, t]} (1 − ΔΛ) dν_τ / H̄²` (`naVar`): the limit is
`𝔹 ∘ C` in law at the level of marginals, `𝔹` a standard Brownian motion. -/
theorem weakConv_nelsonAalen_censored_marginals_naVar [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ))) atTop
        (L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2)) ∧
      ∀ k (t : Fin k → ℝ),
        (L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2)).map (coordVec t) =
          multivariateGaussian 0 (Matrix.of fun j l => naVar P τ (min (t j) (t l))) := by
  obtain ⟨L, hL, hconv, hNA, hmarg⟩ := weakConv_nelsonAalen_censored_marginals P hτ
  refine ⟨L, hL, hconv, hNA, fun k t => ?_⟩
  rw [hmarg k t]
  congr 1
  ext j l
  rw [empiricalCovMatrix_canonLaw_apply P (fun j => measurable_naInfl (t j)) j l,
    Matrix.of_apply, covariance_naInfl hτ]

end NelsonAalen

/-! ### Example 3.10.33: the Kaplan–Meier influence functions and the Greenwood covariance -/

section KaplanMeierCov

variable (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P] (τ : ℝ)

/-- The Kaplan–Meier weight `1/(1 − ΔΛ(u))` (`0` where `ΔΛ(u) = 1`). -/
noncomputable def kmWeight (u : ℝ) : ℝ := (1 - naJump P τ u)⁻¹

/-- **The Kaplan–Meier influence function**
`κ_t = −S(t) ∫_{(−∞, t]} (1 − ΔΛ)⁻¹ dφ_·`, i.e. `−S(t) ψ^w_t` with `w = 1/(1 − ΔΛ)`, where
`S = φ(−Λ)` is the Kaplan–Meier map at the population pair stopped at `τ` (p. 540). The
derivative of `kaplanMeierMap` at the empirical pair is `n⁻¹ Σ_i κ_t(Z_i, Δ_i)`
(`prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair` in `Statistics/KaplanMeierLimit.lean`; for
every sample if `ΔΛ(τ) ≠ 1`, almost surely otherwise). -/
noncomputable def kmInfl (t : ℝ) (x : ℝ × Bool) : ℝ :=
  -kaplanMeierMap (censPair P τ) t * naInflW P τ (kmWeight P τ) t x

/-- **The Greenwood integral**
`∫_{(−∞, t]} dν_τ / ((1 − ΔΛ) H̄²) = ∫_{(−∞, t ∧ τ]} dΛ / ((1 − ΔΛ) H̄)`
(p. 540; the integrand is `0` where `ΔΛ = 1`). -/
noncomputable def greenwoodInt (t : ℝ) : ℝ :=
  ∫ u in Iic t, (1 - naJump P τ u)⁻¹ * (((censPair P τ).2 u) ^ 2)⁻¹ ∂censUncMeasure P τ

theorem measurable_kmWeight : Measurable (kmWeight P τ) :=
  (measurable_const.sub (measurable_naJump P τ)).inv

variable {P τ} (hτ : 0 < P.real (censRiskSet τ))
include hτ

/-- Strictly before `τ` the hazard jumps stay below `1 − H̄(τ)`, so the Kaplan–Meier weight is
bounded: `|1/(1 − ΔΛ(u))| ≤ 1/H̄(τ) + |1/(1 − ΔΛ(τ))|`. -/
theorem abs_kmWeight_le (u : ℝ) :
    |kmWeight P τ u| ≤ (P.real (censRiskSet τ))⁻¹ + |kmWeight P τ τ| := by
  set δ := P.real (censRiskSet τ) with hδ
  have hδ1 : δ ≤ 1 := measureReal_le_one
  rcases lt_trichotomy u τ with h | rfl | h
  · have hHu : (censPair P τ).2 u = P.real (censRiskSet u) := by
      rw [censPair_snd_apply, min_eq_left h.le]
    have hat : (censUncMeasure P τ).real {u} + δ ≤ P.real (censRiskSet u) := by
      rw [censUncMeasure_real_singleton, hδ, ← measureReal_union
        (Set.disjoint_left.2 fun x hx hx' => by
          have h1 : x.1 = u := hx.1
          have h2 : τ ≤ x.1 := hx'.1
          linarith) (measurableSet_censRiskSet τ)]
      exact measureReal_mono (union_subset (fun x hx => ⟨show u ≤ x.1 from (hx.1 : x.1 = u).ge,
        mem_univ _⟩) fun x hx => ⟨show u ≤ x.1 from h.le.trans hx.1, mem_univ _⟩)
    have hHpos : 0 < P.real (censRiskSet u) := by
      have := measureReal_nonneg (μ := censUncMeasure P τ) (s := {u}); linarith
    have hH1 : P.real (censRiskSet u) ≤ 1 := measureReal_le_one
    have hj : δ ≤ 1 - naJump P τ u := by
      rw [naJump, hHu, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hHpos]
      nlinarith
    rw [kmWeight, abs_inv, abs_of_pos (hτ.trans_le hj)]
    exact (inv_anti₀ hτ hj).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact le_add_of_nonneg_left (inv_nonneg.2 hτ.le)
  · have h0 : (censUncMeasure P τ).real {u} = 0 := by
      rw [measureReal_def, measure_mono_null (singleton_subset_iff.2 (show u ∈ Ioi τ from h))
        (censUncMeasure_Ioi P τ), ENNReal.toReal_zero]
    rw [kmWeight, naJump, h0, zero_div, sub_zero, inv_one, abs_one]
    exact le_add_of_le_of_nonneg ((one_le_inv₀ hτ).2 hδ1) (abs_nonneg _)

/-- The Kaplan–Meier influence functions are centered. -/
theorem integral_kmInfl (t : ℝ) : ∫ x, kmInfl P τ t x ∂P = 0 := by
  simp only [kmInfl]
  rw [integral_const_mul, integral_naInflW hτ (measurable_kmWeight P τ) (abs_kmWeight_le hτ) t,
    mul_zero]

theorem memLp_kmInfl (t : ℝ) : MemLp (kmInfl P τ t) 2 P :=
  (memLp_naInflW hτ (measurable_kmWeight P τ) (abs_kmWeight_le hτ) t).const_mul _

omit [IsProbabilityMeasure P] hτ in
/-- `w² (1 − ΔΛ) = 1/(1 − ΔΛ)` for `w = 1/(1 − ΔΛ)` (both sides vanish where `ΔΛ = 1`). -/
theorem naVarW_kmWeight (t : ℝ) : naVarW P τ (kmWeight P τ) t = greenwoodInt P τ t := by
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [kmWeight]
  congr 1
  by_cases h : 1 - naJump P τ u = 0
  · rw [h]; simp
  · field_simp

/-- **Example 3.10.33 (Kaplan–Meier), the Greenwood covariance** (p. 540): the influence
functions `κ_t = −S(t) ∫_{(−∞, t]} (1 − ΔΛ)⁻¹ dφ_·` (`kmInfl`) have
covariance
`cov(κ_s, κ_t) = S(s) S(t) ∫_{(−∞, s ∧ t]} dν_τ / ((1 − ΔΛ) H̄²)
  = S(s) S(t) ∫_{(−∞, s ∧ t ∧ τ]} dΛ / ((1 − ΔΛ) H̄)`,
for every law of `(Z, Δ)` with `H̄(τ) > 0` (atoms and ties allowed). It is the covariance of the
finite-dimensional laws of the Kaplan–Meier limit (`weakConv_kaplanMeier_censored_marginals` in
`Statistics/KaplanMeierLimit.lean`). -/
theorem covariance_kmInfl (s t : ℝ) :
    cov[kmInfl P τ s, kmInfl P τ t; P] =
      kaplanMeierMap (censPair P τ) s * kaplanMeierMap (censPair P τ) t *
        greenwoodInt P τ (min s t) := by
  have es : kmInfl P τ s =
      fun x => -kaplanMeierMap (censPair P τ) s * naInflW P τ (kmWeight P τ) s x := rfl
  have et : kmInfl P τ t =
      fun x => -kaplanMeierMap (censPair P τ) t * naInflW P τ (kmWeight P τ) t x := rfl
  rw [es, et, covariance_const_mul_left, covariance_const_mul_right,
    covariance_naInflW hτ (measurable_kmWeight P τ) (abs_kmWeight_le hτ), naVarW_kmWeight]
  ring

end KaplanMeierCov

/-! ### Non-vacuity -/

/-- The law of `(Z, Δ)` with `Z` uniform on `{0, 1}` and no censoring (`Δ = 1`). -/
noncomputable def twoAtomLaw : Measure (ℝ × Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac ((0 : ℝ), true) + Measure.dirac ((1 : ℝ), true))

instance : IsProbabilityMeasure twoAtomLaw := ⟨by
  simp only [twoAtomLaw, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

theorem integral_twoAtomLaw (f : ℝ × Bool → ℝ) :
    ∫ x, f x ∂twoAtomLaw = 2⁻¹ * (f (0, true) + f (1, true)) := by
  rw [twoAtomLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, smul_eq_mul]
  simp [ENNReal.toReal_inv]

theorem measureReal_twoAtomLaw {s : Set (ℝ × Bool)} (hs : MeasurableSet s) :
    twoAtomLaw.real s = 2⁻¹ * (s.indicator 1 (0, true) + s.indicator 1 (1, true)) := by
  rw [← integral_indicator_one hs, integral_twoAtomLaw]

theorem censRiskSet_twoAtomLaw_pos : 0 < twoAtomLaw.real (censRiskSet 1) := by
  rw [measureReal_twoAtomLaw (measurableSet_censRiskSet 1)]
  norm_num [censRiskSet, indicator]

theorem censPair_snd_twoAtomLaw_zero : (censPair twoAtomLaw 1).2 0 = 1 := by
  rw [censPair_snd_apply, min_eq_left zero_le_one,
    measureReal_twoAtomLaw (measurableSet_censRiskSet 0)]
  norm_num [censRiskSet, indicator]

/-- For `twoAtomLaw` and `τ = 1`, `ΔΛ(0) = 1/2`: a hazard atom strictly between `0` and `1`. -/
theorem naJump_twoAtomLaw : naJump twoAtomLaw 1 0 = 1 / 2 := by
  have hν : (censUncMeasure twoAtomLaw 1).real {0} = 1 / 2 := by
    rw [censUncMeasure_real_singleton, measureReal_twoAtomLaw
      ((measurable_fst (measurableSet_singleton 0)).inter (measurableSet_censUncSet 1))]
    norm_num [censUncSet, indicator]
  rw [naJump, hν, censPair_snd_twoAtomLaw_zero, div_one]

/-- **Non-vacuity of `covariance_naInfl`**: for `twoAtomLaw` and `τ = 1`, `C(0) = 1/4`, where the
factor `1 − ΔΛ(0) = 1/2` matters (without it the value would be `1/2`). -/
theorem naVar_twoAtomLaw : naVar twoAtomLaw 1 0 = 1 / 4 := by
  have hf : Measurable fun u => (1 - naJump twoAtomLaw 1 u) *
      (((censPair twoAtomLaw 1).2 u) ^ 2)⁻¹ :=
    (measurable_const.sub (measurable_naJump _ _)).mul
      (((measurable_censPair_snd _ _).pow_const 2).inv)
  rw [naVar]
  refine (integral_ite_censUnc twoAtomLaw 1 0 hf).symm.trans ?_
  rw [integral_twoAtomLaw]
  have hm : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
  simp only [hm, naJump_twoAtomLaw, censPair_snd_twoAtomLaw_zero]
  norm_num

/-- `var φ_0 = 1/4` for `twoAtomLaw` and `τ = 1`: the Nelson–Aalen limit is non-degenerate. -/
theorem variance_naInfl_twoAtomLaw : Var[naInfl twoAtomLaw 1 0; twoAtomLaw] = 1 / 4 := by
  rw [variance_naInfl censRiskSet_twoAtomLaw_pos, naVar_twoAtomLaw]

/-- **Non-vacuity of `covariance_kmInfl`**: for `twoAtomLaw` and `τ = 1` the Greenwood integral
at `0` is `(1/2) · (1 − 1/2)⁻¹ = 1`. -/
theorem greenwoodInt_twoAtomLaw : greenwoodInt twoAtomLaw 1 0 = 1 := by
  have hf : Measurable fun u => (1 - naJump twoAtomLaw 1 u)⁻¹ *
      (((censPair twoAtomLaw 1).2 u) ^ 2)⁻¹ :=
    (measurable_const.sub (measurable_naJump _ _)).inv.mul
      (((measurable_censPair_snd _ _).pow_const 2).inv)
  rw [greenwoodInt]
  refine (integral_ite_censUnc twoAtomLaw 1 0 hf).symm.trans ?_
  rw [integral_twoAtomLaw]
  have hm : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
  simp only [hm, naJump_twoAtomLaw, censPair_snd_twoAtomLaw_zero]
  norm_num

/-- For `twoAtomLaw` and `τ = 1`, `cov(κ_0, κ_0) = S(0)²`. -/
theorem covariance_kmInfl_twoAtomLaw :
    cov[kmInfl twoAtomLaw 1 0, kmInfl twoAtomLaw 1 0; twoAtomLaw] =
      kaplanMeierMap (censPair twoAtomLaw 1) 0 ^ 2 := by
  rw [covariance_kmInfl censRiskSet_twoAtomLaw_pos, min_self, greenwoodInt_twoAtomLaw]
  ring

/-- `weakConv_nelsonAalen_censored_marginals_naVar` and `covariance_kmInfl` apply to a point mass
`δ_{(0, 1)}` and to the uniform law of `Z` on `[−1/2, 1/2]` (uncensored), with `τ = 0`. For the
point mass everything is degenerate: `ΔΛ(0) = 1`, so `C ≡ 0`, and the Kaplan–Meier weight at `0`
is the convention `0⁻¹ = 0`; that instance only exercises this branch. The non-degenerate check
is `twoAtomLaw` above. -/
example : True := by
  let _ : MeasurableSpace (LInf ℝ × LInf ℝ) := borel _
  have _ : BorelSpace (LInf ℝ × LInf ℝ) := ⟨rfl⟩
  have _ := weakConv_nelsonAalen_censored_marginals_naVar (P := Measure.dirac ((0 : ℝ), true))
    censRiskSet_dirac_pos
  have _ := weakConv_nelsonAalen_censored_marginals_naVar
    (P := trimExampleMeasure.prod (Measure.dirac true)) censRiskSet_uniform_pos
  have _ := covariance_kmInfl (P := Measure.dirac ((0 : ℝ), true)) censRiskSet_dirac_pos
  have _ := covariance_kmInfl (P := trimExampleMeasure.prod (Measure.dirac true))
    censRiskSet_uniform_pos
  trivial

end EmpiricalProcess
