/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodExamplesCovKM
import EmpiricalProcess.Statistics.ProductIntegralFormula

/-!
# The Kaplan–Meier limit: the derivative in closed form and the Greenwood marginals

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5 (the product integral, pp. 538–539), Lemma 3.10.32 (p. 539) and Example 3.10.33
(Kaplan–Meier, p. 540), continuing `Statistics/DeltaMethodExamplesCovKM.lean`, where the explicit
influence functions `κ_t = kmInfl P τ t = −S(t) ψ^{1/(1−ΔΛ)}_t` and their Greenwood covariance
(`covariance_kmInfl`) are computed. Here `κ_t` is identified as the influence function of the
derivative of the Kaplan–Meier map, and the finite-dimensional laws of the Kaplan–Meier limit are
derived.

## Setting and notation

`P` is any law of `(Z, Δ)` on `ℝ × Bool` and `τ` a point with `H̄(τ) = P(Z ≥ τ) > 0`; atoms and
ties are allowed. Notation is that of `Statistics/DeltaMethodExamplesCovKM.lean`: `H̄(u ∧ τ)`,
`ν_τ` (the Stieltjes measure of `H^{uc}(· ∧ τ)`), `Λ(t) = ∫_{(−∞, t]} dν_τ / H̄` (the Nelson–Aalen
map of the population pair stopped at `τ`), `ΔΛ = naJump P τ`, `S = φ(−Λ)` (the Kaplan–Meier map
of the population pair, `φ = prodInt`), and `w = 1/(1 − ΔΛ)` (`kmWeight`, read as `0` where
`ΔΛ = 1`). Stieltjes integrals are those of `stieltjesInt` (Mathlib's Stieltjes vector measure of
a function of bounded variation, which gives mass `D(b+) − D(a+)` to `(a, b]`).

## Main declarations

* **Stieltjes calculus** (general; section `StieltjesCalculus`):
  `integral_lsmul_eq_integral_mul_of_density`, its set form and `integral_lsmul_withDensity`
  (if `ν(E) = ∫_E g dμ` for all measurable `E`, then `∫ f dν = ∫ f g dμ` for `f` bounded
  measurable and `g` integrable against the signed measure `μ`); right-continuity and left
  limits of indefinite Stieltjes integrals (`tendsto_stieltjesInt_Iic_nhdsGT`,
  `tendsto_stieltjesInt_Iic_nhdsLT`, `tendsto_stieltjesInt_Iic_atBot`,
  `rightLim_stieltjesInt_Iic`, `leftLim_stieltjesInt_Iic`);
  **the chain rule** `vectorMeasure_stieltjesInt_Iic` and `stieltjesInt_stieltjesInt_Iic`: for
  `G = c₀ + ∫_{(−∞, ·]} g dD`, `dG = g dD`, i.e. `∫_s f dG = ∫_s f g dD`; **the product rule**
  `stieltjesInt_rightLim_add_leftLim`:
  `∫_{(−∞, t]} f(s+) dg + ∫_{(−∞, t]} g(s−) df = f(t+) g(t+) − f(−∞) g(−∞)` for `f`, `g` of
  bounded variation.
* The product integral: `rightLim_prodInt` (right-continuity), `leftLim_prodInt`, and the jump
  formula `prodInt_eq_leftLim_mul`: `φ(A)(t) = φ(A)(t−) (1 + ΔA(t))`; `stieltjesInt_singleton`.
* **Variation of constants** `prodIntDeriv_eq_mul_stieltjesInt`: for `A`, `β` of bounded
  variation and `w` bounded measurable with `φ(A)(s) w(s) = φ(A)(s−)` for `|dβ|`-almost every `s`,
  `φ'_A(β)(t) = φ(A)(t) ∫_{(−∞, t]} w dβ` (the book's `φ(A)(t) ∫ φ(A)(u−)/φ(A)(u) dβ(u)`, without
  dividing by `φ(A)`).
* **Example 3.10.33, the derivative in closed form**:
  `prodIntDeriv_neg_nelsonAalenDeriv_censPair`: for directions `h = (h₁, h₂)` with `h₁` of
  bounded variation and `h₂` regulated,
  `φ'_{−Λ}(−Λ'(h))(t) = S(t) (∫_{(−∞, t]} w (−1/H̄) dh₁ + ∫_{(−∞, t]} w h₂/H̄² dν_τ)`, i.e.
  `−S(t) ∫_{(−∞, t]} (1 − ΔΛ)⁻¹ dΛ'(h)`, provided `ΔΛ(τ) ≠ 1` or `h₂(τ) = Δh₁(τ)`;
  `prodIntDeriv_neg_nelsonAalenDeriv_censPair_self` (it vanishes at the population pair) and
  **`prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair`**: at the empirical pair it is
  `n⁻¹ Σ_i κ_t(Z_i, Δ_i)`.
  Tools: `kaplanMeierMap_mul_kmWeight` (`S(u) w(u) = S(u−)` where `ΔΛ(u) ≠ 1`),
  `vectorMeasure_neg_nelsonAalenMap_singleton` (`d(−Λ){u} = −ΔΛ(u)`),
  `neg_nelsonAalenMap_censPair_apply`, `boundedVariationOn_neg_nelsonAalenMap_censPair`,
  `le_one_sub_naJump_of_lt` (`ΔΛ(u) ≤ 1 − H̄(τ)` for `u < τ`), `naJump_eq_zero_of_lt`,
  `naJump_ne_one`, `censPair_snd_eq_jump`, `stieltjesInt_kmWeight_censEmpPair`.
* The identification device with almost-sure hypotheses: `WeakConv.congr_ae_eventually`,
  `map_eq_of_weakConv_of_linearOn_ae`.
* **Example 3.10.33, the limit law**: **`weakConv_kaplanMeier_censored_marginals`**: for every law
  with `H̄(τ) > 0`, the finite-dimensional laws of the limit of `√n(Ŝ_n − S)` are
  `N(0, (S(t_j) S(t_l) ∫_{(−∞, t_j ∧ t_l]} dν_τ / ((1 − ΔΛ) H̄²))_{jl})` (`greenwoodInt`), the
  Greenwood form of p. 540. Tools: `ae_eq_of_naJump_eq_one`, `censEmpPair_snd_eq_jump`,
  `ae_censEmpPair_snd_eq_jump`, `measurable_kmInfl`.
* Non-vacuity: `naJump_twoAtomLaw_one`, `kaplanMeierMap_twoAtomLaw_zero` (`S(0) = 1/2`) and
  `weakConv_kaplanMeier_censored_marginal_twoAtomLaw`: for `Z` uniform on `{0, 1}`, uncensored,
  `τ = 1` (a case with `ΔΛ(τ) = 1`), the limit at `0` is `N(0, 1/4)`.

## Method

`Y = S G` with `G(t) = ∫_{(−∞, t]} w dβ` solves the linearized Volterra equation
`Y(t) = ∫_{(−∞, t]} S(s−) dβ(s) + ∫_{(−∞, t]} Y(s−) dA(s)` of `prodIntDeriv`: by the product rule
`d(SG) = S dG + G(s−) dS` (`S`, `G` right-continuous), the chain rules `dG = w dβ` and
`dS = S(s−) dA` (from the Volterra equation for `S`), and `S w = S(s−)` `dβ`-almost everywhere;
the uniqueness of bounded regulated solutions (`eq_prodIntDeriv`) gives `φ'_A(β) = S G`. The
chain rule is proved by identifying `dG` on closed intervals (one-sided limits of indefinite
integrals by dominated convergence) and then integrating against it by simple-function
approximation. For `A = −Λ`, `S(u) = S(u−)(1 − ΔΛ(u))`, so `w = 1/(1 − ΔΛ)` works wherever
`ΔΛ < 1`; since `ΔΛ(u) ≤ 1 − H̄(τ) < 1` for `u < τ` and `ΔΛ = 0` after `τ`, only an atom of size `1`
at `τ` can fail. For `β = −Λ'(h)`, `Λ'(h)` is the difference of two indefinite Stieltjes
integrals (`nelsonAalenDeriv_censPair_apply`), so the chain rule evaluates `∫ w dβ`; at the
empirical pair this is `−n⁻¹ Σ_i ψ^w_t(Z_i, Δ_i)`, as in `nelsonAalenDeriv_censEmpPair`. The
marginals then follow as for Nelson–Aalen, through the multivariate central limit theorem and
`map_eq_of_weakConv_of_linearOn_ae`, and `covariance_kmInfl`.

## Deviations from the book and generality

* Only `H̄(τ) = P(Z ≥ τ) > 0` is assumed (the book: `H(τ) < 1`, Example 3.10.20, p. 530, used
  again in Example 3.10.33, p. 540). Under it `ΔΛ(τ) = 1` is possible.
  Then `S(τ) = 0` but the derivative at `t ≥ τ` is `S(τ−) Δβ(τ)`, not `0`, for a general direction;
  the identification with `n⁻¹ Σ_i κ_t(Z_i, Δ_i)` (which is `0` there) holds for the samples with
  `H̄_n(τ) = ΔH_n^{uc}(τ)`, that is almost surely (`ae_censEmpPair_snd_eq_jump`), and the marginal
  theorem uses the almost-sure form of the identification device. When `ΔΛ(τ) ≠ 1` the
  identification holds for every sample.
* The closed form of the derivative is proved for directions with first component of bounded
  variation (which contain the empirical and population pairs), not for all of
  `regLInf × regLInf`.
* The book's two-parameter form `φ(A)(0, u) φ(A)(u, t]` is replaced by `S(t) w(u)`, which avoids
  dividing by `S` (zero after an atom of size `1`).
* Distributions are on all of `ℝ`, stopped at `τ`, as in `Statistics/DeltaMethodExamplesCLT.lean`.

## Open items

* The identification of the Kaplan–Meier limit as a process, `S(t) ∫_{(0, t]} (1 − ΔΛ)⁻¹ dZ`
  with `Z` the Nelson–Aalen limit (p. 540), beyond its finite-dimensional laws: the closed form
  is proved only for directions with `h₁` of bounded variation, and the limit `Z` is not of
  bounded variation. The limit law is tight with a centred Gaussian coordinate process with
  the Greenwood kernel (`weakConv_kaplanMeier_censored_gaussianProcess` in
  `Statistics/DeltaMethodLimitProcess.lean`), hence the unique such tight law on `ℓ^∞(ℝ)`
  (`eq_of_isCenteredGaussianProcess_coord`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Stieltjes calculus: densities, indefinite integrals, the product rule -/

section StieltjesCalculus

section Density

variable {X : Type*} [MeasurableSpace X] {μ ν : VectorMeasure X ℝ}

private theorem vIntegrable_of_abs_le [IsFiniteMeasure μ.variation] {f : X → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) : μ.Integrable f :=
  Integrable.of_bound hf.aestronglyMeasurable c
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hc x)

omit [MeasurableSpace X] in
private theorem abs_indicator_le_of_abs_le {f : X → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    (s : Set X) (x : X) : |s.indicator f x| ≤ c := by
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]; exact hc x
  · rw [indicator_of_notMem hx, abs_zero]; exact (abs_nonneg _).trans (hc x)

/-- **Integrals against a signed measure with a density**: if `ν(E) = ∫_E g dμ` for every
measurable `E`, with `g` integrable against `μ`, then `∫ f dν = ∫ f g dμ` for every bounded
measurable `f`. (`ν` is then `μ.withDensity g`, whose variation is at most `|g| |μ|`, so it has
finite variation.) Proof: for simple `f` by linearity, in general by approximation with uniformly
bounded simple functions and dominated convergence. -/
theorem integral_lsmul_eq_integral_mul_of_density {g : X → ℝ} (hg : μ.Integrable g)
    (hν : ∀ E, MeasurableSet E → ν E = ∫ᵛ x in E, g x ∂• μ) {f : X → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    ∫ᵛ x, f x ∂• ν = ∫ᵛ x, f x * g x ∂• μ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [VectorMeasure.integral_of_isEmpty]
  have hνeq : ν = μ.withDensity g (ContinuousLinearMap.lsmul ℝ ℝ) :=
    VectorMeasure.ext fun E hE => by rw [hν E hE, VectorMeasure.withDensity_apply hg]
  have : IsFiniteMeasure ν.variation := by
    have hle := VectorMeasure.variation_WithDensity_le (μ := μ) (f := g)
      (B := ContinuousLinearMap.lsmul ℝ ℝ)
    rw [VectorMeasure.variation_transpose_lsmul, ← hνeq] at hle
    have : IsFiniteMeasure (μ.variation.withDensity fun x => ‖g x‖ₑ) :=
      isFiniteMeasure_withDensity hg.2.ne
    exact isFiniteMeasure_of_le _ hle
  have hmul : ∀ {u : X → ℝ} {Cu : ℝ}, Measurable u → (∀ x, |u x| ≤ Cu) →
      μ.Integrable fun x => u x * g x := fun {u Cu} hu hCu =>
    Integrable.bdd_mul hg hu.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCu x)
  have key : ∀ φ : SimpleFunc X ℝ, ∫ᵛ x, φ x ∂• ν = ∫ᵛ x, φ x * g x ∂• μ := by
    intro φ
    induction φ using SimpleFunc.induction with
    | @const a s hs =>
      simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, SimpleFunc.const_zero,
        SimpleFunc.coe_zero, piecewise_eq_indicator]
      rw [show s.indicator (Function.const X a) = s.indicator (fun _ => a) from rfl,
        VectorMeasure.integral_indicator_const _ hs, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul, hν _ hs]
      have e : (fun x => s.indicator (fun _ => a) x * g x) =
          s.indicator (fun x => a * g x) := funext fun x => by
        by_cases hx : x ∈ s <;> simp [hx]
      rw [e, VectorMeasure.integral_indicator hs]
      have e2 : (fun x => a * g x) = a • g := rfl
      rw [e2, VectorMeasure.integral_smul, smul_eq_mul]
    | @add φ ψ _ h1 h2 =>
      have hφ := φ.measurable
      have hψ := ψ.measurable
      obtain ⟨Cφ, hCφ⟩ : ∃ C, ∀ x, |φ x| ≤ C := by
        obtain ⟨C, hC⟩ := φ.exists_forall_norm_le
        exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
      obtain ⟨Cψ, hCψ⟩ : ∃ C, ∀ x, |ψ x| ≤ C := by
        obtain ⟨C, hC⟩ := ψ.exists_forall_norm_le
        exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
      simp only [SimpleFunc.coe_add, Pi.add_apply, add_mul]
      rw [VectorMeasure.integral_fun_add (vIntegrable_of_abs_le hφ hCφ)
          (vIntegrable_of_abs_le hψ hCψ),
        VectorMeasure.integral_fun_add (hmul hφ hCφ) (hmul hψ hCψ), h1, h2]
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (Classical.arbitrary _))
  set φ := hf.stronglyMeasurable.approxBounded c with hφ
  have hlim : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (f x)) := fun x =>
    hf.stronglyMeasurable.tendsto_approxBounded_of_norm_le (by
      rw [Real.norm_eq_abs]; exact hc x)
  have hb : ∀ n x, ‖φ n x‖ ≤ c := fun n x =>
    hf.stronglyMeasurable.norm_approxBounded_le hc0 n x
  have t1 : Tendsto (fun n => ∫ᵛ x, φ n x ∂• ν) atTop (𝓝 (∫ᵛ x, f x ∂• ν)) :=
    VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun n => (φ n).measurable.aestronglyMeasurable)
      ⟨c, Eventually.of_forall fun n => Eventually.of_forall fun x => hb n x⟩
      (Eventually.of_forall hlim)
  have t2 : Tendsto (fun n => ∫ᵛ x, φ n x * g x ∂• μ) atTop
      (𝓝 (∫ᵛ x, f x * g x ∂• μ)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun x => c * ‖g x‖)
      (fun n => (φ n).measurable.aestronglyMeasurable.mul hg.1)
      (hg.norm.const_mul c)
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _))
      (Eventually.of_forall fun x => (hlim x).mul_const _)
  simp_rw [key] at t1
  exact tendsto_nhds_unique t1 t2

/-- The set form of `integral_lsmul_eq_integral_mul_of_density`. -/
theorem setIntegral_lsmul_eq_setIntegral_mul_of_density {g : X → ℝ} (hg : μ.Integrable g)
    (hν : ∀ E, MeasurableSet E → ν E = ∫ᵛ x in E, g x ∂• μ) {f : X → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : ∀ x, |f x| ≤ c) {s : Set X} (hs : MeasurableSet s) :
    ∫ᵛ x in s, f x ∂• ν = ∫ᵛ x in s, f x * g x ∂• μ := by
  rw [← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs,
    integral_lsmul_eq_integral_mul_of_density hg hν (hf.indicator hs)
      (abs_indicator_le_of_abs_le hc s)]
  congr 1
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

/-- **Integrals against `μ.withDensity g`**: `∫ f d(g μ) = ∫ f g dμ` for `g` integrable against
the signed measure `μ` and `f` bounded measurable. -/
theorem integral_lsmul_withDensity {g : X → ℝ} (hg : μ.Integrable g) {f : X → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    ∫ᵛ x, f x ∂• (μ.withDensity g (ContinuousLinearMap.lsmul ℝ ℝ)) = ∫ᵛ x, f x * g x ∂• μ :=
  integral_lsmul_eq_integral_mul_of_density hg
    (fun _ _ => VectorMeasure.withDensity_apply hg) hf hc

end Density

variable {D g : ℝ → ℝ} {c : ℝ}

theorem stieltjesInt_eq_integral_indicator (hD : BoundedVariationOn D univ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    stieltjesInt s g D = ∫ᵛ x, s.indicator g x ∂• hD.vectorMeasure := by
  rw [stieltjesInt_of_bv hD, VectorMeasure.integral_indicator hs]

/-- **Right-continuity of indefinite Stieltjes integrals**: `∫_{(−∞, u]} g dD → ∫_{(−∞, t]} g dD`
as `u ↓ t`. -/
theorem tendsto_stieltjesInt_Iic_nhdsGT (hD : BoundedVariationOn D univ) (hg : Measurable g)
    (hc : ∀ x, |g x| ≤ c) (t : ℝ) :
    Tendsto (fun u => stieltjesInt (Iic u) g D) (𝓝[>] t) (𝓝 (stieltjesInt (Iic t) g D)) := by
  have := isFiniteMeasure_variation hD
  simp_rw [stieltjesInt_eq_integral_indicator hD measurableSet_Iic]
  refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun u => (hg.indicator measurableSet_Iic).aestronglyMeasurable)
    ⟨c, Eventually.of_forall fun u => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_indicator_le_of_abs_le hc _ x⟩
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ≤ t
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [indicator_of_mem (show x ∈ Iic t from hx),
      indicator_of_mem (show x ∈ Iic u from hx.trans (le_of_lt hu))]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (not_le.1 hx)] with u hu
    rw [indicator_of_notMem (show x ∉ Iic t from hx),
      indicator_of_notMem (notMem_Iic.2 hu.2)]

/-- **Left limits of indefinite Stieltjes integrals**: `∫_{(−∞, u]} g dD → ∫_{(−∞, t)} g dD` as
`u ↑ t`. -/
theorem tendsto_stieltjesInt_Iic_nhdsLT (hD : BoundedVariationOn D univ) (hg : Measurable g)
    (hc : ∀ x, |g x| ≤ c) (t : ℝ) :
    Tendsto (fun u => stieltjesInt (Iic u) g D) (𝓝[<] t) (𝓝 (stieltjesInt (Iio t) g D)) := by
  have := isFiniteMeasure_variation hD
  simp_rw [stieltjesInt_eq_integral_indicator hD measurableSet_Iic,
    stieltjesInt_eq_integral_indicator hD measurableSet_Iio]
  refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun u => (hg.indicator measurableSet_Iic).aestronglyMeasurable)
    ⟨c, Eventually.of_forall fun u => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_indicator_le_of_abs_le hc _ x⟩
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x < t
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with u hu
    rw [indicator_of_mem (show x ∈ Iio t from hx),
      indicator_of_mem (show x ∈ Iic u from le_of_lt hu.1)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [indicator_of_notMem (show x ∉ Iio t from hx),
      indicator_of_notMem (notMem_Iic.2 ((show u < t from hu).trans_le (not_lt.1 hx)))]

/-- Indefinite Stieltjes integrals vanish at `−∞`. -/
theorem tendsto_stieltjesInt_Iic_atBot (hD : BoundedVariationOn D univ) (hg : Measurable g)
    (hc : ∀ x, |g x| ≤ c) :
    Tendsto (fun u => stieltjesInt (Iic u) g D) atBot (𝓝 0) := by
  have := isFiniteMeasure_variation hD
  simp_rw [stieltjesInt_eq_integral_indicator hD measurableSet_Iic]
  have h0 : (0 : ℝ) = ∫ᵛ x, (0 : ℝ → ℝ) x ∂• hD.vectorMeasure := by
    simp [VectorMeasure.integral_zero]
  rw [h0]
  refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun u => (hg.indicator measurableSet_Iic).aestronglyMeasurable)
    ⟨c, Eventually.of_forall fun u => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_indicator_le_of_abs_le hc _ x⟩
    (Eventually.of_forall fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Iio_mem_atBot x] with u hu
  rw [indicator_of_notMem (notMem_Iic.2 hu), Pi.zero_apply]

theorem rightLim_stieltjesInt_Iic (hD : BoundedVariationOn D univ) (hg : Measurable g)
    (hc : ∀ x, |g x| ≤ c) (c₀ t : ℝ) :
    rightLim (fun u => c₀ + stieltjesInt (Iic u) g D) t = c₀ + stieltjesInt (Iic t) g D :=
  rightLim_eq_of_tendsto (tendsto_const_nhds.add
    (tendsto_stieltjesInt_Iic_nhdsGT hD hg hc t))

theorem leftLim_stieltjesInt_Iic (hD : BoundedVariationOn D univ) (hg : Measurable g)
    (hc : ∀ x, |g x| ≤ c) (c₀ t : ℝ) :
    leftLim (fun u => c₀ + stieltjesInt (Iic u) g D) t = c₀ + stieltjesInt (Iio t) g D :=
  leftLim_eq_of_tendsto (tendsto_const_nhds.add
    (tendsto_stieltjesInt_Iic_nhdsLT hD hg hc t))

/-- **The Stieltjes measure of an indefinite Stieltjes integral**: if
`G(t) = c₀ + ∫_{(−∞, t]} g dD`, then `dG(E) = ∫_E g dD` for every Borel set `E` (both sides
are `0` for non-measurable `E`). -/
theorem vectorMeasure_stieltjesInt_Iic (hD : BoundedVariationOn D univ) (hg : Measurable g)
    (hc : ∀ x, |g x| ≤ c) {c₀ : ℝ} {G : ℝ → ℝ} (hG : ∀ t, G t = c₀ + stieltjesInt (Iic t) g D)
    (hGbv : BoundedVariationOn G univ) (E : Set ℝ) :
    hGbv.vectorMeasure E = stieltjesInt E g D := by
  have := isFiniteMeasure_variation hD
  have hint : hD.vectorMeasure.Integrable g := vIntegrable_of_abs_le hg hc
  have hGf : G = fun u => c₀ + stieltjesInt (Iic u) g D := funext hG
  have key : hGbv.vectorMeasure = hD.vectorMeasure.withDensity g (ContinuousLinearMap.lsmul ℝ ℝ) :=
    VectorMeasure.ext_of_Icc _ _ fun a b hab => by
      have hdis : Disjoint (Iio a) (Icc a b) :=
        disjoint_left.2 fun x h1 h2 => lt_irrefl _ ((mem_Iio.1 h1).trans_le h2.1)
      rw [hGbv.vectorMeasure_Icc hab, VectorMeasure.withDensity_apply hint, hGf,
        rightLim_stieltjesInt_Iic hD hg hc, leftLim_stieltjesInt_Iic hD hg hc,
        ← Iio_union_Icc_eq_Iic hab, stieltjesInt_union hdis
          measurableSet_Iio measurableSet_Icc hg hc, ← stieltjesInt_of_bv hD]
      ring
  rw [key, VectorMeasure.withDensity_apply hint, stieltjesInt_of_bv hD]

/-- **The chain rule for indefinite Stieltjes integrals** (`d(∫ g dD) = g dD`): if
`G(t) = c₀ + ∫_{(−∞, t]} g dD` with `D` of bounded variation and `g` bounded measurable, then
`∫_s f dG = ∫_s f g dD` for every Borel set `s` and bounded measurable `f`. -/
theorem stieltjesInt_stieltjesInt_Iic (hD : BoundedVariationOn D univ) (hg : Measurable g)
    (hc : ∀ x, |g x| ≤ c) {c₀ : ℝ} {G : ℝ → ℝ} (hG : ∀ t, G t = c₀ + stieltjesInt (Iic t) g D)
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ} (hf : Measurable f) {c' : ℝ}
    (hfc : ∀ x, |f x| ≤ c') :
    stieltjesInt s f G = stieltjesInt s (fun x => f x * g x) D := by
  have hGbv : BoundedVariationOn G univ := by
    rw [show G = (fun _ => c₀) + fun u => stieltjesInt (Iic u) g D from
      funext fun t => by rw [hG t]; rfl]
    exact boundedVariationOn_add (boundedVariationOn_const c₀)
      (boundedVariationOn_stieltjesInt_Iic hD hg hc)
  have := isFiniteMeasure_variation hD
  rw [stieltjesInt_of_bv hGbv, stieltjesInt_of_bv hD]
  exact setIntegral_lsmul_eq_setIntegral_mul_of_density (vIntegrable_of_abs_le hg hc)
    (fun E hE => by
    rw [vectorMeasure_stieltjesInt_Iic hD hg hc hG hGbv E, stieltjesInt_of_bv hD]) hf hfc hs

/-- **The product rule (integration by parts) for Stieltjes integrals** over `(−∞, t]`: for `f`,
`g` of bounded variation,
`∫_{(−∞, t]} f(s+) dg(s) + ∫_{(−∞, t]} g(s−) df(s) = f(t+) g(t+) − f(−∞) g(−∞)`
(Mathlib's `d(fg) = f⁺ dg + g⁻ df`). See also `stieltjesInt_eq_ibpDeriv` in
`Statistics/StieltjesMap.lean`, which uses the same boundary computation but needs the integrand
`f` to be right- or left-continuous and is stated over `cutSet τ` through `ibpDeriv`; here `f` is
any function of bounded variation, integrated through its right limits `f(s+)`. -/
theorem stieltjesInt_rightLim_add_leftLim {f : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hg : BoundedVariationOn g univ) (t : ℝ) :
    stieltjesInt (Iic t) (rightLim f) g + stieltjesInt (Iic t) (leftLim g) f =
      rightLim f t * rightLim g t - limUnder atBot f * limUnder atBot g := by
  have hbot : limUnder atBot (fun x => (ContinuousLinearMap.lsmul ℝ ℝ (f x)) (g x)) =
      limUnder atBot f * limUnder atBot g := by
    have := hf.tendsto_atBot_limUnder.mul hg.tendsto_atBot_limUnder
    simpa using this.limUnder_eq
  have hb : (hf.bilinear_comp hg (ContinuousLinearMap.lsmul ℝ ℝ)).vectorMeasure (Iic t) =
      rightLim f t * rightLim g t - limUnder atBot f * limUnder atBot g := by
    rw [BoundedVariationOn.vectorMeasure_Iic, hbot]
    have := (hf.tendsto_rightLim t).mul (hg.tendsto_rightLim t)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [rightLim_eq_of_tendsto this]
  rw [stieltjesInt_of_bv hg, stieltjesInt_of_bv hf, hf.setIntegral_rightLim_vectorMeasure_eq_sub hg,
    lsmul_flip_real, hb]
  ring

end StieltjesCalculus

/-! ### The product integral: one-sided limits and jumps -/

section ProductIntegralJump

variable {A : LInf ℝ}

private theorem measurable_leftLim_prodInt (hA : BoundedVariationOn (⇑A) univ) :
    Measurable (leftLim ⇑(prodInt A)) :=
  measurable_leftLim_of_mem_regLInf (prodInt_mem_regLInf hA)

private theorem abs_leftLim_prodInt_le (x : ℝ) : |leftLim ⇑(prodInt A) x| ≤ ‖prodInt A‖ :=
  abs_leftLim_le (abs_apply_le_norm _) x

/-- The product integral is right-continuous. -/
theorem rightLim_prodInt (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    rightLim ⇑(prodInt A) t = prodInt A t := by
  have e : ⇑(prodInt A) = fun u => 1 + stieltjesInt (Iic u) (leftLim ⇑(prodInt A)) A :=
    funext (prodInt_apply hA)
  calc rightLim ⇑(prodInt A) t
      = rightLim (fun u => 1 + stieltjesInt (Iic u) (leftLim ⇑(prodInt A)) A) t := by rw [← e]
    _ = 1 + stieltjesInt (Iic t) (leftLim ⇑(prodInt A)) A :=
        rightLim_stieltjesInt_Iic hA (measurable_leftLim_prodInt hA) abs_leftLim_prodInt_le 1 t
    _ = prodInt A t := (prodInt_apply hA t).symm

/-- The left limit of the product integral: `φ(A)(t−) = 1 + ∫_{(−∞, t)} φ(A)(s−) dA(s)`. -/
theorem leftLim_prodInt (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    leftLim ⇑(prodInt A) t = 1 + stieltjesInt (Iio t) (leftLim ⇑(prodInt A)) A := by
  have e : ⇑(prodInt A) = fun u => 1 + stieltjesInt (Iic u) (leftLim ⇑(prodInt A)) A :=
    funext (prodInt_apply hA)
  calc leftLim ⇑(prodInt A) t
      = leftLim (fun u => 1 + stieltjesInt (Iic u) (leftLim ⇑(prodInt A)) A) t := by
        conv_lhs => rw [e]
    _ = _ := leftLim_stieltjesInt_Iic hA (measurable_leftLim_prodInt hA) abs_leftLim_prodInt_le 1 t

/-- `∫_{{t}} f dD = f(t) · dD{t}`. -/
theorem stieltjesInt_singleton {D : ℝ → ℝ} (hD : BoundedVariationOn D univ) (f : ℝ → ℝ)
    (t : ℝ) : stieltjesInt {t} f D = f t * hD.vectorMeasure {t} := by
  rw [stieltjesInt_of_bv hD, VectorMeasure.integral_singleton, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]

/-- **The jumps of the product integral**: `φ(A)(t) = φ(A)(t−) (1 + ΔA(t))`, with
`ΔA(t) = dA{t} = A(t+) − A(t−)`. -/
theorem prodInt_eq_leftLim_mul (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    prodInt A t = leftLim ⇑(prodInt A) t * (1 + hA.vectorMeasure {t}) := by
  have hdis : Disjoint (Iio t) {t} := disjoint_singleton_right.2 (lt_irrefl t)
  rw [prodInt_apply hA t, leftLim_prodInt hA t, ← Iio_union_right, stieltjesInt_union hdis
    measurableSet_Iio (measurableSet_singleton t) (measurable_leftLim_prodInt hA)
    abs_leftLim_prodInt_le, stieltjesInt_singleton hA, leftLim_prodInt hA t]
  ring

end ProductIntegralJump

/-! ### The derivative of the product integral: variation of constants -/

section VariationOfConstants

variable {A β : LInf ℝ}

/-- **Variation of constants for the linearized Volterra equation.** Let `A` and `β` be of
bounded variation, `S = φ(A)` and `w` bounded measurable with `S(s) w(s) = S(s−)` for
`|dβ|`-almost every `s` (for instance `w = 1/(1 + ΔA)` where `1 + ΔA ≠ 0`, since
`S(s) = S(s−)(1 + ΔA(s))`). Then the derivative of the product integral at `A` in the direction
`β` is `φ'_A(β)(t) = S(t) ∫_{(−∞, t]} w dβ`. Proof: `Y = S G`, `G(t) = ∫_{(−∞, t]} w dβ`,
solves the linearized equation, by the product rule `d(SG) = S dG + G(s−) dS`, the chain rules
`dG = w dβ` and `dS = S(s−) dA`, and the hypothesis `S w = S(s−)` `dβ`-almost everywhere;
uniqueness of bounded regulated solutions concludes. -/
theorem prodIntDeriv_eq_mul_stieltjesInt (hA : BoundedVariationOn (⇑A) univ)
    (hβ : BoundedVariationOn (⇑β) univ) {w : ℝ → ℝ} (hw : Measurable w) {c : ℝ}
    (hwc : ∀ x, |w x| ≤ c)
    (hjump : ∀ᵐ s ∂hβ.vectorMeasure.variation, prodInt A s * w s = leftLim ⇑(prodInt A) s)
    (t : ℝ) : prodIntDeriv A β t = prodInt A t * stieltjesInt (Iic t) w β := by
  set S := prodInt A with hSdef
  set G : ℝ → ℝ := fun u => stieltjesInt (Iic u) w β with hGdef
  have hSbv : BoundedVariationOn (⇑S) univ := boundedVariationOn_prodInt hA
  have hGbv : BoundedVariationOn G univ := boundedVariationOn_stieltjesInt_Iic hβ hw hwc
  have hGb : ∀ u, |G u| ≤ c * (eVariationOn (⇑β) univ).toReal := fun u =>
    abs_stieltjesInt_le _ hwc
  set Y : LInf ℝ := linfOfFun fun u => S u * G u with hYdef
  have hYcoe : ⇑Y = fun u => S u * G u :=
    funext (linfOfFun_apply (M := ‖S‖ * (c * (eVariationOn (⇑β) univ).toReal)) fun u => by
      rw [abs_mul]
      exact mul_le_mul (abs_apply_le_norm S u) (hGb u) (abs_nonneg _) (norm_nonneg _))
  have hYreg : Y ∈ regLInf := by
    change IsRegulated (⇑Y)
    rw [hYcoe]
    exact BoundedVariationOn.isRegulated (hSbv.mul hGbv)
  suffices h : Y = prodIntDeriv A β by rw [← h, hYcoe]
  refine eq_prodIntDeriv hA (BoundedVariationOn.isRegulated hβ) hYreg fun u => ?_
  rw [ibpDeriv_prodIntLeft_of_bv hA hβ u, volterraInt, hYcoe]
  have hlimG : limUnder atBot G = 0 := (tendsto_stieltjesInt_Iic_atBot hβ hw hwc).limUnder_eq
  have hrG : rightLim G u = G u :=
    rightLim_eq_of_tendsto (tendsto_stieltjesInt_Iic_nhdsGT hβ hw hwc u)
  have hprod := stieltjesInt_rightLim_add_leftLim hSbv hGbv u
  rw [hlimG, mul_zero, sub_zero, rightLim_prodInt hA u, hrG] at hprod
  have hrS : rightLim ⇑S = ⇑S := funext (rightLim_prodInt hA)
  -- the term `∫ S dG`
  have h1 : stieltjesInt (Iic u) (rightLim ⇑S) G = stieltjesInt (Iic u) (leftLim ⇑S) β := by
    rw [hrS, stieltjesInt_stieltjesInt_Iic hβ hw hwc (c₀ := 0) (fun t => (zero_add _).symm)
      measurableSet_Iic hSbv.measurable (abs_apply_le_norm S), stieltjesInt_of_bv hβ,
      stieltjesInt_of_bv hβ]
    exact VectorMeasure.setIntegral_congr_ae (hjump.mono fun x hx _ => hx)
  -- the term `∫ G(s−) dS`
  have h2 : stieltjesInt (Iic u) (leftLim G) ⇑S =
      stieltjesInt (Iic u) (leftLim fun u => S u * G u) A := by
    rw [stieltjesInt_stieltjesInt_Iic hA (measurable_leftLim_prodInt hA) abs_leftLim_prodInt_le
      (c₀ := 1) (prodInt_apply hA) measurableSet_Iic hGbv.leftLim.measurable
      (abs_leftLim_le hGb)]
    refine stieltjesInt_congr_fun fun x _ => ?_
    simp only
    rw [leftLim_eq_of_tendsto ((hSbv.tendsto_leftLim x).mul (hGbv.tendsto_leftLim x))]
    ring
  change S u * G u = stieltjesInt (Iic u) (leftLim ⇑S) β + _
  rw [← h1, ← h2]
  exact hprod.symm

end VariationOfConstants

/-! ### Example 3.10.33: the Kaplan–Meier derivative in closed form -/

section KaplanMeierDerivative

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}

private theorem coe_censPair_fst_eq :
    ⇑(censPair P τ).1 = fun u => 1 * (censUncMeasure P τ).real (Iic u) :=
  funext fun u => by rw [one_mul]; exact censPair_fst_apply P τ u

private theorem boundedVariationOn_censPair_fst :
    BoundedVariationOn (⇑(censPair P τ).1) univ := by
  rw [coe_censPair_fst_eq]; exact boundedVariationOn_measureReal_Iic _ 1

/-- Strictly before `τ` the hazard jumps are at most `1 − H̄(τ)`. -/
theorem le_one_sub_naJump_of_lt {u : ℝ} (h : u < τ) :
    P.real (censRiskSet τ) ≤ 1 - naJump P τ u := by
  set δ := P.real (censRiskSet τ) with hδ
  have hHu : (censPair P τ).2 u = P.real (censRiskSet u) := by
    rw [censPair_snd_apply, min_eq_left h.le]
  have hat : (censUncMeasure P τ).real {u} + δ ≤ P.real (censRiskSet u) := by
    rw [censUncMeasure_real_singleton, hδ, ← measureReal_union
      (Set.disjoint_left.2 fun x hx hx' => by
        have h1 : x.1 = u := hx.1
        have h2 : τ ≤ x.1 := hx'.1
        linarith) (measurableSet_censRiskSet τ)]
    exact measureReal_mono (union_subset (fun x hx => ⟨show u ≤ x.1 from (hx.1 : x.1 = u).ge,
      mem_univ _⟩) fun x hx => ⟨show u ≤ x.1 from h.le.trans hx.1, mem_univ _⟩)
  have hνu : 0 ≤ (censUncMeasure P τ).real {u} := measureReal_nonneg
  have hδ0 : 0 ≤ δ := measureReal_nonneg
  have hH1 : P.real (censRiskSet u) ≤ 1 := measureReal_le_one
  rw [naJump, hHu]
  rcases (measureReal_nonneg (μ := P) (s := censRiskSet u)).lt_or_eq with hp | hp
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hp]
    have := mul_le_of_le_one_right hδ0 hH1
    linarith
  · rw [← hp, div_zero, sub_zero]; exact measureReal_le_one

omit [IsProbabilityMeasure P] in
theorem naJump_eq_zero_of_lt {u : ℝ} (h : τ < u) : naJump P τ u = 0 := by
  have h0 : (censUncMeasure P τ).real {u} = 0 := by
    rw [measureReal_def, measure_mono_null (singleton_subset_iff.2 (show u ∈ Ioi τ from h))
      (censUncMeasure_Ioi P τ), ENNReal.toReal_zero]
  rw [naJump, h0, zero_div]

variable (hτ : 0 < P.real (censRiskSet τ))
include hτ

/-- If `ΔΛ(τ) ≠ 1`, the hazard jumps are never `1`. -/
theorem naJump_ne_one (hJ : naJump P τ τ ≠ 1) (u : ℝ) : naJump P τ u ≠ 1 := by
  rcases lt_trichotomy u τ with h | rfl | h
  · have := le_one_sub_naJump_of_lt (P := P) h
    intro h1; rw [h1, sub_self] at this; linarith
  · exact hJ
  · rw [naJump_eq_zero_of_lt h]; exact zero_ne_one

omit hτ in
private theorem measurable_inv_censPair_snd' :
    Measurable fun x => -((censPair P τ).2 x)⁻¹ :=
  (measurable_censPair_snd P τ).inv.neg

private theorem abs_neg_inv_censPair_snd_le (x : ℝ) :
    |-((censPair P τ).2 x)⁻¹| ≤ (P.real (censRiskSet τ))⁻¹ := by
  rw [abs_neg]; exact abs_inv_censPair_snd_le hτ x

/-- `−Λ(t) = 0 + ∫_{(−∞, t]} (−1/H̄) dH^{uc}`. -/
theorem neg_nelsonAalenMap_censPair_apply (t : ℝ) :
    (-nelsonAalenMap (censPair P τ)) t =
      0 + stieltjesInt (Iic t) (fun x => -((censPair P τ).2 x)⁻¹) (censPair P τ).1 := by
  rw [lp.coeFn_neg, Pi.neg_apply, coe_nelsonAalenMap_of_inv hτ censPair_hB, zero_add]
  have e : (fun x => -((censPair P τ).2 x)⁻¹) = (-1 : ℝ) • fun x => ((censPair P τ).2 x)⁻¹ :=
    funext fun x => by simp
  rw [e, stieltjesInt_smul]
  ring

theorem boundedVariationOn_neg_nelsonAalenMap_censPair :
    BoundedVariationOn (⇑(-nelsonAalenMap (censPair P τ))) univ := by
  rw [show ⇑(-nelsonAalenMap (censPair P τ)) = (fun _ => (0 : ℝ)) +
      fun t => stieltjesInt (Iic t) (fun x => -((censPair P τ).2 x)⁻¹) (censPair P τ).1 from
    funext fun t => neg_nelsonAalenMap_censPair_apply hτ t]
  exact boundedVariationOn_add (boundedVariationOn_const 0)
    (boundedVariationOn_stieltjesInt_Iic boundedVariationOn_censPair_fst
      measurable_inv_censPair_snd' (abs_neg_inv_censPair_snd_le hτ))

/-- **The jumps of the cumulative hazard**: `d(−Λ){u} = −ΔΛ(u)`. -/
theorem vectorMeasure_neg_nelsonAalenMap_singleton
    (hA : BoundedVariationOn (⇑(-nelsonAalenMap (censPair P τ))) univ) (u : ℝ) :
    hA.vectorMeasure {u} = -naJump P τ u := by
  rw [vectorMeasure_stieltjesInt_Iic boundedVariationOn_censPair_fst measurable_inv_censPair_snd'
    (abs_neg_inv_censPair_snd_le hτ) (neg_nelsonAalenMap_censPair_apply hτ) hA,
    coe_censPair_fst_eq, stieltjesInt_measureReal_Iic _ 1 (measurableSet_singleton u), one_mul,
    integral_singleton, naJump, smul_eq_mul, div_eq_mul_inv]
  ring

/-- **The Kaplan–Meier jump condition**: `S(u) (1 − ΔΛ(u))⁻¹ = S(u−)` wherever `ΔΛ(u) ≠ 1`, for
`S = φ(−Λ)`. -/
theorem kaplanMeierMap_mul_kmWeight {u : ℝ} (hu : naJump P τ u ≠ 1) :
    prodInt (-nelsonAalenMap (censPair P τ)) u * kmWeight P τ u =
      leftLim ⇑(prodInt (-nelsonAalenMap (censPair P τ))) u := by
  have hA := boundedVariationOn_neg_nelsonAalenMap_censPair hτ
  have h1 : 1 - naJump P τ u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  rw [prodInt_eq_leftLim_mul hA u, vectorMeasure_neg_nelsonAalenMap_singleton hτ hA u, kmWeight,
    ← sub_eq_add_neg, mul_assoc, mul_inv_cancel₀ h1, mul_one]

/-- Below `τ`, and above it, the jump condition is automatic; at `τ` with `ΔΛ(τ) = 1` it holds
`dβ`-almost everywhere as soon as `dβ{τ} = 0`. -/
private theorem ae_kaplanMeierMap_mul_kmWeight {β : ℝ → ℝ} (hβ : BoundedVariationOn β univ)
    (hβτ : naJump P τ τ = 1 → hβ.vectorMeasure {τ} = 0) :
    ∀ᵐ s ∂hβ.vectorMeasure.variation,
      prodInt (-nelsonAalenMap (censPair P τ)) s * kmWeight P τ s =
        leftLim ⇑(prodInt (-nelsonAalenMap (censPair P τ))) s := by
  by_cases hJ : naJump P τ τ = 1
  · rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) (?_ : hβ.vectorMeasure.variation {τ} = 0)
    · by_contra hne
      exact hs (kaplanMeierMap_mul_kmWeight hτ (fun h => hne (by
        rcases lt_trichotomy s τ with hl | he | hg
        · have := le_one_sub_naJump_of_lt (P := P) hl
          rw [h, sub_self] at this; linarith
        · exact he
        · rw [naJump_eq_zero_of_lt hg] at h; exact absurd h zero_ne_one)))
    · rw [BoundedVariationOn.variation_vectorMeasure_singleton, ← hβ.vectorMeasure_singleton,
        hβτ hJ, enorm_zero]
  · exact ae_of_all _ fun s => kaplanMeierMap_mul_kmWeight hτ (naJump_ne_one hτ hJ s)

/-- **The Kaplan–Meier derivative in closed form** (Example 3.10.33, p. 540, the formula
`φ'(h)(t) = −S(t) ∫_{(0, t]} (1 − ΔΛ)⁻¹ dΛ'(h)`, here for directions `h = (h₁, h₂)` with `h₁` of
bounded variation and `h₂` regulated): with `S = φ(−Λ)`, `w = 1/(1 − ΔΛ)` and `H̄`, `ν_τ` as in
`naInflW`,
`φ'_{−Λ}(−Λ'(h))(t) = S(t) (∫_{(−∞, t]} w (−1/H̄) dh₁ + ∫_{(−∞, t]} w h₂/H̄² dν_τ)`,
provided `ΔΛ(τ) ≠ 1` or `h₂(τ) = Δh₁(τ)` (the direction respects an atom of the hazard of
size `1` at `τ`; this holds at the population pair and, almost surely, at the empirical pair). -/
theorem prodIntDeriv_neg_nelsonAalenDeriv_censPair {h : LInf ℝ × LInf ℝ}
    (h1 : BoundedVariationOn (⇑h.1) univ) (h2 : h.2 ∈ regLInf)
    (hJ : naJump P τ τ = 1 → h.2 τ = rightLim (⇑h.1) τ - leftLim (⇑h.1) τ) (t : ℝ) :
    prodIntDeriv (-nelsonAalenMap (censPair P τ))
        (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h) t =
      kaplanMeierMap (censPair P τ) t *
        (stieltjesInt (Iic t) (fun x => kmWeight P τ x * -((censPair P τ).2 x)⁻¹) h.1 +
          ∫ u in Iic t, kmWeight P τ u * (h.2 u * (((censPair P τ).2 u) ^ 2)⁻¹)
            ∂censUncMeasure P τ) := by
  have hA := boundedVariationOn_neg_nelsonAalenMap_censPair hτ
  have hm2 : Measurable (⇑h.2 : ℝ → ℝ) :=
    measurable_of_mem_stepClosure (by rw [stepClosure_eq_regLInf]; exact h2)
  have hk : Measurable fun u => h.2 u * (((censPair P τ).2 u) ^ 2)⁻¹ :=
    hm2.mul ((measurable_censPair_snd P τ).pow_const 2).inv
  have hkb : ∀ u, |h.2 u * (((censPair P τ).2 u) ^ 2)⁻¹| ≤
      ‖h.2‖ * (P.real (censRiskSet τ))⁻¹ ^ 2 := fun u => by
    rw [abs_mul]
    exact mul_le_mul (abs_apply_le_norm _ u) (abs_inv_sq_censPair_snd_le hτ u) (abs_nonneg _)
      (norm_nonneg _)
  set D1 : ℝ → ℝ := fun t => stieltjesInt (Iic t) (fun x => -((censPair P τ).2 x)⁻¹) h.1
    with hD1def
  set D2 : ℝ → ℝ := fun t =>
    stieltjesInt (Iic t) (fun u => h.2 u * (((censPair P τ).2 u) ^ 2)⁻¹) (censPair P τ).1
    with hD2def
  have hD1 : BoundedVariationOn D1 univ :=
    boundedVariationOn_stieltjesInt_Iic h1 measurable_inv_censPair_snd'
      (abs_neg_inv_censPair_snd_le hτ)
  have hD2 : BoundedVariationOn D2 univ :=
    boundedVariationOn_stieltjesInt_Iic boundedVariationOn_censPair_fst hk hkb
  have hβ : ⇑(-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h) = D1 + D2 :=
    funext fun t => by
      rw [lp.coeFn_neg, Pi.neg_apply, nelsonAalenDeriv_censPair_apply hτ h1 h2 t, Pi.add_apply,
        hD1def, hD2def]
      dsimp only
      rw [coe_censPair_fst_eq, stieltjesInt_measureReal_Iic _ 1 measurableSet_Iic, one_mul]
      have e : (fun x => -((censPair P τ).2 x)⁻¹) =
          (-1 : ℝ) • fun x => ((censPair P τ).2 x)⁻¹ := funext fun x => by simp
      rw [e, stieltjesInt_smul]
      ring
  have hD12 : BoundedVariationOn (D1 + D2) univ := boundedVariationOn_add hD1 hD2
  have hβbv : BoundedVariationOn
      (⇑(-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h)) univ := by
    rw [hβ]; exact hD12
  -- the atom of `dβ` at `τ`
  have hβτ : naJump P τ τ = 1 → hβbv.vectorMeasure {τ} = 0 := fun hJ1 => by
    have hH := censPair_snd_pos hτ τ
    have hν : (censUncMeasure P τ).real {τ} = (censPair P τ).2 τ := by
      have := hJ1; rw [naJump, div_eq_one_iff_eq hH.ne'] at this; exact this
    rw [vectorMeasure_congr hβbv hD12 hβ, vectorMeasure_add hD1 hD2 hD12,
      add_apply,
      vectorMeasure_stieltjesInt_Iic h1 measurable_inv_censPair_snd'
        (abs_neg_inv_censPair_snd_le hτ) (c₀ := 0) (fun t => (zero_add _).symm) hD1,
      vectorMeasure_stieltjesInt_Iic boundedVariationOn_censPair_fst hk hkb (c₀ := 0)
        (fun t => (zero_add _).symm) hD2,
      stieltjesInt_singleton h1, h1.vectorMeasure_singleton, coe_censPair_fst_eq,
      stieltjesInt_measureReal_Iic _ 1 (measurableSet_singleton τ), one_mul,
      integral_singleton, smul_eq_mul, hν, ← hJ hJ1]
    field_simp
    ring
  rw [prodIntDeriv_eq_mul_stieltjesInt hA hβbv (measurable_kmWeight P τ) (abs_kmWeight_le hτ)
    (ae_kaplanMeierMap_mul_kmWeight hτ hβbv hβτ) t]
  congr 1
  rw [hβ, stieltjesInt_add_integrator measurableSet_Iic hD1 hD2 (measurable_kmWeight P τ)
      (abs_kmWeight_le hτ),
    stieltjesInt_stieltjesInt_Iic h1 measurable_inv_censPair_snd' (abs_neg_inv_censPair_snd_le hτ)
      (c₀ := 0) (G := D1) (fun t => (zero_add _).symm) measurableSet_Iic
      (measurable_kmWeight P τ) (abs_kmWeight_le hτ),
    stieltjesInt_stieltjesInt_Iic boundedVariationOn_censPair_fst hk hkb (c₀ := 0) (G := D2)
      (fun t => (zero_add _).symm) measurableSet_Iic (measurable_kmWeight P τ)
      (abs_kmWeight_le hτ),
    coe_censPair_fst_eq, stieltjesInt_measureReal_Iic _ 1 measurableSet_Iic, one_mul]

/-- The atom condition of `prodIntDeriv_neg_nelsonAalenDeriv_censPair` at the population pair. -/
theorem censPair_snd_eq_jump (hJ : naJump P τ τ = 1) :
    (censPair P τ).2 τ = rightLim (⇑(censPair P τ).1) τ - leftLim (⇑(censPair P τ).1) τ := by
  have hH := censPair_snd_pos hτ τ
  rw [naJump, div_eq_one_iff_eq hH.ne'] at hJ
  rw [← boundedVariationOn_censPair_fst.vectorMeasure_singleton, ← hJ,
    vectorMeasure_congr boundedVariationOn_censPair_fst
      (boundedVariationOn_measureReal_Iic (censUncMeasure P τ) 1) coe_censPair_fst_eq,
    vectorMeasure_measureReal_Iic _ 1, smul_apply,
    Measure.toSignedMeasure_apply_measurable (measurableSet_singleton τ), smul_eq_mul, one_mul]

/-- **The Kaplan–Meier derivative vanishes at the population pair.** -/
theorem prodIntDeriv_neg_nelsonAalenDeriv_censPair_self (t : ℝ) :
    prodIntDeriv (-nelsonAalenMap (censPair P τ))
      (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 (censPair P τ)) t = 0 := by
  rw [prodIntDeriv_neg_nelsonAalenDeriv_censPair hτ boundedVariationOn_censPair_fst
    (censPair_mem P τ).2 (censPair_snd_eq_jump hτ) t, coe_censPair_fst_eq,
    stieltjesInt_measureReal_Iic _ 1 measurableSet_Iic, one_mul]
  have e : ∀ u, kmWeight P τ u * ((censPair P τ).2 u * (((censPair P τ).2 u) ^ 2)⁻¹) =
      -(kmWeight P τ u * -((censPair P τ).2 u)⁻¹) := fun u => by
    have := (censPair_snd_pos hτ u).ne'
    field_simp
  simp_rw [e]
  rw [integral_neg, add_neg_cancel, mul_zero]

/-- The empirical pair stopped at `τ`: the weighted Kaplan–Meier integrals are averages of the
weighted influence functions. -/
theorem stieltjesInt_kmWeight_censEmpPair (n : ℕ) (ω : ℕ → ℝ × Bool) (t : ℝ) :
    stieltjesInt (Iic t) (fun x => kmWeight P τ x * -((censPair P τ).2 x)⁻¹)
        (censEmpPair τ n ω).1 +
      ∫ u in Iic t, kmWeight P τ u * ((censEmpPair τ n ω).2 u * (((censPair P τ).2 u) ^ 2)⁻¹)
        ∂censUncMeasure P τ =
      -((n : ℝ)⁻¹ * ∑ i : Fin n, naInflW P τ (kmWeight P τ) t (ω i)) := by
  classical
  have h1 := censEmpPair_fst_apply (τ := τ) n ω
  rw [stieltjesInt_sum_indicator_Iic _ (fun i : Fin n => (ω i).1) _ measurableSet_Iic _ h1]
  have e : ∀ u, kmWeight P τ u * ((censEmpPair τ n ω).2 u * (((censPair P τ).2 u) ^ 2)⁻¹) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (if min u τ ≤ (ω i).1 then (1 : ℝ) else 0) *
        (kmWeight P τ u * (((censPair P τ).2 u) ^ 2)⁻¹) := fun u => by
    rw [censEmpPair_snd_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [e]
  have hint : ∀ i : Fin n, Integrable (fun u =>
      (if min u τ ≤ (ω i).1 then (1 : ℝ) else 0) *
        (kmWeight P τ u * (((censPair P τ).2 u) ^ 2)⁻¹))
      ((censUncMeasure P τ).restrict (Iic t)) := fun i =>
    Integrable.of_bound ((measurable_naInflW_integrand P τ (measurable_kmWeight P τ)).comp
      ((measurable_const (a := (ω i).1)).prodMk measurable_id)).aestronglyMeasurable
      (1 * (((P.real (censRiskSet τ))⁻¹ + |kmWeight P τ τ|) * (P.real (censRiskSet τ))⁻¹ ^ 2))
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]
        exact abs_naInflW_integrand_le hτ (abs_kmWeight_le hτ) (ω i).1 u)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i, Finset.sum_filter, ← mul_add,
    ← Finset.sum_add_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [naInflW]
  by_cases hd : (ω i).2 = true <;> by_cases hτ' : (ω i).1 ≤ τ <;>
    by_cases ht : (ω i).1 ≤ t <;> simp [indicator, hd, hτ', ht]
  all_goals ring

/-- **The Kaplan–Meier derivative at the empirical pair is an average of influence functions**:
`φ'_{−Λ}(−Λ'(H_n^{uc}, H̄_n))(t) = n⁻¹ Σ_i κ_t(Z_i, Δ_i)` (both pairs stopped at `τ`), with
`κ_t = kmInfl P τ t`, provided `ΔΛ(τ) ≠ 1` or the empirical pair has `H̄_n(τ) = ΔH_n^{uc}(τ)`
(which holds almost surely when `ΔΛ(τ) = 1`). -/
theorem prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair (n : ℕ) (ω : ℕ → ℝ × Bool)
    (hJ : naJump P τ τ = 1 → (censEmpPair τ n ω).2 τ =
      rightLim (⇑(censEmpPair τ n ω).1) τ - leftLim (⇑(censEmpPair τ n ω).1) τ) (t : ℝ) :
    prodIntDeriv (-nelsonAalenMap (censPair P τ))
        (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 (censEmpPair τ n ω)) t =
      (n : ℝ)⁻¹ * ∑ i : Fin n, kmInfl P τ t (ω i) := by
  have h1 := censEmpPair_fst_apply (τ := τ) n ω
  rw [prodIntDeriv_neg_nelsonAalenDeriv_censPair hτ
    (boundedVariationOn_sum_indicator_Iic _ _ _ h1) (censEmpPair_mem τ n ω).2 hJ t,
    stieltjesInt_kmWeight_censEmpPair hτ n ω t]
  rw [mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [kmInfl, kaplanMeierMap]
  ring

end KaplanMeierDerivative

/-! ### Limits of functionals linear on a subspace, almost surely -/

section AlmostSureDevice

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- Weak convergence is unchanged by maps that eventually agree almost surely
(Lemma 1.10.2 (i), `WeakConv.of_distTendstoOuterProb`). See also `WeakConv.congr_eventually`
(`Statistics/DeltaMethodExamplesCov.lean`) and `WeakConv.congr_of_eventually_eq`
(`Statistics/QuasiHadamard.lean`), the forms with pointwise equality. -/
theorem WeakConv.congr_ae_eventually {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {X Y : ∀ i, Ω i → F} {L : Measure F} [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) (hXY : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, X i ω = Y i ω) :
    WeakConv μ Y l L :=
  h.of_distTendstoOuterProb fun ε hε => tendsto_const_nhds.congr' (hXY.mono fun i hi => by
    have hsub : {ω | ε < dist (X i ω) (Y i ω)} ⊆ {ω | ¬X i ω = Y i ω} := fun ω hω heq => by
      have h' : ε < dist (X i ω) (Y i ω) := hω
      rw [heq, dist_self] at h'
      exact absurd h' (not_lt.2 hε.le)
    exact (measure_mono_null hsub (ae_iff.1 hi)).symm)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [l.NeBot]

/-- **The law of a functional of the limit, identified through the sequence, almost surely**:
`map_eq_of_weakConv_of_linearOn` with `X_α ∈ V` and `ψ(X_α) = Y_α` required only almost surely
(eventually in `α`). -/
theorem map_eq_of_weakConv_of_linearOn_ae {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L] (hX : WeakConv μ X l L) (V : Submodule ℝ D)
    (hLV : ∀ᵐ x ∂L, x ∈ V) {ψ : D → E} (hlin : IsLinearOn ψ V) (hcont : ContinuousOn ψ V)
    {Y : ∀ i, Ω i → E}
    (hXV : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, X i ω ∈ V ∧ ψ (X i ω) = Y i ω) {N : Measure E}
    [IsProbabilityMeasure N] (hN : WeakConv μ Y l N) : L.map ψ = N := by
  obtain ⟨g, hg⟩ := exists_clm_eqOn_of_linearOn V hlin hcont
  have h1 : WeakConv μ Y l (L.map g) := (hX.map g.continuous).congr_ae_eventually
    (hXV.mono fun i hi => hi.mono fun ω hω => by rw [hg _ hω.1, hω.2])
  rw [← h1.unique hN]
  exact Measure.map_congr (hLV.mono fun x hx => (hg x hx).symm)

end AlmostSureDevice

/-! ### Example 3.10.33: the finite-dimensional laws of the Kaplan–Meier limit -/

section KaplanMeierMarginals

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}

/-- If `ΔΛ(τ) = 1`, almost every observation with `Z ≥ τ` is an uncensored observation at `τ`. -/
theorem ae_eq_of_naJump_eq_one (hτ : 0 < P.real (censRiskSet τ)) (hJ : naJump P τ τ = 1) :
    ∀ᵐ x ∂P, τ ≤ x.1 → x.1 = τ ∧ x.2 = true := by
  have hH := censPair_snd_pos hτ τ
  rw [naJump, div_eq_one_iff_eq hH.ne', censUncMeasure_real_singleton, censPair_snd_apply,
    min_self] at hJ
  have hsub : Prod.fst ⁻¹' {τ} ∩ censUncSet τ ⊆ censRiskSet τ := fun x hx =>
    ⟨show τ ≤ x.1 from (show x.1 = τ from hx.1).ge, mem_univ _⟩
  have hm : MeasurableSet (Prod.fst ⁻¹' {τ} ∩ censUncSet τ : Set (ℝ × Bool)) :=
    (measurable_fst (measurableSet_singleton τ)).inter (measurableSet_censUncSet τ)
  have h0 : P (censRiskSet τ \ (Prod.fst ⁻¹' {τ} ∩ censUncSet τ)) = 0 := by
    rw [← measureReal_eq_zero_iff, measureReal_sdiff hsub hm, hJ, sub_self]
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h0
  simp only [not_imp, mem_ofPred_eq] at hx
  refine ⟨⟨hx.1, mem_univ _⟩, fun h => hx.2 ⟨h.1, ?_⟩⟩
  have h2 : x.2 ∈ ({true} : Set Bool) := h.2.2
  exact h2

/-- If every observation with `Z ≥ τ` is an uncensored observation at `τ`, the empirical pair
satisfies `H̄_n(τ) = ΔH_n^{uc}(τ)`. -/
theorem censEmpPair_snd_eq_jump {n : ℕ} {ω : ℕ → ℝ × Bool}
    (hω : ∀ i, τ ≤ (ω i).1 → (ω i).1 = τ ∧ (ω i).2 = true) :
    (censEmpPair τ n ω).2 τ =
      rightLim (⇑(censEmpPair τ n ω).1) τ - leftLim (⇑(censEmpPair τ n ω).1) τ := by
  classical
  have h1 := censEmpPair_fst_apply (τ := τ) n ω
  have hbv := boundedVariationOn_sum_indicator_Iic _ _ _ h1
  rw [← hbv.vectorMeasure_singleton,
    show hbv.vectorMeasure {τ} = stieltjesInt {τ} (fun _ => 1) (censEmpPair τ n ω).1 by
      rw [stieltjesInt_singleton hbv, one_mul],
    stieltjesInt_sum_indicator_Iic _ (fun i : Fin n => (ω i).1) _ (measurableSet_singleton τ) _ h1,
    censEmpPair_snd_apply, Finset.sum_filter, min_self]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : τ ≤ (ω i).1
  · obtain ⟨he, hd⟩ := hω i hz
    simp [he, hd, indicator]
  · have hne : (ω i).1 ≠ τ := fun h => hz h.ge
    simp [hz, hne, indicator]

/-- Almost surely the empirical pair satisfies the atom condition at `τ` when `ΔΛ(τ) = 1`. -/
theorem ae_censEmpPair_snd_eq_jump (hτ : 0 < P.real (censRiskSet τ)) (n : ℕ) :
    ∀ᵐ ω ∂canonLaw P, naJump P τ τ = 1 → (censEmpPair τ n ω).2 τ =
      rightLim (⇑(censEmpPair τ n ω).1) τ - leftLim (⇑(censEmpPair τ n ω).1) τ := by
  by_cases hJ : naJump P τ τ = 1
  · have hall : ∀ᵐ ω ∂canonLaw P, ∀ i, τ ≤ (ω i).1 → (ω i).1 = τ ∧ (ω i).2 = true :=
      ae_all_iff.2 fun i => ae_of_ae_map (measurable_canonSample i).aemeasurable (by
        rw [map_canonSample P i]; exact ae_eq_of_naJump_eq_one hτ hJ)
    exact hall.mono fun ω hω _ => censEmpPair_snd_eq_jump hω
  · exact ae_of_all _ fun ω h => absurd h hJ

theorem measurable_kmInfl (t : ℝ) : Measurable (kmInfl P τ t) :=
  (measurable_naInflW P τ (measurable_kmWeight P τ) t).const_mul _

/-- **Example 3.10.33 (Kaplan–Meier): the finite-dimensional laws of the limit.** For i.i.d.
censored observations with law `P` and any `τ` with `H̄(τ) = P(Z ≥ τ) > 0` (atoms, ties and
`ΔΛ(τ) = 1` allowed), the limit `L ∘ φ'⁻¹` of `√n(Ŝ_n − S)` in `weakConv_kaplanMeier_censored`
(`Ŝ_n` the `kaplanMeierMap` of the stopped empirical pair `censEmpPair τ n`, `S` that of the
stopped population pair; `Ŝ_n(t)` is the classical Kaplan–Meier estimator at `t ∧ τ`,
`kaplanMeierMap_censEmpPair_eq_stop` in `Statistics/DeltaMethodExamplesFinal.lean`) has centred
normal marginals:
`(𝕂(t_1), …, 𝕂(t_k))` is `N(0, Σ)` with the Greenwood covariance
`Σ_{jl} = S(t_j) S(t_l) ∫_{(−∞, t_j ∧ t_l]} dν_τ / ((1 − ΔΛ) H̄²)` (`greenwoodInt`, p. 540).
Proof: the derivative at `√n((H_n^{uc}, H̄_n) − (H^{uc}, H̄))` is `𝔾_n κ_t` almost surely
(`prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair`, `prodIntDeriv_neg_nelsonAalenDeriv_censPair_self`,
`integral_kmInfl`), the multivariate central limit theorem and
`map_eq_of_weakConv_of_linearOn_ae` identify the law, and `covariance_kmInfl` evaluates it. -/
theorem weakConv_kaplanMeier_censored_marginals [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P]
    (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - kaplanMeierMap (censPair P τ))) atTop
        (L.map fun h => prodIntDeriv (-nelsonAalenMap (censPair P τ))
          (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h)) ∧
      ∀ k (t : Fin k → ℝ),
        (L.map fun h => prodIntDeriv (-nelsonAalenMap (censPair P τ))
          (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h)).map (coordVec t) =
          multivariateGaussian 0 (Matrix.of fun j l =>
            kaplanMeierMap (censPair P τ) (t j) * kaplanMeierMap (censPair P τ) (t l) *
              greenwoodInt P τ (min (t j) (t l))) := by
  obtain ⟨L, -, hL, -, hpath, hconv, hKM⟩ := weakConv_kaplanMeier_censored P hτ
  refine ⟨L, hL, hconv, hKM, fun k t => ?_⟩
  set ψ : LInf ℝ × LInf ℝ → LInf ℝ := fun h => prodIntDeriv (-nelsonAalenMap (censPair P τ))
    (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h) with hψ
  set V : Submodule ℝ (LInf ℝ × LInf ℝ) := regLInf.prod regLInf with hVdef
  have hVs : (V : Set (LInf ℝ × LInf ℝ)) = (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ)) :=
    Submodule.prod_coe _ _
  have hH := hadamardDiff_kaplanMeierMap (lc := true) (A := (censPair P τ).1)
    (B := (censPair P τ).2) hτ (fun x => censPair_hB x) (censPair_hBi hτ) (censPair_hBc hτ) 1 1
  rw [stepClosure_eq_regLInf, ← hVs] at hH
  have hlin : IsLinearOn ψ V := hH.isLinearOn
  have hcont : ContinuousOn ψ V := hH.continuousOn
  have hLV : ∀ᵐ x ∂L, x ∈ V := hpath.mono fun x hx => by
    rw [← SetLike.mem_coe, hVs]; exact hx
  have hVm : MeasurableSet (V : Set (LInf ℝ × LInf ℝ)) := by
    rw [hVs]; exact (isClosed_regLInf.prod isClosed_regLInf).measurableSet
  have hψae : AEMeasurable ψ L := by
    have := hcont.aemeasurable (μ := L) hVm
    rwa [Measure.restrict_eq_self_of_ae_mem hLV] at this
  have hsub : ∀ x ∈ V, ∀ y ∈ V, ψ (x - y) = ψ x - ψ y := by
    intro x hx y hy
    rw [sub_eq_add_neg, ← neg_one_smul ℝ y, hlin.1 x hx _ (V.smul_mem _ hy), hlin.2 _ y hy,
      neg_one_smul, ← sub_eq_add_neg]
  have hN := weakConv_empiricalVec (μ := canonLaw P) (X := canonSample)
    (f := fun j => kmInfl P τ (t j)) (fun i => measurable_canonSample i)
    (fun j => measurable_kmInfl (t j))
    (fun j => memLp_comp_canonSample_zero (memLp_kmInfl hτ _))
    (iIndepFun_canonSample P) (identDistrib_canonSample P)
  have hmean : ∀ j, ∫ ω, (kmInfl P τ (t j) ∘ canonSample 0) ω ∂(canonLaw P) = 0 := by
    intro j
    have h := integral_map (μ := canonLaw P) (measurable_canonSample 0).aemeasurable
      (measurable_kmInfl (P := P) (τ := τ) (t j)).aestronglyMeasurable
    rw [map_canonSample] at h
    rw [← integral_kmInfl hτ (t j), h]
    rfl
  have hψ' := map_eq_of_weakConv_of_linearOn_ae (ψ := fun h => coordVec t (ψ h)) hconv V hLV
    ⟨fun x hx y hy => by simp only [hlin.1 x hx y hy, coordVec_add],
      fun c x hx => by simp only [hlin.2 c x hx, coordVec_smul]⟩
    ((continuous_coordVec t).comp_continuousOn hcont) ?_ hN
  · rw [AEMeasurable.map_map_of_aemeasurable (continuous_coordVec t).aemeasurable hψae]
    refine hψ'.trans ?_
    congr 1
    ext j l
    rw [empiricalCovMatrix_canonLaw_apply P (fun j => measurable_kmInfl (t j)) j l,
      Matrix.of_apply, covariance_kmInfl hτ]
  filter_upwards [eventually_gt_atTop 0] with n hn
  filter_upwards [ae_censEmpPair_snd_eq_jump hτ n] with ω hω
  have he : censEmpPair τ n ω ∈ V := Submodule.mem_prod.2 (censEmpPair_mem τ n ω)
  have hp : censPair P τ ∈ V := Submodule.mem_prod.2 (censPair_mem P τ)
  refine ⟨V.smul_mem _ (V.sub_mem he hp), ?_⟩
  rw [hlin.2 _ _ (V.sub_mem he hp), hsub _ he _ hp]
  simp only [coordVec, empiricalVec]
  congr 1
  funext j
  rw [hψ]
  simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair hτ n ω hω,
    prodIntDeriv_neg_nelsonAalenDeriv_censPair_self hτ, hmean, sub_zero, mul_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun i => kmInfl P τ (t j) (canonSample i ω))]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn'.le]
  rw [hinv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hn').ne', one_mul]
  rfl

end KaplanMeierMarginals

/-! ### Non-vacuity -/

section NonVacuity

/-- For `twoAtomLaw` and `τ = 1`, `ΔΛ(1) = 1`: all mass at or after `τ` is an uncensored atom at
`τ`, the case handled by the almost-sure identification. -/
theorem naJump_twoAtomLaw_one : naJump twoAtomLaw 1 1 = 1 := by
  have hν : (censUncMeasure twoAtomLaw 1).real {1} = 1 / 2 := by
    rw [censUncMeasure_real_singleton, measureReal_twoAtomLaw
      ((measurable_fst (measurableSet_singleton 1)).inter (measurableSet_censUncSet 1))]
    norm_num [censUncSet, indicator]
  have hH : (censPair twoAtomLaw 1).2 1 = 1 / 2 := by
    rw [censPair_snd_apply, min_self, measureReal_twoAtomLaw (measurableSet_censRiskSet 1)]
    norm_num [censRiskSet, indicator]
  rw [naJump, hν, hH, div_self (by norm_num)]

/-- For `twoAtomLaw` and `τ = 1`, `S(0) = 1 − ΔΛ(0) = 1/2`. -/
theorem kaplanMeierMap_twoAtomLaw_zero : kaplanMeierMap (censPair twoAtomLaw 1) 0 = 1 / 2 := by
  have hτ := censRiskSet_twoAtomLaw_pos
  have hA := boundedVariationOn_neg_nelsonAalenMap_censPair hτ
  have hν : censUncMeasure twoAtomLaw 1 (Iio 0) = 0 := by
    rw [← measureReal_eq_zero_iff, censUncMeasure, measureReal_def,
      Measure.map_apply measurable_fst measurableSet_Iio,
      Measure.restrict_apply (measurable_fst measurableSet_Iio), ← measureReal_def,
      measureReal_twoAtomLaw ((measurable_fst measurableSet_Iio).inter
        (measurableSet_censUncSet 1))]
    norm_num [censUncSet, indicator]
  have hleft : leftLim ⇑(prodInt (-nelsonAalenMap (censPair twoAtomLaw 1))) 0 = 1 := by
    rw [leftLim_prodInt hA, stieltjesInt_stieltjesInt_Iic boundedVariationOn_censPair_fst
      measurable_inv_censPair_snd' (abs_neg_inv_censPair_snd_le hτ)
      (neg_nelsonAalenMap_censPair_apply hτ) measurableSet_Iio
      (measurable_leftLim_prodInt hA) abs_leftLim_prodInt_le, coe_censPair_fst_eq,
      stieltjesInt_measureReal_Iic _ 1 measurableSet_Iio, setIntegral_measure_zero _ hν,
      mul_zero, add_zero]
  rw [kaplanMeierMap, prodInt_eq_leftLim_mul hA 0, hleft,
    vectorMeasure_neg_nelsonAalenMap_singleton hτ hA 0, naJump_twoAtomLaw]
  norm_num

/-- **Non-vacuity of `weakConv_kaplanMeier_censored_marginals`**: for `twoAtomLaw` (`Z` uniform
on `{0, 1}`, uncensored) and `τ = 1`, where `ΔΛ(1) = 1` (`naJump_twoAtomLaw_one`), the
Kaplan–Meier limit at `0` is `N(0, 1/4)`:
`S(0)² ∫_{(−∞, 0]} dν_τ / ((1 − ΔΛ) H̄²) = (1/4) · 1`. -/
theorem weakConv_kaplanMeier_censored_marginal_twoAtomLaw [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw twoAtomLaw)
        (fun n ω => Real.sqrt n • (kaplanMeierMap (censEmpPair 1 n ω) -
          kaplanMeierMap (censPair twoAtomLaw 1))) atTop
        (L.map fun h => prodIntDeriv (-nelsonAalenMap (censPair twoAtomLaw 1))
          (-nelsonAalenDeriv true (censPair twoAtomLaw 1).1 (censPair twoAtomLaw 1).2 h)) ∧
      (L.map fun h => prodIntDeriv (-nelsonAalenMap (censPair twoAtomLaw 1))
          (-nelsonAalenDeriv true (censPair twoAtomLaw 1).1 (censPair twoAtomLaw 1).2 h)).map
        (coordVec fun _ : Fin 1 => (0 : ℝ)) =
        multivariateGaussian 0 (Matrix.of fun _ _ => 1 / 4) := by
  obtain ⟨L, hL, -, hKM, hmarg⟩ :=
    weakConv_kaplanMeier_censored_marginals twoAtomLaw (τ := 1) censRiskSet_twoAtomLaw_pos
  refine ⟨L, hL, hKM, ?_⟩
  rw [hmarg 1 fun _ => 0]
  congr 1
  ext j l
  rw [Matrix.of_apply, Matrix.of_apply, min_self, kaplanMeierMap_twoAtomLaw_zero,
    greenwoodInt_twoAtomLaw]
  norm_num

end NonVacuity

end EmpiricalProcess
