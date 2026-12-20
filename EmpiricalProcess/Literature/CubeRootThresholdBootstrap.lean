/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootThreshold

/-!
# Cattaneo, Jansson and Nagasawa (2020): the bootstrap for one-dimensional threshold criteria

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), for criteria
of the form

`m(z, θ) = c(z) + τ(z) 1(t(z) ≤ θ)`,  `θ ∈ ℝ`,

with measurable `c`, `τ`, `t` and `|c|, |τ| ≤ 1` (`thrCrit`), `qₙ = 1` and `rₙ = n^{1/3}`.
`EmpiricalProcess.Literature.CubeRootThreshold` proves display (9) for these criteria. This file
proves display (10), the consistency of the reshaped Efron bootstrap
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½H₀s²}` conditionally on the data, in outer probability,
with the limit process constructed and no literature hypothesis.

## Main declarations

* `eventually_abs_incr_sub_le_of_hasDerivAt`, `locallyUniformCovariance_thrCrit`: Condition
  CRA (iv) in the locally uniform form `LocallyUniformCovariance` used by the paper's Lemma A.9,
  from the differentiability of `F₂ = F_{τ²}` near `θ₀` with a derivative continuous at `θ₀`.
* `exists_pollard_thrCrit_boot`: Pollard's maximal inequality for the bootstrap empirical
  process indexed by the threshold classes, in the two forms used in the proof of Theorem 1.
* `condWeakConvOuterProb_thrBootstrap_argmax`: **Theorem 1, display (10), for threshold
  criteria**, for any estimator `H̃ₙ` of `H₀` that is asymptotically equivalent to the numerical
  derivative estimator `H̃ₙ^{ND}` of Section 3.1.
* `condWeakConvOuterProb_thrBootstrap_argmax_of_ndHessian`: the case `H̃ₙ = H̃ₙ^{ND}`.

## Deviations

* Condition CRA (ii) is used in the form of `weakConv_thrEstimator_argmax`.
* For the locally uniform covariance condition, `F₂` is assumed differentiable on a ball around
  `θ₀` with a derivative continuous at `θ₀` (display (9) needs only differentiability at `θ₀`).
* The Hessian estimator is any `H̃ₙ` with `H̃ₙ − H̃ₙ^{ND} →_P 0`; its consistency `H̃ₙ →_P H₀`
  follows from Lemma 1 (`tendstoOuterProb_ndHessian`). This is how the maximum score estimator
  (`EmpiricalProcess.Literature.CubeRootMaxScoreBootstrap`) uses the theorem.
* The conclusion is existential in the limit process, as in `weakConv_thrEstimator_argmax`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Condition CRA (iv), locally uniform form -/

section Covariance

private theorem abs_min_le_abs_add_abs_aux (s t : ℝ) : |min s t| ≤ |s| + |t| := by
  rcases min_choice s t with h | h <;> rw [h] <;> linarith [abs_nonneg s, abs_nonneg t]

/-- **Second differences of a function differentiable near `θ₀`**: if `F' = f` on `ball θ₀ η`,
`f` is continuous at `θ₀`, `δₙ > 0` eventually and `δₙ → 0`, then for all `s, u` and `ε > 0`,
eventually, uniformly in `|θ − θ₀| ≤ δₙ`,
`|δₙ⁻¹ (F(θ) − F(θ + δₙ(0 ∧ u)) − F(θ + δₙ(s ∧ 0)) + F(θ + δₙ(s ∧ u)))
− f(θ₀)(s ∧ u − s ∧ 0 − 0 ∧ u)| ≤ ε`. -/
theorem eventually_abs_incr_sub_le_of_hasDerivAt {F f : ℝ → ℝ} {θ0 η : ℝ} (hη : 0 < η)
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt F (f θ) θ) (hfc : ContinuousAt f θ0)
    {δ : ℕ → ℝ} (hδpos : ∀ᶠ n in atTop, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (s u ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ θ : ℝ, ‖θ - θ0‖ ≤ δ n →
      |1 / δ n * (F θ - F (θ + δ n * min 0 u) - F (θ + δ n * min s 0) +
        F (θ + δ n * min s u)) - f θ0 * (min s u - min s 0 - min 0 u)| ≤ ε := by
  set R := |s| + |u| with hRdef
  have hR : 0 ≤ R := by positivity
  obtain ⟨ρ, hρ, hlin⟩ := exists_abs_sub_sub_mul_le_of_hasDerivAt hη hFd hfc
    (ε := ε / (3 * R + 1)) (by positivity)
  have hsmall : ∀ᶠ n in atTop, δ n * (1 + R) ≤ ρ := by
    have h := hδ0.mul_const (1 + R)
    rw [zero_mul] at h
    exact (h.eventually (ge_mem_nhds hρ))
  filter_upwards [hδpos, hsmall] with n hn hsn θ hθ
  set D : ℝ → ℝ := fun v => F (θ + δ n * v) - F θ - f θ0 * (δ n * v) with hDdef
  have hθ' : θ ∈ closedBall θ0 ρ := by
    rw [mem_closedBall, Real.dist_eq, ← Real.norm_eq_abs]
    nlinarith [hθ]
  have hD : ∀ v, |v| ≤ R → |D v| ≤ ε / (3 * R + 1) * (δ n * |v|) := by
    intro v hv
    have hmem : θ + δ n * v ∈ closedBall θ0 ρ := by
      rw [mem_closedBall, Real.dist_eq]
      rw [Real.norm_eq_abs] at hθ
      calc |θ + δ n * v - θ0| ≤ |θ - θ0| + |δ n * v| := by
            rw [show θ + δ n * v - θ0 = (θ - θ0) + δ n * v by ring]; exact abs_add_le _ _
        _ ≤ δ n + δ n * R := by
            rw [abs_mul, abs_of_pos hn]; gcongr
        _ ≤ ρ := by linarith
    have h := hlin θ hθ' _ hmem
    rw [show θ + δ n * v - θ = δ n * v by ring, abs_mul, abs_of_pos hn] at h
    exact h
  have hu1 := hD (min 0 u) ((abs_min_le_abs_add_abs_aux 0 u).trans (by simp [hRdef]))
  have hu2 := hD (min s 0) ((abs_min_le_abs_add_abs_aux s 0).trans (by simp [hRdef]))
  have hu3 := hD (min s u) (abs_min_le_abs_add_abs_aux s u)
  have hkey : 1 / δ n * (F θ - F (θ + δ n * min 0 u) - F (θ + δ n * min s 0) +
      F (θ + δ n * min s u)) - f θ0 * (min s u - min s 0 - min 0 u) =
      (D (min s u) - D (min 0 u) - D (min s 0)) / δ n := by
    simp only [hDdef]; field_simp; ring
  rw [hkey, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have hb1 : |min 0 u| ≤ R := (abs_min_le_abs_add_abs_aux 0 u).trans (by simp [hRdef])
  have hb2 : |min s 0| ≤ R := (abs_min_le_abs_add_abs_aux s 0).trans (by simp [hRdef])
  have hb3 : |min s u| ≤ R := abs_min_le_abs_add_abs_aux s u
  have htri : |D (min s u) - D (min 0 u) - D (min s 0)| ≤
      |D (min s u)| + |D (min 0 u)| + |D (min s 0)| := by
    have := abs_sub (D (min s u) - D (min 0 u)) (D (min s 0))
    have := abs_sub (D (min s u)) (D (min 0 u))
    linarith
  have hε' : ε / (3 * R + 1) * (δ n * (3 * R)) ≤ ε * δ n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hn.le, hε.le]
  have hsum : |D (min s u)| + |D (min 0 u)| + |D (min s 0)| ≤
      ε / (3 * R + 1) * (δ n * (3 * R)) := by
    have hc : 0 ≤ ε / (3 * R + 1) := by positivity
    calc |D (min s u)| + |D (min 0 u)| + |D (min s 0)| ≤
        ε / (3 * R + 1) * (δ n * |min s u|) + ε / (3 * R + 1) * (δ n * |min 0 u|) +
          ε / (3 * R + 1) * (δ n * |min s 0|) := by linarith
      _ = ε / (3 * R + 1) * (δ n * (|min s u| + |min 0 u| + |min s 0|)) := by ring
      _ ≤ ε / (3 * R + 1) * (δ n * (3 * R)) := by gcongr; linarith
  linarith

/-- **Condition CRA (iv) for threshold criteria, in the locally uniform form**
`LocallyUniformCovariance` (p. 2209; the form used in the paper's Lemma A.9, online appendix,
p. 9): for every `δₙ > 0` with `δₙ = O(rₙ⁻¹)`, uniformly in `|θ − θ₀| ≤ δₙ`,
`δₙ⁻¹ E[(m(θ + δₙs) − m(θ))(m(θ + δₙu) − m(θ))] → v (s ∧ u − s ∧ 0 − 0 ∧ u)`, the two-sided
Brownian covariance with `v = F₂'(θ₀)`, `F₂ = F_{τ²}` (`thrCdf`). Only the differentiability of
`F₂` on a ball around `θ₀` with a derivative continuous at `θ₀` is used; `rₙ → ∞` is used only
through `δₙ → 0`. -/
theorem locallyUniformCovariance_thrCrit {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsFiniteMeasure P] {c τ t : 𝒳 → ℝ} (hτ : Measurable τ) (ht : Measurable t)
    (hτ1 : ∀ z, |τ z| ≤ 1) (Θ : Set ℝ) {θ0 η : ℝ} (hη : 0 < η) {f2 : ℝ → ℝ}
    (hFd2 : ∀ θ ∈ ball θ0 η, HasDerivAt (thrCdf P (fun z => τ z ^ 2) t) (f2 θ) θ)
    (hf2c : ContinuousAt f2 θ0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    LocallyUniformCovariance P Θ θ0 r (fun _ => 1) (fun _ => thrCrit c τ t)
      (twoSidedBrownianCov (f2 θ0)) := by
  intro δ hδpos ⟨C, hC⟩ s u ε hε
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have hCr : Tendsto (fun n => C / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCr ?_ hC
    filter_upwards [hδpos] with n hn using hn.le
  filter_upwards [eventually_abs_incr_sub_le_of_hasDerivAt hη hFd2 hf2c hδpos hδ0 s u ε hε,
    hδpos] with n hn hpos θ _ hθ
  have hm : ∀ v w : ℝ, min (θ + δ n * v) (θ + δ n * w) = θ + δ n * min v w := fun v w => by
    rw [min_add_add_left, mul_min_of_nonneg _ _ hpos.le]
  have h1 := hm 0 u
  have h2 := hm s 0
  simp only [mul_zero, add_zero] at h1 h2
  simp only [smul_eq_mul, twoSidedBrownianCov]
  rw [integral_thrCrit_sub_mul_sub P hτ ht hτ1, h1, h2, hm s u]
  exact hn θ hθ

end Covariance

/-! ### Pollard's maximal inequality for the bootstrap -/

section Pollard

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Conversion of the bound of Theorem 2.14.1 to the form `C √(I / n)`. -/
private theorem inv_ofReal_sqrt_mul_le_aux {n : ℕ} (hn : 0 < n) {A : ℝ≥0∞} {C : ℝ}
    (hA : A ≤ ENNReal.ofReal C) (hC : 0 ≤ C) {I : ℝ} (hI : 0 ≤ I) :
    (ENNReal.ofReal (Real.sqrt n))⁻¹ * (A * ENNReal.ofReal (Real.sqrt I)) ≤
      ENNReal.ofReal (C * Real.sqrt (I / n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [← ENNReal.ofReal_inv_of_pos hs]
  calc ENNReal.ofReal (Real.sqrt n)⁻¹ * (A * ENNReal.ofReal (Real.sqrt I))
      ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt I)) := by
        gcongr
    _ = ENNReal.ofReal ((Real.sqrt n)⁻¹ * (C * Real.sqrt I)) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
    _ = ENNReal.ofReal (C * Real.sqrt (I / n)) := by
        rw [Real.sqrt_div hI]; ring_nf

/-- **Pollard's maximal inequality for the bootstrap empirical process of the threshold
classes** (Pollard (1989), *Asymptotics via empirical processes*, Statist. Sci. 4, Theorem 4.2,
applied conditionally on the data, in the two forms used in the proof of Theorem 1, online
appendix, pp. 6–8): there is a constant `C ≥ 0` such that for every law `P` of `z` and every
`n ≥ 1`, on `Pⁿ ⊗` (Efron's resampling measure), with `ℙ*ₙ` the empirical measure of the
bootstrap sample `X*_j = X_{w_j}`,
* `E* sup_{θ ∈ Θ} |ℙ*ₙ m(θ) − ℙₙ m(θ)| ≤ C √(4/n)` for every `Θ ⊆ ℝ` (envelope `2`);
* `E* sup_{|θ − θ₀| < δ} |(ℙ*ₙ − ℙₙ)(m(θ) − m(θ₀))| ≤ C √(P(d̄^δ)² / n)` for all `θ₀`, `δ`.
Proof: the library's Theorem 2.14.1 (van der Vaart and Wellner 2023, p. 330), applied
conditionally to i.i.d. sampling from `ℙₙ` and integrated with Jensen's inequality
(`outerLIntegral_iSup_boot_le_uniformEntropy_of_approx`), with the VC bound of Theorem 2.6.7
(p. 206). -/
theorem exists_pollard_thrCrit_boot {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ)
    (ht : Measurable t) (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}, 0 < n →
      (∀ Θ : Set ℝ, outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
          |sampleMean (fun z θ => thrCrit c τ t θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => thrCrit c τ t θ z) p.1 θ|) ≤
          ENNReal.ofReal (C * Real.sqrt (4 / n))) ∧
      (∀ θ0 δ : ℝ, outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => thrCrit c τ t θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => thrCrit c τ t θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, thrEnv τ t θ0 δ z ^ 2 ∂P) / n))) := by
  obtain ⟨κ, hκ, hJ1, hJ2⟩ := exists_uniformEntropyIntegral_thrCrit_le hc hτ ht hc1 hτ1
  have hm := measurable_thrCrit hc hτ ht
  refine ⟨2 * (1 + (rademacherConst : ℝ) * κ), by positivity, fun P _ n hn =>
    ⟨fun Θ => ?_, fun θ0 δ => ?_⟩⟩
  · obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_thrCrit c τ t Θ
    refine (outerLIntegral_iSup_boot_le_uniformEntropy_of_approx P (fun θ _ => hm θ) hSU hSc hS
      (measurable_const (a := (2 : ℝ))) (fun θ _ z => abs_thrCrit_le_two hc1 hτ1 θ z)
      hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P measurable_const
      (B := 2) (fun _ => by norm_num)]
    have hI : ∫ _ : 𝒳, (2 : ℝ) ^ 2 ∂P = 4 := by simp; norm_num
    rw [hI]
    exact inv_ofReal_sqrt_mul_le_aux hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      ((uniformEntropyIntegral_mono_set (image_subset_range _ _) _ _).trans hJ1))
      (by positivity) (by norm_num)
  · set U : Set ℝ := {θ | ‖θ - θ0‖ < δ}
    set g : ℝ → 𝒳 → ℝ := fun θ z => thrCrit c τ t θ z - thrCrit c τ t θ0 z
    obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_thrCrit c τ t U
    have hS' : ∀ θ ∈ U, ∃ u : ℕ → ℝ, (∀ k, u k ∈ S) ∧
        ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g θ z)) := by
      intro θ hθ
      obtain ⟨u, huS, hu⟩ := hS θ hθ
      exact ⟨u, huS, fun z => (hu z).sub tendsto_const_nhds⟩
    have hgF : ∀ θ ∈ U, ∀ z, |g θ z| ≤ thrEnv τ t θ0 δ z := fun θ hθ z =>
      abs_thrCrit_sub_le_thrEnv c τ t (by simpa [U, Real.norm_eq_abs] using hθ.le) z
    have hle : ∀ p : (Fin n → 𝒳) × (Fin n → Fin n), MEstimators.locSup
        (fun θ => sampleMean (fun z θ => thrCrit c τ t θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => thrCrit c τ t θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ ≤
        ⨆ θ ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, g θ (p.1 (p.2 j)) -
          (n : ℝ)⁻¹ * ∑ i, g θ (p.1 i)| := by
      intro p
      refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ (show θ ∈ U from hθ) (le_of_eq ?_)
      simp only [g, sampleMean, Finset.sum_sub_distrib]
      ring_nf
    refine (outerLIntegral_mono hle).trans ?_
    refine (outerLIntegral_iSup_boot_le_uniformEntropy_of_approx P
      (fun θ _ => (hm θ).sub (hm θ0)) hSU hSc hS' (measurable_thrEnv hτ ht θ0 δ) hgF hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P (measurable_thrEnv hτ ht θ0 δ)
      (B := 1) (fun z => by
        rw [abs_of_nonneg (thrEnv_nonneg τ t θ0 δ z)]; exact thrEnv_le_one hτ1 t θ0 δ z)]
    have hsub : g '' S ⊆ incrClass univ θ0 (thrCrit c τ t) δ := by
      rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨θ, ⟨mem_univ θ, (show θ ∈ U from hSU hθ).le⟩, rfl⟩
    exact inv_ofReal_sqrt_mul_le_aux hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      ((uniformEntropyIntegral_mono_set hsub _ _).trans (hJ2 θ0 δ))) (by positivity)
      (integral_nonneg fun z => sq_nonneg _)

end Pollard

/-! ### Display (10) for threshold criteria -/

section Display10

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Theorem 1, display (10), for threshold criteria** (Cattaneo, Jansson and Nagasawa (2020),
p. 2210, with `qₙ = 1`, `rₙ = n^{1/3}`): for `m(z, θ) = c(z) + τ(z) 1(t(z) ≤ θ)` with measurable
`c`, `τ`, `t`, `|c|, |τ| ≤ 1`, i.i.d. data `Xᵢ ∼ P` on `(Ω, μ)`, a measurable approximate
maximizer `θ̂ₙ ∈ Θ` of `M̂ₙ(θ) = n⁻¹∑ᵢ m(Xᵢ, θ)`, an estimator `H̃ₙ` of `H₀` with
`H̃ₙ − H̃ₙ^{ND} →_P 0` (`H̃ₙ^{ND} = −(M̂ₙ(θ̂ₙ + 2εₙ) − 2M̂ₙ(θ̂ₙ) + M̂ₙ(θ̂ₙ − 2εₙ))/(4εₙ²)`, the
numerical derivative estimator of Section 3.1, with `εₙ → 0`, `rₙεₙ → ∞`), Efron's resampling
`w ∼ efronMeasure n` and a jointly measurable approximate maximizer `θ̃*ₙ ∈ Θ` of the reshaped
bootstrap criterion `M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½H̃ₙ(θ − θ̂ₙ)²`, there are a probability space
`(Ω', P')`, a two-sided Brownian motion `G₀` with variance parameter `v = F₂'(θ₀)` (centred
Gaussian, covariance `v (s ∧ u − s ∧ 0 − 0 ∧ u)`, every path continuous) and a measurable `sl`,
almost surely the unique maximizer of `s ↦ G₀(s) + ½ d'(θ₀) s²`, such that
`n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P sl` conditionally on the data, in outer probability
(`CondWeakConvOuterProb`). By `weakConv_thrEstimator_argmax`, `sl` is also the limit in law of
`n^{1/3}(θ̂ₙ − θ₀)`.

**Conditions**: those of `weakConv_thrEstimator_argmax`, with the derivative of `F₂ = F_{τ²}`
assumed to exist on `ball θ₀ η` and to be continuous at `θ₀` (`hFd2`, `hf2c`; used for the
locally uniform covariance condition of Lemma A.9).

**Derived here**: Condition CRA (i)–(v) and the measurability conditions (as in display (9));
the locally uniform covariance (`locallyUniformCovariance_thrCrit`); the consistency and rate of
`θ̂ₙ` (Lemmas A.1, A.3, `tendstoOuterProb_and_boundedOuterProb_of_CRA_iid`); `H̃ₙ →_P H₀`
(Lemma 1, `tendstoOuterProb_ndHessian`); Pollard's maximal inequality for the sample
(`exists_pollard_thrCrit`) and for the bootstrap sample (`exists_pollard_thrCrit_boot`); the limit
process (`exists_twoSidedBrownianMotion_limit`). The conclusion is
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`.

**Literature input.** None.

**Non-vacuity.** The maximum score instance `condWeakConvOuterProb_msBootstrap_argmax` and its
concrete example `condWeakConvOuterProb_msExample_bootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreBootstrap`) use this theorem with `v > 0`. -/
theorem condWeakConvOuterProb_thrBootstrap_argmax (P : Measure 𝒳) [IsProbabilityMeasure P]
    {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ) (ht : Measurable t)
    (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1)
    {Θ : Set ℝ} (hΘ : IsCompact Θ) {θ0 η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    (hF : Continuous (thrCdf P (fun z => |τ z|) t)) {f : ℝ → ℝ}
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (thrCdf P (fun z => |τ z|) t) (f θ) θ)
    (hfc : ContinuousOn f (ball θ0 η)) {f2 : ℝ → ℝ}
    (hFd2 : ∀ θ ∈ ball θ0 η, HasDerivAt (thrCdf P (fun z => τ z ^ 2) t) (f2 θ) θ)
    (hf2c : ContinuousAt f2 θ0) {d d' : ℝ → ℝ}
    (hDd : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ∫ z, thrCrit c τ t θ z ∂P) (d θ) θ)
    (hdd : ∀ θ ∈ ball θ0 η, HasDerivAt d (d' θ) θ) (hd'c : ContinuousAt d' θ0)
    (hd'0 : d' θ0 ≠ 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, thrCrit c τ t θ z ∂P < ∫ z, thrCrit c τ t θ0 z ∂P)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → ℝ} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, thrCrit c τ t (θhat n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, thrCrit c τ t θ (X i ω)})
      atTop (𝓝 0))
    {εn : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < εn n) (hε0 : Tendsto εn atTop (𝓝 0))
    (hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * εn n) atTop atTop)
    {Ht : ℕ → Ω → ℝ}
    (hHt : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < |Ht n ω -
      ndHessian (sampleMean (fun z θ => thrCrit c τ t θ z) (fun i : Fin n => X i ω))
        (θhat n ω) (εn n)|}) atTop (𝓝 0))
    {θt : ∀ n, Ω → (Fin n → Fin n) → ℝ} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => thrCrit c τ t θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => thrCrit c τ t θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1 • ContinuousLinearMap.mul ℝ ℝ) (θt n p.1 p.2) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => thrCrit c τ t θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => thrCrit c τ t θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1 • ContinuousLinearMap.mul ℝ ℝ) θ}) atTop (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov (f2 θ0)) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
        G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2) ∧
      CondWeakConvOuterProb μ
        (fun n ω => (efronMeasure n).map fun w =>
          (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) := by
  set m : ℝ → 𝒳 → ℝ := thrCrit c τ t with hmdef
  have hm : ∀ θ, Measurable (m θ) := measurable_thrCrit hc hτ ht
  have hmi : ∀ θ, Integrable (m θ) P := integrable_thrCrit P hc hτ ht hc1 hτ1
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : ℝ → ℝ := fun θ => ∫ z, m θ z ∂P with hM0
  have hη2 : 0 < η / 2 := by linarith
  have hball2 : ball θ0 (η / 2) ⊆ ball θ0 η := ball_subset_ball (by linarith)
  have hint2 : ball θ0 (η / 2) ⊆ Θ := hball2.trans hint
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  -- the population criterion and its derivatives
  have hM0cont : Continuous M0 := continuous_integral_thrCrit P hc hτ ht hc1 hτ1 hF
  have hlocmax : IsLocalMax M0 θ0 := by
    filter_upwards [ball_mem_nhds θ0 hη] with θ hθ
    rcases eq_or_ne θ θ0 with h | hne
    · rw [h]
    · exact (huniq θ (hint hθ) hne).le
  have hd0 : d θ0 = 0 := hlocmax.hasDerivAt_eq_zero (hDd θ0 (mem_ball_self hη))
  have hd'neg : d' θ0 < 0 :=
    neg_of_isLocalMax_of_hasDerivAt (Filter.mem_of_superset (ball_mem_nhds θ0 hη) hDd)
      (hdd θ0 (mem_ball_self hη)) hd'0 hlocmax
  set DM : ℕ → ℝ → ℝ →L[ℝ] ℝ := fun _ θ => d θ • (1 : ℝ →L[ℝ] ℝ) with hDMdef
  set D2 : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun θ =>
    ContinuousLinearMap.toSpanSingleton ℝ (d' θ • (1 : ℝ →L[ℝ] ℝ)) with hD2def
  have hD2apply : ∀ θ h k : ℝ, D2 θ h k = d' θ * h * k := fun θ h k => by
    simp [hD2def]; ring
  have hDM : ∀ n, ∀ θ ∈ ball θ0 (η / 2), HasFDerivAt (fun θ => ∫ z, m θ z ∂P) (DM n θ) θ := by
    intro n θ hθ
    have h := (hDd θ (hball2 hθ)).hasFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (d θ) = d θ • (1 : ℝ →L[ℝ] ℝ) := by
      ext; simp
    rw [heq] at h
    exact h
  have hD2M : ∀ n, ∀ θ ∈ ball θ0 (η / 2), HasFDerivAt (DM n) (D2 θ) θ := by
    intro n θ hθ
    exact ((hdd θ (hball2 hθ)).smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt
  have hD2cont : ContinuousAt D2 θ0 := by
    have heq : D2 = fun θ => d' θ • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (1 : ℝ →L[ℝ] ℝ) := by
      funext θ
      refine ContinuousLinearMap.ext fun h => ContinuousLinearMap.ext fun k => ?_
      rw [hD2apply]; simp; ring
    rw [heq]
    exact hd'c.smul continuousAt_const
  have hκ : 0 < -d' θ0 / 2 := by linarith
  have hcoer : ∀ h : ℝ, 2 * (-d' θ0 / 2) * ‖h‖ ^ 2 ≤ (-D2 θ0) h h := by
    intro h
    rw [neg_apply, neg_apply, hD2apply, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => by simp [hDMdef, hd0]
  have hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ θ ∈ ball θ0 (η / 2),
      ‖(fun _ : ℕ => D2) n θ - D2 θ‖ ≤ ε := fun ε hε =>
    Eventually.of_forall fun θ _ => by simp [hε.le]
  -- Condition CRA (iii)
  have hw2 : Measurable fun z => τ z ^ 2 := hτ.pow_const 2
  have hw1 : Measurable fun z => |τ z| := continuous_abs.measurable.comp hτ
  have hτsq : ∀ z, |τ z ^ 2| ≤ |τ z| := fun z => by
    rw [abs_pow, sq_abs]; nlinarith [abs_nonneg (τ z), hτ1 z, sq_abs (τ z)]
  obtain ⟨L, hL0, hL⟩ := exists_abs_sub_le_mul_of_hasDerivAt hη hFd hfc
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_incrClass_thrCrit_le hc hτ ht
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      (1 : ℝ) * ∫ z, thrEnv τ t θ0 δ z ^ 2 ∂P ≤ (2 * L) * δ :=
    Eventually.of_forall fun n δ hδ hδη => by
    rw [one_mul, integral_thrEnv_sq P hτ ht hτ1 hδ.le]
    have h1 : θ0 + δ ∈ closedBall θ0 (η / 2) := by
      rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδη.le
    have h2 : θ0 - δ ∈ closedBall θ0 (η / 2) := by
      rw [mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact hδη.le
    have h3 := hL _ h1 _ h2
    have h4 := abs_thrCdf_sub_le P hw2 hw1 hτsq (fun z => hτ1 z) ht (θ0 + δ) (θ0 - δ)
    rw [show θ0 + δ - (θ0 - δ) = 2 * δ by ring, abs_of_pos (by linarith : (0 : ℝ) < 2 * δ)] at h3
    have h5 := le_abs_self (thrCdf P (fun z => τ z ^ 2) t (θ0 + δ) -
      thrCdf P (fun z => τ z ^ 2) t (θ0 - δ))
    linarith
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hcn.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- separability and measurability
  have happrox := fun K n =>
    exists_countable_approx_cubeRootClass_thrCrit c τ t Θ r θ0 K n (hr0 n)
  have hpsep : ∀ K : Set ℝ, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 (fun _ => m) K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 (fun _ => m) K n s z)) := by
    intro K _ n
    obtain ⟨S, hSc, hS⟩ := happrox K n
    refine ⟨cubeRootClass Θ r θ0 (fun _ => m) K n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨w, hwS, -, hwz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 (fun _ => m) K n (w k),
      fun k => mem_image_of_mem _ (hwS k), hwz⟩
  have hclassm : ∀ (K : Set ℝ) (n : ℕ) (s : K),
      Measurable (cubeRootClass Θ r θ0 (fun _ => m) K n s) := fun K n s =>
    measurable_cubeRootClass (fun _ θ => hm θ) n s
  have hsmeas : ∀ K : Set ℝ, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 (fun _ => m) K) n) δ) (x, e) := by
    intro K _ n δ _ e
    obtain ⟨S, hSc, hS⟩ := happrox K n
    refine measurable_indepSignedSup_of_approx (fun i u => (hclassm K n u).const_mul _) hSc
      (fun u => ?_) δ e
    obtain ⟨w, hwS, hw, hwz⟩ := hS u
    exact ⟨w, hwS, hw, fun i y => (hwz y).const_mul _⟩
  -- Pollard's maximal inequality for the sample
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_thrCrit hc hτ ht hc1 hτ1
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P|) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((fun _ : ℕ => (4 : ℝ)) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (hCp P (by omega)).1 Θ⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, thrEnv τ t θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ _ _ => (hCp P (by omega)).2 θ0 δ⟩
  -- Lemmas A.1 and A.3
  obtain ⟨hθhat, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_of_CRA_iid P hX hlawn hη2
    hint2 hr hrq (Eventually.of_forall fun _ => one_pos) (m := fun _ => m) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hM0, hε.le])
    (fun δ hδ => exists_gap_of_isCompact hΘ hM0cont.continuousOn huniq hδ) hDM hD2M
    hD2unif hD2cont hD1 hκ hcoer (e0 := fun _ => 4) (A0 := 4) hmax0
    (Eventually.of_forall fun _ => by norm_num) hmax hmom hθhatΘ hnear
  -- Lemma 1
  have hmaxμ : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral μ (fun ω => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m θ z) (fun i : Fin n => X i ω) θ - M0 θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, thrEnv τ t θ0 δ z ^ 2 ∂P) / n)) :=
    hmax.mono fun n hn δ hδ hδη => (outerLIntegral_comp_sample_le hX (hlawn n)
      (fun x => MEstimators.locSup (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i) -
        ∫ z, m θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ)).trans (hn δ hδ hδη)
  have hHnd := tendstoOuterProb_ndHessian (μ := μ) hη2 hr hrq
    (Eventually.of_forall fun _ => one_pos) (M := fun _ => M0) (DM := fun _ => d)
    (D2M := fun _ => d') (D2M0 := d') (fun _ θ hθ => hDd θ (hball2 hθ))
    (fun _ θ hθ => hdd θ (hball2 hθ)) (fun ε hε => Eventually.of_forall fun θ _ => by
      simp [hε.le]) hd'c hmaxμ hmom hrate hεpos hε0 hrε
  have hH : TendstoOuterProb μ (fun n ω => Ht n ω • ContinuousLinearMap.mul ℝ ℝ) atTop
      (fun _ => (-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) := by
    intro ε hε
    have h := (hHt (ε / 2) (half_pos hε)).add (hHnd (ε / 2) (half_pos hε))
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq] at hω
    have h1 : ε < |Ht n ω - -d' θ0| :=
      lt_of_lt_of_le hω (by rw [dist_eq_norm]; exact norm_smul_clmMul_sub_le _ _)
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨hc1', hc2'⟩ := hcon
    simp only [mem_ofPred_eq, not_lt, Real.dist_eq] at hc1' hc2'
    have := abs_sub_le (Ht n ω)
      (ndHessian (sampleMean (fun z θ => m θ z) (fun i : Fin n => X i ω)) (θhat n ω) (εn n))
      (-d' θ0)
    linarith
  -- Condition CRA (iv), locally uniform
  have hcovU := locallyUniformCovariance_thrCrit (c := c) P hτ ht hτ1 Θ hη hFd2 hf2c hr
  -- the bootstrap maximal inequalities on `Ω × {1, …, n}ⁿ`
  obtain ⟨Cb, -, hCb⟩ := exists_pollard_thrCrit_boot hc hτ ht hc1 hτ1
  have hmax0b : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((fun _ : ℕ => (4 : ℝ)) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m θ z) p.1 θ|)).trans ((hCb P (by omega)).1 Θ)⟩
  have hmaxb : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((∫ z, thrEnv τ t θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ _ _ => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ)).trans
      ((hCb P (by omega)).2 θ0 δ)⟩
  -- the limit process
  have hv0 : 0 ≤ f2 θ0 := by
    rw [← (hFd2 θ0 (mem_ball_self hη)).deriv]
    exact (thrCdf_mono P hw2 (fun z => (hτsq z).trans (hτ1 z)) (fun z => sq_nonneg _)
      ht).deriv_nonneg
  obtain ⟨Ω', _, P', G0, G0K, sl, hP', hG0c, hG0, hG0K, hG0Km, hG0Kt, hG0Kmarg, hslm, hpath⟩ :=
    exists_twoSidedBrownianMotion_limit (f2 θ0) (-d' θ0 / 2) hv0 hκ
  have e : ∀ ω s, G0 ω s - -d' θ0 / 2 * s ^ 2 = G0 ω s + d' θ0 * s ^ 2 / 2 :=
    fun ω s => by ring
  have hpath1 : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + d' θ0 * s ^ 2 / 2) ∧
      ∀ s, s ≠ sl ω → G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2 := by
    filter_upwards [hpath] with ω h
    simpa only [e] using h
  have hcoerH : ∀ h : ℝ, 2 * (-d' θ0 / 2) * ‖h‖ ^ 2 ≤
      ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) h h := by
    intro h
    rw [smul_clmMul_apply, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hquad : ∀ s : ℝ, -(1 / 2) * ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) s s =
      d' θ0 * s ^ 2 / 2 := fun s => by rw [smul_clmMul_apply]; ring
  have hpathH : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s +
      -(1 / 2) * ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) s s <
        G0 ω (sl ω) + -(1 / 2) * ((-d' θ0) • ContinuousLinearMap.mul ℝ ℝ) (sl ω) (sl ω) := by
    simp_rw [hquad]; exact hpath1
  have hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    have : IsFiniteMeasure (P'.map sl) := Measure.isFiniteMeasure_map _ _
    obtain ⟨K, hK, hKc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P'.map sl)) (ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨K, hK, ?_⟩
    have h := hKc _ rfl
    rwa [Measure.map_apply hslm hK.isClosed.measurableSet.compl] at h
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm, hpath1.mono fun ω h => h.2, ?_⟩
  exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance P
    hX hlawn hη2 hint2 hr hrq (Eventually.of_forall fun _ => one_pos) (m := fun _ => m)
    (fun _ θ => hm θ) (fun _ θ _ => hmi θ) hDM hD2M hD2unif hD2cont hD1
    (dbar := fun _ δ => thrEnv τ t θ0 δ) (fun _ δ => measurable_thrEnv hτ ht θ0 δ)
    (fun _ δ θ _ hθ z => abs_thrCrit_sub_le_thrEnv c τ t
      (by simpa [Real.norm_eq_abs] using hθ) z)
    (fun _ δ => MemLp.of_bound (measurable_thrEnv hτ ht θ0 δ).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (thrEnv_nonneg _ _ _ _ _)]
        exact thrEnv_le_one hτ1 _ _ _ _))
    hmom hJ0 (Eventually.of_forall fun n δ _ _ x => hJ Θ θ0 δ x)
    (fun R _ ε hε => ⟨1, Eventually.of_forall fun n => by
      have : {z : 𝒳 | (1 : ℝ) < 1 * thrEnv τ t θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, one_mul, mem_empty_iff_false, iff_false, not_lt]
        exact thrEnv_le_one hτ1 _ _ _ _
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R hR => ⟨L, by
      have hRr : Tendsto (fun n => R / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
      filter_upwards [hRr.eventually (ge_mem_nhds (half_pos hη))] with n hn θ θ' hθ hθ'
      rw [hmdef, integral_abs_thrCrit_sub_eq P hτ ht hτ1, Real.norm_eq_abs]
      refine hL θ ?_ θ' ?_
      · rw [mem_closedBall, Real.dist_eq]; rw [Real.norm_eq_abs] at hθ; linarith
      · rw [mem_closedBall, Real.dist_eq]; rw [Real.norm_eq_abs] at hθ'; linarith⟩)
    hcovU hpsep hsmeas hθhatm hθhat hθhatΘ hrate hH hκ hcoerH (e0 := fun _ => 4) (A0 := 4)
    hmax0b (Eventually.of_forall fun _ => by norm_num) hmaxb hmom hG0K
    (fun K hK => (hG0Km K hK).aemeasurable) hG0Kt hG0Kmarg hθtm hθtΘ hnearb hslm hpathH hltight

/-- **Display (10) for threshold criteria with the numerical derivative estimator**
`H̃ₙ = H̃ₙ^{ND}` of Section 3.1 (p. 2210): `condWeakConvOuterProb_thrBootstrap_argmax` with
`H̃ₙ − H̃ₙ^{ND} = 0`. The conditions and the conclusion are those of that theorem.

**Non-vacuity.** As for `condWeakConvOuterProb_thrBootstrap_argmax`: the conditions on `P` are
those satisfied by `msExample` (`EmpiricalProcess.Literature.CubeRootMaxScoreBootstrap`), and
measurable exact and near maximizers exist for the maximum score criterion there. -/
theorem condWeakConvOuterProb_thrBootstrap_argmax_of_ndHessian (P : Measure 𝒳)
    [IsProbabilityMeasure P]
    {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ) (ht : Measurable t)
    (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1)
    {Θ : Set ℝ} (hΘ : IsCompact Θ) {θ0 η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    (hF : Continuous (thrCdf P (fun z => |τ z|) t)) {f : ℝ → ℝ}
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (thrCdf P (fun z => |τ z|) t) (f θ) θ)
    (hfc : ContinuousOn f (ball θ0 η)) {f2 : ℝ → ℝ}
    (hFd2 : ∀ θ ∈ ball θ0 η, HasDerivAt (thrCdf P (fun z => τ z ^ 2) t) (f2 θ) θ)
    (hf2c : ContinuousAt f2 θ0) {d d' : ℝ → ℝ}
    (hDd : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ∫ z, thrCrit c τ t θ z ∂P) (d θ) θ)
    (hdd : ∀ θ ∈ ball θ0 η, HasDerivAt d (d' θ) θ) (hd'c : ContinuousAt d' θ0)
    (hd'0 : d' θ0 ≠ 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, thrCrit c τ t θ z ∂P < ∫ z, thrCrit c τ t θ0 z ∂P)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → ℝ} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, thrCrit c τ t (θhat n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, thrCrit c τ t θ (X i ω)})
      atTop (𝓝 0))
    {εn : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < εn n) (hε0 : Tendsto εn atTop (𝓝 0))
    (hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * εn n) atTop atTop)
    {θt : ∀ n, Ω → (Fin n → Fin n) → ℝ} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => thrCrit c τ t θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => thrCrit c τ t θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (ndHessianBilin (sampleMean (fun z θ => thrCrit c τ t θ z)
            (fun i : Fin n => X i p.1)) (θhat n p.1) (εn n)) (θt n p.1 p.2) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => thrCrit c τ t θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => thrCrit c τ t θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (ndHessianBilin (sampleMean (fun z θ => thrCrit c τ t θ z)
            (fun i : Fin n => X i p.1)) (θhat n p.1) (εn n)) θ}) atTop (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov (f2 θ0)) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
        G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2) ∧
      CondWeakConvOuterProb μ
        (fun n ω => (efronMeasure n).map fun w =>
          (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) :=
  condWeakConvOuterProb_thrBootstrap_argmax P hc hτ ht hc1 hτ1 hΘ hη hint hF hFd hfc hFd2 hf2c
    hDd hdd hd'c hd'0 huniq hX hlawn hθhatm hθhatΘ hnear hεpos hε0 hrε
    (Ht := fun n ω => ndHessian (sampleMean (fun z θ => thrCrit c τ t θ z)
      (fun i : Fin n => X i ω)) (θhat n ω) (εn n))
    (fun ε hε => tendsto_const_nhds.congr fun n => by
      simp only [sub_self, abs_zero, not_lt.2 hε.le, ofPred_false, measure_empty])
    hθtm hθtΘ hnearb

end Display10

end CubeRoot

end EmpiricalProcess
