/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootPollard

/-!
# Cattaneo, Jansson and Nagasawa (2020): Pollard's maximal inequality under Condition CRA

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219: Condition CRA (p. 2209), Theorem 1, displays
(9) and (10), and Lemma 1 (p. 2210); Supplemental Material (online appendix), Lemmas A.1 and A.3
(pp. 1–4), the bootstrap arguments of Lemmas A.6 and A.8 (pp. 6–8) and Lemma A.9 (pp. 8–9).

In the library's Condition CRA theorems, Pollard's maximal inequality (D. Pollard, *Asymptotics
via empirical processes*, Statist. Sci. 4 (1989), 341–354, Theorem 4.2, as used in the online
appendix, pp. 1, 4–8) enters as hypotheses:
`E* sup_Θ |(ℙₙ − P) mₙ(θ)| ≤ K₀ √(eₙ/n)` and
`E* sup_{‖θ − θ₀‖ < δ} |(ℙₙ − P)(mₙ(θ) − mₙ(θ₀))| ≤ C √(eₙ(δ)/n)` (`hmax0`, `hmax`), and the
same for the bootstrap process `ℙ*ₙ − ℙₙ`. Pollard's theorem gives them with `eₙ = P m̄ₙ²`,
`eₙ(δ) = P (d̄ₙ^δ)²` for uniformly manageable classes `𝓜ₙ = {mₙ(·, θ) : θ ∈ Θ}` and
`𝒟ₙ^δ = {mₙ(·, θ) − mₙ(·, θ₀) : θ ∈ Θ, ‖θ − θ₀‖ ≤ δ}` with envelopes `m̄ₙ`, `d̄ₙ^δ`
(Condition CRA (i) and (iii); manageability: D. Pollard, *Empirical Processes: Theory and
Applications* (1990), §7; Kim and Pollard (1990), *Cube root asymptotics*, Ann. Statist. 18,
p. 199). Manageability is not defined in the library. Here the hypotheses are derived from its
consequence for the library's uniform entropy integral, `J(2, 𝓕 | F) ≤ J`, and pointwise
separability of the classes, through the library's Theorem 2.14.1 of van der Vaart and Wellner
(2023), *Weak Convergence and Empirical Processes*, 2nd ed., p. 330, in the pointwise separable
form of `EmpiricalProcess.Literature.CubeRootPollard`
(`outerLIntegral_iSup_le_uniformEntropy_of_approx` and its bootstrap version). The constant is
`2 (1 + K J)`, with `K` the library's universal Rademacher constant.

## Main declarations

* `outerLIntegral_iSup_le_pollard`, `outerLIntegral_iSup_boot_le_pollard`: **Pollard's
  Theorem 4.2 in the library's form**: for a pointwise separable class `𝓕` with a measurable
  envelope `F ∈ L₂(P)` and `J(2, 𝓕 | F) ≤ J`, `E* ‖ℙₙ − P‖_𝓕 ≤ 2 (1 + K J) √(P F²/n)`, and the
  same for the bootstrap empirical process on `Pⁿ ⊗` (Efron's resampling measure).
* `outerLIntegral_iSup_crit_le_pollard`, `outerLIntegral_locSup_crit_le_pollard` and the
  bootstrap versions `outerLIntegral_iSup_crit_boot_le_pollard`,
  `outerLIntegral_locSup_crit_boot_le_pollard`: the same for the supremum over `Θ` and the
  localized supremum over `‖θ − θ₀‖ < δ` (through `𝒟^δ`), on the canonical spaces.
* `eventually_outerLIntegral_iSup_le_of_uniformEntropy`,
  `eventually_outerLIntegral_locSup_le_of_uniformEntropy`,
  `eventually_outerLIntegral_iSup_boot_le_of_uniformEntropy`,
  `eventually_outerLIntegral_locSup_boot_le_of_uniformEntropy`: **the hypotheses `hmax0` and
  `hmax` of the Condition CRA theorems in their exact shapes**, with `eₙ = P m̄ₙ²` and
  `eₙ(δ) = P (d̄ₙ^δ)²`: the sample form on `𝒳ⁿ` and the bootstrap form on `Ω × {1, …, n}ⁿ` for
  i.i.d. data on `(Ω, μ)`.
* `eventually_exists_countable_approx_incrClass`: pointwise separability of `𝒟ₙ^δ` from the
  separability hypothesis `hsep` of Lemma A.5 on the localized classes (proper `E`).
* `eventually_outerLIntegral_prodIncr_le_of_uniformEntropy`: the hypothesis `hmaxP` of Lemma A.9
  for the product classes `𝒟ₙ^δ · 𝒟ₙ^δ`, for i.i.d. data.
* Corollaries without Pollard hypotheses: `weakConv_estimator_argmax_of_CRA_iid_of_uniformEntropy`
  (display (9)), `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_uniformEntropy`
  (display (10)), `tendstoOuterProb_and_boundedOuterProb_of_CRA_iid_of_uniformEntropy` (Lemmas
  A.1 and A.3) and `tendstoOuterProb_ndHessian_of_uniformEntropy` (Lemma 1, `d = 1`).
* `pollard_ermCrit_of_uniformEntropy`: non-vacuity, all four forms for the empirical risk
  minimization classes of Section 4.4 (p. 2214).

## Literature input

None. The book result used (Theorem 2.14.1) is proved in the library.

## Deviations

* Uniform manageability is replaced by a bound on the library's uniform entropy integral at the
  upper limit `2`: `J(2, 𝓜ₙ | m̄ₙ) ≤ J_M` eventually, and for `𝒟ₙ^δ` the entropy hypothesis
  `hent` of Lemma A.5, which bounds `J(2, 𝒟ₙ^δ | d̄ₙ^δ)` uniformly because `J₀(x) → 0` as
  `x ↓ 0` (`uniformEntropyIntegral_mul_le`). Pollard's measurability (permissibility)
  condition is replaced by pointwise measurability of the classes (a countable subclass
  approximates every member pointwise; van der Vaart and Wellner (2023), Example 2.3.4,
  p. 174), called pointwise separability below. For `𝒟ₙ^δ` it follows from the hypothesis
  `hsep` of Lemma A.5 in the display theorems; for `𝓜ₙ` it is a hypothesis.
* The envelope `m̄ₙ` of Condition CRA (i) is an explicit measurable function in `L₂(P)`, and its
  moment condition is `qₙ P m̄ₙ² ≤ A₀` eventually (`hmom0`).
* The constants are not computed; the bounds hold for every `n ≥ 1` at which the entropy and
  separability conditions hold.
* Lemma A.9: the uniform entropy bound for the product class is a hypothesis (stability of
  uniform entropy under products is not in the library), and the data are i.i.d. (the library's
  Lemma A.9 assumes only identically distributed data). Lemma A.9 itself is not restated.
* The display (10) theorem `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid` of
  `EmpiricalProcess.Literature.CubeRootBootstrapA10` and the closed-ball versions of
  `EmpiricalProcess.Literature.CubeRootBootstrapBalls` take `hmax0`, `hmax` in the same shapes;
  the bootstrap lemmas above discharge them in the same way, and these theorems are not
  restated.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Pollard's Theorem 4.2 for pointwise separable classes -/

section General

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `‖F‖_{P,2} = (∫ F² dP)^{1/2}` for `F ∈ L₂(P)`. -/
theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_memLp {P : Measure 𝒳} {F : 𝒳 → ℝ}
    (hF : MemLp F 2 P) : eLpNorm F 2 P = ENNReal.ofReal (Real.sqrt (∫ z, F z ^ 2 ∂P)) := by
  rw [hF.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]

/-- The bound of Theorem 2.14.1 in the form of Pollard's Theorem 4.2: if `J(2, 𝓕 | F) ≤ J` and
`F ∈ L₂(P)`, then `n^{−1/2} · 2 (1 + K J(2, 𝓕 | F)) ‖F‖_{P,2} ≤ 2 (1 + K J) √(P F² / n)`. -/
theorem inv_sqrt_mul_entropyBound_le {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hF : MemLp F 2 P) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : uniformEntropyIntegral 𝓕 F 2 ≤ ENNReal.ofReal J) {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal (Real.sqrt n))⁻¹ *
        (2 * (1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) * eLpNorm F 2 P) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
        Real.sqrt ((∫ z, F z ^ 2 ∂P) / n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hI : 0 ≤ ∫ z, F z ^ 2 ∂P := integral_nonneg fun z => sq_nonneg _
  have hA := two_mul_one_add_rademacherConst_mul_le_ofReal hJ0 hJ
  have hC : 0 ≤ 2 * (1 + (rademacherConst : ℝ) * J) := by positivity
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_memLp hF, ← ENNReal.ofReal_inv_of_pos hs]
  calc _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J)) *
          ENNReal.ofReal (Real.sqrt (∫ z, F z ^ 2 ∂P))) := by gcongr
    _ = ENNReal.ofReal ((Real.sqrt n)⁻¹ * (2 * (1 + (rademacherConst : ℝ) * J) *
        Real.sqrt (∫ z, F z ^ 2 ∂P))) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
    _ = _ := by
        congr 1
        rw [Real.sqrt_div hI]
        ring

omit [MeasurableSpace 𝒳] in
/-- A family that is pointwise separable through a countable set of indices gives a pointwise
separable class: if every `g t`, `t ∈ U`, is the pointwise limit of `g (u k)` with
`u k ∈ S ⊆ U`, `S` countable, then the countable class `g(S) ⊆ g(U)` approximates every member
of `g(U)` pointwise. -/
theorem exists_countable_approx_image {T : Type*} {g : T → 𝒳 → ℝ} {U S : Set T} (hSU : S ⊆ U)
    (hS : S.Countable) (happrox : ∀ t ∈ U, ∃ u : ℕ → T, (∀ k, u k ∈ S) ∧
      ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g t z))) :
    ∃ 𝓖 ⊆ g '' U, 𝓖.Countable ∧ ∀ f ∈ g '' U, ∃ v : ℕ → 𝒳 → ℝ, (∀ k, v k ∈ 𝓖) ∧
      ∀ z, Tendsto (fun k => v k z) atTop (𝓝 (f z)) := by
  refine ⟨g '' S, image_mono hSU, hS.image g, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨u, huS, hu⟩ := happrox t ht
  exact ⟨fun k => g (u k), fun k => mem_image_of_mem g (huS k), hu⟩

omit [MeasurableSpace 𝒳] in
/-- The products `f₁ f₂`, `f₁, f₂ ∈ 𝓕`, of a pointwise separable class form a pointwise
separable class. -/
theorem exists_countable_approx_image2_mul {𝓕 : Set (𝒳 → ℝ)}
    (hsep : ∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
      ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z))) :
    ∃ 𝓖 ⊆ image2 (· * ·) 𝓕 𝓕, 𝓖.Countable ∧ ∀ f ∈ image2 (· * ·) 𝓕 𝓕,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)) := by
  obtain ⟨𝓖, h𝓖, h𝓖c, h𝓖a⟩ := hsep
  refine ⟨image2 (· * ·) 𝓖 𝓖, image2_subset h𝓖 h𝓖, h𝓖c.image2 h𝓖c _, ?_⟩
  rintro _ ⟨f1, hf1, f2, hf2, rfl⟩
  obtain ⟨g1, hg1, hl1⟩ := h𝓖a f1 hf1
  obtain ⟨g2, hg2, hl2⟩ := h𝓖a f2 hf2
  exact ⟨fun k => g1 k * g2 k, fun k => mem_image2_of_mem (hg1 k) (hg2 k),
    fun z => (hl1 z).mul (hl2 z)⟩

/-- **Pollard's maximal inequality** (Pollard (1989), Theorem 4.2) **in the library's form**:
for a class `𝓕` of measurable functions with a measurable envelope `F ∈ L₂(P)`, pointwise
separable (a countable `𝓖 ⊆ 𝓕` approximates every `f ∈ 𝓕` pointwise), with
`J(2, 𝓕 | F) ≤ J`, `E* ‖ℙₙ − P‖_𝓕 ≤ 2 (1 + K J) √(P F² / n)` for every `n ≥ 1`, where
`K = rademacherConst`. This is `outerLIntegral_iSup_le_uniformEntropy_of_approx` (Theorem 2.14.1
for pointwise separable families) for the identity family on `𝓕`.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem outerLIntegral_iSup_le_pollard (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓕, Measurable f)
    (hsep : ∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
      ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ : uniformEntropyIntegral 𝓕 F 2 ≤ ENNReal.ofReal J)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => ⨆ f ∈ 𝓕, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, f (x i) - ∫ z, f z ∂P|) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
        Real.sqrt ((∫ z, F z ^ 2 ∂P) / n)) := by
  obtain ⟨𝓖, h𝓖, h𝓖c, h𝓖a⟩ := hsep
  have hsub : (fun f : 𝒳 → ℝ => f) '' 𝓖 ⊆ 𝓕 := by
    rintro _ ⟨f, hf, rfl⟩
    exact h𝓖 hf
  exact (outerLIntegral_iSup_le_uniformEntropy_of_approx P (g := fun f => f) hm h𝓖 h𝓖c h𝓖a
    hFm hF hn).trans (inv_sqrt_mul_entropyBound_le hF2 hJ0
      ((uniformEntropyIntegral_mono_set hsub _ _).trans hJ) hn)

/-- **Pollard's maximal inequality for the bootstrap empirical process**: under the hypotheses of
`outerLIntegral_iSup_le_pollard`, on `Pⁿ ⊗` (Efron's resampling measure), with the bootstrap
sample `X*_j = X_{w_j}`, `E* ‖ℙ*ₙ − ℙₙ‖_𝓕 ≤ 2 (1 + K J) √(P F² / n)`. This is
`outerLIntegral_iSup_boot_le_uniformEntropy_of_approx` for the identity family on `𝓕`.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem outerLIntegral_iSup_boot_le_pollard (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓕, Measurable f)
    (hsep : ∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
      ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ : uniformEntropyIntegral 𝓕 F 2 ≤ ENNReal.ofReal J)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => ⨆ f ∈ 𝓕, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, f (p.1 (p.2 j)) -
          (n : ℝ)⁻¹ * ∑ i, f (p.1 i)|) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
        Real.sqrt ((∫ z, F z ^ 2 ∂P) / n)) := by
  obtain ⟨𝓖, h𝓖, h𝓖c, h𝓖a⟩ := hsep
  have hsub : (fun f : 𝒳 → ℝ => f) '' 𝓖 ⊆ 𝓕 := by
    rintro _ ⟨f, hf, rfl⟩
    exact h𝓖 hf
  exact (outerLIntegral_iSup_boot_le_uniformEntropy_of_approx P (g := fun f => f) hm h𝓖 h𝓖c
    h𝓖a hFm hF hn).trans (inv_sqrt_mul_entropyBound_le hF2 hJ0
      ((uniformEntropyIntegral_mono_set hsub _ _).trans hJ) hn)

/-- **Pollard's inequality for `𝓜 = {m(·, θ) : θ ∈ Θ}`** (Condition CRA (i), the form used in
the online appendix, p. 1): if `𝓜` is pointwise separable, `F ∈ L₂(P)` is a measurable envelope
of it and `J(2, 𝓜 | F) ≤ J`, then
`E* sup_{θ ∈ Θ} |ℙₙ m(θ) − P m(θ)| ≤ 2 (1 + K J) √(P F² / n)` for every `n ≥ 1`.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem outerLIntegral_iSup_crit_le_pollard (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : Type*} {Θ : Set T} {m : T → 𝒳 → ℝ} (hm : ∀ θ ∈ Θ, Measurable (m θ))
    (hsep : ∃ 𝓖 ⊆ m '' Θ, 𝓖.Countable ∧ ∀ f ∈ m '' Θ, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
      ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P) (hmF : ∀ θ ∈ Θ, ∀ z, |m θ z| ≤ F z)
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ : uniformEntropyIntegral (m '' Θ) F 2 ≤ ENNReal.ofReal J)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P|) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
        Real.sqrt ((∫ z, F z ^ 2 ∂P) / n)) := by
  refine (outerLIntegral_mono fun x => iSup₂_le fun θ hθ => le_iSup₂_of_le
    (f := fun f (_ : f ∈ m '' Θ) => ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, f (x i) - ∫ z, f z ∂P|)
    (m θ) (mem_image_of_mem m hθ) le_rfl).trans ?_
  exact outerLIntegral_iSup_le_pollard P (by rintro _ ⟨θ, hθ, rfl⟩; exact hm θ hθ) hsep hFm
    hF2 (by rintro _ ⟨θ, hθ, rfl⟩; exact hmF θ hθ) hJ0 hJ hn

/-- **Pollard's inequality for the bootstrap, `𝓜 = {m(·, θ) : θ ∈ Θ}`** (the form used in the
proofs of Lemmas A.6 and A.8, online appendix, pp. 6–8): under the hypotheses of
`outerLIntegral_iSup_crit_le_pollard`, on `Pⁿ ⊗` (Efron's resampling measure),
`E* sup_{θ ∈ Θ} |ℙ*ₙ m(θ) − ℙₙ m(θ)| ≤ 2 (1 + K J) √(P F² / n)` for every `n ≥ 1`.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem outerLIntegral_iSup_crit_boot_le_pollard (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : Type*} {Θ : Set T} {m : T → 𝒳 → ℝ} (hm : ∀ θ ∈ Θ, Measurable (m θ))
    (hsep : ∃ 𝓖 ⊆ m '' Θ, 𝓖.Countable ∧ ∀ f ∈ m '' Θ, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
      ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P) (hmF : ∀ θ ∈ Θ, ∀ z, |m θ z| ≤ F z)
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ : uniformEntropyIntegral (m '' Θ) F 2 ≤ ENNReal.ofReal J)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
          |sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => m θ z) p.1 θ|) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
        Real.sqrt ((∫ z, F z ^ 2 ∂P) / n)) := by
  refine (outerLIntegral_mono fun p => iSup₂_le fun θ hθ => le_iSup₂_of_le
    (f := fun f (_ : f ∈ m '' Θ) => ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, f (p.1 (p.2 j)) -
      (n : ℝ)⁻¹ * ∑ i, f (p.1 i)|)
    (m θ) (mem_image_of_mem m hθ) le_rfl).trans ?_
  exact outerLIntegral_iSup_boot_le_pollard P (by rintro _ ⟨θ, hθ, rfl⟩; exact hm θ hθ) hsep
    hFm hF2 (by rintro _ ⟨θ, hθ, rfl⟩; exact hmF θ hθ) hJ0 hJ hn

end General

/-! ### The localized classes `𝒟^δ` -/

section Local

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E]

/-- **Pollard's inequality for the classes `𝒟^δ`** (Condition CRA (iii), the form used in the
online appendix, pp. 4–5): if `ball θ₀ δ ⊆ Θ`, the criteria are integrable on `Θ`,
`𝒟^δ = {m(·, θ) − m(·, θ₀) : θ ∈ Θ, ‖θ − θ₀‖ ≤ δ}` is pointwise separable with a measurable
envelope `D ∈ L₂(P)` and `J(2, 𝒟^δ | D) ≤ J`, then
`E* sup_{‖θ − θ₀‖ < δ} |(ℙₙ − P)(m(θ) − m(θ₀))| ≤ 2 (1 + K J) √(P D² / n)` for every `n ≥ 1`.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem outerLIntegral_locSup_crit_le_pollard (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} {δ : ℝ} (hθ0 : θ0 ∈ Θ) (hball : ball θ0 δ ⊆ Θ) {m : E → 𝒳 → ℝ}
    (hm : ∀ θ, Measurable (m θ)) (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    (hsep : ∃ 𝓖 ⊆ incrClass Θ θ0 m δ, 𝓖.Countable ∧ ∀ f ∈ incrClass Θ θ0 m δ,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {D : 𝒳 → ℝ} (hDm : Measurable D) (hD2 : MemLp D 2 P)
    (hd : ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m θ z - m θ0 z| ≤ D z)
    {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : uniformEntropyIntegral (incrClass Θ θ0 m δ) D 2 ≤ ENNReal.ofReal J)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
        Real.sqrt ((∫ z, D z ^ 2 ∂P) / n)) := by
  have hle : ∀ x : Fin n → 𝒳, MEstimators.locSup
      (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ ≤
      ⨆ f ∈ incrClass Θ θ0 m δ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, f (x i) - ∫ z, f z ∂P| := by
    intro x
    refine iSup₂_le fun θ hθ => ?_
    have hθΘ : θ ∈ Θ := hball (mem_ball_iff_norm.2 hθ)
    refine le_iSup₂_of_le (fun z => m θ z - m θ0 z) ⟨θ, ⟨hθΘ, hθ.le⟩, rfl⟩ (le_of_eq ?_)
    beta_reduce
    rw [integral_sub (hmint θ hθΘ) (hmint θ0 hθ0), Finset.sum_sub_distrib]
    congr 2
    ring
  refine (outerLIntegral_mono hle).trans (outerLIntegral_iSup_le_pollard P ?_ hsep hDm hD2 ?_
    hJ0 hJ hn)
  · rintro _ ⟨θ, -, rfl⟩
    exact (hm θ).sub (hm θ0)
  · rintro _ ⟨θ, ⟨hθ, hθδ⟩, rfl⟩ z
    exact hd θ hθ hθδ z

/-- **Pollard's inequality for the bootstrap, classes `𝒟^δ`** (the form used in the proof of
Lemma A.8, online appendix, pp. 7–8): under the hypotheses of
`outerLIntegral_locSup_crit_le_pollard` (no integrability is needed), on `Pⁿ ⊗` (Efron's
resampling measure), `E* sup_{‖θ − θ₀‖ < δ} |(ℙ*ₙ − ℙₙ)(m(θ) − m(θ₀))| ≤ 2 (1 + K J) √(P D² / n)`
for every `n ≥ 1`, with the population second moment `P D²` on the right.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem outerLIntegral_locSup_crit_boot_le_pollard (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} {δ : ℝ} (hball : ball θ0 δ ⊆ Θ) {m : E → 𝒳 → ℝ}
    (hm : ∀ θ, Measurable (m θ))
    (hsep : ∃ 𝓖 ⊆ incrClass Θ θ0 m δ, 𝓖.Countable ∧ ∀ f ∈ incrClass Θ θ0 m δ,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {D : 𝒳 → ℝ} (hDm : Measurable D) (hD2 : MemLp D 2 P)
    (hd : ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m θ z - m θ0 z| ≤ D z)
    {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : uniformEntropyIntegral (incrClass Θ θ0 m δ) D 2 ≤ ENNReal.ofReal J)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => m θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
        Real.sqrt ((∫ z, D z ^ 2 ∂P) / n)) := by
  have hle : ∀ p : (Fin n → 𝒳) × (Fin n → Fin n), MEstimators.locSup
      (fun θ => sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)) θ -
        sampleMean (fun z θ => m θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ ≤
      ⨆ f ∈ incrClass Θ θ0 m δ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, f (p.1 (p.2 j)) -
        (n : ℝ)⁻¹ * ∑ i, f (p.1 i)| := by
    intro p
    refine iSup₂_le fun θ hθ => ?_
    refine le_iSup₂_of_le (fun z => m θ z - m θ0 z)
      ⟨θ, ⟨hball (mem_ball_iff_norm.2 hθ), hθ.le⟩, rfl⟩ (le_of_eq ?_)
    simp only [sampleMean, Finset.sum_sub_distrib]
    congr 2
    ring
  refine (outerLIntegral_mono hle).trans (outerLIntegral_iSup_boot_le_pollard P ?_ hsep hDm hD2
    ?_ hJ0 hJ hn)
  · rintro _ ⟨θ, -, rfl⟩
    exact (hm θ).sub (hm θ0)
  · rintro _ ⟨θ, ⟨hθ, hθδ⟩, rfl⟩ z
    exact hd θ hθ hθδ z

end Local

/-! ### The hypotheses of the Condition CRA theorems -/

section Eventually

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The hypothesis `hmax0` of the Condition CRA theorems, sample form** (as in
`weakConv_estimator_argmax_of_CRA_iid` and `tendstoOuterProb_and_boundedOuterProb_of_CRA_iid`):
if the classes `𝓜ₙ = {mₙ(·, θ) : θ ∈ Θ}` have measurable envelopes `m̄ₙ ∈ L₂(P)` (`F`), and
eventually `J(2, 𝓜ₙ | m̄ₙ) ≤ J` and `𝓜ₙ` is pointwise separable, then eventually
`E* sup_{θ ∈ Θ} |(ℙₙ − P) mₙ(θ)| ≤ K₀ √(eₙ/n)` with `K₀ = 2 (1 + K J)` and `eₙ = P m̄ₙ²`.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem eventually_outerLIntegral_iSup_le_of_uniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {T : Type*} {Θ : Set T} {m : ℕ → T → 𝒳 → ℝ}
    (hm : ∀ n θ, Measurable (m n θ)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hF2 : ∀ n, MemLp (F n) 2 P) (hmF : ∀ n, ∀ θ ∈ Θ, ∀ z, |m n θ z| ≤ F n z)
    {J : ℝ} (hJ0 : 0 ≤ J)
    (hent : ∀ᶠ n in atTop, uniformEntropyIntegral (m n '' Θ) (F n) 2 ≤ ENNReal.ofReal J)
    (hsep : ∀ᶠ n in atTop, ∃ 𝓖 ⊆ m n '' Θ, 𝓖.Countable ∧ ∀ f ∈ m n '' Θ,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z))) :
    ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P|) ≤
        ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
          Real.sqrt ((∫ z, F n z ^ 2 ∂P) / n)) := by
  filter_upwards [hent, hsep, eventually_gt_atTop 0] with n hJn hsn hn
  exact outerLIntegral_iSup_crit_le_pollard P (fun θ _ => hm n θ) hsn (hFm n) (hF2 n) (hmF n)
    hJ0 hJn hn

/-- **The hypothesis `hmax0` of the Condition CRA theorems, bootstrap form** (as in
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`): for
i.i.d. data `X i ∼ P` on `(Ω, μ)`, under the hypotheses of
`eventually_outerLIntegral_iSup_le_of_uniformEntropy`, eventually
`E* sup_{θ ∈ Θ} |(M̂*ₙ − M̂ₙ)(θ)| ≤ K₀ √(eₙ/n)` on `Ω × {1, …, n}ⁿ` under `μ ⊗` (Efron's
resampling measure), with `K₀ = 2 (1 + K J)` and `eₙ = P m̄ₙ²`.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem eventually_outerLIntegral_iSup_boot_le_of_uniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {T : Type*} {Θ : Set T} {m : ℕ → T → 𝒳 → ℝ}
    (hm : ∀ n θ, Measurable (m n θ)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hF2 : ∀ n, MemLp (F n) 2 P) (hmF : ∀ n, ∀ θ ∈ Θ, ∀ z, |m n θ z| ≤ F n z)
    {J : ℝ} (hJ0 : 0 ≤ J)
    (hent : ∀ᶠ n in atTop, uniformEntropyIntegral (m n '' Θ) (F n) 2 ≤ ENNReal.ofReal J)
    (hsep : ∀ᶠ n in atTop, ∃ 𝓖 ⊆ m n '' Θ, 𝓖.Countable ∧ ∀ f ∈ m n '' Θ,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z))) :
    ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
          Real.sqrt ((∫ z, F n z ^ 2 ∂P) / n)) := by
  filter_upwards [hent, hsep, eventually_gt_atTop 0] with n hJn hsn hn
  exact (outerLIntegral_comp_bootSample_le hX (hlawn n) (efronMeasure n)
    (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
      |sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)) θ -
        sampleMean (fun z θ => m n θ z) p.1 θ|)).trans
    (outerLIntegral_iSup_crit_boot_le_pollard P (fun θ _ => hm n θ) hsn (hFm n) (hF2 n)
      (hmF n) hJ0 hJn hn)

variable {E : Type*} [NormedAddCommGroup E]

/-- **The hypothesis `hmax` of the Condition CRA theorems, sample form** (as in
`weakConv_estimator_argmax_of_CRA_iid` and `tendstoOuterProb_and_boundedOuterProb_of_CRA_iid`):
if `ball θ₀ η ⊆ Θ`, the criteria are measurable and integrable on `Θ`, `d̄ₙ^δ ∈ L₂(P)` are
measurable envelopes of `𝒟ₙ^δ` (Condition CRA (iii)), and eventually, for `0 < δ < η`,
`J(2, 𝒟ₙ^δ | d̄ₙ^δ) ≤ J` and `𝒟ₙ^δ` is pointwise separable, then eventually, for `0 < δ < η`,
`E* sup_{‖θ − θ₀‖ < δ} |(ℙₙ − P)(mₙ(θ) − mₙ(θ₀))| ≤ C √(eₙ(δ)/n)` with `C = 2 (1 + K J)` and
`eₙ(δ) = P (d̄ₙ^δ)²`.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem eventually_outerLIntegral_locSup_le_of_uniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {J : ℝ} (hJ0 : 0 ≤ J)
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) 2 ≤ ENNReal.ofReal J)
    (hsep : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∃ 𝓖 ⊆ incrClass Θ θ0 (m n) δ, 𝓖.Countable ∧
      ∀ f ∈ incrClass Θ θ0 (m n) δ, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z))) :
    ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
          Real.sqrt ((∫ z, dbar n δ z ^ 2 ∂P) / n)) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  filter_upwards [hent, hsep, eventually_gt_atTop 0] with n hJn hsn hn δ hδ hδη
  exact outerLIntegral_locSup_crit_le_pollard P hθ0 ((ball_subset_ball hδη.le).trans hint)
    (hm n) (hmint n) (hsn δ hδ hδη) (hdm n δ) (hd2 n δ) (hd n δ) hJ0 (hJn δ hδ hδη) hn

/-- **The hypothesis `hmax` of the Condition CRA theorems, bootstrap form** (as in
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`): for
i.i.d. data `X i ∼ P` on `(Ω, μ)`, under the hypotheses of
`eventually_outerLIntegral_locSup_le_of_uniformEntropy` (no integrability is needed),
eventually, for `0 < δ < η`,
`E* sup_{‖θ − θ₀‖ < δ} |(M̂*ₙ − M̂ₙ)(θ) − (M̂*ₙ − M̂ₙ)(θ₀)| ≤ C √(eₙ(δ)/n)` under `μ ⊗` (Efron's
resampling measure), with `C = 2 (1 + K J)` and `eₙ(δ) = P (d̄ₙ^δ)²`.

**Non-vacuity.** Instantiated for the ERM classes in `pollard_ermCrit_of_uniformEntropy`. -/
theorem eventually_outerLIntegral_locSup_boot_le_of_uniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hint : ball θ0 η ⊆ Θ)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {J : ℝ} (hJ0 : 0 ≤ J)
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) 2 ≤ ENNReal.ofReal J)
    (hsep : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∃ 𝓖 ⊆ incrClass Θ θ0 (m n) δ, 𝓖.Countable ∧
      ∀ f ∈ incrClass Θ θ0 (m n) δ, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z))) :
    ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
          Real.sqrt ((∫ z, dbar n δ z ^ 2 ∂P) / n)) := by
  filter_upwards [hent, hsep, eventually_gt_atTop 0] with n hJn hsn hn δ hδ hδη
  exact (outerLIntegral_comp_bootSample_le hX (hlawn n) (efronMeasure n)
    (fun p => MEstimators.locSup
      (fun θ => sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)) θ -
        sampleMean (fun z θ => m n θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ)).trans
    (outerLIntegral_locSup_crit_boot_le_pollard P ((ball_subset_ball hδη.le).trans hint)
      (hm n) (hsn δ hδ hδη) (hdm n δ) (hd2 n δ) (hd n δ) hJ0 (hJn δ hδ hδη) hn)

/-- From `J₀(x) → 0` as `x ↓ 0`, the entropy hypothesis `hent` of Lemma A.5 gives a uniform
bound at the upper limit `2`: `J(2) ≤ J(aτ) ≤ a J(τ) ≤ a` with `a = max 2 τ / τ ≥ 1`, for `τ > 0`
with `J₀(τ) < 1` (`uniformEntropyIntegral_mul_le`). -/
private theorem exists_eventually_entropy_two_le {Θ : Set E} {θ0 : E} {η : ℝ}
    {m : ℕ → E → 𝒳 → ℝ} {dbar : ℕ → ℝ → 𝒳 → ℝ} {J0 : ℝ → ℝ≥0∞}
    (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) 2 ≤ ENNReal.ofReal J := by
  obtain ⟨τ, hτ1, hτ0⟩ :=
    ((hJ0.eventually (gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
  have hτ0' : (0 : ℝ) < τ := hτ0
  have ha : 1 ≤ max 2 τ / τ := (one_le_div hτ0').2 (le_max_right _ _)
  refine ⟨max 2 τ / τ, zero_le_one.trans ha, hent.mono fun n hn δ hδ hδη => ?_⟩
  have h := uniformEntropyIntegral_mul_le (incrClass Θ θ0 (m n) δ) (dbar n δ) ha τ
  rw [div_mul_cancel₀ _ hτ0'.ne'] at h
  calc uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) 2
      ≤ uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) (max 2 τ) :=
        uniformEntropyIntegral_mono _ _ (le_max_left _ _)
    _ ≤ ENNReal.ofReal (max 2 τ / τ) * J0 τ := h.trans (mul_le_mul' le_rfl (hn δ hδ hδη τ))
    _ ≤ ENNReal.ofReal (max 2 τ / τ) * 1 := mul_le_mul' le_rfl hτ1.le
    _ = ENNReal.ofReal (max 2 τ / τ) := mul_one _

/-- **The hypothesis `hmaxP` of Lemma A.9** (`condWeakConvOuterProb_bootLocProc_coordVec`;
online appendix, p. 8, "Pollard (1989, Theorem 4.2)" for the products of increments): for
i.i.d. data `X i ∼ P` on `(Ω, μ)`, if `d̄ₙ^δ` are measurable envelopes of `𝒟ₙ^δ` with
`P (d̄ₙ^{R/rₙ})⁴ < ∞` eventually (`hd4`), and eventually, for `δ = R/rₙ`, the product class
`𝒟ₙ^δ · 𝒟ₙ^δ = {f₁ f₂ : f₁, f₂ ∈ 𝒟ₙ^δ}` has `J(2, 𝒟ₙ^δ · 𝒟ₙ^δ | (d̄ₙ^δ)²) ≤ J` and `𝒟ₙ^δ` is
pointwise separable, then for every `R > 0` eventually
`E* sup_{θ₁, θ₂} |(ℙₙ − P)[(mₙ(θ₁) − mₙ(θ₀))(mₙ(θ₂) − mₙ(θ₀))]| ≤ C √(P (d̄ₙ^{R/rₙ})⁴ / n)`
with `C = 2 (1 + K J)`, the supremum over `θ₁, θ₂ ∈ Θ` with `‖θᵢ − θ₀‖ ≤ R/rₙ`. The uniform
entropy bound for the product class is a hypothesis (Pollard (1990), §5, derives it from the
manageability of `𝒟ₙ^δ`; that stability result is not in the library).

**Non-vacuity.** Not instantiated for a nondegenerate model: the library has no product-class
entropy bound for a nondegenerate example (degenerate instances, e.g. `d̄ₙ^δ = 0`, are
immediate). -/
theorem eventually_outerLIntegral_prodIncr_le_of_uniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {r : ℕ → ℝ} {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd4 : ∀ R, 0 < R → ∀ᶠ n in atTop, Integrable (fun z => dbar n (R / r n) z ^ 4) P)
    {J : ℝ} (hJ0 : 0 ≤ J)
    (hent : ∀ R, 0 < R → ∀ᶠ n in atTop, uniformEntropyIntegral
      (image2 (· * ·) (incrClass Θ θ0 (m n) (R / r n)) (incrClass Θ θ0 (m n) (R / r n)))
      (fun z => dbar n (R / r n) z ^ 2) 2 ≤ ENNReal.ofReal J)
    (hsep : ∀ R, 0 < R → ∀ᶠ n in atTop, ∃ 𝓖 ⊆ incrClass Θ θ0 (m n) (R / r n), 𝓖.Countable ∧
      ∀ f ∈ incrClass Θ θ0 (m n) (R / r n), ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z))) :
    ∀ R, 0 < R → ∀ᶠ n in atTop, outerLIntegral μ (fun ω =>
      ⨆ θ1 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n}, ⨆ θ2 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n},
        ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n, (m n θ1 (X i ω) - m n θ0 (X i ω)) *
          (m n θ2 (X i ω) - m n θ0 (X i ω)) -
          ∫ z, (m n θ1 z - m n θ0 z) * (m n θ2 z - m n θ0 z) ∂P|) ≤
        ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * J) *
          √((∫ z, dbar n (R / r n) z ^ 4 ∂P) / n)) := by
  intro R hR
  filter_upwards [hd4 R hR, hent R hR, hsep R hR, eventually_gt_atTop 0] with n h4 hJn hsn hn
  have hDm : Measurable fun z => dbar n (R / r n) z ^ 2 := (hdm n _).pow_const 2
  have hD2 : MemLp (fun z => dbar n (R / r n) z ^ 2) 2 P := by
    refine (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 ?_
    refine h4.congr (Eventually.of_forall fun z => ?_)
    show dbar n (R / r n) z ^ 4 = (dbar n (R / r n) z ^ 2) ^ 2
    ring
  have heq : ∫ z, dbar n (R / r n) z ^ 4 ∂P = ∫ z, (dbar n (R / r n) z ^ 2) ^ 2 ∂P :=
    integral_congr_ae (Eventually.of_forall fun z => by
      show dbar n (R / r n) z ^ 4 = (dbar n (R / r n) z ^ 2) ^ 2
      ring)
  refine (outerLIntegral_comp_sample_le hX (hlawn n) (fun x =>
    ⨆ θ1 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n}, ⨆ θ2 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n},
      ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n, (m n θ1 (x i) - m n θ0 (x i)) *
        (m n θ2 (x i) - m n θ0 (x i)) -
        ∫ z, (m n θ1 z - m n θ0 z) * (m n θ2 z - m n θ0 z) ∂P|)).trans ?_
  refine (outerLIntegral_mono fun x => iSup₂_le fun θ1 h1 => iSup₂_le fun θ2 h2 =>
    le_iSup₂_of_le (f := fun f (_ : f ∈ image2 (· * ·) (incrClass Θ θ0 (m n) (R / r n))
      (incrClass Θ θ0 (m n) (R / r n))) =>
        ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, f (x i) - ∫ z, f z ∂P|)
      ((fun z => m n θ1 z - m n θ0 z) * fun z => m n θ2 z - m n θ0 z)
      (mem_image2_of_mem ⟨θ1, h1, rfl⟩ ⟨θ2, h2, rfl⟩) le_rfl).trans ?_
  rw [heq]
  refine outerLIntegral_iSup_le_pollard P (𝓕 := image2 (· * ·)
    (incrClass Θ θ0 (m n) (R / r n)) (incrClass Θ θ0 (m n) (R / r n))) ?_
    (exists_countable_approx_image2_mul hsn) hDm hD2 ?_ hJ0 hJn hn
  · rintro _ ⟨_, ⟨θ1, -, rfl⟩, _, ⟨θ2, -, rfl⟩, rfl⟩
    exact ((hm n θ1).sub (hm n θ0)).mul ((hm n θ2).sub (hm n θ0))
  · rintro _ ⟨_, ⟨θ1, ⟨h1, h1δ⟩, rfl⟩, _, ⟨θ2, ⟨h2, h2δ⟩, rfl⟩, rfl⟩ z
    have e1 := hd n (R / r n) θ1 h1 h1δ z
    have e2 := hd n (R / r n) θ2 h2 h2δ z
    show |(m n θ1 z - m n θ0 z) * (m n θ2 z - m n θ0 z)| ≤ dbar n (R / r n) z ^ 2
    rw [abs_mul, sq]
    exact mul_le_mul e1 e2 (abs_nonneg _) ((abs_nonneg _).trans e1)

end Eventually

/-! ### Separability of `𝒟ₙ^δ` from the hypothesis of Lemma A.5 -/

section Separability

variable {𝒳 : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pointwise separability of `𝒟ₙ^δ` from the hypothesis `hsep` of Lemma A.5** (on the
localized classes `cubeRootClass`, for every compact `K`): if `E` is proper, `θ₀ ∈ Θ` and
`rₙ → ∞`, then eventually, for every `δ ≥ 0`, a countable subclass of
`𝒟ₙ^δ = {mₙ(·, θ) − mₙ(·, θ₀) : θ ∈ Θ, ‖θ − θ₀‖ ≤ δ}` approximates every member pointwise. On
`K = {‖s‖ ≤ rₙδ}` the localized class is `n^{−1/2} rₙ² 𝒟ₙ^δ` (`range_cubeRootClass_subset`);
divide by `n^{−1/2} rₙ² ≠ 0`. -/
theorem eventually_exists_countable_approx_incrClass [ProperSpace E] {Θ : Set E} {r : ℕ → ℝ}
    {θ0 : E} {m : ℕ → E → 𝒳 → ℝ} (hθ0 : θ0 ∈ Θ) (hr : Tendsto r atTop atTop)
    (hsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧ ∀ s, ∃ g : ℕ → 𝒳 → ℝ,
        (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z))) :
    ∀ᶠ n in atTop, ∀ δ, 0 ≤ δ → ∃ 𝓖 ⊆ incrClass Θ θ0 (m n) δ, 𝓖.Countable ∧
      ∀ f ∈ incrClass Θ θ0 (m n) δ, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)) := by
  filter_upwards [hr.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hrn hn δ hδ
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = (Real.sqrt n)⁻¹ * r n ^ 2 := ⟨_, rfl⟩
  have hc : c ≠ 0 := by
    have : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [hc_eq]
    positivity
  obtain ⟨𝓖, h𝓖, h𝓖c, h𝓖a⟩ := hsep (closedBall (0 : E) (r n * δ)) (isCompact_closedBall _ _) n
  have hsub := range_cubeRootClass_subset (r := r) (m := m) hθ0 (mul_nonneg hrn.le hδ)
    (fun s hs => mem_closedBall_zero_iff.1 hs) n
  rw [abs_of_pos hrn, mul_div_cancel_left₀ δ hrn.ne', ← hc_eq] at hsub
  refine ⟨(fun g z => c⁻¹ * g z) '' 𝓖, ?_, h𝓖c.image _, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨h, hh, rfl⟩ := hsub (h𝓖 hg)
    have hch : (fun z => c⁻¹ * (c * h z)) = h := funext fun z => by
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    show (fun z => c⁻¹ * (c * h z)) ∈ incrClass Θ θ0 (m n) δ
    rw [hch]
    exact hh
  · rintro _ ⟨θ, ⟨hθ, hθδ⟩, rfl⟩
    have hs : r n • (θ - θ0) ∈ closedBall (0 : E) (r n * δ) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hrn]
      exact mul_le_mul_of_nonneg_left hθδ hrn.le
    have hθ' : θ0 + (r n)⁻¹ • ((⟨_, hs⟩ : closedBall (0 : E) (r n * δ)) : E) = θ := by
      show θ0 + (r n)⁻¹ • (r n • (θ - θ0)) = θ
      rw [smul_smul, inv_mul_cancel₀ hrn.ne', one_smul, add_sub_cancel]
    have hmem : θ0 + (r n)⁻¹ • ((⟨_, hs⟩ : closedBall (0 : E) (r n * δ)) : E) ∈ Θ := by
      rw [hθ']
      exact hθ
    obtain ⟨g, hg, hgl⟩ := h𝓖a ⟨_, hs⟩
    refine ⟨fun k z => c⁻¹ * g k z, fun k => mem_image_of_mem _ (hg k), fun z => ?_⟩
    have h1 := (hgl z).const_mul c⁻¹
    rw [cubeRootClass_of_mem hmem, hθ', ← hc_eq, ← mul_assoc, inv_mul_cancel₀ hc,
      one_mul] at h1
    exact h1

end Separability

/-! ### The Condition CRA theorems without Pollard hypotheses -/

section Displays

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 1, display (9)** (p. 2210) **from Condition CRA, with Pollard's maximal inequality
discharged**: `weakConv_estimator_argmax_of_CRA_iid` with its hypotheses `hmax0`, `hmax`
(Pollard (1989), Theorem 4.2) replaced by
* for `𝓜ₙ = {mₙ(·, θ) : θ ∈ Θ}`: a measurable envelope `m̄ₙ ∈ L₂(P)` (`F`, `hmF`) with
  `qₙ P m̄ₙ² ≤ A₀` (`hmom0`, Condition CRA (i)), eventually `J(2, 𝓜ₙ | m̄ₙ) ≤ J_M` (`hentM`)
  and pointwise separability of `𝓜ₙ` (`hsepM`).
Nothing is added for `𝒟ₙ^δ`: the uniform entropy bound at `2` follows from `hJ0` and `hent` of
Lemma A.5, and the separability of `𝒟ₙ^δ` from `hpsep`
(`eventually_exists_countable_approx_incrClass`). The remaining hypotheses are those of
`weakConv_estimator_argmax_of_CRA_iid`; `hmax0` and `hmax` come from
`eventually_outerLIntegral_iSup_le_of_uniformEntropy` and
`eventually_outerLIntegral_locSup_le_of_uniformEntropy`, with `eₙ = P m̄ₙ²`.

**Non-vacuity.** Not instantiated here. For empirical risk minimization with any `Θ ⊆ ℝ`, the
hypotheses on `𝓜ₙ` hold with `m̄ₙ = 1`: `hentM` by `exists_uniformEntropyIntegral_ermCrit_le`
and `uniformEntropyIntegral_mono_set`, `hsepM` by `exists_countable_approx_ermCrit Θ` and
`exists_countable_approx_image` (the case `Θ = ℝ` is carried out in
`pollard_ermCrit_of_uniformEntropy`), and `hmom0` with `A₀ = 1` since `qₙ = 1` there. The other
hypotheses are those of `weakConv_estimator_argmax_of_CRA_iid` except `hmax0` and `hmax`; for a
compact `Θ` those on the model are verified in the proof of `weakConv_ermEstimator_argmax` (with
`η/2` for `η`), and for the law `ermExample` those on the limit process and on `θ̂ₙ` are
discharged in `weakConv_ermExample_argmax_of_pollard`. -/
theorem weakConv_estimator_argmax_of_CRA_iid_of_uniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {q : ℕ → ℝ}
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P) {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, m n θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ (-D2M0 θ0) h h)
    {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n)) (hF2 : ∀ n, MemLp (F n) 2 P)
    (hmF : ∀ n, ∀ θ ∈ Θ, ∀ z, |m n θ z| ≤ F n z) {A0 : ℝ}
    (hmom0 : ∀ᶠ n in atTop, q n * ∫ z, F n z ^ 2 ∂P ≤ A0) {JM : ℝ} (hJM : 0 ≤ JM)
    (hentM : ∀ᶠ n in atTop, uniformEntropyIntegral (m n '' Θ) (F n) 2 ≤ ENNReal.ofReal JM)
    (hsepM : ∀ᶠ n in atTop, ∃ 𝓖 ⊆ m n '' Θ, 𝓖.Countable ∧ ∀ f ∈ m n '' Θ,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {A : ℝ}
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hpsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hsmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ)
          (x, e))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (s : K), GK K n x s = localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    {θhat : ∀ n, (Fin n → 𝒳) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m n (θhat n x) (x i) + ε / r n ^ 2 < (n : ℝ)⁻¹ * ∑ i, m n θ (x i)})
      atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * (-D2M0 θ0) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * (-D2M0 θ0) s s <
        G0 ω (sl ω) + -(1 / 2) * (-D2M0 θ0) (sl ω) (sl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θhat n x - θ0)) atTop
      (P'.map sl) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hsepD := eventually_exists_countable_approx_incrClass hθ0 hr hpsep
  obtain ⟨JD, hJD, hentJ⟩ := exists_eventually_entropy_two_le hJ0 hent
  exact weakConv_estimator_argmax_of_CRA_iid P hη hint hr hrq hq hm hmint hdet hwsep hDM hD2M
    hD2unif hD2cont hD1 hκ hcoer (e0 := fun n => ∫ z, F n z ^ 2 ∂P)
    (eventually_outerLIntegral_iSup_le_of_uniformEntropy P hm hFm hF2 hmF hJM hentM hsepM)
    hmom0 hdm hd hd2
    (eventually_outerLIntegral_locSup_le_of_uniformEntropy P hη hint hm hmint hdm hd hd2
      hJD hentJ
      (hsepD.mono fun _ hn δ hδ _ => hn δ hδ.le))
    hmom hJ0 hent htail hlip hcov hpsep hsmeas hGK hG0K hG0Km hG0Ktight hG0Kmarg hθhatΘ hnear
    hslm hpath hltight

/-- **Theorem 1, display (10)** (p. 2210) **for the nonparametric bootstrap from Condition
CRA, with Pollard's maximal inequality discharged**:
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance` with its
hypotheses `hmax0`, `hmax` (Pollard (1989), Theorem 4.2, for the bootstrap process) and `hmom`
replaced by the conditions of `weakConv_estimator_argmax_of_CRA_iid_of_uniformEntropy`: an
envelope `m̄ₙ ∈ L₂(P)` of `𝓜ₙ` with `qₙ P m̄ₙ² ≤ A₀` (`hmom0`), `J(2, 𝓜ₙ | m̄ₙ) ≤ J_M`
(`hentM`) and pointwise separability of `𝓜ₙ` (`hsepM`); the uniform entropy bound for `𝒟ₙ^δ`
at `2` follows from `hJ0` and `hent`, the separability of `𝒟ₙ^δ` from `hsep`, and `hmom` is
`hmomA`. `hmax0` and `hmax` come from
`eventually_outerLIntegral_iSup_boot_le_of_uniformEntropy` and
`eventually_outerLIntegral_locSup_boot_le_of_uniformEntropy`, with `eₙ = P m̄ₙ²` and
`eₙ(δ) = P (d̄ₙ^δ)²`. The consistency `hθhat` and rate `hrate` remain hypotheses; they follow
from `tendstoOuterProb_and_boundedOuterProb_of_CRA_iid_of_uniformEntropy` (Lemmas A.1 and A.3)
under the same conditions and Condition CRA (i)–(ii), and near-maximization of `M̂ₙ` by `θ̂ₙ`.

**Non-vacuity.** Not instantiated here. For empirical risk minimization with any `Θ ⊆ ℝ` the
hypotheses on `𝓜ₙ` hold as in `weakConv_estimator_argmax_of_CRA_iid_of_uniformEntropy`. The
other hypotheses are those of the original theorem except `hmax0`, `hmax`; for a compact `Θ`
those on the model are verified in the proof of `condWeakConvOuterProb_ermBootstrap_argmax`, the
ERM instance of the original theorem, and for the law `ermExample` the data-model and
limit-process hypotheses are discharged in
`condWeakConvOuterProb_ermExample_bootstrap_argmax_of_pollard`. -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_uniformEntropy
    (P : Measure 𝒳) [IsProbabilityMeasure P] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmomA : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ} (hcovU : LocallyUniformCovariance P Θ θ0 r q m C0)
    (hsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧ ∀ s, ∃ g : ℕ → 𝒳 → ℝ,
        (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ) (x, e))
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n))
    (hθhat : TendstoOuterProb μ θhat atTop fun _ => θ0) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : TendstoOuterProb μ Ht atTop fun _ => H)
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n)) (hF2 : ∀ n, MemLp (F n) 2 P)
    (hmF : ∀ n, ∀ θ ∈ Θ, ∀ z, |m n θ z| ≤ F n z) {A0 : ℝ}
    (hmom0 : ∀ᶠ n in atTop, q n * ∫ z, F n z ^ 2 ∂P ≤ A0) {JM : ℝ} (hJM : 0 ≤ JM)
    (hentM : ∀ᶠ n in atTop, uniformEntropyIntegral (m n '' Θ) (F n) 2 ≤ ENNReal.ofReal JM)
    (hsepM : ∀ᶠ n in atTop, ∃ 𝓖 ⊆ m n '' Θ, 𝓖.Countable ∧ ∀ f ∈ m n '' Θ,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω' (s : K), G0K K ω' s = G0 ω' s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P', UpperSemicontinuous (fun s => G0 ω' s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω' →
        G0 ω' s + -(1 / 2) * H s s < G0 ω' (sl ω') + -(1 / 2) * H (sl ω') (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w => r n • (θt n ω w - θhat n ω)) atTop
      (P'.map sl) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hsepD := eventually_exists_countable_approx_incrClass hθ0 hr hsep
  obtain ⟨JD, hJD, hentJ⟩ := exists_eventually_entropy_two_le hJ0 hent
  exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance P
    hX hlawn hη hint hr hrq hq hm hmint hDM hD2M hD2unif hD2cont hD1 hdm hd hd2 hmomA hJ0 hent
    htail hlip hcovU hsep hmeas hθhatm hθhat hθhatΘ hrate hH hκ hcoer
    (e0 := fun n => ∫ z, F n z ^ 2 ∂P) (e := fun n δ => ∫ z, dbar n δ z ^ 2 ∂P)
    (eventually_outerLIntegral_iSup_boot_le_of_uniformEntropy P hX hlawn hm hFm hF2 hmF hJM
      hentM hsepM) hmom0
    (eventually_outerLIntegral_locSup_boot_le_of_uniformEntropy P hX hlawn hint hm hdm hd hd2
      hJD hentJ
      (hsepD.mono fun _ hn δ hδ _ => hn δ hδ.le))
    hmomA hG0K hG0Km hG0Ktight hG0Kmarg hθtm hθtΘ hnear hslm hpath hltight

/-- **Lemmas A.1 and A.3** (online appendix, pp. 1–4) **for i.i.d. data, with Pollard's maximal
inequality discharged**: `tendstoOuterProb_and_boundedOuterProb_of_CRA_iid` with its hypotheses
`hmax0`, `hmax` replaced by measurability and integrability of the criteria, an envelope
`m̄ₙ ∈ L₂(P)` of `𝓜ₙ` with `qₙ P m̄ₙ² ≤ A₀` (`hmom0`), envelopes `d̄ₙ^δ ∈ L₂(P)` of `𝒟ₙ^δ` with
`qₙ P (d̄ₙ^δ)² ≤ Aδ` (`hmom`, Condition CRA (iii)), and eventually the uniform entropy bounds
`J(2, 𝓜ₙ | m̄ₙ) ≤ J_M`, `J(2, 𝒟ₙ^δ | d̄ₙ^δ) ≤ J_D` and pointwise separability of `𝓜ₙ`, `𝒟ₙ^δ`.
The conclusions `θ̂ₙ →_P θ₀` and `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)` are the hypotheses `hθhat`, `hrate`
of `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_uniformEntropy`.

**Non-vacuity.** Not instantiated here. For empirical risk minimization with any `Θ ⊆ ℝ` the
envelope, entropy and separability hypotheses hold with `m̄ₙ = 1` and `d̄ₙ^δ = ermEnv θ₀ δ`
(`exists_uniformEntropyIntegral_ermCrit_le` with `uniformEntropyIntegral_mono_set`, and
`exists_countable_approx_ermCrit`; the case `Θ = ℝ` is carried out in
`pollard_ermCrit_of_uniformEntropy`). The original theorem's other hypotheses are verified for
a compact `Θ` in the proof of `condWeakConvOuterProb_ermBootstrap_argmax`. -/
theorem tendstoOuterProb_and_boundedOuterProb_of_CRA_iid_of_uniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P) {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, m n θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ (-D2M0 θ0) h h)
    {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n)) (hF2 : ∀ n, MemLp (F n) 2 P)
    (hmF : ∀ n, ∀ θ ∈ Θ, ∀ z, |m n θ z| ≤ F n z) {A0 : ℝ}
    (hmom0 : ∀ᶠ n in atTop, q n * ∫ z, F n z ^ 2 ∂P ≤ A0) {JM : ℝ} (hJM : 0 ≤ JM)
    (hentM : ∀ᶠ n in atTop, uniformEntropyIntegral (m n '' Θ) (F n) 2 ≤ ENNReal.ofReal JM)
    (hsepM : ∀ᶠ n in atTop, ∃ 𝓖 ⊆ m n '' Θ, 𝓖.Countable ∧ ∀ f ∈ m n '' Θ,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {A : ℝ}
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {JD : ℝ} (hJD : 0 ≤ JD)
    (hentD : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) 2 ≤ ENNReal.ofReal JD)
    (hsepD : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∃ 𝓖 ⊆ incrClass Θ θ0 (m n) δ, 𝓖.Countable ∧
      ∀ f ∈ incrClass Θ θ0 (m n) δ, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {θhat : ℕ → Ω → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, m n (θhat n ω) (X i ω) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω)}) atTop (𝓝 0)) :
    TendstoOuterProb μ θhat atTop (fun _ => θ0) ∧
      MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖ :=
  tendstoOuterProb_and_boundedOuterProb_of_CRA_iid P hX hlawn hη hint hr hrq hq hdet hwsep hDM
    hD2M hD2unif hD2cont hD1 hκ hcoer (e0 := fun n => ∫ z, F n z ^ 2 ∂P)
    (e := fun n δ => ∫ z, dbar n δ z ^ 2 ∂P)
    (eventually_outerLIntegral_iSup_le_of_uniformEntropy P hm hFm hF2 hmF hJM hentM hsepM)
    hmom0
    (eventually_outerLIntegral_locSup_le_of_uniformEntropy P hη hint hm hmint hdm hd hd2 hJD
      hentD hsepD)
    hmom hθhatΘ hnear

/-- **Lemma 1** (p. 2210) **for `d = 1`, with Pollard's maximal inequality discharged**:
`tendstoOuterProb_ndHessian` for i.i.d. data `X i ∼ P` on `(Ω, μ)`, `M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(Xᵢ, θ)`
and `Mₙ(θ) = P mₙ(·, θ)`, with its hypothesis `hmax` replaced by measurability and
integrability of the criteria, envelopes `d̄ₙ^δ ∈ L₂(P)` of `𝒟ₙ^δ` with `qₙ P (d̄ₙ^δ)² ≤ Aδ`
(`hmom`), and eventually `J(2, 𝒟ₙ^δ | d̄ₙ^δ) ≤ J_D` and pointwise separability of `𝒟ₙ^δ` for
`0 < δ < η` (`eventually_outerLIntegral_locSup_le_of_uniformEntropy`, transferred to `(Ω, μ)`
by `outerLIntegral_comp_sample_le`).

**Non-vacuity.** Not instantiated here. For empirical risk minimization with any `Θ ⊆ ℝ` the
hypotheses on `𝒟ₙ^δ` hold with `d̄ₙ^δ = ermEnv θ₀ δ`, as in
`tendstoOuterProb_and_boundedOuterProb_of_CRA_iid_of_uniformEntropy`; the original theorem's
other hypotheses are verified for a compact `Θ` in the proof of
`condWeakConvOuterProb_ermBootstrap_argmax`, which uses it. -/
theorem tendstoOuterProb_ndHessian_of_uniformEntropy (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set ℝ} {θ0 η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ) {r q : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → ℝ → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {DM D2M : ℕ → ℝ → ℝ} {D2M0 : ℝ → ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, |D2M n θ - D2M0 θ| ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {A : ℝ}
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {JD : ℝ} (hJD : 0 ≤ JD)
    (hentD : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) 2 ≤ ENNReal.ofReal JD)
    (hsepD : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∃ 𝓖 ⊆ incrClass Θ θ0 (m n) δ, 𝓖.Countable ∧
      ∀ f ∈ incrClass Θ θ0 (m n) δ, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)))
    {θhat : ℕ → Ω → ℝ}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {ε : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hrε : Tendsto (fun n => r n * ε n) atTop atTop) :
    TendstoOuterProb μ (fun n ω => ndHessian (sampleMean (fun z θ => m n θ z)
      (fun i : Fin n => X i ω)) (θhat n ω) (ε n)) atTop fun _ => -D2M0 θ0 := by
  have hmax := eventually_outerLIntegral_locSup_le_of_uniformEntropy P hη hint hm hmint hdm hd
    hd2 hJD hentD hsepD
  refine tendstoOuterProb_ndHessian (μ := μ) hη hr hrq hq (M := fun n θ => ∫ z, m n θ z ∂P)
    hDM hD2M hD2unif hD2cont
    (Mhat := fun n ω => sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω)
    (C := 2 * (1 + (rademacherConst : ℝ) * JD)) (e := fun n δ => ∫ z, dbar n δ z ^ 2 ∂P) ?_
    hmom hrate hεpos hε0 hrε
  filter_upwards [hmax] with n hn δ hδ hδη
  exact (outerLIntegral_comp_sample_le hX (hlawn n) (fun x => MEstimators.locSup
    (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ)).trans
    (hn δ hδ hδη)

end Displays

/-! ### Non-vacuity: empirical risk minimization -/

section Examples

/-- **Non-vacuity of the generic Pollard inequalities**: for the empirical risk minimization
criterion of Section 4.4 (p. 2214), `mₙ(·, θ) = m(·, θ)` (`ermCrit`), `Θ = ℝ`, the envelope
`m̄ = 1` and `d̄^δ = ermEnv θ₀ δ`, all hypotheses of
`eventually_outerLIntegral_iSup_le_of_uniformEntropy`,
`eventually_outerLIntegral_locSup_le_of_uniformEntropy` and their bootstrap versions hold (the
bootstrap ones on the canonical space `(ℕ → Bool × ℝ, P^∞)`, `Xᵢ(ω) = ωᵢ`), for every law `P`
and every `θ₀`, `η > 0`. The conclusions are weaker forms of the four bounds of
`exists_pollard_ermCrit`: for `Θ = ℝ`, eventually in `n` and for `0 < δ < η`, with the
bootstrap ones on the canonical space; they are obtained from the generic theorems with one
constant `C`. -/
theorem pollard_ermCrit_of_uniformEntropy (P : Measure (Bool × ℝ)) [IsProbabilityMeasure P]
    (θ0 : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ (univ : Set ℝ), ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
        ∫ z, ermCrit θ z ∂P|) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ _z, (1 : ℝ) ^ 2 ∂P) / n))) ∧
    (∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n))) ∧
    (∀ᶠ n in atTop, outerLIntegral ((Measure.infinitePi fun _ : ℕ => P).prod (efronMeasure n))
      (fun p => ⨆ θ ∈ (univ : Set ℝ), ENNReal.ofReal
        |sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => p.1 i) θ|) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ _z, (1 : ℝ) ^ 2 ∂P) / n))) ∧
    (∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral ((Measure.infinitePi fun _ : ℕ => P).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) (fun i : Fin n => p.1 i) θ)
          (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n))) := by
  obtain ⟨κ, hκ, hJ1, hJ2⟩ := exists_uniformEntropyIntegral_ermCrit_le
  have hm : ∀ (_ : ℕ) θ, Measurable (ermCrit θ) := fun _ θ => measurable_ermCrit θ
  have hF2 : ∀ _ : ℕ, MemLp (fun _ : Bool × ℝ => (1 : ℝ)) 2 P := fun _ => memLp_const 1
  have hmF : ∀ (_ : ℕ), ∀ θ ∈ (univ : Set ℝ), ∀ z, |ermCrit θ z| ≤ 1 :=
    fun _ θ _ z => abs_ermCrit_le_one θ z
  have hdm : ∀ (_ : ℕ) δ, Measurable (ermEnv θ0 δ) := fun _ δ => measurable_ermEnv θ0 δ
  have hd : ∀ (_ : ℕ) δ, ∀ θ ∈ (univ : Set ℝ), ‖θ - θ0‖ ≤ δ → ∀ z,
      |ermCrit θ z - ermCrit θ0 z| ≤ ermEnv θ0 δ z := fun _ δ θ _ hθ z =>
    abs_ermCrit_sub_le_ermEnv (by rwa [← Real.norm_eq_abs]) z
  have hd2 : ∀ (_ : ℕ) δ, MemLp (ermEnv θ0 δ) 2 P := fun _ δ =>
    MemLp.of_bound (measurable_ermEnv θ0 δ).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ermEnv_nonneg θ0 δ z)]
        exact ermEnv_le_one θ0 δ z)
  have hentM : ∀ᶠ _ : ℕ in atTop, uniformEntropyIntegral (ermCrit '' univ)
      (fun _ => (1 : ℝ)) 2 ≤ ENNReal.ofReal κ :=
    Eventually.of_forall fun _ => by rw [image_univ]; exact hJ1
  have hentD : ∀ᶠ _ : ℕ in atTop, ∀ δ, 0 < δ → δ < η →
      uniformEntropyIntegral (incrClass univ θ0 ermCrit δ) (ermEnv θ0 δ) 2 ≤ ENNReal.ofReal κ :=
    Eventually.of_forall fun _ δ _ _ => hJ2 θ0 δ
  have hsepM : ∀ᶠ _ : ℕ in atTop, ∃ 𝓖 ⊆ ermCrit '' univ, 𝓖.Countable ∧
      ∀ f ∈ ermCrit '' univ, ∃ g : ℕ → Bool × ℝ → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)) := by
    obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_ermCrit univ
    exact Eventually.of_forall fun _ => exists_countable_approx_image hSU hSc hS
  have hsepD : ∀ᶠ _ : ℕ in atTop, ∀ δ, 0 < δ → δ < η →
      ∃ 𝓖 ⊆ incrClass univ θ0 ermCrit δ, 𝓖.Countable ∧
        ∀ f ∈ incrClass univ θ0 ermCrit δ, ∃ g : ℕ → Bool × ℝ → ℝ, (∀ k, g k ∈ 𝓖) ∧
          ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z)) := by
    refine Eventually.of_forall fun _ δ _ _ => ?_
    obtain ⟨S, hSU, hSc, hS⟩ :=
      exists_countable_approx_ermCrit {θ | θ ∈ (univ : Set ℝ) ∧ ‖θ - θ0‖ ≤ δ}
    exact exists_countable_approx_image (g := fun θ z => ermCrit θ z - ermCrit θ0 z) hSU hSc
      fun θ hθ => (hS θ hθ).imp fun u hu => ⟨hu.1, fun z => (hu.2 z).sub tendsto_const_nhds⟩
  have hX : ∀ i, Measurable fun ω : ℕ → Bool × ℝ => ω i := fun i => measurable_pi_apply i
  refine ⟨2 * (1 + (rademacherConst : ℝ) * κ), by positivity,
    eventually_outerLIntegral_iSup_le_of_uniformEntropy P (m := fun _ => ermCrit)
      (F := fun _ _ => 1) hm (fun _ => measurable_const) hF2 hmF hκ hentM hsepM,
    eventually_outerLIntegral_locSup_le_of_uniformEntropy P (m := fun _ => ermCrit)
      (dbar := fun _ δ => ermEnv θ0 δ) hη (subset_univ _) hm
      (fun _ θ _ => integrable_ermCrit P θ) hdm hd hd2 hκ hentD hsepD,
    eventually_outerLIntegral_iSup_boot_le_of_uniformEntropy P hX
      (Measure.map_infinitePi_fin_eq_pi P) (m := fun _ => ermCrit) (F := fun _ _ => 1) hm
      (fun _ => measurable_const) hF2 hmF hκ hentM hsepM,
    eventually_outerLIntegral_locSup_boot_le_of_uniformEntropy P hX
      (Measure.map_infinitePi_fin_eq_pi P) (m := fun _ => ermCrit)
      (dbar := fun _ δ => ermEnv θ0 δ) (subset_univ (ball θ0 η)) hm hdm hd hd2 hκ hentD
      hsepD⟩

end Examples

end CubeRoot

end EmpiricalProcess
