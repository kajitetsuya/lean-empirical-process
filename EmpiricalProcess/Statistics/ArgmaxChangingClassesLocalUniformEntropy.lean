/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxChangingClassesLocalBracketing
import EmpiricalProcess.Donsker.ParametricVCType
import EmpiricalProcess.Donsker.RandomEntropySeparable
import EmpiricalProcess.Statistics.ArgmaxWindowClasses

/-!
# Theorem 3.2.10 under the uniform entropy condition (3.2.8), for general criterion functions

van der Vaart and Wellner (2023), §3.2.2, Theorem 3.2.10 (pp. 400–401), the uniform entropy
alternative (3.2.8). Let `X₁, X₂, …` be i.i.d. `P`, let `m_θ` (`θ ∈ E`, a real normed space) be
measurable criterion functions, `Θ` a neighborhood of `θ₀`, and let `M_δ` be envelopes of the
classes `𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}` (`MEstimators.critDiffClass`) for `0 < δ < δ₀`. Let
`φ > 0` with `‖M_δ‖_{P,2} ≤ φ(δ)` and `δ ↦ φ(δ)/δ^α` nonincreasing on `(0, δ₀)`, and let `rₙ → ∞`
solve `rₙ² φ(1/rₙ) = √n` (eventually), `aₙ = rₙ²`. This file derives, from (3.2.8) and the other
conditions of the theorem, the hypotheses of Theorem 2.11.24 (`ChangingClassUniformEntropy`) for
the localized classes `𝓕ₙ = {(rₙ²/√n)(m_{θ₀+h/rₙ} − m_θ₀) : h ∈ K}` (`localCritClass`), hence the
weak convergence of the localized criterion process and the argmax limit, through
`weakConv_localCrit_of_changingClass` and `ArgmaxLimits.weakConv_localCrit_argmax_add_drift`.
It is the uniform entropy sibling of
`EmpiricalProcess.Statistics.ArgmaxChangingClassesLocalBracketing` (the bracketing route (3.2.9)).

## Main declarations

* `NormalizedLocalUniformEntropy`: (3.2.8) in the book's normalization by `‖M_δ‖_{Q,2}`, in the
  library's packing / `ψ₂⁻¹` form, on `(0, 1]`.
* `exists_changingClassUniformEntropy_localCritClass`: from (3.2.8), the first two displays of
  Theorem 3.2.10, the rate equation and the library's measurability conditions on the localized
  classes, the localized classes (with the criterion scale set to `0` for finitely many `n`)
  satisfy the hypotheses of Theorem 2.11.24 on every bounded `K`.
* `weakConv_localCrit_of_normalizedLocalUniformEntropy`: the localized criterion process
  converges weakly in `ℓ^∞(K)` to a tight Gaussian limit with the given covariance.
* `weakConv_localCrit_argmax_of_normalizedLocalUniformEntropy`: **Theorem 3.2.10 (uniform entropy
  form)**, `rₙ(θ̂ₙ − θ₀) ⇝ ĥ`, with the hypotheses of Theorem 2.11.24 and the covariance
  condition derived.
* `normalizedLocalUniformEntropy_of_isVCType`: (3.2.8) holds when the classes `𝓜_δ` with
  envelopes `M_δ` are VC-type with constants independent of `δ`.
* `eventually_separable_localCritClass_of_continuousOn`,
  `eventually_measurable_signedSup_localCritClass_of_continuousOn`: the measurability
  conditions hold when `θ ↦ m_θ(x)` is continuous on `Θ`.
* Non-vacuity in the Gaussian mean model `m_θ(x) = θx − θ²/2` under `N(0, 1)`:
  `gaussMean_exists_changingClassUniformEntropy_localCritClass` and the end-to-end example
  `gaussMean_weakConv_localCrit_argmax_of_normalizedLocalUniformEntropy`, in which every
  hypothesis of Theorem 3.2.10 (uniform entropy form) is discharged.
* `not_changingClassUniformEntropy_localCritClass_windowCrit` (with the instance
  `not_changingClassUniformEntropy_localCritClass_windowCrit_example`): the localized classes of
  Example 3.2.13 (closed windows) are not pointwise separable, so this route does not apply to
  that example; it goes through the bracketing route.

## Hypotheses compared with the book

* The book: `θ` in an open subset of Euclidean space, `θ ↦ P m_θ` twice continuously
  differentiable at a point of maximum `θ₀`. Here `E` is any real normed space, `Θ` any
  neighborhood of `θ₀`, and the drift enters as in `ArgmaxLimits` (uniform convergence `hq` of
  `rₙ² P(m_{θ₀+h/rₙ} − m_θ₀)` on compacta to some `q`).
* (3.2.8) is in the library's uniform entropy convention (`uniformEntropyIntegrand`): packing
  numbers, `ψ₂⁻¹(m) = √log(1 + m)`, and the supremum over the empirical measures `Q` with
  `‖M_δ‖_{Q,2} > 0` (a subfamily of the book's finitely discrete `Q`). Since `D(ε) ≤ N(ε/2)` and
  `√log(1 + N) ≤ √log 2 + √log N` for `N ≥ 1`, the book's condition implies this one after the
  substitution `ε ↦ ε/2`; that comparison is not formalized. The integral is over `(0, 1]`; the
  book's `∫₀^∞` implies it (`normalizedLocalUniformEntropy_of_lintegral_Ioi_ne_top`).
* Measurability: the book says that (3.2.8) "includes the condition that the classes `𝓜_δ`
  satisfy the conditions of Theorem 2.14.1" (`P`-measurability). The library's Theorem 2.11.24
  uses instead pointwise separability of the classes and measurability of the symmetrized
  suprema (the fields `separable` and `measurable_signedSup` of `ChangingClassUniformEntropy`).
  Here these two predicates are assumed for the localized classes on each compact `K`, for all
  large `n` (`hsep`, `hmeas`); they hold when `θ ↦ m_θ(x)` is continuous on `Θ`
  (`eventually_separable_localCritClass_of_continuousOn`,
  `eventually_measurable_signedSup_localCritClass_of_continuousOn`). Pointwise separability is a
  hypothesis different from the book's `P`-measurability, and on the window example strictly
  stronger: it fails for the closed windows of Example 3.2.13
  (`not_changingClassUniformEntropy_localCritClass_windowCrit`), while those classes are
  `P`-measurable (plausibly, as an image-admissible Suslin VC class; this is not formalized).
* Envelopes, `φ > 0`, `‖M_δ‖_{P,2} ≤ φ(δ)` and the monotonicity of `φ(δ)/δ^α` are required only
  for `0 < δ < δ₀`; continuity of `φ` and `α < 2` are not used (they serve the rate theorem,
  which enters through the tightness hypothesis `hntight`). Envelopes are measurable (the book's
  `P*` becomes `P`).
* The first display is used as stated; the second in the `ε`-`δ` form `hdisp`; (3.2.11) is
  `hvar` with `v(g, h)` in place of `E(G(g) − G(h))²`, and the Gaussian limit is required to have
  covariance `(v(s, 0) + v(t, 0) − v(s, t))/2`; the book's proof identifies the covariance limit
  as `EG(g)G(h)`, which holds only when `G(0) = 0` almost surely (see
  `tendsto_cov_localCritClass_of_variogram`).
* The book's localized classes `(rₙ²/√n)𝓜_{K/rₙ}` miss the points with `‖h‖ = K`; here the
  envelope `M_{R/rₙ}` with `R > sup_K ‖h‖` is used. `aₙ = rₙ²` and the rate equation are assumed
  only eventually; the scale is replaced by `0` for the finitely many earlier `n`.
* The existence of a version of `G` with bounded uniformly continuous paths on compacta and
  Proposition A.2.25 are not proved here: the restrictions of `G` to compacta (tight in
  `ℓ^∞(K)`, Gaussian marginals), the maximizer `ĥ` and its tightness are inputs.

## Not formalized

* The comparison of the book's covering-number form of (3.2.8) with the library's packing form.
* The `P`-measurable form of the measurability conditions.
* Example 3.2.13 as a corollary of the general theorem through the uniform entropy route: it is
  blocked by pointwise separability (see above). The bracketing route (3.2.9), through
  `weakConv_localCrit_argmax_of_normalizedLocalBracketing` with (3.2.9) in the book's
  normalization for the window classes, `φ(δ) = c√δ` and `rₙ = (√n/c)^{2/3}`, is
  `WindowEstimator.weakConv_windowEstimator_of_normalizedLocalBracketing` in
  `EmpiricalProcess.Statistics.ArgmaxIntegralModeLocalBracketing`. Example 3.2.13 is also proved
  directly through Theorem 2.11.25 in `EmpiricalProcess.Statistics.ArgmaxIntegralMode`.
* Inside this theorem: the tightness of `rₙ(θ̂ₙ − θ₀)` from Theorem 3.2.5 and the drift from the
  two-term expansion (both are available separately in the library).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

section Condition

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E]

/-- **The uniform entropy condition (3.2.8)** (van der Vaart and Wellner (2023), p. 400) in the
book's normalization by the envelope, in the library's packing / `ψ₂⁻¹` form:
`∫₀¹ sup_{0<δ<δ₀} sup_Q ψ₂⁻¹(D(ε ‖M_δ‖_{Q,2}, 𝓜_δ, L₂(Q))) dε < ∞`, where
`𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}` (`MEstimators.critDiffClass`), `M_δ` is an envelope, and
`Q` ranges over the empirical measures with `‖M_δ‖_{Q,2} > 0` (`uniformEntropyIntegrand`). -/
def NormalizedLocalUniformEntropy (m : E → 𝒳 → ℝ) (θ0 : E) (M : ℝ → 𝒳 → ℝ) (δ0 : ℝ) :
    Prop :=
  ∫⁻ ε in Ioc 0 1, ⨆ δ ∈ Ioo 0 δ0,
    uniformEntropyIntegrand (MEstimators.critDiffClass m θ0 δ) (M δ) ε ≠ ⊤

/-- The book's form of (3.2.8), over `(0, ∞)`, implies `NormalizedLocalUniformEntropy`. -/
theorem normalizedLocalUniformEntropy_of_lintegral_Ioi_ne_top {m : E → 𝒳 → ℝ} {θ0 : E}
    {M : ℝ → 𝒳 → ℝ} {δ0 : ℝ}
    (h : ∫⁻ ε in Ioi 0, ⨆ δ ∈ Ioo 0 δ0,
      uniformEntropyIntegrand (MEstimators.critDiffClass m θ0 δ) (M δ) ε ≠ ⊤) :
    NormalizedLocalUniformEntropy m θ0 M δ0 :=
  ne_top_of_le_ne_top h (lintegral_mono_set Ioc_subset_Ioi_self)

/-- `J(δ, c𝓕 | cF) ≤ J(δ, 𝓕 | F)` for `c > 0`. -/
private theorem uniformEntropyIntegral_const_mul_image_le {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    uniformEntropyIntegral ((fun g z => c * g z) '' 𝓕) (fun z => c * F z) δ ≤
      uniformEntropyIntegral 𝓕 F δ := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  set Q := empiricalMeasure y
  have hnorm : ∀ g : 𝒳 → ℝ, eLpNorm (fun z => c * g z) 2 Q =
      ENNReal.ofReal c * eLpNorm g 2 Q := by
    intro g
    have h := eLpNorm_const_smul c g 2 Q
    rw [Real.eNorm_eq_ofReal hc.le] at h
    exact h
  have hy' : eLpNorm F 2 Q ≠ 0 := by
    rw [hnorm] at hy
    exact right_ne_zero_of_mul hy
  refine le_trans ?_ (sampleEntropyIntegral_le_uniform 𝓕 F y hy' δ)
  unfold sampleEntropyIntegral
  refine lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2 ?_)
  set b := (eLpNorm F 2 Q).toReal
  have hcb : (eLpNorm (fun z => c * F z) 2 Q).toReal = c * b := by
    rw [hnorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  rw [hcb]
  refine lpPackingNumber_le_of_mapsTo (fun g z => c⁻¹ * g z) ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    convert hg using 1
    funext z
    field_simp
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ hlt
    have hfg : (fun z => c * g z) - (fun z => c * g' z) = fun z => c * (g - g') z := by
      funext z; simp only [Pi.sub_apply]; ring
    have hφ : (fun z => c⁻¹ * (c * g z)) - (fun z => c⁻¹ * (c * g' z)) = g - g' := by
      funext z; simp only [Pi.sub_apply]; field_simp
    simp only at hlt ⊢
    rw [hfg, hnorm] at hlt
    rw [hφ]
    have he : ((u * (c * b)).toNNReal : ℝ≥0∞) =
        ENNReal.ofReal c * ((u * b).toNNReal : ℝ≥0∞) := by
      change ENNReal.ofReal (u * (c * b)) = ENNReal.ofReal c * ENNReal.ofReal (u * b)
      rw [← ENNReal.ofReal_mul hc.le]
      ring_nf
    rw [he] at hlt
    by_contra hle
    push Not at hle
    exact absurd (mul_le_mul_right hle _) (not_le.2 hlt)

end Condition

section Localized

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace 𝒳] in
/-- A localized function inside `Θ` is `(aₙ/√n)(m_θ − m_{θₙ})` at `θ = θₙ + h/rₙ`. -/
private theorem localCritClass_eq_smul_of_mem {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E}
    {m : E → 𝒳 → ℝ} (K : Set E) {n : ℕ} (h : K) (hθ : θc n + (r n)⁻¹ • (h : E) ∈ Θ) :
    localCritClass Θ a r θc m K n h =
      ((Real.sqrt n)⁻¹ * a n) • fun z => m (θc n + (r n)⁻¹ • (h : E)) z - m (θc n) z := by
  funext z
  simp only [localCritClass, indicator_of_mem hθ, Pi.smul_apply, smul_eq_mul]
  ring

omit [MeasurableSpace 𝒳] in
/-- The localized class vanishes when the criterion scale vanishes. -/
private theorem localCritClass_of_scale_eq_zero {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E}
    {m : E → 𝒳 → ℝ} (K : Set E) {n : ℕ} (ha : a n = 0) (h : K) :
    localCritClass Θ a r θc m K n h = 0 := by
  funext z
  simp [localCritClass, ha]

omit [MeasurableSpace 𝒳] in
/-- The localized class at `n` depends on the criterion scale only through `aₙ`. -/
private theorem localCritClass_congr_scale {Θ : Set E} {a b r : ℕ → ℝ} {θc : ℕ → E}
    {m : E → 𝒳 → ℝ} (K : Set E) {n : ℕ} (hab : a n = b n) :
    localCritClass Θ a r θc m K n = localCritClass Θ b r θc m K n := by
  unfold localCritClass
  rw [hab]

/-- `φ(Rδ) ≤ R^α φ(δ)` for `R ≥ 1` when `δ ↦ φ(δ)/δ^α` is nonincreasing. -/
private theorem le_rpow_mul_of_antitoneOn_div_rpow {φ : ℝ → ℝ} {α δ0 : ℝ}
    (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0)) {R u : ℝ} (hR : 1 ≤ R) (hu : 0 < u)
    (hRu : R * u < δ0) : φ (R * u) ≤ R ^ α * φ u := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have huR : u ≤ R * u := le_mul_of_one_le_left hu.le hR
  have h := hφα ⟨hu, huR.trans_lt hRu⟩ ⟨mul_pos hR0 hu, hRu⟩ huR
  simp only at h
  have hua : 0 < u ^ α := Real.rpow_pos_of_pos hu α
  rw [Real.mul_rpow hR0.le hu.le, div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hR0 α) hua) hua]
    at h
  have := Real.rpow_pos_of_pos hR0 α
  nlinarith

/-- **The hypotheses of Theorem 2.11.24 for the localized classes, from (3.2.8) and the
conditions of Theorem 3.2.10** (van der Vaart and Wellner (2023), proof of Theorem 3.2.10,
p. 401: "These conditions are implied by the conditions of the theorem"). Let `Θ` be a
neighborhood of `θ₀`, `m_θ` measurable, `M_δ` (`0 < δ < δ₀`) measurable envelopes of
`𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}`, and `φ > 0` with `‖M_δ‖_{P,2} ≤ φ(δ)` and `φ(δ)/δ^α`
nonincreasing on `(0, δ₀)`. Assume the first display of Theorem 3.2.10
(`P M_δ² 1{M_δ > η δ⁻² φ(δ)²} = o(φ(δ)²)` for every `η > 0`), the second in the `ε`-`δ` form
`hdisp`, the uniform entropy condition (3.2.8) (`NormalizedLocalUniformEntropy`), `rₙ → ∞`,
eventually `rₙ² φ(1/rₙ) = √n` and `aₙ = rₙ²`, and, for all large `n`, the library's measurability
conditions on the localized classes on `K` (`hsep`: pointwise separability; `hmeas`: measurable
symmetrized suprema). Then for every bounded `K` there is `N` such that the localized classes
`localCritClass Θ a' r θ₀ m K`, with `a'ₙ = 0` for `n < N` and `a'ₙ = aₙ` otherwise, satisfy the
hypotheses of Theorem 2.11.24 (`ChangingClassUniformEntropy`).

**Proof** (the book's): with `R > sup_K ‖h‖`, `R ≥ 1`, the envelopes are
`Fₙ = (rₙ²/√n) M_{R/rₙ} = M_{R/rₙ}/φ(1/rₙ)` and `‖Fₙ‖_{P,2} ≤ R^α`; the Lindeberg condition is the
first display at `δ = R/rₙ`; the `L₂` condition is the second display at `δ = 1/rₙ`; and since
`𝓕ₙ ⊆ (rₙ²/√n) 𝓜_{R/rₙ}` and the uniform entropy integral is invariant under the joint scaling of
class and envelope, `J(δₙ, 𝓕ₙ | Fₙ)` is bounded by the integral in (3.2.8) over `(0, δₙ]`, which
tends to `0`. The measurability conditions are those assumed, and trivial for `n < N`. -/
theorem exists_changingClassUniformEntropy_localCritClass (P : Measure 𝒳)
    [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ))
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ} (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    {φ : ℝ → ℝ} (hφ : ∀ δ, 0 < δ → δ < δ0 → 0 < φ δ)
    (hMφ : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (φ δ))
    {α : ℝ} (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ => (∫ x, {u : ℝ | η * φ δ ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) (M δ x) ∂P) / φ δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * φ δ ^ 2)
    (hue : NormalizedLocalUniformEntropy m θ0 M δ0)
    {r a : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n) (ha : ∀ᶠ n in atTop, a n = r n ^ 2)
    {K : Set E} (hK : Bornology.IsBounded K)
    (hsep : ∀ᶠ n in atTop, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (localCritClass Θ a r (fun _ => θ0) m K n) ∧ 𝓖.Countable ∧ ∀ t,
        ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
          ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (localCritClass Θ a r (fun _ => θ0) m K n t z)))
    (hmeas : ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ → ∀ e : Fin n → Bool, Measurable fun x =>
      indepSignedSup (closePairIncr (changingClassArray
        (localCritClass Θ a r (fun _ => θ0) m K) n) δ) (x, e)) :
    ∃ N : ℕ, ChangingClassUniformEntropy P
      (localCritClass Θ (fun n => if n < N then 0 else a n) r (fun _ => θ0) m K) := by
  obtain ⟨R0, hR0, hR0K⟩ := hK.exists_pos_norm_le
  set R : ℝ := R0 + 1 with hRdef
  have hR1 : 1 ≤ R := by linarith
  have hR : 0 < R := by linarith
  have hKR : ∀ h : K, ‖(h : E)‖ < R := fun h => (hR0K h h.2).trans_lt (by linarith)
  obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.1 hΘ
  have hu0 : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hRu : Tendsto (fun n => R * (r n)⁻¹) atTop (𝓝 0) := by simpa using hu0.const_mul R
  have hev := ((eventually_ge_atTop 1).and ((hr.eventually_gt_atTop 0).and
      ((hRu.eventually (gt_mem_nhds (lt_min hδ0 hε0))).and (hrφ.and ha)))).and (hsep.and hmeas)
  obtain ⟨N, hN'⟩ := eventually_atTop.1 hev
  have hN := fun n hn => (hN' n hn).1
  refine ⟨N, ?_⟩
  set a' : ℕ → ℝ := fun n => if n < N then 0 else a n with ha'def
  set f := localCritClass Θ a' r (fun _ => θ0) m K with hfdef
  -- facts for `n ≥ N`
  have hpos : ∀ n, N ≤ n → 0 < Real.sqrt n := fun n hn =>
    Real.sqrt_pos.2 (by exact_mod_cast (hN n hn).1)
  have hu : ∀ n, N ≤ n → 0 < (r n)⁻¹ := fun n hn => inv_pos.2 (hN n hn).2.1
  have hρδ : ∀ n, N ≤ n → R * (r n)⁻¹ < δ0 := fun n hn =>
    (hN n hn).2.2.1.trans_le (min_le_left _ _)
  have hρε : ∀ n, N ≤ n → R * (r n)⁻¹ < ε0 := fun n hn =>
    (hN n hn).2.2.1.trans_le (min_le_right _ _)
  have hρ : ∀ n, N ≤ n → 0 < R * (r n)⁻¹ := fun n hn => mul_pos hR (hu n hn)
  have huδ : ∀ n, N ≤ n → (r n)⁻¹ < δ0 := fun n hn =>
    (le_mul_of_one_le_left (hu n hn).le hR1).trans_lt (hρδ n hn)
  have hφu : ∀ n, N ≤ n → 0 < φ (r n)⁻¹ := fun n hn => hφ _ (hu n hn) (huδ n hn)
  have ha' : ∀ n, N ≤ n → a' n = a n := fun n hn => by simp [ha'def, not_lt.2 hn]
  have hfa : ∀ n, N ≤ n → f n = localCritClass Θ a r (fun _ => θ0) m K n := fun n hn =>
    localCritClass_congr_scale K (ha' n hn)
  set c : ℕ → ℝ := fun n => (Real.sqrt n)⁻¹ * a n with hcdef
  have hcφ : ∀ n, N ≤ n → c n * φ (r n)⁻¹ = 1 := fun n hn => by
    obtain ⟨-, -, -, h1, h2⟩ := hN n hn
    simp only [hcdef, h2]
    rw [mul_assoc, h1, inv_mul_cancel₀ (hpos n hn).ne']
  have hc : ∀ n, N ≤ n → 0 < c n := fun n hn => by
    have h1 := hcφ n hn
    have h2 := hφu n hn
    by_contra hc
    nlinarith
  have hφρ : ∀ n, N ≤ n → φ (R * (r n)⁻¹) ≤ R ^ α * φ (r n)⁻¹ := fun n hn =>
    le_rpow_mul_of_antitoneOn_div_rpow hφα hR1 (hu n hn) (hρδ n hn)
  have hcρ : ∀ n, N ≤ n → c n * φ (R * (r n)⁻¹) ≤ R ^ α := fun n hn => by
    calc c n * φ (R * (r n)⁻¹) ≤ c n * (R ^ α * φ (r n)⁻¹) :=
          mul_le_mul_of_nonneg_left (hφρ n hn) (hc n hn).le
      _ = R ^ α := by rw [mul_left_comm, hcφ n hn, mul_one]
  have hmem : ∀ n, N ≤ n → ∀ h : K, θ0 + (r n)⁻¹ • (h : E) ∈ Θ := fun n hn h => by
    refine hball (Metric.mem_ball.2 ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hu n hn)]
    calc (r n)⁻¹ * ‖(h : E)‖ ≤ (r n)⁻¹ * R := mul_le_mul_of_nonneg_left (hKR h).le (hu n hn).le
      _ = R * (r n)⁻¹ := mul_comm _ _
      _ < ε0 := hρε n hn
  have hnorm : ∀ n, N ≤ n → ∀ h : K, ‖θ0 + (r n)⁻¹ • (h : E) - θ0‖ < R * (r n)⁻¹ :=
    fun n hn h => by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hu n hn), mul_comm]
      exact mul_lt_mul_of_pos_right (hKR h) (hu n hn)
  have hfeq : ∀ n, N ≤ n → ∀ h : K, f n h =
      c n • fun z => m (θ0 + (r n)⁻¹ • (h : E)) z - m θ0 z := fun n hn h => by
    rw [hfdef, localCritClass_eq_smul_of_mem K h (hmem n hn h), ha' n hn]
  have hf0 : ∀ n, n < N → ∀ h : K, f n h = 0 := fun n hn h =>
    localCritClass_of_scale_eq_zero K (by simp [ha'def, hn]) h
  have hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P := fun δ h1 h2 =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_of_le_of_lt (hMφ δ h1 h2) ENNReal.ofReal_lt_top)
  set F : ℕ → 𝒳 → ℝ := fun n => if n < N then 0 else fun z => c n * M (R * (r n)⁻¹) z
    with hFdef
  have hFeq : ∀ n, N ≤ n → F n = fun z => c n * M (R * (r n)⁻¹) z := fun n hn => by
    simp [hFdef, not_lt.2 hn]
  have hρn : Tendsto (fun n => R * (r n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hRu, (eventually_ge_atTop N).mono fun n hn => hρ n hn⟩
  refine ⟨fun n t => ?_, ⟨F, fun n => ?_, fun n t z => ?_, ⟨(R ^ α).toNNReal, fun n => ?_⟩,
    fun η hη => ?_, fun δ hδa hδp hδ0' => ?_⟩, fun δ hδa hδp hδ0' => ?_, fun n => ?_,
    fun n δ hδ e => ?_⟩
  · -- measurability
    by_cases hn : n < N
    · rw [hf0 n hn t]
      exact measurable_const
    · rw [hfeq n (not_lt.1 hn) t]
      exact ((hm _).sub (hm _)).const_smul _
  · by_cases hn : n < N
    · simp only [hFdef, hn, ↓reduceIte]
      exact measurable_const
    · rw [hFeq n (not_lt.1 hn)]
      exact measurable_const.mul (hMm _ (hρ n (not_lt.1 hn)) (hρδ n (not_lt.1 hn)))
  · by_cases hn : n < N
    · rw [hf0 n hn t]
      simp [hFdef, hn]
    · have hn' := not_lt.1 hn
      rw [hfeq n hn' t, hFeq n hn']
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hc n hn')]
      exact mul_le_mul_of_nonneg_left (hmM _ (hρ n hn') (hρδ n hn') _ (hnorm n hn' t) z)
        (hc n hn').le
  · -- the envelopes are bounded in `L₂(P)`
    by_cases hn : n < N
    · simp only [hFdef, hn, ↓reduceIte, eLpNorm_zero]
      exact zero_le
    · have hn' := not_lt.1 hn
      rw [hFeq n hn']
      calc eLpNorm (fun z => c n * M (R * (r n)⁻¹) z) 2 P
          = ENNReal.ofReal (c n) * eLpNorm (M (R * (r n)⁻¹)) 2 P := by
            rw [show (fun z => c n * M (R * (r n)⁻¹) z) = c n • M (R * (r n)⁻¹) from rfl,
              eLpNorm_const_smul, Real.eNorm_eq_ofReal (hc n hn').le]
        _ ≤ ENNReal.ofReal (c n) * ENNReal.ofReal (φ (R * (r n)⁻¹)) :=
            by gcongr; exact hMφ _ (hρ n hn') (hρδ n hn')
        _ = ENNReal.ofReal (c n * φ (R * (r n)⁻¹)) := (ENNReal.ofReal_mul (hc n hn').le).symm
        _ ≤ ENNReal.ofReal (R ^ α) := ENNReal.ofReal_le_ofReal (hcρ n hn')
  · -- the Lindeberg condition
    have hRα : 0 < R ^ α := Real.rpow_pos_of_pos hR α
    set η' : ℝ := η * R ^ 2 / (R ^ α) ^ 2 with hη'def
    have hη' : 0 < η' := by positivity
    have hlim := ((hLind η' hη').comp hρn).const_mul ((R ^ α) ^ 2)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => integral_nonneg fun z =>
        indicator_nonneg (fun u _ => sq_nonneg u) _) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hFeq n hn]
    simp only [Function.comp_apply]
    set ρ := R * (r n)⁻¹ with hρdef
    set u := (r n)⁻¹ with hudef
    have hρ0 := hρ n hn
    have hφρ0 : 0 < φ ρ := hφ ρ hρ0 (hρδ n hn)
    have hφu0 := hφu n hn
    have hc0 := hc n hn
    have hr0 := (hN n hn).2.1
    have hφρ2 : φ ρ ^ 2 ≤ (R ^ α) ^ 2 * φ u ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hφρ0.le (hφρ n hn) 2
    have key : η' * φ ρ ^ 2 / ρ ^ 2 ≤ η * Real.sqrt n / c n := by
      have hsq : Real.sqrt n = r n ^ 2 * φ u := (hN n hn).2.2.2.1.symm
      have hcinv : c n = (φ u)⁻¹ := eq_inv_of_mul_eq_one_left (hcφ n hn)
      have hρ2 : ρ ^ 2 = R ^ 2 * (r n ^ 2)⁻¹ := by rw [hρdef, mul_pow, inv_pow]
      have hrhs : η * Real.sqrt n / c n = η * R ^ 2 * φ u ^ 2 / ρ ^ 2 := by
        rw [hsq, hcinv, hρ2]
        field_simp
      rw [hrhs]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      calc η' * φ ρ ^ 2 ≤ η' * ((R ^ α) ^ 2 * φ u ^ 2) :=
            mul_le_mul_of_nonneg_left hφρ2 hη'.le
        _ = η * R ^ 2 * φ u ^ 2 := by
            rw [hη'def]
            field_simp
    have hpt : ∀ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (c n * M ρ z) ≤
        c n ^ 2 * {x : ℝ | η' * φ ρ ^ 2 / ρ ^ 2 < x}.indicator (fun x => x ^ 2) (M ρ z) := by
      intro z
      by_cases hz : η * Real.sqrt n < c n * M ρ z
      · have hz' : η' * φ ρ ^ 2 / ρ ^ 2 < M ρ z := by
          refine key.trans_lt ?_
          rw [div_lt_iff₀ hc0]
          linarith [mul_comm (c n) (M ρ z)]
        simp only [Set.indicator, Set.mem_ofPred_eq, hz, hz', ite_true, mul_pow]
        exact le_rfl
      · simp only [Set.indicator, Set.mem_ofPred_eq, hz, ite_false]
        split_ifs <;> positivity
    have hMρ := hMm ρ hρ0 (hρδ n hn)
    have hind : Integrable (fun z => {x : ℝ | η' * φ ρ ^ 2 / ρ ^ 2 < x}.indicator
        (fun x => x ^ 2) (M ρ z)) P := by
      refine (hM2 ρ hρ0 (hρδ n hn)).integrable_sq.mono'
        (((measurable_id.pow_const 2).indicator measurableSet_Ioi).comp hMρ).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun u _ => sq_nonneg u) _)]
      exact indicator_le_self' (fun u _ => sq_nonneg u) _
    set I := ∫ z, {x : ℝ | η' * φ ρ ^ 2 / ρ ^ 2 < x}.indicator (fun x => x ^ 2) (M ρ z) ∂P
      with hIdef
    have hI : 0 ≤ I := integral_nonneg fun z => indicator_nonneg (fun u _ => sq_nonneg u) _
    calc ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (c n * M ρ z) ∂P
        ≤ ∫ z, c n ^ 2 * {x : ℝ | η' * φ ρ ^ 2 / ρ ^ 2 < x}.indicator (fun x => x ^ 2)
            (M ρ z) ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun z =>
            indicator_nonneg (fun u _ => sq_nonneg u) _) (hind.const_mul _)
            (Eventually.of_forall hpt)
      _ = c n ^ 2 * I := integral_const_mul _ _
      _ ≤ (R ^ α) ^ 2 * (I / φ ρ ^ 2) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          have h1 : (c n * φ ρ) ^ 2 ≤ (R ^ α) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hcρ n hn) 2
          calc c n ^ 2 * I * φ ρ ^ 2 = (c n * φ ρ) ^ 2 * I := by ring
            _ ≤ (R ^ α) ^ 2 * I := mul_le_mul_of_nonneg_right h1 hI
  · -- the uniform entropy condition
    set H : ℝ → ℝ≥0∞ := fun ε => ⨆ δ ∈ Ioo 0 δ0,
      uniformEntropyIntegrand (MEstimators.critDiffClass m θ0 δ) (M δ) ε with hHdef
    have hδ'r : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := by
      simpa using NNReal.tendsto_coe.2 hδ0'
    have hH : Tendsto (fun n => ∫⁻ ε in Ioc 0 (δ n : ℝ), H ε) atTop (𝓝 0) := by
      have h1 := tendsto_setLIntegral_zero (μ := volume.restrict (Ioc (0 : ℝ) 1)) (f := H)
        hue (l := atTop) (s := fun n => Ioc 0 (δ n : ℝ)) ?_
      · refine h1.congr' ?_
        filter_upwards [hδ'r.eventually (ge_mem_nhds one_pos)] with n hn
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 (Ioc_subset_Ioc_right hn)]
      · have h2 : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal hδ'r
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
          (fun _ => zero_le) fun n => ?_
        simp only [Function.comp_apply]
        rw [Measure.restrict_apply measurableSet_Ioc]
        refine (measure_mono inter_subset_left).trans ?_
        rw [Real.volume_Ioc, sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    set ρ := R * (r n)⁻¹ with hρdef
    have hsub : range (f n) ⊆
        (fun g z => c n * g z) '' MEstimators.critDiffClass m θ0 ρ := by
      rintro _ ⟨h, rfl⟩
      exact ⟨_, ⟨θ0 + (r n)⁻¹ • (h : E), hnorm n hn h, rfl⟩, by rw [hfeq n hn h]; rfl⟩
    rw [hFeq n hn]
    calc uniformEntropyIntegral (range (f n)) (fun z => c n * M ρ z) (δ n)
        ≤ uniformEntropyIntegral ((fun g z => c n * g z) '' MEstimators.critDiffClass m θ0 ρ)
            (fun z => c n * M ρ z) (δ n) := uniformEntropyIntegral_mono_set hsub _ _
      _ ≤ uniformEntropyIntegral (MEstimators.critDiffClass m θ0 ρ) (M ρ) (δ n) :=
          uniformEntropyIntegral_const_mul_image_le (hc n hn) _
      _ ≤ ∫⁻ u in Ioc 0 (δ n : ℝ),
            uniformEntropyIntegrand (MEstimators.critDiffClass m θ0 ρ) (M ρ) u :=
          uniformEntropyIntegral_le_lintegral_integrand _ _ _
      _ ≤ ∫⁻ u in Ioc 0 (δ n : ℝ), H u := lintegral_mono fun u =>
          le_iSup₂_of_le (f := fun δ (_ : δ ∈ Ioo 0 δ0) => uniformEntropyIntegrand
            (MEstimators.critDiffClass m θ0 δ) (M δ) u) ρ ⟨hρ n hn, hρδ n hn⟩ le_rfl
  · -- the `L₂` condition
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨γ, hγ0, hγε⟩ : ∃ γ : ℝ, 0 < γ ∧ ENNReal.ofReal γ ≤ ε := by
      by_cases hεt : ε = ⊤
      · exact ⟨1, one_pos, by simp [hεt]⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hεt, (ENNReal.ofReal_toReal hεt).le⟩
    obtain ⟨ε1, hε1, δ1, hδ1, hd⟩ := hdisp R γ hγ0
    have hδr : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := by
      simpa using NNReal.tendsto_coe.2 hδ0'
    filter_upwards [hu0.eventually (gt_mem_nhds hδ1), hδr.eventually (gt_mem_nhds hε1),
      eventually_ge_atTop N] with n hn1 hn2 hn3
    refine iSup₂_le fun s t => iSup_le fun hst => ?_
    have hst' : ‖(s : E) - t‖ < ε1 := by
      rw [← dist_eq_norm, ← Subtype.dist_eq]
      exact hst.trans hn2
    rw [hfeq n hn3 s, hfeq n hn3 t]
    have hint : ∫ z, ((c n • fun z => m (θ0 + (r n)⁻¹ • (s : E)) z - m θ0 z) z -
        (c n • fun z => m (θ0 + (r n)⁻¹ • (t : E)) z - m θ0 z) z) ^ 2 ∂P =
        c n ^ 2 * ∫ z, (m (θ0 + (r n)⁻¹ • (s : E)) z - m (θ0 + (r n)⁻¹ • (t : E)) z) ^ 2 ∂P := by
      rw [← integral_const_mul]
      congr 1
      funext z
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hint]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hγε
    have h1 := hd _ (hu n hn3) hn1 s t (hKR s).le (hKR t).le hst'
    calc c n ^ 2 * ∫ z, (m (θ0 + (r n)⁻¹ • (s : E)) z - m (θ0 + (r n)⁻¹ • (t : E)) z) ^ 2 ∂P
        ≤ c n ^ 2 * (γ * φ (r n)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = γ := by rw [mul_left_comm, ← mul_pow, hcφ n hn3, one_pow, mul_one]
  · -- pointwise separability
    by_cases hn : n < N
    · refine ⟨range (f n), Subset.rfl, (countable_singleton (0 : 𝒳 → ℝ)).mono ?_,
        fun t => ⟨fun _ => f n t, fun _ => mem_range_self t, fun z => tendsto_const_nhds⟩⟩
      rintro _ ⟨t, rfl⟩
      exact hf0 n hn t
    · rw [hfa n (not_lt.1 hn)]
      exact (hN' n (not_lt.1 hn)).2.1
  · -- measurability of the symmetrized suprema
    by_cases hn : n < N
    · have h0 : (fun x => indepSignedSup (closePairIncr (changingClassArray f n) δ) (x, e)) =
          fun _ => 0 := by
        funext x
        have hz : ∀ t y, f n t y = 0 := fun t y => congrFun (hf0 n hn t) y
        simp [indepSignedSup, closePairIncr, changingClassArray, hz]
      rw [h0]
      exact measurable_const
    · have hca : changingClassArray f n =
          changingClassArray (localCritClass Θ a r (fun _ => θ0) m K) n := by
        unfold changingClassArray
        rw [hfa n (not_lt.1 hn)]
      rw [hca]
      exact (hN' n (not_lt.1 hn)).2.2 δ hδ e

end Localized


section Theorem

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weak convergence of the localized criterion process under (3.2.8)** (van der Vaart and
Wellner (2023), proof of Theorem 3.2.10, p. 401). Under the hypotheses of
`exists_changingClassUniformEntropy_localCritClass` on a compact `K` and `m_θ ∈ L₁(P)` for
`θ ∈ Θ`, if the covariances of the localized classes converge to `Kc`, then the centered
localized criterion `h ↦ rₙ²(ℙₙ − P)(m_{θ₀+h/rₙ} − m_θ₀) 1{θ₀ + h/rₙ ∈ Θ}` converges weakly in
`ℓ^∞(K)` to the law of any process whose law on `ℓ^∞(K)` is tight with marginals `N(0, Kc)`.
Proof: `exists_changingClassUniformEntropy_localCritClass` and
`weakConv_localCrit_of_changingClass` (Theorem 2.11.24) for the modified scale; the processes
agree for large `n`. -/
theorem weakConv_localCrit_of_normalizedLocalUniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ))
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ} (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    {φ : ℝ → ℝ} (hφ : ∀ δ, 0 < δ → δ < δ0 → 0 < φ δ)
    (hMφ : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (φ δ))
    {α : ℝ} (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ => (∫ x, {u : ℝ | η * φ δ ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) (M δ x) ∂P) / φ δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * φ δ ^ 2)
    (hue : NormalizedLocalUniformEntropy m θ0 M δ0)
    {r a : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n) (ha : ∀ᶠ n in atTop, a n = r n ^ 2)
    {K : Set E} (hK : IsCompact K)
    (hsep : ∀ᶠ n in atTop, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (localCritClass Θ a r (fun _ => θ0) m K n) ∧ 𝓖.Countable ∧ ∀ t,
        ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
          ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (localCritClass Θ a r (fun _ => θ0) m K n t z)))
    (hmeas : ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ → ∀ e : Fin n → Bool, Measurable fun x =>
      indepSignedSup (closePairIncr (changingClassArray
        (localCritClass Θ a r (fun _ => θ0) m K) n) δ) (x, e))
    {Kc : K → K → ℝ}
    (hcov : ∀ s t, Tendsto (fun n => ∫ z, (localCritClass Θ a r (fun _ => θ0) m K n s z -
      ∫ z', localCritClass Θ a r (fun _ => θ0) m K n s z' ∂P) *
      (localCritClass Θ a r (fun _ => θ0) m K n t z -
        ∫ z', localCritClass Θ a r (fun _ => θ0) m K n t z' ∂P) ∂P) atTop (𝓝 (Kc s t)))
    {GK : ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ n x (h : K), GK n x h = ArgmaxLimits.localCrit Θ (a n) (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : Ω' → LInf K} (hG'm : AEMeasurable G' P')
    (hG'tight : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map G' C)
    (hG'marg : ∀ k (c : Fin k → K), (P'.map G').map (coordVec c) =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l))) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) GK atTop (P'.map G') := by
  obtain ⟨N, hcb⟩ := exists_changingClassUniformEntropy_localCritClass P hΘ hm hδ0 hMm hmM hφ
    hMφ hφα hLind hdisp hue hr hrφ ha hK.isBounded hsep hmeas
  set a' : ℕ → ℝ := fun n => if n < N then 0 else a n with ha'def
  have ha' : ∀ n, N ≤ n → a' n = a n := fun n hn => by simp [ha'def, not_lt.2 hn]
  have hcov' : ∀ s t, Tendsto (fun n => ∫ z, (localCritClass Θ a' r (fun _ => θ0) m K n s z -
      ∫ z', localCritClass Θ a' r (fun _ => θ0) m K n s z' ∂P) *
      (localCritClass Θ a' r (fun _ => θ0) m K n t z -
        ∫ z', localCritClass Θ a' r (fun _ => θ0) m K n t z' ∂P) ∂P) atTop
        (𝓝 (Kc s t)) := fun s t => by
    refine (hcov s t).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [localCritClass_congr_scale K (ha' n hn)]
  set GK' : ∀ n, (Fin n → 𝒳) → LInf K := fun n x => if n < N then 0 else GK n x with hGK'def
  have hGK' : ∀ n x (h : K), GK' n x h = ArgmaxLimits.localCrit Θ (a' n) (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h := by
    intro n x h
    by_cases hn : n < N
    · simp [hGK'def, hn, ha'def, ArgmaxLimits.localCrit]
    · simp only [hGK'def, hn, ↓reduceIte]
      rw [hGK, ha' n (not_lt.1 hn)]
  have hw := weakConv_localCrit_of_changingClass P hmint hK hcb hcov' hGK' hG'm hG'tight hG'marg
  intro g
  refine (hw g).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [hGK'def, not_lt.2 hn]

/-- **Theorem 3.2.10, uniform entropy form, for general criterion functions** (van der Vaart
and Wellner (2023), pp. 400–401). Let `X₁, X₂, …` be i.i.d. `P`, `Θ` a neighborhood of `θ₀` in a
real normed space `E`, `m_θ` measurable with `m_θ ∈ L₁(P)` on `Θ`. Assume: envelopes `M_δ` of
`𝓜_δ` for `0 < δ < δ₀` and `φ > 0` with `‖M_δ‖_{P,2} ≤ φ(δ)` and `φ(δ)/δ^α` nonincreasing; the
first display of the theorem (`hLind`), the second (`hdisp`) and (3.2.11) (`hvar`, with `v(g, h)`
for `E(G(g) − G(h))²`); the uniform entropy condition (3.2.8) (`NormalizedLocalUniformEntropy`)
with the library's measurability conditions on the localized classes (`hsep`, `hmeas`, for all
large `n` on every compact `K`); `rₙ → ∞` with `rₙ² φ(1/rₙ) = √n` and `aₙ = rₙ²` eventually. Let
`G` be a process whose restrictions to compacta are tight in `ℓ^∞(K)` with centered Gaussian
marginals of covariance `(v(s, 0) + v(t, 0) − v(s, t))/2`. Then the remaining hypotheses of
`ArgmaxLimits.weakConv_localCrit_argmax_add_drift` (drift `q`, unique maximizer `ĥ` of `G + q`,
near maximization of `θ ↦ ℙₙ m_θ`, tightness of `rₙ(θ̂ₙ − θ₀)`) give `rₙ(θ̂ₙ − θ₀) ⇝ ĥ`.

Compared with `weakConv_localCrit_argmax_of_changingClass`, the hypotheses of Theorem 2.11.24
on the localized classes, except the measurability conditions, and the covariance convergence
are derived from the book's conditions (`exists_changingClassUniformEntropy_localCritClass`,
`tendsto_cov_localCritClass_of_variogram`). The bracketing sibling is
`weakConv_localCrit_argmax_of_normalizedLocalBracketing`. The module docstring lists the
remaining differences from the book. -/
theorem weakConv_localCrit_argmax_of_normalizedLocalUniformEntropy [MeasurableSpace E]
    [OpensMeasurableSpace E] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ))
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ} (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    {φ : ℝ → ℝ} (hφ : ∀ δ, 0 < δ → δ < δ0 → 0 < φ δ)
    (hMφ : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (φ δ))
    {α : ℝ} (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ => (∫ x, {u : ℝ | η * φ δ ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) (M δ x) ∂P) / φ δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * φ δ ^ 2)
    {v : E → E → ℝ}
    (hvar : ∀ g h : E, Tendsto (fun δ => (∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P) /
      φ δ ^ 2) (𝓝[>] 0) (𝓝 (v g h)))
    (hue : NormalizedLocalUniformEntropy m θ0 M δ0)
    {r a : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n) (ha : ∀ᶠ n in atTop, a n = r n ^ 2)
    (hsep : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (localCritClass Θ a r (fun _ => θ0) m K n) ∧ 𝓖.Countable ∧ ∀ t,
        ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
          ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (localCritClass Θ a r (fun _ => θ0) m K n t z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
      ∀ e : Fin n → Bool, Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (localCritClass Θ a r (fun _ => θ0) m K) n) δ) (x, e))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (h : K), GK K n x h =
      ArgmaxLimits.localCrit Θ (a n) (r n) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hGK'tight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (GK' K) C)
    (hGK'marg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (GK' K)).map (coordVec c) = ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun j l => (v (c j) 0 + v (c l) 0 - v (c j) (c l)) / 2))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ h ∈ K, |ArgmaxLimits.localCrit Θ (a n) (r n) θ0
        (fun θ => ∫ z, m θ z ∂P) h - q h| ≤ ε)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / a n <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n => Measure.pi (fun _ : Fin n => P)
        {x | r n • (θn n x - θ0) ∉ K}) atTop ≤ ENNReal.ofReal ε)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun h => G ω h + q h) ∧
      ∀ h, h ≠ hl ω → G ω h + q h < G ω (hl ω) + q (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θ0)) atTop
      (P'.map hl) := by
  have hdrift : ∀ h, Tendsto (fun n => ArgmaxLimits.localCrit Θ (a n) (r n) θ0
      (fun θ => ∫ z, m θ z ∂P) h) atTop (𝓝 (q h)) := fun h =>
    Metric.tendsto_nhds.2 fun ε hε =>
      (hq {h} isCompact_singleton (ε / 2) (half_pos hε)).mono fun n hn => by
        rw [Real.dist_eq]
        exact (hn h rfl).trans_lt (half_lt_self hε)
  have hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P := fun δ h1 h2 =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_of_le_of_lt (hMφ δ h1 h2) ENNReal.ofReal_lt_top)
  refine ArgmaxLimits.weakConv_localCrit_argmax_add_drift (Ω := fun n => Fin n → 𝒳)
    (μ := fun n => Measure.pi fun _ : Fin n => P) (θc := fun _ => θ0)
    (Eventually.of_forall fun _ => mem_of_mem_nhds hΘ)
    ((hr.eventually_gt_atTop 0).mono fun n hn => hn.ne')
    ((ha.and (hr.eventually_gt_atTop 0)).mono fun n hn => hn.1 ▸ pow_pos hn.2 2)
    (M := fun n x θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) (Mbar := fun _ θ => ∫ z, m θ z ∂P)
    hGK hGK' hGK'm (fun K hK => ?_) hq'b hq hθnΘ hnear hntight hlm hpath hltight
  exact weakConv_localCrit_of_normalizedLocalUniformEntropy P hΘ hm hmint hδ0 hMm hmM hφ hMφ
    hφα hLind hdisp hue hr hrφ ha hK (hsep K hK) (hmeas K hK)
    (Kc := fun s t => (v s 0 + v t 0 - v s t) / 2)
    (fun s t => tendsto_cov_localCritClass_of_variogram P hΘ hm hmint hδ0 hmM hM2 hφ hvar hr hrφ
      ha hdrift K s t) (hGK K hK) (hGK'm K hK) (hGK'tight K hK) (hGK'marg K hK)

end Theorem


section Sufficient

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **(3.2.8) for VC-type classes**: if every class `𝓜_δ` (`0 < δ < δ₀`) with envelope `M_δ` is
VC-type with the same constants `(A, v)`, `D(ε ‖M_δ‖_{Q,2}, 𝓜_δ, L₂(Q)) ≤ (A/ε)^v` for every
empirical `Q` and `0 < ε ≤ 1` (`SupremumCoupling.IsVCType`), then `NormalizedLocalUniformEntropy`
holds. -/
theorem normalizedLocalUniformEntropy_of_isVCType {m : E → 𝒳 → ℝ} {θ0 : E} {M : ℝ → 𝒳 → ℝ}
    {δ0 A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v)
    (h : ∀ δ, 0 < δ → δ < δ0 →
      SupremumCoupling.IsVCType (MEstimators.critDiffClass m θ0 δ) (M δ) A v) :
    NormalizedLocalUniformEntropy m θ0 M δ0 := by
  have hbound := SupremumCoupling.setLIntegral_youngInv_psiExp_two_le_log
    (D := fun u => ENNReal.ofReal (A ^ v * (1 / u) ^ v)) (Real.rpow_nonneg hA v) hv one_pos
    le_rfl (fun u _ _ => le_rfl)
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ hbound)
  refine setLIntegral_mono' measurableSet_Ioc fun u hu => iSup₂_le fun δ hδ => ?_
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => youngInv_mono _ ?_
  refine (h δ hδ.1 hδ.2 n y hy u hu.1 hu.2).trans (le_of_eq ?_)
  rw [Real.div_rpow hA hu.1.le, Real.div_rpow zero_le_one hu.1.le, Real.one_rpow]
  ring_nf

omit [MeasurableSpace 𝒳] in
/-- The localized functions are continuous in the local parameter when `θ ↦ m_θ(z)` is
continuous on `Θ` and the local parameters stay in `Θ`. -/
private theorem continuous_localCritClass_of_continuousOn {Θ : Set E} {a r : ℕ → ℝ}
    {θ0 : E} {m : E → 𝒳 → ℝ} (hc : ∀ z, ContinuousOn (fun θ => m θ z) Θ) (K : Set E) {n : ℕ}
    (hmem : ∀ h : K, θ0 + (r n)⁻¹ • (h : E) ∈ Θ) (z : 𝒳) :
    Continuous fun h : K => localCritClass Θ a r (fun _ => θ0) m K n h z := by
  have heq : (fun h : K => localCritClass Θ a r (fun _ => θ0) m K n h z) =
      fun h : K => (Real.sqrt n)⁻¹ * (a n * (m (θ0 + (r n)⁻¹ • (h : E)) z - m θ0 z)) := by
    funext h
    simp only [localCritClass, indicator_of_mem (hmem h)]
  rw [heq]
  have h1 : Continuous fun h : K => m (θ0 + (r n)⁻¹ • (h : E)) z :=
    (hc z).comp_continuous (by fun_prop) hmem
  exact continuous_const.mul (continuous_const.mul (h1.sub continuous_const))

/-- Eventually all local parameters `θ₀ + h/rₙ`, `h ∈ K`, lie in a neighborhood `Θ` of `θ₀`. -/
private theorem eventually_forall_mem_of_isBounded {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {K : Set E} (hK : Bornology.IsBounded K) :
    ∀ᶠ n in atTop, ∀ h : K, θ0 + (r n)⁻¹ • (h : E) ∈ Θ := by
  obtain ⟨R, hR, hRK⟩ := hK.exists_pos_norm_le
  obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.1 hΘ
  have hRu : Tendsto (fun n => R * (r n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hr).const_mul R
  filter_upwards [hr.eventually_gt_atTop 0, hRu.eventually (gt_mem_nhds hε0)] with n hn hRn h
  refine hball (Metric.mem_ball.2 ?_)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
  calc (r n)⁻¹ * ‖(h : E)‖ ≤ (r n)⁻¹ * R :=
        mul_le_mul_of_nonneg_left (hRK h h.2) (inv_pos.2 hn).le
    _ = R * (r n)⁻¹ := mul_comm _ _
    _ < ε0 := hRn

omit [MeasurableSpace 𝒳] in
/-- **Pointwise separability of the localized classes for criteria continuous in the
parameter**: if `Θ` is a neighborhood of `θ₀`, `θ ↦ m_θ(z)` is continuous on `Θ` for every `z`,
`rₙ → ∞` and `K` is compact, then eventually each localized class
`{(aₙ/√n)(m_{θ₀+h/rₙ} − m_θ₀) : h ∈ K}` is pointwise separable (the field `separable` of
`ChangingClassUniformEntropy`): the image of a countable dense subset of `K` works. -/
theorem eventually_separable_localCritClass_of_continuousOn {Θ : Set E} {θ0 : E}
    (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hc : ∀ z, ContinuousOn (fun θ => m θ z) Θ)
    (a : ℕ → ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {K : Set E} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (localCritClass Θ a r (fun _ => θ0) m K n) ∧ 𝓖.Countable ∧ ∀ t,
        ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
          ∀ z, Tendsto (fun k => g k z) atTop
            (𝓝 (localCritClass Θ a r (fun _ => θ0) m K n t z)) := by
  have : TopologicalSpace.SeparableSpace K := hK.isSeparable.separableSpace
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  filter_upwards [eventually_forall_mem_of_isBounded hΘ hr hK.isBounded] with n hmem
  refine ⟨localCritClass Θ a r (fun _ => θ0) m K n '' D, image_subset_range _ _, hDc.image _,
    fun t => ?_⟩
  obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.1 (hDd.closure_eq ▸ mem_univ t)
  exact ⟨fun k => localCritClass Θ a r (fun _ => θ0) m K n (u k),
    fun k => mem_image_of_mem _ (huD k), fun z =>
      ((continuous_localCritClass_of_continuousOn hc K hmem z).tendsto t).comp hu⟩

/-- **Measurability of the symmetrized suprema of the localized classes for criteria continuous
in the parameter** (the field `measurable_signedSup` of `ChangingClassUniformEntropy`): under the
hypotheses of `eventually_separable_localCritClass_of_continuousOn` and measurability of every
`m_θ`, eventually `x ↦ sup_{‖s − t‖ < δ} |∑ eᵢ (f_{n,s} − f_{n,t})(xᵢ)/√n|` is measurable for
every `δ > 0` and sign vector `e`. -/
theorem eventually_measurable_signedSup_localCritClass_of_continuousOn {Θ : Set E} {θ0 : E}
    (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ))
    (hc : ∀ z, ContinuousOn (fun θ => m θ z) Θ) (a : ℕ → ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {K : Set E} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ → ∀ e : Fin n → Bool, Measurable fun x =>
      indepSignedSup (closePairIncr (changingClassArray
        (localCritClass Θ a r (fun _ => θ0) m K) n) δ) (x, e) := by
  have : TopologicalSpace.SeparableSpace K := hK.isSeparable.separableSpace
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  filter_upwards [eventually_forall_mem_of_isBounded hΘ hr hK.isBounded] with n hmem δ _ e
  have hWc : ∀ (i : Fin n) (y : 𝒳), Continuous
      (changingClassArray (localCritClass Θ a r (fun _ => θ0) m K) n i y) := fun i y => by
    unfold changingClassArray
    exact continuous_const.mul (continuous_localCritClass_of_continuousOn hc K hmem y)
  have hWm : ∀ (i : Fin n) (t : K), Measurable fun y =>
      changingClassArray (localCritClass Θ a r (fun _ => θ0) m K) n i y t := fun i t => by
    unfold changingClassArray
    simp only [localCritClass, indicator_of_mem (hmem t)]
    exact ((((hm _).sub (hm _)).const_mul _).const_mul _).const_mul _
  exact measurable_indepSignedSup_closePairIncr_of_isPathSeparant hWm hDc
    (isPathSeparant_of_continuous hWc hDd.closure_eq.symm.subset) δ e

end Sufficient

/-! ### Non-vacuity: the Gaussian mean model -/

section GaussMean

open MEstimators

/-- `1 ≤ C` for the constant of the Gaussian mean example. -/
private theorem one_le_gaussMeanRateConst : 1 ≤ gaussMeanRateConst := by
  unfold gaussMeanRateConst
  linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x : ℝ => |x| + 3) 2 (gaussianReal 0 1))]

/-- (3.2.11) in the Gaussian mean model with `φ(δ) = Cδ`:
`P(m_{δg} − m_{δh})²/(Cδ)² → (g − h)²/C²` as `δ ↓ 0`. -/
private theorem gaussMean_tendsto_integral_sq_div (g h : ℝ) :
    Tendsto (fun δ : ℝ => (∫ x, (gaussMeanCrit (0 + δ • g) x - gaussMeanCrit (0 + δ • h) x) ^ 2
      ∂gaussianReal 0 1) / (gaussMeanRateConst * δ) ^ 2) (𝓝[>] 0)
      (𝓝 ((g - h) ^ 2 / gaussMeanRateConst ^ 2)) := by
  set C := gaussMeanRateConst with hCdef
  have hC : 0 < C := one_pos.trans_le one_le_gaussMeanRateConst
  have hcont : Tendsto (fun δ : ℝ => ((g - h) ^ 2 + (δ * (g ^ 2 - h ^ 2) / 2) ^ 2) / C ^ 2)
      (𝓝[>] 0) (𝓝 ((g - h) ^ 2 / C ^ 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h1 : Continuous fun δ : ℝ => ((g - h) ^ 2 + (δ * (g ^ 2 - h ^ 2) / 2) ^ 2) / C ^ 2 := by
      fun_prop
    simpa using h1.tendsto 0
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := (show (0 : ℝ) < δ from hδ).ne'
  set b := δ ^ 2 * (g ^ 2 - h ^ 2) / 2 with hb
  have hpt : ∀ x : ℝ, (gaussMeanCrit (0 + δ • g) x - gaussMeanCrit (0 + δ • h) x) ^ 2 =
      (δ * (g - h)) ^ 2 * x ^ 2 - 2 * (δ * (g - h)) * b * x + b ^ 2 := fun x => by
    simp only [gaussMeanCrit, zero_add, smul_eq_mul, hb]
    ring
  simp_rw [hpt]
  have hi2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    gaussMean_memLp_two_id.integrable_sq
  have i1 : Integrable (fun x : ℝ => (δ * (g - h)) ^ 2 * x ^ 2 - 2 * (δ * (g - h)) * b * x)
      (gaussianReal 0 1) :=
    (hi2.const_mul _).sub (gaussMean_integrable_id.const_mul _)
  have i2 : Integrable (fun x : ℝ => 2 * (δ * (g - h)) * b * x) (gaussianReal 0 1) :=
    gaussMean_integrable_id.const_mul _
  rw [integral_add i1 (integrable_const _), integral_sub (hi2.const_mul _) i2,
    integral_const_mul, integral_const_mul, gaussMean_integral_sq, integral_id_gaussianReal,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, sub_zero, mul_one, hb]
  field_simp

private theorem gaussMean_antitoneOn_div_rpow :
    AntitoneOn (fun δ => gaussMeanRateConst * δ / δ ^ (1 : ℝ)) (Ioo 0 3) := by
  have e : ∀ δ ∈ Ioo (0 : ℝ) 3, gaussMeanRateConst * δ / δ ^ (1 : ℝ) = gaussMeanRateConst :=
    fun δ hδ => by rw [Real.rpow_one, mul_div_assoc, div_self hδ.1.ne', mul_one]
  intro x hx y hy _
  simp only
  rw [e x hx, e y hy]

private theorem gaussMean_eLpNorm_envelope_le {δ : ℝ} (hδ : 0 < δ) :
    eLpNorm (δ • fun x : ℝ => |x| + 3) 2 (gaussianReal 0 1) ≤
      ENNReal.ofReal (gaussMeanRateConst * δ) := by
  refine (eLpNorm_smul_envelope_le _ gaussMean_memLp_lipEnvelope hδ.le).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hδ.le))
  rw [gaussMeanRateConst]
  linarith

private theorem gaussMean_tendsto_lindeberg (η : ℝ) (hη : 0 < η) :
    Tendsto (fun δ => (∫ x, {u : ℝ | η * (gaussMeanRateConst * δ) ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) ((δ • fun x : ℝ => |x| + 3) x) ∂gaussianReal 0 1) /
        (gaussMeanRateConst * δ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  set C := gaussMeanRateConst with hCdef
  have hC : 0 < C := one_pos.trans_le one_le_gaussMeanRateConst
  have h := (tendsto_lindeberg_smul gaussMean_measurable_lipEnvelope gaussMean_memLp_lipEnvelope
    (η * C ^ 2) (by positivity)).div_const (C ^ 2)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : (δ : ℝ) ≠ 0 := ne_of_gt hδ
  have e : η * (C * δ) ^ 2 / δ ^ 2 = η * C ^ 2 := by field_simp
  simp only [e]
  rw [div_div, mul_pow, mul_comm (δ ^ 2)]

private theorem gaussMean_disp (K γ : ℝ) (hγ : 0 < γ) :
    ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : ℝ, ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
      ∫ x, (gaussMeanCrit (0 + δ • g) x - gaussMeanCrit (0 + δ • h) x) ^ 2 ∂gaussianReal 0 1 ≤
        γ * (gaussMeanRateConst * δ) ^ 2 := by
  have hC1 : 1 ≤ gaussMeanRateConst := one_le_gaussMeanRateConst
  obtain ⟨ε, hε, δ1, hδ1, h⟩ := integral_sq_sub_le_of_lipschitz (E := ℝ) (θ0 := 0)
    (by norm_num : (0 : ℝ) < 3) gaussMean_memLp_lipEnvelope abs_gaussMeanCrit_sub_le_lipschitz
    K γ hγ
  refine ⟨ε, hε, δ1, hδ1, fun δ hδ hδ1' g h' hg hh hgh =>
    (h δ hδ hδ1' g h' hg hh hgh).trans (mul_le_mul_of_nonneg_left ?_ hγ.le)⟩
  rw [mul_pow]
  have : 1 ≤ gaussMeanRateConst ^ 2 := one_le_pow₀ hC1
  nlinarith [sq_nonneg δ]

private theorem gaussMean_tendsto_rate :
    Tendsto (fun n : ℕ => Real.sqrt n / gaussMeanRateConst) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (one_pos.trans_le one_le_gaussMeanRateConst)

private theorem gaussMean_rate_eq : ∀ᶠ n : ℕ in atTop,
    (Real.sqrt n / gaussMeanRateConst) ^ 2 *
      (gaussMeanRateConst * (Real.sqrt n / gaussMeanRateConst)⁻¹) = Real.sqrt n := by
  have hC : 0 < gaussMeanRateConst := one_pos.trans_le one_le_gaussMeanRateConst
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  field_simp

/-- The drift of the Gaussian mean model: `rₙ² P(m_{h/rₙ} − m₀) = −h²/2` for `n ≥ 1`. -/
private theorem gaussMean_localCrit_integral_eq {n : ℕ} (hn : 1 ≤ n) (h : ℝ) :
    ArgmaxLimits.localCrit univ ((Real.sqrt n / gaussMeanRateConst) ^ 2)
      (Real.sqrt n / gaussMeanRateConst) 0
      (fun θ => ∫ x, gaussMeanCrit θ x ∂gaussianReal 0 1) h = -(h ^ 2 / 2) := by
  have hC : 0 < gaussMeanRateConst := one_pos.trans_le one_le_gaussMeanRateConst
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  unfold ArgmaxLimits.localCrit
  rw [indicator_of_mem (mem_univ _)]
  simp only [integral_gaussMeanCrit, zero_add, smul_eq_mul]
  field_simp
  ring

/-! ### Non-vacuity of the argmax theorem -/

private theorem bddAbove_range_norm_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {K : Set ℝ}
    (hK : IsCompact K) : BddAbove (range fun h : K => ‖f h‖) := by
  have h := hK.bddAbove_image (f := fun h => ‖f h‖) (continuous_norm.comp hf).continuousOn
  rwa [image_eq_range] at h

private theorem exists_abs_le_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {K : Set ℝ}
    (hK : IsCompact K) : ∃ M : ℝ, ∀ h : K, |f h| ≤ M := by
  obtain ⟨M, hM⟩ := bddAbove_range_norm_of_continuous hf hK
  exact ⟨M, fun h => by rw [← Real.norm_eq_abs]; exact hM ⟨h, rfl⟩⟩

private theorem continuous_gaussMean_localCrit_empirical (A B : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    Continuous fun h => ArgmaxLimits.localCrit univ A B 0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, gaussMeanCrit θ (x i)) -
        fun θ => ∫ z, gaussMeanCrit θ z ∂gaussianReal 0 1) h := by
  unfold ArgmaxLimits.localCrit
  simp only [indicator_univ, Pi.sub_apply, integral_gaussMeanCrit]
  simp only [gaussMeanCrit, smul_eq_mul, zero_add]
  fun_prop


/-! ### (3.2.8) and the measurability conditions in the Gaussian mean model -/

private theorem continuous_gaussMeanCrit_param (z : ℝ) :
    Continuous fun θ : ℝ => gaussMeanCrit θ z := by
  unfold gaussMeanCrit
  fun_prop

/-- The classes `𝓜_δ = {m_θ − m₀ : |θ| < δ}` of the Gaussian mean model with envelopes
`δ(|x| + 3)` are VC-type with constants `(6, 1)` for `0 < δ < 3`. -/
private theorem gaussMean_isVCType_critDiffClass {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ < 3) :
    SupremumCoupling.IsVCType (critDiffClass gaussMeanCrit 0 δ) (δ • fun x : ℝ => |x| + 3) 6 1 := by
  have h := isVCType_of_lipschitz_param (d := 1) (Θ := {θ : Fin 1 → ℝ | ‖θ‖ < δ}) (θ₀ := 0)
    (R := δ) (fun θ hθ => by rw [sub_zero]; exact le_of_lt hθ)
    (f := fun θ z => gaussMeanCrit (θ 0) z - gaussMeanCrit 0 z)
    (fun θ _ => (gaussMean_measurable _).sub (gaussMean_measurable _))
    (F := fun x : ℝ => |x| + 3) gaussMean_measurable_lipEnvelope
    (fun θ hθ θ' hθ' x => ?_) (G := δ • fun x : ℝ => |x| + 3)
    (gaussMean_measurable_lipEnvelope.const_smul δ) (fun x => ?_)
  · rw [Nat.cast_one] at h
    refine h.mono ?_
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨fun _ => θ, ?_, rfl⟩
    show ‖fun _ : Fin 1 => θ‖ < δ
    rw [pi_norm_const]
    simpa using hθ
  · have h0 : ∀ θ : Fin 1 → ℝ, ‖θ‖ < δ → ‖θ 0 - 0‖ < 3 := fun θ hθ => by
      rw [sub_zero]
      exact ((norm_le_pi_norm θ 0).trans_lt hθ).trans hδ3
    have h1 := abs_gaussMeanCrit_sub_le_lipschitz (θ 0) (θ' 0) (h0 θ hθ) (h0 θ' hθ') x
    have h2 : ‖θ 0 - θ' 0‖ ≤ ‖θ - θ'‖ := norm_le_pi_norm (θ - θ') 0
    have h3 : 0 ≤ |x| + 3 := by positivity
    calc |gaussMeanCrit (θ 0) x - gaussMeanCrit 0 x - (gaussMeanCrit (θ' 0) x -
          gaussMeanCrit 0 x)| = |gaussMeanCrit (θ 0) x - gaussMeanCrit (θ' 0) x| := by ring_nf
      _ ≤ (|x| + 3) * ‖θ 0 - θ' 0‖ := h1
      _ ≤ ‖θ - θ'‖ * (|x| + 3) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right h2 h3
  · show δ * |(|x| + 3)| ≤ |δ * (|x| + 3)|
    rw [abs_mul, abs_of_pos hδ]

/-- (3.2.8) in the Gaussian mean model, with envelopes `M_δ = δ(|x| + 3)`, `δ₀ = 3`. -/
private theorem gaussMean_normalizedLocalUniformEntropy :
    NormalizedLocalUniformEntropy gaussMeanCrit 0 (fun δ => δ • fun x : ℝ => |x| + 3) 3 :=
  normalizedLocalUniformEntropy_of_isVCType (A := 6) (v := 1) (by norm_num) zero_le_one
    fun _ hδ hδ3 => gaussMean_isVCType_critDiffClass hδ hδ3

/-- **Non-vacuity of `exists_changingClassUniformEntropy_localCritClass`**: in the Gaussian mean
model `m_θ(x) = θx − θ²/2` under `N(0, 1)` (`θ₀ = 0`, `Θ = ℝ`), with envelopes
`M_δ = δ(|x| + 3)` (`δ₀ = 3`), `φ(δ) = Cδ` (`α = 1`, `C = gaussMeanRateConst`), `rₙ = √n/C` and
`aₙ = rₙ²`, every hypothesis holds: (3.2.8) because the classes `𝓜_δ` are VC-type with constants
`(6, 1)` independent of `δ` (`isVCType_of_lipschitz_param`), and the measurability conditions
because `θ ↦ m_θ(x)` is continuous. So the localized classes on a compact `K` satisfy the
hypotheses of Theorem 2.11.24. -/
theorem gaussMean_exists_changingClassUniformEntropy_localCritClass {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ N : ℕ, ChangingClassUniformEntropy (gaussianReal 0 1)
      (localCritClass univ
        (fun n : ℕ => if n < N then 0 else (Real.sqrt n / gaussMeanRateConst) ^ 2)
        (fun n : ℕ => Real.sqrt n / gaussMeanRateConst) (fun _ => (0 : ℝ)) gaussMeanCrit K) :=
  exists_changingClassUniformEntropy_localCritClass (gaussianReal 0 1) (Θ := univ) (θ0 := 0)
    univ_mem gaussMean_measurable (δ0 := 3) (by norm_num) (M := fun δ => δ • fun x : ℝ => |x| + 3)
    (fun δ _ _ => gaussMean_measurable_lipEnvelope.const_smul δ)
    (fun δ _ hδ θ hθ x => abs_sub_le_smul_of_lipschitz (fun x => by positivity)
      abs_gaussMeanCrit_sub_le_lipschitz hδ.le θ hθ x)
    (φ := fun δ => gaussMeanRateConst * δ)
    (fun δ hδ _ => mul_pos (one_pos.trans_le one_le_gaussMeanRateConst) hδ)
    (fun δ hδ _ => gaussMean_eLpNorm_envelope_le hδ) gaussMean_antitoneOn_div_rpow
    gaussMean_tendsto_lindeberg gaussMean_disp gaussMean_normalizedLocalUniformEntropy
    gaussMean_tendsto_rate gaussMean_rate_eq (Eventually.of_forall fun _ => rfl) hK.isBounded
    (eventually_separable_localCritClass_of_continuousOn univ_mem
      (fun z => (continuous_gaussMeanCrit_param z).continuousOn) _ gaussMean_tendsto_rate hK)
    (eventually_measurable_signedSup_localCritClass_of_continuousOn univ_mem gaussMean_measurable
      (fun z => (continuous_gaussMeanCrit_param z).continuousOn) _ gaussMean_tendsto_rate hK)

/-- **Non-vacuity of `weakConv_localCrit_argmax_of_normalizedLocalUniformEntropy`** (Theorem
3.2.10, uniform entropy form), with every hypothesis discharged: the Gaussian mean model
`m_θ(x) = θx − θ²/2` under `N(0, 1)` with `θ₀ = 0`, `Θ = ℝ`, envelopes `M_δ = δ(|x| + 3)`,
`φ(δ) = Cδ`, `rₙ = √n/C`, `aₙ = rₙ²` (`C = gaussMeanRateConst`), the sample mean `X̄ₙ` as the
(exact) maximizer, the limit process `G(ω, h) = hω/C` on `(ℝ, N(0, 1))`, the drift
`q(h) = −h²/2`, and the maximizer `ĥ(ω) = ω/C` of `hω/C − h²/2`. (3.2.8) holds because the
classes `𝓜_δ` are VC-type uniformly in `δ`; the measurability conditions hold because
`θ ↦ m_θ(x)` is continuous. The conclusion is `(√n/C) X̄ₙ ⇝ N(0, 1/C²)`. -/
theorem gaussMean_weakConv_localCrit_argmax_of_normalizedLocalUniformEntropy :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => (Real.sqrt n / gaussMeanRateConst) • (piMean n y - 0)) atTop
      ((gaussianReal 0 1).map fun ω : ℝ => ω / gaussMeanRateConst) := by
  set C := gaussMeanRateConst with hCdef
  have hC : 0 < C := one_pos.trans_le one_le_gaussMeanRateConst
  set aK : ∀ K : Set ℝ, LInf K := fun K => linfOfFun fun h : K => (h : ℝ) / C with haKdef
  have haK : ∀ K : Set ℝ, IsCompact K → ∀ h : K, aK K h = (h : ℝ) / C := fun K hK h => by
    obtain ⟨M, hM⟩ := exists_abs_le_of_continuous (continuous_id.div_const C) hK
    exact linfOfFun_apply hM h
  have hcrit : ∀ z, ContinuousOn (fun θ => gaussMeanCrit θ z) univ := fun z =>
    (continuous_gaussMeanCrit_param z).continuousOn
  refine weakConv_localCrit_argmax_of_normalizedLocalUniformEntropy (gaussianReal 0 1)
    (Θ := univ) (θ0 := 0) univ_mem gaussMean_measurable (fun θ _ => gaussMean_integrable θ)
    (δ0 := 3) (by norm_num) (M := fun δ => δ • fun x : ℝ => |x| + 3)
    (fun δ _ _ => gaussMean_measurable_lipEnvelope.const_smul δ)
    (fun δ _ hδ θ hθ x => abs_sub_le_smul_of_lipschitz (fun x => by positivity)
      abs_gaussMeanCrit_sub_le_lipschitz hδ.le θ hθ x)
    (φ := fun δ => C * δ) (fun δ hδ _ => mul_pos hC hδ)
    (fun δ hδ _ => gaussMean_eLpNorm_envelope_le hδ) gaussMean_antitoneOn_div_rpow
    gaussMean_tendsto_lindeberg gaussMean_disp (v := fun g h => (g - h) ^ 2 / C ^ 2)
    gaussMean_tendsto_integral_sq_div gaussMean_normalizedLocalUniformEntropy
    (r := fun n : ℕ => Real.sqrt n / C) gaussMean_tendsto_rate gaussMean_rate_eq
    (Eventually.of_forall fun _ => rfl)
    (fun K hK => eventually_separable_localCritClass_of_continuousOn univ_mem hcrit _
      gaussMean_tendsto_rate hK)
    (fun K hK => eventually_measurable_signedSup_localCritClass_of_continuousOn univ_mem
      gaussMean_measurable hcrit _ gaussMean_tendsto_rate hK)
    (GK := fun K n x => linfOfFun fun h : K => ArgmaxLimits.localCrit univ
      ((Real.sqrt n / C) ^ 2) (Real.sqrt n / C) 0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, gaussMeanCrit θ (x i)) -
        fun θ => ∫ z, gaussMeanCrit θ z ∂gaussianReal 0 1) h)
    (fun K hK n x h => by
      obtain ⟨M, hM⟩ := exists_abs_le_of_continuous
        (continuous_gaussMean_localCrit_empirical ((Real.sqrt n / C) ^ 2) (Real.sqrt n / C) x) hK
      exact linfOfFun_apply hM h)
    (P' := gaussianReal 0 1) (G := fun ω h => h * ω / C) (GK' := fun K ω => ω • aK K)
    (fun K hK ω h => ?_)
    (fun K _ => (continuous_id.smul continuous_const).measurable.aemeasurable)
    (fun K _ => isTight_gaussianLine (aK K)) (fun K hK k c => ?_) (q := fun h => -(h ^ 2 / 2))
    (fun K hK => bddAbove_range_norm_of_continuous (f := fun h : ℝ => -(h ^ 2 / 2))
      (by fun_prop) hK) (fun K _ ε hε => ?_)
    (θn := fun n y => piMean n y) (Eventually.of_forall fun _ _ => mem_univ _)
    (fun ε hε => ?_) (fun ε hε => ?_) (hl := fun ω => ω / C) (measurable_id.div_const C) ?_
    (fun ε hε => ?_)
  · -- the limit process
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, haK K hK h]
    ring
  · -- the Gaussian marginals
    have hcont : Continuous fun ω : ℝ => ω • aK K := continuous_id.smul continuous_const
    rw [Measure.map_map (continuous_coordVec c).measurable hcont.measurable]
    have e : (coordVec c ∘ fun ω : ℝ => ω • aK K) = fun ω => ω • coordVec c (aK K) := by
      funext ω
      ext j
      simp [coordVec]
    rw [e, gaussianReal_map_smul_eq_multivariateGaussian]
    congr 1
    ext j l
    simp only [coordVec, Matrix.of_apply, PiLp.toLp_apply, haK K hK, sub_zero]
    field_simp
    ring
  · -- the drift
    filter_upwards [eventually_ge_atTop 1] with n hn h _
    rw [gaussMean_localCrit_integral_eq hn, sub_self, abs_zero]
    exact hε.le
  · -- near maximization (the sample mean maximizes exactly)
    refine (gaussMean_near_pi (ε * C ^ 2) (by positivity)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have e : ε * C ^ 2 / n = ε / (Real.sqrt n / C) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp
    simp only [e]
  · -- tightness of `rₙ X̄ₙ`
    obtain ⟨K0, hK0⟩ := boundedOuterProb_sqrt_mul_piMean ε hε
    refine ⟨Metric.closedBall 0 (K0 / C), isCompact_closedBall _ _,
      Filter.limsup_le_of_le (h := hK0.mono fun n hn => (measure_mono ?_).trans hn)⟩
    intro x hx
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, not_le, norm_smul,
      Real.norm_eq_abs, abs_div, abs_of_pos hC] at hx ⊢
    rw [abs_mul, abs_abs]
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hC] at hx
    exact hx
  · -- the unique maximizer of `hω/C − h²/2`
    refine Eventually.of_forall fun ω => ⟨(by fun_prop : Continuous fun h : ℝ =>
      h * ω / C + -(h ^ 2 / 2)).upperSemicontinuous, fun h hne => ?_⟩
    have key : ω / C * ω / C + -((ω / C) ^ 2 / 2) - (h * ω / C + -(h ^ 2 / 2)) =
        (h - ω / C) ^ 2 / 2 := by ring
    have hpos : 0 < (h - ω / C) ^ 2 := by
      have : h - ω / C ≠ 0 := sub_ne_zero.2 hne
      positivity
    linarith
  · -- tightness of the maximizer
    obtain ⟨K, hK, hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := (gaussianReal 0 1).map fun ω : ℝ => ω / C))
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    refine ⟨K, hK, ?_⟩
    have h := hμ _ (mem_singleton _)
    rwa [Measure.map_apply (by fun_prop : Measurable fun ω : ℝ => ω / C)
      hK.isClosed.measurableSet.compl] at h

end GaussMean


/-! ### The closed-window classes of Example 3.2.13 are not pointwise separable -/

section Window

open IntervalIndicators

/-- If closed windows `[uₖ + α, uₖ + β]` converge pointwise to `[θ + α, θ + β]` (as indicator
functions), then eventually `uₖ = θ`: at `θ + β` the limit forces `θ ≤ uₖ`, at `θ + α` it forces
`uₖ ≤ θ`. -/
private theorem eventually_eq_of_tendsto_windowCrit {α β θ : ℝ} (hαβ : α ≤ β) {u : ℕ → ℝ}
    (h : ∀ z, Tendsto (fun k => windowCrit α β (u k) z) atTop (𝓝 (windowCrit α β θ z))) :
    ∀ᶠ k in atTop, u k = θ := by
  have hone : ∀ z, z ∈ Icc (θ + α) (θ + β) →
      ∀ᶠ k in atTop, z ∈ Icc (u k + α) (u k + β) := fun z hz => by
    have h1 : windowCrit α β θ z = 1 := by simp [windowCrit, indicator_of_mem hz]
    filter_upwards [(h z).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < windowCrit α β θ z by
      rw [h1]; norm_num))] with k hk
    by_contra hz'
    simp [windowCrit, indicator_of_notMem hz'] at hk
    linarith
  filter_upwards [hone (θ + β) ⟨by linarith, le_rfl⟩, hone (θ + α) ⟨le_rfl, by linarith⟩]
    with k h1 h2
  linarith [h1.2, h2.1]

/-- **The localized classes of the integral mode estimator are not pointwise separable**
(van der Vaart and Wellner (2023), Example 3.2.13, pp. 402–403). For the closed windows
`m_θ = 1_{[θ+α, θ+β]}` (`α ≤ β`, `Θ = ℝ`), if for some `n ≥ 1` the scales satisfy `aₙ ≠ 0`,
`rₙ ≠ 0` and `K ⊆ ℝ` is uncountable, then the localized classes
`{(aₙ/√n)(m_{θ₀+h/rₙ} − m_{θ₀}) : h ∈ K}` are not pointwise separable, so they never satisfy the
hypotheses `ChangingClassUniformEntropy` of the library's Theorem 2.11.24. A sequence of
closed windows of a fixed length converges pointwise to a given window only if it is eventually
equal to it, so a countable pointwise-dense subclass would contain the whole (uncountable)
class.

The book (p. 403) says only that these classes are Vapnik–Červonenkis; from this we infer that
it intends the uniform entropy route (3.2.8), under the measurability conditions of
Theorem 2.14.1. The library's Theorem 2.11.24 replaces `P`-measurability by pointwise
separability, which fails here; the
example goes through the bracketing route (3.2.9) instead
(`changingClassBracketing_localCritClass_windowCrit`). -/
theorem not_changingClassUniformEntropy_localCritClass_windowCrit (P : Measure ℝ)
    {α β θ0 : ℝ} (hαβ : α ≤ β) {a r : ℕ → ℝ} {K : Set ℝ} (hK : ¬ K.Countable) {n : ℕ}
    (hn : 0 < n) (ha : a n ≠ 0) (hr : r n ≠ 0) :
    ¬ ChangingClassUniformEntropy P
      (localCritClass univ a r (fun _ => θ0) (windowCrit α β) K) := by
  intro hcond
  obtain ⟨𝓖, h𝓖, h𝓖c, happ⟩ := hcond.separable n
  set f := localCritClass univ a r (fun _ => θ0) (windowCrit α β) K n with hfdef
  set c : ℝ := (Real.sqrt n)⁻¹ * a n with hcdef
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne') ha
  set θ : K → ℝ := fun t => θ0 + (r n)⁻¹ * t with hθdef
  have hf : ∀ t z, f t z = c * (windowCrit α β (θ t) z - windowCrit α β θ0 z) := fun t z => by
    simp only [hfdef, localCritClass, indicator_univ, smul_eq_mul, hcdef, hθdef]
    ring
  have hW : ∀ t z, windowCrit α β (θ t) z = c⁻¹ * f t z + windowCrit α β θ0 z := fun t z => by
    rw [hf]
    field_simp
    ring
  -- every member of the class lies in `𝓖`
  have hsub : range f ⊆ 𝓖 := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨g, hg𝓖, hg⟩ := happ t
    choose s hs using fun k => h𝓖 (hg𝓖 k)
    have hlim : ∀ z, Tendsto (fun k => windowCrit α β (θ (s k)) z) atTop
        (𝓝 (windowCrit α β (θ t) z)) := fun z => by
      simp_rw [hW, hs]
      exact ((hg z).const_mul c⁻¹).add_const _
    obtain ⟨k, hk⟩ := (eventually_eq_of_tendsto_windowCrit hαβ hlim).exists
    have hfk : f (s k) = f t := funext fun z => by rw [hf, hf, hk]
    rw [← hfk, hs k]
    exact hg𝓖 k
  -- the class is injective in the local parameter
  have hinj : Function.Injective f := fun s t hst => by
    have hlim : ∀ z, Tendsto (fun _ : ℕ => windowCrit α β (θ s) z) atTop
        (𝓝 (windowCrit α β (θ t) z)) := fun z => by
      rw [hW, hW, hst]
      exact tendsto_const_nhds
    obtain ⟨_, hk⟩ := (eventually_eq_of_tendsto_windowCrit hαβ hlim).exists
    have h1 : (r n)⁻¹ * (s : ℝ) = (r n)⁻¹ * t := by simpa [hθdef] using hk
    exact Subtype.ext (mul_left_cancel₀ (inv_ne_zero hr) h1)
  have hcount : (univ : Set K).Countable := by
    have := (h𝓖c.mono hsub).preimage hinj
    rwa [preimage_range] at this
  exact hK (Set.countable_coe_iff.1 (Set.countable_univ_iff.1 hcount))

/-- **Non-vacuity of `not_changingClassUniformEntropy_localCritClass_windowCrit`**: with the
book's window `[θ − 1, θ + 1]`, the scales `aₙ = n^{2/3}`, `rₙ = n^{1/3}` of Example 3.2.13 and
`K = [−1, 1]`, the localized classes do not satisfy `ChangingClassUniformEntropy`, for every
law `P`. -/
theorem not_changingClassUniformEntropy_localCritClass_windowCrit_example (P : Measure ℝ)
    (θ0 : ℝ) :
    ¬ ChangingClassUniformEntropy P (localCritClass univ
      (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ))
      (fun _ => θ0) (windowCrit (-1) 1) (Icc (-1) 1)) := by
  have hK : ¬ (Icc (-1 : ℝ) 1).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real (by norm_num)]
    exact not_le.2 Cardinal.aleph0_lt_continuum
  exact not_changingClassUniformEntropy_localCritClass_windowCrit P (by norm_num) hK
    (n := 1) one_pos (by simp) (by simp)

end Window

end EmpiricalProcess
