/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxChangingClassesBracketing
import EmpiricalProcess.Statistics.MEstimatorsNormalityLipschitz
import EmpiricalProcess.Donsker.ChangingClassesNormalized
import EmpiricalProcess.Donsker.BracketingArraysPartition
import EmpiricalProcess.Statistics.KacProcessCovariance
import EmpiricalProcess.Weak.GaussianLimit
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Theorem 3.2.10 under the bracketing condition (3.2.9), for general criterion functions

van der Vaart and Wellner (2023), §3.2.2, Theorem 3.2.10 (pp. 400–401). Let `X₁, X₂, …` be i.i.d.
`P`, let `m_θ` (`θ ∈ E`, a real normed space) be measurable criterion functions, `Θ` a
neighborhood of `θ₀`, and let `M_δ` be envelopes of the classes
`𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}` (`MEstimators.critDiffClass`) for `0 < δ < δ₀`. Let `φ > 0`
with `‖M_δ‖_{P,2} ≤ φ(δ)` and `δ ↦ φ(δ)/δ^α` nonincreasing on `(0, δ₀)`, and let `rₙ → ∞` solve
`rₙ² φ(1/rₙ) = √n` (eventually), `aₙ = rₙ²`. This file derives, from the book's conditions, the
hypotheses of Theorem 2.11.25 for the localized classes
`𝓕ₙ = {(rₙ²/√n)(m_{θ₀+h/rₙ} − m_θ₀) : h ∈ K}` (`localCritClass`) and the convergence of their
covariances, hence the weak convergence of the localized criterion process and the argmax limit,
through `weakConv_localCrit_of_changingClassBracketing` and
`ArgmaxLimits.weakConv_localCrit_argmax_add_drift`.

## Main declarations

* `NormalizedLocalBracketing`: (3.2.9) in the book's normalization by `‖M_δ‖_{P,2}`, with the
  book's integrand `√log N` (`sqrtLogIntegrand`), on `(0, 1]`.
* `exists_changingClassBracketing_localCritClass`: from (3.2.9), the first two displays of
  Theorem 3.2.10 and the rate equation, the localized classes (with the criterion scale set to
  `0` for finitely many `n`) satisfy the hypotheses of Theorem 2.11.25 (`ChangingClassBracketing`)
  on every bounded `K`.
* `weakConv_localCrit_of_normalizedLocalBracketing`: the localized criterion process converges
  weakly in `ℓ^∞(K)` to a tight Gaussian limit with the given covariance.
* `tendsto_cov_localCritClass_of_variogram`: (3.2.11) and the pointwise convergence of the drift
  give the covariance limit `(v(s, 0) + v(t, 0) − v(s, t))/2`, `v(g, h) = E(G(g) − G(h))²`.
* `weakConv_localCrit_argmax_of_normalizedLocalBracketing`: **Theorem 3.2.10 (bracketing form)**,
  `rₙ(θ̂ₙ − θ₀) ⇝ ĥ`, with the hypotheses of Theorem 2.11.25 and the covariance condition derived.
* `normalizedLocalBracketing_of_uniformLocalBracketing`: the `δ`-normalized form of (3.2.9)
  (`MEstimators.UniformLocalBracketing`) implies the book's form when `‖M_δ‖_{P,2} ≥ κ δ`.
* Non-vacuity in the Gaussian mean model `m_θ(x) = θx − θ²/2` under `N(0, 1)`:
  `gaussMean_exists_changingClassBracketing_localCritClass`,
  `gaussMean_tendsto_cov_localCritClass`, and the end-to-end example
  `gaussMean_weakConv_localCrit_argmax_of_normalizedLocalBracketing`, in which every hypothesis
  of Theorem 3.2.10 (including the Gaussian limit, its marginals and tightness, the maximizer
  and the rate) is discharged.

## Hypotheses compared with the book

* The book: `θ` in an open subset of Euclidean space, `θ ↦ P m_θ` twice continuously
  differentiable at a point of maximum `θ₀`. Here `E` is any real normed space, `Θ` is any
  neighborhood of `θ₀`, and the drift enters as in `ArgmaxLimits` (uniform convergence `hq` of
  `rₙ² P(m_{θ₀+h/rₙ} − m_θ₀)` on compacta to some `q`); the drift `½h'Vh` from a two-term
  expansion is `ArgmaxLimits.eventually_abs_localCrit_sub_le`.
* Envelopes, `φ > 0`, `‖M_δ‖_{P,2} ≤ φ(δ)` and the monotonicity of `φ(δ)/δ^α` are required only
  for `0 < δ < δ₀`; continuity of `φ` and `α < 2` are not used (they serve the rate theorem,
  which enters through the tightness hypothesis `hntight`, as in `ArgmaxLimits`). Envelopes are
  measurable (the book's `P*` becomes `P`).
* (3.2.9) is required on `(0, 1]` only; the book's `∫₀^∞` implies it
  (`normalizedLocalBracketing_of_lintegral_Ioi_ne_top`).
* The first display is used as stated; the second in the `ε`-`δ` form `hdisp` (for every `K`
  and `γ > 0` there are `ε, δ₁ > 0` with `P(m_{θ₀+δg} − m_{θ₀+δh})² ≤ γ φ(δ)²` whenever
  `0 < δ < δ₁`, `‖g‖, ‖h‖ ≤ K`, `‖g − h‖ < ε`), which unfolds
  `lim_{ε↓0} limsup_{δ↓0} sup … = 0`.
* (3.2.11) is `hvar` with `v(g, h)` in place of `E(G(g) − G(h))²`, and the Gaussian limit is
  required to have covariance `(v(s, 0) + v(t, 0) − v(s, t))/2`. The book's proof says that the
  covariance function converges to `EG(g)G(h)`. That identification holds only when `G(0) = 0`
  almost surely, which (3.2.11) does not force; in general the limit of the localized process
  (which vanishes at `h = 0`) is `G − G(0)`. The argmax of `G + q` is the same.
* The book's localized classes `(rₙ²/√n)𝓜_{K/rₙ}` miss the points with `‖h‖ = K` (`𝓜_δ` uses
  `‖θ − θ₀‖ < δ`); here the envelope `M_{R/rₙ}` with `R > sup_K ‖h‖` is used.
* `aₙ = rₙ²` and the rate equation are assumed only eventually. The classes of Theorem 2.11.25
  need envelopes for every `n`, so the scale is replaced by `0` for the finitely many `n` before
  the rate equation and the radius condition hold; this changes the localized processes only for
  those `n`.
* The existence of a version of `G` with bounded uniformly continuous paths on compacta and
  Proposition A.2.25 are not proved here: the restrictions of `G` to compacta (tight in
  `ℓ^∞(K)`, Gaussian marginals), the maximizer `ĥ` and its tightness are inputs, as in
  `weakConv_localCrit_argmax_of_changingClassBracketing`.

## Not formalized

* The uniform entropy alternative (3.2.8) is not in this file: it is
  `EmpiricalProcess.Statistics.ArgmaxChangingClassesLocalUniformEntropy` (through
  Theorem 2.11.24, with the library's measurability conditions in place of those of
  Theorem 2.14.1).
* Inside this theorem: the tightness of `rₙ(θ̂ₙ − θ₀)` from Theorem 3.2.5 and the drift from the
  two-term expansion (both are available separately in the library).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

section Condition

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E]

/-- **The bracketing condition (3.2.9)** (van der Vaart and Wellner (2023), p. 400) in the
book's normalization: `∫₀¹ sup_{0<δ<δ₀} √(log N_[](ε ‖M_δ‖_{P,2}, 𝓜_δ, L₂(P))) dε < ∞`, where
`𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}` (`MEstimators.critDiffClass`) and `M_δ` is an envelope. The
book integrates over `(0, ∞)`, which implies this
(`normalizedLocalBracketing_of_lintegral_Ioi_ne_top`). -/
def NormalizedLocalBracketing (P : Measure 𝒳) (m : E → 𝒳 → ℝ) (θ0 : E) (M : ℝ → 𝒳 → ℝ)
    (δ0 : ℝ) : Prop :=
  ∫⁻ ε in Ioc 0 1, ⨆ δ ∈ Ioo 0 δ0, sqrtLogIntegrand (l2BracketingNumber P
    (ENNReal.ofReal ε * eLpNorm (M δ) 2 P) (MEstimators.critDiffClass m θ0 δ)) ≠ ⊤

/-- The book's form of (3.2.9), over `(0, ∞)`, implies `NormalizedLocalBracketing`. -/
theorem normalizedLocalBracketing_of_lintegral_Ioi_ne_top {P : Measure 𝒳} {m : E → 𝒳 → ℝ}
    {θ0 : E} {M : ℝ → 𝒳 → ℝ} {δ0 : ℝ}
    (h : ∫⁻ ε in Ioi 0, ⨆ δ ∈ Ioo 0 δ0, sqrtLogIntegrand (l2BracketingNumber P
      (ENNReal.ofReal ε * eLpNorm (M δ) 2 P) (MEstimators.critDiffClass m θ0 δ)) ≠ ⊤) :
    NormalizedLocalBracketing P m θ0 M δ0 :=
  ne_top_of_le_ne_top h (lintegral_mono_set Ioc_subset_Ioi_self)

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
private theorem localCritClass_of_eq_zero {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E}
    {m : E → 𝒳 → ℝ} (K : Set E) {n : ℕ} (ha : a n = 0) (h : K) :
    localCritClass Θ a r θc m K n h = 0 := by
  funext z
  simp [localCritClass, ha]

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


/-- **The hypotheses of Theorem 2.11.25 for the localized classes, from (3.2.9) and the
conditions of Theorem 3.2.10** (van der Vaart and Wellner (2023), proof of Theorem 3.2.10,
p. 401: "These conditions are implied by the conditions of the theorem"). Let `Θ` be a
neighborhood of `θ₀`, `m_θ` measurable, `M_δ` (`0 < δ < δ₀`) measurable envelopes of
`𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}`, and `φ > 0` with `‖M_δ‖_{P,2} ≤ φ(δ)` and `φ(δ)/δ^α`
nonincreasing on `(0, δ₀)`. Assume the first display of Theorem 3.2.10
(`P M_δ² 1{M_δ > η δ⁻² φ(δ)²} = o(φ(δ)²)` for every `η > 0`), the second in the `ε`-`δ` form
`hdisp`, the bracketing condition (3.2.9) (`NormalizedLocalBracketing`), `rₙ → ∞`, and
eventually `rₙ² φ(1/rₙ) = √n` and `aₙ = rₙ²`. Then for every bounded `K` there is `N` such that
the localized classes `localCritClass Θ a' r θ₀ m K`, with `a'ₙ = 0` for `n < N` and `a'ₙ = aₙ`
otherwise, satisfy the hypotheses of Theorem 2.11.25 (`ChangingClassBracketing`).

**Proof** (the book's): with `R > sup_K ‖h‖`, `R ≥ 1`, the envelopes are
`Fₙ = (rₙ²/√n) M_{R/rₙ} = M_{R/rₙ}/φ(1/rₙ)`, and `φ(R/rₙ) ≤ R^α φ(1/rₙ)` gives
`‖Fₙ‖_{P,2} ≤ R^α`; the Lindeberg condition is the first display at `δ = R/rₙ` with `η` replaced
by `η R^{2−2α}`; the `L₂` condition is the second display at `δ = 1/rₙ`; and since
`𝓕ₙ ⊆ (rₙ²/√n) 𝓜_{R/rₙ}`, the normalized bracketing integral of `𝓕ₙ` up to `δₙ` is bounded by
the integral in (3.2.9) over `(0, δₙ]`, which tends to `0`; the normalized condition gives the
library's (`tendsto_l2BracketingIntegral_of_normalized`). -/
theorem exists_changingClassBracketing_localCritClass (P : Measure 𝒳) [IsProbabilityMeasure P]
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
    (hbr : NormalizedLocalBracketing P m θ0 M δ0)
    {r a : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n) (ha : ∀ᶠ n in atTop, a n = r n ^ 2)
    {K : Set E} (hK : Bornology.IsBounded K) :
    ∃ N : ℕ, ChangingClassBracketing P
      (localCritClass Θ (fun n => if n < N then 0 else a n) r (fun _ => θ0) m K) := by
  obtain ⟨R0, hR0, hR0K⟩ := hK.exists_pos_norm_le
  set R : ℝ := R0 + 1 with hRdef
  have hR1 : 1 ≤ R := by linarith
  have hR : 0 < R := by linarith
  have hKR : ∀ h : K, ‖(h : E)‖ < R := fun h => (hR0K h h.2).trans_lt (by linarith)
  obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.1 hΘ
  have hu0 : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hRu : Tendsto (fun n => R * (r n)⁻¹) atTop (𝓝 0) := by simpa using hu0.const_mul R
  have hev : ∀ᶠ n in atTop, 1 ≤ n ∧ 0 < r n ∧ R * (r n)⁻¹ < min δ0 ε0 ∧
      r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n ∧ a n = r n ^ 2 :=
    (eventually_ge_atTop 1).and ((hr.eventually_gt_atTop 0).and
      ((hRu.eventually (gt_mem_nhds (lt_min hδ0 hε0))).and (hrφ.and ha)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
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
    localCritClass_of_eq_zero K (by simp [ha'def, hn]) h
  have hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P := fun δ h1 h2 =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_of_le_of_lt (hMφ δ h1 h2) ENNReal.ofReal_lt_top)
  set F : ℕ → 𝒳 → ℝ := fun n => if n < N then 0 else fun z => c n * M (R * (r n)⁻¹) z
    with hFdef
  have hFeq : ∀ n, N ≤ n → F n = fun z => c n * M (R * (r n)⁻¹) z := fun n hn => by
    simp [hFdef, not_lt.2 hn]
  have hρn : Tendsto (fun n => R * (r n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hRu, (eventually_ge_atTop N).mono fun n hn => hρ n hn⟩
  refine ⟨fun n t => ?_, ⟨F, fun n => ?_, fun n t z => ?_, fun n => ?_, fun η hη => ?_⟩,
    fun δ hδa hδp hδ0' => ?_, fun δ hδa hδp hδ0' => ?_⟩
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
  · by_cases hn : n < N
    · simp only [hFdef, hn, ↓reduceIte]
      exact MemLp.zero
    · rw [hFeq n (not_lt.1 hn)]
      exact (hM2 _ (hρ n (not_lt.1 hn)) (hρδ n (not_lt.1 hn))).const_mul _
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
  · -- the bracketing condition
    refine tendsto_l2BracketingIntegral_of_normalized P (F := F) (C := R ^ α) ?_ ?_ δ hδa hδp
      hδ0'
    · filter_upwards [eventually_ge_atTop N] with n hn
      rw [hFeq n hn]
      calc eLpNorm (fun z => c n * M (R * (r n)⁻¹) z) 2 P
          = ENNReal.ofReal (c n) * eLpNorm (M (R * (r n)⁻¹)) 2 P := by
            rw [show (fun z => c n * M (R * (r n)⁻¹) z) = c n • M (R * (r n)⁻¹) from rfl,
              eLpNorm_const_smul, Real.eNorm_eq_ofReal (hc n hn).le]
        _ ≤ ENNReal.ofReal (c n) * ENNReal.ofReal (φ (R * (r n)⁻¹)) :=
            by gcongr; exact hMφ _ (hρ n hn) (hρδ n hn)
        _ = ENNReal.ofReal (c n * φ (R * (r n)⁻¹)) := (ENNReal.ofReal_mul (hc n hn).le).symm
        _ ≤ ENNReal.ofReal (R ^ α) := ENNReal.ofReal_le_ofReal (hcρ n hn)
    · intro δ' hδ'a hδ'p hδ'0
      set H : ℝ → ℝ≥0∞ := fun ε => ⨆ δ ∈ Ioo 0 δ0, sqrtLogIntegrand (l2BracketingNumber P
        (ENNReal.ofReal ε * eLpNorm (M δ) 2 P) (MEstimators.critDiffClass m θ0 δ)) with hHdef
      have hδ'r : Tendsto (fun n => (δ' n : ℝ)) atTop (𝓝 0) := by
        simpa using NNReal.tendsto_coe.2 hδ'0
      have hH : Tendsto (fun n => ∫⁻ ε in Ioc 0 (δ' n : ℝ), H ε) atTop (𝓝 0) := by
        have h1 := tendsto_setLIntegral_zero (μ := volume.restrict (Ioc (0 : ℝ) 1)) (f := H)
          hbr (l := atTop) (s := fun n => Ioc 0 (δ' n : ℝ)) ?_
        · refine h1.congr' ?_
          filter_upwards [hδ'r.eventually (ge_mem_nhds one_pos)] with n hn
          rw [Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.2 (Ioc_subset_Ioc_right hn)]
        · have h2 : Tendsto (fun n => ENNReal.ofReal (δ' n : ℝ)) atTop (𝓝 0) := by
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
      unfold normalizedL2BracketingIntegral
      refine setLIntegral_mono' measurableSet_Ioc fun ε _ => ?_
      refine le_iSup₂_of_le (f := fun δ (_ : δ ∈ Ioo 0 δ0) => sqrtLogIntegrand
        (l2BracketingNumber P (ENNReal.ofReal ε * eLpNorm (M δ) 2 P)
          (MEstimators.critDiffClass m θ0 δ))) (R * (r n)⁻¹) ⟨hρ n hn, hρδ n hn⟩
        (sqrtLogIntegrand_mono ?_)
      have hsub : range (f n) ⊆
          (fun g => c n • g) '' MEstimators.critDiffClass m θ0 (R * (r n)⁻¹) := by
        rintro _ ⟨h, rfl⟩
        exact ⟨_, ⟨θ0 + (r n)⁻¹ • (h : E), hnorm n hn h, rfl⟩, (hfeq n hn h).symm⟩
      refine (bracketingNumber_mono_set hsub).trans
        (l2BracketingNumber_smul_image_le P (hc n hn) (le_of_eq ?_) _)
      rw [hFeq n hn, show (fun z => c n * M (R * (r n)⁻¹) z) = c n • M (R * (r n)⁻¹) from rfl,
        eLpNorm_const_smul, Real.eNorm_eq_ofReal (hc n hn).le]
      ring

omit [MeasurableSpace 𝒳] in
/-- The localized class at `n` depends on the criterion scale only through `aₙ`. -/
private theorem localCritClass_congr_apply {Θ : Set E} {a b r : ℕ → ℝ} {θc : ℕ → E}
    {m : E → 𝒳 → ℝ} (K : Set E) {n : ℕ} (hab : a n = b n) :
    localCritClass Θ a r θc m K n = localCritClass Θ b r θc m K n := by
  unfold localCritClass
  rw [hab]

/-- **Weak convergence of the localized criterion process under (3.2.9)** (van der Vaart and
Wellner (2023), proof of Theorem 3.2.10, p. 401). Under the hypotheses of
`exists_changingClassBracketing_localCritClass` and `m_θ ∈ L₁(P)` for `θ ∈ Θ`, if the
covariances of the localized classes on a compact `K` converge to `Kc`, then the centered
localized criterion `h ↦ rₙ²(ℙₙ − P)(m_{θ₀+h/rₙ} − m_θ₀) 1{θ₀ + h/rₙ ∈ Θ}` converges weakly in
`ℓ^∞(K)` to the law of any process whose law on `ℓ^∞(K)` is tight with marginals `N(0, Kc)`.
Proof: `exists_changingClassBracketing_localCritClass` and
`weakConv_localCrit_of_changingClassBracketing` (Theorem 2.11.25) for the modified scale; the
processes agree for large `n`. -/
theorem weakConv_localCrit_of_normalizedLocalBracketing (P : Measure 𝒳) [IsProbabilityMeasure P]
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
    (hbr : NormalizedLocalBracketing P m θ0 M δ0)
    {r a : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n) (ha : ∀ᶠ n in atTop, a n = r n ^ 2)
    {K : Set E} (hK : IsCompact K) {Kc : K → K → ℝ}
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
  obtain ⟨N, hcb⟩ := exists_changingClassBracketing_localCritClass P hΘ hm hδ0 hMm hmM hφ hMφ
    hφα hLind hdisp hbr hr hrφ ha hK.isBounded
  set a' : ℕ → ℝ := fun n => if n < N then 0 else a n with ha'def
  have ha' : ∀ n, N ≤ n → a' n = a n := fun n hn => by simp [ha'def, not_lt.2 hn]
  have hcov' : ∀ s t, Tendsto (fun n => ∫ z, (localCritClass Θ a' r (fun _ => θ0) m K n s z -
      ∫ z', localCritClass Θ a' r (fun _ => θ0) m K n s z' ∂P) *
      (localCritClass Θ a' r (fun _ => θ0) m K n t z -
        ∫ z', localCritClass Θ a' r (fun _ => θ0) m K n t z' ∂P) ∂P) atTop
        (𝓝 (Kc s t)) := fun s t => by
    refine (hcov s t).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [localCritClass_congr_apply K (ha' n hn)]
  set GK' : ∀ n, (Fin n → 𝒳) → LInf K := fun n x => if n < N then 0 else GK n x with hGK'def
  have hGK' : ∀ n x (h : K), GK' n x h = ArgmaxLimits.localCrit Θ (a' n) (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h := by
    intro n x h
    by_cases hn : n < N
    · simp [hGK'def, hn, ha'def, ArgmaxLimits.localCrit]
    · simp only [hGK'def, hn, ↓reduceIte]
      rw [hGK, ha' n (not_lt.1 hn)]
  have hw := weakConv_localCrit_of_changingClassBracketing P hmint hK hcb hcov' hGK' hG'm
    hG'tight hG'marg
  intro g
  refine (hw g).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [hGK'def, not_lt.2 hn]

/-- The covariance of two scaled square-integrable functions, through squared differences:
`Cov(cg, ch) = (c²Pg² + c²Ph² − c²P(g − h)²)/2 − (cPg)(cPh)`. -/
private theorem integral_smul_sub_mul_smul_sub_eq (P : Measure 𝒳) [IsProbabilityMeasure P]
    {g h : 𝒳 → ℝ} (hg : MemLp g 2 P) (hh : MemLp h 2 P) (c : ℝ) :
    ∫ z, ((c • g) z - ∫ z', (c • g) z' ∂P) * ((c • h) z - ∫ z', (c • h) z' ∂P) ∂P =
      (c ^ 2 * ∫ z, g z ^ 2 ∂P + c ^ 2 * ∫ z, h z ^ 2 ∂P - c ^ 2 * ∫ z, (g z - h z) ^ 2 ∂P) / 2
        - (c * ∫ z, g z ∂P) * (c * ∫ z, h z ∂P) := by
  have ig : Integrable g P := hg.integrable one_le_two
  have ih : Integrable h P := hh.integrable one_le_two
  have i1 : Integrable (fun z => g z ^ 2) P := hg.integrable_sq
  have i2 : Integrable (fun z => h z ^ 2) P := hh.integrable_sq
  have i3 : Integrable (fun z => (g z - h z) ^ 2) P := (hg.sub hh).integrable_sq
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  set A := ∫ z, g z ∂P with hA
  set B := ∫ z, h z ∂P with hB
  have e : ∀ z, (c * g z - c * A) * (c * h z - c * B) =
      ((c ^ 2 / 2 * g z ^ 2 + c ^ 2 / 2 * h z ^ 2) - c ^ 2 / 2 * (g z - h z) ^ 2) -
        ((c * c * B) * g z + (c * c * A) * h z) + c * A * (c * B) := fun z => by ring
  simp_rw [e]
  have j1 : Integrable (fun z => c ^ 2 / 2 * g z ^ 2 + c ^ 2 / 2 * h z ^ 2) P :=
    (i1.const_mul _).add (i2.const_mul _)
  have j2 : Integrable (fun z => (c ^ 2 / 2 * g z ^ 2 + c ^ 2 / 2 * h z ^ 2) -
      c ^ 2 / 2 * (g z - h z) ^ 2) P := j1.sub (i3.const_mul _)
  have j3 : Integrable (fun z => (c * c * B) * g z + (c * c * A) * h z) P :=
    (ig.const_mul _).add (ih.const_mul _)
  have k1 : Integrable (fun z => (c ^ 2 / 2 * g z ^ 2 + c ^ 2 / 2 * h z ^ 2 -
      c ^ 2 / 2 * (g z - h z) ^ 2) - (c * c * B * g z + c * c * A * h z)) P := j2.sub j3
  rw [integral_add k1 (integrable_const _), integral_sub j2 j3, integral_sub j1
    (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _),
    integral_add (ig.const_mul _) (ih.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul]
  ring

/-- **The covariance condition from (3.2.11)** (van der Vaart and Wellner (2023), proof of
Theorem 3.2.10, p. 401). Let `Θ` be a neighborhood of `θ₀`, `m_θ ∈ L₁(P)` for `θ ∈ Θ`, `M_δ`
square-integrable envelopes of `𝓜_δ` for `0 < δ < δ₀`, `φ > 0` on `(0, δ₀)`, `rₙ → ∞`, and
eventually `rₙ² φ(1/rₙ) = √n`, `aₙ = rₙ²`. If (3.2.11) holds in the form
`P(m_{θ₀+δg} − m_{θ₀+δh})²/φ(δ)² → v(g, h)` as `δ ↓ 0` and the drift `rₙ²P(m_{θ₀+h/rₙ} − m_θ₀)`
converges for every `h`, then the covariances of the localized classes converge to
`(v(s, 0) + v(t, 0) − v(s, t))/2`.

With `v(g, h) = E(G(g) − G(h))²` the limit is `Cov(G(s) − G(0), G(t) − G(0))`; the book's
`EG(s)G(t)` (p. 401) is the same only when `G(0) = 0` almost surely. -/
theorem tendsto_cov_localCritClass_of_variogram (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ))
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ}
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P)
    {φ : ℝ → ℝ} (hφ : ∀ δ, 0 < δ → δ < δ0 → 0 < φ δ) {v : E → E → ℝ}
    (hvar : ∀ g h : E, Tendsto (fun δ => (∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P) /
      φ δ ^ 2) (𝓝[>] 0) (𝓝 (v g h)))
    {r a : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n) (ha : ∀ᶠ n in atTop, a n = r n ^ 2)
    {q : E → ℝ} (hdrift : ∀ h, Tendsto (fun n => ArgmaxLimits.localCrit Θ (a n) (r n) θ0
      (fun θ => ∫ z, m θ z ∂P) h) atTop (𝓝 (q h)))
    (K : Set E) (s t : K) :
    Tendsto (fun n => ∫ z, (localCritClass Θ a r (fun _ => θ0) m K n s z -
      ∫ z', localCritClass Θ a r (fun _ => θ0) m K n s z' ∂P) *
      (localCritClass Θ a r (fun _ => θ0) m K n t z -
        ∫ z', localCritClass Θ a r (fun _ => θ0) m K n t z' ∂P) ∂P) atTop
      (𝓝 ((v s 0 + v t 0 - v s t) / 2)) := by
  obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.1 hΘ
  set R : ℝ := ‖(s : E)‖ + ‖(t : E)‖ + 1 with hRdef
  have hR : 0 < R := by positivity
  have hu0 : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hu0' : Tendsto (fun n => (r n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hu0, (hr.eventually_gt_atTop 0).mono fun n hn => inv_pos.2 hn⟩
  have hRu : Tendsto (fun n => R * (r n)⁻¹) atTop (𝓝 0) := by simpa using hu0.const_mul R
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  -- the limits
  have hX := (hvar s 0).comp hu0'
  have hY := (hvar t 0).comp hu0'
  have hZ := (hvar s t).comp hu0'
  have hW := (tendsto_inv_atTop_zero.comp hs).mul (hdrift s)
  have hV := (tendsto_inv_atTop_zero.comp hs).mul (hdrift t)
  rw [zero_mul] at hW hV
  have hlim := (((hX.add hY).sub hZ).div_const 2).sub (hW.mul hV)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  have hev : ∀ᶠ n in atTop, 1 ≤ n ∧ 0 < r n ∧ R * (r n)⁻¹ < min (δ0 / 2) ε0 ∧
      r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n ∧ a n = r n ^ 2 :=
    (eventually_ge_atTop 1).and ((hr.eventually_gt_atTop 0).and
      ((hRu.eventually (gt_mem_nhds (lt_min (half_pos hδ0) hε0))).and (hrφ.and ha)))
  filter_upwards [hev] with n ⟨hn1, hr0, hRn, hφn, han⟩
  set u := (r n)⁻¹ with hudef
  have hu : 0 < u := inv_pos.2 hr0
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hRδ : R * u < δ0 / 2 := hRn.trans_le (min_le_left _ _)
  have hRε : R * u < ε0 := hRn.trans_le (min_le_right _ _)
  have huδ : u < δ0 := by
    have : u ≤ R * u := by
      refine le_mul_of_one_le_left hu.le ?_
      rw [hRdef]
      linarith [norm_nonneg (s : E), norm_nonneg (t : E)]
    linarith
  have hφu : 0 < φ u := hφ u hu huδ
  set c : ℝ := (Real.sqrt n)⁻¹ * a n with hcdef
  have hcφ : c * φ u = 1 := by
    rw [hcdef, han, mul_assoc, hφn, inv_mul_cancel₀ hsn.ne']
  have hnormk : ∀ k : E, ‖k‖ < R → ‖θ0 + u • k - θ0‖ < R * u := fun k hk => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hu, mul_comm]
    exact mul_lt_mul_of_pos_right hk hu
  have hsR : ‖(s : E)‖ < R := by rw [hRdef]; linarith [norm_nonneg (t : E)]
  have htR : ‖(t : E)‖ < R := by rw [hRdef]; linarith [norm_nonneg (s : E)]
  have hmemk : ∀ k : E, ‖k‖ < R → θ0 + u • k ∈ Θ := fun k hk =>
    hball (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact (hnormk k hk).trans hRε))
  have hθ0 : θ0 ∈ Θ := mem_of_mem_nhds hΘ
  have hL2 : ∀ k : E, ‖k‖ < R → MemLp (fun z => m (θ0 + u • k) z - m θ0 z) 2 P := fun k hk =>
    (hM2 (δ0 / 2) (half_pos hδ0) (half_lt_self hδ0)).of_le
      ((hm _).sub (hm _)).aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hmM _ (half_pos hδ0) (half_lt_self hδ0) _ ((hnormk k hk).trans hRδ) z).trans
          (le_abs_self _))
  have hfs := localCritClass_eq_smul_of_mem (a := a) (r := r) (θc := fun _ => θ0) (m := m) K s
    (hmemk s hsR)
  have hft := localCritClass_eq_smul_of_mem (a := a) (r := r) (θc := fun _ => θ0) (m := m) K t
    (hmemk t htR)
  have hc2 : ∀ x : ℝ, x / φ u ^ 2 = c ^ 2 * x := fun x => by
    have : c = (φ u)⁻¹ := eq_inv_of_mul_eq_one_left hcφ
    rw [this, inv_pow, div_eq_inv_mul]
  have hW' : ∀ k : E, ‖k‖ < R → (Real.sqrt n)⁻¹ * ArgmaxLimits.localCrit Θ (a n) (r n) θ0
      (fun θ => ∫ z, m θ z ∂P) k = c * ∫ z, (m (θ0 + u • k) z - m θ0 z) ∂P := fun k hk => by
    unfold ArgmaxLimits.localCrit
    rw [indicator_of_mem (hmemk k hk), integral_sub (hmint _ (hmemk k hk)) (hmint _ hθ0), hcdef,
      mul_assoc]
  rw [hfs, hft, integral_smul_sub_mul_smul_sub_eq P (hL2 s hsR) (hL2 t htR)]
  simp only [Function.comp_apply, smul_zero, add_zero]
  rw [← hcdef, hc2, hc2, hc2, hW' s hsR, hW' t htR]
  have hdiff : (fun z => (m (θ0 + u • (s : E)) z - m θ0 z - (m (θ0 + u • (t : E)) z - m θ0 z)) ^ 2)
      = fun z => (m (θ0 + u • (s : E)) z - m (θ0 + u • (t : E)) z) ^ 2 := by
    funext z
    ring
  rw [hdiff]

/-- **Theorem 3.2.10, bracketing form, for general criterion functions** (van der Vaart and
Wellner (2023), pp. 400–401). Let `X₁, X₂, …` be i.i.d. `P`, `Θ` a neighborhood of `θ₀` in a real
normed space `E`, `m_θ` measurable with `m_θ ∈ L₁(P)` on `Θ`. Assume: envelopes `M_δ` of `𝓜_δ`
for `0 < δ < δ₀` and `φ > 0` with `‖M_δ‖_{P,2} ≤ φ(δ)` and `φ(δ)/δ^α` nonincreasing; the first
display of the theorem (`hLind`), the second (`hdisp`) and (3.2.11) (`hvar`, with `v(g, h)` for
`E(G(g) − G(h))²`); the bracketing condition (3.2.9) (`NormalizedLocalBracketing`); `rₙ → ∞` with
`rₙ² φ(1/rₙ) = √n` and `aₙ = rₙ²` eventually. Let `G` be a process whose restrictions to compacta
are tight in `ℓ^∞(K)` with centered Gaussian marginals of covariance
`(v(s, 0) + v(t, 0) − v(s, t))/2`. Then the remaining hypotheses of
`ArgmaxLimits.weakConv_localCrit_argmax_add_drift` (drift `q`, unique maximizer `ĥ` of `G + q`,
near maximization of `θ ↦ ℙₙ m_θ`, tightness of `rₙ(θ̂ₙ − θ₀)`) give `rₙ(θ̂ₙ − θ₀) ⇝ ĥ`.

Compared with `weakConv_localCrit_argmax_of_changingClassBracketing`, the hypotheses of
Theorem 2.11.25 on the localized classes and the covariance convergence are derived from the
book's conditions (`exists_changingClassBracketing_localCritClass`,
`tendsto_cov_localCritClass_of_variogram`). The module docstring lists the remaining
differences from the book. -/
theorem weakConv_localCrit_argmax_of_normalizedLocalBracketing [MeasurableSpace E]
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
    (hbr : NormalizedLocalBracketing P m θ0 M δ0)
    {r a : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n) (ha : ∀ᶠ n in atTop, a n = r n ^ 2)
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
  exact weakConv_localCrit_of_normalizedLocalBracketing P hΘ hm hmint hδ0 hMm hmM hφ hMφ hφα
    hLind hdisp hbr hr hrφ ha hK (Kc := fun s t => (v s 0 + v t 0 - v s t) / 2)
    (fun s t => tendsto_cov_localCritClass_of_variogram P hΘ hm hmint hδ0 hmM hM2 hφ hvar hr hrφ
      ha hdrift K s t) (hGK K hK) (hGK'm K hK) (hGK'tight K hK) (hGK'marg K hK)

end Localized

section Comparison

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E]

/-- **The `δ`-normalized (3.2.9) implies the book's form** when the envelopes are not too small:
if `‖M_δ‖_{P,2} ≥ κδ` (`κ > 0`) and
`∫₀¹ sup_{0<δ<δ₀} √(1 + log N_[](uδ, 𝓜_δ, L₂(P))) du < ∞` (`MEstimators.UniformLocalBracketing`),
then `NormalizedLocalBracketing` holds. Proof: `N_[](ε‖M_δ‖, 𝓜_δ) ≤ N_[](κεδ, 𝓜_δ)`,
`√log N ≤ √(1 + log N)`, the substitution `u = κε`, and, for `u ≥ 1`, the bound of the integrand
by its (finite) value at `u = 1`. -/
theorem normalizedLocalBracketing_of_uniformLocalBracketing {P : Measure 𝒳} {m : E → 𝒳 → ℝ}
    {θ0 : E} {M : ℝ → 𝒳 → ℝ} {δ0 κ : ℝ} (hκ : 0 < κ)
    (hM : ∀ δ, 0 < δ → δ < δ0 → ENNReal.ofReal (κ * δ) ≤ eLpNorm (M δ) 2 P)
    (h : MEstimators.UniformLocalBracketing P m θ0 δ0) :
    NormalizedLocalBracketing P m θ0 M δ0 := by
  set L := MEstimators.localBracketingIntegrand P m θ0 δ0 with hLdef
  have hL : ∫⁻ u in Ioc 0 1, L u ≠ ⊤ := h
  have hLanti : ∀ u u', 0 < u → u ≤ u' → L u' ≤ L u := fun u u' _ huu' =>
    iSup₂_mono fun δ hδ => entropyIntegrand_mono (bracketingNumber_antitone_radius
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right huu' hδ.1.le)))
  have hL1 : L 1 ≠ ⊤ := by
    refine ne_top_of_le_ne_top hL ?_
    calc L 1 = ∫⁻ _u in Ioc (0 : ℝ) 1, L 1 := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ u in Ioc 0 1, L u :=
          setLIntegral_mono' measurableSet_Ioc fun u hu => hLanti u 1 hu.1 hu.2
  have hT : ∫⁻ u in Ioc 0 κ, L u ≠ ⊤ := by
    have hsub : Ioc 0 κ ⊆ Ioc 0 1 ∪ Ioc 1 (max κ 1) := by
      rw [Ioc_union_Ioc_eq_Ioc zero_le_one (le_max_right _ _)]
      exact Ioc_subset_Ioc_right (le_max_left _ _)
    refine ne_top_of_le_ne_top ?_ ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _))
    refine ENNReal.add_ne_top.2 ⟨hL, ne_top_of_le_ne_top ?_
      (setLIntegral_mono' measurableSet_Ioc fun u hu => hLanti 1 u one_pos hu.1.le)⟩
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top hL1 measure_Ioc_lt_top.ne
  have hκ1 : ∫⁻ s in Ioc 0 1, L (κ * s) ≠ ⊤ := by
    have h2 := setLIntegral_Ioc_mul L hκ 1
    rw [mul_one] at h2
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne'] at h2
    exact hT h2
  refine ne_top_of_le_ne_top hκ1 (setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_)
  refine iSup₂_le fun δ hδ => (sqrtLogIntegrand_le_entropyIntegrand _).trans ?_
  refine le_trans ?_ (le_iSup₂ (f := fun δ (_ : δ ∈ Ioo 0 δ0) => entropyIntegrand
    (l2BracketingNumber P (ENNReal.ofReal (κ * ε * δ)) (MEstimators.critDiffClass m θ0 δ))) δ hδ)
  refine entropyIntegrand_mono (bracketingNumber_antitone_radius ?_)
  rw [show κ * ε * δ = ε * (κ * δ) by ring, ENNReal.ofReal_mul hε.1.le]
  gcongr
  exact hM δ hδ.1 hδ.2

end Comparison

/-! ### Non-vacuity: the Gaussian mean model -/

section GaussMean

open MEstimators

/-- The constant `‖|x| + 3‖_{N(0,1),2} + 1` of the Gaussian mean example. -/
noncomputable def gaussMeanRateConst : ℝ :=
  (eLpNorm (fun x : ℝ => |x| + 3) 2 (gaussianReal 0 1)).toReal + 1

/-- `1 ≤ C` for the constant of the Gaussian mean example. -/
private theorem one_le_gaussMeanRateConst : 1 ≤ gaussMeanRateConst := by
  unfold gaussMeanRateConst
  linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x : ℝ => |x| + 3) 2 (gaussianReal 0 1))]

/-- `‖δ(|x| + 3)‖_{N(0,1),2} ≥ 3δ` for `δ > 0`. -/
private theorem gaussMean_three_mul_le_eLpNorm {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (3 * δ) ≤
      eLpNorm (δ • fun x : ℝ => |x| + 3) 2 (gaussianReal 0 1) := by
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hδ.le, mul_comm, ENNReal.ofReal_mul hδ.le]
  gcongr
  have h1 : eLpNorm (fun _ : ℝ => (3 : ℝ)) 2 (gaussianReal 0 1) ≤
      eLpNorm (fun x : ℝ => |x| + 3) 2 (gaussianReal 0 1) :=
    eLpNorm_mono aestronglyMeasurable_const fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_nonneg (by positivity)]
      linarith [abs_nonneg x]
  refine le_trans (le_of_eq ?_) h1
  rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
    ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (by norm_num)]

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

private theorem gaussMean_normalizedLocalBracketing :
    NormalizedLocalBracketing (gaussianReal 0 1) gaussMeanCrit 0
      (fun δ => δ • fun x : ℝ => |x| + 3) 3 :=
  normalizedLocalBracketing_of_uniformLocalBracketing (κ := 3) (by norm_num)
    (fun δ hδ _ => gaussMean_three_mul_le_eLpNorm hδ)
    (uniformLocalBracketing_of_lipschitz (OrthonormalBasis.singleton (Fin 1) ℝ) gaussMeanCrit 0
      gaussMean_measurable gaussMean_measurable_lipEnvelope (fun x => by positivity)
      gaussMean_memLp_lipEnvelope abs_gaussMeanCrit_sub_le_lipschitz)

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

/-- **Non-vacuity of `exists_changingClassBracketing_localCritClass`**: in the Gaussian mean
model `m_θ(x) = θx − θ²/2` under `N(0, 1)` (`θ₀ = 0`, `Θ = ℝ`), with envelopes
`M_δ = δ(|x| + 3)` (`δ₀ = 3`), `φ(δ) = Cδ` (`α = 1`, `C = gaussMeanRateConst`), `rₙ = √n/C` and
`aₙ = rₙ²`, every hypothesis holds; (3.2.9) comes from the Lipschitz bracketing bound
(`uniformLocalBracketing_of_lipschitz`) and `‖M_δ‖_{P,2} ≥ 3δ`. -/
theorem gaussMean_exists_changingClassBracketing_localCritClass {K : Set ℝ}
    (hK : Bornology.IsBounded K) :
    ∃ N : ℕ, ChangingClassBracketing (gaussianReal 0 1)
      (localCritClass univ
        (fun n : ℕ => if n < N then 0 else (Real.sqrt n / gaussMeanRateConst) ^ 2)
        (fun n : ℕ => Real.sqrt n / gaussMeanRateConst) (fun _ => (0 : ℝ)) gaussMeanCrit K) :=
  exists_changingClassBracketing_localCritClass (gaussianReal 0 1) (Θ := univ) (θ0 := 0)
    univ_mem gaussMean_measurable (δ0 := 3) (by norm_num) (M := fun δ => δ • fun x : ℝ => |x| + 3)
    (fun δ _ _ => gaussMean_measurable_lipEnvelope.const_smul δ)
    (fun δ _ hδ θ hθ x => abs_sub_le_smul_of_lipschitz (fun x => by positivity)
      abs_gaussMeanCrit_sub_le_lipschitz hδ.le θ hθ x)
    (φ := fun δ => gaussMeanRateConst * δ)
    (fun δ hδ _ => mul_pos (one_pos.trans_le one_le_gaussMeanRateConst) hδ)
    (fun δ hδ _ => gaussMean_eLpNorm_envelope_le hδ) gaussMean_antitoneOn_div_rpow
    gaussMean_tendsto_lindeberg gaussMean_disp gaussMean_normalizedLocalBracketing
    gaussMean_tendsto_rate gaussMean_rate_eq (Eventually.of_forall fun _ => rfl) hK

/-- **Non-vacuity of `tendsto_cov_localCritClass_of_variogram`**: in the Gaussian mean model
with `φ(δ) = Cδ`, `rₙ = √n/C`, (3.2.11) holds with `E(G(g) − G(h))² = (g − h)²/C²`, the drift is
`q(h) = −h²/2`, and the covariances of the localized classes converge to `gh/C²`. -/
theorem gaussMean_tendsto_cov_localCritClass (K : Set ℝ) (s t : K) :
    Tendsto (fun n => ∫ z, (localCritClass univ
        (fun n : ℕ => (Real.sqrt n / gaussMeanRateConst) ^ 2)
        (fun n : ℕ => Real.sqrt n / gaussMeanRateConst) (fun _ => (0 : ℝ)) gaussMeanCrit K n s z -
      ∫ z', localCritClass univ (fun n : ℕ => (Real.sqrt n / gaussMeanRateConst) ^ 2)
        (fun n : ℕ => Real.sqrt n / gaussMeanRateConst) (fun _ => (0 : ℝ)) gaussMeanCrit K n s z'
          ∂gaussianReal 0 1) *
      (localCritClass univ (fun n : ℕ => (Real.sqrt n / gaussMeanRateConst) ^ 2)
        (fun n : ℕ => Real.sqrt n / gaussMeanRateConst) (fun _ => (0 : ℝ)) gaussMeanCrit K n t z -
      ∫ z', localCritClass univ (fun n : ℕ => (Real.sqrt n / gaussMeanRateConst) ^ 2)
        (fun n : ℕ => Real.sqrt n / gaussMeanRateConst) (fun _ => (0 : ℝ)) gaussMeanCrit K n t z'
          ∂gaussianReal 0 1) ∂gaussianReal 0 1) atTop
      (𝓝 ((s : ℝ) * t / gaussMeanRateConst ^ 2)) := by
  set C := gaussMeanRateConst with hCdef
  have hC : 0 < C := one_pos.trans_le one_le_gaussMeanRateConst
  have h := tendsto_cov_localCritClass_of_variogram (gaussianReal 0 1) (Θ := univ) (θ0 := 0)
    univ_mem gaussMean_measurable (fun θ _ => gaussMean_integrable θ) (δ0 := 3) (by norm_num)
    (M := fun δ => δ • fun x : ℝ => |x| + 3)
    (fun δ _ hδ θ hθ x => abs_sub_le_smul_of_lipschitz (fun x => by positivity)
      abs_gaussMeanCrit_sub_le_lipschitz hδ.le θ hθ x)
    (fun δ _ _ => gaussMean_memLp_lipEnvelope.const_smul δ) (φ := fun δ => C * δ)
    (fun δ hδ _ => mul_pos hC hδ) (v := fun g h => (g - h) ^ 2 / C ^ 2)
    (fun g h => gaussMean_tendsto_integral_sq_div g h) (r := fun n : ℕ => Real.sqrt n / C)
    gaussMean_tendsto_rate gaussMean_rate_eq (Eventually.of_forall fun _ => rfl)
    (q := fun h => -(h ^ 2 / 2))
    (fun h => tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn =>
      (gaussMean_localCrit_integral_eq hn h).symm)) K s t
  convert h using 2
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

/-- **Non-vacuity of `weakConv_localCrit_argmax_of_normalizedLocalBracketing`** (Theorem 3.2.10,
bracketing form), with every hypothesis discharged: the Gaussian mean model
`m_θ(x) = θx − θ²/2` under `N(0, 1)` with `θ₀ = 0`, `Θ = ℝ`, envelopes `M_δ = δ(|x| + 3)`,
`φ(δ) = Cδ`, `rₙ = √n/C`, `aₙ = rₙ²` (`C = gaussMeanRateConst`), the sample mean `X̄ₙ` as the
(exact) maximizer, the limit process `G(ω, h) = hω/C` on `(ℝ, N(0, 1))` (its restrictions to
compacta are `gaussianLine` laws, tight with marginals `N(0, (sₖsₗ/C²))`, the covariance
`(v(s, 0) + v(t, 0) − v(s, t))/2` for `v(g, h) = (g − h)²/C²`), the drift `q(h) = −h²/2`, and
the maximizer `ĥ(ω) = ω/C` of `hω/C − h²/2`. The `√n/C`-rate comes from
`boundedOuterProb_sqrt_mul_piMean`. The conclusion is `(√n/C) X̄ₙ ⇝ N(0, 1/C²)`. -/
theorem gaussMean_weakConv_localCrit_argmax_of_normalizedLocalBracketing :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => (Real.sqrt n / gaussMeanRateConst) • (piMean n y - 0)) atTop
      ((gaussianReal 0 1).map fun ω : ℝ => ω / gaussMeanRateConst) := by
  set C := gaussMeanRateConst with hCdef
  have hC : 0 < C := one_pos.trans_le one_le_gaussMeanRateConst
  set aK : ∀ K : Set ℝ, LInf K := fun K => linfOfFun fun h : K => (h : ℝ) / C with haKdef
  have haK : ∀ K : Set ℝ, IsCompact K → ∀ h : K, aK K h = (h : ℝ) / C := fun K hK h => by
    obtain ⟨M, hM⟩ := exists_abs_le_of_continuous (continuous_id.div_const C) hK
    exact linfOfFun_apply hM h
  refine weakConv_localCrit_argmax_of_normalizedLocalBracketing (gaussianReal 0 1) (Θ := univ)
    (θ0 := 0) univ_mem gaussMean_measurable (fun θ _ => gaussMean_integrable θ) (δ0 := 3)
    (by norm_num) (M := fun δ => δ • fun x : ℝ => |x| + 3)
    (fun δ _ _ => gaussMean_measurable_lipEnvelope.const_smul δ)
    (fun δ _ hδ θ hθ x => abs_sub_le_smul_of_lipschitz (fun x => by positivity)
      abs_gaussMeanCrit_sub_le_lipschitz hδ.le θ hθ x)
    (φ := fun δ => C * δ) (fun δ hδ _ => mul_pos hC hδ)
    (fun δ hδ _ => gaussMean_eLpNorm_envelope_le hδ) gaussMean_antitoneOn_div_rpow
    gaussMean_tendsto_lindeberg gaussMean_disp (v := fun g h => (g - h) ^ 2 / C ^ 2)
    gaussMean_tendsto_integral_sq_div gaussMean_normalizedLocalBracketing
    (r := fun n : ℕ => Real.sqrt n / C) gaussMean_tendsto_rate gaussMean_rate_eq
    (Eventually.of_forall fun _ => rfl)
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

end EmpiricalProcess
