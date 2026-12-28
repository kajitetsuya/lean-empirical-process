/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyDiscrete
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Uniform entropy under transformation: the Donsker conclusions (§2.10.4)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.4,
Theorem 2.10.22 (p. 290) and Examples 2.10.23–2.10.25 (p. 291). Let `𝓕₁, …, 𝓕ₖ` be classes of
measurable functions with measurable envelopes `Fᵢ` and let `φ : ℝᵏ → ℝ` satisfy the
Hölder–Lipschitz condition (2.10.21),
`|φ∘f(x) − φ∘g(x)|² ≤ ∑ᵢ L²_{α,i}(x) |fᵢ(x) − gᵢ(x)|^{2αᵢ}`
(`IsHolderLipschitzComp`, with `Lᵢ = L²_{α,i}` and `pᵢ = 2αᵢ`). Write `‖L·F‖²_{Q,2} =
∫ ∑ᵢ Lᵢ Fᵢ^{pᵢ} dQ` (the book's `‖L_α · F^α‖²_{Q,2}`).

## Main results

* `youngInv_lpPackingNumber_compClass_le`: the integrand bound behind Theorem 2.10.22, at a single
  finitely discrete `Q`:
  `ψ₂⁻¹(D(2ε‖L·F‖_{Q,2}, φ(𝓕), L₂(Q))) ≤ ∑ᵢ sup_R ψ₂⁻¹(D(ε^{2/pᵢ}‖Fᵢ‖_{R,pᵢ}, 𝓕ᵢ, L_{pᵢ}(R)))`
  when `‖L·F‖_{Q,2} > 0`, the supremum over empirical (equivalently, finitely discrete) `R`.
* `lintegral_discreteEntropy_compClass_le`: **Theorem 2.10.22, the integral inequality**, in the
  library's packing / `ψ₂⁻¹` form, with the suprema over finitely discrete measures as in the book
  and the substitution `ε^{1/αᵢ} ↦ ε` carried out (`setLIntegral_comp_rpow_inv`).
* `isDonskerL2_compClass_of_entropy_rpow`, `isDonskerL2_compClass_of_uniformEntropy`:
  **Theorem 2.10.22, Donsker conclusion**: if the right side is finite (for some `δ > 0`), the
  class `φ(𝓕)` has a measurable envelope `H` with `4 ∑ᵢ Lᵢ Fᵢ^{pᵢ} ≤ H²` and `P H² < ∞`, its
  members are measurable and it is pointwise separable, then it is `P`-Donsker (`IsDonskerL2`).
* `isDonskerL2_compClass_of_uniformEntropy_of_memLp`: the book's formulation, with the envelope
  built from one member `φ∘f₀ ∈ L₂(P)` and `P(L·F)² < ∞` (needs `pᵢ ≤ 2`, i.e. `αᵢ ≤ 1`).
* `isDonskerL2_image2_mul_of_uniformEntropy`: **Example 2.10.25**, products `𝓕 · 𝓖` are Donsker
  under the uniform entropy condition for `𝓕`, `𝓖` and `P F²G² < ∞`.
* `isDonskerL2_pow_of_uniformEntropy`: **Example 2.10.23**, `𝓕ᵏ` (`k ∈ ℕ`, `k ≥ 1`) under the
  uniform entropy condition and `P F^{2k} < ∞`.
* `isDonskerL2_sqrt_of_uniformEntropy_lowerEnvelope`, `isDonskerL2_sqrt_of_l1UniformEntropy`:
  **Example 2.10.24**, `√𝓕` for nonnegative `𝓕`: with a positive lower envelope `F̲` and
  `P F²/F̲ < ∞` (`α = 1`); and with no lower envelope, under the uniform `L₁` entropy condition
  `∫ sup_Q √log N(ε‖F‖_{Q,1}, 𝓕, L₁(Q)) dε/ε^{1/2} < ∞` and `P F < ∞` (`α = 1/2`). The
  intermediate orders `α ∈ (1/2, 1)` (with a positive lower envelope) are
  `isDonskerL2_sqrt_of_uniformEntropy_holder` in `EmpiricalProcess.Donsker.UniformEntropySqrt`.
* Non-vacuity: `lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph` (VC-subgraph
  classes satisfy the entropy hypotheses in every `L_r`, `r ≥ 1`, and for every power of the
  radius), and, for every law on `ℝ` and the rational half-line indicators,
  `isDonskerL2_compClass_id_ratIndicatorIic` (Theorem 2.10.22 in the book's formulation, hence
  also the general forms), `isDonskerL2_image2_mul_ratIndicatorIic` (Example 2.10.25),
  `isDonskerL2_sq_ratIndicatorIic` (Example 2.10.23), `isDonskerL2_sqrt_one_add_ratIndicatorIic`
  and `isDonskerL2_sqrt_ratIndicatorIic` (Example 2.10.24, `α = 1` and `α = 1/2`). The integral
  inequality `lintegral_discreteEntropy_compClass_le` has no hypotheses beyond (2.10.21).

## Deviations and conventions (the library's own)

* Packing numbers `D` and `ψ₂⁻¹(m) = √log(1 + m)` replace covering numbers `N` and `√log m`, as
  throughout the library; the left integrand is `D(2ε‖L·F‖_Q)` (packing at twice the radius is
  at most covering at the radius, p. 147). In this form the zero-envelope cases contribute the
  constant `ψ₂⁻¹(1) = √log 2` (the book's `√log 1 = 0`); the integral inequality therefore takes
  the left supremum over `Q` with `‖L·F‖_{Q,2} > 0`, and the Donsker proof bounds the integrand
  by `ψ₂⁻¹(1) + ∑ᵢ …`.
* The left supremum runs over all finitely discrete `Q` (the book: probability measures), which
  strengthens the inequality; the right suprema are the book's (finitely discrete probability
  measures, `finitelyDiscreteUniformEntropyIntegrand`), equal to the library's suprema over
  empirical measures by `finitelyDiscreteUniformEntropyIntegrand_eq`.
* The substitution keeps the Jacobian factor `αᵢ = pᵢ/2`, which the book drops (`αᵢ ≤ 1`); any
  `pᵢ > 0` is allowed (the book: `αᵢ ∈ (0, 1]`). The weights `Lᵢ` are `[0, ∞)`-valued and
  measurable.
* "Suitably measurable" is pointwise separability (`IsPointwiseSeparable`) and measurable
  members; the envelope `H` of `φ(𝓕)` is an explicit hypothesis in the general form.
* Example 2.10.23 is stated for natural `k ≥ 1`: for real `k ∈ (1, 2)` the book's bound
  `|fᵏ − gᵏ| ≤ |f − g|(2F)^{k−1}` fails (`not_forall_abs_rpow_sub_rpow_le`, `k = 3/2`,
  `f = F = 1`, `g = 81/100`); for nonnegative `f, g ≤ F` the constant `k F^{k−1}` (mean value
  theorem) would serve there (not formalized).

## Not formalized

* Example 2.10.24 for `α ∈ (1/2, 1)` is not in this file: it is
  `isDonskerL2_sqrt_of_uniformEntropy_holder` in `EmpiricalProcess.Donsker.UniformEntropySqrt`
  (the display `|√f − √g| ≤ (2√F̲)^{1−2α} |f − g|^α` is `sq_sqrt_sub_sqrt_le_rpow` there).
* The book's `P`-measurable classes and outer integrals `P*`: "suitably measurable" is pointwise
  separability, and envelopes are measurable.
* The remark in Example 2.10.24 comparing the `L_{2α}` condition with the uniform `L₂` entropy
  integral, and the remark that polynomial classes satisfy the `L₁` condition (only VC-subgraph
  classes are treated).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Preliminaries -/

/-- `ψ₂⁻¹(ab) ≤ ψ₂⁻¹(a) + ψ₂⁻¹(b)`, from `1 + ab ≤ (1 + a)(1 + b)` and subadditivity of the
square root (the step `√log ∏ N ≤ ∑ √log N` in the proof of Theorem 2.10.22). -/
theorem youngInv_psiExp_two_mul_le (a b : ℝ≥0∞) :
    youngInv (psiExp 2) (a * b) ≤ youngInv (psiExp 2) a + youngInv (psiExp 2) b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact le_self_add
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [mul_zero]; exact le_add_self
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  have hab : a * b ≠ ⊤ := ENNReal.mul_ne_top ha hb
  rw [youngInv_psiExp one_le_two hab, youngInv_psiExp one_le_two ha,
    youngInv_psiExp one_le_two hb, ENNReal.toReal_mul]
  have ha0' : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hb0' : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  have hla : 0 ≤ Real.log (1 + a.toReal) := Real.log_nonneg (by linarith)
  have hlb : 0 ≤ Real.log (1 + b.toReal) := Real.log_nonneg (by linarith)
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hla _) (Real.rpow_nonneg hlb _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [← Real.sqrt_eq_rpow]
  have hlog : Real.log (1 + a.toReal * b.toReal) ≤
      Real.log (1 + a.toReal) + Real.log (1 + b.toReal) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  calc Real.sqrt (Real.log (1 + a.toReal * b.toReal))
      ≤ Real.sqrt (Real.log (1 + a.toReal) + Real.log (1 + b.toReal)) := Real.sqrt_le_sqrt hlog
    _ ≤ _ := sqrt_add_le_add_sqrt hla hlb

/-- `ψ₂⁻¹(∏ᵢ aᵢ) ≤ ∑ᵢ ψ₂⁻¹(aᵢ)` over a nonempty finite index set, for `ℕ∞`-valued factors. -/
theorem youngInv_psiExp_two_prod_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℕ∞) :
    youngInv (psiExp 2) ((∏ i ∈ s, a i : ℕ∞) : ℝ≥0∞) ≤
      ∑ i ∈ s, youngInv (psiExp 2) (a i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ENat.toENNReal_mul]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · refine (youngInv_psiExp_two_mul_le _ _).trans ?_
      gcongr
      exact ih hne

/-- `ψ₂⁻¹(1)` is finite. -/
theorem youngInv_psiExp_two_one_ne_top : youngInv (psiExp 2) 1 ≠ ⊤ := by
  rw [youngInv_psiExp one_le_two ENNReal.one_ne_top]
  exact ENNReal.ofReal_ne_top

/-- A class dominated by an envelope with `‖F‖_{R,r} = 0` (any `r ≠ 0`) has packing number at
most `1` at every radius: its members vanish `R`-almost everywhere. No measurability is
needed. -/
theorem lpPackingNumber_le_one_of_ae_envelope_eq_zero {r : ℝ≥0∞} (hr : r ≠ 0)
    {R : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hF0 : eLpNorm F r R = 0)
    (ρ : ℝ≥0∞) : lpPackingNumber r R ρ 𝓕 ≤ 1 := by
  have hFae : F =ᵐ[R] 0 := (eLpNorm_eq_zero_iff hr).1 hF0
  have hae : ∀ f ∈ 𝓕, f =ᵐ[R] 0 := fun f hf => hFae.mono fun x hx => by
    have := hF f hf x
    rw [hx, Pi.zero_apply] at this
    exact abs_nonpos_iff.1 this
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  refine encard_le_one_iff.2 fun f g hf hg => by_contra fun hne => ?_
  have h : ρ < eLpNorm (f - g) r R := hsep hf hg hne
  have h0 : eLpNorm (f - g) r R = 0 := by
    have : f - g =ᵐ[R] 0 := ((hae f (hS hf)).sub (hae g (hS hg))).trans (by simp)
    rw [eLpNorm_congr_ae this, eLpNorm_zero]
  rw [h0] at h
  exact absurd h (not_lt.2 bot_le)

/-- `‖f‖^p_{L·Q, p} = ∫ L |f|^p dQ` for `p > 0`. -/
theorem eLpNorm_withDensity_rpow_eq {p : ℝ} (hp : 0 < p) {L : 𝒳 → ℝ≥0∞} (hL : Measurable L)
    {f : 𝒳 → ℝ} (hf : Measurable f) (Q : Measure 𝒳) :
    eLpNorm f (ENNReal.ofReal p) (Q.withDensity L) ^ p = ∫⁻ x, L x * ‖f x‖ₑ ^ p ∂Q := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ← ENNReal.rpow_mul, ENNReal.toReal_ofReal hp.le, one_div, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]
  exact lintegral_withDensity_eq_lintegral_mul _ hL (hf.eNorm.pow_const _)

/-- The integrand `lpUniformEntropyIntegrand` is nonincreasing. -/
theorem antitone_lpUniformEntropyIntegrand (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) :
    Antitone (lpUniformEntropyIntegrand r 𝓕 F) := fun u v huv =>
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
    youngInv_mono _ (ENat.toENNReal_le.2 (lpPackingNumber_anti (by
      gcongr)))

/-- `u ↦ lpUniformEntropyIntegrand r 𝓕 F (u ^ a)` is measurable. -/
theorem measurable_lpUniformEntropyIntegrand_rpow (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ)
    (a : ℝ) : Measurable fun u : ℝ => lpUniformEntropyIntegrand r 𝓕 F (u ^ a) :=
  (antitone_lpUniformEntropyIntegrand r 𝓕 F).measurable.comp (measurable_id.pow_const a)

/-- **The substitution `ε^{1/α} ↦ ε`** of the proof of Theorem 2.10.22 (p. 290): for `α > 0`,
`δ ≥ 0` and any `G : ℝ → [0, ∞]`,
`∫₀^δ G(u^{1/α}) du = ∫₀^{δ^{1/α}} α ε^{α−1} G(ε) dε`. -/
theorem setLIntegral_comp_rpow_inv {α : ℝ} (hα : 0 < α) {δ : ℝ} (hδ : 0 ≤ δ)
    (G : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioc (0 : ℝ) δ, G (u ^ (1 / α)) =
      ∫⁻ ε in Ioc (0 : ℝ) (δ ^ (1 / α)), ENNReal.ofReal (α * ε ^ (α - 1)) * G ε := by
  set b := δ ^ (1 / α)
  have hinv : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / α)) ^ α = x := fun x hx => by
    rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hinv' : ∀ x : ℝ, 0 ≤ x → (x ^ α) ^ (1 / α) = x := fun x hx => by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hα.ne', Real.rpow_one]
  have himage : (fun ε : ℝ => ε ^ α) '' Ioc 0 b = Ioc 0 δ := by
    ext u
    constructor
    · rintro ⟨ε, ⟨hε0, hεb⟩, rfl⟩
      exact ⟨Real.rpow_pos_of_pos hε0 α,
        (Real.rpow_le_rpow hε0.le hεb hα.le).trans (hinv δ hδ).le⟩
    · rintro ⟨hu0, huδ⟩
      exact ⟨u ^ (1 / α), ⟨Real.rpow_pos_of_pos hu0 _,
        Real.rpow_le_rpow hu0.le huδ (by positivity)⟩, hinv u hu0.le⟩
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
    (f' := fun ε => α * ε ^ (α - 1))
    (fun ε hε => (Real.hasDerivAt_rpow_const (Or.inl hε.1.ne')).hasDerivWithinAt)
    (fun x hx y hy hxy => by
      rw [← hinv' x hx.1.le, ← hinv' y hy.1.le]
      exact congrArg (· ^ (1 / α)) hxy)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun ε hε => ?_
  have hε0 := hε.1
  rw [abs_of_nonneg (by positivity), hinv' ε hε0.le]

/-! ### Theorem 2.10.22 -/

section Transfer

variable {ι : Type*} [Fintype ι]

/-- **The Hölder–Lipschitz condition (2.10.21)** (p. 289) on `𝓕₁ × ⋯ × 𝓕ₖ`, in the form
`|φ∘f(x) − φ∘g(x)|² ≤ ∑ᵢ Lᵢ(x) |fᵢ(x) − gᵢ(x)|^{pᵢ}` for all `f, g` with `fᵢ, gᵢ ∈ 𝓕ᵢ` and all
`x`; the book's `L²_{α,i}` is `Lᵢ` and its `2αᵢ` is `pᵢ`. -/
def IsHolderLipschitzComp (φ : (ι → ℝ) → ℝ) (𝓕 : ι → Set (𝒳 → ℝ)) (L : ι → 𝒳 → ℝ≥0)
    (p : ι → ℝ) : Prop :=
  ∀ f g : ι → 𝒳 → ℝ, (∀ i, f i ∈ 𝓕 i) → (∀ i, g i ∈ 𝓕 i) → ∀ x,
    ‖φ (fun i => f i x) - φ (fun i => g i x)‖ₑ ^ (2 : ℝ) ≤
      ∑ i, (L i x : ℝ≥0∞) * ‖f i x - g i x‖ₑ ^ p i

variable {𝓕 : ι → Set (𝒳 → ℝ)} {F : ι → 𝒳 → ℝ} {φ : (ι → ℝ) → ℝ} {L : ι → 𝒳 → ℝ≥0}
  {p : ι → ℝ}

/-- The product bound of the proof of Theorem 2.10.22 (p. 290) with `Rᵢ = Lᵢ · Q`
(`lpPackingNumber_compClass_le_envelope`, for `[0, ∞)`-valued weights). -/
theorem lpPackingNumber_compClass_le_prod (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f)
    (hFm : ∀ i, Measurable (F i)) (hL : ∀ i, Measurable (L i)) (hp : ∀ i, 0 < p i)
    (hLip : IsHolderLipschitzComp φ 𝓕 L p) (hm : ∀ h ∈ compClass φ 𝓕, Measurable h)
    (Q : Measure 𝒳) (u : ℝ) :
    lpPackingNumber 2 Q (2 * (ENNReal.ofReal u *
        (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ))) (compClass φ 𝓕) ≤
      ∏ i, lpPackingNumber (ENNReal.ofReal (p i)) (Q.withDensity fun x => (L i x : ℝ≥0∞))
        (ENNReal.ofReal u ^ (2 / p i) * eLpNorm (F i) (ENNReal.ofReal (p i))
          (Q.withDensity fun x => (L i x : ℝ≥0∞))) (𝓕 i) :=
  lpPackingNumber_compClass_le_envelope Q h𝓕 (L := fun i x => (L i x : ℝ≥0∞))
    (fun i => (hL i).coe_nnreal_ennreal) hp hLip (fun h hh => (hm h hh).aestronglyMeasurable)
    hFm _

/-- If `‖L·F‖_{Q,2} > 0`, some `‖Fᵢ‖_{Rᵢ,pᵢ}` with `Rᵢ = Lᵢ · Q` is positive. -/
theorem exists_eLpNorm_withDensity_ne_zero (hFm : ∀ i, Measurable (F i))
    (hL : ∀ i, Measurable (L i)) (hp : ∀ i, 0 < p i) {Q : Measure 𝒳}
    (h0 : (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ≠ 0) :
    ∃ i, eLpNorm (F i) (ENNReal.ofReal (p i)) (Q.withDensity fun x => (L i x : ℝ≥0∞)) ≠ 0 := by
  by_contra h
  push Not at h
  apply h0
  rw [lintegral_finsetSum' _ (f := fun i x => (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i) fun i _ =>
    ((hL i).coe_nnreal_ennreal.mul ((hFm i).eNorm.pow_const _)).aemeasurable]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← eLpNorm_withDensity_rpow_eq (hp i) (hL i).coe_nnreal_ennreal (hFm i) Q, h i,
    ENNReal.zero_rpow_of_pos (hp i)]

/-- **The integrand bound of Theorem 2.10.22** (p. 290) at a finitely discrete `Q` with some
`‖Fᵢ‖_{Lᵢ·Q, pᵢ} > 0` (in particular when `‖L·F‖_{Q,2} > 0`):
`ψ₂⁻¹(D(2u ‖L·F‖_{Q,2}, φ(𝓕), L₂(Q))) ≤ ∑ᵢ sup_R ψ₂⁻¹(D(u^{2/pᵢ} ‖Fᵢ‖_{R,pᵢ}, 𝓕ᵢ, L_{pᵢ}(R)))`,
the supremum over empirical `R` (`lpUniformEntropyIntegrand`). The measures `Lᵢ · Q` are
finitely discrete, and finitely discrete measures are reduced to empirical measures exactly
(`youngInv_lpPackingNumber_le_lpUniformEntropyIntegrand`). -/
theorem youngInv_lpPackingNumber_compClass_le (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f)
    (hFm : ∀ i, Measurable (F i)) (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ x, |f x| ≤ F i x)
    (hL : ∀ i, Measurable (L i)) (hp : ∀ i, 0 < p i) (hLip : IsHolderLipschitzComp φ 𝓕 L p)
    (hm : ∀ h ∈ compClass φ 𝓕, Measurable h) {Q : Measure 𝒳} (hQ : IsFinitelyDiscrete Q)
    {u : ℝ} (hu : 0 ≤ u)
    (hQ0 : ∃ i, eLpNorm (F i) (ENNReal.ofReal (p i))
      (Q.withDensity fun x => (L i x : ℝ≥0∞)) ≠ 0) :
    youngInv (psiExp 2) (lpPackingNumber 2 Q (2 * (ENNReal.ofReal u *
        (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ))) (compClass φ 𝓕)) ≤
      ∑ i, lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) (u ^ (2 / p i)) := by
  classical
  set R : ι → Measure 𝒳 := fun i => Q.withDensity fun x => (L i x : ℝ≥0∞) with hR
  set D : ι → ℕ∞ := fun i => lpPackingNumber (ENNReal.ofReal (p i)) (R i)
    (ENNReal.ofReal u ^ (2 / p i) * eLpNorm (F i) (ENNReal.ofReal (p i)) (R i)) (𝓕 i) with hD
  set s := Finset.univ.filter fun i => eLpNorm (F i) (ENNReal.ofReal (p i)) (R i) ≠ 0 with hs
  have hsne : s.Nonempty := by
    obtain ⟨i, hi⟩ := hQ0
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hprod := lpPackingNumber_compClass_le_prod h𝓕 hFm hL hp hLip hm Q u
  have hle : ∏ i, D i ≤ ∏ i ∈ s, D i := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i => eLpNorm (F i) (ENNReal.ofReal (p i)) (R i) ≠ 0)]
    refine mul_le_of_le_one_right' (Finset.prod_le_one fun i hi => ?_)
    have hi' : eLpNorm (F i) (ENNReal.ofReal (p i)) (R i) = 0 := by
      simpa using (Finset.mem_filter.1 hi).2
    exact lpPackingNumber_le_one_of_ae_envelope_eq_zero (by simpa using hp i) (hF i) hi' _
  calc youngInv (psiExp 2) (lpPackingNumber 2 Q (2 * (ENNReal.ofReal u *
          (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ))) (compClass φ 𝓕))
      ≤ youngInv (psiExp 2) ((∏ i ∈ s, D i : ℕ∞) : ℝ≥0∞) :=
        youngInv_mono _ (ENat.toENNReal_le.2 (hprod.trans hle))
    _ ≤ ∑ i ∈ s, youngInv (psiExp 2) (D i : ℝ≥0∞) := youngInv_psiExp_two_prod_le s hsne D
    _ ≤ ∑ i ∈ s, lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i)
          (u ^ (2 / p i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hRi : IsFinitelyDiscrete (R i) :=
          hQ.withDensity (hL i).coe_nnreal_ennreal fun _ => ENNReal.coe_ne_top
        have := youngInv_lpPackingNumber_le_lpUniformEntropyIntegrand hRi
          (Finset.mem_filter.1 hi).2 (𝓕 i) (u ^ (2 / p i))
        rwa [← ENNReal.ofReal_rpow_of_nonneg hu (by have := hp i; positivity)] at this
    _ ≤ ∑ i, lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) (u ^ (2 / p i)) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ s)

/-- The degenerate case: if every `‖Fᵢ‖_{Lᵢ·Q, pᵢ}` vanishes, `φ(𝓕)` has packing number at
most `1` in `L₂(Q)`. -/
theorem lpPackingNumber_compClass_le_one (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f)
    (hFm : ∀ i, Measurable (F i)) (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ x, |f x| ≤ F i x)
    (hL : ∀ i, Measurable (L i)) (hp : ∀ i, 0 < p i) (hLip : IsHolderLipschitzComp φ 𝓕 L p)
    (hm : ∀ h ∈ compClass φ 𝓕, Measurable h) (Q : Measure 𝒳) (u : ℝ)
    (hQ0 : ∀ i, eLpNorm (F i) (ENNReal.ofReal (p i))
      (Q.withDensity fun x => (L i x : ℝ≥0∞)) = 0) :
    lpPackingNumber 2 Q (2 * (ENNReal.ofReal u *
        (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ))) (compClass φ 𝓕) ≤ 1 :=
  (lpPackingNumber_compClass_le_prod h𝓕 hFm hL hp hLip hm Q u).trans
    (Finset.prod_le_one fun i _ =>
      lpPackingNumber_le_one_of_ae_envelope_eq_zero (by simpa using hp i) (hF i) (hQ0 i) _)

/-- The integrand bound of Theorem 2.10.22 at every finitely discrete `Q`, including the
degenerate case: `ψ₂⁻¹(D(2u ‖L·F‖_{Q,2}, φ(𝓕), L₂(Q))) ≤ ψ₂⁻¹(1) ⊔ ∑ᵢ (…)`. -/
theorem youngInv_lpPackingNumber_compClass_le_sup (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f)
    (hFm : ∀ i, Measurable (F i)) (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ x, |f x| ≤ F i x)
    (hL : ∀ i, Measurable (L i)) (hp : ∀ i, 0 < p i) (hLip : IsHolderLipschitzComp φ 𝓕 L p)
    (hm : ∀ h ∈ compClass φ 𝓕, Measurable h) {Q : Measure 𝒳} (hQ : IsFinitelyDiscrete Q)
    {u : ℝ} (hu : 0 ≤ u) :
    youngInv (psiExp 2) (lpPackingNumber 2 Q (2 * (ENNReal.ofReal u *
        (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ))) (compClass φ 𝓕)) ≤
      youngInv (psiExp 2) 1 ⊔
        ∑ i, lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) (u ^ (2 / p i)) := by
  by_cases h : ∃ i, eLpNorm (F i) (ENNReal.ofReal (p i))
      (Q.withDensity fun x => (L i x : ℝ≥0∞)) ≠ 0
  · exact le_sup_of_le_right (youngInv_lpPackingNumber_compClass_le h𝓕 hFm hF hL hp hLip hm hQ
      hu h)
  · push Not at h
    refine le_sup_of_le_left (youngInv_mono _ ?_)
    exact (ENat.toENNReal_le.2 (lpPackingNumber_compClass_le_one h𝓕 hFm hF hL hp hLip hm Q u
      h)).trans_eq ENat.toENNReal_one

/-- **Theorem 2.10.22** (p. 290), the integral inequality, in the library's packing / `ψ₂⁻¹`
form: for `δ ≥ 0`,
`∫₀^δ sup_Q ψ₂⁻¹(D(2u ‖L·F‖_{Q,2}, φ(𝓕), L₂(Q))) du ≤
  ∑ᵢ ∫₀^{δ^{1/αᵢ}} αᵢ ε^{αᵢ−1} sup_Q ψ₂⁻¹(D(ε ‖Fᵢ‖_{Q,2αᵢ}, 𝓕ᵢ, L_{2αᵢ}(Q))) dε`,
with `αᵢ = pᵢ/2`, the left supremum over finitely discrete measures `Q` with `‖L·F‖_{Q,2} > 0`
and the right suprema over finitely discrete probability measures
(`finitelyDiscreteUniformEntropyIntegrand`). The book writes `dε/ε^{1−αᵢ}` without the factor
`αᵢ ≤ 1`, and covering numbers `N(ε‖L·F‖_Q)` on the left (see the module docstring). -/
theorem lintegral_discreteEntropy_compClass_le (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f)
    (hFm : ∀ i, Measurable (F i)) (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ x, |f x| ≤ F i x)
    (hL : ∀ i, Measurable (L i)) (hp : ∀ i, 0 < p i) (hLip : IsHolderLipschitzComp φ 𝓕 L p)
    (hm : ∀ h ∈ compClass φ 𝓕, Measurable h) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫⁻ u in Ioc (0 : ℝ) δ, ⨆ (Q : Measure 𝒳) (_ : IsFinitelyDiscrete Q)
        (_ : (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ≠ 0),
        youngInv (psiExp 2) (lpPackingNumber 2 Q (2 * (ENNReal.ofReal u *
          (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ))) (compClass φ 𝓕)) ≤
      ∑ i, ∫⁻ ε in Ioc (0 : ℝ) (δ ^ (2 / p i)), ENNReal.ofReal (p i / 2 * ε ^ (p i / 2 - 1)) *
        finitelyDiscreteUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) ε := by
  calc _ ≤ ∫⁻ u in Ioc (0 : ℝ) δ,
        ∑ i, lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) (u ^ (2 / p i)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu =>
          iSup_le fun Q => iSup_le fun hQ => iSup_le fun h0 => ?_
        exact youngInv_lpPackingNumber_compClass_le h𝓕 hFm hF hL hp hLip hm hQ hu.1.le
          (exists_eLpNorm_withDensity_ne_zero hFm hL hp h0)
    _ = ∑ i, ∫⁻ u in Ioc (0 : ℝ) δ,
        lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) (u ^ (2 / p i)) :=
        lintegral_finsetSum' _ fun i _ =>
          (measurable_lpUniformEntropyIntegrand_rpow _ _ _ _).aemeasurable
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hα : 0 < p i / 2 := by have := hp i; positivity
        have h12 : 1 / (p i / 2) = 2 / p i := one_div_div (p i) 2
        have := setLIntegral_comp_rpow_inv hα hδ
          (lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i))
        rw [h12] at this
        rw [this]
        simp only [finitelyDiscreteUniformEntropyIntegrand_eq]

/-- **Theorem 2.10.22, Donsker conclusion** (p. 290), with the entropy condition before the
substitution `ε^{1/αᵢ} ↦ ε`: if for some `δ₀ > 0` and every `i`,
`∫₀^{δ₀} sup_Q ψ₂⁻¹(D(u^{2/pᵢ} ‖Fᵢ‖_{Q,pᵢ}, 𝓕ᵢ, L_{pᵢ}(Q))) du < ∞`, and `φ(𝓕)` has measurable
members, a measurable envelope `H` with `4 ∑ᵢ Lᵢ |Fᵢ|^{pᵢ} ≤ H²` (`H ≥ 2 L·F`) and
`P H² < ∞`, and is pointwise separable, then `φ(𝓕)` is `P`-Donsker. The suprema run over
empirical measures, equivalently over finitely discrete measures
(`finitelyDiscreteUniformEntropyIntegrand_eq`). -/
theorem isDonskerL2_compClass_of_entropy_rpow {P : Measure 𝒳} [IsProbabilityMeasure P]
    (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) (hFm : ∀ i, Measurable (F i))
    (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ x, |f x| ≤ F i x) (hL : ∀ i, Measurable (L i))
    (hp : ∀ i, 0 < p i) (hLip : IsHolderLipschitzComp φ 𝓕 L p)
    (hm : ∀ h ∈ compClass φ 𝓕, Measurable h) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hH : ∀ h ∈ compClass φ 𝓕, ∀ x, |h x| ≤ H x)
    (hHL : ∀ x, 4 * ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ≤ ‖H x‖ₑ ^ (2 : ℝ))
    (hH2 : MemLp H 2 P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hent : ∀ i, ∫⁻ u in Ioc (0 : ℝ) δ₀,
      lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) (u ^ (2 / p i)) ≠ ⊤)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P (compClass φ 𝓕) 𝓖) :
    IsDonskerL2 P (compClass φ 𝓕) := by
  have h4 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by rw [ENNReal.rpow_two]; norm_num, ← ENNReal.rpow_mul]
    norm_num
  have hrad : ∀ (Q : Measure 𝒳) (u : ℝ), 2 * (ENNReal.ofReal u *
      (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal u * eLpNorm H 2 Q := by
    intro Q u
    have hHQ : eLpNorm H 2 Q = (∫⁻ x, ‖H x‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hHm.aestronglyMeasurable]
      simp
    have hI : 4 * ∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q ≤
        ∫⁻ x, ‖H x‖ₑ ^ (2 : ℝ) ∂Q := by
      rw [← lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)]
      exact lintegral_mono hHL
    calc 2 * (ENNReal.ofReal u *
          (∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ))
        = ENNReal.ofReal u *
          (4 * ∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h4]
          ring
      _ ≤ ENNReal.ofReal u * eLpNorm H 2 Q := by
          rw [hHQ]
          gcongr
  have hpt : ∀ u ∈ Ioc (0 : ℝ) δ₀, uniformEntropyIntegrand (compClass φ 𝓕) H u ≤
      youngInv (psiExp 2) 1 +
        ∑ i, lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) (u ^ (2 / p i)) := by
    intro u hu
    refine iSup_le fun n => iSup_le fun y => iSup_le fun _ => ?_
    rw [coe_toNNReal_mul_toReal_eq (eLpNorm_empiricalMeasure_ne_top y hHm)]
    refine (youngInv_mono _ (ENat.toENNReal_le.2 (lpPackingNumber_anti (hrad _ u)))).trans ?_
    exact (youngInv_lpPackingNumber_compClass_le_sup h𝓕 hFm hF hL hp hLip hm
      (isFinitelyDiscrete_empiricalMeasure y) hu.1.le).trans (sup_le le_self_add le_add_self)
  have hint : ∫⁻ u in Ioc (0 : ℝ) δ₀, uniformEntropyIntegrand (compClass φ 𝓕) H u ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hpt)
    rw [lintegral_add_left measurable_const, lintegral_finsetSum' _ fun i _ =>
      (measurable_lpUniformEntropyIntegrand_rpow _ _ _ _).aemeasurable, setLIntegral_const]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top youngInv_psiExp_two_one_ne_top
      (by simp [Real.volume_Ioc]), ENNReal.sum_ne_top.2 fun i _ => hent i⟩
  exact isDonskerL2_of_uniformEntropy hm hHm hH hH2
    (tendsto_uniformEntropyIntegral_of_integrand hδ₀ hint) hsep

/-- **Theorem 2.10.22, Donsker conclusion** (p. 290), with the book's entropy condition: if for
some `δ₀ > 0` and every `i` the right side of the theorem is finite,
`∫₀^{δ₀} sup_Q ψ₂⁻¹(D(ε ‖Fᵢ‖_{Q,2αᵢ}, 𝓕ᵢ, L_{2αᵢ}(Q))) dε/ε^{1−αᵢ} < ∞` (`αᵢ = pᵢ/2`, the
supremum over finitely discrete probability measures), and `φ(𝓕)` has measurable members, a
measurable envelope `H ≥ 2 L·F` (`4 ∑ᵢ Lᵢ |Fᵢ|^{pᵢ} ≤ H²`) with `P H² < ∞`, and is pointwise
separable, then `φ(𝓕)` is `P`-Donsker. The book's hypotheses "`P*(L·F)² < ∞`, members square
integrable" give such `H` when `αᵢ ≤ 1`: `isDonskerL2_compClass_of_uniformEntropy_of_memLp`. -/
theorem isDonskerL2_compClass_of_uniformEntropy {P : Measure 𝒳} [IsProbabilityMeasure P]
    (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) (hFm : ∀ i, Measurable (F i))
    (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ x, |f x| ≤ F i x) (hL : ∀ i, Measurable (L i))
    (hp : ∀ i, 0 < p i) (hLip : IsHolderLipschitzComp φ 𝓕 L p)
    (hm : ∀ h ∈ compClass φ 𝓕, Measurable h) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hH : ∀ h ∈ compClass φ 𝓕, ∀ x, |h x| ≤ H x)
    (hHL : ∀ x, 4 * ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ≤ ‖H x‖ₑ ^ (2 : ℝ))
    (hH2 : MemLp H 2 P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hent : ∀ i, ∫⁻ ε in Ioc (0 : ℝ) δ₀, ENNReal.ofReal (ε ^ (p i / 2 - 1)) *
      finitelyDiscreteUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) ε ≠ ⊤)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P (compClass φ 𝓕) 𝓖) :
    IsDonskerL2 P (compClass φ 𝓕) := by
  have hev : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (2 / p i) ≤ δ₀ := by
    intro i
    have hq : 0 < 2 / p i := by have := hp i; positivity
    have hc : Tendsto (fun t : ℝ => t ^ (2 / p i)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (2 / p i) (Or.inr hq.le)).tendsto
      simpa [Real.zero_rpow hq.ne'] using this
    exact (hc.eventually (Iic_mem_nhds hδ₀)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ', hδ'i, hδ'0⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  refine isDonskerL2_compClass_of_entropy_rpow h𝓕 hFm hF hL hp hLip hm hHm hH hHL hH2 hδ'0
    (fun i => ?_) hsep
  have hα : 0 < p i / 2 := by have := hp i; positivity
  have h12 : 1 / (p i / 2) = 2 / p i := one_div_div (p i) 2
  have := setLIntegral_comp_rpow_inv hα (le_of_lt hδ'0)
    (lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i))
  rw [h12] at this
  rw [this]
  have hfin : ∫⁻ ε in Ioc (0 : ℝ) δ₀, ENNReal.ofReal (p i / 2 * ε ^ (p i / 2 - 1)) *
      lpUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) ε ≠ ⊤ := by
    simp_rw [ENNReal.ofReal_mul hα.le, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    simpa only [finitelyDiscreteUniformEntropyIntegrand_eq] using hent i
  exact ne_top_of_le_ne_top hfin (lintegral_mono_set (Ioc_subset_Ioc_right (hδ'i i)))

end Transfer

/-! ### A single class: `φ(𝓕) = {φ ∘ f : f ∈ 𝓕}` -/

omit [MeasurableSpace 𝒳] in
/-- For one class (`k = 1`, index type `Unit`), the class `φ ∘ 𝓕` of p. 280 is the image
`{x ↦ φ(f(x)) : f ∈ 𝓕}`. -/
theorem compClass_unit (φ : ℝ → ℝ) (𝓕 : Set (𝒳 → ℝ)) :
    compClass (ι := Unit) (fun v => φ (v ())) (fun _ => 𝓕) = (fun f x => φ (f x)) '' 𝓕 := by
  ext h
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f (), hf () (mem_univ _), rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun _ => f, fun _ _ => hf, rfl⟩

/-- **Theorem 2.10.22 for one class** (`k = 1`, p. 290), Donsker conclusion: if
`|φ(f(x)) − φ(g(x))|² ≤ L(x) |f(x) − g(x)|^p` on `𝓕` (the book's `L²_α` and `p = 2α`), the class
`𝓕` with envelope `F` satisfies
`∫₀^{δ₀} sup_Q ψ₂⁻¹(D(ε ‖F‖_{Q,p}, 𝓕, L_p(Q))) dε/ε^{1−p/2} < ∞` (supremum over finitely discrete
probability measures), and `φ ∘ 𝓕` has measurable members, a measurable envelope `H` with
`4 L |F|^p ≤ H²`, `P H² < ∞`, and is pointwise separable, then `φ ∘ 𝓕` is `P`-Donsker. -/
theorem isDonskerL2_image_comp_of_uniformEntropy {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {φ : ℝ → ℝ} {L : 𝒳 → ℝ≥0} (hL : Measurable L) {p : ℝ}
    (hp : 0 < p)
    (hLip : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∀ x,
      ‖φ (f x) - φ (g x)‖ₑ ^ (2 : ℝ) ≤ (L x : ℝ≥0∞) * ‖f x - g x‖ₑ ^ p)
    (hm : ∀ f ∈ 𝓕, Measurable fun x => φ (f x)) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hH : ∀ f ∈ 𝓕, ∀ x, |φ (f x)| ≤ H x)
    (hHL : ∀ x, 4 * ((L x : ℝ≥0∞) * ‖F x‖ₑ ^ p) ≤ ‖H x‖ₑ ^ (2 : ℝ)) (hH2 : MemLp H 2 P)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hent : ∫⁻ ε in Ioc (0 : ℝ) δ₀, ENNReal.ofReal (ε ^ (p / 2 - 1)) *
      finitelyDiscreteUniformEntropyIntegrand (ENNReal.ofReal p) 𝓕 F ε ≠ ⊤)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P ((fun f x => φ (f x)) '' 𝓕) 𝓖) :
    IsDonskerL2 P ((fun f x => φ (f x)) '' 𝓕) := by
  rw [← compClass_unit] at hsep ⊢
  refine isDonskerL2_compClass_of_uniformEntropy (ι := Unit) (𝓕 := fun _ => 𝓕)
    (F := fun _ => F) (L := fun _ => L) (p := fun _ => p) (fun _ => h𝓕) (fun _ => hFm)
    (fun _ => hF) (fun _ => hL) (fun _ => hp) ?_ ?_ hHm ?_ ?_ hH2 hδ₀ (fun _ => hent) hsep
  · intro f g hf hg x
    simpa using hLip (f ()) (hf ()) (g ()) (hg ()) x
  · rintro _ ⟨f, hf, rfl⟩
    exact hm (f ()) (hf () (mem_univ _))
  · rintro _ ⟨f, hf, rfl⟩ x
    exact hH (f ()) (hf () (mem_univ _)) x
  · intro x
    simpa using hHL x

/-- For `p = 2` the book's weighted entropy condition is the uniform entropy condition (2.5.1)
in the library's form: the weight `ε^{p/2−1}` is `1`, and the supremum over finitely discrete
measures is the supremum over empirical measures. -/
theorem lintegral_weighted_finitelyDiscreteUniformEntropyIntegrand_two {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hFm : Measurable F) (δ : ℝ) :
    ∫⁻ ε in Ioc (0 : ℝ) δ, ENNReal.ofReal (ε ^ ((2 : ℝ) / 2 - 1)) *
        finitelyDiscreteUniformEntropyIntegrand (ENNReal.ofReal 2) 𝓕 F ε =
      ∫⁻ u in Ioc (0 : ℝ) δ, uniformEntropyIntegrand 𝓕 F u := by
  refine lintegral_congr fun ε => ?_
  rw [finitelyDiscreteUniformEntropyIntegrand_eq,
    uniformEntropyIntegrand_eq_lpUniformEntropyIntegrand _ hFm, ENNReal.ofReal_ofNat]
  norm_num

/-! ### Example 2.10.25: products -/

omit [MeasurableSpace 𝒳] in
/-- The class `φ ∘ (𝓕, 𝓖)` for `φ(u, v) = uv` is `𝓕 · 𝓖 = {fg : f ∈ 𝓕, g ∈ 𝓖}`. -/
theorem compClass_mul (𝓕 𝓖 : Set (𝒳 → ℝ)) :
    compClass (fun v : Fin 2 → ℝ => v 0 * v 1) ![𝓕, 𝓖] = image2 (· * ·) 𝓕 𝓖 := by
  ext h
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, by simpa using hf 0 (mem_univ _), f 1, by simpa using hf 1 (mem_univ _), rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], fun i _ => ?_, ?_⟩
    · fin_cases i <;> simpa
    · funext x
      simp

/-- **Example 2.10.25** (p. 291): if `𝓕` and `𝓖` satisfy the uniform entropy condition (in the
library's form: `∫₀^{δ₀} sup_Q ψ₂⁻¹(D(u‖F‖_{Q,2}, 𝓕, L₂(Q))) du < ∞`, supremum over empirical,
equivalently finitely discrete, `Q`) with measurable envelopes `F`, `G`, `P F²G² < ∞`, and
`𝓕 · 𝓖` is pointwise separable, then `𝓕 · 𝓖` is `P`-Donsker. As recorded in
`EmpiricalProcess.Donsker.GlivenkoCantelliUniformEntropy`, the book's weights `L = (G, F)` do not
satisfy (2.10.21); the proof uses `L = (√2 G, √2 F)` (`enorm_mul_sub_mul_rpow_two_le`), and the
envelope `4|FG|` of `𝓕 · 𝓖`. -/
theorem isDonskerL2_image2_mul_of_uniformEntropy {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓕 : ∀ f ∈ 𝓕, Measurable f) (h𝓖 : ∀ g ∈ 𝓖, Measurable g)
    {F G : 𝒳 → ℝ} (hFm : Measurable F) (hGm : Measurable G) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hG : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ G x) (hFG : MemLp (fun x => F x * G x) 2 P) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hent𝓕 : ∫⁻ u in Ioc (0 : ℝ) δ₀, uniformEntropyIntegrand 𝓕 F u ≠ ⊤)
    (hent𝓖 : ∫⁻ u in Ioc (0 : ℝ) δ₀, uniformEntropyIntegrand 𝓖 G u ≠ ⊤)
    {𝓗 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P (image2 (· * ·) 𝓕 𝓖) 𝓗) :
    IsDonskerL2 P (image2 (· * ·) 𝓕 𝓖) := by
  rw [← compClass_mul] at hsep ⊢
  set L : Fin 2 → 𝒳 → ℝ≥0 := ![fun x => (2 * G x ^ 2).toNNReal, fun x => (2 * F x ^ 2).toNNReal]
  have hLm : ∀ i, Measurable (L i) := by
    intro i
    fin_cases i
    · exact (measurable_const.mul (hGm.pow_const 2)).real_toNNReal
    · exact (measurable_const.mul (hFm.pow_const 2)).real_toNNReal
  refine isDonskerL2_compClass_of_uniformEntropy (𝓕 := ![𝓕, 𝓖]) (F := ![F, G]) (L := L)
    (p := fun _ => 2) (H := fun x => 4 * |F x * G x|) ?_ ?_ ?_ hLm (fun _ => two_pos) ?_ ?_
    ?_ ?_ ?_ ?_ hδ₀ ?_ hsep
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa
  · intro f g hf hg x
    have h0 := hf 0
    have h1 := hf 1
    have h0' := hg 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h0'
    simp only [Fin.sum_univ_two, L, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact enorm_mul_sub_mul_rpow_two_le (hF _ h0' x) (hG _ h1 x)
  · rintro _ ⟨f, hf, rfl⟩
    have h0 : f 0 ∈ 𝓕 := by simpa using hf 0 (mem_univ _)
    have h1 : f 1 ∈ 𝓖 := by simpa using hf 1 (mem_univ _)
    exact (h𝓕 _ h0).mul (h𝓖 _ h1)
  · exact measurable_const.mul (continuous_abs.measurable.comp (hFm.mul hGm))
  · rintro _ ⟨f, hf, rfl⟩ x
    have h0 : f 0 ∈ 𝓕 := by simpa using hf 0 (mem_univ _)
    have h1 : f 1 ∈ 𝓖 := by simpa using hf 1 (mem_univ _)
    have ha := hF _ h0 x
    have hb := hG _ h1 x
    have hF0 : 0 ≤ F x := (abs_nonneg _).trans ha
    have hG0 : 0 ≤ G x := (abs_nonneg _).trans hb
    calc |f 0 x * f 1 x| = |f 0 x| * |f 1 x| := abs_mul _ _
      _ ≤ F x * G x := mul_le_mul ha hb (abs_nonneg _) hF0
      _ ≤ 4 * |F x * G x| := by
          rw [abs_of_nonneg (mul_nonneg hF0 hG0)]
          nlinarith [mul_nonneg hF0 hG0]
  · intro x
    simp only [Fin.sum_univ_two, L, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [enorm_rpow_two_eq_ofReal_sq, enorm_rpow_two_eq_ofReal_sq, enorm_rpow_two_eq_ofReal_sq]
    change 4 * (ENNReal.ofReal (2 * G x ^ 2) * ENNReal.ofReal (F x ^ 2) +
      ENNReal.ofReal (2 * F x ^ 2) * ENNReal.ofReal (G x ^ 2)) ≤ _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_pow, sq_abs]
    ring
  · simpa [Real.norm_eq_abs] using hFG.norm.const_mul (4 : ℝ)
  · intro i
    fin_cases i
    · show ∫⁻ ε in Ioc (0 : ℝ) δ₀, ENNReal.ofReal (ε ^ ((2 : ℝ) / 2 - 1)) *
        finitelyDiscreteUniformEntropyIntegrand (ENNReal.ofReal 2) 𝓕 F ε ≠ ⊤
      rwa [lintegral_weighted_finitelyDiscreteUniformEntropyIntegrand_two hFm]
    · show ∫⁻ ε in Ioc (0 : ℝ) δ₀, ENNReal.ofReal (ε ^ ((2 : ℝ) / 2 - 1)) *
        finitelyDiscreteUniformEntropyIntegrand (ENNReal.ofReal 2) 𝓖 G ε ≠ ⊤
      rwa [lintegral_weighted_finitelyDiscreteUniformEntropyIntegrand_two hGm]

/-! ### Non-vacuity: VC-subgraph classes -/

/-- **VC-subgraph classes satisfy the entropy hypotheses of this file**, in every `L_r` with
`r ≥ 1` and for every power `u ↦ u^c` of the radius (`c > 0`): for a class of measurable
functions with a measurable envelope `F ≥ 0` whose subgraphs shatter no set of more than `V`
points, `∫₀^δ sup_Q ψ₂⁻¹(D(u^c ‖F‖_{Q,r}, 𝓕, L_r(Q))) du < ∞` for every `δ`. -/
theorem lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {V : ℕ}
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) {r : ℝ} (hr : 1 ≤ r)
    {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    ∫⁻ u in Ioc (0 : ℝ) δ, lpUniformEntropyIntegrand (ENNReal.ofReal r) 𝓕 F (u ^ c) ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_lpPackingNumber_le_of_vcSubgraph V one_pos hr
  have hr0 : 0 < r := by linarith
  set D : ℝ → ℝ≥0∞ := fun u => ⨆ (n : ℕ) (y : Fin n → 𝒳)
    (_ : eLpNorm F (ENNReal.ofReal r) (empiricalMeasure y) ≠ 0),
    (lpPackingNumber (ENNReal.ofReal r) (empiricalMeasure y)
      (ENNReal.ofReal (u ^ c) * eLpNorm F (ENNReal.ofReal r) (empiricalMeasure y)) 𝓕 : ℝ≥0∞)
  have hle : ∀ u, lpUniformEntropyIntegrand (ENNReal.ofReal r) 𝓕 F (u ^ c) ≤
      youngInv (psiExp 2) (D u) := fun u =>
    iSup_le fun n => iSup_le fun y => iSup_le fun hy =>
      youngInv_mono _ (le_iSup_of_le n (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))
  have hanti : ∀ u v : ℝ, 0 < u → u ≤ v → D v ≤ D u := fun u v hu huv =>
    iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
      ENat.toENNReal_le.2 (lpPackingNumber_anti (by
        gcongr))
  have hD : ∀ u : ℝ, 0 < u → u < 1 →
      D u ≤ ENNReal.ofReal (K * (1 / u) ^ (c * (r * (V + 1)))) := by
    intro u hu0 hu1
    refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
    set Q := empiricalMeasure y
    have := isProbabilityMeasure_empiricalMeasure y (pos_of_eLpNorm_empiricalMeasure_ne_zero hy)
    have hint : Integrable (fun x => F x ^ r) Q :=
      integrable_empiricalMeasure y (hFm.pow_const r)
    have hr0' : ENNReal.ofReal r ≠ 0 := by simpa using hr0
    have hmem : MemLp F (ENNReal.ofReal r) Q :=
      (memLp_iff_eLpNorm_of_ne_zero hr0').2 <| lt_top_iff_ne_top.2
        ((isFinitelyDiscrete_empiricalMeasure y).eLpNorm_ne_top hFm hr0' ENNReal.ofReal_ne_top)
    have hceq : eLpNorm F (ENNReal.ofReal r) Q =
        ENNReal.ofReal ((∫ x, F x ^ r ∂Q) ^ (1 / r)) := by
      rw [hmem.eLpNorm_eq_integral_rpow_norm hr0' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hr0.le, one_div]
      simp only [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]
    have hI0 : 0 ≤ ∫ x, F x ^ r ∂Q := integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
    have hIpos : 0 < ∫ x, F x ^ r ∂Q := by
      rcases hI0.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hy
        rw [hceq, ← h, Real.zero_rpow (by positivity), ENNReal.ofReal_zero]
    have huc0 : 0 < u ^ c := Real.rpow_pos_of_pos hu0 c
    have huc1 : u ^ c < 1 := Real.rpow_lt_one hu0.le hu1 hc
    have h := hK Q 𝓕 F hFm hF0 h𝓕m hF hV hint hIpos (u ^ c) huc0 huc1
    rw [hceq, ← ENNReal.ofReal_mul huc0.le]
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have e : (1 / u) ^ (c * (r * (V + 1))) = (1 / u ^ c) ^ (r * (V + 1)) := by
      rw [Real.rpow_mul (by positivity), Real.div_rpow zero_le_one hu0.le, Real.one_rpow]
    rw [e]
  have hfin := setLIntegral_youngInv_psiExp_two_le hanti hK0.le
    (by positivity : (0 : ℝ) ≤ c * (r * (V + 1))) hD δ.toNNReal
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ hfin)
  calc ∫⁻ u in Ioc (0 : ℝ) δ, lpUniformEntropyIntegrand (ENNReal.ofReal r) 𝓕 F (u ^ c)
      ≤ ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (D u) := lintegral_mono fun u => hle u
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) (δ.toNNReal : ℝ), youngInv (psiExp 2) (D u) :=
        lintegral_mono_set (Ioc_subset_Ioc_right (Real.le_coe_toNNReal δ))

omit [MeasurableSpace 𝒳] in
/-- A family of functions increasing in a linearly ordered parameter has subgraphs forming a
chain, hence a VC-subgraph class of dimension at most `1`. -/
theorem card_le_one_of_shatters_subgraph_monotone {T : Type*} [LinearOrder T]
    {g : T → 𝒳 → ℝ} (hg : Monotone g) (s : Finset (𝒳 × ℝ))
    (hs : Shatters (subgraph '' range g) s) : s.card ≤ 1 := by
  refine card_le_one_of_isChain ?_ hs
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ _ ⟨_, ⟨q', rfl⟩, rfl⟩ -
  rcases le_total q q' with h | h
  · exact Or.inl fun p hp => lt_of_lt_of_le hp (hg h p.1)
  · exact Or.inr fun p hp => lt_of_lt_of_le hp (hg h p.1)

/-- The half-line indicators `1{x ≤ q}` (`q ∈ ℚ`) increase with `q`. -/
theorem monotone_ratIndicatorIic :
    Monotone fun q : ℚ => (Iic (q : ℝ)).indicator fun _ : ℝ => (1 : ℝ) := fun q q' h x =>
  Set.indicator_le_indicator_of_subset (Iic_subset_Iic.2 (by exact_mod_cast h))
    (fun _ => zero_le_one) x

/-- **Non-vacuity of Example 2.10.25** with an infinite class: for every law `P` on `ℝ`, the
products of rational half-line indicators (their pairwise minima) form a Donsker class, derived
from `isDonskerL2_image2_mul_of_uniformEntropy` with envelopes `F = G = 1`. -/
theorem isDonskerL2_image2_mul_ratIndicatorIic (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P (image2 (· * ·) (range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ))
      (range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ))) := by
  set 𝓕 : Set (ℝ → ℝ) := range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)
  have hm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Iic
  have hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ (fun _ => (1 : ℝ)) x := by
    rintro _ ⟨q, rfl⟩ x
    by_cases hx : x ∈ Iic (q : ℝ) <;> simp [hx]
  have hent : ∫⁻ u in Ioc (0 : ℝ) 1, uniformEntropyIntegrand 𝓕 (fun _ => (1 : ℝ)) u ≠ ⊤ := by
    have := lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph measurable_const
      (fun _ => zero_le_one) hm hF (card_le_one_of_shatters_subgraph_monotone
        monotone_ratIndicatorIic) one_le_two one_pos 1
    simpa [uniformEntropyIntegrand_eq_lpUniformEntropyIntegrand _ measurable_const] using this
  have hc : (image2 (· * ·) 𝓕 𝓕).Countable :=
    (countable_range _).image2 (countable_range _) _
  have hsep : IsPointwiseSeparable P (image2 (· * ·) 𝓕 𝓕) (image2 (· * ·) 𝓕 𝓕) :=
    isPointwiseSeparable_of_forall subset_rfl hc fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩
  exact isDonskerL2_image2_mul_of_uniformEntropy hm hm measurable_const measurable_const hF hF
    (by simpa using memLp_const (1 : ℝ)) one_pos hent hent hsep

/-! ### Example 2.10.23: powers -/

/-- `|aᵏ − bᵏ|² ≤ (2F)^{2(k−1)} |a − b|²` for `|a|, |b| ≤ F` and `k ≥ 1` (the bound behind
Example 2.10.23, p. 291: `k max(|a|,|b|)^{k−1} ≤ (2F)^{k−1}` since `k ≤ 2^{k−1}`). -/
theorem sq_pow_sub_pow_le {a b F : ℝ} (ha : |a| ≤ F) (hb : |b| ≤ F) {k : ℕ} (hk : 1 ≤ k) :
    (a ^ k - b ^ k) ^ 2 ≤ (2 * |F|) ^ (2 * (k - 1)) * (a - b) ^ 2 := by
  have hM : max |a| |b| ≤ |F| := max_le (ha.trans (le_abs_self _)) (hb.trans (le_abs_self _))
  have hk2 : (k : ℝ) ≤ 2 ^ (k - 1) := by
    have : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
    have : k ≤ 2 ^ (k - 1) := by omega
    exact_mod_cast this
  have h1 : |a ^ k - b ^ k| ≤ |a - b| * (2 * |F|) ^ (k - 1) := by
    calc |a ^ k - b ^ k| ≤ |a - b| * k * max |a| |b| ^ (k - 1) := abs_pow_sub_pow_le a b k
      _ ≤ |a - b| * 2 ^ (k - 1) * |F| ^ (k - 1) := by gcongr
      _ = |a - b| * (2 * |F|) ^ (k - 1) := by rw [mul_pow]; ring
  calc (a ^ k - b ^ k) ^ 2 = |a ^ k - b ^ k| ^ 2 := (sq_abs _).symm
    _ ≤ (|a - b| * (2 * |F|) ^ (k - 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (2 * |F|) ^ (2 * (k - 1)) * (a - b) ^ 2 := by
        rw [mul_pow, sq_abs, ← pow_mul]
        ring

/-- **Example 2.10.23** (p. 291): if `𝓕` satisfies the uniform entropy condition (library form)
with a measurable envelope `F`, `P F^{2k} < ∞` for a natural `k ≥ 1`, and `𝓕ᵏ = {fᵏ : f ∈ 𝓕}`
is pointwise separable, then `𝓕ᵏ` is `P`-Donsker. Through Theorem 2.10.22 with `α = 1` and
`L = (2|F|)^{k−1}` (`sq_pow_sub_pow_le`) and the envelope `2ᵏ|Fᵏ|` of `𝓕ᵏ`. The book's `k > 1`
is read as a natural number: for real `k ∈ (1, 2)` the stated bound fails
(`not_forall_abs_rpow_sub_rpow_le`); for real `k ≥ 2` it holds (`k ≤ 2^{k−1}`), not
formalized. -/
theorem isDonskerL2_pow_of_uniformEntropy {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {k : ℕ} (hk : 1 ≤ k)
    (hFk : MemLp (fun x => F x ^ k) 2 P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hent : ∫⁻ u in Ioc (0 : ℝ) δ₀, uniformEntropyIntegrand 𝓕 F u ≠ ⊤)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P ((fun f x => f x ^ k) '' 𝓕) 𝓖) :
    IsDonskerL2 P ((fun f x => f x ^ k) '' 𝓕) := by
  refine isDonskerL2_image_comp_of_uniformEntropy (φ := fun t => t ^ k)
    (L := fun x => ((2 * |F x|) ^ (2 * (k - 1))).toNNReal) (p := 2)
    (H := fun x => 2 ^ k * |F x ^ k|) h𝓕 hFm hF
    ((measurable_const.mul (continuous_abs.measurable.comp hFm)).pow_const _).real_toNNReal
    two_pos ?_ (fun f hf => (h𝓕 f hf).pow_const k)
    (measurable_const.mul (continuous_abs.measurable.comp (hFm.pow_const k))) ?_ ?_
    (by simpa [Real.norm_eq_abs] using hFk.norm.const_mul ((2 : ℝ) ^ k)) hδ₀
    (by rwa [lintegral_weighted_finitelyDiscreteUniformEntropyIntegrand_two hFm]) hsep
  · intro f hf g hg x
    change ‖f x ^ k - g x ^ k‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * |F x|) ^ (2 * (k - 1))) * ‖f x - g x‖ₑ ^ (2 : ℝ)
    rw [enorm_rpow_two_eq_ofReal_sq, enorm_rpow_two_eq_ofReal_sq,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sq_pow_sub_pow_le (hF f hf x) (hF g hg x) hk)
  · intro f hf x
    have h1 : |f x ^ k| ≤ |F x ^ k| := by
      rw [abs_pow, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hF f hf x).trans (le_abs_self _)) k
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    nlinarith [abs_nonneg (F x ^ k)]
  · intro x
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    change 4 * (ENNReal.ofReal ((2 * |F x|) ^ (2 * (m + 1 - 1))) * ‖F x‖ₑ ^ (2 : ℝ)) ≤
      ‖2 ^ (m + 1) * |F x ^ (m + 1)|‖ₑ ^ (2 : ℝ)
    rw [enorm_rpow_two_eq_ofReal_sq, enorm_rpow_two_eq_ofReal_sq,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e : (|F x| ^ (m + 1)) ^ 2 = (F x ^ 2) ^ (m + 1) := by
      rw [← pow_mul, mul_comm, pow_mul, sq_abs]
    simp only [Nat.add_sub_cancel, mul_pow, abs_pow, pow_mul, sq_abs]
    rw [e, show ((2 : ℝ) ^ 2) ^ m = 4 ^ m by norm_num,
      show ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 ^ (m + 1) by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring

/-- **The bound of Example 2.10.23 fails for real exponents** (p. 291): with `k = 3/2`,
`a = F = 1` and `b = 81/100`, `|aᵏ − bᵏ| = 271/1000 > (19/100) √2 = |a − b| (2F)^{k−1}`. -/
theorem not_forall_abs_rpow_sub_rpow_le :
    ¬ ∀ a b F : ℝ, 0 ≤ a → 0 ≤ b → a ≤ F → b ≤ F →
      |a ^ (3 / 2 : ℝ) - b ^ (3 / 2 : ℝ)| ≤ |a - b| * (2 * F) ^ ((3 / 2 : ℝ) - 1) := by
  intro h
  have h1 := h 1 (81 / 100) 1 zero_le_one (by norm_num) le_rfl (by norm_num)
  have hb : (81 / 100 : ℝ) ^ (3 / 2 : ℝ) = 729 / 1000 := by
    rw [show (81 / 100 : ℝ) = (9 / 10) ^ (2 : ℝ) by norm_num [Real.rpow_two],
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hs : (2 * 1 : ℝ) ^ ((3 / 2 : ℝ) - 1) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [Real.one_rpow, hb, hs] at h1
  have hsqrt : Real.sqrt 2 < 271 / 190 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 - 729 / 1000),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 - 81 / 100)] at h1
  nlinarith

/-- **Non-vacuity of Example 2.10.23**: for every law `P` on `ℝ`, the squares of the rational
half-line indicators form a Donsker class, derived from `isDonskerL2_pow_of_uniformEntropy` with
`k = 2` and envelope `1`. -/
theorem isDonskerL2_sq_ratIndicatorIic (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P ((fun f x => f x ^ 2) ''
      range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)) := by
  set 𝓕 : Set (ℝ → ℝ) := range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)
  have hm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Iic
  have hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ (fun _ => (1 : ℝ)) x := by
    rintro _ ⟨q, rfl⟩ x
    by_cases hx : x ∈ Iic (q : ℝ) <;> simp [hx]
  have hent : ∫⁻ u in Ioc (0 : ℝ) 1, uniformEntropyIntegrand 𝓕 (fun _ => (1 : ℝ)) u ≠ ⊤ := by
    have := lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph measurable_const
      (fun _ => zero_le_one) hm hF (card_le_one_of_shatters_subgraph_monotone
        monotone_ratIndicatorIic) one_le_two one_pos 1
    simpa [uniformEntropyIntegrand_eq_lpUniformEntropyIntegrand _ measurable_const] using this
  have hc : ((fun f x => f x ^ 2) '' 𝓕).Countable := (countable_range _).image _
  exact isDonskerL2_pow_of_uniformEntropy hm measurable_const hF one_le_two
    (by simpa using memLp_const (1 : ℝ)) one_pos hent
    (isPointwiseSeparable_of_forall subset_rfl hc fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩)

/-! ### Example 2.10.24: square roots -/

/-- `(√a − √b)² ≤ |a − b|` for `a, b ≥ 0`: the Hölder condition of order `α = 1/2` for the
square root (Example 2.10.24, p. 291). -/
theorem sq_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  set s := Real.sqrt a
  set t := Real.sqrt b
  have hs : 0 ≤ s := Real.sqrt_nonneg a
  have ht : 0 ≤ t := Real.sqrt_nonneg b
  have hab : a - b = (s - t) * (s + t) := by
    rw [show (s - t) * (s + t) = s ^ 2 - t ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hst : |s - t| ≤ s + t := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  rw [hab, abs_mul, abs_of_nonneg (add_nonneg hs ht), ← sq_abs]
  calc |s - t| ^ 2 = |s - t| * |s - t| := sq _
    _ ≤ |s - t| * (s + t) := mul_le_mul_of_nonneg_left hst (abs_nonneg _)

/-- `(√a − √b)² ≤ |a − b|² / c` when `a, b ≥ c > 0`: the Lipschitz condition (`α = 1`) for the
square root with a lower envelope (Example 2.10.24, p. 291; the book's `|√f − √g| ≤
|f − g|/√F̲`). -/
theorem sq_sqrt_sub_sqrt_le_div {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ c⁻¹ * (a - b) ^ 2 := by
  set s := Real.sqrt a
  set t := Real.sqrt b
  have hcs : Real.sqrt c ≤ s := Real.sqrt_le_sqrt ha
  have hct : Real.sqrt c ≤ t := Real.sqrt_le_sqrt hb
  have hc0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hab : a - b = (s - t) * (s + t) := by
    rw [show (s - t) * (s + t) = s ^ 2 - t ^ 2 by ring, Real.sq_sqrt (hc.le.trans ha),
      Real.sq_sqrt (hc.le.trans hb)]
  have hsum : c ≤ (s + t) ^ 2 := by
    have h1 : Real.sqrt c ≤ s + t := by linarith
    calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc.le).symm
      _ ≤ (s + t) ^ 2 := pow_le_pow_left₀ hc0 h1 2
  rw [hab, inv_mul_eq_div, le_div_iff₀ hc, mul_pow]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

/-- **Example 2.10.24, `α = 1`** (p. 291): let the functions of `𝓕` be nonnegative with a
measurable envelope `F` and a measurable lower envelope `F̲ > 0` (`F̲ ≤ f` for `f ∈ 𝓕`). If `𝓕`
satisfies the uniform entropy condition (library form), `P F²/F̲ < ∞` (written
`F/√F̲ ∈ L₂(P)`) and `√𝓕` is pointwise separable, then `√𝓕 = {√f : f ∈ 𝓕}` is `P`-Donsker.
Through Theorem 2.10.22 with `L = 1/√F̲` and the envelope `2F/√F̲` of `√𝓕`. Deviation: `F̲ > 0`
everywhere is assumed (the book names only a lower envelope with `P* F²/F̲ < ∞` and divides by
`F̲`). -/
theorem isDonskerL2_sqrt_of_uniformEntropy_lowerEnvelope {P : Measure 𝒳}
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : ∀ f ∈ 𝓕, Measurable f) {F Fl : 𝒳 → ℝ}
    (hFm : Measurable F) (hFlm : Measurable Fl) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hFl : ∀ f ∈ 𝓕, ∀ x, Fl x ≤ f x) (hFl0 : ∀ x, 0 < Fl x)
    (hFFl : MemLp (fun x => F x / Real.sqrt (Fl x)) 2 P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hent : ∫⁻ u in Ioc (0 : ℝ) δ₀, uniformEntropyIntegrand 𝓕 F u ≠ ⊤)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P ((fun f x => Real.sqrt (f x)) '' 𝓕) 𝓖) :
    IsDonskerL2 P ((fun f x => Real.sqrt (f x)) '' 𝓕) := by
  refine isDonskerL2_image_comp_of_uniformEntropy (φ := Real.sqrt)
    (L := fun x => (Fl x)⁻¹.toNNReal) (p := 2) (H := fun x => 2 * (F x / Real.sqrt (Fl x)))
    h𝓕 hFm hF hFlm.inv.real_toNNReal two_pos ?_ (fun f hf => (h𝓕 f hf).sqrt)
    (measurable_const.mul (hFm.div hFlm.sqrt)) ?_ ?_ (hFFl.const_mul 2) hδ₀
    (by rwa [lintegral_weighted_finitelyDiscreteUniformEntropyIntegrand_two hFm]) hsep
  · intro f hf g hg x
    change ‖Real.sqrt (f x) - Real.sqrt (g x)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (Fl x)⁻¹ * ‖f x - g x‖ₑ ^ (2 : ℝ)
    rw [enorm_rpow_two_eq_ofReal_sq, enorm_rpow_two_eq_ofReal_sq,
      ← ENNReal.ofReal_mul (inv_nonneg.2 (hFl0 x).le)]
    exact ENNReal.ofReal_le_ofReal
      (sq_sqrt_sub_sqrt_le_div (hFl0 x) (hFl f hf x) (hFl g hg x))
  · intro f hf x
    have hfF : f x ≤ F x := (le_abs_self _).trans (hF f hf x)
    have hFlF : Fl x ≤ F x := (hFl f hf x).trans hfF
    have hsFl : 0 < Real.sqrt (Fl x) := Real.sqrt_pos.2 (hFl0 x)
    have hF0 : 0 ≤ F x := (hFl0 x).le.trans hFlF
    have h1 : Real.sqrt (F x) ≤ F x / Real.sqrt (Fl x) := by
      rw [le_div_iff₀ hsFl]
      calc Real.sqrt (F x) * Real.sqrt (Fl x) ≤ Real.sqrt (F x) * Real.sqrt (F x) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFlF) (Real.sqrt_nonneg _)
        _ = F x := Real.mul_self_sqrt hF0
    have h2 : 0 ≤ F x / Real.sqrt (Fl x) := div_nonneg hF0 hsFl.le
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have := Real.sqrt_le_sqrt hfF
    linarith
  · intro x
    have hFl0' := hFl0 x
    change 4 * (ENNReal.ofReal (Fl x)⁻¹ * ‖F x‖ₑ ^ (2 : ℝ)) ≤
      ‖2 * (F x / Real.sqrt (Fl x))‖ₑ ^ (2 : ℝ)
    rw [enorm_rpow_two_eq_ofReal_sq, enorm_rpow_two_eq_ofReal_sq,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hFl0'.le), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt hFl0'.le]
    field_simp
    ring

/-- **Example 2.10.24, `α = 1/2`** (p. 291): let the functions of `𝓕` be nonnegative, with a
measurable envelope `F` with `P F < ∞`. If `𝓕` satisfies the uniform `L₁` entropy condition of
the example, `∫₀^{δ₀} sup_Q ψ₂⁻¹(D(ε ‖F‖_{Q,1}, 𝓕, L₁(Q))) dε/ε^{1/2} < ∞` (supremum over finitely
discrete probability measures), and `√𝓕` is pointwise separable, then `√𝓕` is `P`-Donsker. No
lower envelope is needed: `(√f − √g)² ≤ |f − g|` (`sq_sqrt_sub_sqrt_le`), and `2√|F|` is an
envelope of `√𝓕` with `P(2√|F|)² = 4 P|F| < ∞`. -/
theorem isDonskerL2_sqrt_of_l1UniformEntropy {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : ∀ f ∈ 𝓕, Measurable f) (h𝓕0 : ∀ f ∈ 𝓕, ∀ x, 0 ≤ f x)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hFint : Integrable F P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hent : ∫⁻ ε in Ioc (0 : ℝ) δ₀, ENNReal.ofReal (ε ^ ((1 : ℝ) / 2 - 1)) *
      finitelyDiscreteUniformEntropyIntegrand 1 𝓕 F ε ≠ ⊤)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P ((fun f x => Real.sqrt (f x)) '' 𝓕) 𝓖) :
    IsDonskerL2 P ((fun f x => Real.sqrt (f x)) '' 𝓕) := by
  have hHm : Measurable fun x => 2 * Real.sqrt |F x| :=
    measurable_const.mul (continuous_abs.measurable.comp hFm).sqrt
  refine isDonskerL2_image_comp_of_uniformEntropy (φ := Real.sqrt) (L := fun _ => 1) (p := 1)
    (H := fun x => 2 * Real.sqrt |F x|) h𝓕 hFm hF measurable_const one_pos ?_
    (fun f hf => (h𝓕 f hf).sqrt) hHm ?_ ?_ ?_ hδ₀ (by rwa [ENNReal.ofReal_one]) hsep
  · intro f hf g hg x
    rw [enorm_rpow_two_eq_ofReal_sq, ENNReal.rpow_one, ENNReal.coe_one, one_mul,
      Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (sq_sqrt_sub_sqrt_le (h𝓕0 f hf x) (h𝓕0 g hg x))
  · intro f hf x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (f x) ≤ Real.sqrt |F x| :=
      Real.sqrt_le_sqrt (((le_abs_self _).trans (hF f hf x)).trans (le_abs_self _))
    have h2 : 0 ≤ Real.sqrt |F x| := Real.sqrt_nonneg _
    linarith
  · intro x
    rw [enorm_rpow_two_eq_ofReal_sq, ENNReal.rpow_one, ENNReal.coe_one, one_mul,
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    norm_num
  · refine (memLp_two_iff_integrable_sq hHm.aestronglyMeasurable).2 ?_
    refine (hFint.abs.const_mul 4).congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    norm_num

/-- **Non-vacuity of Example 2.10.24, `α = 1/2`**: for every law `P` on `ℝ`, the square roots of
the rational half-line indicators form a Donsker class, derived from
`isDonskerL2_sqrt_of_l1UniformEntropy` with envelope `1`; the weighted uniform `L₁` entropy
condition holds by `lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph` and the
substitution `setLIntegral_comp_rpow_inv`. -/
theorem isDonskerL2_sqrt_ratIndicatorIic (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P ((fun f x => Real.sqrt (f x)) ''
      range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)) := by
  set 𝓕 : Set (ℝ → ℝ) := range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)
  have hm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Iic
  have hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ (fun _ => (1 : ℝ)) x := by
    rintro _ ⟨q, rfl⟩ x
    by_cases hx : x ∈ Iic (q : ℝ) <;> simp [hx]
  have h0 : ∀ f ∈ 𝓕, ∀ x, 0 ≤ f x := by
    rintro _ ⟨q, rfl⟩ x
    by_cases hx : x ∈ Iic (q : ℝ) <;> simp [hx]
  -- the weighted `L₁` entropy integral is finite
  have hvc := lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph measurable_const
    (fun _ => zero_le_one) hm hF (card_le_one_of_shatters_subgraph_monotone
      monotone_ratIndicatorIic) le_rfl (by norm_num : (0 : ℝ) < 1 / (1 / 2)) 1
  have hsub := setLIntegral_comp_rpow_inv (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one
    (lpUniformEntropyIntegrand (ENNReal.ofReal 1) 𝓕 fun _ => (1 : ℝ))
  rw [hsub, Real.one_rpow] at hvc
  have hent : ∫⁻ ε in Ioc (0 : ℝ) 1, ENNReal.ofReal (ε ^ ((1 : ℝ) / 2 - 1)) *
      finitelyDiscreteUniformEntropyIntegrand 1 𝓕 (fun _ => (1 : ℝ)) ε ≠ ⊤ := by
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc] at hvc
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hvc
    have hne : ENNReal.ofReal (1 / 2) ≠ 0 := by norm_num
    have hI : ∫⁻ ε in Ioc (0 : ℝ) 1, ENNReal.ofReal (ε ^ ((1 : ℝ) / 2 - 1)) *
        lpUniformEntropyIntegrand (ENNReal.ofReal 1) 𝓕 (fun _ => (1 : ℝ)) ε ≠ ⊤ :=
      fun htop => hvc (by rw [htop, ENNReal.mul_top hne])
    simpa only [finitelyDiscreteUniformEntropyIntegrand_eq, ENNReal.ofReal_one] using hI
  have hc : ((fun f x => Real.sqrt (f x)) '' 𝓕).Countable := (countable_range _).image _
  exact isDonskerL2_sqrt_of_l1UniformEntropy hm h0 measurable_const hF (integrable_const 1)
    one_pos hent (isPointwiseSeparable_of_forall subset_rfl hc fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩)

/-- **Non-vacuity of Example 2.10.24, `α = 1`**: for every law `P` on `ℝ`, the square roots of
the functions `1 + 1{x ≤ q}` (`q ∈ ℚ`; lower envelope `1`, envelope `2`) form a Donsker class,
derived from `isDonskerL2_sqrt_of_uniformEntropy_lowerEnvelope`. -/
theorem isDonskerL2_sqrt_one_add_ratIndicatorIic (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P ((fun f x => Real.sqrt (f x)) ''
      range fun q : ℚ => fun x => 1 + (Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) x) := by
  set g : ℚ → ℝ → ℝ := fun q x => 1 + (Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) x
  have hg : Monotone g := fun q q' h x => by
    simp only [g]
    linarith [monotone_ratIndicatorIic h x]
  have hind : ∀ (q : ℚ) (x : ℝ), 0 ≤ (Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) x ∧
      (Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) x ≤ 1 := fun q x => by
    by_cases hx : x ∈ Iic (q : ℝ) <;> simp [hx]
  have hm : ∀ f ∈ range g, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.add (measurable_const.indicator measurableSet_Iic)
  have hF : ∀ f ∈ range g, ∀ x, |f x| ≤ (fun _ => (2 : ℝ)) x := by
    rintro _ ⟨q, rfl⟩ x
    obtain ⟨h0, h1⟩ := hind q x
    rw [abs_of_nonneg (by simp only [g]; linarith)]
    simp only [g]
    linarith
  have hFl : ∀ f ∈ range g, ∀ x, (fun _ => (1 : ℝ)) x ≤ f x := by
    rintro _ ⟨q, rfl⟩ x
    simp only [g]
    linarith [(hind q x).1]
  have hent :
      ∫⁻ u in Ioc (0 : ℝ) 1, uniformEntropyIntegrand (range g) (fun _ => (2 : ℝ)) u ≠ ⊤ := by
    have := lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph measurable_const
      (fun _ => zero_le_two) hm hF (card_le_one_of_shatters_subgraph_monotone hg) one_le_two
      one_pos 1
    simpa [uniformEntropyIntegrand_eq_lpUniformEntropyIntegrand _ measurable_const] using this
  have hc : ((fun f x => Real.sqrt (f x)) '' range g).Countable := (countable_range _).image _
  exact isDonskerL2_sqrt_of_uniformEntropy_lowerEnvelope hm measurable_const measurable_const hF
    hFl (fun _ => one_pos) (memLp_const _) one_pos hent
    (isPointwiseSeparable_of_forall subset_rfl hc fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩)

/-! ### Theorem 2.10.22 in the book's formulation -/

section BookForm

variable {ι : Type*} [Fintype ι] {𝓕 : ι → Set (𝒳 → ℝ)} {F : ι → 𝒳 → ℝ}
  {φ : (ι → ℝ) → ℝ} {L : ι → 𝒳 → ℝ≥0} {p : ι → ℝ}

omit [MeasurableSpace 𝒳] in
/-- `ofReal (∑ᵢ Lᵢ |aᵢ|^{pᵢ}) = ∑ᵢ Lᵢ ‖aᵢ‖^{pᵢ}` for `pᵢ ≥ 0`. -/
theorem ofReal_sum_mul_abs_rpow (hp : ∀ i, 0 ≤ p i) (x : 𝒳) (a : ι → ℝ) :
    ENNReal.ofReal (∑ i, (L i x : ℝ) * |a i| ^ p i) =
      ∑ i, (L i x : ℝ≥0∞) * ‖a i‖ₑ ^ p i := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (L i x).coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (L i x).coe_nonneg, ENNReal.ofReal_coe_nnreal, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hp i)]

/-- **Theorem 2.10.22, Donsker conclusion, in the book's formulation** (p. 290): let `αᵢ ≤ 1`
(`pᵢ ≤ 2`). If the right side of the theorem is finite for some `δ₀ > 0`,
`P(L·F)² = P ∑ᵢ Lᵢ |Fᵢ|^{pᵢ} < ∞`, the members of `φ(𝓕)` are measurable and one of them,
`φ∘f₀`, is square integrable, and `φ(𝓕)` is pointwise separable ("suitably measurable"), then
`φ(𝓕)` is `P`-Donsker. The envelope is `|φ∘f₀| + 2 L·F`, from
`|φ∘f − φ∘f₀|² ≤ 4 ∑ᵢ Lᵢ Fᵢ^{pᵢ}` (p. 290, which uses `αᵢ ≤ 1`). The book's "members square
integrable" is used only for `φ∘f₀`. -/
theorem isDonskerL2_compClass_of_uniformEntropy_of_memLp {P : Measure 𝒳}
    [IsProbabilityMeasure P] (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f)
    (hFm : ∀ i, Measurable (F i)) (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ x, |f x| ≤ F i x)
    (hL : ∀ i, Measurable (L i)) (hp : ∀ i, 0 < p i) (hp2 : ∀ i, p i ≤ 2)
    (hLip : IsHolderLipschitzComp φ 𝓕 L p) (hm : ∀ h ∈ compClass φ 𝓕, Measurable h)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : ∀ i, f₀ i ∈ 𝓕 i)
    (hφ₀ : MemLp (fun x => φ (fun i => f₀ i x)) 2 P)
    (hLF : ∫⁻ x, ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i ∂P ≠ ⊤) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hent : ∀ i, ∫⁻ ε in Ioc (0 : ℝ) δ₀, ENNReal.ofReal (ε ^ (p i / 2 - 1)) *
      finitelyDiscreteUniformEntropyIntegrand (ENNReal.ofReal (p i)) (𝓕 i) (F i) ε ≠ ⊤)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P (compClass φ 𝓕) 𝓖) :
    IsDonskerL2 P (compClass φ 𝓕) := by
  set S : 𝒳 → ℝ := fun x => ∑ i, (L i x : ℝ) * |F i x| ^ p i with hSdef
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun i _ =>
    mul_nonneg (L i x).coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ =>
    (hL i).coe_nnreal_real.mul ((continuous_abs.measurable.comp (hFm i)).pow_const _)
  have hSe : ∀ x, ENNReal.ofReal (S x) = ∑ i, (L i x : ℝ≥0∞) * ‖F i x‖ₑ ^ p i := fun x =>
    ofReal_sum_mul_abs_rpow (fun i => (hp i).le) x (fun i => F i x)
  have hφ₀m : Measurable fun x => φ (fun i => f₀ i x) :=
    hm _ ⟨f₀, fun i _ => hf₀ i, rfl⟩
  set H : 𝒳 → ℝ := fun x => |φ (fun i => f₀ i x)| + 2 * Real.sqrt (S x) with hHdef
  have hHm : Measurable H :=
    (continuous_abs.measurable.comp hφ₀m).add (measurable_const.mul hSm.sqrt)
  have hsqrt4 : ∀ x, Real.sqrt (4 * S x) = 2 * Real.sqrt (S x) := fun x => by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine isDonskerL2_compClass_of_uniformEntropy (H := H) h𝓕 hFm hF hL hp hLip hm hHm ?_ ?_ ?_
    hδ₀ hent hsep
  · rintro _ ⟨f, hf, rfl⟩ x
    have hf' : ∀ i, f i ∈ 𝓕 i := fun i => hf i (mem_univ i)
    have hd := hLip f f₀ hf' hf₀ x
    rw [enorm_rpow_two_eq_ofReal_sq,
      ← ofReal_sum_mul_abs_rpow (fun i => (hp i).le) x (fun i => f i x - f₀ i x)] at hd
    have hd' := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ =>
      mul_nonneg (L i x).coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _))).1 hd
    have hle : ∑ i, (L i x : ℝ) * |f i x - f₀ i x| ^ p i ≤ 4 * S x := by
      rw [hSdef, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : |f i x - f₀ i x| ≤ 2 * |F i x| := by
        have ha := (hF i _ (hf' i) x).trans (le_abs_self _)
        have hb := (hF i _ (hf₀ i) x).trans (le_abs_self _)
        calc |f i x - f₀ i x| ≤ |f i x| + |f₀ i x| := abs_sub _ _
          _ ≤ 2 * |F i x| := by linarith
      have h2 : |f i x - f₀ i x| ^ p i ≤ (2 * |F i x|) ^ p i :=
        Real.rpow_le_rpow (abs_nonneg _) h1 (hp i).le
      have h3 : (2 * |F i x|) ^ p i ≤ 4 * |F i x| ^ p i := by
        rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
        have h24 : (2 : ℝ) ^ p i ≤ 4 := by
          calc (2 : ℝ) ^ p i ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (hp2 i)
            _ = 4 := by norm_num
        exact mul_le_mul_of_nonneg_right h24 (Real.rpow_nonneg (abs_nonneg _) _)
      calc (L i x : ℝ) * |f i x - f₀ i x| ^ p i ≤ (L i x : ℝ) * (4 * |F i x| ^ p i) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) (L i x).coe_nonneg
        _ = 4 * ((L i x : ℝ) * |F i x| ^ p i) := by ring
    have habs : |φ (fun i => f i x) - φ (fun i => f₀ i x)| ≤ 2 * Real.sqrt (S x) := by
      rw [← hsqrt4]
      exact Real.abs_le_sqrt (hd'.trans hle)
    have := abs_sub_abs_le_abs_sub (φ (fun i => f i x)) (φ (fun i => f₀ i x))
    simp only [hHdef]
    linarith
  · intro x
    rw [← hSe x, enorm_rpow_two_eq_ofReal_sq, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ Real.sqrt (S x) := Real.sqrt_nonneg _
    have h2 := Real.sq_sqrt (hS0 x)
    have h3 := abs_nonneg (φ (fun i => f₀ i x))
    simp only [hHdef]
    nlinarith
  · have hSint : Integrable S P := by
      refine ⟨hSm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun x => hS0 x)).2 ?_⟩
      simp_rw [hSe]
      exact lt_top_iff_ne_top.2 hLF
    have hsq : MemLp (fun x => Real.sqrt (S x)) 2 P := by
      refine (memLp_two_iff_integrable_sq hSm.sqrt.aestronglyMeasurable).2 ?_
      exact hSint.congr (Eventually.of_forall fun x => (Real.sq_sqrt (hS0 x)).symm)
    exact hφ₀.norm.add (hsq.const_mul 2)

end BookForm

/-- **Non-vacuity of Theorem 2.10.22 in the book's formulation**
(`isDonskerL2_compClass_of_uniformEntropy_of_memLp`, hence of the two general forms it rests
on): for every law `P` on `ℝ`, `φ = id` (`k = 1`, `L = 1`, `α = 1`) on the rational half-line
indicators, with `f₀ = 1{x ≤ 0}`, gives a Donsker class. -/
theorem isDonskerL2_compClass_id_ratIndicatorIic (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P (compClass (ι := Unit) (fun v => v ())
      (fun _ => range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ))) := by
  set 𝓕 : Set (ℝ → ℝ) := range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)
  have hm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Iic
  have hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ (fun _ => (1 : ℝ)) x := by
    rintro _ ⟨q, rfl⟩ x
    by_cases hx : x ∈ Iic (q : ℝ) <;> simp [hx]
  have hent : ∫⁻ u in Ioc (0 : ℝ) 1, uniformEntropyIntegrand 𝓕 (fun _ => (1 : ℝ)) u ≠ ⊤ := by
    have := lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph measurable_const
      (fun _ => zero_le_one) hm hF (card_le_one_of_shatters_subgraph_monotone
        monotone_ratIndicatorIic) one_le_two one_pos 1
    simpa [uniformEntropyIntegrand_eq_lpUniformEntropyIntegrand _ measurable_const] using this
  have hclass : compClass (ι := Unit) (fun v => v ()) (fun _ => 𝓕) = 𝓕 := by
    have := compClass_unit (fun t => t) 𝓕
    simp only [image_id'] at this
    exact this
  have h0 : (Iic ((0 : ℚ) : ℝ)).indicator (fun _ => (1 : ℝ)) ∈ 𝓕 := ⟨0, rfl⟩
  refine isDonskerL2_compClass_of_uniformEntropy_of_memLp (ι := Unit) (𝓕 := fun _ => 𝓕)
    (F := fun _ _ => 1) (L := fun _ _ => 1) (p := fun _ => 2) (f₀ := fun _ => _)
    (fun _ => hm) (fun _ => measurable_const) (fun _ => hF) (fun _ => measurable_const)
    (fun _ => two_pos) (fun _ => le_rfl) ?_ ?_ (fun _ => h0) ?_ ?_ one_pos ?_ (𝓖 := 𝓕) ?_
  · intro f g _ _ x
    simp
  · rw [hclass]
    exact hm
  · exact MemLp.of_bound (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hF _ h0 x)
  · simp
  · intro _
    rw [lintegral_weighted_finitelyDiscreteUniformEntropyIntegrand_two measurable_const]
    exact hent
  · rw [hclass]
    exact isPointwiseSeparable_of_forall subset_rfl (countable_range _) fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩

end EmpiricalProcess
