/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKMultiplierCoupling

/-!
# The net-radius data event and the unconditional multiplier bootstrap coupling

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Theorem 2.2 (p. 3637); proof of Theorem 2.2,
  (17) and Step 2 (pp. 3642–3643); proof of Theorem 2.3, (26) (p. 3644).
* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597: Corollary 2.2 (p. 1573).
* van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
  Theorem 2.14.2 (p. 331) and Bousquet's inequality (2.15.9) (p. 368), in the library's forms.

## Main results

Let `f : T → S → ℝ` be a countable class of measurable functions with `|f_t| ≤ b`, VC type with
the constant envelope `b` and constants `(A, v)` (`CCKModuli.IsVCType`), and `τ : Fin p → T` a
net with projection `pr` whose `L₂(μ)` radius is at most `b η₀`:
`‖f_t − f_{τ (pr t)}‖_{μ,2} ≤ b η₀` for all `t`, `0 < η₀ ≤ 1`.

1. **The class of squared half-differences** (`netSqClass`, `isVCType_netSqClass`): the class
   `{((f_t − f_{τ (pr t)})/2)²}` is VC type with the constant envelope `1` and constants
   `(4A, 2v)` when `|f_t| ≤ 1` (in [CCK16], the class `𝓕 · 𝓕` of products, with the bound
   `E‖𝔾ₙ‖_{𝓕·𝓕} ≲ bσKₙ^{1/2} + b²Kₙ n^{-1/2+2/q}` quoted from the proof of Corollary 2.2 of
   [CCK14], where `Kₙ = log N(η) + v (log n ∨ log (Ab/σ))` is the complexity parameter of
   [CCK16], p. 3636).
2. **Concentration of its empirical process** (`integral_netSqSup_le`,
   `measureReal_netSqSup_gt_le`): Theorem 2.14.2 and Bousquet's inequality give
   `Pⁿ(sup_t |𝔾ₙ ((f_t − f_{τ (pr t)})/2)²| > Δ(s)) ≤ e^{−s}`,
   `Δ(s) = CCKConcentration.vcModulusDeviation (2A) v η₀ 1 n s` (for `b = 1`).
3. **The net-radius event** ([CCK16], (17) and its use in Step 2;
   `measureReal_netRadius_gt_le`, `measureReal_netRadius_gt_le_of_abs_le`): if
   `b² (η₀² + 4 n^{-1/2} Δ(s)) ≤ η²`, then
   `Pⁿ(∃ t, ‖f_t − f_{τ (pr t)}‖_{ℙₙ,2} > η) ≤ e^{−s}`.
4. **The unconditional coupling for the multiplier bootstrap**
   (`exists_multiplierSup_coupled_of_isVCType`; [CCK16], Theorem 2.2, for bounded VC-type
   classes): `CCKMultiplierCoupling.exists_multiplierSup_coupled_of_packing` with the
   packing hypothesis derived from the VC-type property (`packing_le_of_isVCType_const`) and
   the net-radius term bounded by item 3. Every data term is an explicit function of
   `n, p, b, A, v, η₀, η, s, x, u₁, u₂`.

## Relation to [CCK16]

[CCK16] bound `σₙ² = sup_{f ∈ 𝓕_ε} ℙₙ f²` on the event (17), which controls
`‖𝔾ₙ‖_{𝓕·𝓕}` by their Lemma 6.1 (a Fuk–Nagaev-type inequality for envelopes in `L^q`), and use
it in Step 2 through Dudley's and the Borell–Sudakov–Tsirel'son inequalities given the data.
Here the class is bounded, the relevant class is that of squared half-differences along the
given net (not all products), and Bousquet's inequality gives an exponential tail `e^{−s}` in
place of the polynomial tail `γ`. The event is used only through the radius `η` of the net in
`L₂(ℙₙ)`.

## Deviations

* Bounded classes `|f_t| ≤ b` with the constant envelope `b` (in [CCK16], envelopes in `L^q`,
  `q ≥ 4`); countable `T` (in place of (A)); the net and its `L₂(μ)` radius are inputs.
* The coupling theorem takes the data space `S` standard Borel (`[StandardBorelSpace S]`, for
  the conditional Strassen theorem); in [CCK16], `S` is a separable metric space.
* VC type is in the library's packing form over empirical measures (`CCKModuli.IsVCType`).
* Constants are explicit: those of Theorem 2.14.2 (`rademacherConst`), of the sub-Gaussian
  maximal inequality (`subGaussianConst`) and of the Gaussian comparison (`gaussCompConst`).
-/

namespace EmpiricalProcess
namespace CCKDataEvents

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  SupremumGaussianApprox CCKCoupling CCKModuli CCKConcentration CCKBootstrap CCKBootstrapModulus
  StrassenCoupling CCKConditionalStrassen CCKMultiplierCoupling
open scoped ENNReal NNReal Matrix unitInterval

/-! ### Auxiliary facts -/

section Aux

variable {S : Type*} [MeasurableSpace S]

lemma eLpNorm_const_two_of_isProbabilityMeasure (ν : Measure S) [IsProbabilityMeasure ν]
    (c : ℝ) : eLpNorm (fun _ : S => c) 2 ν = ‖c‖ₑ := by
  rw [eLpNorm_const' c two_ne_zero ENNReal.ofNat_ne_top, measure_univ, ENNReal.one_rpow,
    mul_one]

/-- `‖g‖_{ν,2} ≤ η` as soon as `∫ g² dν ≤ η²`. -/
lemma eLpNorm_two_le_ofReal_of_integral_sq_le {ν : Measure S} {g : S → ℝ} (hg : MemLp g 2 ν)
    {η : ℝ} (hη : 0 ≤ η) (h : ∫ x, g x ^ 2 ∂ν ≤ η ^ 2) : eLpNorm g 2 ν ≤ ENNReal.ofReal η := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have heq : ∫ x, ‖g x‖ ^ (ENNReal.toReal 2) ∂ν = ∫ x, g x ^ 2 ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq, ENNReal.toReal_ofNat]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  calc √(∫ x, g x ^ 2 ∂ν) ≤ √(η ^ 2) := Real.sqrt_le_sqrt h
    _ = η := Real.sqrt_sq hη

end Aux

/-! ### The class of squared half-differences along a net -/

section SquareClass

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

/-- The class `{((f_t − f_{τ (pr t)})/2)² : t ∈ T}` of squared half-differences along a net:
the squares of the modulus class `CCKModuli.netModulusClass`. Its `ℙₙ`-means are the squared
`L₂(ℙₙ)` radii `‖f_t − f_{τ (pr t)}‖²_{ℙₙ,2}/4` of the net. -/
def netSqClass (f : T → S → ℝ) (τ : Fin p → T) (pr : T → Fin p) : Set (S → ℝ) :=
  (fun g z => g z ^ 2) '' netModulusClass f τ pr

omit [MeasurableSpace S] in
lemma netSqClass_countable [Countable T] (f : T → S → ℝ) (τ : Fin p → T) (pr : T → Fin p) :
    (netSqClass f τ pr).Countable :=
  (countable_range _).image _

lemma netSqClass_measurable {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {τ : Fin p → T}
    {pr : T → Fin p} : ∀ h ∈ netSqClass f τ pr, Measurable h := by
  rintro _ ⟨g, hg, rfl⟩
  exact (netModulusClass_measurable hfm g hg).pow_const 2

omit [MeasurableSpace S] in
lemma abs_le_one_of_mem_netModulusClass {f : T → S → ℝ} (hb : ∀ t x, |f t x| ≤ 1)
    {τ : Fin p → T} {pr : T → Fin p} : ∀ g ∈ netModulusClass f τ pr, ∀ x, |g x| ≤ 1 :=
  fun g hg x => netModulusClass_envelope (F := fun _ => 1) hb g hg x

omit [MeasurableSpace S] in
lemma mem_Icc_of_mem_netSqClass {f : T → S → ℝ} (hb : ∀ t x, |f t x| ≤ 1) {τ : Fin p → T}
    {pr : T → Fin p} : ∀ h ∈ netSqClass f τ pr, ∀ x, 0 ≤ h x ∧ h x ≤ 1 := by
  rintro _ ⟨g, hg, rfl⟩ x
  exact ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2 (abs_le_one_of_mem_netModulusClass hb g hg x)⟩

omit [MeasurableSpace S] in
lemma abs_le_one_of_mem_netSqClass {f : T → S → ℝ} (hb : ∀ t x, |f t x| ≤ 1) {τ : Fin p → T}
    {pr : T → Fin p} : ∀ h ∈ netSqClass f τ pr, ∀ x, |h x| ≤ 1 := fun h hh x => by
  obtain ⟨h0, h1⟩ := mem_Icc_of_mem_netSqClass hb h hh x
  rw [abs_of_nonneg h0]
  exact h1

/-- **Squared half-differences of a VC-type class are VC type**: if `|f_t| ≤ 1` and `{f_t}` is
VC type with the constant envelope `1` and constants `(A, v)`, then `netSqClass f τ pr` is VC
type with the constant envelope `1` and constants `(4A, 2v)` (written `2 (2A)`): squaring is
`2`-Lipschitz on `[−1, 1]` (`lpPackingNumber_sqImage_le`) and half-differences are VC type with
`(2A, 2v)` (`CCKModuli.IsVCType.halfDiffClass`). -/
theorem isVCType_netSqClass {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    (hb : ∀ t x, |f t x| ≤ 1) {A v : ℝ} (hA : 0 ≤ A) (hVC : IsVCType (range f) (fun _ => 1) A v)
    (τ : Fin p → T) (pr : T → Fin p) :
    IsVCType (netSqClass f τ pr) (fun _ => 1) (2 * (2 * A)) (2 * v) := by
  intro n y hy ε hε0 hε1
  set Q := empiricalMeasure y
  set a := (eLpNorm (fun _ : S => (1 : ℝ)) 2 Q).toReal
  have hH := (hVC.halfDiffClass hA) n y hy (ε / 2) (by positivity) (by linarith)
  have hsq := lpPackingNumber_sqImage_le (Q := Q) (𝓕 := netModulusClass f τ pr)
    (netModulusClass_measurable hfm) (abs_le_one_of_mem_netModulusClass hb)
    ((ε * a).toNNReal : ℝ≥0∞)
  have hrad : ((ε * a).toNNReal : ℝ≥0∞) / 2 = ((ε / 2 * a).toNNReal : ℝ≥0∞) := by
    change ENNReal.ofReal (ε * a) / 2 = ENNReal.ofReal (ε / 2 * a)
    rw [show ε / 2 * a = (ε * a) / 2 by ring, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  rw [hrad] at hsq
  have hmono := lpPackingNumber_mono (r := 2) (Q := Q) (ε := ((ε / 2 * a).toNNReal : ℝ≥0∞))
    (netModulusClass_subset_halfDiffClass f τ pr)
  calc (lpPackingNumber 2 Q ((ε * a).toNNReal : ℝ≥0∞) (netSqClass f τ pr) : ℝ≥0∞)
      ≤ (lpPackingNumber 2 Q ((ε / 2 * a).toNNReal : ℝ≥0∞) (halfDiffClass (range f)) :
          ℝ≥0∞) := ENat.toENNReal_le.2 (hsq.trans hmono)
    _ ≤ ENNReal.ofReal ((2 * A / (ε / 2)) ^ (2 * v)) := hH
    _ = ENNReal.ofReal ((2 * (2 * A) / ε) ^ (2 * v)) := by
        rw [div_div_eq_mul_div]
        ring_nf

/-- `‖(f_t − f_{τ (pr t)})/2‖_{μ,2} ≤ η₀/2` when the net has `L₂(μ)` radius `η₀`. -/
lemma eLpNorm_half_sub_le {f : T → S → ℝ} {τ : Fin p → T} {pr : T → Fin p} {η₀ : ℝ}
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal η₀) (t : T) :
    eLpNorm (fun x => (f t x - f (τ (pr t)) x) / 2) 2 μ ≤ ENNReal.ofReal (η₀ / 2) := by
  have heq : (fun x => (f t x - f (τ (pr t)) x) / 2) =
      (1 / 2 : ℝ) • (f t - f (τ (pr t))) := by
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [heq, eLpNorm_const_smul]
  calc ‖(1 / 2 : ℝ)‖ₑ * eLpNorm (f t - f (τ (pr t))) 2 μ ≤
        ‖(1 / 2 : ℝ)‖ₑ * ENNReal.ofReal η₀ := by gcongr; exact hnet t
    _ = ENNReal.ofReal (η₀ / 2) := by
        rw [Real.enorm_eq_ofReal (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- On the squared half-differences, `‖h‖_{μ,2} ≤ η₀/2` when the net has `L₂(μ)` radius `η₀`
and `|f_t| ≤ 1` (since `h² ≤ h` there). -/
lemma eLpNorm_le_of_mem_netSqClass {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    (hb : ∀ t x, |f t x| ≤ 1) {τ : Fin p → T} {pr : T → Fin p} {η₀ : ℝ}
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal η₀) :
    ∀ h ∈ netSqClass f τ pr, eLpNorm h 2 μ ≤ ENNReal.ofReal (η₀ / 2) := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  refine le_trans (eLpNorm_mono ((((hfm t).sub (hfm (τ (pr t)))).div_const 2).pow_const 2
    ).aestronglyMeasurable fun x => ?_) (eLpNorm_half_sub_le hnet t)
  have h1 := abs_le_one_of_mem_netModulusClass (τ := τ) (pr := pr) hb _ ⟨t, rfl⟩ x
  simp only [Real.norm_eq_abs] at h1 ⊢
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  nlinarith [abs_nonneg ((f t x - f (τ (pr t)) x) / 2)]

/-- `|𝔾ₙ h| ≤ 2 √n` on the squared half-differences of a class with `|f_t| ≤ 1`. -/
lemma abs_empProc_le_of_mem_netSqClass [IsProbabilityMeasure μ] {f : T → S → ℝ}
    (hb : ∀ t x, |f t x| ≤ 1) {τ : Fin p → T} {pr : T → Fin p} (hn : 0 < n) {h : S → ℝ}
    (hh : h ∈ netSqClass f τ pr) (y : Fin n → S) : |empProc μ h y| ≤ 2 * √(n : ℝ) := by
  have h1 : ENNReal.ofReal |empProc μ h y| ≤ ENNReal.ofReal (√(n : ℝ)) * 2 :=
    (ofReal_abs_empProc_le_mul_empiricalSup (μ := μ) hn hh y).trans
      (by gcongr; exact empiricalSup_le_two (abs_le_one_of_mem_netSqClass hb) hn y)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

lemma measurable_netSqSup [Countable T] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {τ : Fin p → T} {pr : T → Fin p} :
    Measurable fun y : Fin n → S => ⨆ h : netSqClass f τ pr, |empProc μ (h : S → ℝ) y| := by
  have : Countable (netSqClass f τ pr) := (netSqClass_countable f τ pr).to_subtype
  exact Measurable.iSup fun g : netSqClass f τ pr =>
    continuous_abs.measurable.comp (measurable_empProc (P := μ) (netSqClass_measurable hfm g g.2) n)

/-- **Mean of the empirical process over the squared half-differences** (Theorem 2.14.2 of
van der Vaart and Wellner (2023), p. 331, in the library's form, with the VC entropy bound): for
`|f_t| ≤ 1`, VC type with the constant envelope `1` and constants `A, v ≥ 0`, a net of `L₂(μ)`
radius `η₀ ∈ (0, 1]`, and `n ≥ 1`,
`E sup_{h} |𝔾ₙ h| ≤ vcModulusBound (2A) v η₀ 1 n`, the supremum over `netSqClass f τ pr`.
In [CCK16], proof of Theorem 2.2 (p. 3642), the corresponding bound for `𝓕 · 𝓕` is quoted
from [CCK14]. -/
theorem integral_netSqSup_le [IsProbabilityMeasure μ] [Countable T] [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) (hb : ∀ t x, |f t x| ≤ 1) {A v : ℝ}
    (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) (fun _ => 1) A v) {τ : Fin p → T}
    {pr : T → Fin p} {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal η₀) (hn : 0 < n) :
    ∫ y, (⨆ h : netSqClass f τ pr, |empProc μ (h : S → ℝ) y|)
        ∂(Measure.pi fun _ : Fin n => μ) ≤ vcModulusBound (2 * A) v η₀ 1 n := by
  have hone : eLpNorm (fun _ : S => (1 : ℝ)) 2 μ = 1 := by
    rw [eLpNorm_const_two_of_isProbabilityMeasure]; simp
  have hF0 : eLpNorm (fun _ : S => (1 : ℝ)) 2 μ ≠ 0 := by rw [hone]; exact one_ne_zero
  have hvar : ∀ h ∈ netSqClass f τ pr,
      eLpNorm h 2 μ ≤ ENNReal.ofReal (η₀ / 2) * eLpNorm (fun _ : S => (1 : ℝ)) 2 μ :=
    fun h hh => by rw [hone, mul_one]; exact eLpNorm_le_of_mem_netSqClass hfm hb hnet h hh
  have hL := lintegral_empiricalSup_le_of_uniformEntropy_variance μ
    (netSqClass_countable f τ pr) (netSqClass_measurable hfm) measurable_const
    (fun h hh x => (abs_le_one_of_mem_netSqClass hb h hh x).trans (by simp))
    (fun _ => by simp) hF0 (half_pos hη₀) hvar hn
  rw [show 2 * (η₀ / 2) = η₀ by ring, hone] at hL
  have hJ := uniformEntropyIntegral_le_of_isVCType (isVCType_netSqClass hfm hb hA hVC τ pr)
    (by positivity) (by positivity) hη₀ hη₀1
  have hΦ : ENNReal.ofReal (η₀ / 2) + rademacherConst *
      uniformEntropyIntegral (netSqClass f τ pr) (fun _ => 1) η₀ ≤
      ENNReal.ofReal (vcModulusPhi (2 * A) v η₀) := by
    unfold vcModulusPhi
    rw [ENNReal.ofReal_add (by positivity)
      (mul_nonneg (NNReal.coe_nonneg _) (vcEntropyBound_nonneg _ _ hη₀.le)),
      ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    gcongr
    exact hJ
  have hconv := four_mul_one_add_div_mul_le_ofReal (vcModulusPhi_nonneg (2 * A) v hη₀.le)
    (d := (η₀ / 2) ^ 2 * √(n : ℝ)) (a := 1)
    (by have : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn); positivity) one_pos hΦ
  rw [ENNReal.ofReal_one] at hconv
  have hlin : ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup μ (netSqClass f τ pr) n y
      ∂(Measure.pi fun _ : Fin n => μ) ≤ ENNReal.ofReal (vcModulusBound (2 * A) v η₀ 1 n) :=
    hL.trans hconv
  have : Nonempty (netSqClass f τ pr) :=
    ⟨⟨_, ⟨_, ⟨Classical.arbitrary T, rfl⟩, rfl⟩⟩⟩
  have h0 : 0 ≤ᵐ[Measure.pi fun _ : Fin n => μ]
      fun y => ⨆ h : netSqClass f τ pr, |empProc μ (h : S → ℝ) y| :=
    ae_of_all _ fun y => Real.iSup_nonneg fun _ => abs_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae h0 (measurable_netSqSup hfm).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal
    (vcModulusBound_nonneg _ v hη₀.le zero_le_one n) ?_
  refine (lintegral_mono fun y => ?_).trans hlin
  exact ofReal_iSup_le fun g => ofReal_abs_empProc_le_mul_empiricalSup hn g.2 y

/-- **Deviation inequality over the squared half-differences** (Bousquet's inequality, van der
Vaart and Wellner (2023), (2.15.9), p. 368, in place of [CCK16], Lemma 6.1, as used for (17),
p. 3642): under the hypotheses of `integral_netSqSup_le`, for every `s ≥ 0`,
`Pⁿ(sup_{h} |𝔾ₙ h| > vcModulusDeviation (2A) v η₀ 1 n s) ≤ e^{−s}`, the supremum over
`netSqClass f τ pr`. -/
theorem measureReal_netSqSup_gt_le [IsProbabilityMeasure μ] [Countable T] [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) (hb : ∀ t x, |f t x| ≤ 1) {A v : ℝ}
    (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) (fun _ => 1) A v) {τ : Fin p → T}
    {pr : T → Fin p} {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal η₀) (hn : 0 < n) {s : ℝ}
    (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin n => μ).real {y | vcModulusDeviation (2 * A) v η₀ 1 n s <
        ⨆ h : netSqClass f τ pr, |empProc μ (h : S → ℝ) y|} ≤ Real.exp (-s) := by
  set B := vcModulusBound (2 * A) v η₀ 1 n with hBdef
  set w := vcModulusVarProxy (2 * A) v η₀ 1 n with hwdef
  have hB0 : 0 ≤ B := vcModulusBound_nonneg _ v hη₀.le zero_le_one n
  have hE := integral_netSqSup_le hfm hb hA hv hVC hη₀ hη₀1 hnet hn
  have hw : 0 < w := by
    simp only [hwdef, vcModulusVarProxy]
    have : 0 < (η₀ / 2 * 1) ^ 2 := by positivity
    have : 0 ≤ 2 * 2 * (√(n : ℝ))⁻¹ * B := by positivity
    linarith
  have hwn : (η₀ / 2 * 1) ^ 2 + 2 * 2 * (√(n : ℝ))⁻¹ *
      ∫ y, (⨆ h : netSqClass f τ pr, |empProc μ (h : S → ℝ) y|)
        ∂(Measure.pi fun _ : Fin n => μ) ≤ w := by
    simp only [hwdef, vcModulusVarProxy]
    gcongr
  have hFb : ∀ h ∈ netSqClass f τ pr, ∀ x, |h x - ∫ z, h z ∂μ| ≤ 2 := fun h hh x => by
    have hb1 := abs_le_one_of_mem_netSqClass hb h hh
    have hint : |∫ z, h z ∂μ| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := h) (C := 1)
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb1 z)
      simpa using this
    have := abs_sub (h x) (∫ z, h z ∂μ)
    linarith [hb1 x]
  have hvar : ∀ h ∈ netSqClass f τ pr, variance h μ ≤ (η₀ / 2 * 1) ^ 2 := fun h hh => by
    have hhm := netSqClass_measurable hfm h hh
    have hL2 : MemLp h 2 μ := MemLp.of_bound hhm.aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_netSqClass hb h hh x)
    refine (variance_le_expectation_sq hhm.aestronglyMeasurable).trans ?_
    rw [mul_one]
    exact integral_sq_le_sq_of_eLpNorm_le μ hL2 (by positivity)
      (eLpNorm_le_of_mem_netSqClass hfm hb hnet h hh)
  have hbous := TalagrandForms.measure_iSup_abs_empProc_ge_le_exp_neg (P := μ) (n := n)
    (netSqClass f τ pr) (netSqClass_countable f τ pr) (netSqClass_measurable hfm) two_pos hFb
    hvar hn hw hwn hs
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _)
    ((measure_mono fun y (hy : _ < ⨆ h : netSqClass f τ pr, |empProc μ (h : S → ℝ) y|) =>
      ?_).trans hbous)
  unfold vcModulusDeviation at hy
  show (∫ y', (⨆ h : netSqClass f τ pr, |empProc μ (h : S → ℝ) y'|)
      ∂(Measure.pi fun _ : Fin n => μ)) + (√(2 * s * w) + 2 * s / (3 * √(n : ℝ))) ≤
    ⨆ h : netSqClass f τ pr, |empProc μ (h : S → ℝ) y|
  linarith

/-- **The net-radius data event** ([CCK16], (17), p. 3642, in the form used in Step 2: a bound
on `σₙ² = sup_t ℙₙ (f_t − f_{τ (pr t)})²`), for classes with `|f_t| ≤ 1`: under the hypotheses
of `integral_netSqSup_le`, for `s ≥ 0` and `η ≥ 0` with
`η₀² + 4 n^{-1/2} Δ(s) ≤ η²`, `Δ(s) = vcModulusDeviation (2A) v η₀ 1 n s`,
`Pⁿ(∃ t, ‖f_t − f_{τ (pr t)}‖_{ℙₙ,2} > η) ≤ e^{−s}`.

Proof: `‖f_t − f_{τ (pr t)}‖²_{ℙₙ,2} = 4 ℙₙ h_t = 4 μ h_t + 4 n^{-1/2} 𝔾ₙ h_t` with
`h_t = ((f_t − f_{τ (pr t)})/2)²`, `4 μ h_t ≤ η₀²`, and `measureReal_netSqSup_gt_le`.
Non-vacuity: `exists_nat_netRadius_condition` (the condition on `η` holds for all large `n`). -/
theorem measureReal_netRadius_gt_le [IsProbabilityMeasure μ] [Countable T] [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) (hb : ∀ t x, |f t x| ≤ 1) {A v : ℝ}
    (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) (fun _ => 1) A v) {τ : Fin p → T}
    {pr : T → Fin p} {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal η₀) (hn : 0 < n) {s : ℝ}
    (hs : 0 ≤ s) {η : ℝ} (hη : 0 ≤ η)
    (hηs : η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s ≤ η ^ 2) :
    (Measure.pi fun _ : Fin n => μ).real {y | ¬ ∀ t, eLpNorm (f t - f (τ (pr t))) 2
        (empiricalMeasure y) ≤ ENNReal.ofReal η} ≤ Real.exp (-s) := by
  refine le_trans (measureReal_mono fun y hy => ?_)
    (measureReal_netSqSup_gt_le hfm hb hA hv hVC hη₀ hη₀1 hnet hn hs)
  simp only [mem_ofPred_eq] at hy ⊢
  by_contra hle
  replace hle := not_lt.1 hle
  apply hy
  intro t
  have := isProbabilityMeasure_empiricalMeasure y hn
  set Dv := vcModulusDeviation (2 * A) v η₀ 1 n s with hDv
  set s' := τ (pr t) with hs'
  set h : S → ℝ := fun x => ((f t x - f s' x) / 2) ^ 2 with hhdef
  have hmem : h ∈ netSqClass f τ pr := ⟨_, ⟨t, rfl⟩, rfl⟩
  have hbdd : BddAbove (range fun g : netSqClass f τ pr => |empProc μ (g : S → ℝ) y|) :=
    ⟨2 * √(n : ℝ), by
      rintro _ ⟨g, rfl⟩
      exact abs_empProc_le_of_mem_netSqClass hb hn g.2 y⟩
  have hE : empProc μ h y ≤ Dv :=
    (le_abs_self _).trans ((le_ciSup hbdd (⟨h, hmem⟩ : netSqClass f τ pr)).trans hle)
  have hgm : Measurable fun x => (f t x - f s' x) / 2 := ((hfm t).sub (hfm s')).div_const 2
  have hm : ∫ x, h x ∂μ ≤ (η₀ / 2) ^ 2 := by
    have hL2 : MemLp (fun x => (f t x - f s' x) / 2) 2 μ :=
      MemLp.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact abs_le_one_of_mem_netModulusClass (τ := τ) (pr := pr) hb _ ⟨t, rfl⟩ x)
    exact integral_sq_le_sq_of_eLpNorm_le μ hL2 (by positivity) (eLpNorm_half_sub_le hnet t)
  have hgsq : MemLp (f t - f s') 2 (empiricalMeasure y) :=
    MemLp.of_bound ((hfm t).sub (hfm s')).aestronglyMeasurable 2 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Pi.sub_apply]
      have := abs_sub (f t x) (f s' x)
      linarith [hb t x, hb s' x])
  refine eLpNorm_two_le_ofReal_of_integral_sq_le hgsq hη ?_
  have hmeas : Measurable fun x => (f t - f s') x ^ 2 := ((hfm t).sub (hfm s')).pow_const 2
  rw [integral_empiricalMeasure y hmeas]
  have hsum : ∑ i, (f t - f s') (y i) ^ 2 = 4 * ∑ i, h (y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hhdef, Pi.sub_apply]
    ring
  have hemp : empProc μ h y = (√(n : ℝ))⁻¹ * (∑ i, h (y i) - n * ∫ x, h x ∂μ) := by
    unfold empProc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  set r := √(n : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hrr : (n : ℝ) = r * r := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  set Sy := ∑ i, h (y i) with hSy
  set m := ∫ x, h x ∂μ with hmdef
  rw [hrr] at hemp
  have hSyeq : Sy = r * r * m + r * empProc μ h y := by
    rw [hemp, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
    ring
  rw [hsum, hSyeq, hrr]
  have key : (r * r)⁻¹ * (4 * (r * r * m + r * empProc μ h y)) =
      4 * m + 4 * r⁻¹ * empProc μ h y := by
    field_simp
  rw [key]
  have h1 : 4 * r⁻¹ * empProc μ h y ≤ 4 * r⁻¹ * Dv := by
    have : 0 ≤ 4 * r⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_left hE this
  nlinarith

/-- **The net-radius data event for a class bounded by `b`** ([CCK16], (17), p. 3642; (26),
p. 3644): the rescaled form of `measureReal_netRadius_gt_le`. Let `|f_t| ≤ b`, `b > 0`, `{f_t}`
VC type with the constant envelope `b` and constants `A, v ≥ 0`, and the net of `L₂(μ)` radius
`b η₀`, `0 < η₀ ≤ 1`. If `b² (η₀² + 4 n^{-1/2} Δ(s)) ≤ η²`,
`Δ(s) = vcModulusDeviation (2A) v η₀ 1 n s`, then
`Pⁿ(∃ t, ‖f_t − f_{τ (pr t)}‖_{ℙₙ,2} > η) ≤ e^{−s}`.

Order of magnitude: `Δ(s) ≲ η₀ √(v log (A/η₀)) + v log (A/η₀)/√n + √s η₀ + s/√n`, so the
condition allows `η² ≍ b²η₀² + b² (η₀ √(v log (A/η₀) + s) + (v log (A/η₀) + s)/√n)/√n`, in
line with the bound on `σₙ²` in [CCK16], Step 2 of the proof of Theorem 2.2 (p. 3642), there
with `γ`-dependent factors from the polynomial tail of their Lemma 6.1. Non-vacuity:
`exists_nat_netRadius_condition`. -/
theorem measureReal_netRadius_gt_le_of_abs_le [IsProbabilityMeasure μ] [Countable T]
    [Nonempty T] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ t x, |f t x| ≤ b) {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v)
    (hVC : IsVCType (range f) (fun _ => b) A v) {τ : Fin p → T} {pr : T → Fin p} {η₀ : ℝ}
    (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * η₀)) (hn : 0 < n)
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 ≤ η)
    (hηs : b ^ 2 * (η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s)
      ≤ η ^ 2) :
    (Measure.pi fun _ : Fin n => μ).real {y | ¬ ∀ t, eLpNorm (f t - f (τ (pr t))) 2
        (empiricalMeasure y) ≤ ENNReal.ofReal η} ≤ Real.exp (-s) := by
  set g : T → S → ℝ := fun t x => b⁻¹ * f t x with hgdef
  have hgm : ∀ t, Measurable (g t) := fun t => (hfm t).const_mul _
  have hgb : ∀ t x, |g t x| ≤ 1 := fun t x => abs_inv_mul_le hb0 (hb t) x
  have hVC' : IsVCType (range g) (fun _ => 1) A v := by
    have h1 := hVC.image_const_mul (inv_ne_zero hb0.ne')
    have he : (fun _ : S => b⁻¹ * b) = fun _ => 1 := funext fun _ => inv_mul_cancel₀ hb0.ne'
    rw [he, ← range_comp] at h1
    exact h1
  have hfg : ∀ (ν : Measure S) t, eLpNorm (f t - f (τ (pr t))) 2 ν =
      ENNReal.ofReal b * eLpNorm (g t - g (τ (pr t))) 2 ν := by
    intro ν t
    have : f t - f (τ (pr t)) = b • (g t - g (τ (pr t))) := by
      funext x
      simp only [hgdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal hb0.le]
  have hgf : ∀ (ν : Measure S) t, eLpNorm (g t - g (τ (pr t))) 2 ν =
      ENNReal.ofReal b⁻¹ * eLpNorm (f t - f (τ (pr t))) 2 ν := by
    intro ν t
    have : g t - g (τ (pr t)) = b⁻¹ • (f t - f (τ (pr t))) := by
      funext x
      simp only [hgdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hb0.le)]
  have hnet' : ∀ t, eLpNorm (g t - g (τ (pr t))) 2 μ ≤ ENNReal.ofReal η₀ := by
    intro t
    rw [hgf]
    calc ENNReal.ofReal b⁻¹ * eLpNorm (f t - f (τ (pr t))) 2 μ
        ≤ ENNReal.ofReal b⁻¹ * ENNReal.ofReal (b * η₀) := by gcongr; exact hnet t
      _ = ENNReal.ofReal η₀ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hb0.le)]
          congr 1
          field_simp
  have hηs' : η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s
      ≤ (η / b) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  refine le_trans (measureReal_mono fun y hy => ?_)
    (measureReal_netRadius_gt_le hgm hgb hA hv hVC' hη₀ hη₀1 hnet' hn hs
      (div_nonneg hη hb0.le) hηs')
  simp only [mem_ofPred_eq] at hy ⊢
  intro hall
  apply hy
  intro t
  rw [hfg]
  calc ENNReal.ofReal b * eLpNorm (g t - g (τ (pr t))) 2 (empiricalMeasure y)
      ≤ ENNReal.ofReal b * ENNReal.ofReal (η / b) := by gcongr; exact hall t
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_mul hb0.le]
        congr 1
        field_simp

end SquareClass

/-! ### Packing numbers of VC-type classes with a constant envelope -/

section Packing

variable {S T : Type*} [MeasurableSpace S] {n : ℕ}

/-- **Packing numbers of a VC-type class with a constant envelope**: if `{f_t}` is VC type with
the constant envelope `b > 0` and constants `(A, v)`, `A ≥ 0`, then for every sample `y` of size
`n ≥ 1` and `0 < u ≤ b`, `D(u, {f_t}, L₂(ℙₙ)) ≤ A^v (b/u)^v` (the packing hypothesis of
`CCKMultiplierCoupling.exists_multiplierSup_coupled_of_packing` with `K = A^v`, `c = v`,
`σ = b`). -/
lemma packing_le_of_isVCType_const {f : T → S → ℝ} {b A v : ℝ} (hb0 : 0 < b) (hA : 0 ≤ A)
    (hVC : IsVCType (range f) (fun _ => b) A v) (hn : 0 < n) (y : Fin n → S) (u : ℝ)
    (hu : 0 < u) (hub : u ≤ b) :
    (lpPackingNumber 2 (empiricalMeasure y) (ENNReal.ofReal u) (range f) : ℝ≥0∞)
      ≤ ENNReal.ofReal (A ^ v * (b / u) ^ v) := by
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hnorm : eLpNorm (fun _ : S => b) 2 (empiricalMeasure y) = ENNReal.ofReal b := by
    rw [eLpNorm_const_two_of_isProbabilityMeasure, Real.enorm_eq_ofReal hb0.le]
  have h := hVC n y (by rw [hnorm]; exact (ENNReal.ofReal_pos.2 hb0).ne') (u / b)
    (by positivity) ((div_le_one hb0).2 hub)
  rw [hnorm, ENNReal.toReal_ofReal hb0.le, div_mul_cancel₀ u hb0.ne'] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [div_div_eq_mul_div, mul_div_assoc, Real.mul_rpow hA (by positivity)]

/-- **Non-vacuity of the net-radius condition**: for `η₀ > 0`, `s ≥ 0` and `η² > η₀²` (and
any `A, v`), the condition `η₀² + 4 n^{-1/2} vcModulusDeviation (2A) v η₀ 1 n s ≤ η²` of
`measureReal_netRadius_gt_le` holds for every sufficiently large `n` (the deviation level is
bounded in `n ≥ 1`). -/
theorem exists_nat_netRadius_condition (A v : ℝ) {η₀ s η : ℝ} (hη₀ : 0 < η₀) (hs : 0 ≤ s)
    (hlt : η₀ ^ 2 < η ^ 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s ≤ η ^ 2 := by
  set φ := vcModulusPhi (2 * A) v η₀ with hφdef
  have hφ : 0 ≤ φ := vcModulusPhi_nonneg _ _ hη₀.le
  set B₁ := 4 * φ * (1 + 8 * φ / ((η₀ / 2) ^ 2 * 1 * 1)) * 1 with hB₁
  set w₁ := (η₀ / 2 * 1) ^ 2 + 2 * 2 * 1 * B₁ with hw₁
  set D₁ := B₁ + (√(2 * s * w₁) + 2 * s / (3 * 1)) with hD₁
  set gap := η ^ 2 - η₀ ^ 2 with hgapdef
  have hgap : 0 < gap := by rw [hgapdef]; linarith
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hD0 : 0 ≤ D₁ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * D₁ / gap) ^ 2)
  refine ⟨N, fun n hNn hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hr0 : 0 < √(n : ℝ) := by linarith
  have hinv : (√(n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hB : vcModulusBound (2 * A) v η₀ 1 n ≤ B₁ := by
    unfold vcModulusBound
    rw [← hφdef, hB₁]
    gcongr
  have hB0 : 0 ≤ vcModulusBound (2 * A) v η₀ 1 n := vcModulusBound_nonneg _ _ hη₀.le zero_le_one n
  have hw : vcModulusVarProxy (2 * A) v η₀ 1 n ≤ w₁ := by
    unfold vcModulusVarProxy
    have : 2 * 2 * (√(n : ℝ))⁻¹ * vcModulusBound (2 * A) v η₀ 1 n ≤ 2 * 2 * 1 * B₁ := by
      gcongr
    linarith
  have hD : vcModulusDeviation (2 * A) v η₀ 1 n s ≤ D₁ := by
    unfold vcModulusDeviation
    rw [hD₁]
    gcongr
  have hNn' : (4 * D₁ / gap) ^ 2 < n := lt_of_lt_of_le hN (by exact_mod_cast hNn)
  have hsq : 4 * D₁ / gap < √(n : ℝ) := (Real.lt_sqrt (by positivity)).2 hNn'
  have h4 : 4 * D₁ < gap * √(n : ℝ) := by rw [div_lt_iff₀ hgap] at hsq; linarith
  have h5 : 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s ≤
      4 * (√(n : ℝ))⁻¹ * D₁ := by gcongr
  have h6 : 4 * (√(n : ℝ))⁻¹ * D₁ ≤ gap := by
    rw [mul_comm 4, mul_assoc, inv_mul_le_iff₀ hr0]
    linarith
  linarith

end Packing

/-! ### The unconditional coupling for the multiplier bootstrap -/

section Coupling

universe w

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Coupling for the supremum of the multiplier bootstrap process, bounded VC-type classes,
unconditional** (the library's form of [CCK16], Theorem 2.2, p. 3637, with (15), (17) and
Step 2, pp. 3641–3643). On the canonical space `multiplierSpace μ n` (data `y ∼ μⁿ`, multipliers
`e ∼ N(0, Iₙ)`, a uniform `U`, independent), let `Zᵉ = sup_t (c t + 𝔾ₙᵉ f_t)` for a countable
class of measurable functions with `|f_t| ≤ b`, `b > 0`, VC type with the constant envelope `b`
and constants `A, v ≥ 0`. Let the net `τ` (projection `pr`) have `L₂(μ)` radius `b η₀`,
`0 < η₀ ≤ 1`, with `|c t − c (τ (pr t))| ≤ ε`, and let `G`, `B`, `D'`, `r₂`, `ρ₂` be as in
`CCKMultiplierCoupling.exists_multiplierSup_coupled`. For `0 < η ≤ b` and `s ≥ 0` with
`b² (η₀² + 4 n^{-1/2} vcModulusDeviation (2A) v η₀ 1 n s) ≤ η²`, `x ≥ 0`, `u₁, u₂ ≥ 0`,
`δ > 0`, there is a measurable `W` such that `(y, W)` has law `μⁿ ⊗ Law(Z̃)`,
`Z̃ = sup_t (c t + G t)` (so `W` is independent of the data and `W =ᵈ|X₁ⁿ Z̃`), and
`P(|Zᵉ − W| > 2ε + K₀ η (√(log (1 + A^v)) + √(v log (b/η)) + 2√v) + x + r₂ + δ)`
`  ≤ C ℓ (u₁ + 2b u₂)/δ² + exp(−x²/(2η²)) + ρ₂ + 2p² exp(−n u₁²/(2b⁴))`
`    + 2p exp(−n u₂²/(2b²)) + e^{−s}`,
`C = gaussCompConst`, `K₀ = subGaussianConst`, `ℓ = max(1, log p)`. Every term is explicit; no
data event is left as a hypothesis.

Deviations from [CCK16]: bounded classes in place of envelopes in `L^q`; the net and its radius
are inputs; the error is in terms of free parameters (with `u₁ ≍ b² √(log(p/γ)/n)`,
`u₂ ≍ b √(log(p/γ)/n)`, `x ≍ η √(log (1/γ))`, `s = log (1/γ)` every probability term is
`≲ γ`), not the rate `δₙ⁽²⁾` (for the rate form see
`CCKBootstrapRates.exists_multiplierSup_coupled_rate`).
Non-vacuity: `exists_multiplierSup_coupled_of_isVCType_example`. -/
theorem exists_multiplierSup_coupled_of_isVCType [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {b : ℝ} (hb0 : 0 < b) (hb : ∀ t x, |f t x| ≤ b)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) (fun _ => b) A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * η₀))
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η) (hηb : η ≤ b)
    (hηs : b ^ 2 * (η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s)
      ≤ η ^ 2)
    {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | 2 * ε
          + ((subGaussianConst.{0, w} : ℝ)
            * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (b / η)) + 2 * √v)) + x)
          + r₂ + δ < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        ≤ gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ ^ 2
            + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂
          + ((p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (b ^ 2) ^ 2)))
            + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * b ^ 2)))
            + Real.exp (-s)) := by
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_multiplierSup_coupled_of_packing (μ := μ) hfm hb0.le hb
    hc B hB hGm hGlaw hZ hD' hr₂ hρ₂ hη (K := A ^ v) (c' := v) (R := b)
    (Real.rpow_nonneg hA v) hv hηb
    (fun y u hu hub => packing_le_of_isVCType_const hb0 hA hVC hn y u hu hub) hx hn hu₁ hu₂ hδ
  refine ⟨W, hW, hlaw, hbad.trans ?_⟩
  have : Nonempty T := ⟨τ 0⟩
  have hrad := measureReal_netRadius_gt_le_of_abs_le (μ := μ) hfm hb0 hb hA hv hVC hη₀ hη₀1
    hnet hn hs hη.le hηs
  linarith

end Coupling

/-- **Non-vacuity of `exists_multiplierSup_coupled_of_isVCType`**: for any standard Borel `S`
and law `μ`, the hypotheses hold for the one-point index set with the constant function
`f = 1` (VC type by `CCKModuli.exists_isVCType_singleton`), `b = 1`, `c = 0`, `B = 0`, `G = 0`,
`η₀ = 1/2`, `η = 1`, `s = 0`, `x = 0`, `u₁ = u₂ = 0`, `δ = 1`, once `n` is large enough
(`exists_nat_netRadius_condition`). The example shows that the hypotheses, in particular the
net-radius condition, are consistent; its conclusion is degenerate (`Zᵉ = 0`, and the right
side is at least `1`). A contentful example (an infinite VC-type class, a nondegenerate
Gaussian limit and an explicit rate, for all large `n`) is
`CCKBootstrapRateExample.exists_multiplierSup_coupled_rate_example`, through the rate form
`CCKBootstrapRates.exists_multiplierSup_coupled_rate`. -/
theorem exists_multiplierSup_coupled_of_isVCType_example {S : Type} [MeasurableSpace S]
    [StandardBorelSpace S] (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ A v : ℝ, ∃ n : ℕ, 0 < n ∧
      ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
        (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
          = (Measure.pi fun _ : Fin n => μ).prod
              ((Measure.dirac ()).map fun _ : Unit => shiftedSup (fun _ : Unit => (0 : ℝ))
                (fun _ => 0)) ∧
        (multiplierSpace μ n).real {ω | 2 * 0
            + ((subGaussianConst.{0, 0} : ℝ)
              * (1 * (√(Real.log (1 + A ^ v)) + √(v * Real.log (1 / 1)) + 2 * √v)) + 0)
            + 0 + 1 < |shiftedSup (fun _ : Unit => (0 : ℝ))
              (fun t => multiplierProc ω.1.1 (fun _ _ => (1 : ℝ)) t ω.1.2) - W ω|}
          ≤ gaussCompConst * max 1 (Real.log (1 : ℕ)) * (0 + 2 * 1 * 0) / 1 ^ 2
              + Real.exp (-(0 ^ 2 / (2 * 1 ^ 2))) + 0
            + (((1 : ℕ) : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * 0 ^ 2) / (2 * (1 ^ 2) ^ 2)))
              + ((1 : ℕ) : ℝ) * (2 * Real.exp (-((n : ℝ) * 0 ^ 2) / (2 * 1 ^ 2)))
              + Real.exp (-0)) := by
  obtain ⟨A, v, hA, hv, hVC⟩ := exists_isVCType_singleton
  have hVC1 : IsVCType (range fun (_ : Unit) (_ : S) => (1 : ℝ)) (fun _ => 1) A v := by
    rw [range_const]
    exact hVC (fun _ : S => (1 : ℝ)) measurable_const fun _ => zero_le_one
  obtain ⟨N, hN⟩ := exists_nat_netRadius_condition A v (η₀ := 1 / 2) (s := 0) (η := 1)
    (by norm_num) le_rfl (by norm_num)
  refine ⟨A, v, N + 1, Nat.succ_pos N, ?_⟩
  exact exists_multiplierSup_coupled_of_isVCType (p := 1) (T := Unit) (Q := Measure.dirac ())
    (κ := Fin 1) (μ := μ) (f := fun _ _ => (1 : ℝ)) (fun _ => measurable_const) one_pos
    (fun _ _ => by simp) hA.le hv.le hVC1 (c := fun _ => 0) (τ := fun _ => ()) (pr := fun _ => 0)
    (ε := 0) (fun _ => by simp) 0 (fun j k => by simp) (G := fun _ _ => 0) aemeasurable_const
    (by simp only [Matrix.zero_mulVec, Measure.map_const]; simp; rfl) aemeasurable_const
    (D' := fun _ => 0) (fun _ _ => by simp) le_rfl (by simp) (η₀ := 1 / 2) (by norm_num)
    (by norm_num) (fun _ => by simp) le_rfl one_pos le_rfl
    (by simpa using hN (N + 1) (Nat.le_succ N) (Nat.succ_pos N))
    le_rfl (Nat.succ_pos N) le_rfl le_rfl one_pos

end CCKDataEvents
end EmpiricalProcess
