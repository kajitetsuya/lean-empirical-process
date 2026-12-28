/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodCounterexamples
import EmpiricalProcess.Statistics.DeltaMethodGaussian
import EmpiricalProcess.Probability.BrownianContinuous
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# Integrals of Gaussian processes and Problem 3.10.3

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10,
Problem 3.10.3 (p. 545): if `𝔾_G` is a `G`-Brownian bridge indexed by the half-lines
`(−∞, t]`, then `−∫ 𝔾_G dF ∼ 𝔾_G(F)`, where the right side is a `G`-Brownian bridge indexed by the
single function `F` (a centered normal variable with variance `var_G F(Y)`).

## Setting

A `G`-Brownian bridge indexed by the half-lines is a centered Gaussian process `(Z_t)_{t ∈ ℝ}`
with covariance `G(s ∧ t) − G(s) G(t)` (`G(t) = ν(−∞, t]`). The integral `∫ Z_t dF(t)` is the
pathwise integral, for which `(t, ω) ↦ Z_t(ω)` is assumed jointly measurable.

## Main declarations

* `hasGaussianLaw_integral_of_isGaussianProcess`: for a Gaussian process `(Z_s)_{s ∈ S}` with
  jointly measurable paths, integrable for almost every `ω` with respect to a probability
  measure `μ` on `S`, the pathwise integral `∫ Z_s dμ(s)` has a Gaussian law. Proof: by the
  strong law of large numbers on `(S^ℕ, μ^ℕ)` and Fubini's theorem there is one sequence
  `(s_i)` such that `n⁻¹ ∑_{i < n} Z_{s_i} → ∫ Z dμ` almost surely; the averages are Gaussian
  and almost sure limits of Gaussian variables are Gaussian (`hasGaussianLaw_of_tendsto_ae`).
* **Problem 3.10.3, corrected**: `map_neg_integral_brownianBridge`: the law of `−∫ Z dF` is
  `N(0, var_G F(Y−))` with `F(y−) = F(−∞, y)`, the law of `𝔾_G(F(·−))`. For `F` without atoms in
  common with `G` this is `N(0, var_G F(Y))`, the law of the book's `𝔾_G(F)`.
* **Book error**: `map_neg_integral_brownianBridge_ne_of_common_atom`: for `F = δ₀` and
  `G = (δ₀ + δ₁)/2` the law of `−∫ Z dF` is `N(0, 1/4)`, while `𝔾_G(F)` has variance
  `var_G F(Y) = 0`. This is the error of Problem 3.10.2 carried through the hint, not a
  separate error: `Var(−∫ Z dF) = ∫∫ (G(s ∧ t) − G(s)G(t)) dF(s) dF(t)` is the left side of
  Problem 3.10.2, which equals `var_G F(Y−)`, not the book's `var_G F(Y)`.
* `exists_brownianBridge_halfLines`: a `G`-Brownian bridge indexed by the half-lines with jointly
  measurable paths exists for every `G` (non-vacuity).

## Deviations

* `𝔾_G(F)` is identified with its law `N(0, var_G F(Y))`; the corrected statement compares
  laws on `ℝ`.
* Joint measurability of the paths, `(t, ω) ↦ Z_t(ω)`, is a hypothesis (the book's integral is
  pathwise and leaves it implicit); integrability of the paths is derived from the covariance.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal

/-! ### The integral of a Gaussian process is Gaussian -/

section GaussianIntegral

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure S}
  [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P] {Z : S → Ω → ℝ}

/-- **The pathwise integral of a Gaussian process is Gaussian**: if `(Z_s)_{s ∈ S}` is a Gaussian
process with jointly measurable paths, integrable with respect to the probability measure `μ`
for almost every `ω`, then `ω ↦ ∫ Z_s(ω) dμ(s)` has a Gaussian law. -/
theorem hasGaussianLaw_integral_of_isGaussianProcess (hZ : IsGaussianProcess Z P)
    (hZm : Measurable fun p : S × Ω => Z p.1 p.2)
    (hint : ∀ᵐ ω ∂P, Integrable (fun s => Z s ω) μ) :
    HasGaussianLaw (fun ω => ∫ s, Z s ω ∂μ) P := by
  set μN : Measure (ℕ → S) := Measure.infinitePi fun _ => μ
  set g : Ω → ℝ := fun ω => ∫ s, Z s ω ∂μ
  have hg : Measurable g := (hZm.stronglyMeasurable.integral_prod_left (μ := μ)).measurable
  set A : ℕ → Ω × (ℕ → S) → ℝ := fun n p => (n : ℝ)⁻¹ * ∑ i ∈ range n, Z (p.2 i) p.1
  have hAm : ∀ n, Measurable (A n) := fun n =>
    measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ =>
      hZm.comp (f := fun p : Ω × (ℕ → S) => (p.2 i, p.1))
        (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst))
  have hfm : ∀ ω, Measurable fun s => Z s ω := fun ω =>
    hZm.comp (f := fun s => (s, ω)) (measurable_id.prodMk measurable_const)
  -- the strong law for each fixed `ω`
  have h1 : ∀ᵐ ω ∂P, ∀ᵐ τ ∂μN, Tendsto (fun n => A n (ω, τ)) atTop (𝓝 (g ω)) := by
    filter_upwards [hint] with ω hω
    have hev : ∀ i, μN.map (fun τ : ℕ → S => τ i) = μ := fun i => Measure.infinitePi_map_eval _ i
    have hXm : ∀ i, Measurable fun τ : ℕ → S => Z (τ i) ω := fun i =>
      (hfm ω).comp (measurable_pi_apply i)
    have hint0 : Integrable (fun τ : ℕ → S => Z (τ 0) ω) μN := by
      have := (integrable_map_measure (hfm ω).aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).1 (by rw [hev 0]; exact hω)
      exact this
    have hind : iIndepFun (fun i (τ : ℕ → S) => Z (τ i) ω) μN :=
      iIndepFun_infinitePi (X := fun _ s => Z s ω) fun _ => hfm ω
    have hident : ∀ i, IdentDistrib (fun τ : ℕ → S => Z (τ i) ω)
        (fun τ : ℕ → S => Z (τ 0) ω) μN μN := fun i =>
      { aemeasurable_fst := (hXm i).aemeasurable
        aemeasurable_snd := (hXm 0).aemeasurable
        map_eq := by
          rw [show (fun τ : ℕ → S => Z (τ i) ω) = (fun s => Z s ω) ∘ fun τ => τ i from rfl,
            show (fun τ : ℕ → S => Z (τ 0) ω) = (fun s => Z s ω) ∘ fun τ => τ 0 from rfl,
            ← Measure.map_map (hfm ω) (measurable_pi_apply i),
            ← Measure.map_map (hfm ω) (measurable_pi_apply 0), hev i, hev 0] }
    have hslln := strong_law_ae (μ := μN) (fun i (τ : ℕ → S) => Z (τ i) ω) hint0
      (fun i j hij => hind.indepFun hij) hident
    have hmean : μN[fun τ : ℕ → S => Z (τ 0) ω] = g ω := by
      have := integral_map (μ := μN) (φ := fun τ : ℕ → S => τ 0) (f := fun s => Z s ω)
        (measurable_pi_apply 0).aemeasurable (by rw [hev 0]; exact (hfm ω).aestronglyMeasurable)
      rw [hev 0] at this
      exact this.symm
    filter_upwards [hslln] with τ hτ
    rw [← hmean]
    simpa [A, smul_eq_mul] using hτ
  -- Fubini: one sequence works for almost every `ω`
  have hmeas : MeasurableSet {p : Ω × (ℕ → S) |
      Tendsto (fun n => A n (p.1, p.2)) atTop (𝓝 (g p.1))} := by
    have : {p : Ω × (ℕ → S) | Tendsto (fun n => A n (p.1, p.2)) atTop (𝓝 (g p.1))} =
        {p | Tendsto (fun n => A n p - g p.1) atTop (𝓝 0)} := by
      ext p
      simp only [mem_ofPred_eq]
      exact tendsto_sub_nhds_zero_iff.symm
    rw [this]
    exact measurableSet_tendsto _ fun n => (hAm n).sub (hg.comp measurable_fst)
  obtain ⟨τ₀, hτ₀⟩ := ((Measure.ae_ae_comm hmeas).1 h1).exists
  -- the averages are Gaussian
  have hY : ∀ n, HasGaussianLaw (fun ω => A n (ω, τ₀)) P := by
    intro n
    have hs := (hZ.comp_right τ₀).hasGaussianLaw_fun_sum (I := range n)
    have := hs.smul (n : ℝ)⁻¹
    convert this using 1
    funext ω
    simp [A, Function.comp_apply, smul_eq_mul]
  exact hasGaussianLaw_of_tendsto_ae hY hτ₀

end GaussianIntegral

/-! ### Problem 3.10.3 -/

section BrownianBridgeIntegral

/-- The covariance kernel `G(s ∧ t) − G(s) G(t)` of a `G`-Brownian bridge indexed by the
half-lines, `G(t) = ν(−∞, t]`. -/
noncomputable def bridgeKernel (ν : Measure ℝ) (s t : ℝ) : ℝ :=
  ν.real (Iic (min s t)) - ν.real (Iic s) * ν.real (Iic t)

theorem bridgeKernel_comm (ν : Measure ℝ) (s t : ℝ) : bridgeKernel ν s t = bridgeKernel ν t s := by
  simp only [bridgeKernel, min_comm, mul_comm]

theorem bridgeKernel_self_mem_Icc (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ) :
    bridgeKernel ν s s ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ν.real (Iic s) := measureReal_nonneg
  have h1 : ν.real (Iic s) ≤ 1 := measureReal_le_one
  simp only [bridgeKernel, min_self]
  constructor <;> nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A function of the second coordinate that is integrable is integrable on `μ.prod P` for a
probability measure `μ`. -/
private theorem integrable_comp_snd {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun p : S × Ω => f p.2) (μ.prod P) := by
  have := (integrable_const (1 : ℝ) (μ := μ)).mul_prod hf
  simpa using this

/-- **Problem 3.10.3, corrected** (p. 545): let `Z` be a `G`-Brownian bridge indexed by the
half-lines (a centered Gaussian process with covariance `G(s ∧ t) − G(s) G(t)`, `G(t) = ν(−∞, t]`)
with jointly measurable paths, and `F` (law `μ`) a distribution function. Then `−∫ Z dF` is
`N(0, var_G F(Y−))`, `F(y−) = μ(−∞, y)`: the law of the `G`-Brownian bridge indexed by the single
function `F(·−)`. The book's `𝔾_G(F)` has variance `var_G F(Y)`; the two agree when `F` is
continuous (`integral_integral_measureReal_Iic_min_sub_of_noAtoms`), and differ in general
(`map_neg_integral_brownianBridge_ne_of_common_atom`). -/
theorem map_neg_integral_brownianBridge (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {Z : ℝ → Ω → ℝ} (hZ : IsCenteredGaussianProcess Z (bridgeKernel ν) P)
    (hZm : Measurable fun p : ℝ × Ω => Z p.1 p.2) :
    P.map (fun ω => -∫ t, Z t ω ∂μ) =
      gaussianReal 0 (Var[fun y => μ.real (Iio y); ν]).toNNReal := by
  have hL2 : ∀ s, MemLp (Z s) 2 P := fun s => (hZ.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hcov : ∀ s t, ∫ ω, Z s ω * Z t ω ∂P = bridgeKernel ν s t := fun s t => by
    have h := covariance_eq_sub (hL2 s) (hL2 t)
    rw [hZ.covariance_eq, hZ.integral_eq_zero, hZ.integral_eq_zero, mul_zero, sub_zero] at h
    rw [h]; rfl
  have hZm2 : Measurable fun p : ℝ × Ω => Z p.1 p.2 ^ 2 := hZm.pow_const 2
  -- square integrability of the paths on `μ ⊗ P`
  have hsq : Integrable (fun p : ℝ × Ω => Z p.1 p.2 ^ 2) (μ.prod P) := by
    refine (integrable_prod_iff hZm2.aestronglyMeasurable).2 ⟨Eventually.of_forall fun s =>
      (hL2 s).integrable_sq, ?_⟩
    refine Integrable.of_bound
      ((hZm2.norm.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable) 1
      (Eventually.of_forall fun s => ?_)
    have : ∫ ω, ‖Z s ω ^ 2‖ ∂P = bridgeKernel ν s s := by
      rw [← hcov s s]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs, pow_two]
      exact abs_mul_self _
    rw [Real.norm_eq_abs, this, abs_of_nonneg (bridgeKernel_self_mem_Icc ν s).1]
    exact (bridgeKernel_self_mem_Icc ν s).2
  have hint1 : Integrable (fun p : ℝ × Ω => Z p.1 p.2) (μ.prod P) := by
    refine (hsq.add (integrable_const 1)).mono' hZm.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have := abs_nonneg (Z p.1 p.2)
    nlinarith [sq_abs (Z p.1 p.2)]
  have hint : ∀ᵐ ω ∂P, Integrable (fun s => Z s ω) μ := hint1.prod_left_ae
  have hG := hasGaussianLaw_integral_of_isGaussianProcess hZ.isGaussianProcess hZm hint
  set g : Ω → ℝ := fun ω => ∫ s, Z s ω ∂μ with hgdef
  have hgL2 : MemLp g 2 P := hG.memLp_two
  have hgm : Measurable g := (hZm.stronglyMeasurable.integral_prod_left (μ := μ)).measurable
  -- the mean
  have hmean : P[g] = 0 := by
    have := integral_integral_swap (μ := μ) (ν := P) (f := fun s ω => Z s ω) hint1
    rw [hgdef, ← this]
    simp [hZ.integral_eq_zero]
  -- the cross moments `E[Z_t g] = ∫ K(s, t) dμ(s)`
  have hcross : ∀ t, ∫ ω, Z t ω * g ω ∂P = ∫ s, bridgeKernel ν s t ∂μ := by
    intro t
    have hprod : Integrable (fun p : ℝ × Ω => Z t p.2 * Z p.1 p.2) (μ.prod P) := by
      refine ((integrable_comp_snd (μ := μ) (hL2 t).integrable_sq).add hsq).mono'
        ((hZm.comp (f := fun p : ℝ × Ω => (t, p.2))
          (measurable_const.prodMk measurable_snd)).mul hZm).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      nlinarith [sq_abs (Z t p.2), sq_abs (Z p.1 p.2), abs_nonneg (Z t p.2),
        abs_nonneg (Z p.1 p.2), sq_nonneg (|Z t p.2| - |Z p.1 p.2|)]
    have e1 : ∫ ω, Z t ω * g ω ∂P = ∫ ω, ∫ s, Z t ω * Z s ω ∂μ ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hgdef]
      rw [integral_const_mul]
    rw [e1, ← integral_integral_swap (f := fun s ω => Z t ω * Z s ω) hprod]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    rw [← bridgeKernel_comm, ← hcov t s]
  -- the second moment
  have hsecond : ∫ ω, g ω * g ω ∂P = ∫ s, ∫ t, bridgeKernel ν s t ∂μ ∂μ := by
    have hprod : Integrable (fun p : ℝ × Ω => Z p.1 p.2 * g p.2) (μ.prod P) := by
      refine (hsq.add (integrable_comp_snd (μ := μ) hgL2.integrable_sq)).mono'
        (hZm.mul (hgm.comp measurable_snd)).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      nlinarith [sq_abs (Z p.1 p.2), sq_abs (g p.2), abs_nonneg (Z p.1 p.2),
        abs_nonneg (g p.2), sq_nonneg (|Z p.1 p.2| - |g p.2|)]
    have e1 : ∫ ω, g ω * g ω ∂P = ∫ ω, ∫ t, Z t ω * g ω ∂μ ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hgdef]
      rw [integral_mul_const]
    rw [e1, ← integral_integral_swap (f := fun t ω => Z t ω * g ω) hprod]
    simp_rw [hcross]
    exact integral_congr_ae (Eventually.of_forall fun t =>
      integral_congr_ae (Eventually.of_forall fun s => bridgeKernel_comm ν s t))
  have hvar : Var[g; P] = Var[fun y => μ.real (Iio y); ν] := by
    rw [variance_eq_sub hgL2, hmean, ← integral_integral_measureReal_Iic_min_sub μ ν]
    simp only [Pi.pow_apply, pow_two]
    rw [hsecond, mul_zero, sub_zero]
    rfl
  have hmap := hG.map_eq_gaussianReal
  rw [hmean, hvar] at hmap
  have hneg : P.map (fun ω => -g ω) = (P.map g).map (fun x => -x) :=
    (Measure.map_map measurable_neg hgm).symm
  rw [hneg, hmap, gaussianReal_map_neg, neg_zero]

/-- **Existence of a `G`-Brownian bridge indexed by the half-lines** with jointly measurable
paths, for every `G`: `Z_t = 𝕌(G(t))` for a standard Brownian bridge `𝕌` with continuous
paths. -/
theorem exists_brownianBridge_halfLines (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsCenteredGaussianProcess Z (bridgeKernel ν) P ∧
      Measurable fun p : ℝ × Ω => Z p.1 p.2 := by
  obtain ⟨Ω, _, P, X, hP, hXm, hXc, -, hX⟩ := exists_brownianBridge_zero
  have hmono : Monotone fun t : ℝ => ν.real (Iic t) := fun a b hab =>
    measureReal_mono (Iic_subset_Iic.2 hab)
  set e : ℝ → Icc (0 : ℝ) 1 := fun t => ⟨ν.real (Iic t), measureReal_nonneg, measureReal_le_one⟩
  have he : Measurable e := hmono.measurable.subtype_mk
  have hZ := hX.comp_right e
  refine ⟨Ω, inferInstance, P, fun t => X (e t), hP,
    ⟨hZ.isGaussianProcess, hZ.integral_eq_zero, fun s t => ?_⟩, ?_⟩
  · rw [hZ.covariance_eq s t]
    simp only [e, bridgeKernel, hmono.map_min]
  · have hU : Measurable (Function.uncurry X) :=
      measurable_uncurry_of_continuous_of_measurable (fun ω => hXc ω) hXm
    exact hU.comp (f := fun p : ℝ × Ω => (e p.1, p.2)) ((he.comp measurable_fst).prodMk
      measurable_snd)

/-- **Book error in Problem 3.10.3** (p. 545): for `F = δ₀` and `G = (δ₀ + δ₁)/2` (atoms in
common), `−∫ 𝔾_G dF = −𝔾_G(0)` is `N(0, 1/4)`, whereas the book's `𝔾_G(F)` has variance
`∫ F² dG − (∫ F dG)² = 0`; the two laws differ. -/
theorem map_neg_integral_brownianBridge_ne_of_common_atom {Z : ℝ → Ω → ℝ}
    (hZ : IsCenteredGaussianProcess Z (bridgeKernel (twoPointLaw (1 / 2) 0 1)) P)
    (hZm : Measurable fun p : ℝ × Ω => Z p.1 p.2) :
    P.map (fun ω => -∫ t, Z t ω ∂Measure.dirac 0) = gaussianReal 0 (1 / 4 : ℝ).toNNReal ∧
      ∫ y, cdf (Measure.dirac 0) y ^ 2 ∂twoPointLaw (1 / 2) 0 1 -
        (∫ y, cdf (Measure.dirac 0) y ∂twoPointLaw (1 / 2) 0 1) ^ 2 = 0 ∧
      gaussianReal 0 (1 / 4 : ℝ).toNNReal ≠ gaussianReal 0 0 := by
  have hQ := isProbabilityMeasure_twoPointLaw (p := 1 / 2) (by norm_num) (by norm_num) 0 1
  obtain ⟨h1, h2⟩ := integral_integral_measureReal_Iic_min_sub_ne_cdf_example
  rw [integral_integral_measureReal_Iic_min_sub] at h1
  refine ⟨?_, h2, fun h => ?_⟩
  · rw [map_neg_integral_brownianBridge _ _ hZ hZm, h1]
  · have := congrArg (fun m : Measure ℝ => Var[id; m]) h
    simp only [variance_id_gaussianReal] at this
    have h4 : ((1 / 4 : ℝ).toNNReal : ℝ) = 0 := by rw [this]; rfl
    rw [Real.coe_toNNReal _ (by norm_num)] at h4
    norm_num at h4

/-- Non-vacuity of Problem 3.10.3: a `G`-Brownian bridge with jointly measurable paths exists for
`G = (δ₀ + δ₁)/2`, and for it `−∫ 𝔾_G dδ₀` is `N(0, 1/4)`. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ → Ω → ℝ),
    IsProbabilityMeasure P ∧
      P.map (fun ω => -∫ t, Z t ω ∂Measure.dirac 0) = gaussianReal 0 (1 / 4 : ℝ).toNNReal := by
  have hQ := isProbabilityMeasure_twoPointLaw (p := 1 / 2) (by norm_num) (by norm_num) 0 1
  obtain ⟨Ω, _, P, Z, hP, hZ, hZm⟩ := exists_brownianBridge_halfLines (twoPointLaw (1 / 2) 0 1)
  exact ⟨Ω, inferInstance, P, Z, hP, (map_neg_integral_brownianBridge_ne_of_common_atom hZ hZm).1⟩

end BrownianBridgeIntegral

end EmpiricalProcess
