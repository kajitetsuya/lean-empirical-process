/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootExamplesBM
import EmpiricalProcess.Literature.CubeRootExamplesBootstrapBM
import EmpiricalProcess.Donsker.GlivenkoCantelliNecessity
import EmpiricalProcess.Maximal.UniformEntropy

/-!
# Cattaneo, Jansson and Nagasawa (2020): Pollard's maximal inequality for the ERM classes

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, displays (9) and (10) (p. 2210), for
the empirical risk minimization example of Section 4.4 (p. 2214; Supplemental Material,
Section A.5, pp. 24–25).

The proofs of displays (9) and (10) for this example use a maximal inequality for the
empirical process and for the bootstrap empirical process indexed by the classes
`{m(·, θ) : θ ∈ Θ}` and `𝒟^δ = {m(·, θ) − m(·, θ₀) : |θ − θ₀| < δ}` (D. Pollard, *Asymptotics
via empirical processes*, Statist. Sci. 4 (1989), 341–354, Theorem 4.2, as used in the
Supplemental Material, pp. 1, 4–5). Here these inequalities are proved from the library's
uniform-entropy maximal inequality (van der Vaart and Wellner (2023), *Weak Convergence and
Empirical Processes*, 2nd ed., Theorem 2.14.1, p. 330: `E*‖𝔾ₙ‖_𝓕 ≲ J(1, 𝓕 | F) ‖F‖_{P,2}`) and
the VC property of the classes (Theorem 2.6.7, p. 206). For the bootstrap the inequality is
applied conditionally on the data to `n` i.i.d. draws from the empirical measure `ℙₙ`, then
integrated over the data with Jensen's inequality `E ‖F‖_{ℙₙ,2} ≤ ‖F‖_{P,2}`.

The suprema over uncountable parameter sets reduce to countable ones: `1(x < θ)` is left
continuous in `θ`, and every point of a set `U ⊆ ℝ` is the limit from the left of a sequence
from a countable subset of `U` (`exists_countable_leftApprox`). The countable suprema are
measurable, so the outer expectations are bounded by ordinary expectations and Tonelli's
theorem applies on `Pⁿ ⊗` (Efron's resampling measure).

## Main declarations

* `iSup_le_empiricalSup_of_approx`: the reduction of a supremum over a pointwise separable
  family (indexed by any type) to a supremum over a countable subclass.
* `outerLIntegral_iSup_le_uniformEntropy_of_approx`,
  `outerLIntegral_iSup_boot_le_uniformEntropy_of_approx`: Theorem 2.14.1 for a pointwise
  separable family, for the sample and conditionally for the bootstrap sample.
* `card_le_two_of_shatters_subgraph_range_ermCrit`, `exists_uniformEntropyIntegral_ermCrit_le`:
  the VC property of `{m(·, θ) : θ ∈ ℝ}` and a common uniform entropy bound for this class and
  the classes `𝒟^δ`.
* `exists_pollard_ermCrit`: **Pollard's maximal inequality for the ERM classes**, all four
  forms (sample and bootstrap, global and localized), with one universal constant, for every law
  `P` of `z` and every `n ≥ 1`.
* `weakConv_ermEstimator_argmax_of_conditions`: display (9) for empirical risk minimization
  under the primitive conditions only.
* `weakConv_ermExample_argmax_unconditional`,
  `condWeakConvOuterProb_ermExample_bootstrap_argmax_unconditional`: displays (9) and (10) for
  the concrete model `ermExample`, with no hypotheses.

## Literature input

None. The book results used (Theorems 2.6.7 and 2.14.1) are proved in the library, in the
library's form of the uniform entropy integral (packing numbers, `ψ₂⁻¹`, upper limit `2`).

## Deviations

* The constant is not computed: it is `2 (1 + K j)` with `K` the library's universal Rademacher
  constant and `j` a bound on the uniform entropy integrals coming from Theorem 2.6.7.
* The bounds hold for every probability law `P` of `z = (y, x)` and every `n ≥ 1`, not only
  eventually; the theorems of displays (9) and (10) only need them eventually.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Theorem 2.14.1 for pointwise separable families -/

section General

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*}

/-- `n⁻¹ ∑ᵢ (aᵢ − c) = n⁻¹ ∑ᵢ aᵢ − c` for `n ≥ 1`. -/
private theorem inv_mul_sum_sub_const_of_pos {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (c : ℝ) :
    (n : ℝ)⁻¹ * ∑ i, (a i - c) = (n : ℝ)⁻¹ * ∑ i, a i - c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-- **Reduction of a supremum to a countable one**: if every `g_t`, `t ∈ U`, is the pointwise
limit of `g_{u_k}` with `u_k ∈ S ⊆ U`, and `|g_t| ≤ F` with `F` integrable, then
`sup_{t ∈ U} |ℙₙ g_t − Q g_t| ≤ ‖ℙₙ − Q‖_{g(S)}` (dominated convergence for `Q g_{u_k}`).

**Non-vacuity.** Used for the ERM criterion in
`outerLIntegral_iSup_le_uniformEntropy_of_approx` and its bootstrap version, instantiated in
`exists_pollard_ermCrit`. -/
theorem iSup_le_empiricalSup_of_approx (Q : Measure 𝒳) {g : T → 𝒳 → ℝ} {U S : Set T}
    (hgm : ∀ t ∈ U, Measurable (g t)) (hSU : S ⊆ U)
    (happrox : ∀ t ∈ U, ∃ u : ℕ → T, (∀ k, u k ∈ S) ∧
      ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g t z)))
    {F : 𝒳 → ℝ} (hFi : Integrable F Q) (hgF : ∀ t ∈ U, ∀ z, |g t z| ≤ F z)
    {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳) :
    ⨆ t ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, g t (x i) - ∫ z, g t z ∂Q| ≤
      empiricalSup Q (g '' S) n x := by
  refine iSup₂_le fun t ht => ?_
  obtain ⟨u, huS, hu⟩ := happrox t ht
  have hle : ∀ k, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, g (u k) (x i) - ∫ z, g (u k) z ∂Q| ≤
      empiricalSup Q (g '' S) n x := by
    intro k
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun f (_ : f ∈ g '' S) =>
      ‖(n : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ y, f y ∂Q)‖ₑ) (g (u k)) (mem_image_of_mem g (huS k)))
    rw [Real.eNorm_eq_ofReal_abs, inv_mul_sum_sub_const_of_pos hn]
  have hint : Tendsto (fun k => ∫ z, g (u k) z ∂Q) atTop (𝓝 (∫ z, g t z ∂Q)) :=
    tendsto_integral_of_dominated_convergence F
      (fun k => (hgm (u k) (hSU (huS k))).aestronglyMeasurable) hFi
      (fun k => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hgF (u k) (hSU (huS k)) z)
      (Eventually.of_forall hu)
  have hsum : Tendsto (fun k => (n : ℝ)⁻¹ * ∑ i, g (u k) (x i)) atTop
      (𝓝 ((n : ℝ)⁻¹ * ∑ i, g t (x i))) :=
    (tendsto_finsetSum _ fun i _ => hu (x i)).const_mul _
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
    ((continuous_abs.tendsto _).comp (hsum.sub hint))
  exact le_of_tendsto' hlim hle

/-- The library's Theorem 2.14.1 (`lintegral_empiricalSup_le_uniformEntropy`) in the form
`E ‖ℙₙ − Q‖_𝓕 ≤ n^{−1/2} · 2 (1 + K J(2, 𝓕 | F)) ‖F‖_{Q,2}`. -/
theorem lintegral_empiricalSup_le_inv_sqrt_mul (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (hFenv : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, empiricalSup Q 𝓕 n y ∂(Measure.pi fun _ : Fin n => Q) ≤
      (ENNReal.ofReal (Real.sqrt n))⁻¹ *
        (2 * (1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) * eLpNorm F 2 Q) := by
  set c := ENNReal.ofReal (Real.sqrt n)
  have hc0 : c ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ y, empiricalSup Q 𝓕 n y ∂(Measure.pi fun _ : Fin n => Q)
      = ∫⁻ y, c⁻¹ * (c * empiricalSup Q 𝓕 n y) ∂(Measure.pi fun _ : Fin n => Q) := by
        congr 1; funext y; rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    _ = c⁻¹ * ∫⁻ y, c * empiricalSup Q 𝓕 n y ∂(Measure.pi fun _ : Fin n => Q) :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0)
    _ ≤ _ := by gcongr; exact lintegral_empiricalSup_le_uniformEntropy Q hc hm hFm hFenv hn

/-- **Theorem 2.14.1 for a pointwise separable family** (van der Vaart and Wellner 2023,
p. 330, `p = 1`, `θ = 1`, in the library's form): for a family `g_t`, `t ∈ U`, of measurable
functions with a measurable envelope `F`, approximated pointwise from a countable
`S ⊆ U`,
`E* sup_{t ∈ U} |ℙₙ g_t − P g_t| ≤ n^{−1/2} · 2 (1 + K J(2, g(S) | F)) ‖F‖_{P,2}`
with `K = rademacherConst`. The book's `P`-measurability is replaced by the pointwise
approximation, which makes the supremum equal to a countable one. No integrability of `F` is
assumed: if `‖F‖_{P,2} = ∞` the bound is trivial.

**Non-vacuity.** Instantiated for the ERM classes in `outerLIntegral_iSup_ermCrit_le` and
`outerLIntegral_locSup_ermCrit_le`. -/
theorem outerLIntegral_iSup_le_uniformEntropy_of_approx (P : Measure 𝒳)
    [IsProbabilityMeasure P] {g : T → 𝒳 → ℝ} {U S : Set T} (hgm : ∀ t ∈ U, Measurable (g t))
    (hSU : S ⊆ U) (hS : S.Countable)
    (happrox : ∀ t ∈ U, ∃ u : ℕ → T, (∀ k, u k ∈ S) ∧
      ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g t z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hgF : ∀ t ∈ U, ∀ z, |g t z| ≤ F z) {n : ℕ}
    (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => ⨆ t ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, g t (x i) - ∫ z, g t z ∂P|) ≤
      (ENNReal.ofReal (Real.sqrt n))⁻¹ *
        (2 * (1 + rademacherConst * uniformEntropyIntegral (g '' S) F 2) * eLpNorm F 2 P) := by
  have hc : (g '' S).Countable := hS.image g
  have hm : ∀ f ∈ g '' S, Measurable f := by rintro _ ⟨t, ht, rfl⟩; exact hgm t (hSU ht)
  have hFenv : ∀ f ∈ g '' S, ∀ z, |f z| ≤ F z := by
    rintro _ ⟨t, ht, rfl⟩; exact hgF t (hSU ht)
  by_cases hFt : eLpNorm F 2 P = ⊤
  · rw [hFt, ENNReal.mul_top (by positivity),
      ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)]
    exact le_top
  have hFi : Integrable F P :=
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hFt)).integrable one_le_two
  refine (outerLIntegral_le_lintegral (measurable_empiricalSup_of_countable P hc hm n)
    fun x => iSup_le_empiricalSup_of_approx P hgm hSU happrox hFi hgF hn x).trans ?_
  exact lintegral_empiricalSup_le_inv_sqrt_mul P hc hm hFm hFenv hn

/-- **Theorem 2.14.1 for the bootstrap empirical process of a pointwise separable family**:
on `Pⁿ ⊗` (Efron's resampling measure), with the bootstrap sample `X*_j = X_{w_j}`,
`E* sup_{t ∈ U} |ℙ*ₙ g_t − ℙₙ g_t| ≤ n^{−1/2} · 2 (1 + K J(2, g(S) | F)) ‖F‖_{P,2}`.
Conditionally on the data the bootstrap sample is i.i.d. from `ℙₙ`
(`map_efronMeasure`), so Theorem 2.14.1 applies with `P = ℙₙ` and gives the bound with
`‖F‖_{ℙₙ,2}`; integrating over the data, `E ‖F‖_{ℙₙ,2} ≤ ‖F‖_{P,2}` (Jensen). The uniform entropy
integral is a supremum over all empirical measures, so it does not depend on the data.

**Non-vacuity.** Instantiated for the ERM classes in `outerLIntegral_iSup_ermCrit_boot_le` and
`outerLIntegral_locSup_ermCrit_boot_le`. -/
theorem outerLIntegral_iSup_boot_le_uniformEntropy_of_approx (P : Measure 𝒳)
    [IsProbabilityMeasure P] {g : T → 𝒳 → ℝ} {U S : Set T} (hgm : ∀ t ∈ U, Measurable (g t))
    (hSU : S ⊆ U) (hS : S.Countable)
    (happrox : ∀ t ∈ U, ∃ u : ℕ → T, (∀ k, u k ∈ S) ∧
      ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g t z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hgF : ∀ t ∈ U, ∀ z, |g t z| ≤ F z) {n : ℕ}
    (hn : 0 < n) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => ⨆ t ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, g t (p.1 (p.2 j)) -
          (n : ℝ)⁻¹ * ∑ i, g t (p.1 i)|) ≤
      (ENNReal.ofReal (Real.sqrt n))⁻¹ *
        (2 * (1 + rademacherConst * uniformEntropyIntegral (g '' S) F 2) * eLpNorm F 2 P) := by
  have hc : (g '' S).Countable := hS.image g
  have hm : ∀ f ∈ g '' S, Measurable f := by rintro _ ⟨t, ht, rfl⟩; exact hgm t (hSU ht)
  have hFenv : ∀ f ∈ g '' S, ∀ z, |f z| ≤ F z := by
    rintro _ ⟨t, ht, rfl⟩; exact hgF t (hSU ht)
  have hE : Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) =>
      empiricalSup (empiricalMeasure p.1) (g '' S) n (fun j => p.1 (p.2 j)) := by
    have heq : (fun p : (Fin n → 𝒳) × (Fin n → Fin n) =>
        empiricalSup (empiricalMeasure p.1) (g '' S) n (fun j => p.1 (p.2 j))) =
        fun p => ⨆ f ∈ g '' S,
          ‖(n : ℝ)⁻¹ * ∑ j, (f (p.1 (p.2 j)) - (n : ℝ)⁻¹ * ∑ i, f (p.1 i))‖ₑ := by
      funext p
      simp only [empiricalSup]
      refine iSup_congr fun f => iSup_congr fun hf => ?_
      rw [integral_empiricalMeasure p.1 (hm f hf)]
    rw [heq]
    refine Measurable.biSup _ hc fun f hf => ?_
    refine (measurable_const.mul (Finset.measurable_sum Finset.univ
      (f := fun j (p : (Fin n → 𝒳) × (Fin n → Fin n)) =>
        f (p.1 (p.2 j)) - (n : ℝ)⁻¹ * ∑ i, f (p.1 i)) fun j _ => ?_)).eNorm
    refine ((hm f hf).comp ?_).sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (hm f hf).comp ((measurable_pi_apply i).comp measurable_fst)))
    exact measurable_from_prod_countable_left fun w => measurable_pi_apply (w j)
  have hpt : ∀ p : (Fin n → 𝒳) × (Fin n → Fin n), (⨆ t ∈ U, ENNReal.ofReal
      |(n : ℝ)⁻¹ * ∑ j, g t (p.1 (p.2 j)) - (n : ℝ)⁻¹ * ∑ i, g t (p.1 i)|) ≤
      empiricalSup (empiricalMeasure p.1) (g '' S) n (fun j => p.1 (p.2 j)) := by
    intro p
    have h := iSup_le_empiricalSup_of_approx (empiricalMeasure p.1) hgm hSU happrox
      (integrable_empiricalMeasure p.1 hFm) hgF hn (fun j => p.1 (p.2 j))
    refine le_trans (le_of_eq ?_) h
    refine iSup_congr fun t => iSup_congr fun ht => ?_
    rw [integral_empiricalMeasure p.1 (hgm t ht)]
  refine (outerLIntegral_le_lintegral hE hpt).trans ?_
  rw [lintegral_prod _ hE.aemeasurable]
  set c := ENNReal.ofReal (Real.sqrt n)
  set A := 2 * (1 + (rademacherConst : ℝ≥0∞) * uniformEntropyIntegral (g '' S) F 2)
  have hinner : ∀ x : Fin n → 𝒳, ∫⁻ w, empiricalSup (empiricalMeasure x) (g '' S) n
      (fun j => x (w j)) ∂(efronMeasure n) ≤ c⁻¹ * (A * eLpNorm F 2 (empiricalMeasure x)) := by
    intro x
    have := isProbabilityMeasure_empiricalMeasure x hn
    have hmap : Measurable fun w : Fin n → Fin n => fun j => x (w j) :=
      measurable_pi_iff.2 fun j => (measurable_of_finite x).comp (measurable_pi_apply j)
    have h1 : ∫⁻ w, empiricalSup (empiricalMeasure x) (g '' S) n (fun j => x (w j))
        ∂(efronMeasure n) = ∫⁻ y, empiricalSup (empiricalMeasure x) (g '' S) n y
          ∂(Measure.pi fun _ : Fin n => empiricalMeasure x) := by
      rw [← map_efronMeasure x, lintegral_map (measurable_empiricalSup_of_countable _ hc hm n)
        hmap]
    rw [h1]
    exact lintegral_empiricalSup_le_inv_sqrt_mul _ hc hm hFm hFenv hn
  calc ∫⁻ x, ∫⁻ w, empiricalSup (empiricalMeasure (x, w).1) (g '' S) n
        (fun j => (x, w).1 ((x, w).2 j)) ∂(efronMeasure n) ∂(Measure.pi fun _ : Fin n => P)
      ≤ ∫⁻ x, c⁻¹ * (A * eLpNorm F 2 (empiricalMeasure x)) ∂(Measure.pi fun _ : Fin n => P) :=
        lintegral_mono hinner
    _ = c⁻¹ * (A * ∫⁻ x, eLpNorm F 2 (empiricalMeasure x) ∂(Measure.pi fun _ : Fin n => P)) := by
        rw [lintegral_const_mul _ ((measurable_eLpNorm_empiricalMeasure hFm n).const_mul A),
          lintegral_const_mul _ (measurable_eLpNorm_empiricalMeasure hFm n)]
    _ ≤ c⁻¹ * (A * eLpNorm F 2 P) := by
        gcongr; exact lintegral_eLpNorm_empiricalMeasure_le P hFm hn

/-- `‖F‖_{P,2} = (∫ F² dP)^{1/2}` for a measurable `F` bounded by `1` in absolute value. -/
theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq (P : Measure 𝒳) [IsFiniteMeasure P]
    {F : 𝒳 → ℝ} (hF : Measurable F) (h1 : ∀ z, |F z| ≤ 1) :
    eLpNorm F 2 P = ENNReal.ofReal (Real.sqrt (∫ z, F z ^ 2 ∂P)) := by
  have hmem : MemLp F 2 P := MemLp.of_bound hF.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h1 z)
  rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]

/-- Conversion of the bound of Theorem 2.14.1 to the form `C √(I / n)`: if
`A ≤ C` and `I ≥ 0`, then `n^{−1/2} A √I ≤ C √(I / n)`. -/
private theorem inv_ofReal_sqrt_mul_le {n : ℕ} (hn : 0 < n) {A : ℝ≥0∞} {C : ℝ}
    (hA : A ≤ ENNReal.ofReal C)
    (hC : 0 ≤ C) {I : ℝ} (hI : 0 ≤ I) :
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

end General

/-! ### The ERM classes -/

section ERM

/-- The criterion is bounded: `|m(z, θ)| ≤ 1`. -/
theorem abs_ermCrit_le_one (θ : ℝ) (z : Bool × ℝ) : |ermCrit θ z| ≤ 1 := by
  unfold ermCrit
  by_cases h : z ∈ ermMisclass θ <;> simp [h]

/-- **The subgraphs of `{m(·, θ) : θ ∈ ℝ}` shatter no three points**: along a fixed label the
criterion is monotone in `θ`, so a shattered set has at most one point with each label. -/
theorem card_le_two_of_shatters_subgraph_range_ermCrit {s : Finset ((Bool × ℝ) × ℝ)}
    (hs : Shatters (subgraph '' range ermCrit) s) : s.card ≤ 2 := by
  have hmono : ∀ b : Bool, ∀ θ1 θ2, θ1 ≤ θ2 → ∀ p : (Bool × ℝ) × ℝ, p.1.1 = b →
      (b = true → ermCrit θ2 p.1 ≤ ermCrit θ1 p.1) ∧
        (b = false → ermCrit θ1 p.1 ≤ ermCrit θ2 p.1) := by
    intro b θ1 θ2 h p hp
    have := ltInd_mono h p.1.2
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [ermCrit_eq, ermCrit_eq, hp, hb]; simp only [boolSign_true]; simp; linarith
    · rw [ermCrit_eq, ermCrit_eq, hp, hb]; simp only [boolSign_false]; simp; linarith
  have hchain : ∀ b : Bool,
      IsChain (· ⊆ ·) ((· ∩ {p : (Bool × ℝ) × ℝ | p.1.1 = b}) '' (subgraph '' range ermCrit)) := by
    intro b
    rintro _ ⟨_, ⟨_, ⟨θ1, rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨θ2, rfl⟩, rfl⟩, rfl⟩ -
    rcases le_total θ1 θ2 with h | h
    · cases b
      · left; rintro p ⟨hp1, hp2⟩
        exact ⟨lt_of_lt_of_le hp1 ((hmono false θ1 θ2 h p hp2).2 rfl), hp2⟩
      · right; rintro p ⟨hp1, hp2⟩
        exact ⟨lt_of_lt_of_le hp1 ((hmono true θ1 θ2 h p hp2).1 rfl), hp2⟩
    · cases b
      · right; rintro p ⟨hp1, hp2⟩
        exact ⟨lt_of_lt_of_le hp1 ((hmono false θ2 θ1 h p hp2).2 rfl), hp2⟩
      · left; rintro p ⟨hp1, hp2⟩
        exact ⟨lt_of_lt_of_le hp1 ((hmono true θ2 θ1 h p hp2).1 rfl), hp2⟩
  have h1 := card_filter_le_one_of_isChain (q := fun p : (Bool × ℝ) × ℝ => p.1.1 = true)
    (hchain true) hs
  have h2 := card_filter_le_one_of_isChain (q := fun p : (Bool × ℝ) × ℝ => p.1.1 = false)
    (hchain false) hs
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := s) (fun p : (Bool × ℝ) × ℝ => p.1.1 = true)
  have hneg : s.filter (fun p : (Bool × ℝ) × ℝ => ¬ p.1.1 = true) =
      s.filter (fun p : (Bool × ℝ) × ℝ => p.1.1 = false) := by
    congr 1; funext p; simp
  rw [hneg] at hsplit
  omega

/-- **A common uniform entropy bound for the ERM classes** (Theorem 2.6.7, p. 206): there is
`j ≥ 0` with `J(2, {m(·, θ)} | 1) ≤ j` and `J(2, 𝒟^δ | d̄^δ) ≤ j` for all `θ₀`, `δ`, where
`𝒟^δ` is the class `incrClass univ θ₀ m δ` of increments and `d̄^δ = ermEnv θ₀ δ` its envelope.
The first bound is `uniformEntropyIntegral_le_of_vcSubgraph` with
`card_le_two_of_shatters_subgraph_range_ermCrit`; the second is
`exists_uniformEntropyIntegral_incrClass_ermCrit_le` at `x = 2`. -/
theorem exists_uniformEntropyIntegral_ermCrit_le :
    ∃ j : ℝ, 0 ≤ j ∧
      uniformEntropyIntegral (range ermCrit) (fun _ => 1) 2 ≤ ENNReal.ofReal j ∧
      ∀ θ0 δ : ℝ, uniformEntropyIntegral (incrClass univ θ0 ermCrit δ) (ermEnv θ0 δ) 2 ≤
        ENNReal.ofReal j := by
  obtain ⟨a, b, ha, hb, h⟩ := uniformEntropyIntegral_le_of_vcSubgraph (𝒳 := Bool × ℝ) 2
  obtain ⟨a', b', ha', hb', h'⟩ := exists_uniformEntropyIntegral_incrClass_ermCrit_le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hm2 : max (2 : ℝ) 0 = 2 := max_eq_left (by norm_num)
  refine ⟨max (a * 2 + b * Real.sqrt 2) (a' * 2 + b' * Real.sqrt 2),
    le_max_of_le_left (by positivity), ?_, fun θ0 δ => ?_⟩
  · have hb1 := h (𝓕 := range ermCrit) (F := fun _ => (1 : ℝ)) measurable_const
      (fun _ => zero_le_one) (by rintro _ ⟨θ, rfl⟩; exact measurable_ermCrit θ)
      (by rintro _ ⟨θ, rfl⟩ z; exact abs_ermCrit_le_one θ z)
      (fun s hs => card_le_two_of_shatters_subgraph_range_ermCrit hs) 2
    rw [h2] at hb1
    exact hb1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · have hb1 := h' univ θ0 δ 2
    rw [hm2] at hb1
    exact hb1.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- **Pointwise separability of the ERM criterion**: every `U ⊆ ℝ` contains a countable `S`
such that each `m(·, θ)`, `θ ∈ U`, is the pointwise limit of `m(·, u_k)` with `u_k ∈ S`
(left continuity of `θ ↦ 1(x < θ)`). -/
theorem exists_countable_approx_ermCrit (U : Set ℝ) :
    ∃ S ⊆ U, S.Countable ∧ ∀ θ ∈ U, ∃ u : ℕ → ℝ, (∀ k, u k ∈ S) ∧
      ∀ z, Tendsto (fun k => ermCrit (u k) z) atTop (𝓝 (ermCrit θ z)) := by
  obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_leftApprox U
  refine ⟨S, hSU, hSc, fun θ hθ => ?_⟩
  obtain ⟨u, huS, hule, hu⟩ := hS θ hθ
  refine ⟨u, huS, fun z => ?_⟩
  simp_rw [ermCrit_eq]
  exact ((tendsto_ltInd_of_le hule hu z.2).const_mul _).sub tendsto_const_nhds

/-- The constant of Theorem 2.14.1 in real form: if `J ≤ κ`, then
`2 (1 + K J) ≤ 2 (1 + K κ)` with `K = rademacherConst`. -/
theorem two_mul_one_add_rademacherConst_mul_le_ofReal {J : ℝ≥0∞} {κ : ℝ} (hκ : 0 ≤ κ)
    (hJ : J ≤ ENNReal.ofReal κ) :
    2 * (1 + (rademacherConst : ℝ≥0∞) * J) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * κ)) := by
  have hK : (rademacherConst : ℝ≥0∞) = ENNReal.ofReal (rademacherConst : ℝ) :=
    (ENNReal.ofReal_coe_nnreal).symm
  calc 2 * (1 + (rademacherConst : ℝ≥0∞) * J)
      ≤ 2 * (1 + ENNReal.ofReal (rademacherConst : ℝ) * ENNReal.ofReal κ) := by
        rw [hK]; gcongr
    _ = ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * κ)) := by
        rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg _), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul zero_le_two]

variable (P : Measure (Bool × ℝ)) [IsProbabilityMeasure P]

/-- **Pollard's maximal inequality for `{m(·, θ) : θ ∈ Θ}`** (Pollard (1989), Theorem 4.2, as
used in the Supplemental Material, p. 1): with `κ` from
`exists_uniformEntropyIntegral_ermCrit_le`, for every law `P` of `z`, every `Θ ⊆ ℝ` and every
`n ≥ 1`, `E* sup_{θ ∈ Θ} |ℙₙ m(θ) − P m(θ)| ≤ 2 (1 + K κ) √(1/n)`

**Non-vacuity.** `κ` exists by `exists_uniformEntropyIntegral_ermCrit_le`; instantiated in
`exists_pollard_ermCrit`. -/
theorem outerLIntegral_iSup_ermCrit_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hJ : uniformEntropyIntegral (range ermCrit) (fun _ => 1) 2 ≤ ENNReal.ofReal κ)
    (Θ : Set ℝ) {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
          ∫ z, ermCrit θ z ∂P|) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * κ) * Real.sqrt (1 / n)) := by
  obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_ermCrit Θ
  refine (outerLIntegral_iSup_le_uniformEntropy_of_approx P (fun θ _ => measurable_ermCrit θ) hSU
    hSc hS measurable_const (fun θ _ z => abs_ermCrit_le_one θ z) hn).trans ?_
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq P measurable_const (fun _ => by simp)]
  have hI : ∫ _ : Bool × ℝ, (1 : ℝ) ^ 2 ∂P = 1 := by simp
  rw [hI]
  refine inv_ofReal_sqrt_mul_le hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
    ((uniformEntropyIntegral_mono_set (image_subset_range _ _) _ _).trans hJ)) (by positivity)
    zero_le_one

/-- **Pollard's maximal inequality for the classes `𝒟^δ`** (Pollard (1989), Theorem 4.2, as
used in the Supplemental Material, pp. 4–5): with `κ` from
`exists_uniformEntropyIntegral_ermCrit_le`, for every law `P` of `z`, every `θ₀`, `δ` and
`n ≥ 1`, `E* sup_{|θ − θ₀| < δ} |(ℙₙ − P)(m(θ) − m(θ₀))| ≤ 2 (1 + K κ) √(P(d̄^δ)² / n)`

**Non-vacuity.** `κ` exists by `exists_uniformEntropyIntegral_ermCrit_le`; instantiated in
`exists_pollard_ermCrit`. -/
theorem outerLIntegral_locSup_ermCrit_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hJ : ∀ θ0 δ : ℝ, uniformEntropyIntegral (incrClass univ θ0 ermCrit δ) (ermEnv θ0 δ) 2 ≤
      ENNReal.ofReal κ)
    (θ0 δ : ℝ) {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * κ) *
        Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n)) := by
  set U : Set ℝ := {θ | ‖θ - θ0‖ < δ}
  set g : ℝ → Bool × ℝ → ℝ := fun θ z => ermCrit θ z - ermCrit θ0 z
  obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_ermCrit U
  have hS' : ∀ θ ∈ U, ∃ u : ℕ → ℝ, (∀ k, u k ∈ S) ∧
      ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g θ z)) := by
    intro θ hθ
    obtain ⟨u, huS, hu⟩ := hS θ hθ
    exact ⟨u, huS, fun z => (hu z).sub tendsto_const_nhds⟩
  have hgF : ∀ θ ∈ U, ∀ z, |g θ z| ≤ ermEnv θ0 δ z := fun θ hθ z =>
    abs_ermCrit_sub_le_ermEnv (by simpa [U, Real.norm_eq_abs] using hθ.le) z
  have hle : ∀ x : Fin n → Bool × ℝ, MEstimators.locSup
      (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂P)
      (fun θ => ‖θ - θ0‖) θ0 δ ≤
      ⨆ θ ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, g θ (x i) - ∫ z, g θ z ∂P| := by
    intro x
    refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ (show θ ∈ U from hθ) (le_of_eq ?_)
    simp only [g]
    rw [integral_sub (integrable_ermCrit P θ) (integrable_ermCrit P θ0),
      Finset.sum_sub_distrib]
    ring_nf
  refine (outerLIntegral_mono hle).trans ?_
  refine (outerLIntegral_iSup_le_uniformEntropy_of_approx P
    (fun θ _ => (measurable_ermCrit θ).sub (measurable_ermCrit θ0)) hSU hSc hS'
    (measurable_ermEnv θ0 δ) hgF hn).trans ?_
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq P (measurable_ermEnv θ0 δ) (fun z => by
    rw [abs_of_nonneg (ermEnv_nonneg θ0 δ z)]; exact ermEnv_le_one θ0 δ z)]
  have hsub : g '' S ⊆ incrClass univ θ0 ermCrit δ := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨θ, ⟨mem_univ θ, (show θ ∈ U from hSU hθ).le⟩, rfl⟩
  exact inv_ofReal_sqrt_mul_le hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
    ((uniformEntropyIntegral_mono_set hsub _ _).trans (hJ θ0 δ))) (by positivity)
    (integral_nonneg fun z => sq_nonneg _)

/-- **Pollard's maximal inequality for the bootstrap, `{m(·, θ) : θ ∈ Θ}`**: on
`Pⁿ ⊗` (Efron's resampling measure), with `ℙ*ₙ` the empirical measure of the bootstrap sample
`X*_j = X_{w_j}`, `E* sup_{θ ∈ Θ} |ℙ*ₙ m(θ) − ℙₙ m(θ)| ≤ 2 (1 + K κ) √(1/n)` for every law `P`,
every `Θ ⊆ ℝ` and every `n ≥ 1`

**Non-vacuity.** `κ` exists by `exists_uniformEntropyIntegral_ermCrit_le`; instantiated in
`exists_pollard_ermCrit`. -/
theorem outerLIntegral_iSup_ermCrit_boot_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hJ : uniformEntropyIntegral (range ermCrit) (fun _ => 1) 2 ≤ ENNReal.ofReal κ)
    (Θ : Set ℝ) {n : ℕ} (hn : 0 < n) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
          |sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ|) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * κ) * Real.sqrt (1 / n)) := by
  obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_ermCrit Θ
  refine (outerLIntegral_iSup_boot_le_uniformEntropy_of_approx P (fun θ _ => measurable_ermCrit θ)
    hSU hSc hS
    measurable_const (fun θ _ z => abs_ermCrit_le_one θ z) hn).trans ?_
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq P measurable_const (fun _ => by simp)]
  have hI : ∫ _ : Bool × ℝ, (1 : ℝ) ^ 2 ∂P = 1 := by simp
  rw [hI]
  refine inv_ofReal_sqrt_mul_le hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
    ((uniformEntropyIntegral_mono_set (image_subset_range _ _) _ _).trans hJ)) (by positivity)
    zero_le_one

/-- **Pollard's maximal inequality for the bootstrap, classes `𝒟^δ`**: on `Pⁿ ⊗` (Efron's
resampling measure), `E* sup_{|θ − θ₀| < δ} |(ℙ*ₙ − ℙₙ)(m(θ) − m(θ₀))| ≤
2 (1 + K κ) √(P(d̄^δ)² / n)` for every law `P`, every `θ₀`, `δ` and `n ≥ 1`. The right side has
the population `P(d̄^δ)²`, not its empirical version (Jensen)

**Non-vacuity.** `κ` exists by `exists_uniformEntropyIntegral_ermCrit_le`; instantiated in
`exists_pollard_ermCrit`. -/
theorem outerLIntegral_locSup_ermCrit_boot_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hJ : ∀ θ0 δ : ℝ, uniformEntropyIntegral (incrClass univ θ0 ermCrit δ) (ermEnv θ0 δ) 2 ≤
      ENNReal.ofReal κ)
    (θ0 δ : ℝ) {n : ℕ} (hn : 0 < n) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
      ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * κ) *
        Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n)) := by
  set U : Set ℝ := {θ | ‖θ - θ0‖ < δ}
  set g : ℝ → Bool × ℝ → ℝ := fun θ z => ermCrit θ z - ermCrit θ0 z
  obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_ermCrit U
  have hS' : ∀ θ ∈ U, ∃ u : ℕ → ℝ, (∀ k, u k ∈ S) ∧
      ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g θ z)) := by
    intro θ hθ
    obtain ⟨u, huS, hu⟩ := hS θ hθ
    exact ⟨u, huS, fun z => (hu z).sub tendsto_const_nhds⟩
  have hgF : ∀ θ ∈ U, ∀ z, |g θ z| ≤ ermEnv θ0 δ z := fun θ hθ z =>
    abs_ermCrit_sub_le_ermEnv (by simpa [U, Real.norm_eq_abs] using hθ.le) z
  have hle : ∀ p : (Fin n → Bool × ℝ) × (Fin n → Fin n), MEstimators.locSup
      (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
        sampleMean (fun z θ => ermCrit θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ ≤
      ⨆ θ ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, g θ (p.1 (p.2 j)) -
        (n : ℝ)⁻¹ * ∑ i, g θ (p.1 i)| := by
    intro p
    refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ (show θ ∈ U from hθ) (le_of_eq ?_)
    simp only [g, sampleMean, Finset.sum_sub_distrib]
    ring_nf
  refine (outerLIntegral_mono hle).trans ?_
  refine (outerLIntegral_iSup_boot_le_uniformEntropy_of_approx P
    (fun θ _ => (measurable_ermCrit θ).sub (measurable_ermCrit θ0)) hSU hSc hS'
    (measurable_ermEnv θ0 δ) hgF hn).trans ?_
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq P (measurable_ermEnv θ0 δ) (fun z => by
    rw [abs_of_nonneg (ermEnv_nonneg θ0 δ z)]; exact ermEnv_le_one θ0 δ z)]
  have hsub : g '' S ⊆ incrClass univ θ0 ermCrit δ := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨θ, ⟨mem_univ θ, (show θ ∈ U from hSU hθ).le⟩, rfl⟩
  exact inv_ofReal_sqrt_mul_le hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
    ((uniformEntropyIntegral_mono_set hsub _ _).trans (hJ θ0 δ))) (by positivity)
    (integral_nonneg fun z => sq_nonneg _)

/-- **Pollard's maximal inequality for the ERM classes** (Pollard (1989), *Asymptotics via
empirical processes*, Statist. Sci. 4, Theorem 4.2, in the four forms used in the Supplemental
Material, pp. 1, 4–5, and in the bootstrap part of the proof of Theorem 1): there is a universal
constant `C ≥ 0` such that for every law `P` of `z = (y, x)` and every `n ≥ 1`,
* `E* sup_{θ ∈ Θ} |ℙₙ m(θ) − P m(θ)| ≤ C √(1/n)` for every `Θ ⊆ ℝ`;
* `E* sup_{|θ − θ₀| < δ} |(ℙₙ − P)(m(θ) − m(θ₀))| ≤ C √(P(d̄^δ)² / n)` for all `θ₀`, `δ`;
* the same two bounds for the bootstrap, `ℙ*ₙ − ℙₙ` in place of `ℙₙ − P`, on `Pⁿ ⊗` (Efron's
  resampling measure), with the same right sides.
These are the hypotheses `hmax0`, `hmax`, `hmax0b`, `hmaxb` of displays (9) and (10). Proof: the
library's Theorem 2.14.1 (van der Vaart and Wellner 2023, p. 330) with the VC bound of
Theorem 2.6.7 (p. 206), for the sample and conditionally for the bootstrap sample. -/
theorem exists_pollard_ermCrit : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Measure (Bool × ℝ)) [IsProbabilityMeasure P] {n : ℕ}, 0 < n →
      (∀ Θ : Set ℝ, outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
          ∫ z, ermCrit θ z ∂P|) ≤ ENNReal.ofReal (C * Real.sqrt (1 / n))) ∧
      (∀ θ0 δ : ℝ, outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n))) ∧
      (∀ Θ : Set ℝ, outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
          |sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ|) ≤
          ENNReal.ofReal (C * Real.sqrt (1 / n))) ∧
      (∀ θ0 δ : ℝ, outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n))) := by
  obtain ⟨κ, hκ, hJ1, hJ2⟩ := exists_uniformEntropyIntegral_ermCrit_le
  refine ⟨2 * (1 + (rademacherConst : ℝ) * κ), by positivity, fun P _ n hn =>
    ⟨fun Θ => ?_, fun θ0 δ => ?_, fun Θ => ?_, fun θ0 δ => ?_⟩⟩
  · exact outerLIntegral_iSup_ermCrit_le P hκ hJ1 Θ hn
  · exact outerLIntegral_locSup_ermCrit_le P hκ hJ2 θ0 δ hn
  · exact outerLIntegral_iSup_ermCrit_boot_le P hκ hJ1 Θ hn
  · exact outerLIntegral_locSup_ermCrit_boot_le P hκ hJ2 θ0 δ hn

end ERM

/-! ### Displays (9) and (10) without literature hypotheses -/

section Displays

/-- **Theorem 1, display (9), for empirical risk minimization, from the primitive conditions
only** (Cattaneo, Jansson and Nagasawa (2020), Section 4.4, p. 2214, and Corollary ERM,
Supplemental Material p. 25): under the conditions of `weakConv_ermEstimator_argmax` (a form of
Condition ERM) and the near-maximization of `θ̂ₙ`, there are a probability space `(Ω', P')`, a
two-sided Brownian motion `G₀` with variance parameter `f(θ₀)` (every path continuous) and a
measurable `sl`, almost surely the unique maximizer of `s ↦ G₀(s) + ½ d'(θ₀) s²`, such that
`n^{1/3}(θ̂ₙ − θ₀) ⇝ sl`. Compared with `weakConv_ermEstimator_argmax_of_pollard`, Pollard's
maximal inequality (`hmax0`, `hmax`) is proved (`exists_pollard_ermCrit`), so no literature
hypothesis remains.

**Non-vacuity.** `weakConv_ermExample_argmax_unconditional` is the instance for `ermExample`. -/
theorem weakConv_ermEstimator_argmax_of_conditions (P : Measure (Bool × ℝ))
    [IsProbabilityMeasure P] {Θ : Set ℝ} (hΘ : IsCompact Θ) {θ0 η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hF : Continuous (ermF P)) {f : ℝ → ℝ}
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (ermF P) (f θ) θ) (hfc : ContinuousOn f (ball θ0 η))
    {d d' : ℝ → ℝ} (hDd : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ermB P θ - ermA P θ) (d θ) θ)
    (hdd : ∀ θ ∈ ball θ0 η, HasDerivAt d (d' θ) θ) (hd'c : ContinuousAt d' θ0)
    (hd'0 : d' θ0 ≠ 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, ermCrit θ z ∂P < ∫ z, ermCrit θ0 z ∂P)
    {θhat : ∀ n, (Fin n → Bool × ℝ) → ℝ} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, ermCrit (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i)}) atTop (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov (f θ0)) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
        G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) := by
  obtain ⟨C, -, hC⟩ := exists_pollard_ermCrit
  exact weakConv_ermEstimator_argmax_of_pollard P hΘ hη hint hF hFd hfc hDd hdd hd'c hd'0 huniq
    (eventually_atTop.2 ⟨1, fun n hn => (hC P (by omega)).1 Θ⟩)
    (eventually_atTop.2 ⟨1, fun n hn δ _ _ => (hC P (by omega)).2.1 θ0 δ⟩) hθhatΘ hnear

/-- **Display (9) for the concrete model `ermExample`, with no hypotheses**
(`x ~ Uniform[0, 1]`, `P(y = 1 | x) = x`, `Θ = [0, 1]`, `θ₀ = 1/2`, the exact maximizer
`θ̂ₙ = ermEstimator`): there are a probability space `(Ω', P')`, a standard two-sided Brownian
motion `G₀` (covariance `s ∧ t − s ∧ 0 − 0 ∧ t`, every path continuous) and a measurable `sl`,
almost surely the unique maximizer of `s ↦ G₀(s) − s²`, with `n^{1/3}(θ̂ₙ − 1/2) ⇝ sl`. This is
`weakConv_ermExample_argmax_of_pollard` with Pollard's maximal inequality proved
(`exists_pollard_ermCrit`). -/
theorem weakConv_ermExample_argmax_unconditional :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov 1) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 < G0 ω (sl ω) - sl ω ^ 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => ermExample)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) •
          (ermEstimator (nonempty_Icc.2 zero_le_one) n x - 1 / 2)) atTop (P'.map sl) := by
  obtain ⟨C, -, hC⟩ := exists_pollard_ermCrit
  exact weakConv_ermExample_argmax_of_pollard
    (eventually_atTop.2 ⟨1, fun n hn => (hC ermExample (by omega)).1 _⟩)
    (eventually_atTop.2 ⟨1, fun n hn δ _ _ => (hC ermExample (by omega)).2.1 _ _⟩)

/-- **Display (10) for the concrete model `ermExample`, with no hypotheses**
(`x ~ Uniform[0, 1]`, `P(y = 1 | x) = x`, `Θ = [0, 1]`, `θ₀ = 1/2`): on the canonical space
`(ℕ → Bool × ℝ, ermExample^∞)` with `Xᵢ(ω) = ωᵢ`, the exact maximizer `θ̂ₙ = ermSampleMax`, the
numerical derivative estimator with `εₙ = n^{−1/4}` and the near maximizer `θ̃*ₙ = ermBootMax`,
there are a probability space `(Ω', P')`, a standard two-sided Brownian motion `G₀` (every path
continuous) and a measurable `sl`, almost surely the unique maximizer of `s ↦ G₀(s) − s²`, with
`n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P sl` conditionally on the data. This is
`condWeakConvOuterProb_ermExample_bootstrap_argmax_of_pollard` with Pollard's maximal inequality
for the sample and for the bootstrap sample proved (`exists_pollard_ermCrit`). -/
theorem condWeakConvOuterProb_ermExample_bootstrap_argmax_unconditional :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov 1) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 < G0 ω (sl ω) - sl ω ^ 2) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => ermExample)
        (fun n ω => (efronMeasure n).map fun w => (n : ℝ) ^ (1 / 3 : ℝ) •
          (ermBootMax zero_le_one n ((n : ℝ) ^ (-(1 / 4 : ℝ))) (ermBootTol n)
            (ermBootTol_pos n) ((fun i => ω i), w) - ermSampleMax zero_le_one n fun i => ω i))
        atTop (P'.map sl) := by
  obtain ⟨C, -, hC⟩ := exists_pollard_ermCrit
  exact condWeakConvOuterProb_ermExample_bootstrap_argmax_of_pollard
    (eventually_atTop.2 ⟨1, fun n hn => (hC ermExample (by omega)).1 _⟩)
    (eventually_atTop.2 ⟨1, fun n hn δ _ _ => (hC ermExample (by omega)).2.1 _ _⟩)
    (eventually_atTop.2 ⟨1, fun n hn => (hC ermExample (by omega)).2.2.1 _⟩)
    (eventually_atTop.2 ⟨1, fun n hn δ _ _ => (hC ermExample (by omega)).2.2.2 _ _⟩)

end Displays

end CubeRoot

end EmpiricalProcess
