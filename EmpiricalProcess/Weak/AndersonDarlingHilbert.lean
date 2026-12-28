/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.HilbertCLT
import EmpiricalProcess.Weak.AlmostSureRepresentation
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The Anderson–Darling statistic through the Hilbert-space CLT: Example 1.8.6

van der Vaart and Wellner (2023), Example 1.8.6 (p. 51). Let `X₁, X₂, …` be i.i.d. real random
variables with distribution function `F` and let `μ` be a finite Borel measure on `ℝ`. The
random functions
`Zᵢ(t) = (1{Xᵢ ≤ t} − F(t)) / √(F(t)(1 − F(t)))`
are random elements of `L₂(ℝ, μ)` with mean zero and `E‖Z₁‖² < ∞`, so `n^{-1/2} ∑ Zᵢ`
converges weakly to a Gaussian `G` in `L₂(μ)` (Example 1.8.5), and consequently
`∫ n(𝔽ₙ − F)²/(F(1 − F)) dμ ⇝ ∫ G² dμ`.

## Main declarations

* `measurable_of_forall_measurable_inner`: a map into a separable Hilbert space is Borel
  measurable as soon as all its inner products `⟨f(·), h⟩` are measurable (through the
  distances `d(f(·), s)`, which generate the Borel σ-field, Problem 1.7.4 and p. 45).
* `normalizedIndicator F x t`: `(1{x ≤ t} − F(t))/√(F(t)(1 − F(t)))`; `normalizedIndicatorLp μ F x`:
  its class in `L₂(μ)` (`0` when it is not square integrable).
* `measurable_normalizedIndicatorLp`: `x ↦ Z(x)` is Borel measurable into `L₂(μ)`.
* `integral_normalizedIndicator`, `lintegral_normalizedIndicator_sq`: for `X ∼ F`,
  `E Z(t) = 0` and `E Z(t)² = 1{0 < F(t) < 1}`.
* `integral_inner_normalizedIndicatorLp`: `E⟨Z₁, h⟩ = 0` for every `h ∈ L₂(μ)`.
* `integral_norm_sq_normalizedIndicatorLp`: `E‖Z₁‖² = μ{t : 0 < F(t) < 1}` (see the note
  below); `memLp_norm_normalizedIndicatorLp`: `E‖Z₁‖² < ∞`.
* `norm_sq_inv_sqrt_smul_sum_normalizedIndicatorLp`: `‖n^{-1/2} ∑ Zᵢ‖²` is the
  Anderson–Darling-type statistic `andersonDarlingStat μ F n` almost surely.
* `exists_weakConv_andersonDarlingStat`: **Example 1.8.6**.

## Conventions and deviations

* The observations are `X₀, X₁, …` and the sums run over `i < n`. "`X` has distribution function
  `F`" is `P(X₀ ≤ t) = F(t)` for every `t`.
* Where `F(t)(1 − F(t)) = 0` the quotient `0/0` is read as `0` (Lean's convention `a / 0 = 0`),
  both in `Zᵢ(t)` and in the integrand of the statistic.
* `Zᵢ ∈ L₂(μ)` holds almost surely, not for every sample point. For instance, if `F` is the
  uniform distribution function on `[0, 1]`, `μ` is Lebesgue measure on `[0, 1]` and `Xᵢ < 0`,
  then `Zᵢ(t)² = (1 − t)/t` on `(0, 1)` and `∫ Zᵢ² dμ = ∫₀¹ (1 − t)/t dt = ∞`; failure requires
  `F(Xᵢ) ∈ {0, 1}`. `normalizedIndicatorLp` is `0` at the exceptional points, which form a null
  set.
* **Note on `E‖Z₁‖²`.** The book states `E‖Z₁‖² = μ(ℝ)`. With the convention above,
  `E‖Z₁‖² = μ{t : 0 < F(t) < 1}` (`integral_norm_sq_normalizedIndicatorLp`), which equals `μ(ℝ)`
  if and only if `μ{t : F(t) ∈ {0, 1}} = 0`. Only `E‖Z₁‖² ≤ μ(ℝ) < ∞` is used, so the conclusion is
  unaffected.
* The Gaussian limit `G` is produced, as in `exists_weakConv_inv_sqrt_smul_sum`, by the existence
  form of Theorem 1.8.4: a tight Borel law on `L₂(μ)` with marginals
  `⟨G, h⟩ ∼ N(0, E⟨Z₁, h⟩²)`. The `σ`-field on `L₂(μ)` is any Borel one.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

/-! ### Weak measurability implies Borel measurability in a separable Hilbert space -/

section Measurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
  {α : Type*} [MeasurableSpace α]

/-- **Weakly measurable maps into a separable Hilbert space are Borel measurable.** If
`x ↦ ⟨f(x), h⟩` is measurable for every `h ∈ H`, then `f` is Borel measurable. Proof: by
Parseval's identity in a countable Hilbert basis, `d(f(x), s)² = ∑ⱼ (⟨f(x), e_j⟩ − ⟨s, e_j⟩)²` is
measurable for every `s`, and these distances generate the Borel σ-field of a separable metric
space (p. 45 and Problem 1.7.4 (i), `ballSigma_eq_iSup_comap_dist`, `ballSigma_eq_borel`). -/
theorem measurable_of_forall_measurable_inner {f : α → H}
    (hf : ∀ h : H, Measurable fun x => ⟪f x, h⟫) : Measurable f := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have := countable_of_orthonormal b.orthonormal
  have hd : ∀ s : H, Measurable fun x => dist (f x) s := by
    intro s
    have : (fun x => dist (f x) s) = fun x => √(∑' j, (⟪f x, b j⟫ - ⟪s, b j⟫) ^ 2) := by
      ext x
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← tsum_inner_sq b]
      simp_rw [inner_sub_left]
    rw [this]
    exact (Measurable.tsum fun j => ((hf _).sub_const _).pow_const 2).sqrt
  rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := H), ← ballSigma_eq_borel,
    ballSigma_eq_iSup_comap_dist, MeasurableSpace.comap_iSup]
  refine iSup_le fun s => ?_
  rw [MeasurableSpace.comap_comp]
  exact (hd s).comap_le

end Measurability

/-! ### The normalized indicator process -/

section Kernel

/-- The normalized centered indicator `(1{x ≤ t} − F(t)) / √(F(t)(1 − F(t)))` of Example 1.8.6
(p. 51), with value `0` where `F(t)(1 − F(t)) = 0`. -/
noncomputable def normalizedIndicator (F : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ((Iic t).indicator 1 x - F t) / √(F t * (1 - F t))

theorem measurable_uncurry_normalizedIndicator {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (Function.uncurry (normalizedIndicator F)) := by
  have h1 : (fun p : ℝ × ℝ => (Iic p.2).indicator (1 : ℝ → ℝ) p.1) =
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator 1 := by
    ext p
    by_cases h : p.1 ≤ p.2 <;> simp [h]
  have h2 : Measurable fun p : ℝ × ℝ => (Iic p.2).indicator (1 : ℝ → ℝ) p.1 := by
    rw [h1]
    exact measurable_one.indicator (measurableSet_le measurable_fst measurable_snd)
  have hF2 : Measurable fun p : ℝ × ℝ => F p.2 := hF.comp measurable_snd
  exact (h2.sub hF2).div ((hF2.mul (measurable_const.sub hF2)).sqrt)

theorem measurable_normalizedIndicator_left (F : ℝ → ℝ) (t : ℝ) :
    Measurable fun x => normalizedIndicator F x t :=
  (((measurable_one : Measurable (1 : ℝ → ℝ)).indicator measurableSet_Iic).sub_const _).div_const _

/-- The square of the normalized indicator: `(1{x ≤ t} − F(t))² / (F(t)(1 − F(t)))`. -/
theorem normalizedIndicator_sq {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ F t * (1 - F t)) (x : ℝ) :
    normalizedIndicator F x t ^ 2 = ((Iic t).indicator 1 x - F t) ^ 2 / (F t * (1 - F t)) := by
  rw [normalizedIndicator, div_pow, Real.sq_sqrt ht]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {F : ℝ → ℝ}

theorem mul_one_sub_nonneg_of_cdf (hF : ∀ t, ν.real (Iic t) = F t) (t : ℝ) :
    0 ≤ F t * (1 - F t) := by
  rw [← hF t]
  exact mul_nonneg measureReal_nonneg (sub_nonneg.2 measureReal_le_one)

/-- **The mean of `Z(t)`** (Example 1.8.6, p. 51): for `X ∼ ν` with distribution function `F`,
`E Z(t) = (F(t) − F(t)) / √(F(t)(1 − F(t))) = 0`. -/
theorem integral_normalizedIndicator (hF : ∀ t, ν.real (Iic t) = F t) (t : ℝ) :
    ∫ x, normalizedIndicator F x t ∂ν = 0 := by
  have hi : Integrable ((Iic t).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  unfold normalizedIndicator
  rw [integral_div, integral_sub hi (integrable_const _),
    integral_indicator_one measurableSet_Iic, integral_const, hF t]
  simp

/-- **The second moment of `Z(t)`** (Example 1.8.6, p. 51): for `X ∼ ν` with distribution
function `F`, `E Z(t)² = F(t)(1 − F(t)) / (F(t)(1 − F(t)))`, which is `1` if `0 < F(t) < 1` and
`0` otherwise. -/
theorem integral_normalizedIndicator_sq (hF : ∀ t, ν.real (Iic t) = F t) (t : ℝ) :
    ∫ x, normalizedIndicator F x t ^ 2 ∂ν =
      (F t * (1 - F t)) / (F t * (1 - F t)) := by
  have hv := mul_one_sub_nonneg_of_cdf hF t
  have hpt : ∀ x, ((Iic t).indicator (1 : ℝ → ℝ) x - F t) ^ 2 =
      (Iic t).indicator 1 x * (1 - 2 * F t) + F t ^ 2 := by
    intro x
    by_cases h : x ∈ Iic t
    · rw [indicator_of_mem h, Pi.one_apply]; ring
    · rw [indicator_of_notMem h]; ring
  have hi : Integrable ((Iic t).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  simp_rw [normalizedIndicator_sq hv, hpt]
  rw [integral_div, integral_add (hi.mul_const _) (integrable_const _), integral_mul_const,
    integral_indicator_one measurableSet_Iic, integral_const, hF t]
  congr 1
  simp
  ring

theorem lintegral_normalizedIndicator_sq (hF : ∀ t, ν.real (Iic t) = F t) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (normalizedIndicator F x t ^ 2) ∂ν =
      {s | F s * (1 - F s) ≠ 0}.indicator 1 t := by
  have hv := mul_one_sub_nonneg_of_cdf hF t
  have hb : ∀ x, normalizedIndicator F x t ^ 2 ≤ 1 / (F t * (1 - F t)) := by
    intro x
    rw [normalizedIndicator_sq hv]
    refine div_le_div_of_nonneg_right ?_ hv
    have h0 : 0 ≤ F t := by rw [← hF t]; exact measureReal_nonneg
    have h1 : F t ≤ 1 := by rw [← hF t]; exact measureReal_le_one
    by_cases h : x ∈ Iic t
    · rw [indicator_of_mem h, Pi.one_apply]; nlinarith
    · rw [indicator_of_notMem h]; nlinarith
  have hint : Integrable (fun x => normalizedIndicator F x t ^ 2) ν := by
    refine (integrable_const (1 / (F t * (1 - F t)))).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · exact ((measurable_normalizedIndicator_left F t).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hb x
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _),
    integral_normalizedIndicator_sq hF t]
  by_cases h : F t * (1 - F t) = 0
  · rw [h, div_zero, ENNReal.ofReal_zero,
      indicator_of_notMem (show t ∉ {s | F s * (1 - F s) ≠ 0} from fun h' => h' h)]
  · rw [div_self h, ENNReal.ofReal_one,
      indicator_of_mem (show t ∈ {s | F s * (1 - F s) ≠ 0} from h), Pi.one_apply]

theorem measurable_of_cdf (hF : ∀ t, ν.real (Iic t) = F t) : Measurable F := by
  have : Monotone F := fun s t hst => by
    rw [← hF s, ← hF t]
    exact measureReal_mono (Iic_subset_Iic.2 hst)
  exact this.measurable

end Kernel

/-! ### The normalized indicator as a random element of `L₂(μ)` -/

section Lp

variable {μ : Measure ℝ} {F : ℝ → ℝ}

open Classical in
/-- The random element `Z(x) = (1{x ≤ ·} − F)/√(F(1 − F))` of `L₂(ℝ, μ)` of Example 1.8.6
(p. 51). It is `0` when `t ↦ Z(x)(t)` is not square integrable; for `x` drawn from the law with
distribution function `F` this happens with probability zero (`ae_memLp_normalizedIndicator`). -/
noncomputable def normalizedIndicatorLp (μ : Measure ℝ) (F : ℝ → ℝ) (x : ℝ) : Lp ℝ 2 μ :=
  if h : MemLp (normalizedIndicator F x) 2 μ then h.toLp _ else 0

/-- The statistic `∫ n(𝔽ₙ − F)²/(F(1 − F)) dμ` of Example 1.8.6 (p. 51) at the sample
`x₀, …, x_{n−1}`, with `𝔽ₙ(t) = n⁻¹ ∑_{k<n} 1{x_k ≤ t}` and `0/0 = 0`. For `μ` the law with
distribution function `F` it is the Anderson–Darling statistic. -/
noncomputable def andersonDarlingStat (μ : Measure ℝ) (F : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∫ t, n * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Iic t).indicator 1 (x k) - F t) ^ 2 /
    (F t * (1 - F t)) ∂μ

theorem measurable_normalizedIndicator_right (hF : Measurable F) (x : ℝ) :
    Measurable (normalizedIndicator F x) :=
  (measurable_uncurry_normalizedIndicator hF).comp (measurable_const.prodMk measurable_id)

theorem memLp_normalizedIndicator_iff (hF : Measurable F) (x : ℝ) :
    MemLp (normalizedIndicator F x) 2 μ ↔
      ∫⁻ t, ENNReal.ofReal (normalizedIndicator F x t ^ 2) ∂μ < ∞ := by
  have hm := measurable_normalizedIndicator_right hF x
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    ← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ⟨fun h => h.2, fun h => ⟨(hm.pow_const 2).aestronglyMeasurable, h⟩⟩

theorem measurableSet_memLp_normalizedIndicator [SFinite μ] (hF : Measurable F) :
    MeasurableSet {x | MemLp (normalizedIndicator F x) 2 μ} := by
  simp_rw [memLp_normalizedIndicator_iff hF]
  exact measurableSet_lt (Measurable.lintegral_prod_right'
    ((measurable_uncurry_normalizedIndicator hF).pow_const 2).ennreal_ofReal) measurable_const

theorem coeFn_normalizedIndicatorLp {x : ℝ} (h : MemLp (normalizedIndicator F x) 2 μ) :
    normalizedIndicatorLp μ F x =ᵐ[μ] normalizedIndicator F x := by
  unfold normalizedIndicatorLp
  split_ifs with h'
  · exact h.coeFn_toLp
  · exact absurd h h'

/-- The inner product `⟨Z(x), g⟩ = ∫ Z(x)(t) g(t) dμ(t)` (and `0` off the square-integrable
points). -/
theorem inner_normalizedIndicatorLp (x : ℝ) (g : Lp ℝ 2 μ) :
    ⟪normalizedIndicatorLp μ F x, g⟫ = {x | MemLp (normalizedIndicator F x) 2 μ}.indicator
      (fun x => ∫ t, normalizedIndicator F x t * g t ∂μ) x := by
  by_cases h : MemLp (normalizedIndicator F x) 2 μ
  · rw [indicator_of_mem (show x ∈ {x | MemLp (normalizedIndicator F x) 2 μ} from h),
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_normalizedIndicatorLp h] with t ht
    rw [ht, Real.inner_apply]
  · unfold normalizedIndicatorLp
    split_ifs with h'
    · exact absurd h' h
    rw [indicator_of_notMem (show x ∉ {x | MemLp (normalizedIndicator F x) 2 μ}
      from h), inner_zero_left]

/-- **`x ↦ Z(x)` is a Borel measurable map into `L₂(μ)`** (Example 1.8.6, p. 51), for any finite
measure `μ` and measurable `F`. -/
theorem measurable_normalizedIndicatorLp [IsFiniteMeasure μ] [MeasurableSpace (Lp ℝ 2 μ)]
    [BorelSpace (Lp ℝ 2 μ)] (hF : Measurable F) : Measurable (normalizedIndicatorLp μ F) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  refine measurable_of_forall_measurable_inner fun g => ?_
  simp_rw [inner_normalizedIndicatorLp _ g]
  refine Measurable.indicator ?_ (measurableSet_memLp_normalizedIndicator hF)
  exact (StronglyMeasurable.integral_prod_right (f := fun x t => normalizedIndicator F x t * g t)
    ((measurable_uncurry_normalizedIndicator hF).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd))).measurable

/-- The squared norm in `L₂(μ)`: `‖f‖² = ∫ f² dμ`. -/
theorem norm_sq_lpTwo_eq_integral_sq (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ t, f t ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [Real.inner_apply, sq]

theorem ofReal_norm_sq_normalizedIndicatorLp {x : ℝ} (h : MemLp (normalizedIndicator F x) 2 μ) :
    ENNReal.ofReal (‖normalizedIndicatorLp μ F x‖ ^ 2) =
      ∫⁻ t, ENNReal.ofReal (normalizedIndicator F x t ^ 2) ∂μ := by
  rw [norm_sq_lpTwo_eq_integral_sq, ← ofReal_integral_eq_lintegral_ofReal h.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_normalizedIndicatorLp h] with t ht
  rw [ht]

/-- The finite sums of the `Z(x_k)` are represented by the pointwise sums. -/
theorem coeFn_sum_normalizedIndicatorLp {s : Finset ℕ} {x : ℕ → ℝ}
    (hx : ∀ k ∈ s, MemLp (normalizedIndicator F (x k)) 2 μ) :
    ⇑(∑ k ∈ s, normalizedIndicatorLp μ F (x k)) =ᵐ[μ]
      fun t => ∑ k ∈ s, normalizedIndicator F (x k) t := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with t ht
    rw [Finset.sum_empty, Finset.sum_empty, ht]
    rfl
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (normalizedIndicatorLp μ F (x a))
        (∑ k ∈ s, normalizedIndicatorLp μ F (x k)),
      ih fun k hk => hx k (Finset.mem_insert_of_mem hk),
      coeFn_normalizedIndicatorLp (hx a (Finset.mem_insert_self a s))] with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]

/-- The pointwise identity behind Example 1.8.6:
`(n^{-1/2} ∑_{k<n} Z(x_k)(t))² = n(𝔽ₙ(t) − F(t))²/(F(t)(1 − F(t)))`. -/
theorem sq_inv_sqrt_mul_sum_normalizedIndicator {t : ℝ} (ht : 0 ≤ F t * (1 - F t)) (n : ℕ)
    (x : ℕ → ℝ) :
    ((√n)⁻¹ * ∑ k ∈ Finset.range n, normalizedIndicator F (x k) t) ^ 2 =
      n * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Iic t).indicator 1 (x k) - F t) ^ 2 /
        (F t * (1 - F t)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [normalizedIndicator]
  rw [← Finset.sum_div, mul_div_assoc', div_pow, Real.sq_sqrt ht, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  congr 1
  field_simp

/-- **The squared norm of the normalized sum is the statistic** (Example 1.8.6, p. 51): if
`Z(x_k) ∈ L₂(μ)` for `k < n`, then `‖n^{-1/2} ∑_{k<n} Z(x_k)‖² = ∫ n(𝔽ₙ − F)²/(F(1 − F)) dμ`. -/
theorem norm_sq_inv_sqrt_smul_sum_normalizedIndicatorLp (hv : ∀ t, 0 ≤ F t * (1 - F t))
    (n : ℕ) {x : ℕ → ℝ} (hx : ∀ k < n, MemLp (normalizedIndicator F (x k)) 2 μ) :
    ‖(√n)⁻¹ • ∑ k ∈ Finset.range n, normalizedIndicatorLp μ F (x k)‖ ^ 2 =
      andersonDarlingStat μ F n x := by
  rw [norm_sq_lpTwo_eq_integral_sq, andersonDarlingStat]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul ((√n)⁻¹) (∑ k ∈ Finset.range n, normalizedIndicatorLp μ F (x k)),
    coeFn_sum_normalizedIndicatorLp fun k hk => hx k (Finset.mem_range.1 hk)] with t h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  exact sq_inv_sqrt_mul_sum_normalizedIndicator (hv t) n x

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] [IsFiniteMeasure μ]

/-- `∫∫ Z(x)(t)² dμ(t) dν(x) = μ{t : F(t)(1 − F(t)) ≠ 0}` for `x ∼ ν` with distribution function
`F` (Tonelli and `lintegral_normalizedIndicator_sq`). -/
theorem lintegral_lintegral_normalizedIndicator_sq (hF : ∀ t, ν.real (Iic t) = F t) :
    ∫⁻ x, ∫⁻ t, ENNReal.ofReal (normalizedIndicator F x t ^ 2) ∂μ ∂ν =
      μ {t | F t * (1 - F t) ≠ 0} := by
  have hFm := measurable_of_cdf hF
  rw [lintegral_lintegral_swap
    ((measurable_uncurry_normalizedIndicator hFm).pow_const 2).ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_normalizedIndicator_sq hF]
  exact lintegral_indicator_one
    ((measurableSet_singleton 0).compl.preimage (hFm.mul (measurable_const.sub hFm)))

/-- **`Z(X) ∈ L₂(μ)` almost surely** (Example 1.8.6, p. 51): for `X ∼ ν` with distribution
function `F`, `t ↦ Z(X)(t)` is square integrable with probability one. -/
theorem ae_memLp_normalizedIndicator (hF : ∀ t, ν.real (Iic t) = F t) :
    ∀ᵐ x ∂ν, MemLp (normalizedIndicator F x) 2 μ := by
  have hFm := measurable_of_cdf hF
  have hm : Measurable fun x => ∫⁻ t, ENNReal.ofReal (normalizedIndicator F x t ^ 2) ∂μ :=
    Measurable.lintegral_prod_right'
      ((measurable_uncurry_normalizedIndicator hFm).pow_const 2).ennreal_ofReal
  have hfin : ∫⁻ x, ∫⁻ t, ENNReal.ofReal (normalizedIndicator F x t ^ 2) ∂μ ∂ν ≠ ∞ := by
    rw [lintegral_lintegral_normalizedIndicator_sq hF]
    exact measure_ne_top _ _
  have := ae_lt_top hm hfin
  filter_upwards [this] with x hx
  exact (memLp_normalizedIndicator_iff hFm x).2 hx

/-- **`Z(X)` has mean zero** (Example 1.8.6, p. 51): `E⟨Z(X), g⟩ = 0` for every `g ∈ L₂(μ)`, for
`X ∼ ν` with distribution function `F`. By Fubini's theorem
`E⟨Z(X), g⟩ = ∫ g(t) E Z(X)(t) dμ(t)` and `E Z(X)(t) = 0`; integrability on the product follows
from `|Z(x)(t) g(t)| ≤ Z(x)(t)² + g(t)²`. -/
theorem integral_inner_normalizedIndicatorLp (hF : ∀ t, ν.real (Iic t) = F t)
    (g : Lp ℝ 2 μ) : ∫ x, ⟪normalizedIndicatorLp μ F x, g⟫ ∂ν = 0 := by
  have hFm := measurable_of_cdf hF
  have hk := measurable_uncurry_normalizedIndicator hFm
  have h1 : Integrable (fun p : ℝ × ℝ => normalizedIndicator F p.1 p.2 ^ 2) (ν.prod μ) := by
    refine ⟨(hk.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
      lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (normalizedIndicator F p.1 p.2 ^ 2))
        (hk.pow_const 2).ennreal_ofReal.aemeasurable,
      lintegral_lintegral_normalizedIndicator_sq hF]
    exact measure_lt_top _ _
  have h2 : Integrable (fun p : ℝ × ℝ => g p.2 ^ 2) (ν.prod μ) :=
    (Lp.memLp g).integrable_sq.comp_snd ν
  have hint : Integrable (Function.uncurry fun x t => normalizedIndicator F x t * g t)
      (ν.prod μ) := by
    refine (h1.add h2).mono' (hk.stronglyMeasurable.mul
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    show |normalizedIndicator F p.1 p.2 * g p.2| ≤ normalizedIndicator F p.1 p.2 ^ 2 + g p.2 ^ 2
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (normalizedIndicator F p.1 p.2 + g p.2)]
    · nlinarith [sq_nonneg (normalizedIndicator F p.1 p.2 - g p.2)]
  calc ∫ x, ⟪normalizedIndicatorLp μ F x, g⟫ ∂ν
      = ∫ x, ∫ t, normalizedIndicator F x t * g t ∂μ ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [ae_memLp_normalizedIndicator (μ := μ) hF] with x hx
        rw [inner_normalizedIndicatorLp,
          indicator_of_mem (show x ∈ {x | MemLp (normalizedIndicator F x) 2 μ} from hx)]
    _ = ∫ t, ∫ x, normalizedIndicator F x t * g t ∂ν ∂μ := integral_integral_swap hint
    _ = 0 := by simp_rw [integral_mul_const, integral_normalizedIndicator hF, zero_mul,
        integral_zero]

/-- `E‖Z(X)‖² = μ{t : F(t)(1 − F(t)) ≠ 0}` in `ℝ≥0∞`, for `X ∼ ν` with distribution function
`F`. -/
theorem lintegral_norm_sq_normalizedIndicatorLp (hF : ∀ t, ν.real (Iic t) = F t) :
    ∫⁻ x, ENNReal.ofReal (‖normalizedIndicatorLp μ F x‖ ^ 2) ∂ν =
      μ {t | F t * (1 - F t) ≠ 0} := by
  rw [← lintegral_lintegral_normalizedIndicator_sq hF]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_memLp_normalizedIndicator (μ := μ) hF] with x hx
  exact ofReal_norm_sq_normalizedIndicatorLp hx

end Lp

/-! ### Example 1.8.6 -/

section Example

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
  {F : ℝ → ℝ}

omit [IsProbabilityMeasure P] [IsFiniteMeasure μ] [MeasurableSpace (Lp ℝ 2 μ)]
  [BorelSpace (Lp ℝ 2 μ)] in
theorem measureReal_map_Iic {X : Ω → ℝ} (hX : Measurable X)
    (hF : ∀ t, P.real {ω | X ω ≤ t} = F t) (t : ℝ) : (P.map X).real (Iic t) = F t := by
  rw [map_measureReal_apply hX measurableSet_Iic]
  exact hF t

/-- **The second moment of `Z₁` (the note on Example 1.8.6, p. 51)**: for `X` with distribution
function `F`, `E‖Z(X)‖² = μ{t : 0 < F(t) < 1}`. The book states `E‖Z₁‖² = μ(ℝ)`; the two agree if
and only if `μ{t : F(t) ∈ {0, 1}} = 0`. In either case `E‖Z₁‖² ≤ μ(ℝ) < ∞`, which is all the
example uses. -/
theorem integral_norm_sq_normalizedIndicatorLp {X : Ω → ℝ} (hX : Measurable X)
    (hF : ∀ t, P.real {ω | X ω ≤ t} = F t) :
    ∫ ω, ‖normalizedIndicatorLp μ F (X ω)‖ ^ 2 ∂P = μ.real {t | 0 < F t ∧ F t < 1} := by
  have hν := measureReal_map_Iic hX hF
  have hZ := measurable_normalizedIndicatorLp (μ := μ) (measurable_of_cdf hν)
  have hm : Measurable fun x => ‖normalizedIndicatorLp μ F x‖ ^ 2 := hZ.norm.pow_const 2
  rw [← integral_map hX.aemeasurable hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hm.aestronglyMeasurable, lintegral_norm_sq_normalizedIndicatorLp hν]
  have hset : {t | F t * (1 - F t) ≠ 0} = {t | 0 < F t ∧ F t < 1} := by
    ext t
    have h0 : 0 ≤ F t := by rw [← hν t]; exact measureReal_nonneg
    have h1 : F t ≤ 1 := by rw [← hν t]; exact measureReal_le_one
    simp only [mem_ofPred_eq, ne_eq, mul_eq_zero, not_or, sub_eq_zero]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨lt_of_le_of_ne h0 (Ne.symm ha), lt_of_le_of_ne h1 (Ne.symm hb)⟩
    · rintro ⟨ha, hb⟩
      exact ⟨ha.ne', hb.ne'⟩
  rw [hset, measureReal_def]

/-- `E‖Z(X)‖² < ∞` (Example 1.8.6, p. 51). -/
theorem memLp_norm_normalizedIndicatorLp {X : Ω → ℝ} (hX : Measurable X)
    (hF : ∀ t, P.real {ω | X ω ≤ t} = F t) :
    MemLp (fun ω => ‖normalizedIndicatorLp μ F (X ω)‖) 2 P := by
  have hν := measureReal_map_Iic hX hF
  have hZ := measurable_normalizedIndicatorLp (μ := μ) (measurable_of_cdf hν)
  have hm : Measurable fun ω => ‖normalizedIndicatorLp μ F (X ω)‖ := (hZ.comp hX).norm
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
    ← lintegral_map (hZ.norm.pow_const 2).ennreal_ofReal hX,
    lintegral_norm_sq_normalizedIndicatorLp hν]
  exact measure_lt_top _ _

/-- **Example 1.8.6 (Anderson–Darling statistic)** (p. 51): let `X₀, X₁, …` be i.i.d. real random
variables with distribution function `F`, and `μ` a finite Borel measure on `ℝ`. The random
elements `Zᵢ = normalizedIndicatorLp μ F Xᵢ` of `L₂(ℝ, μ)`,
`Zᵢ(t) = (1{Xᵢ ≤ t} − F(t))/√(F(t)(1 − F(t)))`, satisfy the hypotheses of Example 1.8.5, so
`n^{-1/2} ∑_{i<n} Zᵢ` converges weakly to a tight Borel law `G` on `L₂(μ)` with Gaussian
marginals `⟨G, h⟩ ∼ N(0, E⟨Z₁, h⟩²)`, and the statistics
`∫ n(𝔽ₙ − F)²/(F(1 − F)) dμ` converge weakly to the law of `∫ G(t)² dμ(t)` under `G`. The
choice `μ` = the law of `X₁` gives the Anderson–Darling statistic. Conventions: `0/0 = 0` where
`F(t) ∈ {0, 1}`; `Zᵢ` is set to `0` on the null event that `t ↦ Zᵢ(t)` is not square integrable,
so the statistic equals `‖n^{-1/2} ∑ Zᵢ‖²` almost surely. See the module docstring for the
book's `E‖Z₁‖² = μ(ℝ)`. -/
theorem exists_weakConv_andersonDarlingStat {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hF : ∀ t, P.real {ω | X 0 ω ≤ t} = F t) :
    ∃ G : Measure (Lp ℝ 2 μ), IsProbabilityMeasure G ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (Lp ℝ 2 μ), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ G K) ∧
      (∀ h : Lp ℝ 2 μ, G.map (fun x => ⟪x, h⟫) =
        gaussianReal 0 (∫ ω, ⟪normalizedIndicatorLp μ F (X 0 ω), h⟫ ^ 2 ∂P).toNNReal) ∧
      WeakConv (fun _ : ℕ => P)
        (fun n ω => (√n)⁻¹ • ∑ k ∈ Finset.range n, normalizedIndicatorLp μ F (X k ω)) atTop G ∧
      WeakConv (fun _ : ℕ => P) (fun n ω => andersonDarlingStat μ F n fun k => X k ω) atTop
        (G.map fun x => ∫ t, x t ^ 2 ∂μ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have hν := measureReal_map_Iic (hX 0) hF
  have hFm := measurable_of_cdf hν
  have hZ := measurable_normalizedIndicatorLp (μ := μ) hFm
  have hXZ : ∀ k, Measurable fun ω => normalizedIndicatorLp μ F (X k ω) := fun k =>
    hZ.comp (hX k)
  have h0 : ∀ g : Lp ℝ 2 μ, ∫ ω, ⟪normalizedIndicatorLp μ F (X 0 ω), g⟫ ∂P = 0 := fun g => by
    rw [← integral_map (hX 0).aemeasurable (measurable_inner_const hZ g).aestronglyMeasurable]
    exact integral_inner_normalizedIndicatorLp hν g
  obtain ⟨G, hG, hGt, hw, hm⟩ := exists_weakConv_inv_sqrt_smul_sum (H := Lp ℝ 2 μ)
    (X := fun k ω => normalizedIndicatorLp μ F (X k ω)) hXZ
    (hindep.comp (fun _ => normalizedIndicatorLp μ F) fun _ => hZ) (fun k => (hident k).comp hZ)
    h0 (memLp_norm_normalizedIndicatorLp (hX 0) hF)
  refine ⟨G, hG, hGt, hm, hw, ?_⟩
  have hfun : (fun x : Lp ℝ 2 μ => ∫ t, x t ^ 2 ∂μ) = fun x => ‖x‖ ^ 2 := by
    ext x
    rw [norm_sq_lpTwo_eq_integral_sq]
  rw [hfun]
  have hnorm := hw.map (g := fun x : Lp ℝ 2 μ => ‖x‖ ^ 2) (continuous_norm.pow 2)
  -- the statistic equals the squared norm almost surely
  have hgood : ∀ᵐ ω ∂P, ∀ k, MemLp (normalizedIndicator F (X k ω)) 2 μ := by
    refine ae_all_iff.2 fun k => ae_of_ae_map
      (p := fun x => MemLp (normalizedIndicator F x) 2 μ) (hX k).aemeasurable ?_
    rw [(hident k).map_eq]
    exact ae_memLp_normalizedIndicator hν
  have hv : ∀ t, 0 ≤ F t * (1 - F t) := mul_one_sub_nonneg_of_cdf hν
  refine hnorm.of_distTendstoOuterProb fun ε hε => tendsto_const_nhds.congr fun n => ?_
  refine (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hgood)).symm
  intro hall
  have h' : ε < dist (‖(√n)⁻¹ • ∑ k ∈ Finset.range n, normalizedIndicatorLp μ F (X k ω)‖ ^ 2)
      (andersonDarlingStat μ F n fun k => X k ω) := hω
  rw [norm_sq_inv_sqrt_smul_sum_normalizedIndicatorLp hv n fun k _ => hall k, dist_self] at h'
  exact absurd h' (not_lt.2 hε.le)

end Example

/-! ### Non-vacuity -/

section NonVacuity

noncomputable local instance : MeasurableSpace (Lp ℝ 2 (gaussianReal 0 1)) := borel _

local instance : BorelSpace (Lp ℝ 2 (gaussianReal 0 1)) := ⟨rfl⟩

/-- **Non-vacuity of Example 1.8.6**: the coordinates of `ℝ^ℕ` under the product of standard
normal laws are i.i.d. with distribution function `F = Φ`, and with `μ = N(0, 1)` (the law of the
observations) the statistic is the Anderson–Darling statistic; it converges weakly to the law of
`∫ G² dμ` for a Borel probability law `G` on `L₂(μ)`. -/
example : let P := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let F : ℝ → ℝ := fun t => P.real {ω | ω 0 ≤ t}
    ∃ G : Measure (Lp ℝ 2 (gaussianReal 0 1)), IsProbabilityMeasure G ∧
      WeakConv (fun _ : ℕ => P) (fun n ω => andersonDarlingStat (gaussianReal 0 1) F n ω) atTop
        (G.map fun x => ∫ t, x t ^ 2 ∂gaussianReal 0 1) := by
  intro P F
  have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℝ => ω k) P (gaussianReal 0 1) :=
    fun k => measurePreserving_eval_infinitePi _ k
  have hind : iIndepFun (fun k (ω : ℕ → ℝ) => ω k) P :=
    iIndepFun_infinitePi (X := fun _ => (id : ℝ → ℝ)) fun _ => measurable_id
  have hid : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → ℝ => ω k) (fun ω => ω 0) P P := fun k =>
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [(hmp k).map_eq, (hmp 0).map_eq]⟩
  obtain ⟨G, hG, -, -, -, h⟩ := exists_weakConv_andersonDarlingStat (μ := gaussianReal 0 1)
    (P := P) (X := fun k ω => ω k) (fun k => measurable_pi_apply k) hind hid (F := F)
    fun _ => rfl
  exact ⟨G, hG, h⟩

end NonVacuity

end EmpiricalProcess

