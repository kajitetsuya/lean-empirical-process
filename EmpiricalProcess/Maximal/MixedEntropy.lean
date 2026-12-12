/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.GenericChainingTwoMetrics
import EmpiricalProcess.Maximal.SubGaussianBernsteinExtra
import EmpiricalProcess.Donsker.Reduction
import EmpiricalProcess.VC.Hulls

/-!
# Mixed entropy: Bernstein chaining for the empirical process (Theorem 2.14.21)

van der Vaart and Wellner (2023), §2.14.3, Theorem 2.14.21 (pp. 341–342): for a separable class
`𝓕` with `P f² ≤ δ²`,
`E* ‖𝔾ₙ‖_𝓕 ≲ ∫₀^δ √(1 + log N(ε, 𝓕, L₂(P))) dε +
  n^{−1/2} ∫₀^{diam(𝓕, ‖·‖_∞)} (1 + log N(ε, 𝓕, ‖·‖_∞)) dε`.

## Proof (the book's)

Bernstein's inequality (Lemma 2.2.10 with Example 2.2.11, inverted as on p. 153) shows that
`P(|𝔾ₙ(f − g)| > x d₁(f, g) + √x d₂(f, g)) ≤ 2 e^{−x}` with `d₂ = 2‖f − g‖_{P,2}` and
`d₁ = 2‖f − g‖_∞/√n` (`measure_mixedTail_empProc_le`). Theorem 2.2.19 (generic chaining with two
metrics) and Lemma 2.2.15 (`γ_p` bounded by the covering integral with `ψ_p⁻¹`) then bound
`E sup_{f,g} |𝔾ₙ f − 𝔾ₙ g|`; if `0 ∈ 𝓕` this dominates `E ‖𝔾ₙ‖_𝓕`.

## Main results

* `mixedL2PseudoEMetric`, `mixedSupPseudoEMetric`: the two semimetrics `2‖f − g‖_{P,2}` and
  `(2/√n) ‖f − g‖_∞` on `𝓕` (extended values).
* `exists_gammaFunctional_le_coveringNumberIntegral`: `γ_p(T, d) ≤ K ∫₀^η ψ_p⁻¹(N(ε, T, d)) dε`
  (Lemmas 2.2.15 and 2.2.17 combined).
* `exists_lintegral_iSup_sub_empProc_le_mixedEntropy`: **Theorem 2.14.21** for the increments.
* `exists_lintegral_iSup_empProc_le_mixedEntropy`: **Theorem 2.14.21**, `0 ∈ 𝓕`.

## Deviations from the book

* "Separable" is replaced by "countable" (the supremum is then measurable and `E* = E`).
* The members of `𝓕` are measurable and `P`-integrable; no bound `P f² ≤ δ²` is needed: the
  upper limits `η₂`, `η₁` of the integrals are any bounds for the diameters of `𝓕` in the two
  semimetrics (with `P f² ≤ δ²`, `η₂ = 4δ` works; after the rescaling below the `L₂` integral
  then runs over `[0, 2δ]` instead of the book's `[0, δ]`).
* The integrands are the library's `ψ₂⁻¹(N) = √(log(1 + N))` and `ψ₁⁻¹(N) = log(1 + N)` (at most
  the book's `√(1 + log N)` and `1 + log N`), with covering numbers in the scaled semimetrics.
  Since `N(ε, 𝓕, c d) = N(ε/c, 𝓕, d)`, the substitution `ε = c u` turns them into
  `2 ∫ ψ₂⁻¹(N(u, 𝓕, L₂(P))) du` and `(2/√n) ∫ ψ₁⁻¹(N(u, 𝓕, ‖·‖_∞)) du`, the book's form up
  to the upper limits of integration and a constant; the substitution itself is not
  formalized.
* The constant is the library's, universal (it does not depend on `P`, `n` or `𝓕`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The two semimetrics -/

/-- The semimetric `2 ‖f − g‖_{P,2}` on a class `𝓕` (extended values). -/
@[instance_reducible]
noncomputable def mixedL2PseudoEMetric (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) :
    PseudoEMetricSpace 𝓕 where
  edist f g := 2 * eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P
  edist_self f := by simp
  edist_comm f g := by
    show 2 * eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P = 2 * eLpNorm ((g : 𝒳 → ℝ) - (f : 𝒳 → ℝ)) 2 P
    rw [eLpNorm_sub_comm]
  edist_triangle f g h := by
    show 2 * eLpNorm ((f : 𝒳 → ℝ) - (h : 𝒳 → ℝ)) 2 P ≤
      2 * eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P + 2 * eLpNorm ((g : 𝒳 → ℝ) - (h : 𝒳 → ℝ)) 2 P
    calc 2 * eLpNorm ((f : 𝒳 → ℝ) - (h : 𝒳 → ℝ)) 2 P
        = 2 * eLpNorm (((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) + ((g : 𝒳 → ℝ) - (h : 𝒳 → ℝ))) 2 P := by
          congr 2; abel
      _ ≤ 2 * (eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P +
            eLpNorm ((g : 𝒳 → ℝ) - (h : 𝒳 → ℝ)) 2 P) := by
          gcongr; exact eLpNorm_add_le (by norm_num)
      _ = _ := mul_add _ _ _

/-- The uniform distance `‖f − g‖_∞ = sup_x |f x − g x|` (extended values). -/
noncomputable def supEDist (f g : 𝒳 → ℝ) : ℝ≥0∞ := ⨆ x, ‖f x - g x‖ₑ

omit [MeasurableSpace 𝒳] in
theorem supEDist_comm (f g : 𝒳 → ℝ) : supEDist f g = supEDist g f := by
  unfold supEDist
  congr 1; funext x; rw [enorm_sub_rev]

omit [MeasurableSpace 𝒳] in
theorem supEDist_triangle (f g h : 𝒳 → ℝ) : supEDist f h ≤ supEDist f g + supEDist g h := by
  refine iSup_le fun x => ?_
  calc ‖f x - h x‖ₑ = ‖(f x - g x) + (g x - h x)‖ₑ := by congr 1; ring
    _ ≤ ‖f x - g x‖ₑ + ‖g x - h x‖ₑ := enorm_add_le _ _
    _ ≤ supEDist f g + supEDist g h :=
        add_le_add (le_iSup (fun x => ‖f x - g x‖ₑ) x) (le_iSup (fun x => ‖g x - h x‖ₑ) x)

/-- The semimetric `(2/√n) ‖f − g‖_∞` on a class `𝓕` (extended values). -/
@[instance_reducible]
noncomputable def mixedSupPseudoEMetric (n : ℕ) (𝓕 : Set (𝒳 → ℝ)) : PseudoEMetricSpace 𝓕 where
  edist f g := ENNReal.ofReal (2 / √n) * supEDist (f : 𝒳 → ℝ) g
  edist_self f := by simp [supEDist]
  edist_comm f g := by
    show ENNReal.ofReal (2 / √n) * supEDist (f : 𝒳 → ℝ) g =
      ENNReal.ofReal (2 / √n) * supEDist (g : 𝒳 → ℝ) f
    rw [supEDist_comm]
  edist_triangle f g h := by
    show ENNReal.ofReal (2 / √n) * supEDist (f : 𝒳 → ℝ) h ≤
      ENNReal.ofReal (2 / √n) * supEDist (f : 𝒳 → ℝ) g +
        ENNReal.ofReal (2 / √n) * supEDist (g : 𝒳 → ℝ) h
    rw [← mul_add]
    gcongr
    exact supEDist_triangle _ _ _

/-! ### The Bernstein tail of the empirical process -/

/-- **Bernstein's inequality for the empirical process** (proof of Theorem 2.14.21, p. 342, from
Lemma 2.2.10, Example 2.2.11 and the inversion on p. 153). For a measurable `h` with `|h| ≤ c`
and `y > 0`,
`Pⁿ(|𝔾ₙ h| > 2 ‖h‖_{P,2} √y + (2c/√n) y) ≤ 2 e^{−y}`. -/
theorem measure_mixedTail_empProc_le (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {h : 𝒳 → ℝ} (hm : Measurable h) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x, |h x| ≤ c)
    {y : ℝ} (hy : 0 < y) :
    (Measure.pi fun _ : Fin n => P)
        {ω | 2 * (eLpNorm h 2 P).toReal * √y + 2 * c / √n * y < |empProc P h ω|} ≤
      ENNReal.ofReal (2 * exp (-y)) := by
  set μ := Measure.pi fun _ : Fin n => P with hμ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have hmem : MemLp h 2 P := MemLp.of_bound hm.aestronglyMeasurable c
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  set L := (eLpNorm h 2 P).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLeq : eLpNorm h 2 P = ENNReal.ofReal L := (ENNReal.ofReal_toReal hmem.eLpNorm_ne_top).symm
  set Z : (Fin n → 𝒳) → ℝ := fun ω => empProc P h ω with hZ
  have hthr0 : 0 ≤ 2 * L * √y + 2 * c / √n * y := by positivity
  rcases eq_or_lt_of_le hL0 with hL0' | hLpos
  · -- `‖h‖_{P,2} = 0`: `h = 0` a.e. and `𝔾ₙ h = 0` a.e.
    have hzero : eLpNorm h 2 P = 0 := by rw [hLeq, ← hL0', ENNReal.ofReal_zero]
    have hae : h =ᵐ[P] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num)).1 hzero
    have hint0 : ∫ x, h x ∂P = 0 := by rw [integral_congr_ae hae]; simp
    have haeY : ∀ i : Fin n, (fun ω : Fin n → 𝒳 => h (ω i)) =ᵐ[μ] 0 := fun i =>
      (measurePreserving_eval (μ := fun _ : Fin n => P) i).quasiMeasurePreserving.ae_eq_comp hae
    have haeZ : ∀ᵐ ω ∂μ, Z ω = 0 := by
      have := ae_all_iff.2 haeY
      filter_upwards [this] with ω hω
      simp only [hZ, empProc, hint0, sub_zero]
      rw [Finset.sum_eq_zero fun i _ => hω i, mul_zero]
    have hnull : μ {ω | 2 * L * √y + 2 * c / √n * y < |Z ω|} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 haeZ)
      simp only [mem_ofPred_eq] at hω ⊢
      intro h0
      rw [h0, abs_zero] at hω
      linarith
    rw [hnull]; exact bot_le
  -- `‖h‖_{P,2} > 0`
  set v := L ^ 2 with hv
  have hv0 : 0 < v := by positivity
  set Y : Fin n → (Fin n → 𝒳) → ℝ := fun i ω => h (ω i) with hY
  have hind : iIndepFun Y μ := iIndepFun_pi (X := fun _ : Fin n => h)
    (fun _ => hm.aemeasurable)
  have hYm : ∀ i, AEMeasurable (Y i) μ := fun i => (hm.comp (measurable_pi_apply i)).aemeasurable
  have hmean : ∀ i, μ[Y i] = ∫ x, h x ∂P := fun i => by
    have hmp := measurePreserving_eval (μ := fun _ : Fin n => P) i
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  have hsq : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal v := fun i => by
    have hmp := measurePreserving_eval (μ := fun _ : Fin n => P) i
    have h1 : ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P := by
      rw [← hmp.map_eq, lintegral_map (hm.enorm.pow_const 2) hmp.measurable]
    rw [h1]
    have h2 := eLpNorm_two_sq_eq_lintegral (Q := P) hm.aestronglyMeasurable
    have h3 : ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P = ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂P := by
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [h3, ← h2, hLeq, ← ENNReal.ofReal_pow hL0]
  have h2 : (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal v := by
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp [hn.ne']) (by simp), one_mul]
  have hmom := moment_condition_of_ae_abs_le (μ := μ) (Y := Y) hc hv0.le
    (fun i => ae_of_all _ fun ω => hb (ω i)) h2
  -- the Bernstein tail of `Z`
  set b := 2 * c / (3 * √n) with hb'
  have hb0 : 0 ≤ b := by positivity
  have htail : ∀ z : ℝ, 0 < z →
      μ {ω | z < |Z ω|} ≤ ENNReal.ofReal (2 * exp (-(z ^ 2 / (2 * v + b * z)))) := by
    intro z hz
    have hB := measure_lt_abs_sum_sub_integral_le hind hYm hmom (mul_pos hsn hz)
    rw [Fintype.card_fin] at hB
    have hset : {ω | z < |Z ω|} = {ω | √n * z < |∑ i, (Y i ω - μ[Y i])|} := by
      ext ω
      have hmean' : ∀ i, ∫ x, h (x i) ∂μ = ∫ z, h z ∂P := hmean
      simp only [mem_ofPred_eq, hZ, empProc, hY, hmean', abs_mul, abs_inv, abs_of_pos hsn]
      rw [← div_eq_inv_mul, lt_div_iff₀ hsn, mul_comm]
    rw [hset]
    refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : (1 / 2) * ((√n * z) ^ 2 / (n * v + c / 3 * (√n * z))) =
        z ^ 2 / (2 * v + b * z) := by
      rw [hb', mul_pow, Real.sq_sqrt hnR.le]
      field_simp
      have hsq' := Real.mul_self_sqrt hnR.le
      linear_combination (-(z * c)) * hsq'
    rw [neg_mul, he]
  have hinv := measure_lt_abs_le_of_bernsteinTail (μ := μ) (X := Z) (by positivity : 0 < 2 * v)
    hb0 htail hy
  refine (measure_mono fun ω hω => ?_).trans hinv
  simp only [mem_ofPred_eq] at hω ⊢
  have hs : √(2 * (2 * v) * y) = 2 * L * √y := by
    rw [show 2 * (2 * v) * y = (2 * L) ^ 2 * y by rw [hv]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hby : 2 * b * y ≤ 2 * c / √n * y := by
    rw [hb']
    have : 2 * (2 * c / (3 * √n)) = (2 / 3) * (2 * c / √n) := by field_simp
    rw [this]
    have : 0 ≤ 2 * c / √n * y := by positivity
    nlinarith
  rw [hs]; linarith

/-! ### `γ_p` and the covering integral -/

/-- **Lemmas 2.2.15 and 2.2.17 combined** (pp. 157, 160): for `p ≥ 1` there is a constant `K`
depending only on `p` such that `γ_p(T, d) ≤ K ∫₀^η ψ_p⁻¹(N(ε, T, d)) dε` for every nonempty
semimetric space `T` and every `η ≥ diam T`. -/
theorem exists_gammaFunctional_le_coveringNumberIntegral {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ {T : Type*} [PseudoEMetricSpace T] [Nonempty T] (η : ℝ≥0),
      Metric.ediam (univ : Set T) ≤ η →
        gammaFunctional T p ≤ K * coveringNumberIntegral (psiExp p) T η := by
  have hψ4 : 1 ≤ psiExp p 4 := by
    rw [psiExp]
    have h1 : (1 : ℝ) ≤ 4 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
    have := Real.add_one_le_exp ((4 : ℝ) ^ p)
    linarith
  obtain ⟨K₁, hK₁⟩ := exists_gammaFunctional_le (p := p) (by linarith)
  obtain ⟨K₂, hK₂⟩ := (isYoung_psiExp hp).exists_admissible_le_coveringNumberIntegral hψ4
  refine ⟨K₁ * K₂, fun {T} _ _ η hη => ?_⟩
  obtain ⟨S, hS, _, hsum⟩ := hK₂ η hη
  calc gammaFunctional T p ≤ K₁ * ⨆ t, chainSum S t := hK₁ S hS
    _ ≤ K₁ * (K₂ * coveringNumberIntegral (psiExp p) T η) := by
        gcongr
        exact (iSup_chainSum_le S).trans hsum
    _ = ((K₁ * K₂ : ℝ≥0) : ℝ≥0∞) * coveringNumberIntegral (psiExp p) T η := by
        push_cast; ring

/-! ### Theorem 2.14.21 -/

/-- **Theorem 2.14.21** (p. 342), for the increments. There is a universal constant `K` such
that for every probability measure `P`, every `n ≥ 1` and every nonempty countable class `𝓕` of
measurable `P`-integrable functions,
`E sup_{f,g ∈ 𝓕} |𝔾ₙ f − 𝔾ₙ g| ≤ K (∫₀^{η₂} ψ₂⁻¹(N(ε, 𝓕, d₂)) dε + ∫₀^{η₁} ψ₁⁻¹(N(ε, 𝓕, d₁)) dε)`
with `d₂ = 2‖f − g‖_{P,2}` (`mixedL2PseudoEMetric`), `d₁ = (2/√n)‖f − g‖_∞`
(`mixedSupPseudoEMetric`) and `η_p` at least the `d_p`-diameter of `𝓕`. The expectation is the
lower integral of the supremum over `𝓕 × 𝓕` under `Pⁿ`. See the module docstring for the
comparison with the book's integrals. -/
theorem exists_lintegral_iSup_sub_empProc_le_mixedEntropy :
    ∃ K : ℝ≥0, ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
      {n : ℕ}, 0 < n → ∀ (𝓕 : Set (𝒳 → ℝ)), 𝓕.Countable → 𝓕.Nonempty →
      (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, Integrable f P) → ∀ η₁ η₂ : ℝ≥0,
      @Metric.ediam 𝓕 (mixedSupPseudoEMetric n 𝓕).toEDist univ ≤ η₁ →
      @Metric.ediam 𝓕 (mixedL2PseudoEMetric P 𝓕).toEDist univ ≤ η₂ →
      ∫⁻ ω, ⨆ f : 𝓕, ⨆ g : 𝓕, ‖empProc P f ω - empProc P g ω‖ₑ
          ∂(Measure.pi fun _ : Fin n => P) ≤
        K * (@coveringNumberIntegral (psiExp 2) 𝓕 (mixedL2PseudoEMetric P 𝓕) η₂ +
          @coveringNumberIntegral (psiExp 1) 𝓕 (mixedSupPseudoEMetric n 𝓕) η₁) := by
  obtain ⟨K₁, hK₁⟩ := exists_gammaFunctional_le_coveringNumberIntegral (p := 1) le_rfl
  obtain ⟨K₂, hK₂⟩ := exists_gammaFunctional_le_coveringNumberIntegral (p := 2) (by norm_num)
  refine ⟨38 * max K₁ K₂, fun {𝒳} _ P _ n hn 𝓕 hc hne hm hint η₁ η₂ hη₁ hη₂ => ?_⟩
  have : Nonempty 𝓕 := hne.to_subtype
  have : Countable 𝓕 := hc.to_subtype
  set m₁ := mixedSupPseudoEMetric n 𝓕
  set m₂ := mixedL2PseudoEMetric P 𝓕
  set μ := Measure.pi fun _ : Fin n => P
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set X : 𝓕 → (Fin n → 𝒳) → ℝ := fun f ω => empProc P f ω
  have hXm : ∀ t, AEMeasurable (X t) μ := fun t => by
    refine (Measurable.const_mul ?_ _).aemeasurable
    exact Finset.measurable_sum _ fun i _ =>
      ((hm t t.2).comp (measurable_pi_apply i)).sub measurable_const
  have hsub : ∀ (s t : 𝓕) ω, X s ω - X t ω = empProc P ((s : 𝒳 → ℝ) - t) ω := by
    intro s t ω
    simp only [X, empProc, Pi.sub_apply, integral_sub (hint s s.2) (hint t t.2)]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 2; funext i; ring
  have htail : ∀ s t (x : ℝ), 0 < x → μ {ω | ENNReal.ofReal x * @edist 𝓕 m₁.toEDist s t +
      ENNReal.ofReal √x * @edist 𝓕 m₂.toEDist s t < ‖X s ω - X t ω‖ₑ} ≤
        ENNReal.ofReal (2 * Real.exp (-x)) := by
    intro s t x hx
    set h : 𝒳 → ℝ := (s : 𝒳 → ℝ) - t with hh
    have hhm : Measurable h := (hm s s.2).sub (hm t t.2)
    have hd₁ : @edist 𝓕 m₁.toEDist s t = ENNReal.ofReal (2 / √n) * supEDist (s : 𝒳 → ℝ) t := rfl
    have hd₂ : @edist 𝓕 m₂.toEDist s t = 2 * eLpNorm h 2 P := rfl
    by_cases htop : supEDist (s : 𝒳 → ℝ) t = ⊤
    · have : ENNReal.ofReal x * @edist 𝓕 m₁.toEDist s t = ⊤ := by
        rw [hd₁, htop, ENNReal.mul_top (by simp; positivity), ENNReal.mul_top (by simp [hx])]
      simp [this]
    set c := (supEDist (s : 𝒳 → ℝ) t).toReal with hcdef
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hceq : supEDist (s : 𝒳 → ℝ) t = ENNReal.ofReal c := (ENNReal.ofReal_toReal htop).symm
    have hbd : ∀ z, |h z| ≤ c := fun z => by
      have : ‖h z‖ₑ ≤ supEDist (s : 𝒳 → ℝ) t :=
        le_iSup (fun z => ‖(s : 𝒳 → ℝ) z - (t : 𝒳 → ℝ) z‖ₑ) z
      rw [hceq, Real.enorm_eq_ofReal_abs] at this
      exact (ENNReal.ofReal_le_ofReal_iff hc0).1 this
    have hmem : MemLp h 2 P := MemLp.of_bound hhm.aestronglyMeasurable c
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbd z)
    set L := (eLpNorm h 2 P).toReal with hLdef
    have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
    have hLeq : eLpNorm h 2 P = ENNReal.ofReal L :=
      (ENNReal.ofReal_toReal hmem.eLpNorm_ne_top).symm
    refine (measure_mono fun ω hω => ?_).trans (measure_mixedTail_empProc_le P hn hhm hc0 hbd hx)
    simp only [mem_ofPred_eq] at hω ⊢
    rw [hd₁, hd₂, hceq, hLeq, hsub, Real.enorm_eq_ofReal_abs] at hω
    have h2n : (0 : ℝ) ≤ 2 / √n := by positivity
    rw [← ENNReal.ofReal_mul h2n, ← ENNReal.ofReal_mul hx.le,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg x),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hω
    have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hω
    have e1 : x * (2 / √n * c) = 2 * c / √n * x := by ring
    have e2 : √x * (2 * L) = 2 * L * √x := by ring
    rw [e1, e2] at hlt
    linarith
  have hsep : (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
      fun ω => ⨆ s ∈ (univ : Set 𝓕), ⨆ t ∈ (univ : Set 𝓕), ‖X s ω - X t ω‖ₑ :=
    ae_of_all _ fun ω => by simp
  have hmain := (genericChaining_twoMetrics m₁ m₂ X hXm htail countable_univ hsep).1
  have hg₁ := @hK₁ 𝓕 m₁ _ η₁ hη₁
  have hg₂ := @hK₂ 𝓕 m₂ _ η₂ hη₂
  have hm1 : (K₁ : ℝ≥0∞) ≤ (max K₁ K₂ : ℝ≥0) := by exact_mod_cast le_max_left K₁ K₂
  have hm2 : (K₂ : ℝ≥0∞) ≤ (max K₁ K₂ : ℝ≥0) := by exact_mod_cast le_max_right K₁ K₂
  calc ∫⁻ ω, ⨆ f : 𝓕, ⨆ g : 𝓕, ‖empProc P f ω - empProc P g ω‖ₑ ∂μ
      ≤ 38 * (@gammaFunctional 𝓕 m₁ 1 + @gammaFunctional 𝓕 m₂ 2) := hmain
    _ ≤ 38 * ((max K₁ K₂ : ℝ≥0) * @coveringNumberIntegral (psiExp 1) 𝓕 m₁ η₁ +
          (max K₁ K₂ : ℝ≥0) * @coveringNumberIntegral (psiExp 2) 𝓕 m₂ η₂) :=
        mul_le_mul_right (add_le_add (hg₁.trans (mul_le_mul_left hm1 _))
          (hg₂.trans (mul_le_mul_left hm2 _))) 38
    _ = _ := by push_cast; ring

/-- **Theorem 2.14.21** (p. 342). Under the hypotheses of
`exists_lintegral_iSup_sub_empProc_le_mixedEntropy` and `0 ∈ 𝓕`,
`E ‖𝔾ₙ‖_𝓕 ≤ K (∫₀^{η₂} ψ₂⁻¹(N(ε, 𝓕, d₂)) dε + ∫₀^{η₁} ψ₁⁻¹(N(ε, 𝓕, d₁)) dε)`, the book's left
side (`‖𝔾ₙ‖_𝓕 = sup_{f ∈ 𝓕} |𝔾ₙ f|`). For a class without `0`, the theorem applies to
`𝓕 ∪ {0}`, whose `d_p`-diameter is at most the `d_p`-diameter of `𝓕` plus the `d_p`-radius of
`𝓕` about `0`.

Non-vacuity: `exists_lintegral_iSup_empProc_le_of_finset` (finite classes, explicit finite
right side) and the example after it (the class `{0, 1}`). -/
theorem exists_lintegral_iSup_empProc_le_mixedEntropy :
    ∃ K : ℝ≥0, ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
      {n : ℕ}, 0 < n → ∀ (𝓕 : Set (𝒳 → ℝ)), 𝓕.Countable → (0 : 𝒳 → ℝ) ∈ 𝓕 →
      (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, Integrable f P) → ∀ η₁ η₂ : ℝ≥0,
      @Metric.ediam 𝓕 (mixedSupPseudoEMetric n 𝓕).toEDist univ ≤ η₁ →
      @Metric.ediam 𝓕 (mixedL2PseudoEMetric P 𝓕).toEDist univ ≤ η₂ →
      ∫⁻ ω, ⨆ f ∈ 𝓕, ‖empProc P f ω‖ₑ ∂(Measure.pi fun _ : Fin n => P) ≤
        K * (@coveringNumberIntegral (psiExp 2) 𝓕 (mixedL2PseudoEMetric P 𝓕) η₂ +
          @coveringNumberIntegral (psiExp 1) 𝓕 (mixedSupPseudoEMetric n 𝓕) η₁) := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_sub_empProc_le_mixedEntropy
  refine ⟨K, fun {𝒳} _ P _ n hn 𝓕 hc h0 hm hint η₁ η₂ hη₁ hη₂ => ?_⟩
  refine le_trans (lintegral_mono fun ω => ?_) (hK P hn 𝓕 hc ⟨0, h0⟩ hm hint η₁ η₂ hη₁ hη₂)
  refine iSup₂_le fun f hf => ?_
  have hz : empProc P (0 : 𝒳 → ℝ) ω = 0 := by simp [empProc]
  calc ‖empProc P f ω‖ₑ = ‖empProc P (⟨f, hf⟩ : 𝓕) ω - empProc P (⟨0, h0⟩ : 𝓕) ω‖ₑ := by
        simp [hz]
    _ ≤ ⨆ g : 𝓕, ‖empProc P (⟨f, hf⟩ : 𝓕) ω - empProc P g ω‖ₑ :=
        le_iSup (fun g : 𝓕 => ‖empProc P (⟨f, hf⟩ : 𝓕) ω - empProc P g ω‖ₑ) ⟨0, h0⟩
    _ ≤ _ := le_iSup (fun f' : 𝓕 => ⨆ g : 𝓕, ‖empProc P f' ω - empProc P g ω‖ₑ) ⟨f, hf⟩


/-- For a finite semimetric space and `p ≥ 1`, the covering integral is at most
`η (log (1 + |T|))^{1/p}`: the covering numbers are at most `|T|` and `ψ_p⁻¹` is monotone. -/
theorem coveringNumberIntegral_psiExp_le_of_finite {p : ℝ} (hp : 1 ≤ p) {T : Type*}
    [PseudoEMetricSpace T] [Fintype T] (η : ℝ≥0) :
    coveringNumberIntegral (psiExp p) T η ≤
      ENNReal.ofReal (η * Real.log (1 + Fintype.card T) ^ (1 / p)) := by
  have hb : ∀ ε : ℝ, youngInv (psiExp p) (Metric.coveringNumber ε.toNNReal (univ : Set T)) ≤
      ENNReal.ofReal (Real.log (1 + Fintype.card T) ^ (1 / p)) := by
    intro ε
    have hc : ((Metric.coveringNumber ε.toNNReal (univ : Set T) : ℕ∞) : ℝ≥0∞) ≤
        (Fintype.card T : ℝ≥0∞) := by
      have h1 := Metric.coveringNumber_le_encard_self (ε := ε.toNNReal) (univ : Set T)
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at h1
      exact_mod_cast h1
    refine (youngInv_mono _ hc).trans (le_of_eq ?_)
    rw [youngInv_psiExp hp (by simp)]
    simp
  unfold coveringNumberIntegral
  calc ∫⁻ ε in Ioc (0 : ℝ) η, youngInv (psiExp p) (Metric.coveringNumber ε.toNNReal (univ : Set T))
      ≤ ∫⁻ _ in Ioc (0 : ℝ) η, ENNReal.ofReal (Real.log (1 + Fintype.card T) ^ (1 / p)) :=
        lintegral_mono fun ε => hb ε
    _ = ENNReal.ofReal (η * Real.log (1 + Fintype.card T) ^ (1 / p)) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **Theorem 2.14.21 for finite classes** (non-vacuity of
`exists_lintegral_iSup_empProc_le_mixedEntropy`): for a finite class `𝓕 ∋ 0` of measurable
integrable functions with `d_p`-diameters at most `η_p`,
`E ‖𝔾ₙ‖_𝓕 ≤ K (η₂ (log (1 + |𝓕|))^{1/2} + η₁ log (1 + |𝓕|))`, a finite bound. -/
theorem exists_lintegral_iSup_empProc_le_of_finset :
    ∃ K : ℝ≥0, ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
      {n : ℕ}, 0 < n → ∀ (𝓕 : Finset (𝒳 → ℝ)), (0 : 𝒳 → ℝ) ∈ 𝓕 →
      (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, Integrable f P) → ∀ η₁ η₂ : ℝ≥0,
      @Metric.ediam (𝓕 : Set (𝒳 → ℝ))
        (mixedSupPseudoEMetric n (𝓕 : Set (𝒳 → ℝ))).toEDist univ ≤ η₁ →
      @Metric.ediam (𝓕 : Set (𝒳 → ℝ))
        (mixedL2PseudoEMetric P (𝓕 : Set (𝒳 → ℝ))).toEDist univ ≤ η₂ →
      ∫⁻ ω, ⨆ f ∈ (𝓕 : Set (𝒳 → ℝ)), ‖empProc P f ω‖ₑ ∂(Measure.pi fun _ : Fin n => P) ≤
        K * ENNReal.ofReal (η₂ * Real.log (1 + 𝓕.card) ^ (1 / 2 : ℝ) +
          η₁ * Real.log (1 + 𝓕.card)) := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_empProc_le_mixedEntropy
  refine ⟨K, fun {𝒳} _ P _ n hn 𝓕 h0 hm hint η₁ η₂ hη₁ hη₂ => ?_⟩
  refine (hK P hn (𝓕 : Set (𝒳 → ℝ)) 𝓕.countable_toSet h0 hm hint η₁ η₂ hη₁ hη₂).trans ?_
  have h2 := @coveringNumberIntegral_psiExp_le_of_finite 2 (by norm_num) (𝓕 : Set (𝒳 → ℝ))
    (mixedL2PseudoEMetric P _) _ η₂
  have h1 := @coveringNumberIntegral_psiExp_le_of_finite 1 le_rfl (𝓕 : Set (𝒳 → ℝ))
    (mixedSupPseudoEMetric n _) _ η₁
  have hcard : Fintype.card (𝓕 : Set (𝒳 → ℝ)) = 𝓕.card := by simp
  rw [hcard] at h1 h2
  rw [div_self one_ne_zero, Real.rpow_one] at h1
  have hl : 0 ≤ Real.log (1 + 𝓕.card) := Real.log_nonneg (by linarith [(Nat.cast_nonneg
    𝓕.card : (0 : ℝ) ≤ 𝓕.card)])
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr


open Classical in
/-- **Non-vacuity of Theorem 2.14.21, concrete.** For the class `{0, 1}` of two constant
functions, any probability measure `P` and any `n ≥ 1`, both diameters are at most `2`, and
`E ‖𝔾ₙ‖_{{0,1}} ≤ K (2 (log 3)^{1/2} + 2 log 3)` with the universal `K`. -/
example : ∃ K : ℝ≥0, ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ}, 0 < n →
    ∫⁻ ω, ⨆ f ∈ ((({0, fun _ => 1} : Finset (𝒳 → ℝ))) : Set (𝒳 → ℝ)), ‖empProc P f ω‖ₑ
        ∂(Measure.pi fun _ : Fin n => P) ≤
      K * ENNReal.ofReal (2 * Real.log 3 ^ (1 / 2 : ℝ) + 2 * Real.log 3) := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_empProc_le_of_finset
  refine ⟨K, fun {𝒳} _ P _ n hn => ?_⟩
  set 𝓕 : Finset (𝒳 → ℝ) := {0, fun _ => 1} with h𝓕
  have hmem : ∀ f ∈ 𝓕, ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro f hf x
    simp only [h𝓕, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> simp
  have hdiff : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∀ x, ‖f x - g x‖ ≤ 1 := by
    intro f hf g hg x
    obtain ⟨h1, h2⟩ := hmem f hf x
    obtain ⟨h3, h4⟩ := hmem g hg x
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hm : ∀ f ∈ 𝓕, Measurable f := by
    intro f hf
    simp only [h𝓕, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> exact measurable_const
  have hint : ∀ f ∈ 𝓕, Integrable f P := by
    intro f hf
    simp only [h𝓕, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> exact integrable_const _
  have hη₁ : @Metric.ediam (𝓕 : Set (𝒳 → ℝ))
      (mixedSupPseudoEMetric n (𝓕 : Set (𝒳 → ℝ))).toEDist univ ≤ (2 : ℝ≥0) := by
    unfold Metric.ediam
    refine iSup₂_le fun f _ => iSup₂_le fun g _ => ?_
    show ENNReal.ofReal (2 / √n) * supEDist (f : 𝒳 → ℝ) g ≤ (2 : ℝ≥0)
    have hs : supEDist (f : 𝒳 → ℝ) g ≤ 1 := iSup_le fun x => by
      have := hdiff f f.2 g g.2 x
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal this
    have hn1 : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    have h2 : ENNReal.ofReal (2 / √n) ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (div_le_self (by norm_num) hn1)
    calc ENNReal.ofReal (2 / √n) * supEDist (f : 𝒳 → ℝ) g ≤ 2 * 1 := by gcongr
      _ = ((2 : ℝ≥0) : ℝ≥0∞) := by simp
  have hη₂ : @Metric.ediam (𝓕 : Set (𝒳 → ℝ))
      (mixedL2PseudoEMetric P (𝓕 : Set (𝒳 → ℝ))).toEDist univ ≤ (2 : ℝ≥0) := by
    unfold Metric.ediam
    refine iSup₂_le fun f _ => iSup₂_le fun g _ => ?_
    show 2 * eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P ≤ (2 : ℝ≥0)
    have h : eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P ≤ 1 := by
      have hb : ∀ᵐ x ∂P, ‖((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) x‖ ≤ 1 :=
        ae_of_all _ fun x => by simpa using hdiff f f.2 g g.2 x
      have := eLpNorm_le_of_ae_bound (p := 2)
        ((hm f f.2).sub (hm g g.2)).aestronglyMeasurable hb
      simpa using this
    calc 2 * eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P ≤ 2 * 1 := by gcongr
      _ = ((2 : ℝ≥0) : ℝ≥0∞) := by simp
  refine (hK P hn 𝓕 (by simp [h𝓕]) hm hint 2 2 hη₁ hη₂).trans ?_
  have hc : (𝓕.card : ℝ) ≤ 2 := by
    have : 𝓕.card ≤ 2 := Finset.card_le_two
    exact_mod_cast this
  have hl : Real.log (1 + 𝓕.card) ≤ Real.log 3 :=
    Real.log_le_log (by positivity) (by linarith)
  have hl0 : 0 ≤ Real.log (1 + 𝓕.card) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg 𝓕.card : (0 : ℝ) ≤ 𝓕.card)])
  gcongr
  · push_cast; gcongr
  · push_cast; gcongr

end EmpiricalProcess
