/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.InProbability
import EmpiricalProcess.Donsker.VCDonsker

/-!
# The empirical bootstrap for VC-subgraph classes

van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494 (first clause): the first
clause of (iii), `sup_{h∈BL₁} |E_M h(Ĝₙ) − E h(G)| → 0` in outer probability, for pointwise
measurable VC-subgraph classes with a square-integrable envelope, which are Donsker by
Theorems 2.6.7 (p. 206) and 2.5.2 (p. 192), the square-integrable-envelope case noted in the
proof of Theorem 2.6.8 (p. 207). The second clause of (iii), asymptotic measurability of `Ĝₙ`
as a map of the data and the weights jointly, is not formalized; only the conditional law of
`Ĝₙ` given the data is modelled.

The theorem `tendsto_measure_dBL_bootLawLInf` takes as hypothesis the Rademacher asymptotic
equicontinuity in mean: for every `ε > 0` there are `δ > 0` and `K₀` with
`E E_e sup_{f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ} |k^{-1/2} ∑_{i<k} eᵢ (f − g)(Xᵢ)| ≤ ε` for `k ≥ K₀`.
For a VC-subgraph class this is the bound on the expectation in the proof of Theorem 2.5.2
(pp. 192–193): at a fixed sample the expected Rademacher supremum over pairs whose sample
vectors are within `θ` is at most `C₁ θ + C₂ √(ℙₖF² θ)` (Corollary 2.2.9 with the uniform
entropy bound of Theorem 2.6.7), and the empirical radius is controlled by `δ` and the uniform
deviation `sup_{f,g} |ℙₖ(f − g)² − P(f − g)²|`, whose expectation tends to zero.

## Main results

* `exists_lintegral_radSupMean_pairDiff_le_of_countable`: the bound in mean for a countable
  VC-subgraph class on the product space `(𝒳ᵏ, Pᵏ)`.
* `exists_lintegral_radSupMean_pairDiff_le_of_vc`: the hypothesis of
  `tendsto_measure_dBL_bootLawLInf` for a pointwise measurable VC-subgraph class (Example 2.3.4,
  p. 174) with square-integrable envelope, for an i.i.d. sequence.
* `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_vc`: for such a class the empirical
  process converges weakly in `ℓ^∞(𝓕)` to a Borel probability measure `ν`, and the conditional
  law of the bootstrap process converges to `ν` in the bounded Lipschitz distance in outer
  probability.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {𝒳 : Type*}

/-! ### The Rademacher average at a fixed sample -/

/-- Integrals against the uniform law of the signs are uniform averages over `{±1}ᵏ`. -/
theorem lintegral_rademacherMeasure_eq_unifAvg {k : ℕ} (f : (Fin k → Bool) → ℝ≥0∞) :
    ∫⁻ e, f e ∂(rademacherMeasure k) = unifAvg f := by
  rw [rademacherMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, unifAvg]
  simp

variable [MeasurableSpace 𝒳]

/-- At a fixed sample of size `k`, the Rademacher average over the pair differences is at most
`√k E_e ‖ℙₖ°‖_{𝓖_δ}`, the rescaled symmetrized supremum of Lemma 2.3.1 (p. 172). -/
theorem radSupMean_pairDiff_le {P : Measure 𝒳} (𝓖 : Set (𝒳 → ℝ)) (δ : ℝ) {k : ℕ}
    (y : Fin k → 𝒳) :
    radSupMean (pairDiff 𝓖 P δ) y ≤ ENNReal.ofReal (Real.sqrt k) *
      ∫⁻ e, symmetrizedSup (closeDiffs P 𝓖 δ) k (y, e) ∂(rademacherMeasure k) := by
  rw [lintegral_rademacherMeasure_eq_unifAvg, radSupMean, unifAvg, unifAvg, mul_left_comm,
    Finset.mul_sum (a := ENNReal.ofReal (Real.sqrt k))]
  refine mul_le_mul_right (Finset.sum_le_sum (N := ℝ≥0∞) fun e _ => ?_) _
  refine iSup₂_le fun h hh => ?_
  obtain ⟨f, hf, g, hg, hfg, rfl⟩ := hh
  have hmem : f - g ∈ closeDiffs P 𝓖 δ := ⟨(f, g), ⟨hf, hg, hfg⟩, rfl⟩
  set a := ∑ i, boolSign (e i) * (f - g) (y i)
  calc ENNReal.ofReal |(√(k : ℝ))⁻¹ * a| = ENNReal.ofReal (Real.sqrt k) * ‖(k : ℝ)⁻¹ * a‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        simp only [abs_mul, abs_inv, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg (k : ℝ))]
        rw [← mul_assoc, ← div_eq_mul_inv, Real.sqrt_div_self', one_div]
    _ ≤ ENNReal.ofReal (Real.sqrt k) * symmetrizedSup (closeDiffs P 𝓖 δ) k (y, e) :=
        mul_le_mul_right (le_iSup₂_of_le (f := fun (h : 𝒳 → ℝ) _ =>
          ‖(k : ℝ)⁻¹ * ∑ i, boolSign (e i) * h (y i)‖ₑ) (f - g) hmem le_rfl) _

/-! ### The bound in mean for a countable class -/

/-- **The expected Rademacher average over the pair differences** (proof of Theorem 2.5.2,
pp. 192–193), for a countable class and `k ≥ 1`: with the per-sample Rademacher bound `hper`
(constants `C₁, C₂`, from `exists_lintegral_rademacher_pairs_le`) and `δ, t > 0`,
`E E_e sup_{𝓖_δ} |k^{-1/2} ∑ eᵢ h(Xᵢ)| ≤ M₁ (2δ + (E Dₖ/δ + δ)/2) + (C₂ t/4)(P F² + 1)`, with
`M₁ = C₁ + C₂/(2t) + 1` and `Dₖ` the uniform deviation of the squared differences. -/
theorem lintegral_radSupMean_pairDiff_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 P) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hper : ∀ {n : ℕ} (y : Fin n → 𝒳), 0 < n → ∀ (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ))),
      (∀ p ∈ S, p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖) →
      ∀ θ : ℝ≥0, 0 < θ → (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure n) ≤
        ENNReal.ofReal (C₁ * θ + C₂ * Real.sqrt (empEnvNorm y F) * Real.sqrt θ))
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    ∫⁻ y, radSupMean (pairDiff 𝓖 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
      ENNReal.ofReal (C₁ + C₂ / (2 * t) + 1) *
          (2 * ENNReal.ofReal δ + ((∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin k => P)) /
            ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
        ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal (∫ z, F z ^ 2 ∂P) + 1) := by
  set Pn := Measure.pi fun _ : Fin k => P with hPn
  have hmemL2 : ∀ f ∈ 𝓖, MemLp f 2 P := fun f hf =>
    hF2.of_le (h𝓖m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hF0 z)] using hF f hf z)
  have hmem : ∀ f ∈ 𝓖, ∀ g ∈ 𝓖, MemLp (f - g) 2 P := fun f hf g hg =>
    (hmemL2 f hf).sub (hmemL2 g hg)
  set M₁ := C₁ + C₂ / (2 * t) + 1
  set c := ENNReal.ofReal δ
  set D := fun y : Fin k → 𝒳 => sqDev P 𝓖 y
  set G := fun y : Fin k → 𝒳 => ENNReal.ofReal ((k : ℝ)⁻¹ * ∑ i, F (y i) ^ 2)
  have hDm : Measurable D := measurable_sqDev P h𝓖c h𝓖m k
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp
    (Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      (hFm.comp (measurable_pi_apply i)).pow_const 2) _)
  calc ∫⁻ y, radSupMean (pairDiff 𝓖 P δ) y ∂Pn
      ≤ ∫⁻ y, (ENNReal.ofReal M₁ * (2 * c + (D y / c + c) / 2) +
          ENNReal.ofReal (C₂ * t / 4) * (G y + 1)) ∂Pn := by
        refine lintegral_mono fun y => (radSupMean_pairDiff_le 𝓖 δ y).trans ?_
        exact ofReal_sqrt_mul_lintegral_symmetrizedSup_le hmem hk y hFm hF0 hC₁ hC₂
          (hper y hk) hδ ht
    _ = ENNReal.ofReal M₁ * (2 * c + ((∫⁻ y, D y ∂Pn) / c + c) / 2) +
          ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal (∫ z, F z ^ 2 ∂P) + 1) := by
        set a := ENNReal.ofReal M₁
        set d := ENNReal.ofReal (C₂ * t / 4)
        have hpt : ∀ y, a * (2 * c + (D y / c + c) / 2) + d * (G y + 1) =
            (a * (2 * c) + a * (c * 2⁻¹) + d) + a * (c⁻¹ * 2⁻¹) * D y + d * G y := by
          intro y
          simp only [div_eq_mul_inv]
          ring
        have hG : ∫⁻ y, G y ∂Pn = ENNReal.ofReal (∫ z, F z ^ 2 ∂P) :=
          lintegral_ofReal_empirical_sq hFm hF2 hk
        have hm1 : Measurable fun y => (a * (2 * c) + a * (c * 2⁻¹) + d) +
            a * (c⁻¹ * 2⁻¹) * D y := measurable_const.add (hDm.const_mul _)
        have hm0 : Measurable fun _ : Fin k → 𝒳 => a * (2 * c) + a * (c * 2⁻¹) + d :=
          measurable_const
        rw [lintegral_congr hpt, lintegral_add_left hm1, lintegral_add_left hm0, lintegral_const,
          measure_univ, mul_one, lintegral_const_mul _ hDm, lintegral_const_mul _ hGm, hG]
        simp only [div_eq_mul_inv]
        ring

/-- **Rademacher asymptotic equicontinuity in mean for a countable VC-subgraph class** (proof
of Theorem 2.5.2, pp. 192–193, for classes that are Donsker by Theorems 2.6.7 (p. 206) and 2.5.2
(p. 192), the square-integrable-envelope case noted in the proof of Theorem 2.6.8 (p. 207)):
for every `ε > 0` there are
`δ > 0` and `K₀` with `∫ E_e sup_{𝓖_δ} |k^{-1/2} ∑ eᵢ h(yᵢ)| dPᵏ(y) ≤ ε` for `k ≥ K₀`. -/
theorem exists_lintegral_radSupMean_pairDiff_le_of_countable {P : Measure 𝒳}
    [IsProbabilityMeasure P] (V : ℕ) {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V)
    (hF2 : MemLp F 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓖 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hper⟩ := exists_lintegral_rademacher_pairs_le (𝒳 := 𝒳) V
  have hper' : ∀ {n : ℕ} (y : Fin n → 𝒳), 0 < n → _ := fun {n} y hn =>
    hper y 𝓖 F hn hFm hF0 h𝓖m hF hV
  set B := ∫ z, F z ^ 2 ∂P
  have hB : 0 ≤ B := integral_nonneg fun z => sq_nonneg _
  set t := ε / (3 * (C₂ * (B + 1) + 1)) with ht
  have ht0 : 0 < t := div_pos hε (by positivity)
  set M₁ := C₁ + C₂ / (2 * t) + 1 with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  set δ := ε / (15 * M₁) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  set κ := ε * δ / (3 * M₁) with hκ
  have hκ0 : 0 < κ := by positivity
  have hULLN : Tendsto (fun n : ℕ => ∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P))
      atTop (𝓝 0) := tendsto_lintegral_sup_sq_sub P h𝓖c h𝓖m hV hFm hF0 hF hF2
  have hev : ∀ᶠ n in atTop, (∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P)) ≤
      ENNReal.ofReal κ :=
    (ENNReal.tendsto_nhds_zero.1 hULLN) _ (ENNReal.ofReal_pos.2 hκ0)
  obtain ⟨K₁, hK₁⟩ := (hev.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨δ, hδ0, K₁, fun k hk => ?_⟩
  obtain ⟨hkD, hk0⟩ := hK₁ k hk
  have hreal : 2 * (M₁ * (2 * δ + (κ / δ + δ) / 2) + C₂ * t / 4 * (B + 1)) ≤ ε := by
    have e1 : M₁ * δ = ε / 15 := by rw [hδ]; field_simp
    have e2 : M₁ * (κ / δ) = ε / 3 := by rw [hκ]; field_simp
    have e3 : C₂ * t * (B + 1) ≤ ε / 3 := by
      have : C₂ * t * (B + 1) ≤ (C₂ * (B + 1) + 1) * t := by nlinarith
      rw [ht] at this ⊢
      calc C₂ * (ε / (3 * (C₂ * (B + 1) + 1))) * (B + 1)
          ≤ (C₂ * (B + 1) + 1) * (ε / (3 * (C₂ * (B + 1) + 1))) := this
        _ = ε / 3 := by field_simp
    nlinarith
  refine (lintegral_radSupMean_pairDiff_le h𝓖c h𝓖m hFm hF0 hF hF2 hC₁ hC₂ hper' hδ0 ht0
    hk0).trans ?_
  set Pk := Measure.pi fun _ : Fin k => P
  calc ENNReal.ofReal M₁ * (2 * ENNReal.ofReal δ + ((∫⁻ y, sqDev P 𝓖 y ∂Pk) /
          ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
        ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal B + 1)
      ≤ 2 * (ENNReal.ofReal M₁ * (2 * ENNReal.ofReal δ + ((∫⁻ y, sqDev P 𝓖 y ∂Pk) /
          ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
        ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal B + 1)) :=
        le_mul_of_one_le_left zero_le one_le_two
    _ ≤ 2 * (ENNReal.ofReal M₁ * (2 * ENNReal.ofReal δ + (ENNReal.ofReal κ /
          ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
        ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal B + 1)) := by gcongr
    _ = ENNReal.ofReal (2 * (M₁ * (2 * δ + (κ / δ + δ) / 2) + C₂ * t / 4 * (B + 1))) :=
        ennreal_bound_eq_ofReal hM₁0.le hB (by positivity) hκ0.le hδ0
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hreal

/-! ### Transfer to an i.i.d. sequence and a pointwise measurable class -/

/-- The Rademacher average over the pair differences of a countable class of measurable
functions is measurable in the sample. -/
theorem measurable_radSupMean_pairDiff {P : Measure 𝒳} {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ f ∈ 𝓖, Measurable f) (δ : ℝ) (k : ℕ) :
    Measurable fun y : Fin k → 𝒳 => radSupMean (pairDiff 𝓖 P δ) y := by
  simp only [radSupMean_eq]
  refine measurable_unifAvg fun e => ?_
  refine measurable_supAbs_of_countable (countable_pairDiff h𝓖c δ) ?_
    (fun i => (√(k : ℝ))⁻¹ * boolSign (e i)) id fun x h => ?_
  · rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [id]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- **Rademacher asymptotic equicontinuity in mean for VC-subgraph classes** (proof of
Theorem 2.5.2, pp. 192–193, for classes that are Donsker by Theorems 2.6.7 (p. 206) and 2.5.2
(p. 192), the square-integrable-envelope case noted in the proof of Theorem 2.6.8 (p. 207)): for
an i.i.d. sequence
with law `P`, a pointwise measurable class `𝓕` (Example 2.3.4, p. 174) whose subgraphs form a VC
class and a measurable envelope `F` with `P F² < ∞`, for every `ε > 0` there are `δ > 0` and
`K₀` with `E E_e sup_{f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ} |k^{-1/2} ∑_{i<k} eᵢ (f − g)(Xᵢ)| ≤ ε` for
`k ≥ K₀`. This is the hypothesis `hrad` of `tendsto_measure_dBL_bootLawLInf`. -/
theorem exists_lintegral_radSupMean_pairDiff_le_of_vc (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) (hVC : IsVCClass (subgraph '' 𝓕)) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 (μ.map (X 0))) :
    ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε := by
  intro ε hε
  set P := μ.map (X 0)
  have : IsProbabilityMeasure P := inferInstance
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  obtain ⟨V, hV⟩ := hVC
  have hF' : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ |F z| := fun f hf z => (hF f hf z).trans (le_abs_self _)
  have hV𝓖 : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V := fun s hs =>
    hV s (hs.mono_left (image_mono h𝓖𝓕))
  obtain ⟨δ, hδ, K₀, hK₀⟩ := exists_lintegral_radSupMean_pairDiff_le_of_countable V h𝓖c
    (fun f hf => h𝓕m f (h𝓖𝓕 hf)) (continuous_abs.measurable.comp hFm) (fun z => abs_nonneg _)
    (fun f hf => hF' f (h𝓖𝓕 hf)) hV𝓖 hF2.abs hε
  refine ⟨δ, hδ, K₀, fun k hk => ?_⟩
  have hmap : Measurable fun ω (i : Fin k) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hΦ := measurable_radSupMean_pairDiff (P := P) h𝓖c (fun f hf => h𝓕m f (h𝓖𝓕 hf)) δ k
  calc ∫⁻ ω, radSupMean (pairDiff 𝓕 P δ) (fun i : Fin k => X i ω) ∂μ
      = ∫⁻ ω, radSupMean (pairDiff 𝓖 P δ) (fun i : Fin k => X i ω) ∂μ := by
        refine lintegral_congr fun ω => ?_
        exact radSupMean_pairDiff_eq hF2.abs h𝓕m hF' h𝓖𝓕 happrox δ _
    _ = ∫⁻ y, radSupMean (pairDiff 𝓖 P δ) y ∂(Measure.pi fun _ : Fin k => P) := by
        rw [← map_fun_eq_pi hX hind hid (g := fun i : Fin k => (i : ℕ)) Fin.val_injective,
          lintegral_map hΦ hmap]
    _ ≤ ENNReal.ofReal ε := hK₀ k hk

/-! ### The bootstrap for VC-subgraph classes -/

/-- **Donsker theorem and bootstrap in probability for VC-subgraph classes** (van der Vaart and
Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494 (first clause):
`sup_{h∈BL₁} |E_M h(Ĝₙ) − E h(G)| → 0` in outer probability, for classes that are Donsker by
Theorems 2.6.7 (p. 206) and 2.5.2 (p. 192), the square-integrable-envelope case noted in the
proof of Theorem 2.6.8 (p. 207); the second clause of (iii), asymptotic measurability of `Ĝₙ` as
a map of the data and the weights jointly, is not formalized, and only the conditional law of
`Ĝₙ` given the data is modelled): let `X₀, X₁, …` be i.i.d. with law `P`, let `𝓕` be a nonempty
pointwise measurable class (Example 2.3.4, p. 174) whose subgraphs form a VC class, with a
measurable envelope `F`, `P F² < ∞`. Then the empirical process converges weakly in `ℓ^∞(𝓕)` to
a Borel probability measure `ν`, and the conditional law of the Efron bootstrap process given
the data converges to the same `ν` in the bounded Lipschitz distance (§1.12, p. 72) in outer
probability: `P*(d_BL(L(Ĝₙ | X₀, …, X_{n−1}), ν) > ε) → 0` for every `ε > 0`. -/
theorem exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_vc (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) (hVC : IsVCClass (subgraph '' 𝓕))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 (μ.map (X 0))) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hF2.integrable one_le_two) hF (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hF (fun i : Fin n => X i ω)) ν})
        atTop (𝓝 0) := by
  set P := μ.map (X 0)
  have : IsProbabilityMeasure P := inferInstance
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  -- pointwise approximation implies approximation in `L₂(P)` by dominated convergence
  have happrox' : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)) := by
    intro f hf
    obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
    refine ⟨g, hg𝓖, ?_, hgf⟩
    refine tendsto_eLpNorm_sub_of_dominated (hF2.const_mul 2)
      (fun m => h𝓕m _ (h𝓖𝓕 (hg𝓖 m))) (h𝓕m f hf) (fun m z => ?_) hgf
    have h1 := hF _ (h𝓖𝓕 (hg𝓖 m)) z
    have h2 := hF f hf z
    calc |g m z - f z| ≤ |g m z| + |f z| := abs_sub _ _
      _ ≤ 2 * F z := by linarith
  have hpm' : IsPointwiseMeasurable 𝓕 := ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩
  exact exists_weakConv_and_tendsto_measure_dBL_bootLawLInf hX hind hid hpm' hF2 hF
    (fun _ hε => exists_finite_net_of_vc hVC h𝓕m hFm hF hF2 hε)
    (fun _ hx _ hη => eventually_measure_empProc_le_of_vc_of_forall μ X hX hind hid hVC h𝓕m
      hFm hF hF2 h𝓖𝓕 h𝓖c happrox' hx hη)
    (exists_lintegral_radSupMean_pairDiff_le_of_vc hX hind hid hpm' hVC hFm hF hF2)

end EmpiricalProcess
