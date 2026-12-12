/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Rademacher
import EmpiricalProcess.Donsker.UniformEntropy
import EmpiricalProcess.Symmetrization.Basic

/-!
# A uniform law of large numbers for squared differences

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., proof of
Theorem 2.5.2, p. 193: for a VC-subgraph class `𝓖` with square-integrable envelope `F`, the
class `𝓕²_∞ = {(f − g)² : f, g ∈ 𝓖}` satisfies the uniform law of large numbers,
`E sup_{f, g ∈ 𝓖} |(ℙₙ − P)(f − g)²| → 0`. The book obtains this from Theorem 2.4.3 (p. 186),
whose sufficiency part is `EmpiricalProcess.Donsker.GlivenkoCantelliEntropy` (a later module);
here it is proved directly, following the proof of Theorem 2.4.3: the envelope is truncated at
`M`, the truncated class is symmetrized (Lemma 2.3.1), and at a fixed sample the Rademacher
process is bounded by its covering integral (Corollary 2.2.9 and Theorem 2.6.7), which gives the
rate `n^{-1/2}` for the truncated part.

## Main declarations

* `sqTrunc F M f g = (f − g)² 1{F ≤ M}` and `sqTruncClass 𝓖 F M`, the truncated class.
* `sqTruncVec`: the map `(a, b) ↦ (√n (aᵢ − bᵢ)² 1{F(yᵢ) ≤ M})ᵢ` sending sample vectors of
  `f, g` to the sample vector of `sqTrunc F M f g`, with the Lipschitz bound
  `edist_sqTruncVec_le`.
* `exists_lintegral_symmetrizedSup_sqTruncClass_le`: the conditional bound
  `E_ε ‖ℙₙ°‖_{trunc} ≤ n^{-1/2} (C₁ + C₂ ℙₙ(F + 1)²)`.
* `enorm_mean_sq_sub_le`: the truncation step.
* `lintegral_sup_sq_sub_le`: the bound for fixed `n` and `M`.
* `tendsto_lintegral_sup_sq_sub`: the uniform law of large numbers in `L¹`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The truncated squared differences -/

/-- The truncated squared difference `(f − g)² 1{F ≤ M}`. -/
noncomputable def sqTrunc (F : 𝒳 → ℝ) (M : ℝ) (f g : 𝒳 → ℝ) : 𝒳 → ℝ :=
  {z | F z ≤ M}.indicator fun z => (f z - g z) ^ 2

/-- The class `{(f − g)² 1{F ≤ M} : f, g ∈ 𝓖}`. -/
noncomputable def sqTruncClass (𝓖 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (M : ℝ) : Set (𝒳 → ℝ) :=
  image2 (sqTrunc F M) 𝓖 𝓖

theorem measurable_sqTrunc {F : 𝒳 → ℝ} (hF : Measurable F) (M : ℝ) {f g : 𝒳 → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (sqTrunc F M f g) :=
  ((hf.sub hg).pow_const 2).indicator (measurableSet_le hF measurable_const)

omit [MeasurableSpace 𝒳] in
theorem sqTrunc_nonneg (F : 𝒳 → ℝ) (M : ℝ) (f g : 𝒳 → ℝ) (z : 𝒳) : 0 ≤ sqTrunc F M f g z :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) z

omit [MeasurableSpace 𝒳] in
theorem sqTrunc_le {F : 𝒳 → ℝ} (M : ℝ) {f g : 𝒳 → ℝ} {z : 𝒳} (hf : |f z| ≤ F z)
    (hg : |g z| ≤ F z) : sqTrunc F M f g z ≤ 4 * M ^ 2 := by
  unfold sqTrunc
  by_cases hz : F z ≤ M
  · rw [Set.indicator_of_mem (show z ∈ {z | F z ≤ M} from hz)]
    have h1 := abs_le.1 (hf.trans hz)
    have h2 := abs_le.1 (hg.trans hz)
    nlinarith
  · rw [Set.indicator_of_notMem (show z ∉ {z | F z ≤ M} from hz)]
    positivity

omit [MeasurableSpace 𝒳] in
/-- `|(f − g)² 1{F ≤ M} − (f' − g')² 1{F ≤ M}| ≤ 4M (|f − f'| + |g − g'|)`. -/
theorem abs_sqTrunc_sub_le {F : 𝒳 → ℝ} (M : ℝ) {f g f' g' : 𝒳 → ℝ} {z : 𝒳}
    (hf : |f z| ≤ F z) (hg : |g z| ≤ F z) (hf' : |f' z| ≤ F z) (hg' : |g' z| ≤ F z) (hM : 0 ≤ M) :
    |sqTrunc F M f g z - sqTrunc F M f' g' z| ≤
      4 * M * (|f z - f' z| + |g z - g' z|) := by
  unfold sqTrunc
  by_cases hz : F z ≤ M
  · simp only [Set.indicator_of_mem (show z ∈ {z | F z ≤ M} from hz)]
    have h1 := abs_le.1 (hf.trans hz)
    have h2 := abs_le.1 (hg.trans hz)
    have h3 := abs_le.1 (hf'.trans hz)
    have h4 := abs_le.1 (hg'.trans hz)
    have hfac : (f z - g z) ^ 2 - (f' z - g' z) ^ 2 =
        ((f z - f' z) - (g z - g' z)) * ((f z - g z) + (f' z - g' z)) := by ring
    rw [hfac, abs_mul]
    have hA : |(f z - f' z) - (g z - g' z)| ≤ |f z - f' z| + |g z - g' z| := abs_sub _ _
    have hB : |(f z - g z) + (f' z - g' z)| ≤ 4 * M := abs_le.2 ⟨by linarith, by linarith⟩
    calc |(f z - f' z) - (g z - g' z)| * |(f z - g z) + (f' z - g' z)|
        ≤ (|f z - f' z| + |g z - g' z|) * (4 * M) :=
          mul_le_mul hA hB (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · simp only [Set.indicator_of_notMem (show z ∉ {z | F z ≤ M} from hz), sub_zero, abs_zero]
    positivity

/-! ### The sample vectors of the truncated squared differences -/

/-- The map `(a, b) ↦ (√n (aᵢ − bᵢ)² 1{F(yᵢ) ≤ M})ᵢ` on `ℝⁿ`, which sends the sample vectors of
`f` and `g` to the sample vector of `(f − g)² 1{F ≤ M}`. -/
noncomputable def sqTruncVec {n : ℕ} (y : Fin n → 𝒳) (F : 𝒳 → ℝ) (M : ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => {z | F z ≤ M}.indicator (fun _ => Real.sqrt n * (a i - b i) ^ 2) (y i)

omit [MeasurableSpace 𝒳] in
theorem sqTruncVec_evalVec {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) (F : 𝒳 → ℝ) (M : ℝ)
    (f g : 𝒳 → ℝ) :
    sqTruncVec y F M (evalVec y f) (evalVec y g) = evalVec y (sqTrunc F M f g) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  ext i
  simp only [sqTruncVec, evalVec_apply, sqTrunc, Set.indicator]
  split_ifs
  · field_simp
  · simp

omit [MeasurableSpace 𝒳] in
theorem sqTruncVec_self {n : ℕ} (y : Fin n → 𝒳) (F : 𝒳 → ℝ) (M : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : sqTruncVec y F M a a = 0 := by
  ext i
  simp [sqTruncVec]

/-- The Lipschitz bound for the sample vectors:
`‖Φ(a, b) − Φ(a', b')‖ ≤ 4M (‖a − a'‖ + ‖b − b'‖)` at sample vectors of functions bounded by `F`. -/
theorem edist_sqTruncVec_le {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) {F : 𝒳 → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M) {f g f' g' : 𝒳 → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) (hfm' : Measurable f') (hgm' : Measurable g')
    (hf : ∀ z, |f z| ≤ F z) (hg : ∀ z, |g z| ≤ F z) (hf' : ∀ z, |f' z| ≤ F z)
    (hg' : ∀ z, |g' z| ≤ F z) :
    edist (sqTruncVec y F M (evalVec y f) (evalVec y g))
        (sqTruncVec y F M (evalVec y f') (evalVec y g')) ≤
      ENNReal.ofReal (4 * M) *
        (edist (evalVec y f) (evalVec y f') + edist (evalVec y g) (evalVec y g')) := by
  set μ := empiricalMeasure y
  rw [sqTruncVec_evalVec hn, sqTruncVec_evalVec hn,
    edist_evalVec y (measurable_sqTrunc hF M hfm hgm) (measurable_sqTrunc hF M hfm' hgm'),
    edist_evalVec y hfm hfm', edist_evalVec y hgm hgm']
  calc eLpNorm (sqTrunc F M f g - sqTrunc F M f' g') 2 μ
      ≤ eLpNorm ((4 * M) • ((fun z => ‖(f - f') z‖) + fun z => ‖(g - g') z‖)) 2 μ := by
        refine eLpNorm_mono_real
          ((measurable_sqTrunc hF M hfm hgm).sub
            (measurable_sqTrunc hF M hfm' hgm')).aestronglyMeasurable fun z => ?_
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Real.norm_eq_abs]
        exact abs_sqTrunc_sub_le M (hf z) (hg z) (hf' z) (hg' z) hM
    _ = ENNReal.ofReal (4 * M) *
          eLpNorm ((fun z => ‖(f - f') z‖) + fun z => ‖(g - g') z‖) 2 μ := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
    _ ≤ ENNReal.ofReal (4 * M) * (eLpNorm (f - f') 2 μ + eLpNorm (g - g') 2 μ) := by
        gcongr
        refine (eLpNorm_add_le one_le_two).trans_eq ?_
        rw [eLpNorm_norm _ (hfm.sub hfm').aestronglyMeasurable,
          eLpNorm_norm _ (hgm.sub hgm').aestronglyMeasurable]

/-- The sample vectors of the truncated squared differences lie within `4M²` of each other. -/
theorem edist_sqTruncVec_le_const {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) {F : 𝒳 → ℝ}
    (hF : Measurable F) (M : ℝ) {f g f' g' : 𝒳 → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) (hfm' : Measurable f') (hgm' : Measurable g')
    (hf : ∀ z, |f z| ≤ F z) (hg : ∀ z, |g z| ≤ F z) (hf' : ∀ z, |f' z| ≤ F z)
    (hg' : ∀ z, |g' z| ≤ F z) :
    edist (sqTruncVec y F M (evalVec y f) (evalVec y g))
        (sqTruncVec y F M (evalVec y f') (evalVec y g')) ≤ ENNReal.ofReal (4 * M ^ 2) := by
  have := isProbabilityMeasure_empiricalMeasure y hn
  rw [sqTruncVec_evalVec hn, sqTruncVec_evalVec hn,
    edist_evalVec y (measurable_sqTrunc hF M hfm hgm) (measurable_sqTrunc hF M hfm' hgm')]
  refine (eLpNorm_le_of_ae_bound (C := 4 * M ^ 2) ((measurable_sqTrunc hF M hfm hgm).sub
    (measurable_sqTrunc hF M hfm' hgm')).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · simp only [Pi.sub_apply, Real.norm_eq_abs]
    have h1 := sqTrunc_le M (hf z) (hg z)
    have h2 := sqTrunc_le M (hf' z) (hg' z)
    have h3 := sqTrunc_nonneg F M f g z
    have h4 := sqTrunc_nonneg F M f' g' z
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

/-! ### The conditional bound for the symmetrized process -/

omit [MeasurableSpace 𝒳] in
/-- Rewriting the symmetrized sum of a truncated squared difference through its sample vector:
`n⁻¹ ∑ εᵢ h(yᵢ) = n^{-1/2} ∑ εᵢ bᵢ` with `b = Φ(a, a')` (p. 193). -/
theorem mul_sum_boolSign_sqTrunc {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) (F : 𝒳 → ℝ) (M : ℝ)
    (f g : 𝒳 → ℝ) (e : Fin n → Bool) :
    (n : ℝ)⁻¹ * ∑ i, boolSign (e i) * sqTrunc F M f g (y i) =
      (Real.sqrt n)⁻¹ * ∑ i, boolSign (e i) * sqTruncVec y F M (evalVec y f) (evalVec y g) i := by
  rw [sqTruncVec_evalVec hn]
  simp only [evalVec_apply]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set s := Real.sqrt n with hs_def
  have hsn : (n : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  rw [hsn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- **The conditional bound in the proof of Theorem 2.5.2** (p. 193), for the truncated class
`{(f − g)² 1{F ≤ M} : f, g ∈ 𝓖}` of a VC-subgraph class `𝓖`: at a fixed sample `y` of size
`n > 0`,
`E_ε ‖ℙₙ°‖ ≤ n^{-1/2} (C₁ + C₂ ℙₙ (F + 1)²)`,
with `C₁, C₂` depending only on `M` and `V`. The Rademacher process is bounded by its covering
integral (Corollary 2.2.9), and the packing numbers of the sample vectors of the truncated class
by those of `𝓖` (Theorem 2.6.7), through the Lipschitz map `sqTruncVec`. The envelope `F + 1` is
used for the entropy bound so that its empirical norm is positive. -/
theorem exists_lintegral_symmetrizedSup_sqTruncClass_le (V : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧ ∀ (𝓖 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ), Measurable F →
      (∀ z, 0 ≤ F z) → (∀ f ∈ 𝓖, Measurable f) → (∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z) →
      (∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V) →
      ∀ {n : ℕ}, 0 < n → ∀ y : Fin n → 𝒳,
        ∫⁻ e, symmetrizedSup (sqTruncClass 𝓖 F M) n (y, e) ∂(rademacherMeasure n) ≤
          ENNReal.ofReal (Real.sqrt n)⁻¹ *
            (C₁ + C₂ * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) := by
  obtain ⟨KR, hKR⟩ := exists_lintegral_rademacher_sup_le
  obtain ⟨KV, hKV0, hKV⟩ := exists_packingNumber_evalVec_le (𝒳 := 𝒳) V
  set c : ℝ := 2 * (2 * ((V : ℝ) + 1)) with hc_def
  have hc : 0 ≤ c := by positivity
  set θ : ℝ≥0 := (4 * M ^ 2).toNNReal with hθ_def
  have hθ : (θ : ℝ) = 4 * M ^ 2 := Real.coe_toNNReal _ (by positivity)
  set a := Real.sqrt (Real.log (1 + KV ^ 2) + 2 * c)
  set β := Real.sqrt (c * (16 * M))
  refine ⟨KR * ENNReal.ofReal (a * θ + 2 * β * Real.sqrt θ),
    KR * ENNReal.ofReal (2 * β * Real.sqrt θ),
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ?_⟩
  intro 𝓖 F hFm hF0 h𝓖m h𝓖F hV n hn y
  rcases 𝓖.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp [symmetrizedSup, sqTruncClass]
  have hP := isProbabilityMeasure_empiricalMeasure y hn
  set S := evalVec y '' 𝓖 with hS
  set Φ := sqTruncVec y F M with hΦ
  set B := image2 Φ S S with hB
  set Y : (Fin n → Bool) → ℝ≥0∞ := fun e => ⨆ b ∈ B, ‖∑ i, boolSign (e i) * b i‖ₑ with hY
  -- step 1: the symmetrized supremum through the sample vectors
  have hpt : ∀ e, symmetrizedSup (sqTruncClass 𝓖 F M) n (y, e) ≤
      ENNReal.ofReal (Real.sqrt n)⁻¹ * Y e := by
    intro e
    simp only [symmetrizedSup, sqTruncClass]
    rw [iSup_image2]
    refine iSup₂_le fun f hf => iSup₂_le fun g hg => ?_
    rw [mul_sum_boolSign_sqTrunc hn, enorm_mul,
      Real.enorm_eq_ofReal (inv_nonneg.2 (Real.sqrt_nonneg _))]
    gcongr
    exact le_iSup₂_of_le (f := fun b (_ : b ∈ B) => ‖∑ i, boolSign (e i) * b i‖ₑ)
      (Φ (evalVec y f) (evalVec y g))
      (mem_image2_of_mem (mem_image_of_mem _ hf) (mem_image_of_mem _ hg)) le_rfl
  -- step 2: the Rademacher bound
  have hθpos : 0 < θ := Real.toNNReal_pos.2 (by positivity)
  have hdiam : Metric.ediam B ≤ θ := by
    refine Metric.ediam_le fun b hb b' hb' => ?_
    obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩ := hb
    obtain ⟨_, ⟨f', hf', rfl⟩, _, ⟨g', hg', rfl⟩, rfl⟩ := hb'
    exact edist_sqTruncVec_le_const hn y hFm M (h𝓖m f hf) (h𝓖m g hg) (h𝓖m f' hf')
      (h𝓖m g' hg') (h𝓖F f hf) (h𝓖F g hg) (h𝓖F f' hf') (h𝓖F g' hg')
  have hb₀ : Φ (evalVec y f₀) (evalVec y f₀) ∈ B :=
    mem_image2_of_mem (mem_image_of_mem _ hf₀) (mem_image_of_mem _ hf₀)
  have hR := hKR n B θ hθpos hdiam _ hb₀
  rw [hΦ, sqTruncVec_self, enorm_zero, zero_add] at hR
  -- step 3: the covering integral
  set G : 𝒳 → ℝ := fun z => F z + 1 with hG
  have hGm : Measurable G := hFm.add_const 1
  have hG0 : ∀ z, 0 ≤ G z := fun z => by simp only [hG]; linarith [hF0 z]
  have h𝓖G : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z := fun f hf z => by
    simp only [hG]; linarith [h𝓖F f hf z]
  have hpos1 : (1 : ℝ) ≤ ∫ z, G z ^ (2 : ℝ) ∂(empiricalMeasure y) := by
    have h := integral_mono (integrable_const (1 : ℝ))
      (integrable_empiricalMeasure y (hGm.pow_const (2 : ℝ))) fun z =>
        (show (1 : ℝ) ≤ G z ^ (2 : ℝ) from
          Real.one_le_rpow (by simp only [hG]; linarith [hF0 z]) (by norm_num))
    simpa using h
  have hpos : 0 < ∫ z, G z ^ (2 : ℝ) ∂(empiricalMeasure y) := by linarith
  set ν := empEnvNorm y G with hν
  have hν0 : 0 < ν := Real.rpow_pos_of_pos hpos _
  set N := 16 * M * ν with hN
  have hN0 : 0 < N := by positivity
  have hD : ∀ u : ℝ, 0 < u → u < 1 →
      (packingNumber (u * N).toNNReal B : ℝ≥0∞) ≤ ENNReal.ofReal (KV ^ 2 * (1 / u) ^ c) := by
    intro u hu0 hu1
    have hLip : ∀ p ∈ S, ∀ q ∈ S, ∀ p' ∈ S, ∀ q' ∈ S,
        edist (Φ p q) (Φ p' q') ≤ ((4 * M).toNNReal : ℝ≥0∞) * (edist p p' + edist q q') := by
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ _ ⟨f', hf', rfl⟩ _ ⟨g', hg', rfl⟩
      exact edist_sqTruncVec_le hn y hFm hM.le (h𝓖m f hf) (h𝓖m g hg) (h𝓖m f' hf')
        (h𝓖m g' hg') (h𝓖F f hf) (h𝓖F g hg) (h𝓖F f' hf') (h𝓖F g' hg')
    have hε : 4 * (4 * M).toNNReal * (u * ν).toNNReal ≤ (u * N).toNNReal := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity), hN]
      nlinarith
    have h1 := packingNumber_image2_le_of_mul_le hLip hε
    have h2 := hKV y 𝓖 G hn hGm hG0 h𝓖m h𝓖G hV hpos u hu0 hu1
    calc (packingNumber (u * N).toNNReal B : ℝ≥0∞)
        ≤ ((packingNumber (u * ν).toNNReal S ^ 2 : ℕ∞) : ℝ≥0∞) := by exact_mod_cast h1
      _ = (packingNumber (u * ν).toNNReal S : ℝ≥0∞) ^ 2 := ENat.toENNReal_pow _ _
      _ ≤ ENNReal.ofReal (KV * (1 / u) ^ ((2 : ℝ) * (V + 1))) ^ 2 := by gcongr
      _ = ENNReal.ofReal (KV ^ 2 * (1 / u) ^ c) := by
        rw [← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), hc_def]
        congr 2
        push_cast
        ring
  have hJ := coveringIntegral_psiExp_two_le hN0 (sq_nonneg KV) hc hD θ
  -- step 4: the bound in terms of `ℙₙ (F + 1)²`
  set t : ℝ := (n : ℝ)⁻¹ * ∑ i, (F (y i) + 1) ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hνt : ν ^ 2 = t := by
    rw [hν, empEnvNorm, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith),
      integral_empiricalMeasure y (hGm.pow_const _)]
    simp [hG, ht]
  have hsqrt : Real.sqrt (c * N) ≤ β * (1 + t) := by
    have h1 : Real.sqrt (c * N) = β * Real.sqrt ν := by
      rw [hN, ← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [h1]
    gcongr
    rw [← hνt]
    rcases le_or_gt ν 1 with h | h
    · have : Real.sqrt ν ≤ 1 := Real.sqrt_le_one.2 h
      nlinarith [sq_nonneg ν]
    · have : Real.sqrt ν ≤ ν := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
      nlinarith
  have hmean : ENNReal.ofReal t = (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2) := by
    rw [ht, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  have hθ0 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  calc ∫⁻ e, symmetrizedSup (sqTruncClass 𝓖 F M) n (y, e) ∂(rademacherMeasure n)
      ≤ ∫⁻ e, ENNReal.ofReal (Real.sqrt n)⁻¹ * Y e ∂(rademacherMeasure n) := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.sqrt n)⁻¹ * ∫⁻ e, Y e ∂(rademacherMeasure n) :=
        lintegral_const_mul _ (measurable_of_countable _)
    _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (KR * ENNReal.ofReal (a * θ +
          2 * Real.sqrt (c * N) * Real.sqrt θ)) := by
        gcongr
        exact hR.trans (mul_le_mul' le_rfl hJ)
    _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (KR * ENNReal.ofReal ((a * θ + 2 * β * Real.sqrt θ) +
          (2 * β * Real.sqrt θ) * t)) := by
        gcongr _ * (_ * ENNReal.ofReal ?_)
        nlinarith [Real.sqrt_nonneg (θ : ℝ), Real.sqrt_nonneg (c * N),
          mul_nonneg (Real.sqrt_nonneg (θ : ℝ)) (sub_nonneg.2 hsqrt)]
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), hmean]
        ring

/-! ### Truncation -/

/-- The tail `4F² 1{F > M}`, which dominates `(f − g)² 1{F > M}`. -/
noncomputable def sqTail (F : 𝒳 → ℝ) (M : ℝ) : 𝒳 → ℝ :=
  {z | F z ≤ M}ᶜ.indicator fun z => 4 * F z ^ 2

omit [MeasurableSpace 𝒳] in
theorem sqTail_nonneg (F : 𝒳 → ℝ) (M : ℝ) (z : 𝒳) : 0 ≤ sqTail F M z :=
  Set.indicator_nonneg (fun _ _ => by positivity) z

theorem measurable_sqTail {F : 𝒳 → ℝ} (hF : Measurable F) (M : ℝ) : Measurable (sqTail F M) :=
  (measurable_const.mul (hF.pow_const 2)).indicator (measurableSet_le hF measurable_const).compl

omit [MeasurableSpace 𝒳] in
theorem sq_sub_le_four_mul_sq {F f g : 𝒳 → ℝ} {z : 𝒳} (hf : |f z| ≤ F z) (hg : |g z| ≤ F z) :
    (f z - g z) ^ 2 ≤ 4 * F z ^ 2 := by
  have h1 := abs_le.1 hf
  have h2 := abs_le.1 hg
  nlinarith

/-- `E (n⁻¹ ∑ q(Yᵢ)) = P q` under `Pⁿ`, for `n > 0`. -/
theorem lintegral_pi_mean (P : Measure 𝒳) [IsProbabilityMeasure P] {q : 𝒳 → ℝ≥0∞}
    (hq : Measurable q) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, (n : ℝ≥0∞)⁻¹ * ∑ i, q (y i) ∂(Measure.pi fun _ : Fin n => P) = ∫⁻ z, q z ∂P := by
  have hm : ∀ i : Fin n, Measurable fun y : Fin n → 𝒳 => q (y i) := fun i =>
    hq.comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
    lintegral_finsetSum _ fun i _ => hm i]
  rw [Finset.sum_congr rfl fun i _ =>
    (measurePreserving_eval (μ := fun _ : Fin n => P) i).lintegral_comp hq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n), one_mul]

/-- **The truncation step.** For `f, g` bounded by `F`,
`|ℙₙ(f − g)² − P(f − g)²| ≤ |(ℙₙ − P)((f − g)² 1{F ≤ M})| + ℙₙ(4F² 1{F > M}) + P(4F² 1{F > M})`. -/
theorem enorm_mean_sq_sub_le (P : Measure 𝒳) [IsProbabilityMeasure P] {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF2 : MemLp F 2 P) (M : ℝ) {f g : 𝒳 → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) (hf : ∀ z, |f z| ≤ F z) (hg : ∀ z, |g z| ≤ F z) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) :
    ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ ≤
      ‖(n : ℝ)⁻¹ * ∑ i, (sqTrunc F M f g (y i) - ∫ z, sqTrunc F M f g z ∂P)‖ₑ +
        ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (sqTail F M (y i)) +
          ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P) := by
  set s := {z | F z ≤ M} with hs_def
  have hs : MeasurableSet s := measurableSet_le hFm measurable_const
  set h := sqTrunc F M f g with hh
  set r : 𝒳 → ℝ := sᶜ.indicator fun z => (f z - g z) ^ 2 with hr
  have hsplit : ∀ z, (f z - g z) ^ 2 = h z + r z := fun z =>
    (Set.indicator_self_add_compl_apply s (fun z => (f z - g z) ^ 2) z).symm
  have hF4 : Integrable (fun z => 4 * F z ^ 2) P := hF2.integrable_sq.const_mul 4
  have hsqi : Integrable (fun z => (f z - g z) ^ 2) P :=
    hF4.mono' ((hfm.sub hgm).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_sub_le_four_mul_sq (hf z) (hg z))
  have hhi : Integrable h P := hsqi.indicator hs
  have hri : Integrable r P := hsqi.indicator hs.compl
  have hti : Integrable (sqTail F M) P := hF4.indicator hs.compl
  have hr0 : ∀ z, 0 ≤ r z := fun z => Set.indicator_nonneg (fun _ _ => sq_nonneg _) z
  have hrt : ∀ z, r z ≤ sqTail F M z := fun z => by
    simp only [hr, sqTail]
    by_cases hz : z ∈ sᶜ
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      exact sq_sub_le_four_mul_sq (hf z) (hg z)
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- the real identity
  have hid : (n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P =
      (n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P) +
        ((n : ℝ)⁻¹ * ∑ i, r (y i) - ∫ z, r z ∂P) := by
    rw [integral_congr_ae (Eventually.of_forall hsplit), integral_add hhi hri]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hid]
  refine (enorm_add_le _ _).trans (add_le_add le_rfl ((enorm_sub_le).trans (add_le_add ?_ ?_)))
  · have hmean0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i, r (y i) :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ => hr0 _)
    rw [Real.enorm_eq_ofReal hmean0]
    calc ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, r (y i))
        ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, sqTail F M (y i)) := by
          gcongr with i
          exact hrt _
      _ = _ := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)),
            ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg fun i _ => sqTail_nonneg F M _]
  · rw [Real.enorm_eq_ofReal (integral_nonneg hr0),
      ← ofReal_integral_eq_lintegral_ofReal hti (Eventually.of_forall (sqTail_nonneg F M))]
    exact ENNReal.ofReal_le_ofReal (integral_mono hri hti hrt)

/-! ### Measurability -/

theorem measurable_symmetrizedSup {𝓗 : Set (𝒳 → ℝ)} (h𝓗c : 𝓗.Countable)
    (h𝓗m : ∀ h ∈ 𝓗, Measurable h) (n : ℕ) : Measurable (symmetrizedSup 𝓗 n) := by
  have hb : Measurable boolSign := measurable_of_countable _
  refine Measurable.biSup _ h𝓗c fun h hh => ?_
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (hb.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      ((h𝓗m h hh).comp ((measurable_pi_apply i).comp measurable_fst)))).enorm

/-! ### The bound for fixed `n` and `M` -/

/-- **The bound for fixed `n` and `M`** (proof of Theorem 2.5.2, p. 193):
`E sup_{f, g} |(ℙₙ − P)(f − g)²| ≤ 2 n^{-1/2} (C₁ + C₂ P(F + 1)²) + 2 P(4F² 1{F > M})`. -/
theorem lintegral_sup_sq_sub_le (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF2 : MemLp F 2 P) (h𝓖F : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z) {M : ℝ}
    {C₁ C₂ : ℝ≥0∞} {n : ℕ} (hn : 0 < n)
    (hC : ∀ y : Fin n → 𝒳,
      ∫⁻ e, symmetrizedSup (sqTruncClass 𝓖 F M) n (y, e) ∂(rademacherMeasure n) ≤
        ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C₁ + C₂ * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2)))) :
    ∫⁻ y, ⨆ f ∈ 𝓖, ⨆ g ∈ 𝓖,
        ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ
        ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C₁ + C₂ * ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P)) +
        2 * ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P := by
  set Pn := Measure.pi fun _ : Fin n => P
  set ρ := rademacherMeasure n
  set 𝓗 := sqTruncClass 𝓖 F M
  have h𝓗c : 𝓗.Countable := h𝓖c.image2 h𝓖c _
  have h𝓗m : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact measurable_sqTrunc hFm M (h𝓖m f hf) (h𝓖m g hg)
  have h𝓗i : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    refine Integrable.of_bound (measurable_sqTrunc hFm M (h𝓖m f hf)
      (h𝓖m g hg)).aestronglyMeasurable (4 * M ^ 2) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sqTrunc_nonneg F M f g z)]
    exact sqTrunc_le M (h𝓖F f hf z) (h𝓖F g hg z)
  set R : (Fin n → 𝒳) → ℝ≥0∞ := fun y => (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (sqTail F M (y i)) +
    ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P with hR
  have htm : Measurable fun z => ENNReal.ofReal (sqTail F M z) :=
    ENNReal.measurable_ofReal.comp (measurable_sqTail hFm M)
  have hRm : Measurable R :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      htm.comp (measurable_pi_apply i))).add measurable_const
  -- the pointwise truncation bound
  have hpt : ∀ y, (⨆ f ∈ 𝓖, ⨆ g ∈ 𝓖,
      ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ) ≤
      empiricalSup P 𝓗 n y + R y := by
    intro y
    refine iSup₂_le fun f hf => iSup₂_le fun g hg => ?_
    refine (enorm_mean_sq_sub_le P hFm hF2 M (h𝓖m f hf) (h𝓖m g hg) (h𝓖F f hf) (h𝓖F g hg)
      hn y).trans (add_le_add ?_ le_rfl)
    unfold empiricalSup
    exact le_iSup₂ (f := fun h (_ : h ∈ 𝓗) => ‖(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P)‖ₑ)
      (sqTrunc F M f g) (mem_image2_of_mem hf hg)
  -- symmetrization and Fubini
  have hSm := measurable_symmetrizedSup h𝓗c h𝓗m n
  have hsym : ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn ≤
      2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (C₁ + C₂ * ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P)) := by
    have hGm : Measurable fun z => ENNReal.ofReal ((F z + 1) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((hFm.add_const 1).pow_const 2)
    calc ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn
        ≤ outerLIntegral Pn (empiricalSup P 𝓗 n) := lintegral_le_outerLIntegral _ _
      _ ≤ 2 * outerLIntegral (Pn.prod ρ) (symmetrizedSup 𝓗 n) :=
          outerLIntegral_empiricalSup_le P h𝓗m h𝓗i n
      _ = 2 * ∫⁻ y, ∫⁻ e, symmetrizedSup 𝓗 n (y, e) ∂ρ ∂Pn := by
          rw [outerLIntegral_of_measurable hSm, lintegral_prod _ hSm.aemeasurable]
      _ ≤ 2 * ∫⁻ y, ENNReal.ofReal (Real.sqrt n)⁻¹ *
            (C₁ + C₂ * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) ∂Pn := by
          gcongr with y
          exact hC y
      _ = _ := by
          have hmean : Measurable fun y : Fin n → 𝒳 =>
              (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2) :=
            measurable_const.mul (Finset.measurable_sum _ fun i _ =>
              hGm.comp (measurable_pi_apply i))
          rw [lintegral_const_mul _ ((hmean.const_mul C₂).const_add C₁),
            lintegral_add_left measurable_const, lintegral_const_mul _ hmean,
            lintegral_pi_mean P hGm hn, lintegral_const, measure_univ, mul_one]
  have hRint : ∫⁻ y, R y ∂Pn = 2 * ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P := by
    rw [hR, lintegral_add_right _ measurable_const, lintegral_pi_mean P htm hn, lintegral_const,
      measure_univ, mul_one, two_mul]
  calc _ ≤ ∫⁻ y, empiricalSup P 𝓗 n y + R y ∂Pn := lintegral_mono hpt
    _ = ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn + ∫⁻ y, R y ∂Pn := lintegral_add_right _ hRm
    _ ≤ _ := by rw [hRint]; gcongr

/-! ### The uniform law of large numbers -/

/-- `P(4F² 1{F > M}) → 0` as `M → ∞`, along `M = m + 1`. -/
theorem tendsto_lintegral_sqTail (P : Measure 𝒳) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF2 : MemLp F 2 P) :
    Tendsto (fun m : ℕ => ∫⁻ z, ENNReal.ofReal (sqTail F ((m : ℝ) + 1) z) ∂P) atTop (𝓝 0) := by
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : 𝒳, 0 ∂P := lintegral_zero.symm
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence (fun z => ENNReal.ofReal (4 * F z ^ 2))
    (fun m => ENNReal.measurable_ofReal.comp (measurable_sqTail hFm _))
    (fun m => Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
    ((hF2.integrable_sq.const_mul 4).lintegral_lt_top.ne) (Eventually.of_forall fun z => ?_)
  · simp only [sqTail]
    by_cases hz : z ∈ {z | F z ≤ (m : ℝ) + 1}ᶜ
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      positivity
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈F z⌉₊] with m hm
    have : F z ≤ (m : ℝ) + 1 := by
      have := (Nat.le_ceil (F z)).trans (Nat.cast_le.2 hm)
      linarith
    simp only [sqTail]
    rw [Set.indicator_of_notMem (by simpa using this), ENNReal.ofReal_zero]

/-- **Uniform law of large numbers for squared differences** (van der Vaart and Wellner (2023),
proof of Theorem 2.5.2, p. 193, where it is obtained from Theorem 2.4.3, p. 186, for the class
`𝓕²_∞ = {(f − g)² : f, g ∈ 𝓕}`). Let `𝓖` be a countable class of measurable functions whose
subgraphs shatter no set of more than `V` points, with a measurable envelope `F ≥ 0`,
`|f| ≤ F` for `f ∈ 𝓖`, and `P F² < ∞`. Then
`E sup_{f, g ∈ 𝓖} |ℙₙ(f − g)² − P(f − g)²| → 0`.

The proof is the one indicated on p. 193 with the details of Theorem 2.4.3: truncation of the
envelope at `M`, symmetrization (Lemma 2.3.1), and at a fixed sample the bound of the Rademacher
process by its covering integral (Corollary 2.2.9), where the packing numbers of the truncated
squared differences are controlled by those of `𝓖` (Theorem 2.6.7) through a Lipschitz map. The
book's class is uncountable in general and its supremum is an outer expectation; here the class
is countable, so the supremum is measurable and the expectation is a Lebesgue integral. The
conclusion is convergence in mean, which is what the proof of Theorem 2.5.2 uses; the almost
sure convergence of Theorem 2.4.3 is in `EmpiricalProcess.Donsker.GlivenkoCantelliEntropy`. -/
theorem tendsto_lintegral_sup_sq_sub (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {V : ℕ}
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (h𝓖F : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 P) :
    Tendsto (fun n : ℕ => ∫⁻ y, ⨆ f ∈ 𝓖, ⨆ g ∈ 𝓖,
        ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ
        ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε4 : 0 < ε / 2 / 2 := ENNReal.half_pos hε2.ne'
  -- choose the truncation level
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.1 (tendsto_lintegral_sqTail P hFm hF2))
    (ε / 2 / 2) hε4).exists
  set M : ℝ := (m : ℝ) + 1 with hM_def
  have hM : 0 < M := by positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := exists_lintegral_symmetrizedSup_sqTruncClass_le (𝒳 := 𝒳) V hM
  -- the constant
  have hG2 : MemLp (fun z => F z + 1) 2 P := hF2.add (memLp_const 1)
  have hGfin : ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P ≠ ⊤ :=
    hG2.integrable_sq.lintegral_lt_top.ne
  set C := C₁ + C₂ * ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P with hC_def
  have hCfin : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC₁, ENNReal.mul_ne_top hC₂ hGfin⟩
  have hrate : Tendsto (fun n : ℕ => 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ * C)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h1 (Or.inr hCfin))
      (a := 2) (Or.inr ENNReal.ofNat_ne_top)
    simpa using h2
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hrate) (ε / 2) hε2, eventually_gt_atTop 0]
    with n hn1 hn
  calc _ ≤ 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ * C) +
        2 * ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P :=
        lintegral_sup_sq_sub_le P h𝓖c h𝓖m hFm hF2 h𝓖F hn
          (hC 𝓖 F hFm hF0 h𝓖m h𝓖F hV hn)
    _ ≤ ε / 2 + 2 * (ε / 2 / 2) := by gcongr
    _ = ε := by rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.add_halves]

end EmpiricalProcess
