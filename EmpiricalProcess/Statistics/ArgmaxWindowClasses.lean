/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BrownianContinuous
import EmpiricalProcess.Donsker.BracketingArraysPartitionExamples
import EmpiricalProcess.Statistics.MEstimatorsNormalityBracketing

/-!
# Window and half-line indicator classes under a density

Tools for the cube-root examples of van der Vaart and Wellner (2023), §3.2.3, Examples 3.2.13
(integral mode, pp. 402–403) and 3.2.14 (monotone densities, pp. 403–405): the criterion
functions are indicators `m_θ = 1_{[θ+α, θ+β]}` of windows (Example 3.2.13 with `α = −1`,
`β = 1`) and of half-lines `1_{(−∞, s]}` (Example 3.2.14), and the law `P` of the observations
has a Lebesgue density `p` with primitive `Φ(x) = ∫₀ˣ p`.

## Main declarations

* `densityPrimitive`, `measureReal_eq_densityPrimitive_sub`: `P(a, b] = Φ(b) − Φ(a)`;
  `hasDerivAt_densityPrimitive` (`Φ′(c) = p(c)` at a point of continuity),
  `exists_densityPrimitive_sub_le` (a local Lipschitz bound) and
  `abs_densityPrimitive_sub_le` (the second-order expansion
  `Φ(c + k) = Φ(c) + p(c)k + ½p′(c)k² + o(k²)` where `p` is differentiable).
* `windowCrit`, `windowCrit_eq_sub`, `sq_windowCrit_sub_windowCrit`,
  `integral_sq_windowCrit_sub`: `P(m_{θ'} − m_θ)² = |Φ(θ'+β) − Φ(θ+β)| + |Φ(θ'+α) − Φ(θ+α)|`
  for `|θ' − θ| ≤ β − α`; `windowEnvelope`, `abs_windowCrit_sub_le_windowEnvelope`: the envelope
  of the book's display on p. 403.
* `l2BracketingNumber_le_mul_of_forall_eq_sub`: bracketing numbers of differences;
  `l2BracketingNumber_Iic_family_le`, `l2BracketingNumber_Iio_family_le`: half-lines through the
  proof of Example 2.11.16 (p. 306); `l2BracketingNumber_windowCrit_sub_le`: the localized window
  classes, `N_[](η) ≤ (⌊8V/η²⌋ + 1)²`; `l2BracketingNumber_range_windowCrit_le`: all windows,
  for every law on `ℝ`, `N_[](η) ≤ (⌊8/η²⌋ + 1)²`;
  `lintegral_entropyIntegrand_ne_top_of_le_sq_inv_sq`: such bounds give finite bracketing
  integrals.
* `windowMean`, `eq_of_forall_windowMean_le` (the first-order condition
  `p(θ₀ + α) = p(θ₀ + β)` at a maximizer), `abs_windowMean_sub_le` (the two-term expansion of
  `θ ↦ P m_θ`, p. 403) and `tendsto_mul_sub_of_hasDerivAt`.

## Conventions

* `P` is `volume.withDensity (ofReal ∘ p)` for a measurable `p ≥ 0`; integrability of `p` is
  derived from finiteness of `P`. Pointwise statements about the indicators hold for every
  point, not only almost everywhere.
* Bracketing numbers are those of the library (`L₂(P)` brackets with measurable,
  square-integrable endpoints, integrand `√(1 + log N)`).
-/

namespace EmpiricalProcess

namespace IntervalIndicators

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

section Density

variable {p : ℝ → ℝ}

/-- The primitive `Φ(x) = ∫₀ˣ p` of a density `p`. -/
noncomputable def densityPrimitive (p : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, p t

theorem integrable_of_withDensity {P : Measure ℝ} [IsFiniteMeasure P] (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) :
    Integrable p volume := by
  refine ⟨hpm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp0)).2 ?_⟩
  have h := measure_lt_top P univ
  rwa [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

theorem intervalIntegral_eq_sub_densityPrimitive (hpi : Integrable p volume) (a b : ℝ) :
    ∫ t in a..b, p t = densityPrimitive p b - densityPrimitive p a :=
  (intervalIntegral.integral_interval_sub_left (hpi.intervalIntegrable) hpi.intervalIntegrable).symm

/-- `P(S) = Φ(b) − Φ(a)` for every measurable `S` that is a.e. equal to `(a, b]`, `a ≤ b`. -/
theorem measureReal_eq_densityPrimitive_sub {P : Measure ℝ} [IsFiniteMeasure P]
    (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {a b : ℝ} (hab : a ≤ b)
    {S : Set ℝ} (hS : MeasurableSet S) (hSe : S =ᵐ[volume] Ioc a b) :
    P.real S = densityPrimitive p b - densityPrimitive p a := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  have h1 : P S = ENNReal.ofReal (∫ t in a..b, p t) := by
    rw [hP, withDensity_apply _ hS, setLIntegral_congr hSe, intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hpi.integrableOn (ae_of_all _ fun x => hp0 x)]
  rw [measureReal_def, h1, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg hab fun x _ => hp0 x),
    intervalIntegral_eq_sub_densityPrimitive hpi]

theorem monotone_densityPrimitive (hpi : Integrable p volume) (hp0 : ∀ x, 0 ≤ p x) :
    Monotone (densityPrimitive p) := fun a b hab => by
  have : 0 ≤ ∫ t in a..b, p t := intervalIntegral.integral_nonneg hab fun x _ => hp0 x
  rw [intervalIntegral_eq_sub_densityPrimitive hpi] at this
  linarith

theorem hasDerivAt_densityPrimitive (hpm : Measurable p) (hpi : Integrable p volume) {c : ℝ}
    (hc : ContinuousAt p c) : HasDerivAt (densityPrimitive p) (p c) c :=
  intervalIntegral.integral_hasDerivAt_right hpi.intervalIntegrable
    hpm.stronglyMeasurable.stronglyMeasurableAtFilter hc

/-- **Local Lipschitz bound** near a point of continuity of the density:
`Φ(b) − Φ(a) ≤ C (b − a)` for `c − w₀ ≤ a ≤ b ≤ c + w₀`. -/
theorem exists_densityPrimitive_sub_le (hpi : Integrable p volume) {c : ℝ}
    (hc : ContinuousAt p c) : ∃ C w0 : ℝ, 0 < C ∧ 0 < w0 ∧ ∀ a b, c - w0 ≤ a → a ≤ b →
      b ≤ c + w0 → densityPrimitive p b - densityPrimitive p a ≤ C * (b - a) := by
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨|p c| + 1, δ / 2, by positivity, by positivity, fun a b ha hab hb => ?_⟩
  rw [← intervalIntegral_eq_sub_densityPrimitive hpi]
  have hle : ∫ t in a..b, p t ≤ ∫ t in a..b, (|p c| + 1) := by
    refine intervalIntegral.integral_mono_on hab hpi.intervalIntegrable
      intervalIntegrable_const fun x hx => ?_
    have hx' : dist x c < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have := hδc hx'
    rw [Real.dist_eq] at this
    linarith [le_abs_self (p c), (abs_lt.1 this).2]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

end Density

/-! ### Indicators of half-lines and windows -/

section Indicators

/-- `(1_S)² = 1_S`. -/
theorem indicator_one_sq (S : Set ℝ) (x : ℝ) :
    (S.indicator (1 : ℝ → ℝ) x) ^ 2 = S.indicator 1 x := by
  by_cases hx : x ∈ S <;> simp [hx]

theorem measurable_indicator_one {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (S.indicator (1 : ℝ → ℝ)) :=
  measurable_const.indicator hS

theorem memLp_indicator_one (P : Measure ℝ) [IsFiniteMeasure P] {S : Set ℝ} (hS : MeasurableSet S) :
    MemLp (S.indicator (1 : ℝ → ℝ)) 2 P :=
  MemLp.of_bound (measurable_indicator_one hS).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ S <;> simp [hx])

theorem integral_indicator_one_sq (P : Measure ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ x, (S.indicator (1 : ℝ → ℝ) x) ^ 2 ∂P = P.real S := by
  simp_rw [indicator_one_sq]
  exact integral_indicator_one hS

theorem Iic_sdiff_Iic_eq (a b : ℝ) : Iic b \ Iic a = Ioc a b := by
  ext x; simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_le]; exact and_comm

theorem Iio_sdiff_Iio_eq (a b : ℝ) : Iio b \ Iio a = Ico a b := by
  ext x; simp only [Set.mem_sdiff, mem_Iio, mem_Ico, not_lt]; exact and_comm

theorem Iic_sdiff_Iio_eq (a b : ℝ) : Iic b \ Iio a = Icc a b := by
  ext x; simp only [Set.mem_sdiff, mem_Iic, mem_Iio, mem_Icc, not_lt]; exact and_comm

theorem indicator_one_sdiff {s t : Set ℝ} (h : t ⊆ s) :
    (s \ t).indicator (1 : ℝ → ℝ) = s.indicator 1 - t.indicator 1 := by
  funext x
  by_cases ht : x ∈ t
  · simp [ht, h ht]
  · by_cases hs : x ∈ s <;> simp [hs, ht]

theorem indicator_Iic_sub_indicator_Iic {a b : ℝ} (hab : a ≤ b) :
    (Iic b).indicator (1 : ℝ → ℝ) - (Iic a).indicator 1 = (Ioc a b).indicator 1 := by
  rw [← Iic_sdiff_Iic_eq, (indicator_one_sdiff (Iic_subset_Iic.2 hab))]

theorem indicator_Iio_sub_indicator_Iio {a b : ℝ} (hab : a ≤ b) :
    (Iio b).indicator (1 : ℝ → ℝ) - (Iio a).indicator 1 = (Ico a b).indicator 1 := by
  rw [← Iio_sdiff_Iio_eq, (indicator_one_sdiff (Iio_subset_Iio hab))]

/-- The criterion `m_θ = 1_{[θ + α, θ + β]}` of the window estimator (van der Vaart and Wellner
(2023), Example 3.2.13, p. 402, with `α = −1`, `β = 1`). -/
noncomputable def windowCrit (α β θ : ℝ) : ℝ → ℝ := (Icc (θ + α) (θ + β)).indicator 1

theorem measurable_windowCrit (α β θ : ℝ) : Measurable (windowCrit α β θ) :=
  measurable_indicator_one measurableSet_Icc

theorem windowCrit_nonneg (α β θ x : ℝ) : 0 ≤ windowCrit α β θ x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem windowCrit_le_one (α β θ x : ℝ) : windowCrit α β θ x ≤ 1 := by
  unfold windowCrit; by_cases hx : x ∈ Icc (θ + α) (θ + β) <;> simp [hx]

theorem abs_windowCrit_le_one (α β θ x : ℝ) : |windowCrit α β θ x| ≤ 1 := by
  rw [abs_of_nonneg (windowCrit_nonneg _ _ _ _)]; exact windowCrit_le_one _ _ _ _

theorem integrable_windowCrit (P : Measure ℝ) [IsFiniteMeasure P] (α β θ : ℝ) :
    Integrable (windowCrit α β θ) P :=
  (memLp_indicator_one P measurableSet_Icc).integrable one_le_two

/-- `1_{[θ+α, θ+β]} = 1_{(−∞, θ+β]} − 1_{(−∞, θ+α)}` for `α ≤ β`. -/
theorem windowCrit_eq_sub {α β : ℝ} (hαβ : α ≤ β) (θ : ℝ) :
    windowCrit α β θ = (Iic (θ + β)).indicator 1 - (Iio (θ + α)).indicator 1 := by
  rw [windowCrit, ← Iic_sdiff_Iio_eq,
    (indicator_one_sdiff (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 (by linarith))))]

/-- For `θ ≤ θ'`, `m_{θ'} − m_θ = 1_{(θ+β, θ'+β]} − 1_{[θ+α, θ'+α)}`. -/
theorem windowCrit_sub_windowCrit {α β : ℝ} (hαβ : α ≤ β) {θ θ' : ℝ} (h : θ ≤ θ') :
    windowCrit α β θ' - windowCrit α β θ =
      (Ioc (θ + β) (θ' + β)).indicator 1 - (Ico (θ + α) (θ' + α)).indicator 1 := by
  rw [windowCrit_eq_sub hαβ, windowCrit_eq_sub hαβ,
    ← indicator_Iic_sub_indicator_Iic (by linarith : θ + β ≤ θ' + β),
    ← indicator_Iio_sub_indicator_Iio (by linarith : θ + α ≤ θ' + α)]
  abel

/-- For `θ ≤ θ' ≤ θ + (β − α)`, `(m_{θ'} − m_θ)² = 1_{(θ+β, θ'+β]} + 1_{[θ+α, θ'+α)}`. -/
theorem sq_windowCrit_sub_windowCrit {α β : ℝ} (hαβ : α ≤ β) {θ θ' : ℝ} (h : θ ≤ θ')
    (h' : θ' - θ ≤ β - α) (x : ℝ) :
    (windowCrit α β θ' x - windowCrit α β θ x) ^ 2 =
      (Ioc (θ + β) (θ' + β)).indicator 1 x + (Ico (θ + α) (θ' + α)).indicator 1 x := by
  have e := congrFun (windowCrit_sub_windowCrit hαβ h) x
  simp only [Pi.sub_apply] at e
  rw [e]
  by_cases h2 : x ∈ Ioc (θ + β) (θ' + β)
  · have h1 : x ∉ Ico (θ + α) (θ' + α) := fun h1 => by linarith [h1.2, h2.1]
    simp [h1, h2]
  · by_cases h1 : x ∈ Ico (θ + α) (θ' + α) <;> simp [h1, h2]

end Indicators

/-! ### Bracketing numbers -/

section Brackets

/-- **Brackets for differences.** If every `s ∈ S` is `f − g − c` with `f ∈ A`, `g ∈ B` and a
fixed square-integrable `c`, then `N_[](ε₁ + ε₂, S) ≤ N_[](ε₁, A) N_[](ε₂, B)` in `L₂(P)`. -/
theorem l2BracketingNumber_le_mul_of_forall_eq_sub {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) {A B S : Set (𝒳 → ℝ)} {c : 𝒳 → ℝ} (hcm : Measurable c) (hc2 : MemLp c 2 P)
    (hS : ∀ s ∈ S, ∃ f ∈ A, ∃ g ∈ B, s = f - g - c) {ε₁ ε₂ : ℝ≥0∞} {N₁ N₂ : ℕ}
    (h₁ : l2BracketingNumber P ε₁ A ≤ N₁) (h₂ : l2BracketingNumber P ε₂ B ≤ N₂) :
    l2BracketingNumber P (ε₁ + ε₂) S ≤ ((N₁ * N₂ : ℕ) : ℕ∞) := by
  have hA : l2BracketingNumber P ε₁ A ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h₁
  have hB : l2BracketingNumber P ε₂ B ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h₂
  obtain ⟨b₁, hb₁⟩ := exists_cover_of_bracketingNumber_ne_top hA
  obtain ⟨b₂, hb₂⟩ := exists_cover_of_bracketingNumber_ne_top hB
  set k₁ := (l2BracketingNumber P ε₁ A).toNat with hk₁
  set k₂ := (l2BracketingNumber P ε₂ B).toNat with hk₂
  have hk₁N : k₁ ≤ N₁ := by
    have := ENat.toNat_le_toNat h₁ (ENat.natCast_ne_top _); rwa [ENat.toNat_natCast] at this
  have hk₂N : k₂ ≤ N₂ := by
    have := ENat.toNat_le_toNat h₂ (ENat.natCast_ne_top _); rwa [ENat.toNat_natCast] at this
  let b : Fin (k₁ * k₂) → (𝒳 → ℝ) × (𝒳 → ℝ) := fun i =>
    ((b₁ (finProdFinEquiv.symm i).1).1 - (b₂ (finProdFinEquiv.symm i).2).2 - c,
      (b₁ (finProdFinEquiv.symm i).1).2 - (b₂ (finProdFinEquiv.symm i).2).1 - c)
  have hb : IsBracketCover (L2Admissible P) (l2BracketSize P) (ε₁ + ε₂) S b := by
    refine ⟨fun i => ?_, fun s hs => ?_⟩
    · set i₁ := (finProdFinEquiv.symm i).1
      set i₂ := (finProdFinEquiv.symm i).2
      obtain ⟨⟨hl1, hu1, hl1', hu1'⟩, hlu1, hs1⟩ := hb₁.1 i₁
      obtain ⟨⟨hl2, hu2, hl2', hu2'⟩, hlu2, hs2⟩ := hb₂.1 i₂
      have he : b i = ((b₁ i₁).1 - (b₂ i₂).2 - c, (b₁ i₁).2 - (b₂ i₂).1 - c) := rfl
      rw [he]
      refine ⟨⟨(hl1.sub hu2).sub hcm, (hu1.sub hl2).sub hcm, (hl1'.sub hu2').sub hc2,
        (hu1'.sub hl2').sub hc2⟩, fun x => ?_, ?_⟩
      · simp only [Pi.sub_apply]; linarith [hlu1 x, hlu2 x]
      · unfold l2BracketSize at hs1 hs2 ⊢
        have hfe : (b₁ i₁).2 - (b₂ i₂).1 - c - ((b₁ i₁).1 - (b₂ i₂).2 - c) =
            ((b₁ i₁).2 - (b₁ i₁).1) + ((b₂ i₂).2 - (b₂ i₂).1) := by abel
        simp only
        rw [hfe]
        exact (eLpNorm_add_le one_le_two).trans_lt (ENNReal.add_lt_add hs1 hs2)
    · obtain ⟨f, hf, g, hg, rfl⟩ := hS s hs
      obtain ⟨i₁, hi1, hi1'⟩ := hb₁.2 f hf
      obtain ⟨i₂, hi2, hi2'⟩ := hb₂.2 g hg
      refine ⟨finProdFinEquiv (i₁, i₂), fun x => ?_, fun x => ?_⟩
      · simp only [b, Equiv.symm_apply_apply, Pi.sub_apply]; linarith [hi1 x, hi2' x]
      · simp only [b, Equiv.symm_apply_apply, Pi.sub_apply]; linarith [hi1' x, hi2 x]
  unfold l2BracketingNumber bracketingNumber
  exact iInf₂_le_of_le (k₁ * k₂) ⟨b, hb⟩ (Nat.cast_le.2 (Nat.mul_le_mul hk₁N hk₂N))

variable (P : Measure ℝ) [IsFiniteMeasure P]

/-- Bracketing numbers of the half-lines `{1_{(−∞, t + β]} : t ∈ [a, b]}` (the proof of
Example 2.11.16, p. 306): `N_[](η) ≤ ⌊2 P(a + β, b + β] / η²⌋ + 1`. -/
theorem l2BracketingNumber_Iic_family_le {a b : ℝ} (hab : a ≤ b) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    l2BracketingNumber P (ENNReal.ofReal η)
        (range fun t : Icc a b => (Iic ((t : ℝ) + β)).indicator (1 : ℝ → ℝ)) ≤
      ((⌊2 * P.real (Ioc (a + β) (b + β)) / η ^ 2⌋₊ + 1 : ℕ) : ℕ∞) := by
  have h := l2BracketingNumber_monotoneOn_le (P := P)
    (Z := fun y t => (Iic (t + β)).indicator (1 : ℝ → ℝ) y) hab
    (fun t => measurable_indicator_one measurableSet_Iic)
    (fun y t _ t' _ htt' => indicator_le_indicator_of_subset
      (Iic_subset_Iic.2 (by linarith)) (fun _ => zero_le_one) y)
    (memLp_indicator_one P measurableSet_Iic) (memLp_indicator_one P measurableSet_Iic) hη
  have hV : ∫ y, ((Iic (b + β)).indicator (1 : ℝ → ℝ) y - (Iic (a + β)).indicator 1 y) ^ 2 ∂P =
      P.real (Ioc (a + β) (b + β)) := by
    have e : ∀ y, (Iic (b + β)).indicator (1 : ℝ → ℝ) y - (Iic (a + β)).indicator 1 y =
        (Ioc (a + β) (b + β)).indicator 1 y := fun y => by
      rw [← Pi.sub_apply, indicator_Iic_sub_indicator_Iic (by linarith)]
    simp_rw [e]
    exact integral_indicator_one_sq P measurableSet_Ioc
  rw [hV] at h
  exact h

/-- Bracketing numbers of `{1_{(−∞, t + α)} : t ∈ [a, b]}`:
`N_[](η) ≤ ⌊2 P[a + α, b + α) / η²⌋ + 1`. -/
theorem l2BracketingNumber_Iio_family_le {a b : ℝ} (hab : a ≤ b) (α : ℝ) {η : ℝ} (hη : 0 < η) :
    l2BracketingNumber P (ENNReal.ofReal η)
        (range fun t : Icc a b => (Iio ((t : ℝ) + α)).indicator (1 : ℝ → ℝ)) ≤
      ((⌊2 * P.real (Ico (a + α) (b + α)) / η ^ 2⌋₊ + 1 : ℕ) : ℕ∞) := by
  have h := l2BracketingNumber_monotoneOn_le (P := P)
    (Z := fun y t => (Iio (t + α)).indicator (1 : ℝ → ℝ) y) hab
    (fun t => measurable_indicator_one measurableSet_Iio)
    (fun y t _ t' _ htt' => indicator_le_indicator_of_subset
      (Iio_subset_Iio (by linarith)) (fun _ => zero_le_one) y)
    (memLp_indicator_one P measurableSet_Iio) (memLp_indicator_one P measurableSet_Iio) hη
  have hV : ∫ y, ((Iio (b + α)).indicator (1 : ℝ → ℝ) y - (Iio (a + α)).indicator 1 y) ^ 2 ∂P =
      P.real (Ico (a + α) (b + α)) := by
    have e : ∀ y, (Iio (b + α)).indicator (1 : ℝ → ℝ) y - (Iio (a + α)).indicator 1 y =
        (Ico (a + α) (b + α)).indicator 1 y := fun y => by
      rw [← Pi.sub_apply, indicator_Iio_sub_indicator_Iio (by linarith)]
    simp_rw [e]
    exact integral_indicator_one_sq P measurableSet_Ico
  rw [hV] at h
  exact h

theorem floor_two_mul_div_half_sq_le {V W η : ℝ} (hη : 0 < η) (hVW : V ≤ W) :
    ⌊2 * V / (η / 2) ^ 2⌋₊ ≤ ⌊8 * W / η ^ 2⌋₊ := by
  refine Nat.floor_le_floor ?_
  rw [div_pow, div_div_eq_mul_div]
  have : 0 < η ^ 2 := by positivity
  rw [show 2 * V * 2 ^ 2 / η ^ 2 = 8 * V / η ^ 2 by ring]
  gcongr

/-- **Bracketing numbers of the localized window classes**: the class
`{m_θ − m_θ₀ : θ ∈ [a, b]}` with `m_θ = 1_{[θ+α, θ+β]}` has
`N_[](η) ≤ (⌊8V/η²⌋ + 1)²` when `P(a + β, b + β] ≤ V` and `P[a + α, b + α) ≤ V`. -/
theorem l2BracketingNumber_windowCrit_sub_le {α β : ℝ} (hαβ : α ≤ β) (θ0 : ℝ) {a b : ℝ}
    (hab : a ≤ b) {V : ℝ} (hV1 : P.real (Ioc (a + β) (b + β)) ≤ V)
    (hV2 : P.real (Ico (a + α) (b + α)) ≤ V) {η : ℝ} (hη : 0 < η) {S : Set (ℝ → ℝ)}
    (hS : S ⊆ (fun θ => windowCrit α β θ - windowCrit α β θ0) '' Icc a b) :
    l2BracketingNumber P (ENNReal.ofReal η) S ≤ (((⌊8 * V / η ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞) := by
  have hη2 : 0 < η / 2 := half_pos hη
  have hsplit : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]
  rw [hsplit, sq]
  refine l2BracketingNumber_le_mul_of_forall_eq_sub P (measurable_windowCrit α β θ0)
    (memLp_indicator_one P measurableSet_Icc) (fun s hs => ?_)
    ((l2BracketingNumber_Iic_family_le P hab β hη2).trans
      (Nat.cast_le.2 (Nat.add_le_add_right (floor_two_mul_div_half_sq_le hη hV1) 1)))
    ((l2BracketingNumber_Iio_family_le P hab α hη2).trans
      (Nat.cast_le.2 (Nat.add_le_add_right (floor_two_mul_div_half_sq_le hη hV2) 1)))
  obtain ⟨θ, hθ, rfl⟩ := hS hs
  refine ⟨_, ⟨⟨θ, hθ⟩, rfl⟩, _, ⟨⟨θ, hθ⟩, rfl⟩, ?_⟩
  funext x
  simp only [windowCrit_eq_sub hαβ, Pi.sub_apply]

/-- Bracketing numbers of order `(C/η²)²` have an integrable entropy integrand on `(0, 1]`
(through `√(1 + log N) ≤ √2 √(1 + log M)` for `N ≤ M²`). -/
theorem lintegral_entropyIntegrand_ne_top_of_le_sq_inv_sq {G : ℝ → ℕ∞} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ η : ℝ, 0 < η → η ≤ 1 → G η ≤ (((⌊C / η ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞)) :
    ∫⁻ η in Ioc 0 1, entropyIntegrand (G η) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc fun η hη =>
    entropyIntegrand_le_of_le_sq (hG η hη.1 hη.2))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_entropyIntegrand_ne_top_of_le_inv_sq (G := fun η =>
      ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℕ∞)) hC fun _ _ _ => le_rfl)

end Brackets

/-! ### The whole class of windows -/

section Global

/-- A monotone reparametrization by `s ∈ [−1, 1]` of the half-line indicators `1_{(−∞, t]}`,
`t ∈ [−∞, ∞]`: `0` for `s ≤ −1`, `1` for `s ≥ 1`, and `1_{(−∞, tan(πs/2)]}` in between. -/
noncomputable def halfLineIic (s y : ℝ) : ℝ :=
  if s ≤ -1 then 0 else if 1 ≤ s then 1 else (Iic (Real.tan (Real.pi / 2 * s))).indicator 1 y

/-- The open half-line counterpart of `halfLineIic`. -/
noncomputable def halfLineIio (s y : ℝ) : ℝ :=
  if s ≤ -1 then 0 else if 1 ≤ s then 1 else (Iio (Real.tan (Real.pi / 2 * s))).indicator 1 y

theorem indicator_one_nonneg (S : Set ℝ) (y : ℝ) : 0 ≤ S.indicator (1 : ℝ → ℝ) y :=
  indicator_nonneg (fun _ _ => zero_le_one) y

theorem indicator_one_le_one (S : Set ℝ) (y : ℝ) : S.indicator (1 : ℝ → ℝ) y ≤ 1 := by
  by_cases hy : y ∈ S <;> simp [hy]

theorem halfLineIic_nonneg (s y : ℝ) : 0 ≤ halfLineIic s y := by
  unfold halfLineIic; split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact indicator_one_nonneg _ _

theorem halfLineIic_le_one (s y : ℝ) : halfLineIic s y ≤ 1 := by
  unfold halfLineIic; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact indicator_one_le_one _ _

theorem halfLineIio_nonneg (s y : ℝ) : 0 ≤ halfLineIio s y := by
  unfold halfLineIio; split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact indicator_one_nonneg _ _

theorem halfLineIio_le_one (s y : ℝ) : halfLineIio s y ≤ 1 := by
  unfold halfLineIio; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact indicator_one_le_one _ _

theorem measurable_halfLineIic (s : ℝ) : Measurable fun y => halfLineIic s y := by
  unfold halfLineIic; split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact measurable_indicator_one measurableSet_Iic

theorem measurable_halfLineIio (s : ℝ) : Measurable fun y => halfLineIio s y := by
  unfold halfLineIio; split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact measurable_indicator_one measurableSet_Iio

theorem tan_le_tan_of_mem {s s' : ℝ} (h1 : -1 < s) (h2 : s' < 1) (hss' : s ≤ s') :
    Real.tan (Real.pi / 2 * s) ≤ Real.tan (Real.pi / 2 * s') := by
  have hpi := Real.pi_pos
  refine Real.strictMonoOn_tan.monotoneOn ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> nlinarith

theorem monotoneOn_halfLineIic (y : ℝ) : MonotoneOn (fun s => halfLineIic s y) (Icc (-1) 1) := by
  intro s _ s' _ hss'
  simp only
  by_cases h1 : s ≤ -1
  · rw [halfLineIic, ite_eq_left h1]; exact halfLineIic_nonneg _ _
  by_cases h2 : 1 ≤ s'
  · have h1' : ¬ s' ≤ -1 := fun h => h1 (hss'.trans h)
    rw [show halfLineIic s' y = 1 by rw [halfLineIic, ite_eq_right h1', ite_eq_left h2]]
    exact halfLineIic_le_one _ _
  have h1' : ¬ s' ≤ -1 := fun h => h1 (hss'.trans h)
  have h2' : ¬ 1 ≤ s := fun h => h2 (h.trans hss')
  rw [halfLineIic, ite_eq_right h1, ite_eq_right h2', halfLineIic, ite_eq_right h1',
    ite_eq_right h2]
  exact indicator_le_indicator_of_subset
    (Iic_subset_Iic.2 (tan_le_tan_of_mem (not_le.1 h1) (not_le.1 h2) hss'))
    (fun _ => zero_le_one) y

theorem monotoneOn_halfLineIio (y : ℝ) : MonotoneOn (fun s => halfLineIio s y) (Icc (-1) 1) := by
  intro s _ s' _ hss'
  simp only
  by_cases h1 : s ≤ -1
  · rw [halfLineIio, ite_eq_left h1]; exact halfLineIio_nonneg _ _
  by_cases h2 : 1 ≤ s'
  · have h1' : ¬ s' ≤ -1 := fun h => h1 (hss'.trans h)
    rw [show halfLineIio s' y = 1 by rw [halfLineIio, ite_eq_right h1', ite_eq_left h2]]
    exact halfLineIio_le_one _ _
  have h1' : ¬ s' ≤ -1 := fun h => h1 (hss'.trans h)
  have h2' : ¬ 1 ≤ s := fun h => h2 (h.trans hss')
  rw [halfLineIio, ite_eq_right h1, ite_eq_right h2', halfLineIio, ite_eq_right h1',
    ite_eq_right h2]
  exact indicator_le_indicator_of_subset
    (Iio_subset_Iio (tan_le_tan_of_mem (not_le.1 h1) (not_le.1 h2) hss'))
    (fun _ => zero_le_one) y

theorem arctan_param_bounds (t : ℝ) :
    -1 < 2 / Real.pi * Real.arctan t ∧ 2 / Real.pi * Real.arctan t < 1 := by
  have hpi := Real.pi_pos
  have hlo := Real.neg_pi_div_two_lt_arctan t
  have hhi := Real.arctan_lt_pi_div_two t
  have e1 : 2 / Real.pi * (-(Real.pi / 2)) = -1 := by field_simp
  have e2 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
  have hc : 0 < 2 / Real.pi := by positivity
  constructor
  · rw [← e1]; exact mul_lt_mul_of_pos_left hlo hc
  · rw [← e2]; exact mul_lt_mul_of_pos_left hhi hc

theorem halfLineIic_arctan (t : ℝ) :
    (fun y => halfLineIic (2 / Real.pi * Real.arctan t) y) = (Iic t).indicator 1 := by
  obtain ⟨h1, h2⟩ := arctan_param_bounds t
  have e : Real.pi / 2 * (2 / Real.pi * Real.arctan t) = Real.arctan t := by
    field_simp [Real.pi_pos.ne']
  funext y
  rw [halfLineIic, ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2), e, Real.tan_arctan]

theorem halfLineIio_arctan (t : ℝ) :
    (fun y => halfLineIio (2 / Real.pi * Real.arctan t) y) = (Iio t).indicator 1 := by
  obtain ⟨h1, h2⟩ := arctan_param_bounds t
  have e : Real.pi / 2 * (2 / Real.pi * Real.arctan t) = Real.arctan t := by
    field_simp [Real.pi_pos.ne']
  funext y
  rw [halfLineIio, ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2), e, Real.tan_arctan]

theorem memLp_two_of_forall_abs_le_one (P : Measure ℝ) [IsFiniteMeasure P] {f : ℝ → ℝ}
    (hf : Measurable f) (h : ∀ y, |f y| ≤ 1) : MemLp f 2 P :=
  MemLp.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h y)

theorem abs_halfLineIic_le (s y : ℝ) : |halfLineIic s y| ≤ 1 := by
  rw [abs_of_nonneg (halfLineIic_nonneg s y)]; exact halfLineIic_le_one s y

theorem abs_halfLineIio_le (s y : ℝ) : |halfLineIio s y| ≤ 1 := by
  rw [abs_of_nonneg (halfLineIio_nonneg s y)]; exact halfLineIio_le_one s y

variable (P : Measure ℝ) [IsProbabilityMeasure P]

theorem integral_halfLine_one_sub_neg_one :
    ∫ y, (halfLineIic 1 y - halfLineIic (-1) y) ^ 2 ∂P = 1 ∧
      ∫ y, (halfLineIio 1 y - halfLineIio (-1) y) ^ 2 ∂P = 1 := by
  have h1 : ∀ y, halfLineIic 1 y = 1 := fun y => by norm_num [halfLineIic]
  have h2 : ∀ y, halfLineIic (-1) y = 0 := fun y => by norm_num [halfLineIic]
  have h3 : ∀ y, halfLineIio 1 y = 1 := fun y => by norm_num [halfLineIio]
  have h4 : ∀ y, halfLineIio (-1) y = 0 := fun y => by norm_num [halfLineIio]
  simp [h1, h2, h3, h4]

/-- **Bracketing numbers of all windows** `{1_{[θ+α, θ+β]} : θ ∈ ℝ}`, for every law `P` on `ℝ`:
`N_[](η, L₂(P)) ≤ (⌊8/η²⌋ + 1)²` (half-lines through Example 2.11.16, p. 306, after a monotone
reparametrization of `[−∞, ∞]` by `[−1, 1]`). -/
theorem l2BracketingNumber_range_windowCrit_le {α β : ℝ} (hαβ : α ≤ β) {η : ℝ} (hη : 0 < η) :
    l2BracketingNumber P (ENNReal.ofReal η) (range (windowCrit α β)) ≤
      (((⌊8 / η ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞) := by
  have hη2 : 0 < η / 2 := half_pos hη
  have hsplit : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]
  have hfl : ⌊2 * 1 / (η / 2) ^ 2⌋₊ ≤ ⌊8 / η ^ 2⌋₊ := by
    simpa using floor_two_mul_div_half_sq_le hη (le_refl (1 : ℝ))
  have hI := l2BracketingNumber_monotoneOn_le (P := P) (Z := fun y s => halfLineIic s y)
    (by norm_num : (-1 : ℝ) ≤ 1) measurable_halfLineIic monotoneOn_halfLineIic
    (memLp_two_of_forall_abs_le_one P (measurable_halfLineIic _) (abs_halfLineIic_le _))
    (memLp_two_of_forall_abs_le_one P (measurable_halfLineIic _) (abs_halfLineIic_le _)) hη2
  have hO := l2BracketingNumber_monotoneOn_le (P := P) (Z := fun y s => halfLineIio s y)
    (by norm_num : (-1 : ℝ) ≤ 1) measurable_halfLineIio monotoneOn_halfLineIio
    (memLp_two_of_forall_abs_le_one P (measurable_halfLineIio _) (abs_halfLineIio_le _))
    (memLp_two_of_forall_abs_le_one P (measurable_halfLineIio _) (abs_halfLineIio_le _)) hη2
  rw [(integral_halfLine_one_sub_neg_one P).1] at hI
  rw [(integral_halfLine_one_sub_neg_one P).2] at hO
  rw [hsplit, sq]
  refine l2BracketingNumber_le_mul_of_forall_eq_sub P (c := 0) measurable_const
    (MemLp.zero) (fun s hs => ?_) (hI.trans (Nat.cast_le.2 (Nat.add_le_add_right hfl 1)))
    (hO.trans (Nat.cast_le.2 (Nat.add_le_add_right hfl 1)))
  obtain ⟨θ, rfl⟩ := hs
  have hm1 := arctan_param_bounds (θ + β)
  have hm2 := arctan_param_bounds (θ + α)
  refine ⟨_, ⟨⟨_, hm1.1.le, hm1.2.le⟩, rfl⟩, _, ⟨⟨_, hm2.1.le, hm2.2.le⟩, rfl⟩, ?_⟩
  simp only
  rw [halfLineIic_arctan, halfLineIio_arctan, windowCrit_eq_sub hαβ, sub_zero]

end Global

/-! ### Integrals of window criteria under a density -/

section WindowIntegrals

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

theorem integral_windowCrit (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β : ℝ} (hαβ : α ≤ β)
    (θ : ℝ) :
    ∫ x, windowCrit α β θ x ∂P =
      densityPrimitive p (θ + β) - densityPrimitive p (θ + α) := by
  rw [windowCrit, integral_indicator_one measurableSet_Icc]
  exact measureReal_eq_densityPrimitive_sub hpm hp0 hP (by linarith) measurableSet_Icc
    Ioc_ae_eq_Icc.symm

/-- For `θ ≤ θ' ≤ θ + (β − α)`, `P(m_{θ'} − m_θ)² = Φ(θ'+β) − Φ(θ+β) + Φ(θ'+α) − Φ(θ+α)`. -/
theorem integral_sq_windowCrit_sub_of_le (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β : ℝ} (hαβ : α ≤ β)
    {θ θ' : ℝ} (h : θ ≤ θ') (h' : θ' - θ ≤ β - α) :
    ∫ x, (windowCrit α β θ' x - windowCrit α β θ x) ^ 2 ∂P =
      (densityPrimitive p (θ' + β) - densityPrimitive p (θ + β)) +
        (densityPrimitive p (θ' + α) - densityPrimitive p (θ + α)) := by
  simp_rw [sq_windowCrit_sub_windowCrit hαβ h h']
  rw [integral_add ((memLp_indicator_one P measurableSet_Ioc).integrable one_le_two)
    ((memLp_indicator_one P measurableSet_Ico).integrable one_le_two),
    integral_indicator_one measurableSet_Ioc, integral_indicator_one measurableSet_Ico,
    measureReal_eq_densityPrimitive_sub hpm hp0 hP (by linarith) measurableSet_Ioc
      (Filter.EventuallyEqSet.refl _ _),
    measureReal_eq_densityPrimitive_sub hpm hp0 hP (by linarith) measurableSet_Ico
      Ico_ae_eq_Ioc]

/-- `P(m_{θ'} − m_θ)² = |Φ(θ'+β) − Φ(θ+β)| + |Φ(θ'+α) − Φ(θ+α)|` for `|θ' − θ| ≤ β − α`. -/
theorem integral_sq_windowCrit_sub (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β : ℝ} (hαβ : α ≤ β)
    {θ θ' : ℝ} (h' : |θ' - θ| ≤ β - α) :
    ∫ x, (windowCrit α β θ' x - windowCrit α β θ x) ^ 2 ∂P =
      |densityPrimitive p (θ' + β) - densityPrimitive p (θ + β)| +
        |densityPrimitive p (θ' + α) - densityPrimitive p (θ + α)| := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  have hmono := monotone_densityPrimitive hpi hp0
  rcases le_total θ θ' with hle | hle
  · rw [integral_sq_windowCrit_sub_of_le hpm hp0 hP hαβ hle ((le_abs_self _).trans h'),
      abs_of_nonneg (sub_nonneg.2 (hmono (by linarith))),
      abs_of_nonneg (sub_nonneg.2 (hmono (by linarith)))]
  · have e : ∀ x, (windowCrit α β θ' x - windowCrit α β θ x) ^ 2 =
        (windowCrit α β θ x - windowCrit α β θ' x) ^ 2 := fun x => by ring
    simp_rw [e]
    rw [integral_sq_windowCrit_sub_of_le hpm hp0 hP hαβ hle (by
        rw [abs_sub_comm] at h'; exact (le_abs_self _).trans h'),
      abs_of_nonpos (sub_nonpos.2 (hmono (by linarith))),
      abs_of_nonpos (sub_nonpos.2 (hmono (by linarith)))]
    ring

/-- The envelope `1_{(θ₀−w+β, θ₀+w+β]} + 1_{[θ₀−w+α, θ₀+w+α)}` of the localized window class. -/
noncomputable def windowEnvelope (α β θ0 w : ℝ) (x : ℝ) : ℝ :=
  (Ioc (θ0 - w + β) (θ0 + w + β)).indicator 1 x + (Ico (θ0 - w + α) (θ0 + w + α)).indicator 1 x

theorem measurable_windowEnvelope (α β θ0 w : ℝ) : Measurable (windowEnvelope α β θ0 w) :=
  (measurable_indicator_one measurableSet_Ioc).add (measurable_indicator_one measurableSet_Ico)

theorem windowEnvelope_nonneg (α β θ0 w x : ℝ) : 0 ≤ windowEnvelope α β θ0 w x :=
  add_nonneg (indicator_one_nonneg _ _) (indicator_one_nonneg _ _)

theorem windowEnvelope_le_two (α β θ0 w x : ℝ) : windowEnvelope α β θ0 w x ≤ 2 := by
  unfold windowEnvelope; linarith [indicator_one_le_one (Ioc (θ0 - w + β) (θ0 + w + β)) x,
    indicator_one_le_one (Ico (θ0 - w + α) (θ0 + w + α)) x]

theorem abs_sub_le_of_mem_Icc' {L U a b : ℝ} (ha : L ≤ a ∧ a ≤ U) (hb : L ≤ b ∧ b ≤ U) :
    |a - b| ≤ U - L := by
  rw [abs_sub_le_iff]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- **The envelope bound**: `|m_θ − m_θ₀| ≤ 1_{(θ₀−w+β, θ₀+w+β]} + 1_{[θ₀−w+α, θ₀+w+α)}` for
`|θ − θ₀| ≤ w`. -/
theorem abs_windowCrit_sub_le_windowEnvelope {α β : ℝ} (hαβ : α ≤ β) {θ0 θ w : ℝ}
    (hθ : |θ - θ0| ≤ w) (x : ℝ) :
    |windowCrit α β θ x - windowCrit α β θ0 x| ≤ windowEnvelope α β θ0 w x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  have hw : 0 ≤ w := (abs_nonneg _).trans hθ
  have eθ := congrFun (windowCrit_eq_sub hαβ θ) x
  have e0 := congrFun (windowCrit_eq_sub hαβ θ0) x
  simp only [Pi.sub_apply] at eθ e0
  have hI : ∀ t, θ0 - w ≤ t → t ≤ θ0 + w →
      (Iic (θ0 - w + β)).indicator (1 : ℝ → ℝ) x ≤ (Iic (t + β)).indicator 1 x ∧
        (Iic (t + β)).indicator (1 : ℝ → ℝ) x ≤ (Iic (θ0 + w + β)).indicator 1 x :=
    fun t ht1 ht2 =>
      ⟨indicator_le_indicator_of_subset (Iic_subset_Iic.2 (by linarith))
        (fun _ => zero_le_one) x,
      indicator_le_indicator_of_subset (Iic_subset_Iic.2 (by linarith))
        (fun _ => zero_le_one) x⟩
  have hO : ∀ t, θ0 - w ≤ t → t ≤ θ0 + w →
      (Iio (θ0 - w + α)).indicator (1 : ℝ → ℝ) x ≤ (Iio (t + α)).indicator 1 x ∧
        (Iio (t + α)).indicator (1 : ℝ → ℝ) x ≤ (Iio (θ0 + w + α)).indicator 1 x :=
    fun t ht1 ht2 =>
      ⟨indicator_le_indicator_of_subset (Iio_subset_Iio (by linarith))
        (fun _ => zero_le_one) x,
      indicator_le_indicator_of_subset (Iio_subset_Iio (by linarith))
        (fun _ => zero_le_one) x⟩
  have a1 := abs_sub_le_of_mem_Icc' (hI θ (by linarith) (by linarith))
    (hI θ0 (by linarith) (by linarith))
  have a2 := abs_sub_le_of_mem_Icc' (hO θ (by linarith) (by linarith))
    (hO θ0 (by linarith) (by linarith))
  have i1 := congrFun (indicator_Iic_sub_indicator_Iic (show θ0 - w + β ≤ θ0 + w + β by linarith)) x
  have i2 := congrFun (indicator_Iio_sub_indicator_Iio (show θ0 - w + α ≤ θ0 + w + α by linarith)) x
  simp only [Pi.sub_apply] at i1 i2
  unfold windowEnvelope
  rw [← i1, ← i2, eθ, e0]
  calc |(Iic (θ + β)).indicator (1 : ℝ → ℝ) x - (Iio (θ + α)).indicator 1 x -
        ((Iic (θ0 + β)).indicator 1 x - (Iio (θ0 + α)).indicator 1 x)|
      = |((Iic (θ + β)).indicator (1 : ℝ → ℝ) x - (Iic (θ0 + β)).indicator 1 x) -
          ((Iio (θ + α)).indicator 1 x - (Iio (θ0 + α)).indicator 1 x)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add a1 a2)

end WindowIntegrals

/-! ### Expansions of the window criterion -/

section Expansion

variable {p : ℝ → ℝ}

/-- **Second-order expansion of the primitive** at a point where the density is differentiable:
`Φ(c + k) = Φ(c) + p(c) k + ½ p′(c) k² + o(k²)`. -/
theorem abs_densityPrimitive_sub_le (hpi : Integrable p volume) {c d : ℝ}
    (hd : HasDerivAt p d c) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ k : ℝ, |k| < δ →
      |densityPrimitive p (c + k) - densityPrimitive p c - p c * k - d / 2 * k ^ 2| ≤
        ε * k ^ 2 := by
  have ho := (hasDerivAt_iff_isLittleO.1 hd).def hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.eventually_nhds_iff.1 ho
  refine ⟨δ, hδ, fun k hk => ?_⟩
  have hcl : Continuous fun x : ℝ => d * (x - c) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hlin : IntervalIntegrable (fun x => p c + d * (x - c)) volume c (c + k) :=
    (continuous_const.add hcl).intervalIntegrable _ _
  have hx : ∫ x in c..c + k, (x - c) = k ^ 2 / 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x) c, integral_id]; ring
  have hint : ∫ x in c..c + k, (p c + d * (x - c)) = p c * k + d / 2 * k ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcl.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hx]
    simp only [smul_eq_mul]
    ring
  have heq : densityPrimitive p (c + k) - densityPrimitive p c - p c * k - d / 2 * k ^ 2 =
      ∫ x in c..c + k, (p x - (p c + d * (x - c))) := by
    rw [intervalIntegral.integral_sub hpi.intervalIntegrable hlin, hint,
      intervalIntegral_eq_sub_densityPrimitive hpi]
    ring
  rw [heq]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + k)
    (C := ε * |k|) (f := fun x => p x - (p c + d * (x - c))) fun x hx => by
      have hxc : |x - c| ≤ |c + k - c| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)
      rw [add_sub_cancel_left] at hxc
      have h1 := hδε (show dist x c < δ by rw [Real.dist_eq]; exact hxc.trans_lt hk)
      simp only [smul_eq_mul, Real.norm_eq_abs] at h1 ⊢
      calc |p x - (p c + d * (x - c))| = |p x - p c - (x - c) * d| := by ring_nf
        _ ≤ ε * |x - c| := h1
        _ ≤ ε * |k| := mul_le_mul_of_nonneg_left hxc hε.le
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hb
  calc _ ≤ ε * |k| * |k| := hb
    _ = ε * k ^ 2 := by rw [mul_assoc, abs_mul_abs_self, ← sq]

/-- The population criterion `M(θ) = P 1_{[θ+α, θ+β]} = Φ(θ+β) − Φ(θ+α)`. -/
noncomputable def windowMean (p : ℝ → ℝ) (α β θ : ℝ) : ℝ :=
  densityPrimitive p (θ + β) - densityPrimitive p (θ + α)

/-- **First-order condition**: at a maximizer `θ₀` of `M`, with `p` continuous at `θ₀ + α` and
`θ₀ + β`, the density takes equal values at the two ends of the window. -/
theorem eq_of_forall_windowMean_le (hpm : Measurable p) (hpi : Integrable p volume)
    {α β θ0 : ℝ} (hc1 : ContinuousAt p (θ0 + α)) (hc2 : ContinuousAt p (θ0 + β))
    (hmax : ∀ θ, windowMean p α β θ ≤ windowMean p α β θ0) : p (θ0 + α) = p (θ0 + β) := by
  have hd : HasDerivAt (windowMean p α β) (p (θ0 + β) - p (θ0 + α)) θ0 :=
    ((hasDerivAt_densityPrimitive hpm hpi hc2).comp_add_const θ0 β).sub
      ((hasDerivAt_densityPrimitive hpm hpi hc1).comp_add_const θ0 α)
  have h0 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) hd
  linarith

/-- **The two-term expansion of Example 3.2.13** (p. 403: "The second derivative of
`θ ↦ P[θ − 1, θ + 1]` equals `p′(θ + 1) − p′(θ − 1)`"): if `p` is differentiable at `θ₀ + α`
and `θ₀ + β` with derivatives `d₁`, `d₂` and `p(θ₀ + α) = p(θ₀ + β)`, then
`M(θ₀ + k) = M(θ₀) + ½(d₂ − d₁)k² + o(k²)`. -/
theorem abs_windowMean_sub_le (hpi : Integrable p volume) {α β θ0 d1 d2 : ℝ}
    (hd1 : HasDerivAt p d1 (θ0 + α)) (hd2 : HasDerivAt p d2 (θ0 + β))
    (heq : p (θ0 + α) = p (θ0 + β)) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ k : ℝ, |k| < δ →
      |windowMean p α β (θ0 + k) - windowMean p α β θ0 - 1 / 2 * (d2 - d1) * k ^ 2| ≤
        ε * k ^ 2 := by
  obtain ⟨δ1, hδ1, h1⟩ := abs_densityPrimitive_sub_le hpi hd1 (half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := abs_densityPrimitive_sub_le hpi hd2 (half_pos hε)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun k hk => ?_⟩
  have e1 := h1 k (hk.trans_le (min_le_left _ _))
  have e2 := h2 k (hk.trans_le (min_le_right _ _))
  have e : windowMean p α β (θ0 + k) - windowMean p α β θ0 - 1 / 2 * (d2 - d1) * k ^ 2 =
      (densityPrimitive p (θ0 + β + k) - densityPrimitive p (θ0 + β) - p (θ0 + β) * k -
          d2 / 2 * k ^ 2) -
        (densityPrimitive p (θ0 + α + k) - densityPrimitive p (θ0 + α) - p (θ0 + α) * k -
          d1 / 2 * k ^ 2) := by
    unfold windowMean
    rw [show θ0 + k + β = θ0 + β + k by ring, show θ0 + k + α = θ0 + α + k by ring, heq]
    ring
  rw [e]
  calc _ ≤ ε / 2 * k ^ 2 + ε / 2 * k ^ 2 := (abs_sub _ _).trans (add_le_add e2 e1)
    _ = ε * k ^ 2 := by ring

/-- `r (Φ(c + s/r) − Φ(c)) → Φ′(c) s` as `r → ∞`. -/
theorem tendsto_mul_sub_of_hasDerivAt {f : ℝ → ℝ} {c d : ℝ} (hd : HasDerivAt f d c)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (s : ℝ) :
    Tendsto (fun n => r n * (f (c + (r n)⁻¹ * s) - f c)) atTop (𝓝 (d * s)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have hu : Tendsto (fun n => (r n)⁻¹ * s) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_inv_atTop_zero.comp hr).mul_const s,
      (hr.eventually_gt_atTop 0).mono fun n hn => mul_ne_zero (inv_ne_zero hn.ne') hs⟩
  have h := (hd.tendsto_slope_zero.comp hu).const_mul s
  rw [mul_comm d s]
  refine h.congr' ((hr.eventually_gt_atTop 0).mono fun n hn => ?_)
  simp only [Function.comp, smul_eq_mul]
  field_simp

end Expansion

end IntervalIndicators

end EmpiricalProcess
