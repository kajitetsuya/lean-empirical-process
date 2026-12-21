/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.L2Aux
import EmpiricalProcess.Bracketing.Maximal
import EmpiricalProcess.Donsker.Equicontinuity

/-!
# Truncation of differences for the bracketing central limit theorem

For an envelope `G` of `𝓕` and a level `K > 0`, each difference `h = f − g` of members of `𝓕`
splits as `h = 2K · h_K + h^K`, where
`h_K = (2K)⁻¹ 1{2G ≤ K} h` takes values in `[−1/2, 1/2]` and `h^K = 1{2G > K} h`.
The truncated parts inherit brackets from those of `𝓕` (two brackets per difference), and the
tails are dominated by `2G 1{2G > K}`. This is the truncation device of the proof of
Theorem 2.5.8 in van der Vaart and Wellner (2023), p. 196, applied once at the level
`K = a√n` instead of along the chain.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- The truncated, rescaled part `(2K)⁻¹ 1{2G ≤ K} h`. -/
noncomputable def truncLow (G : 𝒳 → ℝ) (K : ℝ) (h : 𝒳 → ℝ) : 𝒳 → ℝ :=
  fun z => (2 * K)⁻¹ * {z | 2 * G z ≤ K}.indicator h z

/-- The tail part `1{2G > K} h`. -/
noncomputable def truncHigh (G : 𝒳 → ℝ) (K : ℝ) (h : 𝒳 → ℝ) : 𝒳 → ℝ :=
  {z | K < 2 * G z}.indicator h

omit [MeasurableSpace 𝒳] in
theorem truncLow_add_truncHigh (G : 𝒳 → ℝ) {K : ℝ} (hK : 0 < K) (h : 𝒳 → ℝ) (z : 𝒳) :
    2 * K * truncLow G K h z + truncHigh G K h z = h z := by
  simp only [truncLow, truncHigh]
  by_cases hz : 2 * G z ≤ K
  · rw [indicator_of_mem (show z ∈ {z | 2 * G z ≤ K} from hz),
      indicator_of_notMem (show z ∉ {z | K < 2 * G z} from not_lt.2 hz)]
    field_simp
    ring
  · rw [indicator_of_notMem (show z ∉ {z | 2 * G z ≤ K} from hz),
      indicator_of_mem (show z ∈ {z | K < 2 * G z} from not_le.1 hz)]
    ring

theorem measurable_truncLow {G : 𝒳 → ℝ} (hGm : Measurable G) (K : ℝ) {h : 𝒳 → ℝ}
    (hh : Measurable h) : Measurable (truncLow G K h) :=
  (hh.indicator (measurableSet_le (hGm.const_mul 2) measurable_const)).const_mul _

theorem measurable_truncHigh {G : 𝒳 → ℝ} (hGm : Measurable G) (K : ℝ) {h : 𝒳 → ℝ}
    (hh : Measurable h) : Measurable (truncHigh G K h) :=
  hh.indicator (measurableSet_lt measurable_const (hGm.const_mul 2))

omit [MeasurableSpace 𝒳] in
theorem abs_truncLow_le {G : 𝒳 → ℝ} {K : ℝ} (hK : 0 < K) {h : 𝒳 → ℝ}
    (hh : ∀ z, |h z| ≤ 2 * G z) (z : 𝒳) : |truncLow G K h z| ≤ 1 / 2 := by
  simp only [truncLow]
  by_cases hz : 2 * G z ≤ K
  · rw [indicator_of_mem (show z ∈ {z | 2 * G z ≤ K} from hz), abs_mul,
      abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 2 * K))]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [hh z]
  · rw [indicator_of_notMem (show z ∉ {z | 2 * G z ≤ K} from hz)]
    norm_num

omit [MeasurableSpace 𝒳] in
theorem abs_truncHigh_le {G : 𝒳 → ℝ} {K : ℝ} {h : 𝒳 → ℝ} (hh : ∀ z, |h z| ≤ 2 * G z)
    (z : 𝒳) :
    |truncHigh G K h z| ≤ {z | K < 2 * G z}.indicator (fun z => 2 * G z) z := by
  simp only [truncHigh]
  by_cases hz : K < 2 * G z
  · rw [indicator_of_mem (show z ∈ {z | K < 2 * G z} from hz),
      indicator_of_mem (show z ∈ {z | K < 2 * G z} from hz)]
    exact hh z
  · rw [indicator_of_notMem (show z ∉ {z | K < 2 * G z} from hz),
      indicator_of_notMem (show z ∉ {z | K < 2 * G z} from hz)]
    simp

theorem eLpNorm_truncLow_le {G : 𝒳 → ℝ} (hGm : Measurable G) {K : ℝ} (hK : 0 < K)
    {h : 𝒳 → ℝ} (hh : Measurable h) :
    eLpNorm (truncLow G K h) 2 P ≤ ENNReal.ofReal (2 * K)⁻¹ * eLpNorm h 2 P := by
  have heq : (fun z => (2 * K)⁻¹ * |h z|) = ((2 * K)⁻¹ : ℝ) • fun z => |h z| := rfl
  calc eLpNorm (truncLow G K h) 2 P ≤ eLpNorm (fun z => (2 * K)⁻¹ * |h z|) 2 P := by
        refine eLpNorm_mono_real (measurable_truncLow hGm K hh).aestronglyMeasurable
          fun z => ?_
        simp only [truncLow, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 2 * K))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hz : 2 * G z ≤ K
        · rw [indicator_of_mem (show z ∈ {z | 2 * G z ≤ K} from hz)]
        · rw [indicator_of_notMem (show z ∉ {z | 2 * G z ≤ K} from hz)]
          simp
    _ = ENNReal.ofReal (2 * K)⁻¹ * eLpNorm h 2 P := by
        rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
        congr 1
        simpa only [Real.norm_eq_abs] using eLpNorm_norm (p := 2) (μ := P) h hh.aestronglyMeasurable

/-! ### Brackets for the truncated differences -/

/-- The truncated differences of members of `𝓕`. -/
noncomputable def truncDiffs (G : 𝒳 → ℝ) (K : ℝ) (F : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  (fun p : (𝒳 → ℝ) × (𝒳 → ℝ) => truncLow G K (p.1 - p.2)) '' (F ×ˢ F)

/-- Brackets of size `< ε` for `𝓕` give brackets of size `< 2(2K)⁻¹ε` for the truncated
differences, two brackets per difference. -/
theorem l2BracketingNumber_truncDiffs_le {G : 𝒳 → ℝ} (hGm : Measurable G) {K : ℝ}
    (hK : 0 < K) {F : Set (𝒳 → ℝ)} {ε : ℝ} (hN : l2BracketingNumber P (ENNReal.ofReal ε) F ≠ ⊤) :
    l2BracketingNumber P (ENNReal.ofReal (2 * (2 * K)⁻¹ * ε)) (truncDiffs G K F) ≤
      (((l2BracketingNumber P (ENNReal.ofReal ε) F).toNat ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top hN
  set N := (l2BracketingNumber P (ENNReal.ofReal ε) F).toNat
  set c : ℝ := (2 * K)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (by positivity)
  set A := {z : 𝒳 | 2 * G z ≤ K}
  have hA : MeasurableSet A := measurableSet_le (hGm.const_mul 2) measurable_const
  let e : Fin (N ^ 2) ≃ Fin N × Fin N := (finCongr (sq N)).trans finProdFinEquiv.symm
  let b' : Fin (N ^ 2) → (𝒳 → ℝ) × (𝒳 → ℝ) := fun k =>
    ((fun z => c * A.indicator ((b (e k).1).1 - (b (e k).2).2) z),
      (fun z => c * A.indicator ((b (e k).1).2 - (b (e k).2).1) z))
  refine iInf₂_le_of_le (N ^ 2) ⟨b', fun k => ?_, ?_⟩ le_rfl
  · obtain ⟨⟨hli, hui, hLli, hLui⟩, hlei, hsi⟩ := hb.1 (e k).1
    obtain ⟨⟨hlj, huj, hLlj, hLuj⟩, hlej, hsj⟩ := hb.1 (e k).2
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact ((hli.sub huj).indicator hA).const_mul c
    · exact ((hui.sub hlj).indicator hA).const_mul c
    · exact ((hLli.sub hLuj).indicator hA.nullMeasurableSet).const_mul c
    · exact ((hLui.sub hLlj).indicator hA.nullMeasurableSet).const_mul c
    · intro z
      refine mul_le_mul_of_nonneg_left ?_ hc0.le
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        have := hlei z; have := hlej z
        simp only [Pi.sub_apply]; linarith
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    · -- the size
      have hsum : eLpNorm (((b (e k).1).2 - (b (e k).1).1) + ((b (e k).2).2 - (b (e k).2).1))
          2 P < ENNReal.ofReal ε + ENNReal.ofReal ε :=
        (eLpNorm_add_le one_le_two).trans_lt (ENNReal.add_lt_add hsi hsj)
      have hm : AEStronglyMeasurable ((b' k).2 - (b' k).1) P :=
        ((((hui.sub hlj).indicator hA).const_mul c).sub
          (((hli.sub huj).indicator hA).const_mul c)).aestronglyMeasurable
      calc l2BracketSize P (b' k).1 (b' k).2
          ≤ eLpNorm (c • (((b (e k).1).2 - (b (e k).1).1) + ((b (e k).2).2 - (b (e k).2).1)))
            2 P := by
            refine eLpNorm_mono_real hm fun z => ?_
            have h1 := hlei z; have h2 := hlej z
            simp only [b', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Real.norm_eq_abs]
            by_cases hz : z ∈ A
            · rw [indicator_of_mem hz, indicator_of_mem hz]
              simp only [Pi.sub_apply]
              rw [← mul_sub, abs_mul, abs_of_pos hc0]
              refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hc0.le
              rw [abs_of_nonneg (by linarith)]
              ring
            · rw [indicator_of_notMem hz, indicator_of_notMem hz]
              simp only [mul_zero, sub_zero, abs_zero]
              exact mul_nonneg hc0.le (by linarith)
        _ = ENNReal.ofReal c * eLpNorm (((b (e k).1).2 - (b (e k).1).1) +
              ((b (e k).2).2 - (b (e k).2).1)) 2 P := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc0.le]
        _ < ENNReal.ofReal c * (ENNReal.ofReal ε + ENNReal.ofReal ε) :=
            ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top hsum
        _ ≤ ENNReal.ofReal (2 * c * ε) := by
            rcases le_or_gt ε 0 with hε | hε
            · rw [ENNReal.ofReal_of_nonpos hε] at hsi
              exact absurd hsi (not_lt.2 zero_le)
            rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_mul hc0.le]
            exact le_of_eq (congrArg _ (by ring))
  · rintro _ ⟨⟨f, g⟩, ⟨hf, hg⟩, rfl⟩
    obtain ⟨i, hli, hui⟩ := hb.2 f hf
    obtain ⟨j, hlj, huj⟩ := hb.2 g hg
    refine ⟨e.symm (i, j), ?_, ?_⟩ <;> intro z <;>
      simp only [b', Equiv.apply_symm_apply, truncLow] <;>
      refine mul_le_mul_of_nonneg_left ?_ hc0.le <;>
      by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have := hli z; have := huj z
      simp only [Pi.sub_apply]; linarith
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have := hui z; have := hlj z
      simp only [Pi.sub_apply]; linarith
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]

/-- `√(1 + log N') ≤ √2 √(1 + log N)` when `N' ≤ N²`. -/
theorem entropyIntegrand_le_of_le_sq {N' : ℕ∞} {N : ℕ} (h : N' ≤ ((N ^ 2 : ℕ) : ℕ∞)) :
    entropyIntegrand N' ≤ ENNReal.ofReal (Real.sqrt 2) * entropyIntegrand N := by
  have hN' : N' ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
  simp only [entropyIntegrand, hN', ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  have hle : N'.toNat ≤ N ^ 2 := by
    have := ENat.toNat_le_toNat h (ENat.natCast_ne_top _)
    rwa [ENat.toNat_natCast] at this
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hlog : Real.log (N'.toNat : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N'.toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have h2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log N := by
        rw [Real.log_pow]; norm_num
      rw [← h2]
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
  linarith

/-- **The bracketing integral of the truncated differences**:
`J_[]((2K)⁻¹δ, truncated differences) ≤ 2√2 (2K)⁻¹ J_[](δ, 𝓕)`. -/
theorem l2BracketingIntegral_truncDiffs_le {G : 𝒳 → ℝ} (hGm : Measurable G) {K : ℝ}
    (hK : 0 < K) (F : Set (𝒳 → ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    l2BracketingIntegral P ((2 * K)⁻¹ * δ) (truncDiffs G K F) ≤
      ENNReal.ofReal (2 * Real.sqrt 2 * (2 * K)⁻¹) * l2BracketingIntegral P δ F := by
  set c : ℝ := (2 * K)⁻¹
  have hc0 : 0 < c := inv_pos.2 (by positivity)
  have hδ' : c * δ = (2 * c) * (δ / 2) := by ring
  unfold l2BracketingIntegral bracketingIntegral
  rw [hδ', setLIntegral_Ioc_mul _ (by positivity) (δ / 2)]
  calc ENNReal.ofReal (2 * c) * ∫⁻ s in Ioc 0 (δ / 2), entropyIntegrand
        (bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal (2 * c * s))
          (truncDiffs G K F))
      ≤ ENNReal.ofReal (2 * c) * ∫⁻ s in Ioc 0 (δ / 2), ENNReal.ofReal (Real.sqrt 2) *
          entropyIntegrand (bracketingNumber (L2Admissible P) (l2BracketSize P)
            (ENNReal.ofReal s) F) := by
        refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun s _ => ?_)
          zero_le
        by_cases hN : l2BracketingNumber P (ENNReal.ofReal s) F = ⊤
        · have : entropyIntegrand (bracketingNumber (L2Admissible P) (l2BracketSize P)
              (ENNReal.ofReal s) F) = ⊤ := by
            simp only [entropyIntegrand]; exact ite_eq_left hN
          rw [this, ENNReal.mul_top (by simp)]
          exact le_top
        · have h := l2BracketingNumber_truncDiffs_le (P := P) hGm hK hN
          have hNe : l2BracketingNumber P (ENNReal.ofReal s) F =
              (((l2BracketingNumber P (ENNReal.ofReal s) F).toNat : ℕ) : ℕ∞) :=
            (ENat.natCast_toNat hN).symm
          have := entropyIntegrand_le_of_le_sq h
          rw [← hNe] at this
          exact this
    _ = ENNReal.ofReal (2 * c) * ENNReal.ofReal (Real.sqrt 2) * ∫⁻ s in Ioc 0 (δ / 2),
          entropyIntegrand (bracketingNumber (L2Admissible P) (l2BracketSize P)
            (ENNReal.ofReal s) F) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 * c) * ∫⁻ s in Ioc 0 δ,
          entropyIntegrand (bracketingNumber (L2Admissible P) (l2BracketSize P)
            (ENNReal.ofReal s) F) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (le_of_eq (congrArg _ (by ring))) ?_
        exact lintegral_mono_set (Ioc_subset_Ioc_right (by linarith))

end EmpiricalProcess
