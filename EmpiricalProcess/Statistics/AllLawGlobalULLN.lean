/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.AllLawGaussianComplexity
import EmpiricalProcess.Statistics.BoundedSquareContraction
import EmpiricalProcess.Symmetrization.PMeasurable
import EmpiricalProcess.Donsker.Equicontinuity

/-!
# Global mean and squared-pair laws from all-law Gaussian bounds

In the all-law remark of van der Vaart and Wellner (2023), p. 262,
boundedness and the given Gaussian norm bound supply conditional
Rademacher bounds. Actual raw-local difference P-measurability at a large
radius supplies the global difference class by SET EQUALITY. The separate
global squared-PAIR assumption is used as given. No transformed Pm closure
or entropy-integrability premise is introduced.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open GaussianComparison
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
private theorem difference_bound {G : Set (X → ℝ)} {M : ℝ}
    (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M) :
    ∀ h ∈ image2 (fun f g : X → ℝ => f - g) G G, ∀ x, |h x| ≤ 2 * M := by
  rintro h ⟨f, hf, g, hg, rfl⟩ x
  exact (abs_sub _ _).trans (by linarith [hGM f hf x, hGM g hg x])

private theorem global_diff_pMeasurable (P : Measure X) [IsProbabilityMeasure P]
    {G : Set (X → ℝ)} (hm : ∀ f ∈ G, Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M)
    (hLocal : ∀ δ : ℝ, 0 < δ → IsPMeasurableClass P (closeDiffs P G δ)) :
    IsPMeasurableClass P (image2 (fun f g : X → ℝ => f - g) G G) := by
  have he : closeDiffs P G (2 * M + 1) = image2 (fun f g : X → ℝ => f - g) G G := by
    ext h
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp.1, p.2, hp.2.1, rfl⟩
    · rintro ⟨f, hf, g, hg, rfl⟩
      refine ⟨(f, g), ⟨hf, hg, ?_⟩, rfl⟩
      have hb : ∀ x, |(f - g) x| ≤ 2 * M :=
        difference_bound hGM _ ⟨f, hf, g, hg, rfl⟩
      calc eLpNorm (f - g) 2 P ≤ eLpNorm (fun _ : X => 2 * M) 2 P :=
          eLpNorm_mono_real ((hm f hf).sub (hm g hg)).aestronglyMeasurable hb
        _ = ENNReal.ofReal (2 * M) := by
          rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
            ENNReal.one_rpow, mul_one, Real.eNorm_of_nonneg (by positivity)]
        _ < ENNReal.ofReal (2 * M + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  rw [← he]
  exact hLocal _ (by positivity)

private theorem outer_mean_le_of_signed_bound (P : Measure X) [IsProbabilityMeasure P]
    {H : Set (X → ℝ)} (hH : IsPMeasurableClass P H) (hi : ∀ h ∈ H, Integrable h P)
    (n : ℕ) {B : ℝ≥0∞}
    (hb : ∀ y : Fin n → X, ∫⁻ e, symmetrizedSup H n (y, e) ∂rademacherMeasure n ≤ B) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P H n) ≤ 2 * B := by
  have h := EmpiricalProcess.outerLIntegral_empiricalSup_le P hH.1 hi n
  rw [hH.outerLIntegral_symmetrizedSup_eq_lintegral_prod n] at h
  refine h.trans (mul_le_mul' le_rfl ?_)
  exact (lintegral_mono hb).trans_eq (by simp)

omit [MeasurableSpace X] in
private theorem signed_globalDiff_mean_le_rate {G : Set (X → ℝ)} {n : ℕ}
    (y : Fin n → X) {K : ℝ≥0∞}
    (hK : (∫⁻ e, ⨆ p : G × G, ‖∑ i,
      ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * boolSign (e i)‖ₑ
        ∂rademacherMeasure n) ≤ K) :
    (∫⁻ e, symmetrizedSup (image2 (fun f g : X → ℝ => f - g) G G) n (y, e)
      ∂rademacherMeasure n) ≤ ENNReal.ofReal ((Real.sqrt n)⁻¹) * K := by
  have hs : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hpt : ∀ e, symmetrizedSup (image2 (fun f g : X → ℝ => f - g) G G) n (y, e) ≤
      ENNReal.ofReal ((Real.sqrt n)⁻¹) * ⨆ p : G × G, ‖∑ i,
        ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * boolSign (e i)‖ₑ := by
    intro e
    simp only [symmetrizedSup, iSup_image2, Pi.sub_apply]
    refine iSup₂_le fun f hf => iSup₂_le fun g hg => ?_
    have he : (n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (y i) - g (y i)) =
        (Real.sqrt n)⁻¹ * ∑ i, ((Real.sqrt n)⁻¹ * (f (y i) - g (y i))) * boolSign (e i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [hs]
      ring
    rw [he, eNorm_mul, Real.eNorm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul' le_rfl (le_iSup_of_le ((⟨f, hf⟩, ⟨g, hg⟩) : G × G) le_rfl)
  calc _ ≤ ∫⁻ e, ENNReal.ofReal ((Real.sqrt n)⁻¹) * ⨆ p : G × G, ‖∑ i,
        ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * boolSign (e i)‖ₑ
          ∂rademacherMeasure n := lintegral_mono hpt
    _ = ENNReal.ofReal ((Real.sqrt n)⁻¹) *
      (∫⁻ e, ⨆ p : G × G, ‖∑ i,
        ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * boolSign (e i)‖ₑ
          ∂rademacherMeasure n) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl hK

omit [MeasurableSpace X] in
private theorem signed_square_mean_le {H : Set (X → ℝ)} {M : ℝ}
    (hM : 0 < M) (hHM : ∀ h ∈ H, ∀ x, |h x| ≤ 2 * M) {n : ℕ} (y : Fin n → X) :
    (∫⁻ e, symmetrizedSup ((fun h x => h x ^ 2) '' H) n (y, e) ∂rademacherMeasure n) ≤
      (8 * ENNReal.ofReal M) * ∫⁻ e, symmetrizedSup H n (y, e) ∂rademacherMeasure n := by
  have hCon := lintegral_rademacher_sq_le_of_bounded
    (fun h : H => fun i => (h : X → ℝ) (y i)) hM (fun h i => hHM h h.2 (y i))
  simp_rw [iSup_subtype] at hCon
  have hsq : ∀ e,
      symmetrizedSup ((fun h x => h x ^ 2) '' H) n (y, e) = ENNReal.ofReal (n : ℝ)⁻¹ *
        ⨆ h ∈ H, ‖∑ i, boolSign (e i) * h (y i) ^ 2‖ₑ := by
    intro e
    simp only [symmetrizedSup, iSup_image]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun h => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _hh => ?_
    rw [eNorm_mul, Real.eNorm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  have horig : ∀ e, symmetrizedSup H n (y, e) = ENNReal.ofReal (n : ℝ)⁻¹ *
      ⨆ h ∈ H, ‖∑ i, boolSign (e i) * h (y i)‖ₑ := by
    intro e
    simp only [symmetrizedSup]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun h => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _hh => ?_
    rw [eNorm_mul, Real.eNorm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  rw [lintegral_congr hsq, lintegral_congr horig,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul' le_rfl hCon).trans_eq (by ring)

/-- Uniform global mean and squared-PAIR outer laws in the proof of the
all-law remark (van der Vaart and Wellner (2023), p. 262), at rate n^-1/2.
A finite common constant is DERIVED from the GIVEN all-law Gaussian norm
bound and the bounded original class. Actual raw-local Pm at a large radius
gives global difference Pm by exact equality; GLOBAL squared-PAIR Pm is used
as given. No entropy integral, supplied ULLN, fourth moment or arbitrary Pm
closure replaces these steps. The bounded original envelope is derived
from standing all-law uniform square integrability in the final consumer. -/
theorem exists_global_pair_ulln_bound_of_allLaw
    {G : Set (X → ℝ)} (hG : G.Nonempty) (hm : ∀ f ∈ G, Measurable f)
    {M : ℝ} (hM : 0 < M) (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M)
    (hLocal : ∀ P : ProbabilityMeasure X, ∀ δ : ℝ, 0 < δ →
      IsPMeasurableClass (P : Measure X) (closeDiffs (P : Measure X) G δ))
    (hSq : ∀ P : ProbabilityMeasure X, IsPMeasurableClass (P : Measure X)
      (image2 (fun f g x => (f x - g x) ^ 2) G G))
    (ν : ProbabilityMeasure X → Measure (LInf G))
    (hprob : ∀ Q, IsProbabilityMeasure (ν Q))
    (ht : ∀ Q (ε : ℝ), 0 < ε → ∃ K : Set (LInf G), IsCompact K ∧
      ν Q Kᶜ ≤ ENNReal.ofReal ε)
    (hν : ∀ Q k (c : Fin k → G), (ν Q).map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); (Q : Measure X)]))
    {C : ℝ≥0∞} (hCt : C ≠ ⊤) (hC : ∀ Q, ∫⁻ z, ‖z‖ₑ ∂ν Q ≤ C) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (P : ProbabilityMeasure X) (n : ℕ), 0 < n →
      outerLIntegral (Measure.pi fun _ : Fin n => (P : Measure X))
          (empiricalSup (P : Measure X) (image2 (fun f g : X → ℝ => f - g) G G) n) ≤
        ENNReal.ofReal ((Real.sqrt n)⁻¹) * B ∧
      outerLIntegral (Measure.pi fun _ : Fin n => (P : Measure X))
          (empiricalSup (P : Measure X) (image2 (fun f g x => (f x - g x) ^ 2) G G) n) ≤
        ENNReal.ofReal ((Real.sqrt n)⁻¹) * B := by
  let H := image2 (fun f g : X → ℝ => f - g) G G
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * (2 * (C + ENNReal.ofReal M))
  let B : ℝ≥0∞ := 2 * K + (16 * ENNReal.ofReal M) * K
  have hBt : B ≠ ⊤ := by dsimp [B, K]; finiteness
  refine ⟨B, hBt, fun P n hn => ?_⟩
  have hH := global_diff_pMeasurable (P : Measure X) hm hM.le hGM (hLocal P)
  have hHM : ∀ h ∈ H, ∀ x, |h x| ≤ 2 * M := difference_bound hGM
  have hmean : ∀ y : Fin n → X, ∫⁻ e, symmetrizedSup H n (y, e) ∂rademacherMeasure n ≤
      ENNReal.ofReal ((Real.sqrt n)⁻¹) * K := fun y =>
    signed_globalDiff_mean_le_rate y (lintegral_rademacher_globalPairs_le_allLaw hG hm hM.le hGM
      ν hprob ht hν hCt hC hn y)
  have hiH : ∀ h ∈ H, Integrable h (P : Measure X) := fun h hh =>
    Integrable.of_bound (hH.1 h hh).aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hHM h hh x)
  have hU := outer_mean_le_of_signed_bound (P : Measure X) hH hiH n hmean
  have he : ((fun h x => h x ^ 2) '' H) = image2 (fun f g x => (f x - g x) ^ 2) G G := by
    ext u
    constructor
    · rintro ⟨h, ⟨f, hf, g, hg, rfl⟩, rfl⟩
      exact ⟨f, hf, g, hg, rfl⟩
    · rintro ⟨f, hf, g, hg, rfl⟩
      exact ⟨f - g, ⟨f, hf, g, hg, rfl⟩, rfl⟩
  have hHsq : IsPMeasurableClass (P : Measure X) ((fun h x => h x ^ 2) '' H) := by
    rw [he]
    exact hSq P
  have hiSq : ∀ u ∈ ((fun h x => h x ^ 2) '' H), Integrable u (P : Measure X) := by
    rintro u ⟨h, hh, rfl⟩
    apply Integrable.of_bound (hHsq.1 _ ⟨h, hh, rfl⟩).aestronglyMeasurable (4 * M ^ 2)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := hHM h hh x
    have hs : |h x| ^ 2 ≤ (2 * M) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hb
    simpa only [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hs
  have hUSq := outer_mean_le_of_signed_bound (P : Measure X) hHsq hiSq n
    (fun y => (signed_square_mean_le hM hHM y).trans
      (mul_le_mul' le_rfl (hmean y)))
  rw [he] at hUSq
  constructor
  · refine hU.trans ?_
    calc _ = ENNReal.ofReal ((Real.sqrt n)⁻¹) * (2 * K) := by ring
      _ ≤ _ := mul_le_mul' le_rfl le_self_add
  · refine hUSq.trans ?_
    calc _ = ENNReal.ofReal ((Real.sqrt n)⁻¹) * ((16 * ENNReal.ofReal M) * K) := by ring
      _ ≤ _ := mul_le_mul' le_rfl le_add_self

end EmpiricalProcess
