/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.MaximalEnvelope
import EmpiricalProcess.Bracketing.Euclidean

/-!
# Small triangular classes from actual polynomial L2 brackets

This is a rowwise consequence of van der Vaart and Wellner (2023), Theorem
2.14.16, p. 337, in its proved envelope form with constant 195. That owner
already derives its unbounded-envelope bound by truncation, bounded
bracketing and the proper square-moment tail estimate. It is reused rather
than replacing it by an assumed empirical-process conclusion.

The deterministic bracket and envelope hypotheses must be derived for an
application. They are P-specific, not uniform-Q entropy. The result supplies
the small moving-kernel process step in Cattaneo–Jansson–Nagasawa (2020),
online appendix, Lemma MS(i), p. 18.
-/

namespace EmpiricalProcess

open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Z : Type*} [MeasurableSpace Z]

/-- A quantitative nonstandardized L2 bracketing integral bound from actual
strict-radius polynomial covers. This is the parameter-net integration step
of van der Vaart–Wellner (2023), Theorem 2.7.17, p. 246, used with Theorem
2.14.16, p. 337. The bound is P-specific and asserts no VC or uniform-Q property. -/
theorem l2BracketingIntegral_le_of_scaled_polynomial_covers
    (P : Measure Z) (F : Set (Z → ℝ)) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (v : ℕ)
    (hcover : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ N : ℕ,
      l2BracketingNumber P (ENNReal.ofReal (δ * t)) F ≤ N ∧
        (N : ℝ) ≤ (A / t + 2) ^ v) :
    l2BracketingIntegral P δ F ≤
      ENNReal.ofReal (δ * (Real.sqrt (1 + 2 * v) + 2 * Real.sqrt (v * A))) := by
  let C : ℝ := 1 + 2 * v
  let B : ℝ := v * A
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal (δ * t)) F) ≤
        ENNReal.ofReal (Real.sqrt C) + ENNReal.ofReal (Real.sqrt B) *
          ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    obtain ⟨N, hN, hcard⟩ := hcover t ht
    apply (entropyIntegrand_mono hN).trans
    simp only [entropyIntegrand, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
    have hlog : Real.log (N : ℝ) ≤ v * (A / t + 2) := by
      rcases Nat.eq_zero_or_pos N with hn | hn
      · rw [hn, Nat.cast_zero, Real.log_zero]
        positivity
      · have hp : 0 < A / t + 2 := by positivity
        calc
          Real.log (N : ℝ) ≤ Real.log ((A / t + 2) ^ v) :=
            Real.log_le_log (by exact_mod_cast hn) hcard
          _ = v * Real.log (A / t + 2) := Real.log_pow _ _
          _ ≤ v * (A / t + 2) := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos hp).trans (by linarith)) (by positivity)
    have hroot : Real.sqrt (1 + Real.log (N : ℝ)) ≤
        Real.sqrt C + Real.sqrt B * t ^ (-(1 / 2 : ℝ)) := by
      have haux : 1 + Real.log (N : ℝ) ≤ C + B / t := by
        calc
          1 + Real.log (N : ℝ) ≤ 1 + v * (A / t + 2) := by linarith
          _ = C + B / t := by dsimp only [C, B]; ring
      calc
        Real.sqrt (1 + Real.log (N : ℝ)) ≤ Real.sqrt (C + B / t) := Real.sqrt_le_sqrt haux
        _ ≤ Real.sqrt C + Real.sqrt (B / t) := sqrt_add_le_add_sqrt hC (by positivity)
        _ = _ := by
          rw [Real.sqrt_div' _ ht.1.le, Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
          ring
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hroot
  have hi : (∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt C) + ENNReal.ofReal (Real.sqrt B) *
        ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)))) =
      ENNReal.ofReal (Real.sqrt C + 2 * Real.sqrt B) := by
    rw [lintegral_add_left measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioc_rpow_neg_half zero_le_one]
    simp only [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
      Real.sqrt_one]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
    congr 1
    ring
  calc
    l2BracketingIntegral P δ F = ENNReal.ofReal δ *
        ∫⁻ t in Ioc (0 : ℝ) 1,
          entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal (δ * t)) F) := by
      simpa only [mul_one, l2BracketingIntegral, bracketingIntegral, l2BracketingNumber] using
        (setLIntegral_Ioc_mul
          (fun ε ↦ entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal ε) F)) hδ 1)
    _ ≤ ENNReal.ofReal δ * ENNReal.ofReal (Real.sqrt C + 2 * Real.sqrt B) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      rw [← hi]
      exact setLIntegral_mono' measurableSet_Ioc hpt
    _ = _ := by
      rw [← ENNReal.ofReal_mul hδ.le]

/-- A shrinking triangular class has vanishing outer expected empirical
process norm when its ACTUAL polynomial L2 covers and pointwise measurable
envelope have a shrinking positive upper scale. This follows from the proved
unbounded-envelope form of van der Vaart–Wellner (2023), Theorem 2.14.16,
p. 337, and supplies the local kernel step of Cattaneo–Jansson–Nagasawa
(2020), supplement p. 18. No entropy or empirical-process conclusion is
assumed for any particular application; its deterministic covers must be proved. -/
theorem tendsto_outerLIntegral_empProcSup_of_polynomial_l2_covers
    (P : Measure Z) [IsProbabilityMeasure P] (F : ℕ → Set (Z → ℝ)) (G : ℕ → Z → ℝ)
    (hGm : ∀ n, Measurable (G n)) {δ : ℕ → ℝ}
    (hδpos : ∀ᶠ n in atTop, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hG2 : ∀ᶠ n in atTop, eLpNorm (G n) 2 P ≤ ENNReal.ofReal (δ n))
    (hF : ∀ n f, f ∈ F n → Measurable f ∧ ∀ z, |f z| ≤ G n z)
    {A : ℝ} (hA : 0 ≤ A) (v : ℕ)
    (hcover : ∀ᶠ n in atTop, ∀ t ∈ Ioc (0 : ℝ) 1, ∃ N : ℕ,
      l2BracketingNumber P (ENNReal.ofReal (δ n * t)) (F n) ≤ N ∧
        (N : ℝ) ≤ (A / t + 2) ^ v) :
    Tendsto (fun n ↦ outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
      (empProcSup P (F n))) atTop (𝓝 0) := by
  let K : ℝ := Real.sqrt (1 + 2 * v) + 2 * Real.sqrt (v * A)
  have hu : Tendsto (fun n ↦ ENNReal.ofReal (195 * K * δ n)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n ↦ 195 * K * δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 195 * K)).mul hδ0
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [hδpos, hG2, hcover, eventually_ge_atTop (1 : ℕ)] with n hd hg hc hn
  have hm := outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P (F n) (n := n) (hGm n)
    (by omega) hd hg (hF n)
  have hj := l2BracketingIntegral_le_of_scaled_polynomial_covers P (F n) hd hA v hc
  refine hm.trans ((mul_le_mul_of_nonneg_left hj zero_le).trans (le_of_eq ?_))
  have h195 : (195 : ℝ≥0∞) = ENNReal.ofReal (195 : ℝ) := by norm_num
  rw [h195, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 195)]
  congr 1
  dsimp only [K]
  ring

/-- Center-dependent square-integrable half-widths on one common measurable
repair event give genuine pointwise L2 brackets for the repaired WHOLE class.
The endpoint gap is twice the half-width. This is the deterministic net-to-
bracket argument of van der Vaart–Wellner (2023), Theorem 2.7.17, p. 246. -/
theorem l2BracketingNumber_indicator_le_of_center_widths
    {T J : Type*} (P : Measure Z) (f : T → Z → ℝ) (g W : J → Z → ℝ)
    {E : Set Z} (hE : MeasurableSet E) (S : Finset J)
    (hgm : ∀ a, Measurable (g a)) (hWm : ∀ t, Measurable (W t))
    (hf2 : ∀ t, t ∈ S → MemLp (g t) 2 P)
    (hW2 : ∀ t, t ∈ S → MemLp (W t) 2 P)
    (hW0 : ∀ t, t ∈ S → ∀ z ∈ E, 0 ≤ W t z)
    (hcover : ∀ t, ∃ a ∈ S, ∀ z ∈ E, |f t z - g a z| ≤ W a z)
    {η : ℝ≥0∞} (hsize : ∀ a, a ∈ S → 2 * eLpNorm (W a) 2 P < η) :
    l2BracketingNumber P η (range fun t ↦ E.indicator (f t)) ≤ S.card := by
  classical
  let e := S.equivFin
  let b : Fin S.card → (Z → ℝ) × (Z → ℝ) := fun i ↦
    (E.indicator (g (e.symm i) - W (e.symm i)),
      E.indicator (g (e.symm i) + W (e.symm i)))
  refine iInf₂_le_of_le S.card ⟨b, ?_, ?_⟩ le_rfl
  · intro i
    let a : J := e.symm i
    have ha : a ∈ S := (e.symm i).property
    refine ⟨⟨((hgm a).sub (hWm a)).indicator hE,
      ((hgm a).add (hWm a)).indicator hE,
      ((hf2 a ha).sub (hW2 a ha)).indicator hE.nullMeasurableSet,
      ((hf2 a ha).add (hW2 a ha)).indicator hE.nullMeasurableSet⟩, ?_, ?_⟩
    · intro z
      by_cases hz : z ∈ E
      · simp only [b, indicator_of_mem hz, Pi.sub_apply, Pi.add_apply]
        have := hW0 a ha z hz
        linarith
      · simp only [b, indicator_of_notMem hz, le_refl]
    · have heq : (b i).2 - (b i).1 = (2 : ℝ) • E.indicator (W a) := by
        funext z
        by_cases hz : z ∈ E
        · simp only [b, a, Pi.sub_apply, indicator_of_mem hz, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [b, a, Pi.sub_apply, indicator_of_notMem hz, Pi.smul_apply,
            smul_eq_mul, sub_self, mul_zero]
      change eLpNorm ((b i).2 - (b i).1) 2 P < η
      rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      have hind : eLpNorm (E.indicator (W a)) 2 P ≤ eLpNorm (W a) 2 P :=
        eLpNorm_indicator_le _ hE.nullMeasurableSet
      exact (mul_le_mul_of_nonneg_left hind zero_le).trans_lt (by simpa using hsize a ha)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨a, ha, hb⟩ := hcover t
    refine ⟨e ⟨a, ha⟩, ?_, ?_⟩ <;> intro z
    · by_cases hz : z ∈ E
      · simp only [b, Equiv.symm_apply_apply, indicator_of_mem hz, Pi.sub_apply]
        have := (abs_le.mp (hb z hz)).1
        linarith
      · simp only [b, indicator_of_notMem hz, le_refl]
    · by_cases hz : z ∈ E
      · simp only [b, Equiv.symm_apply_apply, indicator_of_mem hz, Pi.add_apply]
        have := (abs_le.mp (hb z hz)).2
        linarith
      · simp only [b, indicator_of_notMem hz, le_refl]

/-- A dyadic level comparable to a requested positive unit radius.
Both the strict upper bound and the lower comparison are retained, so strict
bracket coverage does not lose polynomial cardinality control. -/
theorem exists_dyadic_bracket_scale {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ k : ℕ, t / 16 < (1 / 2 : ℝ) ^ k ∧ (1 / 2 : ℝ) ^ k < t / 4 := by
  exact exists_pow_btwn_of_lt_mul (by nlinarith) (by positivity)
    (by linarith : t / 4 ≤ 1) (by norm_num) (by norm_num)

/-- Actual covers at all dyadic radii imply polynomial control at every strict
radius. The factor16 records the mesh comparison, not an entropy premise. -/
theorem scaled_polynomial_covers_of_dyadic
    (P : Measure Z) (F : Set (Z → ℝ)) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (v : ℕ)
    (hcover : ∀ k : ℕ, ∃ N : ℕ,
      l2BracketingNumber P (ENNReal.ofReal (δ * (1 / 2 : ℝ) ^ k)) F ≤ N ∧
        (N : ℝ) ≤ (A / (1 / 2 : ℝ) ^ k + 2) ^ v) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∃ N : ℕ,
      l2BracketingNumber P (ENNReal.ofReal (δ * t)) F ≤ N ∧
        (N : ℝ) ≤ (16 * A / t + 2) ^ v := by
  intro t ht
  obtain ⟨k, hklo, hkhi⟩ := exists_dyadic_bracket_scale ht.1 ht.2
  obtain ⟨N, hN, hc⟩ := hcover k
  refine ⟨N, ?_, hc.trans ?_⟩
  · exact (bracketingNumber_antitone_radius
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hδ.le))).trans hN
  · apply pow_le_pow_left₀ (by positivity)
    have hp : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hb : A / (1 / 2 : ℝ) ^ k ≤ 16 * A / t := by
      rw [div_le_div_iff₀ hp ht.1]
      nlinarith
    linarith

/-- ONE full-measure finite-sample event preserves every real empirical
process under a common-null class repair. No union over class members is used:
only the finitely many sample coordinates must lie in the common event. -/
theorem ae_empProc_indicator_eq_forall (P : Measure Z) [IsProbabilityMeasure P]
    {A : Set Z} (hA : ∀ᵐ z ∂P, z ∈ A) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), ∀ f : Z → ℝ,
      empProc P (A.indicator f) x = empProc P f x := by
  have hrow : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i : Fin n, x i ∈ A :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hA
  filter_upwards [hrow] with x hx
  intro f
  have hi : (∫ z, A.indicator f z ∂P) = ∫ z, f z ∂P :=
    integral_congr_ae (hA.mono fun z hz ↦ indicator_of_mem hz f)
  have hsum : (∑ i : Fin n, A.indicator f (x i)) = ∑ i : Fin n, f (x i) :=
    Finset.sum_congr rfl fun i _ ↦ indicator_of_mem (hx i) f
  rw [empProc_eq_sqrt_mul, empProc_eq_sqrt_mul, hi, hsum]

/-- Outer expected suprema of WHOLE classes are unchanged by a common-null
repair. The pointwise class may be uncountable. The equality follows from
one common sample event and AE monotonicity of measurable covers, not from
an uncountable union of individual empirical-process exceptions. -/
theorem outerLIntegral_empProcSup_indicator_image_eq
    (P : Measure Z) [IsProbabilityMeasure P] {A : Set Z}
    (hA : ∀ᵐ z ∂P, z ∈ A) (n : ℕ) (F : Set (Z → ℝ)) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
      (empProcSup P ((fun f ↦ A.indicator f) '' F)) =
        outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P F) := by
  have he : empProcSup P ((fun f ↦ A.indicator f) '' F) =ᵐ[Measure.pi fun _ : Fin n ↦ P]
      empProcSup P F := by
    filter_upwards [ae_empProc_indicator_eq_forall P hA n] with x hx
    apply le_antisymm
    · refine iSup_le fun g ↦ iSup_le fun hg ↦ ?_
      obtain ⟨f, hf, rfl⟩ := hg
      rw [hx f]
      exact le_iSup_of_le f (le_iSup_of_le hf le_rfl)
    · refine iSup_le fun f ↦ iSup_le fun hf ↦ ?_
      rw [← hx f]
      exact le_iSup_of_le (A.indicator f) (le_iSup_of_le ⟨f, hf, rfl⟩ le_rfl)
  rw [outerLIntegral_eq_lintegral_measurableCover,
    outerLIntegral_eq_lintegral_measurableCover]
  exact lintegral_congr_ae ((measurableCover_mono_ae he.le).antisymm
    (measurableCover_mono_ae he.ge))

end EmpiricalProcess
