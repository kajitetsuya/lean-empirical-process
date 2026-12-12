/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalCopulaAtom
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Smooth test functions for the half-period rotation copula

The law is concentrated on the segments `(v,v+1/2)` and `(v+1/2,v)`, `0≤v<1/2`.
Both coordinate marginals are uniform on `[0,1]`. The countable test class oscillates
transversely to these segments, with amplitudes tending to zero and uniformly bounded
first derivatives. These definitions use the strict source assumptions of Corollary
3.13.21 of van der Vaart and Wellner (2023), p. 583.
-/

namespace EmpiricalProcess.RandomEmpirical

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-- First segment of the half-period rotation copula. -/
noncomputable def copulaRotationLower (v : ℝ) : Fin 2 → ℝ := ![v, v + 1 / 2]

/-- Second segment of the half-period rotation copula. -/
noncomputable def copulaRotationUpper (v : ℝ) : Fin 2 → ℝ := ![v + 1 / 2, v]

private theorem continuous_rotationLower : Continuous copulaRotationLower := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_id
  · exact continuous_id.add_const _

private theorem continuous_rotationUpper : Continuous copulaRotationUpper := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_id.add_const _
  · exact continuous_id

/-- Uniform-marginal probability law on the two rotation segments. -/
noncomputable def copulaRotationLaw : Measure (Fin 2 → ℝ) :=
  (volume.restrict (Ico (0 : ℝ) (1 / 2))).map copulaRotationLower +
    (volume.restrict (Ico (0 : ℝ) (1 / 2))).map copulaRotationUpper

instance isProbabilityMeasure_copulaRotationLaw : IsProbabilityMeasure copulaRotationLaw := by
  refine ⟨?_⟩
  calc
    copulaRotationLaw univ = ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) := by
      simp [copulaRotationLaw, Measure.add_apply,
        Measure.map_apply continuous_rotationLower.measurable,
        Measure.map_apply continuous_rotationUpper.measurable, Real.volume_Ico]
    _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private theorem map_half_interval_add :
    (volume.restrict (Ico (0 : ℝ) (1 / 2))).map (fun v => v + 1 / 2) =
      volume.restrict (Ico (1 / 2 : ℝ) 1) := by
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) (1 / 2)).restrict_preimage
    (s := Ico (1 / 2 : ℝ) 1) measurableSet_Ico
  have he : (fun v : ℝ => v + 1 / 2) ⁻¹' Ico (1 / 2 : ℝ) 1 = Ico (0 : ℝ) (1 / 2) := by
    ext v
    simp only [mem_preimage, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simpa only [he] using hmp.map_eq

private theorem add_half_intervals :
    volume.restrict (Ico (0 : ℝ) (1 / 2)) + volume.restrict (Ico (1 / 2 : ℝ) 1) =
      volume.restrict (Ico (0 : ℝ) 1) := by
  have hd : Disjoint (Ico (0 : ℝ) (1 / 2)) (Ico (1 / 2 : ℝ) 1) := by
    rw [disjoint_left]
    intro x hx hx'
    exact not_le_of_gt hx.2 hx'.1
  rw [← Measure.restrict_union hd measurableSet_Ico,
    Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]

/-- Both coordinate distributions are the uniform law on the unit interval. -/
theorem copulaRotationLaw_map_coord (j : Fin 2) :
    copulaRotationLaw.map (fun x => x j) = volume.restrict (Ico (0 : ℝ) 1) := by
  rw [copulaRotationLaw, Measure.map_add _ _ (measurable_pi_apply j),
    Measure.map_map (measurable_pi_apply j) continuous_rotationLower.measurable,
    Measure.map_map (measurable_pi_apply j) continuous_rotationUpper.measurable]
  fin_cases j
  · change (volume.restrict (Ico (0 : ℝ) (1 / 2))).map id +
      (volume.restrict (Ico (0 : ℝ) (1 / 2))).map (fun v => v + 1 / 2) = _
    rw [Measure.map_id, map_half_interval_add, add_half_intervals]
  · change (volume.restrict (Ico (0 : ℝ) (1 / 2))).map (fun v => v + 1 / 2) +
      (volume.restrict (Ico (0 : ℝ) (1 / 2))).map id = _
    rw [Measure.map_id, map_half_interval_add, add_comm, add_half_intervals]

/-- In particular every coordinate marginal is atomless. -/
theorem copulaRotationLaw_coord_eq_zero (j : Fin 2) (t : ℝ) :
    copulaRotationLaw {x | x j = t} = 0 := by
  have h := congrArg (fun Q : Measure ℝ => Q {t}) (copulaRotationLaw_map_coord j)
  rw [Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton _)] at h
  have he : (fun x : Fin 2 → ℝ => x j) ⁻¹' {t} = {x | x j = t} := by
    ext x
    simp
  rw [he] at h
  simpa using h

/-- Oscillation frequency used by the transverse smooth class. -/
noncomputable def copulaRotationFrequency (k : ℕ) : ℝ := 4 * Real.pi * (k + 1)

private theorem rotationFrequency_pos (k : ℕ) : 0 < copulaRotationFrequency k := by
  unfold copulaRotationFrequency
  positivity

/-- The transverse coordinate `u₂-u₁`, as a continuous linear functional. -/
noncomputable def copulaRotationDiff : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0

/-- Smooth functions with amplitude `1/(8π(k+1))`. -/
noncomputable def copulaRotationSin (k : ℕ) (u : Fin 2 → ℝ) : ℝ :=
  Real.sin (copulaRotationFrequency k * copulaRotationDiff u) / (2 * copulaRotationFrequency k)

/-- Derivative of the transverse sine class. -/
noncomputable def copulaRotationSinFDeriv (k : ℕ) (u : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (Real.cos (copulaRotationFrequency k * copulaRotationDiff u) / 2) • copulaRotationDiff

theorem hasFDerivAt_copulaRotationSin (k : ℕ) (u : Fin 2 → ℝ) :
    HasFDerivAt (copulaRotationSin k) (copulaRotationSinFDeriv k u) u := by
  have hr := rotationFrequency_pos k
  have hg : HasDerivAt
      (fun x : ℝ => Real.sin (copulaRotationFrequency k * x) / (2 * copulaRotationFrequency k))
      (Real.cos (copulaRotationFrequency k * copulaRotationDiff u) / 2) (copulaRotationDiff u) := by
    have h := (((hasDerivAt_id (copulaRotationDiff u)).const_mul
      (copulaRotationFrequency k)).sin).div_const (2 * copulaRotationFrequency k)
    refine h.congr_deriv ?_
    simp only [id, mul_one]
    field_simp [hr.ne']
  exact hg.comp_hasFDerivAt u copulaRotationDiff.hasFDerivAt

theorem continuous_copulaRotationSinFDeriv (k : ℕ) : Continuous (copulaRotationSinFDeriv k) := by
  unfold copulaRotationSinFDeriv
  exact ((Real.continuous_cos.comp (continuous_const.mul copulaRotationDiff.continuous)).div_const
    2).smul continuous_const

private theorem norm_rotationDiff_le : ‖copulaRotationDiff‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  change ‖u 1 - u 0‖ ≤ 2 * ‖u‖
  rw [Real.norm_eq_abs]
  have h1 := norm_le_pi_norm u 1
  have h0 := norm_le_pi_norm u 0
  rw [Real.norm_eq_abs] at h1 h0
  linarith [abs_sub (u 1) (u 0)]

theorem norm_copulaRotationSinFDeriv_le (k : ℕ) (u : Fin 2 → ℝ) :
    ‖copulaRotationSinFDeriv k u‖ ≤ 1 := by
  rw [copulaRotationSinFDeriv, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcos := Real.abs_cos_le_one (copulaRotationFrequency k * copulaRotationDiff u)
  have hn := norm_rotationDiff_le
  nlinarith [norm_nonneg copulaRotationDiff, abs_nonneg
    (Real.cos (copulaRotationFrequency k * copulaRotationDiff u))]

theorem abs_copulaRotationSin_le (k : ℕ) (u : Fin 2 → ℝ) :
    |copulaRotationSin k u| ≤ 1 / (k + 1) := by
  have hr := rotationFrequency_pos k
  rw [copulaRotationSin, abs_div, abs_of_pos (by positivity : 0 < 2 * copulaRotationFrequency k)]
  calc |Real.sin (copulaRotationFrequency k * copulaRotationDiff u)| /
        (2 * copulaRotationFrequency k) ≤ 1 / (2 * copulaRotationFrequency k) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k + 1)
      unfold copulaRotationFrequency
      nlinarith [Real.two_le_pi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem uniformEntropyIntegral_copulaRotationSin_ne_top :
    uniformEntropyIntegral (range copulaRotationSin) (fun _ => 1) 1 ≠ ⊤ := by
  have hm : ∀ k, Measurable (copulaRotationSin k) := fun k =>
    ((Real.continuous_sin.comp (continuous_const.mul copulaRotationDiff.continuous)).div_const
      (2 * copulaRotationFrequency k)).measurable
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (uniformEntropyIntegral_range_le_of_abs_le hm abs_copulaRotationSin_le 1)

private theorem uniform_unit_Iic {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Ico (0 : ℝ) 1)) (Iic t) = ENNReal.ofReal t := by
  rw [Measure.restrict_apply measurableSet_Iic]
  by_cases he : t = 1
  · subst t
    have hs : Iic (1 : ℝ) ∩ Ico 0 1 = Ico 0 1 :=
      inter_eq_right.2 fun x hx => hx.2.le
    rw [hs, Real.volume_Ico]
    norm_num
  · have ht1 : t < 1 := lt_of_le_of_ne ht.2 he
    have hs : Iic t ∩ Ico (0 : ℝ) 1 = Icc 0 t := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨hxt, hx0, _⟩
        exact ⟨hx0, hxt⟩
      · rintro ⟨hx0, hxt⟩
        exact ⟨hxt, hx0, hxt.trans_lt ht1⟩
    rw [hs, Real.volume_Icc]
    simp

/-- The marginal distribution transform is the identity on the unit square. -/
theorem margCdf_copulaRotationLaw {x : Fin 2 → ℝ} (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) :
    margCdf copulaRotationLaw x = x := by
  funext j
  have hm : copulaRotationLaw {y | y j ≤ x j} =
      (volume.restrict (Ico (0 : ℝ) 1)) (Iic (x j)) := by
    rw [← copulaRotationLaw_map_coord j,
      Measure.map_apply (measurable_pi_apply j) measurableSet_Iic]
    rfl
  change (copulaRotationLaw {y | y j ≤ x j}).toReal = x j
  rw [hm, uniform_unit_Iic (hx j), ENNReal.toReal_ofReal (hx j).1]

/-- The two half-open line segments supporting the rotation copula. -/
def copulaRotationSupport : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Ico (0 : ℝ) (1 / 2) ∧ x 1 = x 0 + 1 / 2} ∪
    {x | x 1 ∈ Ico (0 : ℝ) (1 / 2) ∧ x 0 = x 1 + 1 / 2}

theorem measurableSet_copulaRotationSupport : MeasurableSet copulaRotationSupport := by
  have h0 : Measurable (fun x : Fin 2 → ℝ => x 0) := measurable_pi_apply 0
  have h1 : Measurable (fun x : Fin 2 → ℝ => x 1) := measurable_pi_apply 1
  exact ((measurableSet_Ico.preimage h0).inter (measurableSet_eq_fun h1 (h0.add_const _))).union
    ((measurableSet_Ico.preimage h1).inter (measurableSet_eq_fun h0 (h1.add_const _)))

private theorem lower_mem_support {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    copulaRotationLower v ∈ copulaRotationSupport := by
  left
  simpa [copulaRotationLower] using And.intro hv (show v + (1 / 2 : ℝ) = v + 1 / 2 from rfl)

private theorem upper_mem_support {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    copulaRotationUpper v ∈ copulaRotationSupport := by
  right
  simpa [copulaRotationUpper] using And.intro hv (show v + (1 / 2 : ℝ) = v + 1 / 2 from rfl)

private theorem map_half_compl_support (f : ℝ → Fin 2 → ℝ) (hm : Measurable f)
    (hf : ∀ v ∈ Ico (0 : ℝ) (1 / 2), f v ∈ copulaRotationSupport) :
    ((volume.restrict (Ico (0 : ℝ) (1 / 2))).map f) copulaRotationSupportᶜ = 0 := by
  rw [Measure.map_apply hm measurableSet_copulaRotationSupport.compl,
    Measure.restrict_apply (measurableSet_copulaRotationSupport.compl.preimage hm)]
  have he : f ⁻¹' copulaRotationSupportᶜ ∩ Ico (0 : ℝ) (1 / 2) = ∅ := by
    ext v
    constructor
    · intro hv
      exact hv.1 (hf v hv.2)
    · intro hv
      exact False.elim hv
  rw [he, measure_empty]

theorem copulaRotationLaw_compl_support : copulaRotationLaw copulaRotationSupportᶜ = 0 := by
  rw [copulaRotationLaw, Measure.add_apply,
    map_half_compl_support _ continuous_rotationLower.measurable (fun _ => lower_mem_support),
    map_half_compl_support _ continuous_rotationUpper.measurable (fun _ => upper_mem_support)]
  simp

private theorem support_coord_mem {x : Fin 2 → ℝ} (hx : x ∈ copulaRotationSupport) (j : Fin 2) :
    x j ∈ Ico (0 : ℝ) 1 := by
  rcases hx with ⟨hv, he⟩ | ⟨hv, he⟩
  · fin_cases j
    · change x 0 ∈ Ico (0 : ℝ) 1
      exact ⟨hv.1, by linarith [hv.2]⟩
    · change x 1 ∈ Ico (0 : ℝ) 1
      rw [he]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · fin_cases j
    · change x 0 ∈ Ico (0 : ℝ) 1
      rw [he]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · change x 1 ∈ Ico (0 : ℝ) 1
      exact ⟨hv.1, by linarith [hv.2]⟩

private theorem rotationSin_of_half_gap (k : ℕ) {x : Fin 2 → ℝ}
    (hx : x 1 - x 0 = 1 / 2 ∨ x 1 - x 0 = -(1 / 2 : ℝ)) : copulaRotationSin k x = 0 := by
  have hdiff : copulaRotationDiff x = x 1 - x 0 := rfl
  have hp : Real.sin (copulaRotationFrequency k * (1 / 2)) = 0 := by
    rw [show copulaRotationFrequency k * (1 / 2) =
      ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by unfold copulaRotationFrequency; push_cast; ring]
    exact Real.sin_nat_mul_pi _
  rcases hx with hx | hx
  · rw [copulaRotationSin, hdiff, hx, hp]
    simp
  · rw [copulaRotationSin, hdiff, hx, mul_neg, Real.sin_neg, hp]
    simp

/-- The population centering is zero in every coordinate of the test class. -/
theorem integral_copulaRotationSin_margCdf (k : ℕ) :
    ∫ x, copulaRotationSin k (margCdf copulaRotationLaw x) ∂copulaRotationLaw = 0 := by
  have hAE : ∀ᵐ x ∂copulaRotationLaw, x ∈ copulaRotationSupport :=
    ae_iff.2 copulaRotationLaw_compl_support
  have hz : (fun x => copulaRotationSin k (margCdf copulaRotationLaw x)) =ᵐ[copulaRotationLaw]
      fun _ => 0 := hAE.mono fun x hx => by
    change copulaRotationSin k (margCdf copulaRotationLaw x) = 0
    rw [margCdf_copulaRotationLaw (fun j => ⟨(support_coord_mem hx j).1,
      (support_coord_mem hx j).2.le⟩)]
    apply rotationSin_of_half_gap
    rcases hx with ⟨_, he⟩ | ⟨_, he⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [integral_congr_ae hz]
  simp

/-- The lower-branch fraction in a sample from the two rotation segments. -/
noncomputable def copulaRotationFrac {n : ℕ} (y : Fin n → Fin 2 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, if y i 0 < (1 / 2 : ℝ) then 1 else 0

private theorem point_rank_gap {x y : Fin 2 → ℝ}
    (hx : x ∈ copulaRotationSupport) (hy : y ∈ copulaRotationSupport) :
    (Iic (x 1)).indicator (1 : ℝ → ℝ) (y 1) -
      (Iic (x 0)).indicator (1 : ℝ → ℝ) (y 0) =
      if x 0 < (1 / 2 : ℝ) then 1 - (if y 0 < (1 / 2 : ℝ) then 1 else 0)
      else -(if y 0 < (1 / 2 : ℝ) then 1 else 0) := by
  rcases hx with ⟨hxv, hxe⟩ | ⟨hxv, hxe⟩
  · have hxb : x 0 < (1 / 2 : ℝ) := hxv.2
    rcases hy with ⟨hyv, hye⟩ | ⟨hyv, hye⟩
    · have hyb : y 0 < (1 / 2 : ℝ) := hyv.2
      have hi : y 1 ≤ x 1 ↔ y 0 ≤ x 0 := by
        rw [hye, hxe]
        constructor <;> intro h <;> linarith
      simp only [indicator_apply, mem_Iic, Pi.one_apply, hi, hxb, hyb, ite_true, sub_self]
    · have hyb : ¬ y 0 < (1 / 2 : ℝ) := by linarith [hyv.1]
      have h0 : ¬ y 0 ≤ x 0 := by linarith [hyv.1, hxv.2]
      have h1 : y 1 ≤ x 1 := by linarith [hyv.2, hxv.1]
      simp only [indicator_apply, mem_Iic, Pi.one_apply, hxb, hyb, h0, h1, ite_true, ite_false]
  · have hxb : ¬ x 0 < (1 / 2 : ℝ) := by linarith [hxv.1]
    rcases hy with ⟨hyv, hye⟩ | ⟨hyv, hye⟩
    · have hyb : y 0 < (1 / 2 : ℝ) := hyv.2
      have h0 : y 0 ≤ x 0 := by linarith [hyv.2, hxv.1]
      have h1 : ¬ y 1 ≤ x 1 := by linarith [hyv.1, hxv.2]
      simp only [indicator_apply, mem_Iic, Pi.one_apply, hxb, hyb, h0, h1, ite_true, ite_false]
      norm_num
    · have hyb : ¬ y 0 < (1 / 2 : ℝ) := by linarith [hyv.1]
      have hi : y 1 ≤ x 1 ↔ y 0 ≤ x 0 := by
        rw [hye, hxe]
        constructor <;> intro h <;> linarith
      simp only [indicator_apply, mem_Iic, Pi.one_apply, hi, hxb, hyb,
        ite_false, sub_self, neg_zero]

/-- Exact pseudo-rank displacement on the two rotation segments. Sample ties are allowed. -/
theorem margEmpCdf_copulaRotation_gap {n : ℕ} (hn : 0 < n) {y : Fin n → Fin 2 → ℝ}
    (hy : ∀ i, y i ∈ copulaRotationSupport) (i : Fin n) :
    margEmpCdf y (y i) 1 - margEmpCdf y (y i) 0 =
      if y i 0 < (1 / 2 : ℝ) then 1 - copulaRotationFrac y else -copulaRotationFrac y := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (n : ℝ)⁻¹ * ∑ j, (Iic (y i 1)).indicator (1 : ℝ → ℝ) (y j 1) -
    (n : ℝ)⁻¹ * ∑ j, (Iic (y i 0)).indicator (1 : ℝ → ℝ) (y j 0) = _
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [point_rank_gap (hy i) (hy _)]
  by_cases hb : y i 0 < (1 / 2 : ℝ)
  · simp only [hb, ite_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_sub, inv_mul_cancel₀ hnR]
    rfl
  · simp only [hb, ite_false, Finset.sum_neg_distrib, copulaRotationFrac]
    ring

private theorem rotationSin_pseudo_eq {n : ℕ} (hn : 0 < n) {y : Fin n → Fin 2 → ℝ}
    (hy : ∀ i, y i ∈ copulaRotationSupport) (i : Fin n) (k : ℕ) :
    copulaRotationSin k (margEmpCdf y (y i)) =
      -Real.sin (copulaRotationFrequency k * copulaRotationFrac y) /
        (2 * copulaRotationFrequency k) := by
  have hdiff : copulaRotationDiff (margEmpCdf y (y i)) =
      margEmpCdf y (y i) 1 - margEmpCdf y (y i) 0 := rfl
  rw [copulaRotationSin, hdiff, margEmpCdf_copulaRotation_gap hn hy]
  by_cases hb : y i 0 < (1 / 2 : ℝ)
  · rw [ite_eq_left hb]
    have he : copulaRotationFrequency k * (1 - copulaRotationFrac y) =
        ((2 * (k + 1) : ℕ) : ℝ) * (2 * Real.pi) -
          copulaRotationFrequency k * copulaRotationFrac y := by
      unfold copulaRotationFrequency
      push_cast
      ring
    rw [he, Real.sin_nat_mul_two_pi_sub]
  · rw [ite_eq_right hb, mul_neg, Real.sin_neg]

/-- The smooth empirical-copula statistic reduces exactly to a binomial-fraction sine. -/
theorem copulaRotation_statistic_eq {n : ℕ} (hn : 0 < n) {y : Fin n → Fin 2 → ℝ}
    (hy : ∀ i, y i ∈ copulaRotationSupport) (k : ℕ) :
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, copulaRotationSin k (margEmpCdf y (y i)) -
      ∫ x, copulaRotationSin k (margCdf copulaRotationLaw x) ∂copulaRotationLaw) =
      -Real.sqrt n * Real.sin (copulaRotationFrequency k * copulaRotationFrac y) /
        (2 * copulaRotationFrequency k) := by
  rw [integral_copulaRotationSin_margCdf]
  simp_rw [rotationSin_pseudo_eq hn hy]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Lower/upper branch encoded as the two-point law used by the scalar central limit theorem. -/
noncomputable def copulaRotationAtom (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  if x 0 < (1 / 2 : ℝ) then 0 else 1

theorem measurable_copulaRotationAtom : Measurable copulaRotationAtom :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
    measurable_const measurable_const

theorem copulaRotationFrac_eq_atomFrac {n : ℕ} (y : Fin n → Fin 2 → ℝ) :
    copulaRotationFrac y = copulaAtomFrac (fun i => copulaRotationAtom (y i)) := by
  unfold copulaRotationFrac copulaAtomFrac
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : y i 0 < (1 / 2 : ℝ) <;>
    simp only [copulaRotationAtom, hi, ite_true, ite_false] <;> norm_num

/-- The branch indicator is exactly a fair two-point random variable. -/
theorem copulaRotationLaw_map_atom : copulaRotationLaw.map copulaRotationAtom = copulaAtomLaw := by
  let H := volume.restrict (Ico (0 : ℝ) (1 / 2))
  rw [copulaRotationLaw, Measure.map_add _ _ measurable_copulaRotationAtom,
    Measure.map_map measurable_copulaRotationAtom continuous_rotationLower.measurable,
    Measure.map_map measurable_copulaRotationAtom continuous_rotationUpper.measurable]
  have hL : (copulaRotationAtom ∘ copulaRotationLower) =ᵐ[H] fun _ => 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    change (if v < (1 / 2 : ℝ) then (0 : Fin 1 → ℝ) else 1) = 0
    rw [ite_eq_left hv.2]
  have hU : (copulaRotationAtom ∘ copulaRotationUpper) =ᵐ[H] fun _ => 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    have hb : ¬ v + (1 / 2 : ℝ) < 1 / 2 := by linarith [hv.1]
    change (if v + (1 / 2 : ℝ) < 1 / 2 then (0 : Fin 1 → ℝ) else 1) = 1
    rw [ite_eq_right hb]
  rw [Measure.map_congr hL, Measure.map_congr hU, Measure.map_const, Measure.map_const]
  have hH : H univ = ENNReal.ofReal (1 / 2 : ℝ) := by simp [H, Real.volume_Ico]
  rw [hH, copulaAtomLaw, smul_add]
  norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem abs_rotation_statistic_le {n : ℕ} (y : Fin n → Fin 2 → ℝ) (k : ℕ) :
    |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, copulaRotationSin k (margEmpCdf y (y i)) -
      ∫ x, copulaRotationSin k (margCdf copulaRotationLaw x) ∂copulaRotationLaw)| ≤
        Real.sqrt n / (k + 1) := by
  rw [integral_copulaRotationSin_margCdf, sub_zero, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb : |(n : ℝ)⁻¹ * ∑ i, copulaRotationSin k (margEmpCdf y (y i))| ≤ 1 / (k + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using (show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_mul, abs_inv, Nat.abs_cast]
    calc (n : ℝ)⁻¹ * |∑ i, copulaRotationSin k (margEmpCdf y (y i))|
        ≤ (n : ℝ)⁻¹ * ∑ i, |copulaRotationSin k (margEmpCdf y (y i))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, 1 / (k + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => abs_copulaRotationSin_le k _)
            (by positivity)
      _ = 1 / (k + 1 : ℝ) := by simp [hnR.ne']
  have hm := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg n)
  simpa [div_eq_mul_inv] using hm

/-- The rotation-copula process as a bounded sequence indexed by the test functions. -/
noncomputable def copulaRotationProc {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ)
    (n : ℕ) (ω : Ω) : LInf ℕ :=
  ⟨fun k => Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, copulaRotationSin k (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ x, copulaRotationSin k (margCdf copulaRotationLaw x) ∂copulaRotationLaw),
    memℓp_infty_iff.2 ⟨Real.sqrt n, by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs]
      exact (abs_rotation_statistic_le _ k).trans
        (div_le_self (Real.sqrt_nonneg _)
          (by
            have hk := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
            linarith))⟩⟩

theorem copulaRotationProc_apply {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ)
    (n : ℕ) (ω : Ω) (k : ℕ) :
    copulaRotationProc X n ω k = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, copulaRotationSin k (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ x, copulaRotationSin k (margCdf copulaRotationLaw x) ∂copulaRotationLaw) := rfl

theorem copulaRotationProc_decay {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ)
    (n : ℕ) (ω : Ω) (k : ℕ) : |copulaRotationProc X n ω k| ≤ Real.sqrt n / (k + 1) :=
  abs_rotation_statistic_le _ k

/-- The entire countable class meets the corollary's smoothness, derivative and
uniform-entropy assumptions, with a global derivative bound of one. -/
theorem copulaRotationSin_hypotheses :
    (range copulaRotationSin).Countable ∧
    (∀ k u, HasFDerivAt (copulaRotationSin k) (copulaRotationSinFDeriv k u) u) ∧
    (∀ k, Continuous (copulaRotationSinFDeriv k)) ∧
    (∀ k u, ‖copulaRotationSinFDeriv k u‖ ≤ 1) ∧
    (∀ k u, |copulaRotationSin k u| ≤ 1) ∧
    uniformEntropyIntegral (range copulaRotationSin) (fun _ => 1) 1 ≠ ⊤ := by
  refine ⟨countable_range _, hasFDerivAt_copulaRotationSin, continuous_copulaRotationSinFDeriv,
    norm_copulaRotationSinFDeriv_le, ?_, uniformEntropyIntegral_copulaRotationSin_ne_top⟩
  intro k u
  exact (abs_copulaRotationSin_le k u).trans
    ((div_le_one (by positivity : (0 : ℝ) < k + 1)).2
      (by
        have hk := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        linarith))

/-- The same empirical-copula process indexed by the actual image class of smooth
test functions. This fixes the estimator for the set-indexed corollary. -/
noncomputable def copulaRotationClassProc {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ)
    (n : ℕ) (ω : Ω) : LInf (range copulaRotationSin) :=
  ⟨fun f => Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, f.1 (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ x, f.1 (margCdf copulaRotationLaw x) ∂copulaRotationLaw),
    memℓp_infty_iff.2 ⟨Real.sqrt n, by
      rintro _ ⟨f, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs]
      obtain ⟨k, hk⟩ := f.2
      rw [← hk]
      exact (copulaRotationProc_decay X n ω k).trans
        (div_le_self (Real.sqrt_nonneg _) (by
          have hk0 := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
          linarith))⟩⟩

theorem copulaRotationClassProc_apply {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ)
    (n : ℕ) (ω : Ω) (f : range copulaRotationSin) :
    copulaRotationClassProc X n ω f = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, f.1 (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ x, f.1 (margCdf copulaRotationLaw x) ∂copulaRotationLaw) := rfl

/-- With uniform marginals, the distribution transform preserves the rotation law.
Thus this law is its own true copula distribution. -/
theorem copulaRotationLaw_map_margCdf :
    copulaRotationLaw.map (margCdf copulaRotationLaw) = copulaRotationLaw := by
  have hAE : ∀ᵐ x ∂copulaRotationLaw, x ∈ copulaRotationSupport :=
    ae_iff.2 copulaRotationLaw_compl_support
  have he : margCdf copulaRotationLaw =ᵐ[copulaRotationLaw] id := hAE.mono fun x hx =>
    margCdf_copulaRotationLaw (fun j => ⟨(support_coord_mem hx j).1, (support_coord_mem hx j).2.le⟩)
  rw [Measure.map_congr he, Measure.map_id]

end EmpiricalProcess.RandomEmpirical
