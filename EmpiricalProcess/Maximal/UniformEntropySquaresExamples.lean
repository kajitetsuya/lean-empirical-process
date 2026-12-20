/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.UniformEntropySquares
import EmpiricalProcess.Donsker.Uniform

/-!
# Non-vacuity of Theorems 2.14.8–2.14.9 for an infinite class

van der Vaart and Wellner (2023), §2.14.1, Theorems 2.14.8 and 2.14.9 (p. 333), as formalized in
`EmpiricalProcess.Maximal.UniformEntropySquares`.

## Main results

* `discreteUniformEntropyIntegral_lt_top_of_vcSubgraph`: a VC-subgraph class with a measurable
  envelope `F ≥ 0` has a finite uniform entropy integral over measures with finitely many atoms
  (`discreteUniformEntropyIntegral`), for every upper limit. This is the analogue of
  `uniformEntropyIntegral_lt_top_of_vcSubgraph` (p. 330), uniform over all such measures.
* `measureEntropyIntegral_smul_measure`: the standardized entropy integral does not change when
  the measure is multiplied by a constant in `(0, ∞)`.
* `unitLevelClass_moment_hypotheses`, `halfUnitLevelClass_exp_hypotheses`: the infinite class
  `{x ↦ q 1{x ≥ q} : q ∈ ℚ ∩ [0, 1]}` with envelope `1` satisfies all hypotheses of
  `lintegral_empiricalSup_le_of_uniformEntropy_moment` and
  `lintegral_empiricalSup_le_of_uniformEntropy_truncation` (with `δ = 1`), and its subclass with
  `q ≤ 1/2` those of `lintegral_empiricalSup_le_of_uniformEntropy_exp` (with `δ = 1/2`), for
  every probability `P` on `ℝ`, with `Ψ(t) < ∞` for every `t`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Scaling of the measure -/

/-- The standardized packing numbers do not change when the measure is multiplied by
`c ∈ (0, ∞)`. -/
theorem lpPackingNumber_smul_measure_standardized {Q : Measure 𝒳} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) (F : 𝒳 → ℝ) (𝓕 : Set (𝒳 → ℝ)) (u : ℝ) :
    lpPackingNumber 2 (c • Q) (ENNReal.ofReal (u * (eLpNorm F 2 (c • Q)).toReal)) 𝓕 =
      lpPackingNumber 2 Q (ENNReal.ofReal (u * (eLpNorm F 2 Q).toReal)) 𝓕 := by
  set k : ℝ≥0∞ := c ^ (1 / (2 : ℝ≥0∞)).toReal with hkdef
  have hk0 : k ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hct).ne'
  have hkt : k ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hct
  have hsm : ∀ g : 𝒳 → ℝ, eLpNorm g 2 (c • Q) = k * eLpNorm g 2 Q := fun g => by
    rw [eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
  have hε : ENNReal.ofReal (u * (eLpNorm F 2 (c • Q)).toReal) =
      k * ENNReal.ofReal (u * (eLpNorm F 2 Q).toReal) := by
    rw [hsm, ENNReal.toReal_mul, mul_left_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hkt]
  unfold lpPackingNumber
  rw [hε]
  simp_rw [hsm, ENNReal.mul_lt_mul_iff_right hk0 hkt]

/-- The standardized entropy integral is invariant under multiplying the measure by
`c ∈ (0, ∞)`. -/
theorem measureEntropyIntegral_smul_measure {Q : Measure 𝒳} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) (F : 𝒳 → ℝ) (𝓕 : Set (𝒳 → ℝ)) (δ : ℝ) :
    measureEntropyIntegral 𝓕 F (c • Q) δ = measureEntropyIntegral 𝓕 F Q δ := by
  unfold measureEntropyIntegral
  refine lintegral_congr fun u => ?_
  change youngInv (psiExp 2) (lpPackingNumber 2 (c • Q)
      (ENNReal.ofReal (u * (eLpNorm F 2 (c • Q)).toReal)) 𝓕) =
    youngInv (psiExp 2) (lpPackingNumber 2 Q (ENNReal.ofReal (u * (eLpNorm F 2 Q).toReal)) 𝓕)
  rw [lpPackingNumber_smul_measure_standardized hc0 hct F]

/-! ### VC-subgraph classes -/

/-- **Finiteness of the discrete uniform entropy integral for VC-subgraph classes** (the
analogue, for `discreteUniformEntropyIntegral`, of `uniformEntropyIntegral_lt_top_of_vcSubgraph`;
van der Vaart and Wellner 2023, p. 330, through Theorem 2.6.7): for a class `𝓕` of measurable
functions whose subgraphs shatter no set of more than `V` points, with a measurable envelope
`F ≥ 0`, `J(θ, 𝓕 | F) < ∞` for every `θ`, the supremum running over all measures with finitely
many atoms. Each such measure is normalized to a probability measure, which does not change the
standardized integral (`measureEntropyIntegral_smul_measure`), and Theorem 2.6.7
(`exists_lpPackingNumber_le_of_vcSubgraph`) applies uniformly. -/
theorem discreteUniformEntropyIntegral_lt_top_of_vcSubgraph (V : ℕ) {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) (θ : ℝ) :
    discreteUniformEntropyIntegral 𝓕 F θ < ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_lpPackingNumber_le_of_vcSubgraph V one_pos (r := 2) one_le_two
  set c : ℝ := 2 * (V + 1)
  have hc : 0 ≤ c := by positivity
  set θ' : ℝ≥0 := θ.toNNReal
  refine lt_of_le_of_lt (iSup_le fun n => iSup_le fun y => iSup_le fun w => iSup_le fun hw =>
    iSup_le fun hy => ?_) (ENNReal.ofReal_lt_top (r := Real.sqrt (Real.log (1 + K) + 2 * c) * θ' +
      2 * Real.sqrt (c * 1) * Real.sqrt θ'))
  set Q₀ := (empiricalMeasure y).withDensity fun x => (w x : ℝ≥0∞) with hQ₀
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q₀, empiricalMeasure_zero]) hy
    · exact h
  -- `Q₀` is a nonzero finite measure and `‖F‖_{Q₀,2} < ∞`
  have hQ₀univ : Q₀ univ = (n : ℝ≥0∞)⁻¹ * ∑ i, (w (y i) : ℝ≥0∞) := by
    rw [hQ₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_empiricalMeasure y hw.coe_nnreal_ennreal]
  have hnt : (n : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hn.ne')
  have hQt : Q₀ univ ≠ ⊤ := by
    rw [hQ₀univ]
    exact ENNReal.mul_ne_top hnt (ENNReal.sum_ne_top.2 fun i _ => ENNReal.coe_ne_top)
  have hQ0 : Q₀ univ ≠ 0 := by
    intro h
    rw [Measure.measure_univ_eq_zero] at h
    exact hy (by rw [h, eLpNorm_measure_zero])
  have hFt : eLpNorm F 2 Q₀ ≠ ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable, hQ₀, lintegral_withDensity_eq_lintegral_mul _
        hw.coe_nnreal_ennreal (by fun_prop),
      lintegral_empiricalMeasure y (by fun_prop)]
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hnt
      (ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top ?_))
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top
  -- the normalized probability measure
  set Q := (Q₀ univ)⁻¹ • Q₀ with hQdef
  have hci0 : (Q₀ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hQt
  have hcit : (Q₀ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hQ0
  have hQprob : IsProbabilityMeasure Q := ⟨by
    rw [hQdef, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hQ0 hQt]⟩
  rw [← measureEntropyIntegral_smul_measure hci0 hcit F]
  have hyQ : eLpNorm F 2 Q ≠ 0 := by
    rw [hQdef, eLpNorm_smul_measure_of_ne_zero hci0, smul_eq_mul]
    exact mul_ne_zero (ENNReal.rpow_pos (pos_iff_ne_zero.2 hci0) hcit).ne' hy
  have hQFt : eLpNorm F 2 Q ≠ ⊤ := by
    rw [hQdef, eLpNorm_smul_measure_of_ne_zero hci0, smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hcit) hFt
  -- the bound for a probability measure, as in `uniformEntropyIntegral_lt_top_of_vcSubgraph`
  have hmem : MemLp F 2 Q := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (lt_top_iff_ne_top.2 hQFt)
  have hint : Integrable (fun x => F x ^ (2 : ℝ)) Q := by
    simpa [Real.rpow_two] using hmem.integrable_sq
  have hceq : eLpNorm F 2 Q = ENNReal.ofReal ((∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) := by
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hF0 _), one_div]
  have hI0 : 0 ≤ ∫ x, F x ^ (2 : ℝ) ∂Q :=
    integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  have hIpos : 0 < ∫ x, F x ^ (2 : ℝ) ∂Q := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hyQ
      rw [hceq, ← h, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
  have hctr : (eLpNorm F 2 Q).toReal = (∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := by
    rw [hceq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  set D : ℝ → ℝ≥0∞ := fun u => (lpPackingNumber 2 Q
    ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕 : ℝ≥0∞)
  have hanti : ∀ u v : ℝ, 0 < u → u ≤ v → D v ≤ D u := by
    intro u v _ huv
    refine ENat.toENNReal_le.2 (iSup₂_mono fun S _ => iSup_mono' fun hS => ⟨?_, le_rfl⟩)
    refine Set.Pairwise.mono' (fun f g hfg => lt_of_le_of_lt ?_ hfg) hS
    exact_mod_cast Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_right huv ENNReal.toReal_nonneg)
  have hD : ∀ u : ℝ, 0 < u → u < 1 → D u ≤ ENNReal.ofReal (K * (1 / u) ^ c) := by
    intro u hu0 hu1
    have h := hK Q 𝓕 F hF hF0 h𝓕m h𝓕F hV hint hIpos u hu0 hu1
    simp only [ENNReal.ofReal_ofNat] at h
    simp only [D, hctr]
    convert h using 4
    norm_cast
  have hJ := setLIntegral_youngInv_psiExp_two_le hanti hK0.le hc hD θ'
  refine le_trans ?_ hJ
  exact lintegral_mono_set (Ioc_subset_Ioc_right (Real.le_coe_toNNReal θ))

/-- `Ψ(t) < ∞` for every `t` for a VC-subgraph class with a measurable envelope `F ≥ 0`. -/
theorem discreteEntropyMajorant_ne_top_of_vcSubgraph (V : ℕ) {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) (t : ℝ) :
    discreteEntropyMajorant 𝓕 F t ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top
    (discreteUniformEntropyIntegral_lt_top_of_vcSubgraph V hF hF0 h𝓕m h𝓕F hV _).ne⟩

/-! ### The class `{x ↦ q 1{x ≥ q}}` -/

/-- **Non-vacuity of Theorem 2.14.8 and of the truncation form of Theorem 2.14.9** for an
infinite class: for every probability `P` on `ℝ` and `p > 1`, the countable class
`unitLevelClass = {x ↦ q 1{x ≥ q} : q ∈ ℚ ∩ [0, 1]}` with envelope `F = 1` satisfies all
hypotheses of `lintegral_empiricalSup_le_of_uniformEntropy_moment` and
`lintegral_empiricalSup_le_of_uniformEntropy_truncation` with `δ = 1`, and `Ψ(t) < ∞` for every
`t`, so both right sides are finite. -/
theorem unitLevelClass_moment_hypotheses (P : Measure ℝ) [IsProbabilityMeasure P] (p : ℝ) :
    unitLevelClass.Countable ∧ (∀ f ∈ unitLevelClass, Measurable f) ∧
      (∀ f ∈ unitLevelClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z) ∧
      MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal ((4 * p - 2) / (p - 1))) P ∧
      MemLp (fun _ : ℝ => (1 : ℝ)) 4 P ∧ eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 P ≠ 0 ∧
      (∀ f ∈ unitLevelClass,
        eLpNorm f 2 P ≤ ENNReal.ofReal 1 * eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 P) ∧
      ∀ t, discreteEntropyMajorant unitLevelClass (fun _ => 1) t ≠ ⊤ := by
  have hP : P ≠ 0 := IsProbabilityMeasure.ne_zero P
  refine ⟨unitLevelClass_countable, fun f hf => measurable_of_mem_unitLevelClass hf,
    fun f hf z => abs_le_one_of_mem_unitLevelClass hf z, memLp_const _, memLp_const _, ?_, ?_,
    discreteEntropyMajorant_ne_top_of_vcSubgraph 2 measurable_const (fun _ => zero_le_one)
      (fun f hf => measurable_of_mem_unitLevelClass hf)
      (fun f hf z => abs_le_one_of_mem_unitLevelClass hf z)
      card_le_two_of_shatters_unitLevelClass⟩
  · rw [eLpNorm_const _ two_ne_zero hP]; simp
  · intro f hf
    rw [ENNReal.ofReal_one, one_mul]
    exact eLpNorm_mono_real (measurable_of_mem_unitLevelClass hf).aestronglyMeasurable
      fun z => by rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_unitLevelClass hf z

/-- The subclass of `unitLevelClass` of functions bounded by `1/2` (the levels `q ≤ 1/2`). -/
noncomputable def halfUnitLevelClass : Set (ℝ → ℝ) :=
  unitLevelClass ∩ {f | ∀ z, |f z| ≤ 1 / 2}

/-- **Non-vacuity of Theorem 2.14.9 under exponential moments** for an infinite class: for every
probability `P` on `ℝ` and `β > 0`, the countable class `halfUnitLevelClass`
(`{x ↦ q 1{x ≥ q} : q ∈ ℚ ∩ [0, 1/2]}`) with envelope `F = 1` satisfies all hypotheses of
`lintegral_empiricalSup_le_of_uniformEntropy_exp` with `δ = 1/2`, and `Ψ(t) < ∞` for every `t`,
so the right side is finite. -/
theorem halfUnitLevelClass_exp_hypotheses (P : Measure ℝ) [IsProbabilityMeasure P] (β : ℝ) :
    halfUnitLevelClass.Countable ∧ (∀ f ∈ halfUnitLevelClass, Measurable f) ∧
      (∀ f ∈ halfUnitLevelClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z) ∧
      ∫⁻ x, ENNReal.ofReal (Real.exp (|(fun _ : ℝ => (1 : ℝ)) x| ^ β)) ∂P ≠ ⊤ ∧
      eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 P ≠ 0 ∧
      (∀ f ∈ halfUnitLevelClass,
        eLpNorm f 2 P ≤ ENNReal.ofReal (1 / 2) * eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 P) ∧
      ∀ t, discreteEntropyMajorant halfUnitLevelClass (fun _ => 1) t ≠ ⊤ := by
  have hP : P ≠ 0 := IsProbabilityMeasure.ne_zero P
  have hsub : halfUnitLevelClass ⊆ unitLevelClass := inter_subset_left
  refine ⟨unitLevelClass_countable.mono hsub,
    fun f hf => measurable_of_mem_unitLevelClass (hsub hf),
    fun f hf z => abs_le_one_of_mem_unitLevelClass (hsub hf) z, by simp, ?_, ?_,
    discreteEntropyMajorant_ne_top_of_vcSubgraph 2 measurable_const (fun _ => zero_le_one)
      (fun f hf => measurable_of_mem_unitLevelClass (hsub hf))
      (fun f hf z => abs_le_one_of_mem_unitLevelClass (hsub hf) z)
      (fun s hs => card_le_two_of_shatters_unitLevelClass s
        (hs.mono_left (image_mono hsub)))⟩
  · rw [eLpNorm_const _ two_ne_zero hP]; simp
  · intro f hf
    rw [eLpNorm_const _ two_ne_zero hP]
    refine (eLpNorm_le_of_ae_bound (C := 1 / 2)
      (measurable_of_mem_unitLevelClass (hsub hf)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hf.2 z)).trans (le_of_eq ?_)
    simp

end EmpiricalProcess
