/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# A continuous joint density with mass escaping along an orthant face

This density is an ingredient for the affine difference-space interpretation of
van der Vaart and Wellner (2023), Lemma 3.13.17, p. 577. The reference measure is
explicitly the product of the two real Lebesgue measures. Continuity of a joint density
does not by itself provide locally uniform domination of its integrals along an
unbounded orthant face. No conclusion about the lemma under a bounded raw-baseline
interpretation, and no unconditional source-error attribution, is made here.
-/

namespace EmpiricalProcess.JointDensityCounterexample

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The explicit two-coordinate reference measure, with the product Borel structure. -/
noncomputable def jointLebesgue : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume : Measure ℝ)

/-- The horizontal width of the component with zero-based index `j`. -/
noncomputable def width (j : ℕ) : ℝ := ((16 : ℝ) ^ (j + 1))⁻¹

/-- The mass of the component with zero-based index `j`. -/
noncomputable def mass (j : ℕ) : ℝ := ((2 : ℝ) ^ (j + 1))⁻¹

theorem width_pos (j : ℕ) : 0 < width j := by
  unfold width
  positivity

theorem mass_pos (j : ℕ) : 0 < mass j := by
  unfold mass
  positivity

private def unitBump (x : ℝ) : ℝ := 6 * max x 0 * max (1 - x) 0

private theorem continuous_unitBump : Continuous unitBump := by
  unfold unitBump
  fun_prop

private theorem unitBump_nonneg (x : ℝ) : 0 ≤ unitBump x := by
  unfold unitBump
  positivity

private theorem unitBump_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    unitBump x = 0 := by
  simp [unitBump, max_eq_right hx]

private theorem unitBump_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    unitBump x = 0 := by
  have h : 1 - x ≤ 0 := by linarith
  simp [unitBump, max_eq_right h]

private theorem unitBump_eq_indicator :
    unitBump = (Icc (0 : ℝ) 1).indicator (fun x ↦ 6 * x - 6 * x ^ 2) := by
  funext x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hx]
    rw [unitBump, max_eq_left hx.1, max_eq_left (sub_nonneg.2 hx.2)]
    ring
  · rw [indicator_of_notMem hx]
    by_cases h0 : x ≤ 0
    · exact unitBump_eq_zero_of_nonpos h0
    · apply unitBump_eq_zero_of_one_le
      by_contra h1
      exact hx ⟨(not_le.1 h0).le, (not_le.1 h1).le⟩

private theorem integrable_unitBump : Integrable unitBump := by
  rw [unitBump_eq_indicator]
  exact (show Continuous (fun x : ℝ ↦ 6 * x - 6 * x ^ 2) by fun_prop).integrableOn_Icc
    |>.integrable_indicator measurableSet_Icc

private theorem integral_unitBump : (∫ x : ℝ, unitBump x) = 1 := by
  rw [unitBump_eq_indicator, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have h1 : IntervalIntegrable (fun x : ℝ ↦ 6 * x) volume 0 1 :=
    (show Continuous (fun x : ℝ ↦ 6 * x) by fun_prop).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ ↦ 6 * x ^ 2) volume 0 1 :=
    (show Continuous (fun x : ℝ ↦ 6 * x ^ 2) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- The continuous horizontal bump, supported in `[1,2]` and normalized to mass one. -/
def phi (x : ℝ) : ℝ := unitBump (x - 1)

/-- The continuous vertical bump, supported in `[-1/2,1/2]` and normalized to mass one. -/
noncomputable def psi (x : ℝ) : ℝ := unitBump (x + 1 / 2)

theorem phi_eq (x : ℝ) : phi x = 6 * max (x - 1) 0 * max (2 - x) 0 := by
  have h : 1 - (x - 1) = 2 - x := by ring
  simp only [phi, unitBump, h]

theorem psi_eq (x : ℝ) : psi x = 6 * max (x + 1 / 2) 0 * max (1 / 2 - x) 0 := by
  have h : 1 - (x + 1 / 2) = 1 / 2 - x := by ring
  simp only [psi, unitBump, h]

theorem continuous_phi : Continuous phi :=
  continuous_unitBump.comp (continuous_id.sub continuous_const)

theorem continuous_psi : Continuous psi :=
  continuous_unitBump.comp (continuous_id.add_const (1 / 2))

theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := unitBump_nonneg _

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := unitBump_nonneg _

theorem integrable_phi : Integrable phi :=
  integrable_unitBump.comp_sub_right 1

theorem integrable_psi : Integrable psi :=
  integrable_unitBump.comp_add_right (1 / 2)

theorem integral_phi : (∫ x : ℝ, phi x) = 1 := by
  change (∫ x : ℝ, unitBump (x - 1)) = 1
  rw [integral_sub_right_eq_self, integral_unitBump]

theorem integral_psi : (∫ x : ℝ, psi x) = 1 := by
  change (∫ x : ℝ, unitBump (x + 1 / 2)) = 1
  rw [integral_add_right_eq_self, integral_unitBump]

theorem phi_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : phi x = 0 := by
  exact unitBump_eq_zero_of_nonpos (by linarith)

theorem phi_eq_zero_of_two_le {x : ℝ} (hx : 2 ≤ x) : phi x = 0 := by
  exact unitBump_eq_zero_of_one_le (by linarith)

theorem psi_eq_zero_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) : psi x = 0 := by
  exact unitBump_eq_zero_of_one_le (by linarith)

/-- One proper two-dimensional component, with its actual shrinking width and mass. -/
noncomputable def component (j : ℕ) (z : ℝ × ℝ) : ℝ :=
  (mass j / width j) * (phi (z.1 / width j) * psi (z.2 + 3 * (j + 1)))

theorem component_nonneg (j : ℕ) (z : ℝ × ℝ) : 0 ≤ component j z := by
  exact mul_nonneg (div_nonneg (mass_pos j).le (width_pos j).le)
    (mul_nonneg (phi_nonneg _) (psi_nonneg _))

theorem continuous_component (j : ℕ) : Continuous (component j) := by
  unfold component
  exact continuous_const.mul ((continuous_phi.comp (continuous_fst.div_const _)).mul
    (continuous_psi.comp (continuous_snd.add_const _)))

theorem integrable_component (j : ℕ) : Integrable (component j) jointLebesgue := by
  have hphi : Integrable (fun x : ℝ ↦ phi (x / width j)) :=
    (integrable_comp_div_iff phi (width_pos j).ne').2 integrable_phi
  have hpsi : Integrable (fun x : ℝ ↦ psi (x + 3 * (j + 1))) :=
    integrable_psi.comp_add_right _
  exact (hphi.mul_prod hpsi).const_mul _

theorem integral_component (j : ℕ) : (∫ z, component j z ∂jointLebesgue) = mass j := by
  simp only [component, jointLebesgue]
  have hp := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ ↦ phi (x / width j)) (fun x : ℝ ↦ psi (x + 3 * (j + 1)))
  rw [integral_const_mul, hp, Measure.integral_comp_div, integral_phi,
    integral_add_right_eq_self, integral_psi]
  simp [abs_of_pos (width_pos j), (width_pos j).ne']

private theorem component_zero_of_large (z q : ℝ × ℝ) (N j : ℕ)
    (hN : |z.2| + 2 < (N : ℝ)) (hj : N ≤ j) (hq : z.2 - 1 < q.2) :
    component j q = 0 := by
  have hj' : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hz := neg_abs_le z.2
  have ha := abs_nonneg z.2
  have hq' : (1 / 2 : ℝ) ≤ q.2 + 3 * (j + 1) := by
    linarith
  simp only [component, psi_eq_zero_of_half_le hq', mul_zero]

private theorem component_eventually_finite (z : ℝ × ℝ) :
    ∃ N : ℕ, ∀ᶠ q in 𝓝 z, ∀ j : ℕ, N ≤ j → component j q = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|z.2| + 2)
  refine ⟨N, ?_⟩
  have hq : {q : ℝ × ℝ | z.2 - 1 < q.2} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds (by dsimp; linarith)
  filter_upwards [hq] with q hq j hj
  exact component_zero_of_large z q N j hN hj hq

/-- The actual real-valued density. Its continuity uses locally finite vertical support. -/
noncomputable def density (z : ℝ × ℝ) : ℝ := ∑' j : ℕ, component j z

private theorem summable_component_at (z : ℝ × ℝ) : Summable (fun j ↦ component j z) := by
  obtain ⟨N, hN⟩ := component_eventually_finite z
  have hz := mem_of_mem_nhds hN
  exact summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦
    hz j (by simpa only [Finset.mem_range, not_lt] using hj)

theorem continuous_density : Continuous density := by
  apply continuous_iff_continuousAt.2
  intro z
  obtain ⟨N, hN⟩ := component_eventually_finite z
  have he : density =ᶠ[𝓝 z] fun q ↦ ∑ j ∈ Finset.range N, component j q := by
    filter_upwards [hN] with q hq
    exact tsum_eq_sum fun j hj ↦ hq j (by simpa only [Finset.mem_range, not_lt] using hj)
  have hc : Continuous (fun q : ℝ × ℝ ↦ ∑ j ∈ Finset.range N, component j q) :=
    continuous_finsetSum _ fun j _ ↦ continuous_component j
  exact hc.continuousAt.congr he.symm

theorem density_nonneg (z : ℝ × ℝ) : 0 ≤ density z :=
  tsum_nonneg fun j ↦ component_nonneg j z

private theorem hasSum_mass : HasSum mass 1 := by
  convert hasSum_geometric_two.mul_left (1 / 2 : ℝ) using 1
  · funext j
    simp [mass, pow_succ, div_eq_mul_inv, mul_comm]
  · norm_num

theorem lintegral_density :
    (∫⁻ z, ENNReal.ofReal (density z) ∂jointLebesgue) = 1 := by
  have hd (z : ℝ × ℝ) : ENNReal.ofReal (density z) =
      ∑' j : ℕ, ENNReal.ofReal (component j z) :=
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ component_nonneg j z)
      (summable_component_at z)
  simp_rw [hd]
  rw [lintegral_tsum fun j ↦
    (continuous_component j).measurable.ennreal_ofReal.aemeasurable]
  have hj (j : ℕ) : (∫⁻ z, ENNReal.ofReal (component j z) ∂jointLebesgue) =
      ENNReal.ofReal (mass j) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_component j)
      (Eventually.of_forall (component_nonneg j)), integral_component]
  simp_rw [hj]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (mass_pos j).le) hasSum_mass.summable,
    hasSum_mass.tsum_eq]
  norm_num

theorem integrable_density : Integrable density jointLebesgue := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    continuous_density.measurable.aestronglyMeasurable
    (Eventually.of_forall density_nonneg)).1
  rw [lintegral_density]
  norm_num

theorem integral_density : (∫ z, density z ∂jointLebesgue) = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal integrable_density
    (Eventually.of_forall density_nonneg)
  rw [lintegral_density] at h
  have ht := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg density_nonneg),
    ENNReal.toReal_one] using ht

/-- The concrete joint probability law; normalization is derived from the component masses. -/
noncomputable def jointLaw : Measure (ℝ × ℝ) :=
  jointLebesgue.withDensity (fun z ↦ ENNReal.ofReal (density z))

instance isProbabilityMeasure_jointLaw : IsProbabilityMeasure jointLaw := by
  refine ⟨?_⟩
  rw [jointLaw, withDensity_apply _ MeasurableSet.univ]
  simpa only [Measure.restrict_univ] using lintegral_density

private theorem width_succ (j : ℕ) : width (j + 1) = width j / 16 := by
  simp only [width, pow_succ, mul_inv_rev, div_eq_mul_inv]
  ring

private theorem width_antitone : Antitone width := by
  intro j k hjk
  unfold width
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.succ_le_succ hjk)

private theorem two_mul_width_lt_of_lt {j k : ℕ} (hjk : j < k) :
    2 * width k < width j := by
  have h := width_antitone (Nat.succ_le_iff.2 hjk)
  rw [width_succ] at h
  have hp := width_pos j
  nlinarith

private theorem component_support_coordinates (j : ℕ) (z : ℝ × ℝ)
    (hz : component j z ≠ 0) :
    width j < z.1 ∧ z.1 < 2 * width j ∧ z.2 < 1 / 2 - 3 * (j + 1) := by
  have hphi : phi (z.1 / width j) ≠ 0 := by
    intro h
    exact hz (by simp [component, h])
  have hpsi : psi (z.2 + 3 * (j + 1)) ≠ 0 := by
    intro h
    exact hz (by simp [component, h])
  have h1 : 1 < z.1 / width j :=
    lt_of_not_ge fun h ↦ hphi (phi_eq_zero_of_le_one h)
  have h2 : z.1 / width j < 2 :=
    lt_of_not_ge fun h ↦ hphi (phi_eq_zero_of_two_le h)
  have hv : z.2 + 3 * (j + 1) < (1 / 2 : ℝ) :=
    lt_of_not_ge fun h ↦ hpsi (psi_eq_zero_of_half_le h)
  refine ⟨?_, (div_lt_iff₀ (width_pos j)).1 h2, ?_⟩
  · simpa only [one_mul] using (lt_div_iff₀ (width_pos j)).1 h1
  · linarith

/-- The actual lower orthant slab collecting component `j` and all later components. -/
def tailRegion (j : ℕ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 ≤ 2 * width j ∧ z.2 ≤ 0}

theorem measurableSet_tailRegion (j : ℕ) : MeasurableSet (tailRegion j) := by
  change MeasurableSet ({z : ℝ × ℝ | 0 < z.1} ∩
    ({z | z.1 ≤ 2 * width j} ∩ {z | z.2 ≤ 0}))
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const))

private theorem component_support_in_tail {j k : ℕ} (hjk : j ≤ k)
    (z : ℝ × ℝ) (hz : component k z ≠ 0) : z ∈ tailRegion j := by
  obtain ⟨hu, hu', hv⟩ := component_support_coordinates k z hz
  have hw := width_antitone hjk
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  refine ⟨(width_pos k).trans hu, hu'.le.trans ?_, ?_⟩
  · linarith
  · linarith

private theorem component_zero_on_earlier_tail {j k : ℕ} (hkj : k < j)
    (z : ℝ × ℝ) (hz : z ∈ tailRegion j) : component k z = 0 := by
  have hw := two_mul_width_lt_of_lt hkj
  have hu : z.1 / width k ≤ 1 :=
    (div_le_iff₀ (width_pos k)).2 (by simpa only [one_mul] using hz.2.1.trans hw.le)
  simp [component, phi_eq_zero_of_le_one hu]

private noncomputable def componentLaw (j : ℕ) : Measure (ℝ × ℝ) :=
  jointLebesgue.withDensity (fun z ↦ ENNReal.ofReal (component j z))

private theorem componentLaw_apply_of_support (j : ℕ) (s : Set (ℝ × ℝ))
    (hs : MeasurableSet s) (hsub : ∀ z, component j z ≠ 0 → z ∈ s) :
    componentLaw j s = ENNReal.ofReal (mass j) := by
  rw [componentLaw, withDensity_apply _ hs, ← lintegral_indicator hs]
  have he : s.indicator (fun z ↦ ENNReal.ofReal (component j z)) =
      fun z ↦ ENNReal.ofReal (component j z) := by
    funext z
    by_cases hz : z ∈ s
    · simp [hz]
    · have hc : component j z = 0 := by
        by_contra hc
        exact hz (hsub z hc)
      simp [hz, hc]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal (integrable_component j)
    (Eventually.of_forall (component_nonneg j)), integral_component]

private theorem componentLaw_apply_of_zero (j : ℕ) (s : Set (ℝ × ℝ))
    (hs : MeasurableSet s) (hz : ∀ z ∈ s, component j z = 0) : componentLaw j s = 0 := by
  rw [componentLaw, withDensity_apply _ hs, ← lintegral_indicator hs]
  have he : s.indicator (fun z ↦ ENNReal.ofReal (component j z)) = 0 := by
    funext z
    by_cases h : z ∈ s
    · simp [h, hz z h]
    · simp [h]
  rw [he]
  simp

private noncomputable def truncatedMass (j k : ℕ) : ℝ :=
  if j ≤ k then mass k else 0

private theorem truncatedMass_nonneg (j k : ℕ) : 0 ≤ truncatedMass j k := by
  unfold truncatedMass
  split_ifs
  · exact (mass_pos k).le
  · exact le_rfl

private theorem summable_truncatedMass (j : ℕ) : Summable (truncatedMass j) := by
  apply Summable.of_nonneg_of_le (truncatedMass_nonneg j) _ hasSum_mass.summable
  intro k
  unfold truncatedMass
  split_ifs
  · exact le_rfl
  · exact (mass_pos k).le

private theorem mass_add (j k : ℕ) : mass (k + j) = ((2 : ℝ) ^ j)⁻¹ * mass k := by
  have he : k + j + 1 = k + 1 + j := by omega
  simp only [mass, he, pow_add, mul_inv_rev]

private theorem tsum_truncatedMass (j : ℕ) :
    (∑' k : ℕ, truncatedMass j k) = ((2 : ℝ) ^ j)⁻¹ := by
  have h := (summable_truncatedMass j).sum_add_tsum_nat_add j
  have hz : (∑ k ∈ Finset.range j, truncatedMass j k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [truncatedMass, not_le_of_gt (Finset.mem_range.1 hk)]
  rw [hz, zero_add] at h
  have he : (fun k : ℕ ↦ truncatedMass j (k + j)) =
      fun k : ℕ ↦ ((2 : ℝ) ^ j)⁻¹ * mass k := by
    funext k
    simp [truncatedMass, show j ≤ k + j by omega, mass_add]
  have hg : HasSum (fun k : ℕ ↦ ((2 : ℝ) ^ j)⁻¹ * mass k) ((2 : ℝ) ^ j)⁻¹ := by
    simpa only [mul_one] using hasSum_mass.mul_left (((2 : ℝ) ^ j)⁻¹)
  rw [he] at h
  exact h.symm.trans hg.tsum_eq

private theorem componentLaw_tailRegion (j k : ℕ) :
    componentLaw k (tailRegion j) = ENNReal.ofReal (truncatedMass j k) := by
  by_cases h : j ≤ k
  · rw [componentLaw_apply_of_support k _ (measurableSet_tailRegion j)
      (component_support_in_tail h)]
    simp [truncatedMass, h]
  · rw [componentLaw_apply_of_zero k _ (measurableSet_tailRegion j)
      (component_zero_on_earlier_tail (Nat.lt_of_not_ge h))]
    simp [truncatedMass, h]

private theorem ofReal_density_eq_tsum (z : ℝ × ℝ) :
    ENNReal.ofReal (density z) = ∑' j : ℕ, ENNReal.ofReal (component j z) :=
  ENNReal.ofReal_tsum_of_nonneg (fun j ↦ component_nonneg j z) (summable_component_at z)

/-- Exact escaping tail mass for the SAME normalized joint density. -/
theorem jointLaw_tailRegion (j : ℕ) :
    jointLaw (tailRegion j) = ENNReal.ofReal (1 / (2 : ℝ) ^ j) := by
  rw [jointLaw, withDensity_apply _ (measurableSet_tailRegion j)]
  simp_rw [ofReal_density_eq_tsum]
  rw [lintegral_tsum fun k ↦
    (continuous_component k).measurable.ennreal_ofReal.aemeasurable]
  have hk (k : ℕ) : (∫⁻ z in tailRegion j, ENNReal.ofReal (component k z)
      ∂jointLebesgue) = ENNReal.ofReal (truncatedMass j k) := by
    rw [← withDensity_apply _ (measurableSet_tailRegion j)]
    exact componentLaw_tailRegion j k
  simp_rw [hk]
  rw [← ENNReal.ofReal_tsum_of_nonneg (truncatedMass_nonneg j)
    (summable_truncatedMass j), tsum_truncatedMass]
  simp only [one_div]

theorem jointLaw_real_tailRegion (j : ℕ) :
    jointLaw.real (tailRegion j) = 1 / (2 : ℝ) ^ j := by
  rw [Measure.real, jointLaw_tailRegion, ENNReal.toReal_ofReal (by positivity)]

/-- The deterministic cofinal sample sizes used by the escaping-tail calculation. -/
def subsequenceSize (j : ℕ) : ℕ := 4 ^ (j + 1)

private theorem subsequenceSize_cast_sq (j : ℕ) :
    (subsequenceSize j : ℝ) ^ 2 = (16 : ℝ) ^ (j + 1) := by
  simp only [subsequenceSize, Nat.cast_pow, Nat.cast_ofNat, pow_two]
  rw [← mul_pow]
  norm_num

private theorem sqrt_subsequenceSize (j : ℕ) :
    Real.sqrt (subsequenceSize j) = (2 : ℝ) ^ (j + 1) := by
  have hs : ((2 : ℝ) ^ (j + 1)) ^ 2 = (subsequenceSize j : ℝ) := by
    simp only [subsequenceSize, Nat.cast_pow, Nat.cast_ofNat, pow_two]
    rw [← mul_pow]
    norm_num
  rw [← hs, Real.sqrt_sq (by positivity)]

/-- The actual shrinking-slab mean equals two after the original square-root scaling. -/
theorem scaled_jointLaw_tail (j : ℕ) :
    Real.sqrt (subsequenceSize j) * jointLaw.real
      {z : ℝ × ℝ | 0 < z.1 ∧ z.1 ≤ 2 / (subsequenceSize j : ℝ) ^ 2 ∧ z.2 ≤ 0} = 2 := by
  have he : {z : ℝ × ℝ | 0 < z.1 ∧ z.1 ≤ 2 / (subsequenceSize j : ℝ) ^ 2 ∧ z.2 ≤ 0} =
      tailRegion j := by
    simp only [tailRegion, subsequenceSize_cast_sq, width, div_eq_mul_inv]
  rw [he, jointLaw_real_tailRegion, sqrt_subsequenceSize, pow_succ]
  field_simp

theorem tendsto_subsequenceSize : Tendsto subsequenceSize atTop atTop := by
  have hp : ∀ j : ℕ, j ≤ 4 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hn : 0 < 4 ^ j := by positivity
      omega
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  exact hj.trans ((Nat.le_succ j).trans (hp (j + 1)))

/-- The first coordinate law is genuinely absolutely continuous, not an atomic example. -/
theorem absolutelyContinuous_jointLaw_fst : jointLaw.map Prod.fst ≪ (volume : Measure ℝ) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply measurable_fst hs]
  apply withDensity_absolutelyContinuous jointLebesgue (fun z ↦ ENNReal.ofReal (density z))
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Prod.fst ⁻¹' s) = 0
  have he : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext z; simp
  rw [he, Measure.prod_prod, hz, zero_mul]

/-- The second coordinate also has an absolutely continuous law. -/
theorem absolutelyContinuous_jointLaw_snd : jointLaw.map Prod.snd ≪ (volume : Measure ℝ) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply measurable_snd hs]
  apply withDensity_absolutelyContinuous jointLebesgue (fun z ↦ ENNReal.ofReal (density z))
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Prod.snd ⁻¹' s) = 0
  have he : Prod.snd ⁻¹' s = (univ : Set ℝ) ×ˢ s := by ext z; simp
  rw [he, Measure.prod_prod, hz, mul_zero]

private theorem componentLaw_le_jointLaw (j : ℕ) : componentLaw j ≤ jointLaw := by
  apply withDensity_mono
  apply Eventually.of_forall
  intro z
  change ENNReal.ofReal (component j z) ≤ ENNReal.ofReal (density z)
  rw [ofReal_density_eq_tsum]
  exact ENNReal.le_tsum (f := fun k : ℕ ↦ ENNReal.ofReal (component k z)) j

/-- Positive actual mass occurs below every finite second-coordinate bound. Thus an
ordinary or essential bounded RAW-baseline reading excludes this law. -/
theorem jointLaw_second_unbounded_below (R : ℝ) :
    0 < jointLaw {z : ℝ × ℝ | z.2 < -R} := by
  obtain ⟨j, hj⟩ := exists_nat_gt (|R| + 1)
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 < -R} :=
    measurableSet_lt measurable_snd measurable_const
  have hsub : ∀ z : ℝ × ℝ, component j z ≠ 0 → z.2 < -R := by
    intro z hz
    have hv := (component_support_coordinates j z hz).2.2
    have hR := le_abs_self R
    have hA := abs_nonneg R
    linarith
  have hm := componentLaw_apply_of_support j _ hs hsub
  have hl := (Measure.le_iff'.1 (componentLaw_le_jointLaw j)) {z : ℝ × ℝ | z.2 < -R}
  rw [hm] at hl
  exact (ENNReal.ofReal_pos.2 (mass_pos j)).trans_le hl

/-- No almost-everywhere bounded representative of the second raw coordinate exists. -/
theorem not_ae_bounded_second : ¬ ∃ R : ℝ, ∀ᵐ z ∂jointLaw, |z.2| ≤ R := by
  rintro ⟨R, hR⟩
  have hz : jointLaw {z : ℝ × ℝ | z.2 < -R} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hR] with z h
    intro hn
    exact (not_lt_of_ge (abs_le.1 h).1) hn
  exact (ne_of_gt (jointLaw_second_unbounded_below R)) hz

end EmpiricalProcess.JointDensityCounterexample
