/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalSourceInputs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Actual compact mass versus compact-neighborhood approximation

The compact-carrier reduction in Addendum 3.13.10 of van der Vaart and Wellner
(2023), pp. 572–573, has two distinct contracts. Probability one on the actual
union of compact sets supplies finite-union compacts of high mass. Probability
one on every union of open neighborhoods alone need not do so. The distinction
does not refute Theorem 3.13.9 with its actual carrier and compact tests.

The product below has its usual maximum norm. Its compact boxes avoid the
horizontal axis while their open-neighborhood unions contain a point on that
axis at every positive radius.
-/

namespace EmpiricalProcess.CompactCarriers

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-- The actual limiting point on the horizontal axis. -/
def axisLimitPoint : ℝ × ℝ := (1, 0)

/-- Nested compact boxes separated from the horizontal axis. -/
def offAxisBox (m : ℕ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ (m : ℝ) + 1 ∧ |p.2| ≤ (m : ℝ) + 1 ∧
    ((m : ℝ) + 1)⁻¹ ≤ |p.2|}

/-- Each actual box is compact, not merely relatively compact. -/
theorem isCompact_offAxisBox (m : ℕ) : IsCompact (offAxisBox m) := by
  have he : offAxisBox m =
      (Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ×ˢ
        Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)) ∩
      {p : ℝ × ℝ | ((m : ℝ) + 1)⁻¹ ≤ |p.2|} := by
    ext p
    simp only [offAxisBox, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, abs_le]
    tauto
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_snd.abs)

/-- The counterexample does not rely on a nonnested compact family. -/
theorem monotone_offAxisBox : Monotone offAxisBox := by
  intro m n hmn p hp
  have hR : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  exact ⟨hp.1.trans hR, hp.2.1.trans hR,
    (inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) hR).trans hp.2.2⟩

/-- The actual union has zero mass under the limiting Dirac law. -/
theorem dirac_iUnion_offAxisBox :
    Measure.dirac axisLimitPoint (⋃ m, offAxisBox m) = 0 := by
  have hn : axisLimitPoint ∉ ⋃ m, offAxisBox m := by
    simp only [mem_iUnion, not_exists]
    intro m hm
    have h : ((m : ℝ) + 1)⁻¹ ≤ 0 := by simpa [axisLimitPoint] using hm.2.2
    exact (not_le_of_gt (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)) h
  simp [hn]

/-- Every union of OPEN positive-radius neighborhoods has full limiting mass. -/
theorem dirac_iUnion_thickening_offAxisBox {δ : ℝ} (hδ : 0 < δ) :
    Measure.dirac axisLimitPoint (⋃ m, thickening δ (offAxisBox m)) = 1 := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let c : ℝ := ((m : ℝ) + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : (1 : ℝ) ≤ (m : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hc1 : c ≤ 1 := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one hR
  have hy : (1, c) ∈ offAxisBox m := by
    exact ⟨by rwa [abs_one], (abs_of_pos hc).le.trans (hc1.trans hR),
      by dsimp [c]; rw [abs_of_pos hc]⟩
  have hd : dist axisLimitPoint (1, c) = c := by
    simp [axisLimitPoint, Prod.dist_eq, Real.dist_eq, abs_of_pos hc, max_eq_right hc.le]
  apply Measure.dirac_apply_of_mem
  refine mem_iUnion.2 ⟨m, mem_thickening_iff.2 ⟨(1, c), hy, ?_⟩⟩
  rw [hd]
  simpa only [c, one_div] using hm

/-- A fixed ray meets the scaled positive cubic graph at at most one index.
The algebraic conclusion includes index zero; positive actual indices need no
extra exceptional case. -/
theorem subsingleton_scaledCubic_hits (a b : ℝ) :
    ({n : ℕ | 0 < a ∧ b * (n : ℝ) = a ^ 3} : Set ℕ).Subsingleton := by
  intro m hm n hn
  have hb : b ≠ 0 := by
    intro h
    have hz : a ^ 3 = 0 := by simpa [h] using hm.2.symm
    exact (ne_of_gt (pow_pos hm.1 3)) hz
  have he : (m : ℝ) = (n : ℝ) := mul_left_cancel₀ hb (hm.2.trans hn.2.symm)
  exact_mod_cast he

/-- The union of the first `M+1` sets. Compactness follows from compact members. -/
def finiteCompactUnion {H : Type*} (K : ℕ → Set H) (M : ℕ) : Set H :=
  ⋃ i ∈ Finset.range (M + 1), K i

/-- Finite unions preserve compactness without nesting or nonemptiness. -/
theorem isCompact_finiteCompactUnion {H : Type*} [TopologicalSpace H]
    {K : ℕ → Set H} (hK : ∀ i, IsCompact (K i)) (M : ℕ) :
    IsCompact (finiteCompactUnion K M) :=
  (Finset.range (M + 1)).isCompact_biUnion fun i _ => hK i

private theorem monotone_finiteCompactUnion {H : Type*} (K : ℕ → Set H) :
    Monotone (finiteCompactUnion K) := by
  intro M N hMN h hh
  obtain ⟨i, hi⟩ := mem_iUnion.1 hh
  obtain ⟨hiM, hiK⟩ := mem_iUnion.1 hi
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨?_, hiK⟩⟩
  exact Finset.mem_range.2 ((Finset.mem_range.1 hiM).trans_le (Nat.add_le_add_right hMN 1))

private theorem iUnion_finiteCompactUnion {H : Type*} (K : ℕ → Set H) :
    (⋃ M, finiteCompactUnion K M) = ⋃ i, K i := by
  ext h
  constructor
  · intro hh
    obtain ⟨M, hM⟩ := mem_iUnion.1 hh
    obtain ⟨i, hi⟩ := mem_iUnion.1 hM
    obtain ⟨_, hiK⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨i, hiK⟩
  · intro hh
    obtain ⟨i, hi⟩ := mem_iUnion.1 hh
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨i,
      mem_iUnion.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self i), hi⟩⟩⟩

/-- ACTUAL full mass of the union supplies a finite union of high mass.
Neighborhood-union fullness is not substituted for the hypothesis. -/
theorem exists_finiteCompactUnion_mass {H : Type*} [MeasurableSpace H]
    (L : Measure H) [IsProbabilityMeasure L] (K : ℕ → Set H)
    (hfull : L (⋃ i, K i) = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ENNReal.ofReal (1 - ε) ≤ L (finiteCompactUnion K M) := by
  have hlim := tendsto_measure_iUnion_atTop (μ := L) (monotone_finiteCompactUnion K)
  rw [iUnion_finiteCompactUnion, hfull] at hlim
  have hlt : ENNReal.ofReal (1 - ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  obtain ⟨M, hM⟩ := ((tendsto_order.1 hlim).1 _ hlt).exists
  exact ⟨M, hM.le⟩

/-- The retained-full-mass compact-family reading of Addendum 3.13.10
(van der Vaart and Wellner (2023), pp. 572–573). The compact sets need not be
nested or nonempty. Their ACTUAL union has full limiting mass, and condition
(iii) is tested only on each listed compact for the SAME positive antitone path.
Finite unions derive high-mass compact carriers before the original estimated-
parameter empirical conclusion is obtained. Nonpositive envelope radii are
extended by zero internally; no assumption on them is needed. -/
theorem tendsto_measure_sup_empProc_of_fullMass_carriers
    {X Ω T H : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
    [OpensMeasurableSpace H] (P : Measure X) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {obs : ℕ → Ω → X} {f : T → H → X → ℝ}
    (hfi : ∀ θ η, Integrable (f θ η) P) {η₀ : H} {ηh : ℕ → Ω → H}
    {L : Measure H} [IsProbabilityMeasure L]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n • (ηh n ω - η₀)) atTop L)
    {K : ℕ → Set H} (hK : ∀ i, IsCompact (K i)) (hfull : L (⋃ i, K i) = 1)
    {F : ℕ → T → H → ℝ → X → ℝ}
    (hF : ∀ (n : ℕ) θ, ∀ h₀ ∈ ⋃ i, K i, ∀ δ, 0 < δ → ∀ h,
      ‖h - h₀‖ < δ → ∀ z, |f θ (η₀ + (Real.sqrt n)⁻¹ • h) z -
        f θ (η₀ + (Real.sqrt n)⁻¹ • h₀) z| ≤ F n θ h₀ δ z)
    (hFi : ∀ n θ, ∀ h₀ ∈ ⋃ i, K i, ∀ δ, 0 < δ → Integrable (F n θ h₀ δ) P)
    (hi : ∀ h₀ ∈ ⋃ i, K i, ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P (f θ (η₀ + (Real.sqrt n)⁻¹ • h₀) - f θ η₀)
        (fun i : Fin n => obs i ω)|}) atTop (𝓝 0))
    (hii : ∀ h₀ ∈ ⋃ i, K i, ∀ δ : ℝ, 0 < δ → ∀ x : ℝ, 0 < x →
      Tendsto (fun n => μ {ω | ∃ θ,
        x < |empProc P (F n θ h₀ δ) (fun i : Fin n => obs i ω)|}) atTop (𝓝 0))
    (hiii : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) →
      Antitone a → Tendsto a atTop (𝓝 0) → ∀ᶠ (n : ℕ) in atTop,
        ∀ θ, ∀ h₀ ∈ K i, Real.sqrt n * ∫ z, F n θ h₀ (a n) z ∂P ≤ ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f θ (ηh n ω) - f θ η₀) (fun i : Fin n => obs i ω)|})
      atTop (𝓝 0) := by
  classical
  let 𝒦 : Set (Set H) := range (finiteCompactUnion K)
  have hcarrier : ⋃₀ 𝒦 = ⋃ i, K i := by
    simpa only [𝒦, sUnion_range] using iUnion_finiteCompactUnion K
  let G : ℕ → T → H → ℝ → X → ℝ := fun n θ h₀ δ z =>
    if 0 < δ then F n θ h₀ δ z else 0
  refine RandomEmpiricalSourceInputs.tendsto_measure_sup_empProc_of_weakConv_antitone
    (𝒦 := 𝒦) (F := G) P μ hfi hw (fun A hA => ?_) (fun ε hε => ?_) ?_ ?_ ?_ ?_ ?_ hx
  · obtain ⟨M, rfl⟩ := hA
    exact isCompact_finiteCompactUnion hK M
  · obtain ⟨M, hM⟩ := exists_finiteCompactUnion_mass L K hfull hε
    exact ⟨finiteCompactUnion K M, mem_range_self M, hM⟩
  · intro n θ h₀ hh δ h hdist z
    rw [hcarrier] at hh
    have hδ : 0 < δ := (norm_nonneg _).trans_lt hdist
    simpa only [G, ite_eq_left hδ] using hF n θ h₀ hh δ hδ h hdist z
  · intro n θ h₀ hh δ
    rw [hcarrier] at hh
    by_cases hδ : 0 < δ
    · simpa only [G, ite_eq_left hδ] using hFi n θ h₀ hh δ hδ
    · simp only [G, ite_eq_right hδ]
      exact integrable_zero X ℝ P
  · intro h₀ hh
    rw [hcarrier] at hh
    exact hi h₀ hh
  · intro h₀ hh δ hδ y hy
    rw [hcarrier] at hh
    simpa only [G, ite_eq_left hδ] using hii h₀ hh δ hδ y hy
  · intro A hA ε hε a hpos hanti ha
    obtain ⟨M, rfl⟩ := hA
    have htail : ∀ᶠ (n : ℕ) in atTop, ∀ i ∈ Finset.range (M + 1),
        ∀ θ, ∀ h₀ ∈ K i, Real.sqrt n * ∫ z, F n θ h₀ (a n) z ∂P ≤ ε :=
      ((Finset.range (M + 1)).eventually_all).2 fun i _ => hiii i ε hε a hpos hanti ha
    filter_upwards [htail] with n hn
    intro θ h₀ hh
    obtain ⟨i, hi⟩ := mem_iUnion.1 hh
    obtain ⟨hiM, hiK⟩ := mem_iUnion.1 hi
    simpa only [G, ite_eq_left (hpos n)] using hn i hiM θ h₀ hiK

end EmpiricalProcess.CompactCarriers
