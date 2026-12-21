/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.AbsoluteL2Covers
import EmpiricalProcess.Bootstrap.InProbability

/-!
# Uniform empirical remainders on parameter sets with polynomial nets

Combines van der Vaart and Wellner (2023), Theorems 2.7.17 (p. 246) and
2.14.16 (p. 337). Pointwise uniform convergence over directions and an L²
dominator suffice. The Lipschitz envelope itself need not shrink.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]

/-- A triangular Lipschitz version of the argument of VW (2023), Theorem 2.7.17,
p. 246. The supremum over parameters tends to zero at each observation. -/
theorem tendsto_outerLIntegral_empProcSup_of_lipschitz_nets
    {T : Type*} [PseudoMetricSpace T] [TopologicalSpace.SeparableSpace T] [Nonempty T]
    (f : ℕ → T → Z → ℝ) (hf : ∀ n t, Measurable (f n t))
    {H M : Z → ℝ} (hH : MemLp H 2 P) (hM : MemLp M 2 P)
    (hm : Measurable M) (h0 : ∀ z, 0 ≤ M z)
    (hb : ∀ n t z, |f n t z| ≤ H z)
    (hl : ∀ n t u z, |f n t z - f n u z| ≤ dist t u * M z)
    (hz : ∀ z ε, 0 < ε → ∀ᶠ n in atTop, ∀ t, |f n t z| ≤ ε)
    {A : ℝ} (hA : 0 ≤ A) (v : ℕ)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset T, (S.card : ℝ) ≤ (A / ε + 2) ^ v ∧
      ∀ t, ∃ u ∈ S, dist t u ≤ ε)
    {m : ℕ → ℕ} (hpos : ∀ᶠ n in atTop, 0 < m n) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin (m n) => P)
      (empProcSup P (range (f n)))) atTop (𝓝 0) := by
  let d := TopologicalSpace.denseSeq T
  let G (n : ℕ) (z : Z) := ⨆ k : ℕ, |f n (d k) z|
  have hg : ∀ n, Measurable (G n) := fun n => Measurable.iSup fun k =>
    continuous_abs.measurable.comp (hf n (d k))
  have cov : ∀ n t z, |f n t z| ≤ G n z := by
    intro n t z
    have lc : LipschitzWith (M z).toNNReal (fun u => f n u z) := by
      apply LipschitzWith.of_dist_le_mul
      intro u w
      rw [Real.dist_eq, Real.coe_toNNReal _ (h0 z), mul_comm]
      exact hl n u w z
    refine (TopologicalSpace.denseRange_denseSeq T).induction_on t
      (isClosed_le lc.continuous.abs continuous_const) fun k => ?_
    exact le_ciSup (f := fun j => |f n (d j) z|) ⟨H z, by
      rintro _ ⟨j, rfl⟩
      exact hb n (d j) z⟩ k
  let t₀ := Classical.arbitrary T
  have hgn : ∀ n z, 0 ≤ G n z := fun n z => (abs_nonneg _).trans (cov n t₀ z)
  have hgH : ∀ n z, |G n z| ≤ H z := fun n z => by
    rw [abs_of_nonneg (hgn n z)]
    exact ciSup_le fun k => hb n (d k) z
  have hzG : ∀ z, Tendsto (fun n => G n z) atTop (𝓝 0) := by
    intro z
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le (hgn n z), fun b hb' => ?_⟩
    filter_upwards [hz z (b / 2) (half_pos hb')] with n hn
    exact (ciSup_le fun k => hn (d k)).trans_lt (half_lt_self hb')
  have hlim : Tendsto (fun n => eLpNorm (G n) 2 P) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_eLpNorm_sub_of_dominated (f := 0) hH hg
      measurable_const (by simpa using hgH) hzG
  let δ n := (eLpNorm (G n) 2 P).toReal + 1 / ((n : ℝ) + 1)
  let c := 2 * ((eLpNorm M 2 P).toReal + 1)
  have hc : 0 < c := by unfold c; positivity
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_outerLIntegral_empProcSup_of_absolute_l2_covers
    (fun _ => P) (μ := fun n => Measure.pi fun _ : Fin (m n) => P)
    (X := fun _ => id) (fun _ => MeasurePreserving.id _) hpos (fun n => range (f n)) G
    (Eventually.of_forall hg) ?_ (Eventually.of_forall fun n => by unfold δ; positivity)
    hd ?_ (B := fun _ => A * c) (Eventually.of_forall fun _ => mul_nonneg hA hc.le)
    (by simpa using hd.mul_const (A * c)) v ?_
  · refine Eventually.of_forall fun n g h => ?_
    obtain ⟨t, rfl⟩ := h
    exact ⟨hf n t, cov n t⟩
  · refine Eventually.of_forall fun n => ?_
    have hL := hH.mono' (hg n).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hgH n z)
    exact (le_of_eq (ENNReal.ofReal_toReal hL.eLpNorm_ne_top).symm).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))
  · refine Eventually.of_forall fun n s hs => ?_
    obtain ⟨S, hS, hnet'⟩ := hnet (s / c) (div_pos hs.1 hc)
    have hL := hH.mono' (hf n t₀).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb n t₀ z)
    exact ⟨S.card, l2BracketingNumber_le_of_lipschitz (hf n) hL hm h0 hM
      (hl n) (div_pos hs.1 hc).le hnet' (exists_radius_lt hM.eLpNorm_ne_top hs.1),
      by rwa [div_div_eq_mul_div] at hS⟩

end EmpiricalProcess
