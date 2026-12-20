/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesFiniteCost

/-!
# Bounded-potential transport duality at infinite cost for a Dirac target

Del Barrio and Loubes (2019), *Central limit theorems for empirical transportation cost
in general dimension*, Annals of Probability 47, p. 930, discusses quadratic transport
duality under finite second moments. This file treats the extended quadratic-cost dual
with bounded globally feasible potentials when the target is the point mass at zero
and the source has infinite second moment.

The witnesses are `u_R(x)=min(‖x‖,R)²/2`, `v_R(y)=−min(‖y‖,R)²`. Truncation of the norm
is 1-Lipschitz, and `a²/2−b² ≤ (a−b)²`, so these pairs are globally feasible. Their dual
values diverge by Fatou's lemma. Arbitrary marginals on complete separable real Hilbert
spaces are covered by `quadTransportCost_eq_iSup_isBoundedQuadCostPair_extended`. The Dirac
result here also applies to general second-countable normed additive groups.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [SecondCountableTopology E] in
private theorem truncatedNorm_costPair {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedQuadCostPair E (fun x => min ‖x‖ R ^ 2 / 2)
      (fun y => -(min ‖y‖ R ^ 2)) := by
  refine ⟨by fun_prop, by fun_prop, ⟨R ^ 2, fun x => ?_⟩,
    ⟨R ^ 2, fun y => ?_⟩, fun x y => ?_⟩
  · have ha0 : 0 ≤ min ‖x‖ R := le_min (norm_nonneg _) hR
    have haR : min ‖x‖ R ≤ R := min_le_right _ _
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (min ‖x‖ R)]
  · have hb0 : 0 ≤ min ‖y‖ R := le_min (norm_nonneg _) hR
    have hbR : min ‖y‖ R ≤ R := min_le_right _ _
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · have hl : |min ‖x‖ R - min ‖y‖ R| ≤ ‖x - y‖ := by
      have h := abs_min_sub_min_le_max ‖x‖ R ‖y‖ R
      have h' : |min ‖x‖ R - min ‖y‖ R| ≤ |‖x‖ - ‖y‖| := by simpa using h
      exact h'.trans (abs_norm_sub_norm_le x y)
    have hs : (min ‖x‖ R - min ‖y‖ R) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hl
      simpa only [sq_abs] using h
    nlinarith [sq_nonneg (min ‖x‖ R - 2 * min ‖y‖ R)]

/-- For a probability source with infinite second moment and target `δ₀`, quadratic
transport cost and the supremum over bounded globally feasible dual pairs are both
infinite. This is an extended-cost case of the quadratic dual problem of del Barrio
and Loubes (2019), p. 930. -/
theorem quadTransportCost_dirac_duality_of_not_memLp (P : Measure E) [IsProbabilityMeasure P]
    (hP : ¬ MemLp id 2 P) :
    quadTransportCost P (Measure.dirac 0) = ∞ ∧
    quadTransportCost P (Measure.dirac 0) =
      ⨆ (u : E → ℝ) (v : E → ℝ) (_ : IsBoundedQuadCostPair E u v),
        ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Measure.dirac 0) := by
  have hmoment : (∫⁻ x, ‖x‖ₑ ^ 2 ∂P) = ∞ := by
    by_contra hfin
    apply hP
    apply (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖‖x‖ ^ 2‖ₑ ∂P) < ∞
    have he : ∀ x : E, ‖‖x‖ ^ 2‖ₑ = ‖x‖ₑ ^ 2 := by
      intro x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg ‖x‖),
        ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm]
    simpa only [he] using lt_top_iff_ne_top.mpr hfin
  let u : ℕ → E → ℝ := fun n x => min ‖x‖ (n : ℝ) ^ 2 / 2
  let v : ℕ → E → ℝ := fun n y => -(min ‖y‖ (n : ℝ) ^ 2)
  let S := ⨆ (f : E → ℝ) (g : E → ℝ) (_ : IsBoundedQuadCostPair E f g),
    ENNReal.ofReal (∫ x, f x ∂P + ∫ y, g y ∂Measure.dirac 0)
  have hp : ∀ n, IsBoundedQuadCostPair E (u n) (v n) :=
    fun n => truncatedNorm_costPair (Nat.cast_nonneg n)
  have hi : ∀ n, Integrable (u n) P := by
    intro n
    obtain ⟨C, hC⟩ := (hp n).2.2.1
    exact Integrable.of_bound (hp n).1.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact hC x)
  have hle : ∀ n, (∫⁻ x, ENNReal.ofReal (u n x) ∂P) ≤ S := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (ae_of_all _ fun _ => by dsimp [u]; positivity)]
    have hz : (∫ y, v n y ∂Measure.dirac 0) = 0 := by
      simp [v]
    calc
      ENNReal.ofReal (∫ x, u n x ∂P) =
          ENNReal.ofReal (∫ x, u n x ∂P + ∫ y, v n y ∂Measure.dirac 0) := by rw [hz, add_zero]
      _ ≤ S := le_iSup₂_of_le (u n) (v n) (le_iSup_of_le (hp n) le_rfl)
  have hlim : ∀ x : E, Tendsto (fun n => ENNReal.ofReal (u n x)) atTop
      (𝓝 (ENNReal.ofReal (‖x‖ ^ 2 / 2))) := by
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
    simp [u, min_eq_left hn]
  have hfat : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 / 2) ∂P) ≤ S := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) atTop ∂P :=
        lintegral_congr fun x => (hlim x).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂P) atTop :=
        lintegral_liminf_le' (fun n => (ENNReal.measurable_ofReal.comp (hp n).1).aemeasurable)
      _ ≤ S := liminf_le_of_frequently_le' (Eventually.of_forall hle).frequently
  have hhalf : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 / 2) ∂P) = ∞ := by
    have he : ∀ x : E, ENNReal.ofReal (‖x‖ ^ 2 / 2) = (2 : ℝ≥0∞)⁻¹ * ‖x‖ₑ ^ 2 := by
      intro x
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [he]
    rw [lintegral_const_mul _ (by fun_prop), hmoment]
    simp
  have hS : S = ∞ := top_unique (by simpa only [hhalf] using hfat)
  have hW : quadTransportCost P (Measure.dirac 0) = ∞ := by
    apply top_unique
    rw [← hS]
    exact iSup_isBoundedQuadCostPair_le_quadTransportCost
  exact ⟨hW, hW.trans hS.symm⟩

/-- A fully discharged infinite-cost example: the dyadic heavy-tailed law has no finite
second moment, and transport to `δ₀` satisfies bounded-potential duality with value `∞`. -/
theorem quadTransportCost_dirac_dyadic_duality :
    quadTransportCost dyadicHeavyTailLaw (Measure.dirac 0) = ∞ ∧
    quadTransportCost dyadicHeavyTailLaw (Measure.dirac 0) =
      ⨆ (u : ℝ → ℝ) (v : ℝ → ℝ) (_ : IsBoundedQuadCostPair ℝ u v),
        ENNReal.ofReal (∫ x, u x ∂dyadicHeavyTailLaw + ∫ y, v y ∂Measure.dirac 0) :=
  quadTransportCost_dirac_duality_of_not_memLp dyadicHeavyTailLaw
    not_memLp_two_dyadicHeavyTailLaw

end EmpiricalProcess.DelBarrioLoubes
