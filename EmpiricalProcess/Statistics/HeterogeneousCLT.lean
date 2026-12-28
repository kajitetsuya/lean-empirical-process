/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.FiniteDimCLT
import EmpiricalProcess.Weak.ExtendedContinuousMapping
import EmpiricalProcess.Bootstrap.Exchangeable

/-!
# Finite combinations of heterogeneous samples

A finite-dimensional extension of van der Vaart and Wellner (2023), §3.8,
pp. 506–507. The common coordinates can be different linear contrasts of
each group's own scores. They are centered separately. Neither invertibility
nor positive limiting sample fractions are required.
-/

namespace EmpiricalProcess
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace

variable {J : Type*} [Fintype J] {k : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin k)

/-- Combining independent Gaussian limits with moving deterministic weights,
extending VW (2023), §3.8, pp. 506–507. Only independence within each row
is used. Zero limiting weights and singular covariances are allowed. -/
theorem tendstoInDistribution_weighted_gaussian
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] (Y : ∀ n, J → Ω n → V)
    (hY : ∀ n j, Measurable (Y n j)) (hi : ∀ n, iIndepFun (Y n) (μ n))
    {S : J → Matrix (Fin k) (Fin k) ℝ} (hS : ∀ j, (S j).PosSemidef)
    (hy : ∀ j, TendstoInDistribution (fun n => Y n j) atTop id μ
      (multivariateGaussian 0 (S j)))
    {w : ℕ → J → ℝ} {c : J → ℝ} (hw : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (c j))) :
    TendstoInDistribution (fun n ω => ∑ j, w n j • Y n j ω) atTop id μ
      (multivariateGaussian 0 (∑ j, c j ^ 2 • S j)) := by
  let Z (n : ℕ) (j : J) (ω : Ω n) := w n j • Y n j ω
  have hz (j : J) : TendstoInDistribution (fun n => Z n j) atTop
      (fun x : V => c j • x) μ (multivariateGaussian 0 (S j)) := by
    apply (weakConv_iff_tendstoInDistribution (μ := μ) (l := atTop)
      (μ' := multivariateGaussian 0 (S j)) (Z := fun x : V => c j • x)
      (fun n => (show Measurable (Z n j) from (hY n j).const_smul (w n j)))
      (measurable_id.const_smul (c j))).mp
    have hh := (weakConv_iff_tendstoInDistribution (μ := μ)
      (fun n => hY n j) measurable_id).mpr (hy j)
    rw [Measure.map_id] at hh
    refine weakConv_smul_const (Y := fun n _ => w n j) hh fun ε hε => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp (hw j) ε hε] with n hn
    simp [not_lt.mpr hn.le]
  have hm : ∀ n j, AEMeasurable (Z n j) (μ n) := fun n j => (hz j).forall_aemeasurable n
  have hi' (n : ℕ) : iIndepFun (Z n) (μ n) :=
    (hi n).comp (fun j x => w n j • x) fun j => measurable_id.const_smul (w n j)
  have hs j : (c j ^ 2 • S j).PosSemidef := (hS j).smul (sq_nonneg _)
  have hsum : (∑ j, c j ^ 2 • S j).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => hs j
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => Finset.aemeasurable_fun_sum _ fun j _ => hm n j) aemeasurable_id fun t => ?_
  have hlim := tendsto_finsetProd (Finset.univ : Finset J) fun j _ => (hz j).tendsto_charFun t
  have hchar : (∏ j, charFun ((multivariateGaussian (0 : V) (S j)).map
      (fun x => c j • x)) t) =
      charFun ((multivariateGaussian (0 : V) (∑ j, c j ^ 2 • S j)).map id) t := by
    rw [Measure.map_id, charFun_multivariateGaussian hsum]
    simp only [multivariateGaussian_map_const_smul (hS _), charFun_multivariateGaussian (hs _),
      inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [← Complex.exp_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum,
      Finset.sum_div, Finset.sum_neg_distrib]
  rw [← hchar]
  refine hlim.congr fun n => ?_
  rw [(hi' n).charFun_map_fun_sum_eq_prod (hm n), Finset.prod_apply]

/-- Weighted empirical vectors from independent groups on different spaces
(VW 2023, §3.8, pp. 506–507). Each score coordinate can be any fixed
measurable transformation with finite second moment.
The sample sizes need only tend to infinity separately. -/
theorem tendstoInDistribution_heterogeneous_empiricalVec
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : J → Type*} [∀ j, MeasurableSpace (D j)] (X : ∀ j, ℕ → Ω → D j)
    (hX : ∀ j i, Measurable (X j i)) (hgroup : iIndepFun (fun j ω i => X j i ω) μ)
    (hi : ∀ j, iIndepFun (X j) μ) (hid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ)
    (f : ∀ j, Fin k → D j → ℝ) (hf : ∀ j l, Measurable (f j l))
    (h2 : ∀ j l, MemLp (f j l ∘ X j 0) 2 μ)
    {m : ℕ → J → ℕ} (hm : ∀ j, Tendsto (fun n => m n j) atTop atTop)
    {w : ℕ → J → ℝ} {c : J → ℝ} (hw : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (c j))) :
    TendstoInDistribution
      (fun n ω => ∑ j, w n j • empiricalVec μ (X j) (f j) (m n j) ω)
      atTop id (fun _ => μ)
      (multivariateGaussian 0 (∑ j, c j ^ 2 • empiricalCovMatrix μ (X j) (f j))) := by
  let Y n j := empiricalVec μ (X j) (f j) (m n j)
  have hind (n : ℕ) : iIndepFun (Y n) μ := by
    let T (j : J) (x : ℕ → D j) : V := WithLp.toLp 2 fun l =>
      (Real.sqrt (m n j))⁻¹ * (∑ i ∈ Finset.range (m n j), f j l (x i) -
        m n j * ∫ ω, f j l (X j 0 ω) ∂μ)
    have hT (j : J) : Measurable (T j) := by
      exact (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp (measurable_pi_iff.2 fun l =>
        (Finset.measurable_fun_sum _ fun i _ => (hf j l).comp (measurable_pi_apply i)).sub_const _
          |>.const_mul _)
    exact hgroup.comp T hT
  refine tendstoInDistribution_weighted_gaussian (Ω := fun _ => Ω) (μ := fun _ => μ) Y
    (fun n j => measurable_empiricalVec (μ := μ) (hX j) (hf j) (m n j)) hind
    (S := fun j => empiricalCovMatrix μ (X j) (f j))
    (fun j => posSemidef_empiricalCovMatrix (h2 j)) ?_ hw
  intro j
  have h := tendstoInDistribution_empiricalVec (hf j) (h2 j) (hi j) (hid j)
  exact ⟨fun n => (measurable_empiricalVec (μ := μ) (hX j) (hf j) (m n j)).aemeasurable,
    h.aemeasurable_limit, h.tendsto.comp (hm j)⟩

end EmpiricalProcess
