/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.CdfDensity
import EmpiricalProcess.Literature.CubeRootMaxScorePrimitiveLaw
import EmpiricalProcess.Literature.CubeRootMaxScoreCDFVersions

/-!
# Nonnegative canonical densities of actual index kernels

Cattaneo, Jansson and Nagasawa (2020), Section 4.1, pp. 2211-2212, and
supplement Condition MS(ii), p. 14. These local measure-theoretic ingredients
derive a nonnegative canonical density from the actual C1 index CDF. Joint
measurability is constructed on one full feature set, with equality for every
index value there. Strict positivity of the canonical derivative is unnecessary.
A separate positive Radon-Nikodym representation implies domination of Lebesgue
measure by the same index law. This domination does not identify arbitrary
Radon-Nikodym density values on a data-dependent boundary graph.
-/

namespace EmpiricalProcess.CubeRoot.NonnegativeCDF

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E]

private theorem exists_measurable_good_features {Q : Measure E} {p : E → Prop}
    (hp : ∀ᵐ v ∂Q, p v) :
    ∃ A : Set E, MeasurableSet A ∧ Q Aᶜ = 0 ∧ ∀ v ∈ A, p v := by
  have hn : Q {v | ¬p v} = 0 := by simpa only [ae_iff] using hp
  refine ⟨(toMeasurable Q {v | ¬p v})ᶜ,
    (measurableSet_toMeasurable Q _).compl, ?_, ?_⟩
  · simpa only [compl_compl, measure_toMeasurable] using hn
  · intro v hv
    by_contra hn'
    exact hv (subset_toMeasurable Q {v | ¬p v} hn')

private theorem tendsto_forward_cdf_quotient {F : ℝ → ℝ} {D t : ℝ}
    (h : HasDerivAt F D t) :
    Tendsto (fun n : ℕ ↦ (F (t + 1 / ((n : ℝ) + 1)) - F t) /
      (1 / ((n : ℝ) + 1))) atTop (𝓝 D) := by
  have hδ : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n ↦ by
        change (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity)
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    h.tendsto_slope_zero_right.comp hδ

private theorem exists_featurewise_measurable_limit {Q : Measure E} {p : E → Prop}
    (hp : ∀ᵐ v ∂Q, p v) (g : E → ℝ → ℝ) (q : ℕ → E × ℝ → ℝ)
    (hqm : ∀ n, Measurable (q n))
    (hlim : ∀ v, p v → ∀ t, Tendsto (fun n ↦ q n (v, t)) atTop (𝓝 (g v t))) :
    ∃ (A : Set E) (f : E → ℝ → ℝ), MeasurableSet A ∧ Q Aᶜ = 0 ∧
      (∀ v ∈ A, p v) ∧ Measurable (Function.uncurry f) ∧
      (∀ v ∈ A, ∀ t, f v t = g v t) ∧ (∀ v ∉ A, ∀ t, f v t = 0) := by
  classical
  obtain ⟨A, hA, hAQ, hAp⟩ := exists_measurable_good_features hp
  let f : E → ℝ → ℝ := fun v t ↦ if v ∈ A then g v t else 0
  let qA : ℕ → E × ℝ → ℝ := fun n z ↦ if z.1 ∈ A then q n z else 0
  have hqA : ∀ n, Measurable (qA n) := fun n ↦
    Measurable.ite (hA.preimage measurable_fst) (hqm n) measurable_const
  have hfm : Measurable (Function.uncurry f) := by
    apply measurable_of_tendsto_metrizable hqA
    apply tendsto_pi_nhds.mpr
    intro z
    by_cases hz : z.1 ∈ A
    · simpa only [qA, f, Function.uncurry_def, ite_eq_left hz] using
        hlim z.1 (hAp z.1 hz) z.2
    · simpa only [qA, f, Function.uncurry_def, ite_eq_right hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  refine ⟨A, f, hA, hAQ, hAp, hfm, ?_, ?_⟩
  · intro v hv t
    change (if v ∈ A then g v t else 0) = g v t
    exact ite_eq_left hv
  · intro v hv t
    change (if v ∈ A then g v t else 0) = 0
    exact ite_eq_right hv

/-- A common upper derivative bound and C1 regularity of the actual index CDF
yield a jointly measurable, nonnegative density, with an ALL-t identity on one
full feature set. Actual law equality, proper L1 and both normalizations are
derived, rather than assumed. This is a local ingredient for Cattaneo, Jansson
and Nagasawa (2020), supplement Condition MS(ii), p. 14; strict positivity of
the canonical derivative is not needed for these density conclusions. -/
theorem exists_nonnegative_indexDensity_of_cdf (Q : Measure E)
    (eta : Kernel E ℝ) [IsMarkovKernel eta] {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, deriv (cdf (eta v)) t ≤ B) :
    ∃ (A : Set E) (f : E → ℝ → ℝ), MeasurableSet A ∧ Q Aᶜ = 0 ∧
      Measurable (Function.uncurry f) ∧
      (∀ v ∈ A, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ v ∉ A, ∀ t, f v t = 0) ∧ (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, Continuous (f v) ∧
        eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t)) ∧
        Integrable (f v) volume ∧ (∫ t, f v t ∂volume) = 1 ∧
        (∫⁻ t, ENNReal.ofReal (f v t) ∂volume) = 1) := by
  let q : ℕ → E × ℝ → ℝ := fun n z ↦
    (MSPrimitive.kernelCDF eta z.1 (z.2 + 1 / ((n : ℝ) + 1)) -
      MSPrimitive.kernelCDF eta z.1 z.2) / (1 / ((n : ℝ) + 1))
  have hqm : ∀ n, Measurable (q n) := fun n ↦
    (((MSPrimitive.measurable_kernelCDF eta).comp (measurable_fst.prodMk
      (measurable_snd.add_const (1 / ((n : ℝ) + 1))))).sub
        (MSPrimitive.measurable_kernelCDF eta)).div_const _
  obtain ⟨A, f, hA, hAQ, hAp, hfm, heq, hzero⟩ :=
    exists_featurewise_measurable_limit hreg (fun v t ↦ deriv (cdf (eta v)) t) q hqm
      (fun v hv t ↦ by
        have hd : HasDerivAt (cdf (eta v)) (deriv (cdf (eta v)) t) t :=
          ((hv.1.differentiable (by norm_num)) t).hasDerivAt
        simpa only [q, MSPrimitive.kernelCDF] using tendsto_forward_cdf_quotient hd)
  have hAae : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  refine ⟨A, f, hA, hAQ, hfm, heq, hzero, ?_, ?_⟩
  · intro v t
    by_cases hv : v ∈ A
    · rw [heq v hv t]
      exact ⟨(monotone_cdf (eta v)).deriv_nonneg, (hAp v hv).2 t⟩
    · rw [hzero v hv t]
      exact ⟨le_rfl, hB⟩
  · filter_upwards [hAae] with v hv
    rw [show f v = deriv (cdf (eta v)) from funext (heq v hv)]
    have hc : ContDiff ℝ 1 (cdf (eta v)) := (hAp v hv).1
    exact ⟨hc.continuous_deriv_one, measure_eq_withDensity_deriv_cdf hc,
      integrable_deriv_cdf hc, integral_deriv_cdf hc, lintegral_ofReal_deriv_cdf hc⟩

/-- A positive-almost-everywhere Radon-Nikodym representation forces Lebesgue
measure to be dominated by the SAME actual index law. This local transport
ingredient for Cattaneo, Jansson and Nagasawa (2020), supplement MS(ii), p. 14,
uses only the representation and almost-everywhere nonvanishing; it makes no
claim that an arbitrary density version agrees on a boundary graph. -/
theorem ae_volume_absolutelyContinuous_of_positiveRN (Q : Measure E)
    (eta : Kernel E ℝ)
    (hRN : ∀ᵐ v ∂Q, ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      eta v = volume.withDensity r ∧ ∀ᵐ t ∂volume, r t ≠ 0) :
    ∀ᵐ v ∂Q, volume ≪ eta v := by
  filter_upwards [hRN] with v hv
  obtain ⟨r, hr, heq, hpos⟩ := hv
  rw [heq]
  exact withDensity_absolutelyContinuous' hr hpos


private theorem cdf_eq_of_rationals {f : ℝ → ℝ} (μ : Measure ℝ)
    (hf : ∀ u, ContinuousWithinAt f (Ici u) u)
    (hq : ∀ q : ℚ, f q = cdf μ q) (u : ℝ) : f u = cdf μ u := by
  obtain ⟨q, _, hqgt, hqt⟩ := Real.exists_seq_rat_strictAnti_tendsto u
  have ht : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝[Ici u] u) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqt, Eventually.of_forall fun n ↦ (hqgt n).le⟩
  have ha := (hf u).tendsto.comp ht
  have hb := ((cdf μ).right_continuous u).tendsto.comp ht
  have he : (fun n ↦ f (q n)) = (fun n ↦ cdf μ (q n)) := funext fun n ↦ hq (q n)
  simp only [Function.comp_def] at ha hb
  rw [he] at ha
  exact tendsto_nhds_unique ha hb

private theorem source_cdf_index_bound {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {Ct : ℝ} (hb : ∀ p, |fderiv ℝ F p (0, 1)| ≤ Ct) (u t s : ℝ) :
    |F (u, t) - F (u, s)| ≤ Ct * |t - s| := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x ↦ F (u, x))
      (fderiv ℝ F (u, x) (0, 1)) x := by
    intro x
    have hp : HasDerivAt (fun y : ℝ ↦ (u, y)) (0, 1) x :=
      (hasDerivAt_const x u).prodMk (hasDerivAt_id x)
    exact ((hF.differentiable (by norm_num)) (u, x)).hasFDerivAt.comp_hasDerivAt x hp
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (f := fun x ↦ F (u, x))
    (f' := fun x ↦ fderiv ℝ F (u, x) (0, 1))
    (fun x _ ↦ (hd x).hasDerivWithinAt)
    (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hb (u, x))
    convex_univ (mem_univ s) (mem_univ t)
  simpa only [Real.norm_eq_abs] using he

/-- A source-given C1 index CDF with a common upper derivative bound needs
only rational feature-almost-everywhere agreement with the actual Markov
kernel. ALL-t equality, monotonicity, both tails, a nonnegative canonical
density and its proper normalization are derived on the same feature law.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), supplement
MS(ii), p. 14; no ALL-t strict positivity is required. -/
theorem exists_nonnegative_indexDensity_of_givenCDF (Q : Measure E)
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (J : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (J v) ∧ ∀ t, deriv (J v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, J v q = cdf (eta v) q) :
    ∃ (A : Set E) (f : E → ℝ → ℝ), MeasurableSet A ∧ Q Aᶜ = 0 ∧
      Measurable (Function.uncurry f) ∧
      (∀ v ∈ A, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ v ∉ A, ∀ t, f v t = 0) ∧ (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, Continuous (f v) ∧
        eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t)) ∧
        Integrable (f v) volume ∧ (∫ t, f v t ∂volume) = 1 ∧
        (∫⁻ t, ENNReal.ofReal (f v t) ∂volume) = 1) ∧
      ∀ᵐ v ∂Q, v ∈ A ∧ (∀ t, J v t = cdf (eta v) t) ∧ Monotone (J v) ∧
        Tendsto (J v) atBot (𝓝 0) ∧ Tendsto (J v) atTop (𝓝 1) ∧
        ∀ t, f v t = deriv (J v) t := by
  have hrat : ∀ᵐ v ∂Q, ∀ q : ℚ, J v q = cdf (eta v) q := ae_all_iff.mpr hagree
  have heq : ∀ᵐ v ∂Q, J v = (cdf (eta v) : ℝ → ℝ) := by
    filter_upwards [hreg, hrat] with v hv hq
    apply funext
    intro t
    exact cdf_eq_of_rationals (eta v)
      (fun u ↦ hv.1.continuous.continuousAt.continuousWithinAt) hq t
  have hActual : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, deriv (cdf (eta v)) t ≤ B := by
    filter_upwards [hreg, heq] with v hv he
    rwa [he] at hv
  obtain ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hproper⟩ :=
    exists_nonnegative_indexDensity_of_cdf Q eta hB hActual
  have hAAE : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  refine ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hproper, ?_⟩
  filter_upwards [heq, hAAE] with v he hv
  refine ⟨hv, fun t ↦ congrFun he t, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact monotone_cdf (eta v)
  · rw [he]
    exact tendsto_cdf_atBot (eta v)
  · rw [he]
    exact tendsto_cdf_atTop (eta v)
  · intro t
    rw [he]
    exact hcanon v hv t

/-- Rational regressor-almost-everywhere CDF agreement gives ALL thresholds
on one Lebesgue-full index set within one Q-full feature event. The required
domination is a property of the actual laws, without positivity of a selected
canonical derivative. Local version ingredient for Cattaneo, Jansson and
Nagasawa (2020), supplement Condition MS(i)-(ii), pp. 14-15. -/
theorem ae_cdf_agreement_of_domination (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ)
    (hDom : ∀ᵐ v ∂Q, volume ≪ eta v)
    (hRight : ∀ᵐ v ∂Q, ∀ t u, ContinuousWithinAt (fun x ↦ F v (x, t)) (Ici u) u)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q) :
    ∀ᵐ v ∂Q, ∀ᵐ t ∂volume, ∀ u : ℝ, F v (u, t) = cdf (k (v, t)) u := by
  have hrat : ∀ᵐ v ∂Q, ∀ q : ℚ, ∀ᵐ t ∂eta v,
      F v (q, t) = cdf (k (v, t)) q :=
    ae_all_iff.mpr fun q ↦ Measure.ae_ae_of_ae_compProd (hAgree q)
  filter_upwards [hDom, hRight, hrat] with v hd hr ha
  have ht : ∀ᵐ t ∂eta v, ∀ q : ℚ, F v (q, t) = cdf (k (v, t)) q :=
    ae_all_iff.mpr ha
  have hv : ∀ᵐ t ∂volume, ∀ q : ℚ, F v (q, t) = cdf (k (v, t)) q := hd.ae_le ht
  exact hv.mono fun t h u ↦ cdf_eq_of_rationals (k (v, t)) (hr t) h u

/-- Actual CDF agreement on dense proper index slices, together with the common
index-direction derivative bound, derives normalized probability slices at
EVERY index. Tail normalization is not inferred from pointwise continuity
alone. Local source-version ingredient for Cattaneo, Jansson and Nagasawa
(2020), supplement Condition MS(i)-(ii), pp. 14-15. -/
theorem ae_stieltjes_slices_of_domination (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hDom : ∀ᵐ v ∂Q, volume ≪ eta v)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧
      ∀ p, |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q) :
    ∀ᵐ v ∂Q, ∀ t, ∃ G : StieltjesFunction ℝ, (∀ u, G u = F v (u, t)) ∧
      Tendsto G atBot (𝓝 0) ∧ Tendsto G atTop (𝓝 1) ∧ IsProbabilityMeasure G.measure := by
  have hRight : ∀ᵐ v ∂Q, ∀ t u,
      ContinuousWithinAt (fun x ↦ F v (x, t)) (Ici u) u := by
    filter_upwards [hReg] with v hv t u
    have hc : Continuous (fun x : ℝ ↦ F v (x, t)) :=
      hv.1.continuous.comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt.continuousWithinAt
  have ha := ae_cdf_agreement_of_domination Q eta k F hDom hRight hAgree
  filter_upwards [ha, hRight, hReg] with v hv hr hreg t
  exact CDFVersions.exists_stieltjes_of_dense_cdf (Measure.dense_of_ae hv)
    (fun s hs ↦ ⟨k (v, s), inferInstance, fun u ↦ hs u⟩)
    hCt (source_cdf_index_bound hreg.1 hreg.2) hr t

private noncomputable def windowCDF (k : Kernel (E × ℝ) ℝ)
    (δ : ℝ) (p : E × ℝ × ℝ) : ℝ :=
  (∫ s in Ioo (p.2.2 - δ) (p.2.2 + δ), cdf (k (p.1, s)) p.2.1) / (2 * δ)

private theorem integrable_cdf_window (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (v : E) (u a b : ℝ) :
    IntegrableOn (fun s ↦ cdf (k (v, s)) u) (Ioo a b) := by
  have hm : Measurable (fun s : ℝ ↦ cdf (k (v, s)) u) := by
    have hkr : Measurable (fun p : E × ℝ ↦ k p (Iic u)) :=
      Kernel.measurable_coe k measurableSet_Iic
    have hv : Measurable (fun s : ℝ => (v, s)) := measurable_prodMk_left
    simpa only [cdf_eq_real, measureReal_def, Function.comp_def] using
      hkr.ennreal_toReal.comp hv
  apply Measure.integrableOn_of_bounded (by simp only [Real.volume_Ioo]; finiteness)
    hm.aestronglyMeasurable
  exact Eventually.of_forall fun s ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _

private theorem windowCDF_set_measurable (δ : ℝ) :
    MeasurableSet {z : (E × ℝ × ℝ) × ℝ |
      z.1.2.2 - δ < z.2 ∧ z.2 < z.1.2.2 + δ} := by
  have ht : Measurable (fun z : (E × ℝ × ℝ) × ℝ ↦ z.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  exact (measurableSet_lt (ht.sub_const δ) measurable_snd).inter
    (measurableSet_lt measurable_snd (ht.add_const δ))

private theorem windowCDF_integrand_measurable (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] :
    Measurable (fun z : (E × ℝ × ℝ) × ℝ ↦ cdf (k (z.1.1, z.2)) z.1.2.1) := by
  have hp : Measurable (fun z : (E × ℝ × ℝ) × ℝ ↦ ((z.1.1, z.2), z.1.2.1)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  simpa only [MSPrimitive.kernelCDF, Function.comp_def] using!
    (MSPrimitive.measurable_kernelCDF k).comp hp

private theorem measurable_windowCDF (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (δ : ℝ) : Measurable (windowCDF k δ) := by
  let W : Set ((E × ℝ × ℝ) × ℝ) := {z | z.1.2.2 - δ < z.2 ∧ z.2 < z.1.2.2 + δ}
  have hW : MeasurableSet W := windowCDF_set_measurable δ
  have hm := windowCDF_integrand_measurable k
  have hi : StronglyMeasurable (fun p : E × ℝ × ℝ ↦ ∫ s : ℝ,
      W.indicator (fun z : (E × ℝ × ℝ) × ℝ ↦ cdf (k (z.1.1, z.2)) z.1.2.1) (p, s)) :=
    (hm.indicator hW).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have he : (fun p : E × ℝ × ℝ ↦ ∫ s : ℝ,
      W.indicator (fun z : (E × ℝ × ℝ) × ℝ ↦ cdf (k (z.1.1, z.2)) z.1.2.1) (p, s)) =
      fun p ↦ ∫ s in Ioo (p.2.2 - δ) (p.2.2 + δ), cdf (k (p.1, s)) p.2.1 := by
    funext p
    change (∫ s : ℝ, (Ioo (p.2.2 - δ) (p.2.2 + δ)).indicator
      (fun s ↦ cdf (k (p.1, s)) p.2.1) s) = _
    exact integral_indicator measurableSet_Ioo
  rw [he] at hi
  exact hi.measurable.div_const _

private theorem windowCDF_error (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (v : E) (F : ℝ → ℝ → ℝ) {Ct δ : ℝ} (hCt : 0 ≤ Ct) (hδ : 0 < δ)
    (hLip : ∀ u t s, |F u t - F u s| ≤ Ct * |t - s|)
    (hAgree : ∀ᵐ s ∂volume, ∀ u, F u s = cdf (k (v, s)) u) (u t : ℝ) :
    |windowCDF k δ (v, u, t) - F u t| ≤ Ct * δ := by
  let W := Ioo (t - δ) (t + δ)
  have hvol : volume.real W = 2 * δ := by
    rw [Real.volume_real_Ioo_of_le (by linarith : t - δ ≤ t + δ)]
    ring
  let : IsFiniteMeasure (volume.restrict W) :=
    ⟨by simp only [W]; finiteness⟩
  have hi := integrable_cdf_window k v u (t - δ) (t + δ)
  have hc : IntegrableOn (fun _ : ℝ ↦ F u t) W := integrable_const _
  have hb : ∀ᵐ s ∂volume.restrict W, ‖cdf (k (v, s)) u - F u t‖ ≤ Ct * δ := by
    filter_upwards [ae_restrict_of_ae hAgree, ae_restrict_mem measurableSet_Ioo] with s hs hw
    rw [← hs u, Real.norm_eq_abs, abs_sub_comm]
    have ha : |t - s| ≤ δ := by rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
    exact (hLip u t s).trans (mul_le_mul_of_nonneg_left ha hCt)
  have he := norm_setIntegral_le_of_norm_le_const_ae
    (by simp only [W, Real.volume_Ioo]; finiteness) hb
  rw [integral_sub hi hc, setIntegral_const, smul_eq_mul, hvol, Real.norm_eq_abs] at he
  change |(∫ s in W, cdf (k (v, s)) u) / (2 * δ) - F u t| ≤ Ct * δ
  have hnorm : (∫ s in W, cdf (k (v, s)) u) / (2 * δ) - F u t =
      ((∫ s in W, cdf (k (v, s)) u) - (2 * δ) * F u t) / (2 * δ) := by
    field_simp [ne_of_gt hδ]
  rw [hnorm, abs_div, abs_of_pos (by positivity : 0 < 2 * δ)]
  exact (div_le_iff₀ (by positivity : 0 < 2 * δ)).mpr (by nlinarith [he])

private theorem tendsto_windowCDF (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (v : E) (F : ℝ → ℝ → ℝ) {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hLip : ∀ u t s, |F u t - F u s| ≤ Ct * |t - s|)
    (hAgree : ∀ᵐ s ∂volume, ∀ u, F u s = cdf (k (v, s)) u) (u t : ℝ) :
    Tendsto (fun n : ℕ ↦ windowCDF k (1 / ((n : ℝ) + 1)) (v, u, t))
      atTop (𝓝 (F u t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Ct
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using ht)
  simpa only [Real.norm_eq_abs] using windowCDF_error k v F hCt
    (by positivity : 0 < 1 / ((n : ℝ) + 1)) hLip hAgree u t

/-- Proper moving-window integrals of the actual error-kernel CDF construct
a globally jointly measurable version, preserving EVERY (u,t) on a single
full feature set. A proper CDF is used off that set. Measurability of the
source-given smooth field is derived, not supplied. Local ingredient for
Cattaneo, Jansson and Nagasawa (2020), supplement MS(i)-(ii), pp. 14-15. -/
theorem exists_measurable_cdf_of_domination (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hDom : ∀ᵐ v ∂Q, volume ≪ eta v)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧
      ∀ p, |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q) :
    ∃ (A : Set E) (Fh : E → ℝ × ℝ → ℝ), MeasurableSet A ∧ Q Aᶜ = 0 ∧
      Measurable (Function.uncurry Fh) ∧
      (∀ v ∈ A, ∀ p, Fh v p = F v p) ∧
      (∀ v ∉ A, ∀ p, Fh v p = cdf (Measure.dirac (0 : ℝ)) p.1) ∧
      ∀ v t, ∃ G : StieltjesFunction ℝ, (∀ u, G u = Fh v (u, t)) ∧
        Tendsto G atBot (𝓝 0) ∧ Tendsto G atTop (𝓝 1) ∧ IsProbabilityMeasure G.measure := by
  classical
  have hRight : ∀ᵐ v ∂Q, ∀ t u,
      ContinuousWithinAt (fun x ↦ F v (x, t)) (Ici u) u := by
    filter_upwards [hReg] with v hv t u
    have hc : Continuous (fun x : ℝ ↦ F v (x, t)) :=
      hv.1.continuous.comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt.continuousWithinAt
  have ha := ae_cdf_agreement_of_domination Q eta k F hDom hRight hAgree
  have hs := ae_stieltjes_slices_of_domination Q eta k F hCt hDom hReg hAgree
  obtain ⟨A, hA, hAQ, hAp⟩ := exists_measurable_good_features (hReg.and (ha.and hs))
  let Fh : E → ℝ × ℝ → ℝ := fun v p ↦
    if v ∈ A then F v p else cdf (Measure.dirac (0 : ℝ)) p.1
  let q : ℕ → E × ℝ × ℝ → ℝ := fun n p ↦ if p.1 ∈ A then
    windowCDF k (1 / ((n : ℝ) + 1)) p else cdf (Measure.dirac (0 : ℝ)) p.2.1
  have hqm : ∀ n, Measurable (q n) := fun n ↦
    Measurable.ite (hA.preimage measurable_fst) (measurable_windowCDF k _)
      ((monotone_cdf (Measure.dirac (0 : ℝ))).measurable.comp
        (measurable_fst.comp measurable_snd))
  have hFm : Measurable (Function.uncurry Fh) := by
    apply measurable_of_tendsto_metrizable hqm
    apply tendsto_pi_nhds.mpr
    intro p
    by_cases hv : p.1 ∈ A
    · have hg := hAp p.1 hv
      simpa only [q, Fh, Function.uncurry_def, ite_eq_left hv] using
        tendsto_windowCDF k p.1 (fun u t ↦ F p.1 (u, t)) hCt
          (source_cdf_index_bound hg.1.1 hg.1.2) hg.2.1 p.2.1 p.2.2
    · simpa only [q, Fh, Function.uncurry_def, ite_eq_right hv] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ cdf (Measure.dirac (0 : ℝ)) p.2.1)
          atTop (𝓝 (cdf (Measure.dirac (0 : ℝ)) p.2.1)))
  refine ⟨A, Fh, hA, hAQ, hFm, ?_, ?_, ?_⟩
  · intro v hv p
    exact ite_eq_left hv
  · intro v hv p
    exact ite_eq_right hv
  · intro v t
    by_cases hv : v ∈ A
    · simpa only [Fh, ite_eq_left hv] using (hAp v hv).2.2 t
    · refine ⟨cdf (Measure.dirac (0 : ℝ)), ?_, tendsto_cdf_atBot _,
        tendsto_cdf_atTop _, inferInstance⟩
      intro u
      exact (ite_eq_right hv).symm

/-- The smooth source CDF and actual-law domination derive a regular Markov
error-kernel version with ALL-(u,t) featurewise agreement and equality of
entire latent laws. Neither canonical-density strict positivity nor a
desired version or kernel-law identity is an input. Local selected-version
implication for Cattaneo, Jansson and Nagasawa (2020), supplement pp. 14-15. -/
theorem exists_regular_errorKernel_of_domination (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) {Cu Ct : ℝ} (hCt : 0 ≤ Ct)
    (hDom : ∀ᵐ v ∂Q, volume ≪ eta v)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∀ p,
      |fderiv ℝ (F v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q) :
    ∃ kh : Kernel (E × ℝ) ℝ, IsMarkovKernel kh ∧ kh =ᵐ[Q ⊗ₘ eta] k ∧
      (∀ᵐ v ∂Q, ∀ u t, cdf (kh (v, t)) u = F v (u, t)) ∧
      (∀ᵐ v ∂Q, ContDiff ℝ 1 (MSPrimitive.errorCDF kh v) ∧ ∀ p,
        |fderiv ℝ (MSPrimitive.errorCDF kh v) p (1, 0)| ≤ Cu ∧
          |fderiv ℝ (MSPrimitive.errorCDF kh v) p (0, 1)| ≤ Ct) ∧
      MSPrimitive.latentLaw Q eta kh = MSPrimitive.latentLaw Q eta k := by
  obtain ⟨A, Fh, hA, hAQ, hFhm, hFheq, _, hSlices⟩ :=
    exists_measurable_cdf_of_domination Q eta k F hCt hDom
      (hReg.mono fun v hv ↦ ⟨hv.1, fun p ↦ (hv.2 p).2⟩) hAgree
  obtain ⟨kh, hkh, hCDF⟩ := CDFVersions.exists_markov_of_measurable_cdf Fh hFhm hSlices
  let : IsMarkovKernel kh := hkh
  have hAae : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  have hAv := Measure.ae_compProd_of_ae_fst eta hA hAae
  have heq : kh =ᵐ[Q ⊗ₘ eta] k := by
    apply CDFVersions.ae_kernel_eq_of_rational_cdf
    intro q
    filter_upwards [hAv, hAgree q] with p hp hq
    rw [hCDF p.1 p.2 q, hFheq p.1 hp (q, p.2)]
    exact hq
  have hAll : ∀ᵐ v ∂Q, ∀ u t, cdf (kh (v, t)) u = F v (u, t) := by
    filter_upwards [hAae] with v hv u t
    rw [hCDF, hFheq v hv]
  refine ⟨kh, hkh, heq, hAll, ?_, Measure.compProd_congr heq⟩
  filter_upwards [hAll, hReg] with v hv hr
  have he : MSPrimitive.errorCDF kh v = F v := funext fun p ↦ hv p.1 p.2
  simpa only [he] using hr

private theorem cdf_half_of_median (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) (hl : (1 / 2 : ℝ≥0∞) ≤ μ (Iic 0))
    (hu : (1 / 2 : ℝ≥0∞) ≤ μ (Ici 0)) : cdf μ 0 = 1 / 2 := by
  have hz : μ {(0 : ℝ)} = 0 := by
    rw [← measure_cdf μ, StieltjesFunction.measure_singleton]
    rw [hc.continuousAt.continuousWithinAt.leftLim_eq]
    simp only [sub_self, ENNReal.ofReal_zero]
  have he : μ.real (Iio 0) = μ.real (Iic 0) :=
    congrArg ENNReal.toReal (measure_congr (Iio_ae_eq_Iic' hz))
  have hlr : (1 / 2 : ℝ) ≤ μ.real (Iic 0) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hl
    norm_num at h
    exact h
  have hur : (1 / 2 : ℝ) ≤ μ.real (Ici 0) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hu
    norm_num at h
    exact h
  have hs := probReal_add_probReal_compl (μ := μ) (s := Iio (0 : ℝ)) measurableSet_Iio
  rw [compl_Iio] at hs
  have hcdf := cdf_eq_real μ 0
  linarith

/-- Actual regressor-almost-everywhere median zero extends to EVERY index
under one Q-full feature event, using actual-law domination, atomless CDF
continuity and index continuity. No uncountable null union or arbitrary
density point evaluation is used. Local ingredient for Cattaneo, Jansson
and Nagasawa (2020), supplement Condition MS, pp. 14-15. -/
theorem ae_median_line_of_domination (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k]
    (hDom : ∀ᵐ v ∂Q, volume ≪ eta v)
    (hcu : ∀ᵐ v ∂Q, ∀ t, Continuous (cdf (k (v, t))))
    (hct : ∀ᵐ v ∂Q, Continuous (fun t ↦ cdf (k (v, t)) 0))
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0)) :
    ∀ᵐ v ∂Q, ∀ t, cdf (k (v, t)) 0 = 1 / 2 := by
  have hm := Measure.ae_ae_of_ae_compProd hmed
  filter_upwards [hDom, hcu, hct, hm] with v hd hu ht hm'
  have hη : ∀ᵐ t ∂eta v, cdf (k (v, t)) 0 = 1 / 2 :=
    hm'.mono fun t h ↦ cdf_half_of_median (k (v, t)) (hu t) h.1 h.2
  have hvol : ∀ᵐ t ∂volume, cdf (k (v, t)) 0 = 1 / 2 := hd.ae_le hη
  exact congrFun (Measure.eq_of_ae_eq hvol ht continuous_const)

/-- A positive-almost-everywhere RN representation discharges actual-law
domination in the regular-kernel construction, even if the smooth canonical
index derivative has zeros. ALL-(u,t), latent-law and ALL-t median-line
conclusions are derived for the same kernel. Local version implication for
Cattaneo, Jansson and Nagasawa
(2020), supplement Condition MS(i)-(ii), pp. 14-15; arbitrary RN boundary
values are not identified by this law-level transport. -/
theorem exists_regular_errorKernel_of_positiveRN (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) {Cu Ct : ℝ} (hCt : 0 ≤ Ct)
    (hRN : ∀ᵐ v ∂Q, ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      eta v = volume.withDensity r ∧ ∀ᵐ t ∂volume, r t ≠ 0)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∀ p,
      |fderiv ℝ (F v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0)) :
    ∃ kh : Kernel (E × ℝ) ℝ, IsMarkovKernel kh ∧ kh =ᵐ[Q ⊗ₘ eta] k ∧
      (∀ᵐ v ∂Q, ∀ u t, cdf (kh (v, t)) u = F v (u, t)) ∧
      (∀ᵐ v ∂Q, ContDiff ℝ 1 (MSPrimitive.errorCDF kh v) ∧ ∀ p,
        |fderiv ℝ (MSPrimitive.errorCDF kh v) p (1, 0)| ≤ Cu ∧
          |fderiv ℝ (MSPrimitive.errorCDF kh v) p (0, 1)| ≤ Ct) ∧
      MSPrimitive.latentLaw Q eta kh = MSPrimitive.latentLaw Q eta k ∧
      (∀ᵐ v ∂Q, ∀ t, cdf (kh (v, t)) 0 = 1 / 2) := by
  have hDom := ae_volume_absolutelyContinuous_of_positiveRN Q eta hRN
  obtain ⟨kh, hkh, heq, hAll, hError, hLat⟩ :=
    exists_regular_errorKernel_of_domination Q eta k F hCt hDom hReg hAgree
  let : IsMarkovKernel kh := hkh
  have hmedh : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ kh p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ kh p (Ici 0) := by
    filter_upwards [heq, hmed] with p hp hm
    simpa only [hp] using hm
  have hcu : ∀ᵐ v ∂Q, ∀ t, Continuous (cdf (kh (v, t))) := by
    filter_upwards [hError] with v hv t
    change Continuous (fun u : ℝ ↦ MSPrimitive.errorCDF kh v (u, t))
    exact hv.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hct : ∀ᵐ v ∂Q, Continuous (fun t ↦ cdf (kh (v, t)) 0) := by
    filter_upwards [hError] with v hv
    change Continuous (fun t : ℝ ↦ MSPrimitive.errorCDF kh v (0, t))
    exact hv.1.continuous.comp (continuous_const.prodMk continuous_id)
  exact ⟨kh, hkh, heq, hAll, hError, hLat,
    ae_median_line_of_domination Q eta kh hDom hcu hct hmedh⟩

end EmpiricalProcess.CubeRoot.NonnegativeCDF
