/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScorePrimitiveLaw
import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regular source-CDF versions and exact kernel-law preservation

Cattaneo, Jansson and Nagasawa (2020), Section 4.1, pp. 2211–2212,
and supplement Condition MS, pp. 14–18. A source-given smooth conditional
CDF may agree with an arbitrary actual Markov kernel only almost everywhere
in the regressor. Uniform index-direction derivative bounds are needed to
preserve probability normalization at every index value. These are selected
version implications, not a full MS identification/rate/GP record, CMS or
optimality theorem. No source error is claimed.
-/

namespace EmpiricalProcess.CubeRoot.CDFVersions

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Real
open scoped ENNReal NNReal

private theorem exists_uniform_cdf_approx_of_dense {F : ℝ → ℝ → ℝ} {D : Set ℝ}
    (hD : Dense D)
    (hCDF : ∀ s ∈ D, ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ u, F u s = cdf μ u) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u t s, |F u t - F u s| ≤ L * |t - s|)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ u, |F u t - cdf μ u| ≤ ε := by
  obtain ⟨s, hs, hdist⟩ := Metric.mem_closure_iff.mp (hD t) (ε / (L + 1))
    (div_pos hε (by linarith))
  obtain ⟨μ, hμ, he⟩ := hCDF s hs
  refine ⟨μ, hμ, fun u ↦ ?_⟩
  have hnear : |t - s| < ε / (L + 1) := by
    simpa only [Real.dist_eq] using hdist
  have hb : L * |t - s| ≤ ε := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < L + 1)).mp hnear
    nlinarith [abs_nonneg (t - s)]
  have h := hLip u t s
  rw [he u] at h
  exact h.trans hb

private theorem monotone_of_uniform_cdf_approx {f : ℝ → ℝ}
    (hA : ∀ ε : ℝ, 0 < ε → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ u, |f u - cdf μ u| ≤ ε) : Monotone f := by
  intro u v huv
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨μ, _, hμ⟩ := hA (ε / 2) (half_pos hε)
  have hu := abs_le.mp (hμ u)
  have hv := abs_le.mp (hμ v)
  have hm := monotone_cdf μ huv
  linarith

private theorem tendsto_atBot_of_uniform_cdf_approx {f : ℝ → ℝ}
    (hA : ∀ ε : ℝ, 0 < ε → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ u, |f u - cdf μ u| ≤ ε) : Tendsto f atBot (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨μ, _, hμ⟩ := hA (ε / 2) (half_pos hε)
  have ht := Metric.tendsto_nhds.mp (tendsto_cdf_atBot μ) (ε / 2) (half_pos hε)
  filter_upwards [ht] with u hu
  have hb : dist (f u) (cdf μ u) ≤ ε / 2 := by
    simpa only [Real.dist_eq] using hμ u
  have htri := dist_triangle (f u) (cdf μ u) (0 : ℝ)
  linarith

private theorem tendsto_atTop_of_uniform_cdf_approx {f : ℝ → ℝ}
    (hA : ∀ ε : ℝ, 0 < ε → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ u, |f u - cdf μ u| ≤ ε) : Tendsto f atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨μ, _, hμ⟩ := hA (ε / 2) (half_pos hε)
  have ht := Metric.tendsto_nhds.mp (tendsto_cdf_atTop μ) (ε / 2) (half_pos hε)
  filter_upwards [ht] with u hu
  have hb : dist (f u) (cdf μ u) ≤ ε / 2 := by
    simpa only [Real.dist_eq] using hμ u
  have htri := dist_triangle (f u) (cdf μ u) (1 : ℝ)
  linarith

/-- Dense proper CDF slices and UNIFORM-IN-u index Lipschitz control give
proper probability CDF slices at EVERY index. Tail normalization is derived
by uniform epsilon approximation; mere joint continuity is not substituted.
This is the normalization implication for the selected-CDF version reading
of CJN (2020), supplement Condition MS(i), p. 14. -/
theorem exists_stieltjes_of_dense_cdf {F : ℝ → ℝ → ℝ} {D : Set ℝ}
    (hD : Dense D)
    (hCDF : ∀ s ∈ D, ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ u, F u s = cdf μ u) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u t s, |F u t - F u s| ≤ L * |t - s|)
    (hRight : ∀ t u, ContinuousWithinAt (fun x ↦ F x t) (Ici u) u) (t : ℝ) :
    ∃ G : StieltjesFunction ℝ, (∀ u, G u = F u t) ∧
      Tendsto G atBot (𝓝 0) ∧ Tendsto G atTop (𝓝 1) ∧ IsProbabilityMeasure G.measure := by
  have ha : ∀ ε : ℝ, 0 < ε → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ u, |F u t - cdf μ u| ≤ ε := fun ε hε ↦
    exists_uniform_cdf_approx_of_dense hD hCDF hL hLip t hε
  let G : StieltjesFunction ℝ :=
    { toFun := fun u ↦ F u t
      mono' := monotone_of_uniform_cdf_approx ha
      right_continuous' := hRight t }
  have hb : Tendsto G atBot (𝓝 0) := tendsto_atBot_of_uniform_cdf_approx ha
  have ht : Tendsto G atTop (𝓝 1) := tendsto_atTop_of_uniform_cdf_approx ha
  exact ⟨G, fun _ ↦ rfl, hb, ht, G.isProbabilityMeasure hb ht⟩

private theorem eq_cdf_of_rat {f : ℝ → ℝ} (μ : Measure ℝ)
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

private theorem abs_index_sub_le {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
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

section Alignment

variable {E : Type*} [MeasurableSpace E]

/-- Per-rational-threshold regressor-AE agreement yields ALL real thresholds
on ONE full-volume index set under ONE full-feature event. Positive selected
index density is a genuine primitive law contract, not a version conclusion.
CJN (2020), supplement Condition MS(i)–(ii), pp. 14–15. -/
theorem ae_forall_volume_cdf_agreement (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t)
    (hRight : ∀ᵐ v ∂Q, ∀ t u, ContinuousWithinAt (fun x ↦ F v (x, t)) (Ici u) u)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q) :
    ∀ᵐ v ∂Q, ∀ᵐ t ∂volume, ∀ u : ℝ, F v (u, t) = cdf (k (v, t)) u := by
  have hrat : ∀ᵐ v ∂Q, ∀ q : ℚ, ∀ᵐ t ∂eta v,
      F v (q, t) = cdf (k (v, t)) q :=
    ae_all_iff.mpr fun q ↦ Measure.ae_ae_of_ae_compProd (hAgree q)
  filter_upwards [hIndex, hRight, hrat] with v hi hr ha
  have ht : ∀ᵐ t ∂eta v, ∀ q : ℚ, F v (q, t) = cdf (k (v, t)) q :=
    ae_all_iff.mpr ha
  rw [hi.2.1] at ht
  have hfv : Measurable (fun t : ℝ ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) :=
    hi.1.continuous_deriv_one.measurable.ennreal_ofReal
  have hv : ∀ᵐ t ∂volume, ∀ q : ℚ, F v (q, t) = cdf (k (v, t)) q :=
    ((ae_withDensity_iff hfv).mp ht).mono fun t h ↦ h
      (ENNReal.ofReal_pos.mpr (hi.2.2 t)).ne'
  exact hv.mono fun t h u ↦ eq_cdf_of_rat (k (v, t)) (hr t) h u

/-- The source-given C1 CDF has proper probability slices at ALL index values
on one full-feature set. Countable rational agreement and actual positive
index density derive the dense proper slices used by normalization.
CJN (2020), supplement Condition MS(i)–(ii), pp. 14–15. -/
theorem ae_exists_stieltjes_of_kernel_agreement (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t)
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
  have ha := ae_forall_volume_cdf_agreement Q eta k F hIndex hRight hAgree
  filter_upwards [ha, hRight, hReg] with v hv hr hreg t
  exact exists_stieltjes_of_dense_cdf (Measure.dense_of_ae hv)
    (fun s hs ↦ ⟨k (v, s), inferInstance, fun u ↦ hs u⟩)
    hCt (abs_index_sub_le hreg.1 hreg.2) hr t

end Alignment

section Averages

variable {E : Type*} [MeasurableSpace E]

private noncomputable def localCDFAverage (k : Kernel (E × ℝ) ℝ)
    (δ : ℝ) (p : E × ℝ × ℝ) : ℝ :=
  (∫ s in Ioo (p.2.2 - δ) (p.2.2 + δ), cdf (k (p.1, s)) p.2.1) / (2 * δ)

private theorem integrableOn_kernelCDF_window (k : Kernel (E × ℝ) ℝ)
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

private theorem measurableSet_cdf_window (δ : ℝ) :
    MeasurableSet {z : (E × ℝ × ℝ) × ℝ |
      z.1.2.2 - δ < z.2 ∧ z.2 < z.1.2.2 + δ} := by
  have ht : Measurable (fun z : (E × ℝ × ℝ) × ℝ ↦ z.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  exact (measurableSet_lt (ht.sub_const δ) measurable_snd).inter
    (measurableSet_lt measurable_snd (ht.add_const δ))

private theorem measurable_window_cdf (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k] :
    Measurable (fun z : (E × ℝ × ℝ) × ℝ ↦ cdf (k (z.1.1, z.2)) z.1.2.1) := by
  have hp : Measurable (fun z : (E × ℝ × ℝ) × ℝ ↦ ((z.1.1, z.2), z.1.2.1)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  simpa only [MSPrimitive.kernelCDF, Function.comp_def] using!
    (MSPrimitive.measurable_kernelCDF k).comp hp

private theorem measurable_localCDFAverage (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (δ : ℝ) : Measurable (localCDFAverage k δ) := by
  let W : Set ((E × ℝ × ℝ) × ℝ) := {z | z.1.2.2 - δ < z.2 ∧ z.2 < z.1.2.2 + δ}
  have hW : MeasurableSet W := measurableSet_cdf_window δ
  have hm := measurable_window_cdf k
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

private theorem localCDFAverage_error (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (v : E) (F : ℝ → ℝ → ℝ) {Ct δ : ℝ} (hCt : 0 ≤ Ct) (hδ : 0 < δ)
    (hLip : ∀ u t s, |F u t - F u s| ≤ Ct * |t - s|)
    (hAgree : ∀ᵐ s ∂volume, ∀ u, F u s = cdf (k (v, s)) u) (u t : ℝ) :
    |localCDFAverage k δ (v, u, t) - F u t| ≤ Ct * δ := by
  let W := Ioo (t - δ) (t + δ)
  have hvol : volume.real W = 2 * δ := by
    rw [Real.volume_real_Ioo_of_le (by linarith : t - δ ≤ t + δ)]
    ring
  let : IsFiniteMeasure (volume.restrict W) :=
    ⟨by simp only [W]; finiteness⟩
  have hi := integrableOn_kernelCDF_window k v u (t - δ) (t + δ)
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
    field_simp
  rw [hnorm, abs_div, abs_of_pos (by positivity : 0 < 2 * δ)]
  exact (div_le_iff₀ (by positivity : 0 < 2 * δ)).mpr (by nlinarith [he])

end Averages

private theorem exists_full_measurable_feature_set {E : Type*} [MeasurableSpace E]
    {Q : Measure E} {p : E → Prop} (hp : ∀ᵐ v ∂Q, p v) :
    ∃ A : Set E, MeasurableSet A ∧ Q Aᶜ = 0 ∧ ∀ v ∈ A, p v := by
  have hn : Q {v | ¬p v} = 0 := by simpa only [ae_iff] using hp
  refine ⟨(toMeasurable Q {v | ¬p v})ᶜ,
    (measurableSet_toMeasurable Q _).compl, ?_, ?_⟩
  · simpa only [compl_compl, measure_toMeasurable] using hn
  · intro v hv
    by_contra hn'
    exact hv (subset_toMeasurable Q {v | ¬p v} hn')

section Repair

variable {E : Type*} [MeasurableSpace E]

private theorem tendsto_localCDFAverage (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (v : E) (F : ℝ → ℝ → ℝ) {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hLip : ∀ u t s, |F u t - F u s| ≤ Ct * |t - s|)
    (hAgree : ∀ᵐ s ∂volume, ∀ u, F u s = cdf (k (v, s)) u) (u t : ℝ) :
    Tendsto (fun n : ℕ ↦ localCDFAverage k (1 / ((n : ℝ) + 1)) (v, u, t))
      atTop (𝓝 (F u t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Ct
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using ht)
  simpa only [Real.norm_eq_abs] using localCDFAverage_error k v F hCt
    (by positivity : 0 < 1 / ((n : ℝ) + 1)) hLip hAgree u t

/-- A globally jointly measurable CDF version is DERIVED by proper finite
moving-window integrals of the ACTUAL kernel CDF. It preserves ALL(u,t) on
one measurable full-feature set and uses a proper CDF outside that set.
No product-AE point-evaluation repair or supplied F measurability is used.
CJN (2020), supplement Condition MS(i)–(ii), pp. 14–15. -/
theorem exists_measurable_cdf_version (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t)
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
  have ha := ae_forall_volume_cdf_agreement Q eta k F hIndex hRight hAgree
  have hs := ae_exists_stieltjes_of_kernel_agreement Q eta k F hCt hIndex hReg hAgree
  have hp := hReg.and (ha.and hs)
  obtain ⟨A, hA, hAQ, hAp⟩ := exists_full_measurable_feature_set hp
  let Fh : E → ℝ × ℝ → ℝ := fun v p ↦
    if v ∈ A then F v p else cdf (Measure.dirac (0 : ℝ)) p.1
  let q : ℕ → E × ℝ × ℝ → ℝ := fun n p ↦ if p.1 ∈ A then
    localCDFAverage k (1 / ((n : ℝ) + 1)) p else cdf (Measure.dirac (0 : ℝ)) p.2.1
  have hqm : ∀ n, Measurable (q n) := fun n ↦
    Measurable.ite (hA.preimage measurable_fst) (measurable_localCDFAverage k _)
      ((monotone_cdf (Measure.dirac (0 : ℝ))).measurable.comp (measurable_fst.comp measurable_snd))
  have hFm : Measurable (Function.uncurry Fh) := by
    apply measurable_of_tendsto_metrizable hqm
    apply tendsto_pi_nhds.mpr
    intro p
    by_cases hv : p.1 ∈ A
    · have hg := hAp p.1 hv
      simpa only [q, Fh, Function.uncurry_def, hv, ite_true] using
        tendsto_localCDFAverage k p.1 (fun u t ↦ F p.1 (u, t)) hCt
          (abs_index_sub_le hg.1.1 hg.1.2) hg.2.1 p.2.1 p.2.2
    · simpa only [q, Fh, Function.uncurry_def, hv, ite_false] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ cdf (Measure.dirac (0 : ℝ)) p.2.1)
          atTop (𝓝 (cdf (Measure.dirac (0 : ℝ)) p.2.1)))
  refine ⟨A, Fh, hA, hAQ, hFm, ?_, ?_, ?_⟩
  · intro v hv p
    simp only [Fh, hv, ite_true]
  · intro v hv p
    simp only [Fh, hv, ite_false]
  · intro v t
    by_cases hv : v ∈ A
    · simpa only [Fh, hv, ite_true] using (hAp v hv).2.2 t
    · refine ⟨cdf (Measure.dirac (0 : ℝ)), ?_, tendsto_cdf_atBot _,
        tendsto_cdf_atTop _, inferInstance⟩
      intro u
      simp only [Fh, hv, ite_false]

end Repair

section Kernel

variable {E : Type*} [MeasurableSpace E]

/-- A measurable family of derived proper Stieltjes CDF slices determines
an ACTUAL normalized Markov kernel. CDF equality is pointwise at every
parameter, not merely product-AE. This construction is the measure step
of the selected-version implication in CJN supplement MS(i), p. 14. -/
theorem exists_markov_of_measurable_cdf (F : E → ℝ × ℝ → ℝ)
    (hm : Measurable (Function.uncurry F))
    (hs : ∀ v t, ∃ G : StieltjesFunction ℝ, (∀ u, G u = F v (u, t)) ∧
      Tendsto G atBot (𝓝 0) ∧ Tendsto G atTop (𝓝 1) ∧ IsProbabilityMeasure G.measure) :
    ∃ k : Kernel (E × ℝ) ℝ, IsMarkovKernel k ∧ ∀ v t u, cdf (k (v, t)) u = F v (u, t) := by
  classical
  let S : E × ℝ → StieltjesFunction ℝ := fun p ↦ (hs p.1 p.2).choose
  have hS : ∀ p u, S p u = F p.1 (u, p.2) := fun p ↦ (hs p.1 p.2).choose_spec.1
  have hb : ∀ p, Tendsto (S p) atBot (𝓝 0) :=
    fun p ↦ (hs p.1 p.2).choose_spec.2.1
  have ht : ∀ p, Tendsto (S p) atTop (𝓝 1) :=
    fun p ↦ (hs p.1 p.2).choose_spec.2.2.1
  have hSm : ∀ u, Measurable (fun p : E × ℝ ↦ S p u) := by
    intro u
    simp_rw [hS]
    exact hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  let k : Kernel (E × ℝ) ℝ :=
    ⟨fun p ↦ (S p).measure, StieltjesFunction.measurable_measure hSm hb ht⟩
  have hk : IsMarkovKernel k := ⟨fun p ↦ (S p).isProbabilityMeasure (hb p) (ht p)⟩
  refine ⟨k, hk, fun v t u ↦ ?_⟩
  change cdf (S (v, t)).measure u = F v (u, t)
  rw [cdf_measure_stieltjesFunction (S (v, t)) (hb (v, t)) (ht (v, t))]
  exact hS (v, t) u

/-- Rational CDF agreement on one regressor-AE event identifies the ACTUAL
kernel measures. This is the law-uniqueness step, not a boundary-evaluation
claim about separate AE versions. CJN supplement Condition MS(i), p. 14. -/
theorem ae_kernel_eq_of_rational_cdf (ν : Measure (E × ℝ))
    (k l : Kernel (E × ℝ) ℝ) [IsMarkovKernel k] [IsMarkovKernel l]
    (h : ∀ q : ℚ, ∀ᵐ p ∂ν, cdf (k p) q = cdf (l p) q) : k =ᵐ[ν] l := by
  filter_upwards [ae_all_iff.mpr h] with p hp
  apply Measure.eq_of_cdf
  apply StieltjesFunction.ext
  intro u
  exact eq_cdf_of_rat (l p) (fun x ↦ (cdf (k p)).right_continuous x) hp u

end Kernel

section RegularKernel

variable {E : Type*} [MeasurableSpace E]

/-- A smooth source-given CDF with per-rational regressor-AE agreement yields
an ACTUAL regular Markov version, with ALL(u,t) featurewise agreement and
AE equality of entire kernel measures. Joint measurability, normalization,
and kernel equality are conclusions. CJN supplement MS(i)–(ii), pp. 14–15. -/
theorem exists_regular_errorKernel (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) {Cu Ct : ℝ} (hCt : 0 ≤ Ct)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t)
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
    exists_measurable_cdf_version Q eta k F hCt hIndex
      (hReg.mono fun v hv ↦ ⟨hv.1, fun p ↦ (hv.2 p).2⟩) hAgree
  obtain ⟨kh, hkh, hCDF⟩ := exists_markov_of_measurable_cdf Fh hFhm hSlices
  let : IsMarkovKernel kh := hkh
  have hAae : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  have hAv := Measure.ae_compProd_of_ae_fst eta hA hAae
  have heq : kh =ᵐ[Q ⊗ₘ eta] k := by
    apply ae_kernel_eq_of_rational_cdf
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

end RegularKernel

section SourcePrimitives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open MSPrimitive
open scoped RealInnerProductSpace

/-- Source-given smooth-CDF agreement DERIVES a regular actual kernel with
SAME observed law, then invokes the selected-kernel primitive constructor.
The returned response is the NEW regular field; equality of whole laws is
not used to evaluate a dirty old field at a null index boundary. No full MS
identification, estimator/rate, GP, CMS or optimality claim is made.
CJN (2020), Section 4.1 pp. 2211–2212 and supplement MS pp. 14–18. -/
theorem exists_source_primitives_of_givenCDF (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ)
    [IsMarkovKernel k] (F : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∀ p,
      |fderiv ℝ (F v) p (1, 0)| ≤ Cu ∧ |fderiv ℝ (F v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), F p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hM6 : Integrable (fun v : E ↦ ‖v‖ ^ 6) Q) :
    ∃ kh : Kernel (E × ℝ) ℝ, IsMarkovKernel kh ∧ kh =ᵐ[Q ⊗ₘ eta] k ∧
      (∀ᵐ v ∂Q, ∀ u t, cdf (kh (v, t)) u = F v (u, t)) ∧
      observedLaw Q eta kh θ0 = observedLaw Q eta k θ0 ∧
    let P := observedLaw Q eta k θ0
    ∃ (f : E → ℝ → ℝ) (d : E → ℝ),
      Measurable (Function.uncurry (response kh θ0)) ∧
      Measurable (Function.uncurry f) ∧ Measurable d ∧ 0 ≤ 2 * (Cu + Ct) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ᵐ v ∂Q, d v = 2 * fderiv ℝ (errorCDF kh v) (0, -⟪v, θ0⟫) (1, 0)) ∧
      HasMsCondDensity P f ∧
      HasSignedIndexDensity P (fun z ↦ boolSign z.1) (fun z ↦ z.2.1)
        (fun z ↦ z.2.2) (fun v t ↦ response kh θ0 v t * f v t) ∧
      (∀ v t, 0 ≤ f v t ∧ |f v t| ≤ B) ∧
      (∀ᵐ v ∂Q, ∀ t, 0 < f v t) ∧
      (∀ v t, |response kh θ0 v t * f v t| ≤ B) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
        response kh θ0 v (-⟪v, θ0⟫) = 0) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
        HasDerivAt (response kh θ0 v) (d v) (-⟪v, θ0⟫)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
        ContinuousAt (f v) (-⟪v, θ0⟫)) ∧
      (∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2), ∀ t,
        |response kh θ0 v t - response kh θ0 v (-⟪v, θ0⟫)| ≤
          2 * (Cu + Ct) * |t + ⟪v, θ0⟫|) ∧
      Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P := by
  obtain ⟨kh, hkh, heq, hAll, hError, hLat⟩ :=
    exists_regular_errorKernel Q eta k F hCt
      (hIndex.mono fun v hv ↦ ⟨hv.1, hv.2.1, fun t ↦ (hv.2.2 t).1⟩) hReg hAgree
  let : IsMarkovKernel kh := hkh
  have hObs : observedLaw Q eta kh θ0 = observedLaw Q eta k θ0 := by
    exact congrArg (fun μ : Measure ((E × ℝ) × ℝ) ↦ μ.map (observed θ0)) hLat
  have hmedh : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ kh p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ kh p (Ici 0) := by
    filter_upwards [heq, hmed] with p hp hm
    simpa only [hp] using hm
  have hout := MSPrimitive.exists_source_response_primitives Q eta kh θ0
    hB hCu hCt hIndex hError hmedh hM6
  rw [hObs] at hout
  exact ⟨kh, hkh, heq, hAll, hObs, hout⟩

end SourcePrimitives

end EmpiricalProcess.CubeRoot.CDFVersions
