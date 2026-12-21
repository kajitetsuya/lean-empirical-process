/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KendallProcessAtomsRefined
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Orthant continuity on the graph of the distribution function

For a finite law, convergence of both a point and its joint distribution function implies
convergence of its lower orthant indicator in squared `L₂`. Coordinate atoms are allowed.
This supplies the topology appropriate to proper conditional laws at distribution levels.
The resulting Kendall theorem concerns van der Vaart and Wellner (2023), Corollary 3.13.20,
p. 581, with explicit local pointwise level-set support added to the printed assumptions.
The printed assumptions interpreted as only an almost-everywhere disintegration remain
outside this theorem.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

variable {ι : Type*} [Fintype ι]

private theorem tendsto_indicator_Iic_sup {α : Type*} {l : Filter α}
    {y : α → ι → ℝ} {x : ι → ℝ} (hy : Tendsto y l (𝓝 x)) (z : ι → ℝ) :
    Tendsto (fun n => (Iic (y n ⊔ x)).indicator (1 : (ι → ℝ) → ℝ) z) l
      (𝓝 ((Iic x).indicator 1 z)) := by
  by_cases hz : z ≤ x
  · have he : ∀ n, (Iic (y n ⊔ x)).indicator (1 : (ι → ℝ) → ℝ) z = 1 := by
      intro n
      exact indicator_of_mem (show z ∈ Iic (y n ⊔ x) from hz.trans le_sup_right) _
    simpa only [he, indicator_of_mem (show z ∈ Iic x from hz), Pi.one_apply]
      using (tendsto_const_nhds : Tendsto (fun _ : α => (1 : ℝ)) l (𝓝 1))
  · have hj : ∃ j, x j < z j := by
      by_contra h
      push Not at h
      exact hz h
    obtain ⟨j, hj⟩ := hj
    have he : ∀ᶠ n in l, (Iic (y n ⊔ x)).indicator (1 : (ι → ℝ) → ℝ) z = 0 := by
      filter_upwards [((continuous_apply j).tendsto x |>.comp hy).eventually
        (gt_mem_nhds hj)] with n hn
      apply indicator_of_notMem
      intro h
      have h' := h j
      change z j ≤ max (y n j) (x j) at h'
      exact (max_lt hn hj).not_ge h'
    simpa only [indicator_of_notMem (show z ∉ Iic x from hz)] using
      (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he) : Tendsto
        (fun n => (Iic (y n ⊔ x)).indicator (1 : (ι → ℝ) → ℝ) z) l (𝓝 0))

/-- If `yₙ → x` and `F(yₙ) → F(x)`, the squared `L₂(P)` distance of the corresponding
lower orthant indicators tends to zero, even when the coordinate marginals have atoms. -/
theorem tendsto_integral_sq_indicator_Iic_sub_of_cdf (P : Measure (ι → ℝ))
    [IsFiniteMeasure P] {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {y : α → ι → ℝ} {x : ι → ℝ} (hy : Tendsto y l (𝓝 x))
    (hF : Tendsto (fun n => P.real (Iic (y n))) l (𝓝 (P.real (Iic x)))) :
    Tendsto (fun n => ∫ z, ((Iic (y n)).indicator (1 : (ι → ℝ) → ℝ) z -
      (Iic x).indicator 1 z) ^ 2 ∂P) l (𝓝 0) := by
  have hsup : Tendsto (fun n => P.real (Iic (y n ⊔ x))) l (𝓝 (P.real (Iic x))) := by
    simpa only [integral_indicator_one measurableSet_Iic] using
      (tendsto_integral_filter_of_dominated_convergence (μ := P)
        (F := fun n => (Iic (y n ⊔ x)).indicator (1 : (ι → ℝ) → ℝ))
        (f := (Iic x).indicator (1 : (ι → ℝ) → ℝ))
        (1 : (ι → ℝ) → ℝ)
        (Eventually.of_forall fun n =>
          (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
        (Eventually.of_forall fun n => Eventually.of_forall fun z => by
          exact abs_indicator_one_le_one (Iic (y n ⊔ x)) z)
        (integrable_const 1)
        (Eventually.of_forall fun z => tendsto_indicator_Iic_sup hy z))
  have hub : ∀ n, (∫ z, ((Iic (y n)).indicator (1 : (ι → ℝ) → ℝ) z -
      (Iic x).indicator 1 z) ^ 2 ∂P) ≤
      2 * P.real (Iic (y n ⊔ x)) - P.real (Iic (y n)) - P.real (Iic x) := by
    intro n
    have hI (v : ι → ℝ) : Integrable ((Iic v).indicator (1 : (ι → ℝ) → ℝ)) P :=
      (integrable_const 1).indicator measurableSet_Iic
    calc
      _ ≤ ∫ z, 2 * (Iic (y n ⊔ x)).indicator (1 : (ι → ℝ) → ℝ) z -
          (Iic (y n)).indicator 1 z - (Iic x).indicator 1 z ∂P := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
          (((hI _).const_mul 2).sub (hI _) |>.sub (hI _))
        exact Eventually.of_forall fun z => by
          simp only [Pi.sub_apply]
          by_cases ha : z ∈ Iic (y n) <;> by_cases hb : z ∈ Iic x
          · have hc : z ∈ Iic (y n ⊔ x) := (show z ≤ y n from ha).trans le_sup_left
            norm_num [ha, hb, hc]
          · have hc : z ∈ Iic (y n ⊔ x) := (show z ≤ y n from ha).trans le_sup_left
            norm_num [ha, hb, hc]
          · have hc : z ∈ Iic (y n ⊔ x) := (show z ≤ x from hb).trans le_sup_right
            norm_num [ha, hb, hc]
          · simp only [indicator_of_notMem ha, indicator_of_notMem hb, sub_self,
              zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
            change 0 ≤ 2 * (Iic (y n ⊔ x)).indicator (1 : (ι → ℝ) → ℝ) z
            exact mul_nonneg (by norm_num)
              (indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) z)
      _ = _ := by
        rw [integral_sub (f := fun z =>
          2 * (Iic (y n ⊔ x)).indicator (1 : (ι → ℝ) → ℝ) z -
            (Iic (y n)).indicator 1 z)
          (((hI _).const_mul 2).sub (hI _)) (hI x),
          integral_sub (f := fun z =>
            2 * (Iic (y n ⊔ x)).indicator (1 : (ι → ℝ) → ℝ) z)
            ((hI _).const_mul 2) (hI (y n)), integral_const_mul]
        simp only [integral_indicator_one measurableSet_Iic]
  have ht : Tendsto (fun n => 2 * P.real (Iic (y n ⊔ x)) -
      P.real (Iic (y n)) - P.real (Iic x)) l
      (𝓝 (2 * P.real (Iic x) - P.real (Iic x) - P.real (Iic x))) :=
    ((tendsto_const_nhds.mul hsup).sub hF).sub tendsto_const_nhds
  have ht' : Tendsto (fun n => 2 * P.real (Iic (y n ⊔ x)) -
      P.real (Iic (y n)) - P.real (Iic x)) l (𝓝 0) := by
    have hz : 2 * P.real (Iic x) - P.real (Iic x) - P.real (Iic x) = 0 := by ring
    simpa only [hz] using ht
  exact squeeze_zero (fun n => integral_nonneg fun z => sq_nonneg _) hub ht'

/-- Euclidean space with the metric induced by `x ↦ (F(x), x)`. Its Borel sets are the usual
Borel sets. Continuity for this topology allows approach to an atom from below when the joint
distribution function nevertheless converges. -/
def CdfGraphPi (_P : Measure (ι → ℝ)) : Type _ := ι → ℝ

namespace CdfGraphPi

variable (P : Measure (ι → ℝ))

instance : MeasurableSpace (CdfGraphPi P) := inferInstanceAs (MeasurableSpace (ι → ℝ))

instance : Preorder (CdfGraphPi P) := inferInstanceAs (Preorder (ι → ℝ))

/-- The identity to ordinary Euclidean space. -/
def toPi (x : CdfGraphPi P) : ι → ℝ := x

/-- The identity to the space carrying the joint-CDF graph metric. -/
def ofPi (x : ι → ℝ) : CdfGraphPi P := x

private def embed (x : CdfGraphPi P) : ℝ × (ι → ℝ) := (P.real (Iic x), x)

instance : MetricSpace (CdfGraphPi P) :=
  MetricSpace.induced (embed P) (fun _ _ h => congrArg Prod.snd h) inferInstance

private theorem inducing_embed : Topology.IsInducing (embed P) := ⟨rfl⟩

instance : SecondCountableTopology (CdfGraphPi P) :=
  (inducing_embed P).secondCountableTopology

private theorem measurable_embed [SFinite P] : Measurable (embed P) :=
  (measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi P).prodMk measurable_id

instance [SFinite P] : OpensMeasurableSpace (CdfGraphPi P) := by
  refine ⟨?_⟩
  change @borel (CdfGraphPi P) (TopologicalSpace.induced (embed P) _) ≤ _
  rw [borel_comap]
  rw [← BorelSpace.measurable_eq (α := ℝ × (ι → ℝ))]
  exact (measurable_embed P).comap_le

/-- Projection from the graph metric to the ordinary Euclidean topology is continuous. -/
theorem continuous_toPi : Continuous (toPi P) :=
  continuous_snd.comp (inducing_embed P).continuous

instance [SFinite P] : BorelSpace (CdfGraphPi P) := by
  refine ⟨le_antisymm ?_ OpensMeasurableSpace.borel_le⟩
  show (inferInstance : MeasurableSpace (ι → ℝ)) ≤ borel (CdfGraphPi P)
  rw [BorelSpace.measurable_eq (α := ι → ℝ)]
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  exact MeasurableSpace.measurableSet_generateFrom ((continuous_toPi P).isOpen_preimage s hs)

/-- The CDF is continuous for the graph metric by construction. -/
theorem continuous_cdf : Continuous fun x : CdfGraphPi P => P.real (Iic (toPi P x)) :=
  continuous_fst.comp (inducing_embed P).continuous

/-- The original law, with the joint-CDF graph metric on its sample space. -/
def measure : Measure (CdfGraphPi P) := P

/-- A kernel with the joint-CDF graph metric on its target. -/
def kernel (κ : Kernel ℝ (ι → ℝ)) : Kernel ℝ (CdfGraphPi P) := κ

instance [IsProbabilityMeasure P] : IsProbabilityMeasure (measure P) :=
  inferInstanceAs (IsProbabilityMeasure P)

instance (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ] : IsMarkovKernel (kernel P κ) :=
  inferInstanceAs (IsMarkovKernel κ)

end CdfGraphPi

private theorem weakConv_of_inducing {A B I : Type*} [PseudoMetricSpace A]
    [MeasurableSpace A] [BorelSpace A] [PseudoMetricSpace B] [MeasurableSpace B]
    [BorelSpace B] {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter I}
    {X : ∀ i, Ω i → A} {L : Measure A} [IsProbabilityMeasure L]
    {e : A → B} (he : Topology.IsInducing e) (hem : Measurable e)
    (h : WeakConv μ (fun i ω => e (X i ω)) l (L.map e)) : WeakConv μ X l L := by
  refine weakConv_of_forall_isClosed fun F hF => ?_
  have hFeq : e ⁻¹' closure (e '' F) = F :=
    (he.closure_eq_preimage_closure_image F).symm.trans hF.closure_eq
  have h' := h.limsup_measure_le_of_isClosed (F := closure (e '' F)) isClosed_closure
  rw [Measure.map_apply hem isClosed_closure.measurableSet, hFeq] at h'
  have heq : ∀ i, {ω | e (X i ω) ∈ closure (e '' F)} = {ω | X i ω ∈ F} := by
    intro i
    ext ω
    exact Set.ext_iff.1 hFeq (X i ω)
  simpa only [heq] using h'

/-- Ordinary weak continuity of a conditional kernel implies weak continuity for the
joint-CDF graph metric if the kernel is locally supported on the exact conditioning levels.
The support condition is pointwise in the conditioning parameter on a neighborhood of `s`;
an almost-everywhere disintegration identity alone does not assert it. -/
theorem isWeaklyContinuousAt_cdfGraphPi (P : Measure (ι → ℝ)) [SFinite P]
    {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ] {s : ℝ}
    (hκ : IsWeaklyContinuousAt κ s)
    (hproper : ∀ᶠ r in 𝓝 s, ∀ᵐ x ∂κ r, P.real (Iic x) = r) :
    IsWeaklyContinuousAt (CdfGraphPi.kernel P κ) s := by
  let κG := CdfGraphPi.kernel P κ
  let ν : ℝ → ProbabilityMeasure (ι → ℝ) := fun r => ⟨κ r, inferInstance⟩
  have hν : ContinuousAt ν s :=
    (isWeaklyContinuousAt_iff_continuousAt κ ν (fun _ => rfl) s).1 hκ
  let η : ℝ → ProbabilityMeasure (ℝ × (ι → ℝ)) := fun r => (diracProba r).prod (ν r)
  have hη : ContinuousAt η s := ProbabilityMeasure.continuous_prod.continuousAt.comp
    (continuous_diracProba.continuousAt.prodMk hν)
  have heq : ∀ᶠ r in 𝓝 s,
      (κG r).map (CdfGraphPi.embed P) = (η r : Measure (ℝ × (ι → ℝ))) := by
    filter_upwards [hproper] with r hr
    change (κ r).map (fun x => (P.real (Iic x), x)) = (Measure.dirac r).prod (κ r)
    rw [Measure.dirac_prod]
    exact Measure.map_congr (hr.mono fun x hx => congrArg (fun t => (t, x)) hx)
  have heqs : (κG s).map (CdfGraphPi.embed P) = (η s : Measure (ℝ × (ι → ℝ))) :=
    heq.self_of_nhds
  have hw : WeakConv (fun r : ℝ => κG r)
      (fun _ x => CdfGraphPi.embed P x) (𝓝 s)
      ((CdfGraphPi.kernel P κ s).map (CdfGraphPi.embed P)) := by
    intro φ
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hη) φ
    have hrewrite : ∀ᶠ r in 𝓝 s,
        outerExp (κG r) (fun x => φ (CdfGraphPi.embed P x)) = ∫ y, φ y ∂(η r) := by
      filter_upwards [heq] with r hr
      rw [← hr, integral_map (CdfGraphPi.measurable_embed P).aemeasurable
        φ.continuous.aestronglyMeasurable]
      exact outerExp_eq_integral ⟨‖φ‖, fun x => by
        rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm _⟩
        (φ.continuous.measurable.comp (CdfGraphPi.measurable_embed P))
    change Tendsto _ _ (𝓝 (∫ y, φ y ∂(κG s).map (CdfGraphPi.embed P)))
    rw [heqs]
    exact h.congr' (Filter.EventuallyEq.symm hrewrite)
  have hw' := weakConv_of_inducing (CdfGraphPi.inducing_embed P)
    (CdfGraphPi.measurable_embed P) hw
  intro φ
  have h := hw' φ
  have he : (fun r => outerExp (κG r) (fun x => φ x)) = fun r => ∫ x, φ x ∂κG r := by
    funext r
    exact outerExp_eq_integral ⟨‖φ‖, fun x => by
      rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm _⟩ φ.continuous.measurable
  rw [he] at h
  exact h

private theorem exists_compact_cdfGraphContinuous (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (LInf (orthantClass ι)), IsCompact K ∧
      (∀ z ∈ K, Continuous fun y : CdfGraphPi P =>
        z (orthantIndicator (CdfGraphPi.toPi P y))) ∧
      ∀ δ : ℝ, 0 < δ →
        limsup (fun n => canonLaw P {ω | empProcLInf P (integrable_const (1 : ℝ))
          abs_le_one_of_mem_orthantClass (fun i : Fin n => canonSample i ω) ∉
            Metric.thickening δ K}) atTop ≤ ENNReal.ofReal ε := by
  classical
  have hne : Nonempty (orthantClass ι) := ⟨orthantIndicator 0⟩
  obtain ⟨ν, hν, htν, hw, -⟩ := (isDonskerL2_orthantClass P).exists_weakConv
    measurable_of_mem_orthantClass (integrable_const (1 : ℝ)) abs_le_one_of_mem_orthantClass
  have hae := ae_uniformContinuous_incMoment htν 2
  set C := {z : LInf (orthantClass ι) |
    Continuous fun y : CdfGraphPi P => z (orthantIndicator (CdfGraphPi.toPi P y))} with hC
  have hCc : IsClosed C := isClosed_setOf_continuous_comp
    (fun y : CdfGraphPi P => orthantIndicator (CdfGraphPi.toPi P y))
  have haeC : ∀ᵐ z ∂ν, z ∈ C := by
    filter_upwards [hae] with z hz
    refine continuous_iff_continuousAt.2 fun y₀ => Metric.tendsto_nhds.2 fun e he => ?_
    obtain ⟨δ, hδ, hδz⟩ := hz e he
    obtain ⟨r, hr0, hr0', hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    have hr : 0 < r := ENNReal.ofReal_pos.1 hr0'
    have ht := tendsto_integral_sq_indicator_Iic_sub_of_cdf P
      ((CdfGraphPi.continuous_toPi P).tendsto y₀)
      ((CdfGraphPi.continuous_cdf P).tendsto y₀)
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with y hy
    rw [Real.dist_eq]
    refine hδz _ _ (lt_of_le_of_lt ?_ hrδ)
    let u := orthantIndicator (CdfGraphPi.toPi P y)
    let u₀ := orthantIndicator (CdfGraphPi.toPi P y₀)
    have h2 : MemLp ((u : (ι → ℝ) → ℝ) - (u₀ : (ι → ℝ) → ℝ)) 2 P :=
      MemLp.of_bound ((measurable_of_mem_orthantClass _ u.2).sub
        (measurable_of_mem_orthantClass _ u₀.2)).aestronglyMeasurable 2
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, Pi.sub_apply]
          have := abs_le_one_of_mem_orthantClass _ u.2 x
          have := abs_le_one_of_mem_orthantClass _ u₀.2 x
          exact (abs_sub _ _).trans (by linarith))
    exact (incMoment_le_integral_sq measurable_of_mem_orthantClass _ _ hw _ _ h2).trans
      (ENNReal.ofReal_le_ofReal hy.le)
  obtain ⟨K, hK, hKν⟩ := htν ε hε
  have hK' : IsCompact (K ∩ C) := hK.inter_right hCc
  have hCnull : ν Cᶜ = 0 := ae_iff.1 haeC
  have hK'ν : ENNReal.ofReal (1 - ε) ≤ ν (K ∩ C) := by rwa [measure_inter_conull hCnull]
  refine ⟨K ∩ C, hK', fun z hz => hz.2, fun δ hδ => ?_⟩
  have hF : IsClosed (Metric.thickening δ (K ∩ C))ᶜ := Metric.isOpen_thickening.isClosed_compl
  refine (hw.limsup_measure_le_of_isClosed hF).trans ?_
  refine (measure_mono (compl_subset_compl.2 (Metric.self_subset_thickening hδ _))).trans ?_
  exact measure_compl_le_of_ofReal_one_sub_le hK'.isClosed.measurableSet hK'ν

private theorem exists_compact_cdfGraphContinuous_paths (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    ∃ K ∈ {K : Set (MeasurableOrthantPaths ι) | IsCompact K ∧
        ∀ h ∈ K, Continuous fun y : CdfGraphPi P => h.eval (CdfGraphPi.toPi P y)},
      ∀ δ : ℝ, 0 < δ → limsup (fun n => canonLaw P
        {ω | empProcOrthantPath P (fun i : Fin n => canonSample i ω) ∉ Metric.thickening δ K})
          atTop ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hKc, hKcont, hKlim⟩ := exists_compact_cdfGraphContinuous P hε
  let v : MeasurableOrthantPaths ι → LInf (orthantClass ι) := fun h => h.1
  have hind : Topology.IsInducing v := (show Isometry v from fun _ _ => rfl).isUniformInducing.isInducing
  have hmeas : ∀ z ∈ K, Measurable fun y : ι → ℝ => z (orthantIndicator y) := fun z hz =>
    (hKcont z hz).measurable
  refine ⟨v ⁻¹' K, ⟨?_, fun h hh => hKcont _ hh⟩, fun δ hδ => ?_⟩
  · refine hind.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hmeas z hz⟩, rfl⟩]
    exact hKc
  · refine (limsup_mono_ennreal fun n => measure_mono fun ω hω => ?_).trans (hKlim δ hδ)
    intro hin
    obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.1 hin
    exact hω (Metric.mem_thickening_iff.2 ⟨⟨z, hmeas z hz⟩, hz, hdz⟩)

/-- Kendall asymptotic linearity (van der Vaart and Wellner (2023), Corollary 3.13.20,
p. 581) under ordinary weak continuity and locally proper
conditional laws. The exact level-set support is an explicit additional condition beyond an
almost-everywhere regular conditional law. Coordinate atoms are allowed. -/
theorem tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_proper (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s)
    {a b : ℝ} (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ))
    [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s)
    (hproper : ∀ s ∈ Icc a b, ∀ᶠ r in 𝓝 s, ∀ᵐ z ∂κ r, P.real (Iic z) = r)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw P {ω | ∃ θ ∈ Icc a b, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, (Iic θ).indicator (1 : ℝ → ℝ)
        (empDistrib (fun j : Fin n => canonSample j ω) (canonSample i ω)) -
          ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) (P.real (Iic z)) ∂P) -
      empProc P (kendallInfluence P k₀ κ θ) (fun i : Fin n => canonSample i ω)|}) atTop
      (𝓝 0) := by
  set Q := CdfGraphPi.measure P with hQ
  have hP := map_canonSample Q 0
  have h := tendsto_measure_sup_kendall_sub_empProc_edf (𝒳 := CdfGraphPi P)
    (μ := canonLaw Q) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample Q) (identDistrib_canonSample Q)
    measurableSet_setOf_fst_le_snd_pi hk₀m hk₀0 hk₀K (CdfGraphPi.kernel P κ)
    (by rw [hP]; exact hlaw)
    (fun s hs => isWeaklyContinuousAt_cdfGraphPi P (hκ s hs) (hproper s hs))
    (H := MeasurableOrthantPaths ι) (ev := fun h y => h.eval (CdfGraphPi.toPi P y))
    (fun h => h.measurable_eval) (fun h h' z => h.abs_eval_sub_le h' _)
    (fun h => ⟨_, fun z => h.abs_eval_le _⟩)
    (𝒦 := {K | IsCompact K ∧
      ∀ h ∈ K, Continuous fun y : CdfGraphPi P => h.eval (CdfGraphPi.toPi P y)})
    (fun K hK => hK.1) (fun h hh => by obtain ⟨K, hK, hhK⟩ := hh; exact hK.2 h hhK)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact empProcOrthantPath_eval P _ z)
    (fun ε hε => exists_compact_cdfGraphContinuous_paths P hε) hx
  rw [hP] at h
  exact h


/-- Kendall Gaussian convergence (van der Vaart and Wellner (2023), Corollary 3.13.20,
p. 581) under ordinary weak continuity and locally proper
conditional laws. The covariance is that of the conditional-law influence functions. This
version assumes pointwise level-set support on neighborhoods of the
conditioning interval, in addition to the printed density and weak-continuity assumptions. -/
theorem weakConv_kendall_edf_pi_gaussian_of_proper (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s)
    {a b : ℝ} (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ))
    [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s)
    (hproper : ∀ s ∈ Icc a b, ∀ᶠ r in 𝓝 s, ∀ᵐ z ∂κ r, P.real (Iic z) = r) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (Icc a b)) => z θ)
        (fun s t => cov[kendallInfluence P k₀ κ s, kendallInfluence P k₀ κ t; P]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => cov[kendallInfluence P k₀ κ (c j),
          kendallInfluence P k₀ κ (c l); P])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ K) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ G : ℕ → (ℕ → ι → ℝ) → LInf (Icc a b),
        (∀ n ω (θ : Icc a b), G n ω θ = empProc P (kendallInfluence P k₀ κ θ)
          (fun i : Fin n => canonSample i ω)) →
        WeakConv (fun _ : ℕ => canonLaw P) G atTop ν) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => kendallProcess P
        (fun z => P.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
        (fun i : Fin n => canonSample i ω)) atTop ν := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuousAt_Icc hk₀K
  obtain ⟨ν, hνP, hνt, hGP, hmarg, hGa, huniq, ⟨G₀, hG₀⟩, hGν⟩ :=
    exists_weakConv_empProc_kendallInfluence_gaussian P hM κ
  refine ⟨ν, hνP, hνt, hGP, hmarg, hGa, huniq, hGν, ?_⟩
  set Q := CdfGraphPi.measure P with hQ
  have hP := map_canonSample Q 0
  have h := weakConv_kendall_edf (𝒳 := CdfGraphPi P)
    (μ := canonLaw Q) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample Q) (identDistrib_canonSample Q)
    measurableSet_setOf_fst_le_snd_pi hk₀m hk₀0 hk₀K (CdfGraphPi.kernel P κ)
    (by rw [hP]; exact hlaw)
    (fun s hs => isWeaklyContinuousAt_cdfGraphPi P (hκ s hs) (hproper s hs))
    (H := MeasurableOrthantPaths ι) (ev := fun h y => h.eval (CdfGraphPi.toPi P y))
    (fun h => h.measurable_eval) (fun h h' z => h.abs_eval_sub_le h' _)
    (fun h => ⟨_, fun z => h.abs_eval_le _⟩)
    (𝒦 := {K | IsCompact K ∧
      ∀ h ∈ K, Continuous fun y : CdfGraphPi P => h.eval (CdfGraphPi.toPi P y)})
    (fun K hK => hK.1) (fun h hh => by obtain ⟨K, hK, hhK⟩ := hh; exact hK.2 h hhK)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact empProcOrthantPath_eval P _ z)
    (fun ε hε => exists_compact_cdfGraphContinuous_paths P hε)
    (G := G₀) (fun n ω θ => by rw [hP]; exact hG₀ n ω θ) (hGν G₀ hG₀)
  have hK : WeakConv (fun _ : ℕ => canonLaw Q) (fun n ω => kendallProcess Q
      (fun z => Q.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
      (fun i : Fin n => canonSample i ω)) atTop ν := by
    simpa only [hP] using h
  exact hK

end EmpiricalProcess
