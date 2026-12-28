/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.FiniteDimensional
import DependentEmpiricalProcess.MixingUniformLaw
import DependentEmpiricalProcess.UniformLaw
import Mathlib.Probability.Independence.ZeroOne

/-!
# Uniform strong laws for stationary mixing sequences

The shift on the space of paths is ergodic under the distribution of a stationary sequence that is strongly mixing, at
any rate. So the uniform ergodic theorems apply to stationary mixing sequences on any probability space: classes with
finite `L₁` bracketing numbers satisfy the uniform strong law under strong mixing, and all Glivenko–Cantelli classes
satisfy it under absolute regularity.
-/

open MeasureTheory ProbabilityTheory Filter Topology EmpiricalProcess LongRunVariance
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {μ : Measure Ω}
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {a b : ℕ → ℝ} {F : Set (𝒳 → ℝ)}

/-- The sequence `X` is (strictly) stationary: shifting time does not change the distribution of its path. -/
def IsStationary (μ : Measure Ω) (X : ℕ → Ω → 𝒳) : Prop :=
  μ.map (fun ω i => X (i + 1) ω) = μ.map fun ω i => X i ω

/-- The shift of a path. -/
def pathShift (𝒳 : Type*) (x : ℕ → 𝒳) : ℕ → 𝒳 := fun i => x (i + 1)

omit m𝒳 in
theorem pathShift_iterate (n : ℕ) (x : ℕ → 𝒳) (i : ℕ) : (pathShift 𝒳)^[n] x i = x (i + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, pathShift, add_assoc]

theorem measurable_pathShift : Measurable (pathShift 𝒳) := measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1)

/-- A stationary sequence has the same path distribution after any shift. -/
theorem IsStationary.map_shift (h : IsStationary μ X) (hXm : ∀ i, Measurable (X i)) (s : ℕ) :
    μ.map (fun ω i => X (s + i) ω) = μ.map fun ω i => X i ω := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hp : ∀ s, Measurable fun ω i => X (s + i) ω := fun s => measurable_pi_iff.2 fun i => hXm _
    have h1 := congrArg (Measure.map fun x : ℕ → 𝒳 => fun i => x (s + i)) h
    rw [Measure.map_map (by fun_prop) (measurable_pi_iff.2 fun i => hXm _),
      Measure.map_map (by fun_prop) (measurable_pi_iff.2 hXm)] at h1
    refine Eq.trans ?_ (h1.trans ih)
    congr 1
    ext ω i
    simp only [Function.comp_apply]
    rw [show s + 1 + i = s + i + 1 by ring]

/-- A stationary sequence is pairwise stationary. -/
theorem IsStationary.isPairwiseStationary (h : IsStationary μ X) (hXm : ∀ i, Measurable (X i)) :
    IsPairwiseStationary μ X := fun s k => by
  have h1 : IdentDistrib (fun ω i => X (s + i) ω) (fun ω i => X i ω) μ μ :=
    ⟨(measurable_pi_iff.2 fun i => hXm _).aemeasurable, (measurable_pi_iff.2 hXm).aemeasurable, h.map_shift hXm s⟩
  exact h1.comp (u := fun x : ℕ → 𝒳 => (x 0, x k)) ((measurable_pi_apply 0).prodMk (measurable_pi_apply k))

/-- The σ-field of the coordinates of a path up to time `t`. -/
@[instance_reducible] def pathPast (𝒳 : Type*) [m : MeasurableSpace 𝒳] (t : ℕ) : MeasurableSpace (ℕ → 𝒳) :=
  ⨆ i : Set.Iic t, m.comap fun x => x i

/-- The σ-field of the coordinates of a path from time `t` on. -/
@[instance_reducible] def pathFuture (𝒳 : Type*) [m : MeasurableSpace 𝒳] (t : ℕ) : MeasurableSpace (ℕ → 𝒳) :=
  ⨆ i : Set.Ici t, m.comap fun x => x i

theorem pathPast_le (t : ℕ) : pathPast 𝒳 t ≤ MeasurableSpace.pi :=
  iSup_le fun i => (measurable_pi_apply (i : ℕ)).comap_le

theorem pathFuture_le (t : ℕ) : pathFuture 𝒳 t ≤ MeasurableSpace.pi :=
  iSup_le fun i => (measurable_pi_apply (i : ℕ)).comap_le

theorem pathPast_mono : Monotone (pathPast 𝒳) := fun _ t hst => iSup_le fun i =>
  le_iSup (fun i : Set.Iic t => m𝒳.comap fun x : ℕ → 𝒳 => x i) ⟨i, le_trans i.2 hst⟩

theorem pathFuture_anti : Antitone (pathFuture 𝒳) := fun s _ hst => iSup_le fun i =>
  le_iSup (fun i : Set.Ici s => m𝒳.comap fun x : ℕ → 𝒳 => x i) ⟨i, le_trans hst i.2⟩

theorem measurable_pathPast_apply {i t : ℕ} (h : i ≤ t) : Measurable[pathPast 𝒳 t] fun x : ℕ → 𝒳 => x i :=
  Measurable.of_comap_le (le_iSup (fun i : Set.Iic t => m𝒳.comap fun x : ℕ → 𝒳 => x i) ⟨i, h⟩)

theorem measurable_pathFuture_apply {i t : ℕ} (h : t ≤ i) : Measurable[pathFuture 𝒳 t] fun x : ℕ → 𝒳 => x i :=
  Measurable.of_comap_le (le_iSup (fun i : Set.Ici t => m𝒳.comap fun x : ℕ → 𝒳 => x i) ⟨i, h⟩)

theorem measurable_path_pathPast {m : MeasurableSpace Ω} {t : ℕ} (h : ∀ i ≤ t, Measurable[m] (X i)) :
    Measurable[m, pathPast 𝒳 t] fun ω i => X i ω :=
  Measurable.of_comap_le (by
    rw [pathPast, MeasurableSpace.comap_iSup]
    exact iSup_le fun i => by rw [MeasurableSpace.comap_comp]; exact (h i i.2).comap_le)

theorem measurable_path_pathFuture {m : MeasurableSpace Ω} {t : ℕ} (h : ∀ i, t ≤ i → Measurable[m] (X i)) :
    Measurable[m, pathFuture 𝒳 t] fun ω i => X i ω :=
  Measurable.of_comap_le (by
    rw [pathFuture, MeasurableSpace.comap_iSup]
    exact iSup_le fun i => by rw [MeasurableSpace.comap_comp]; exact (h i i.2).comap_le)

/-- Strong mixing passes to the coordinates on the space of paths. -/
theorem IsStronglyMixing.map_path (hX : IsStronglyMixing μ 𝒢 ℱ X a) :
    IsStronglyMixing (μ.map fun ω i => X i ω) (pathPast 𝒳) (pathFuture 𝒳) (fun i x => x i) a where
  past_mono := pathPast_mono
  past_le := pathPast_le
  future_anti := pathFuture_anti
  future_le := pathFuture_le
  measurable_past _ := measurable_pathPast_apply le_rfl
  measurable_future _ := measurable_pathFuture_apply le_rfl
  mixing t k := fun A B hA hB => by
    have hp : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX.measurable
    have hA' := pathPast_le t A hA
    have hB' := pathFuture_le (t + k) B hB
    rw [map_measureReal_apply hp (hA'.inter hB'), map_measureReal_apply hp hA', map_measureReal_apply hp hB']
    exact hX.mixing t k _ _
      (measurable_path_pathPast (fun i hi => (hX.measurable_past i).mono (hX.past_mono hi) le_rfl) hA)
      (measurable_path_pathFuture (fun i hi => (hX.measurable_future i).mono (hX.future_anti hi) le_rfl) hB)
  rate_anti := hX.rate_anti

/-- Absolute regularity passes to the coordinates on the space of paths. -/
theorem IsAbsolutelyRegular.map_path [IsProbabilityMeasure μ] (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) :
    IsAbsolutelyRegular (μ.map fun ω i => X i ω) (pathPast 𝒳) (pathFuture 𝒳) (fun i x => x i) b where
  past_mono := pathPast_mono
  past_le := pathPast_le
  future_anti := pathFuture_anti
  future_le := pathFuture_le
  measurable_past _ := measurable_pathPast_apply le_rfl
  measurable_future _ := measurable_pathFuture_apply le_rfl
  mixing t k := fun E hE => by
    have hp : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX.measurable
    have : IsProbabilityMeasure (μ.map fun ω i => X i ω) :=
      (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
    have hE' : MeasurableSet E :=
      sup_le_sup (MeasurableSpace.comap_mono (pathPast_le t)) (MeasurableSpace.comap_mono (pathFuture_le (t + k))) E hE
    have h1 := measurable_path_pathPast (t := t) (X := X)
      fun i hi => (hX.measurable_past i).mono (hX.past_mono hi) le_rfl
    have h2 := measurable_path_pathFuture (t := t + k) (X := X)
      fun i hi => (hX.measurable_future i).mono (hX.future_anti hi) le_rfl
    have h3 : MeasurableSet[(𝒢 t).prod (ℱ (t + k))] {p : Ω × Ω | (fun i => X i p.1, fun i => X i p.2) ∈ E} := by
      have hm : @Measurable _ _ ((𝒢 t).prod (ℱ (t + k))) ((pathPast 𝒳 t).prod (pathFuture 𝒳 (t + k)))
          fun p : Ω × Ω => ((fun i => X i p.1 : ℕ → 𝒳), (fun i => X i p.2 : ℕ → 𝒳)) :=
        (h1.comp (@measurable_fst _ _ (𝒢 t) (ℱ (t + k)))).prodMk (h2.comp (@measurable_snd _ _ (𝒢 t) (ℱ (t + k))))
      exact hm hE
    have h4 : (μ.map fun ω i => X i ω).real {x | (x, x) ∈ E} =
        μ.real {ω | (ω, ω) ∈ {p : Ω × Ω | (fun i => X i p.1, fun i => X i p.2) ∈ E}} :=
      map_measureReal_apply hp ((measurable_id.prodMk measurable_id) hE')
    have h5 : ∫ x, (μ.map fun ω i => X i ω).real {x' | (x, x') ∈ E} ∂(μ.map fun ω i => X i ω) =
        ∫ ω, μ.real {ω' | (ω, ω') ∈ {p : Ω × Ω | (fun i => X i p.1, fun i => X i p.2) ∈ E}} ∂μ := by
      have hm : Measurable fun x => (μ.map fun ω i => X i ω).real {x' | (x, x') ∈ E} :=
        (measurable_measure_prodMk_left hE').ennreal_toReal
      rw [integral_map hp.aemeasurable hm.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun ω => map_measureReal_apply hp (measurable_prodMk_left hE'))
    rw [h4, h5]
    exact hX.mixing t k _ h3
  rate_anti := hX.rate_anti
  rate_le_one := hX.rate_le_one

/-- **Mixing implies ergodicity.** Under the distribution of a stationary strongly mixing sequence, the shift on the space
of paths is ergodic. -/
theorem IsStronglyMixing.ergodic_pathShift [IsProbabilityMeasure μ] (hX : IsStronglyMixing μ 𝒢 ℱ X a)
    (ha : Tendsto a atTop (𝓝 0)) (hs : IsStationary μ X) :
    Ergodic (pathShift 𝒳) (μ.map fun ω i => X i ω) := by
  have hp : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX.measurable
  set ν := μ.map fun ω i => X i ω with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have hY := hX.map_path
  refine Ergodic.of_preimage_eq ⟨measurable_pathShift, ?_⟩ fun s hs hinv => ?_
  · rw [hν, Measure.map_map measurable_pathShift hp]
    exact hs
  -- an invariant event belongs to every future
  have hit : ∀ k, (pathShift 𝒳)^[k] ⁻¹' s = s := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
  have hfut : ∀ k, MeasurableSet[pathFuture 𝒳 k] s := fun k => by
    rw [← hit k]
    have h1 : Measurable[pathFuture 𝒳 k] (pathShift 𝒳)^[k] := @measurable_pi_iff _ _ _ (pathFuture 𝒳 k) _ _ |>.2
      fun i => by
        simp only [pathShift_iterate]
        exact measurable_pathFuture_apply (Nat.le_add_left _ _)
    exact h1 hs
  -- so it is independent of every past, and of itself
  have hind : ∀ t, Indep (pathPast 𝒳 t) (MeasurableSpace.generateFrom {s}) ν := fun t => by
    refine indep_of_indep_of_le_right (m₂ := ⨅ k, pathFuture 𝒳 k) ?_
      (MeasurableSpace.generateFrom_le fun u hu => by
        rw [Set.mem_singleton_iff.1 hu, MeasurableSpace.measurableSet_iInf]; exact hfut)
    rw [Indep_iff]
    intro A B hA hB
    have h1 : ∀ k, |ν.real (A ∩ B) - ν.real A * ν.real B| ≤ a k := fun k =>
      hY.mixing t k A B hA (iInf_le (pathFuture 𝒳) (t + k) B hB)
    have h2 : |ν.real (A ∩ B) - ν.real A * ν.real B| ≤ 0 := ge_of_tendsto' ha h1
    have h3 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul]
    exact h3
  have htop : (⨆ t, pathPast 𝒳 t) = MeasurableSpace.pi := le_antisymm (iSup_le pathPast_le)
    (iSup_le fun i => (measurable_pathPast_apply le_rfl).comap_le.trans (le_iSup (pathPast 𝒳) i))
  have hs1 : MeasurableSpace.generateFrom {s} ≤ MeasurableSpace.pi :=
    MeasurableSpace.generateFrom_le fun u hu => by rwa [Set.mem_singleton_iff.1 hu]
  have hself := indep_iSup_of_monotone hind pathPast_le hs1 pathPast_mono
  rw [htop] at hself
  have h01 := measure_eq_zero_or_one_of_indepSet_self (μ := ν) (t := s)
    ((indepSet_iff_measure_inter_eq_mul hs hs ν).2
      ((Indep_iff _ _ _).1 hself s s hs (MeasurableSpace.measurableSet_generateFrom rfl)))
  refine eventuallyEmptyOrUniv_iff.2 ?_
  rcases h01 with h | h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
  · exact Or.inl ((prob_compl_eq_zero_iff hs).2 h)

theorem map_path_zero (hXm : ∀ i, Measurable (X i)) :
    (μ.map fun ω i => X i ω).map (fun x : ℕ → 𝒳 => x 0) = μ.map (X 0) :=
  Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.2 hXm)

/-- **The strong law of large numbers for stationary strongly mixing sequences**, for every integrable function and every
rate of mixing. -/
theorem ae_tendsto_empDev_of_isStronglyMixing [IsProbabilityMeasure μ] (hX : IsStronglyMixing μ 𝒢 ℱ X a)
    (ha : Tendsto a atTop (𝓝 0)) (hs : IsStationary μ X) {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hg : Integrable g (μ.map (X 0))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empDev (μ.map (X 0)) X n g ω) atTop (𝓝 0) := by
  have hp : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX.measurable
  have : IsProbabilityMeasure (μ.map fun ω i => X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have h0 := map_path_zero (μ := μ) hX.measurable
  have h1 := ae_tendsto_empDev_of_ergodic (hX.ergodic_pathShift ha hs) (measurable_pi_apply 0) hgm (by rwa [h0])
  rw [h0] at h1
  filter_upwards [ae_of_ae_map hp.aemeasurable h1] with ω hω
  simpa only [empDev, pathShift_iterate, zero_add] using hω

/-- **Uniform strong law with bracketing under strong mixing.** Along a stationary strongly mixing sequence, with any
rate, a class with finite `L₁` bracketing numbers satisfies the uniform strong law of large numbers. -/
theorem exists_majorant_ae_tendsto_of_isStronglyMixing [IsProbabilityMeasure μ] (hX : IsStronglyMixing μ 𝒢 ℱ X a)
    (ha : Tendsto a atTop (𝓝 0)) (hs : IsStationary μ X) (hFm : ∀ f ∈ F, Measurable f)
    (hN : ∀ ε : ℝ, 0 < ε → l1BracketingNumber (μ.map (X 0)) (ENNReal.ofReal ε) F ≠ ⊤) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ F, ENNReal.ofReal |empDev (μ.map (X 0)) X n f ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) :=
  exists_majorant_ae_tendsto_of_l1Bracketing hX.measurable hFm hN
    fun _ hgm hg => ae_tendsto_empDev_of_isStronglyMixing hX ha hs hgm hg

/-- **Glivenko–Cantelli classes along stationary absolutely regular sequences.** If a class is Glivenko–Cantelli for
independent observations from the marginal distribution, then it satisfies the uniform strong law of large numbers along
every stationary absolutely regular sequence with that marginal distribution, at any rate. -/
theorem exists_majorant_ae_tendsto_of_isAbsolutelyRegular [StandardBorelSpace 𝒳] [IsProbabilityMeasure μ]
    (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hb : Tendsto b atTop (𝓝 0)) (hs : IsStationary μ X)
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) (hF : IsGlivenkoCantelli P F) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ F, ENNReal.ofReal |empDev P X n f ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) := by
  have hp : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX.measurable
  have : IsProbabilityMeasure (μ.map fun ω i => X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have h0 : (μ.map fun ω i => X i ω).map (fun x : ℕ → 𝒳 => x 0) = P := (map_path_zero hX.measurable).trans hP
  subst h0
  have hT := hX.isStronglyMixing.ergodic_pathShift (by simpa using hb.div_const 2) hs
  have hX' : IsAbsolutelyRegular (μ.map fun ω i => X i ω) (pathPast 𝒳) (pathFuture 𝒳)
      (fun i x => (fun x : ℕ → 𝒳 => x 0) ((pathShift 𝒳)^[i] x)) b := by
    simpa only [pathShift_iterate, zero_add] using hX.map_path
  obtain ⟨Δ, h1, h2, h3⟩ := exists_majorant_ae_tendsto_of_isAbsolutelyRegular_of_ergodic hT (measurable_pi_apply 0)
    hX' hb hF
  refine ⟨fun n ω => if n = 0 then ⊤ else Δ n fun i => X i ω, fun n => ?_, fun n ω => ?_, ?_⟩
  · by_cases hn : n = 0
    · simp only [hn, ite_true]; exact measurable_const
    · simp only [hn, ite_false]; exact (h1 n).comp hp
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false]
      refine le_trans (le_of_eq ?_) (h2 n fun i => X i ω)
      simp only [empiricalSup, pathShift_iterate, zero_add]
      refine iSup_congr fun f => iSup_congr fun _ => ?_
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      rw [← Real.eNorm_eq_ofReal_abs, empDev, Finset.sum_sub_distrib, mul_sub, Finset.sum_range]
      simp [inv_mul_cancel_left₀ hn']
  · filter_upwards [ae_of_ae_map hp.aemeasurable h3] with ω hω
    refine hω.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]

end DependentEmpiricalProcess
