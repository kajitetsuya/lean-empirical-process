/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.Chain
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Weak.ProhorovConversePolish

/-!
# Weak convergence of empirical processes without independence

* `exists_weakConv_of_tendstoInDistribution`: weak convergence of bounded processes from the finite-dimensional
  distributions and small oscillations in finite partitions.
* `exists_weakConv_empProcLInfOf`: the empirical process of observations with an arbitrary dependence converges weakly
  to a tight limit in `ℓ^∞` if its finite-dimensional distributions converge and its oscillation within the cells of a
  finite partition of the class is asymptotically small. The classical theorem has a semimetric; a partition is enough.
* `exists_weakConv_empProcLInfOf_of_centeredSum`: the same theorem in terms of centered sums.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒳 : Type*}
  [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}

/-- **Weak convergence of bounded processes** on varying probability spaces, from convergence of the finite-dimensional
distributions and asymptotic equicontinuity in the form of finite partitions. Measurability of suprema is not assumed. -/
theorem exists_weakConv_of_tendstoInDistribution {ι T : Type*} [Nonempty T] {l : Filter ι} [l.NeBot] {Ω : ι → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → LInf T}
    (hZ : ∀ n t, Measurable fun ω => Z n ω t) (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k φ, IsProbabilityMeasure (Lm k φ)]
    (hfidi : ∀ k (φ : Fin k → T), TendstoInDistribution (fun n ω => WithLp.toLp 2 fun j => Z n ω (φ j)) l id μ (Lm k φ))
    (hosc : ∀ x > 0, ∀ η > 0, ∃ (m : ℕ) (cell : T → Fin m), ∀ᶠ n in l,
      μ n {ω | ∃ s t : T, cell s = cell t ∧ x < |Z n ω s - Z n ω t|} ≤ ENNReal.ofReal η) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ Z l ν ∧ ∀ k (φ : Fin k → T), ν.map (coordVec φ) = Lm k φ := by
  have hfidi' : ∀ k (φ : Fin k → T), WeakConv μ (fun n ω => coordVec φ (Z n ω)) l (Lm k φ) := fun k φ => by
    have h := (weakConv_iff_tendstoInDistribution (fun n => (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun j => hZ n (φ j))) measurable_id).2 (hfidi k φ)
    rw [Measure.map_id] at h
    exact h
  have hcoord : ∀ t : T, AsymptoticallyTight μ (fun n ω => Z n ω t) l := fun t => by
    have h1 : WeakConv (D := ℝ) μ (fun n ω => Z n ω t) l ((Lm 1 ![t]).map fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      (hfidi' 1 ![t]).map (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) (by fun_prop)
    have : IsProbabilityMeasure ((Lm 1 ![t]).map fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    exact WeakConv.asymptoticallyTight_of_polishSpace (D := ℝ) h1
  have htight : AsymptoticallyTight μ Z l := by
    refine asymptoticallyTight_of_partition hcoord fun ε η hε hη => ?_
    obtain ⟨m, cell, h⟩ := hosc ε hε (η / 2) (half_pos hη)
    refine ⟨m, fun j => {t | cell t = j}, fun t => ⟨cell t, rfl⟩, lt_of_le_of_lt ?_
      ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη))⟩
    refine limsup_le_of_le (h := h.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn)
    obtain ⟨j, s, hs, t, ht, hst⟩ := hω
    exact ⟨s, t, (show cell s = j from hs).trans (show cell t = j from ht).symm, hst⟩
  obtain ⟨ν, hν, htν, hconv, hint⟩ := exists_weakConv_of_asymptoticallyTight Lm htight hfidi'
  refine ⟨ν, hν, htν, hconv, fun k φ => ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map (continuous_coordVec φ).aemeasurable g.continuous.aestronglyMeasurable]
  exact hint k φ g

/-- **Weak convergence of the empirical process** from convergence of the finite-dimensional distributions and
asymptotic equicontinuity in the form of finite partitions. The dependence of the observations is arbitrary, and
measurability of suprema is not assumed. -/
theorem exists_weakConv_empProcLInfOf [Nonempty 𝓕] (hX : ∀ i, Measurable (X i)) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hB : IsPointwiseCenteredBounded P 𝓕) (Lm : ∀ k, (Fin k → 𝓕) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k φ, IsProbabilityMeasure (Lm k φ)]
    (hfidi : ∀ k (φ : Fin k → 𝓕), TendstoInDistribution
      (fun (n : ℕ) ω => WithLp.toLp 2 fun j => empProc P (φ j).1 fun i : Fin n => X i ω) atTop id (fun _ => μ) (Lm k φ))
    (hosc : ∀ x > 0, ∀ η > 0, ∃ (m : ℕ) (cell : 𝓕 → Fin m), ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ f g : 𝓕, cell f = cell g ∧ x < |empProc P f.1 (fun i : Fin n => X i ω) -
        empProc P g.1 (fun i : Fin n => X i ω)|} ≤ ENNReal.ofReal η) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf P hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = Lm k φ :=
  exists_weakConv_of_tendstoInDistribution (Z := fun n ω => empProcLInfOf P hB fun i : Fin n => X i ω)
    (fun n f => by
      have h1 : ∀ i : Fin n, Measurable fun ω => f.1 (X i ω) - ∫ z, f.1 z ∂P := fun i =>
        ((hFm _ f.2).comp (hX i)).sub_const _
      exact (Finset.measurable_fun_sum Finset.univ fun i _ => h1 i).const_mul _) Lm hfidi hosc

omit [IsProbabilityMeasure μ] in
theorem inv_sqrt_mul_centeredSum {P : Measure 𝒳} (hXm : ∀ i, Measurable (X i)) (hP : ∀ i, μ.map (X i) = P)
    {f : 𝒳 → ℝ} (hf : Measurable f) (n : ℕ) (ω : Ω) :
    (√(n : ℝ))⁻¹ * centeredSum μ X n f ω = empProc P f fun i : Fin n => X i ω := by
  rw [centeredSum, empProc, ← Fin.sum_univ_eq_sum_range (fun i => f (X i ω) - ∫ ω, f (X i ω) ∂μ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hP i, integral_map (hXm i).aemeasurable hf.aestronglyMeasurable]

/-- **Weak convergence of the empirical process**, with the oscillation in terms of the centered sums of differences. -/
theorem exists_weakConv_empProcLInfOf_of_centeredSum [Nonempty 𝓕] (hX : ∀ i, Measurable (X i))
    (hP : ∀ i, μ.map (X i) = P) (hFm : ∀ f ∈ 𝓕, Measurable f) (hFi : ∀ f ∈ 𝓕, Integrable f P)
    (hB : IsPointwiseCenteredBounded P 𝓕) (Lm : ∀ k, (Fin k → 𝓕) → Measure (EuclideanSpace ℝ (Fin k)))
    [∀ k φ, IsProbabilityMeasure (Lm k φ)]
    (hfidi : ∀ k (φ : Fin k → 𝓕), TendstoInDistribution
      (fun (n : ℕ) ω => WithLp.toLp 2 fun j => empProc P (φ j).1 fun i : Fin n => X i ω) atTop id (fun _ => μ) (Lm k φ))
    (hosc : ∀ x > 0, ∀ η > 0, ∃ (m : ℕ) (cell : 𝓕 → Fin m), ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ f g : 𝓕, cell f = cell g ∧ x * √n < |centeredSum μ X n (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf P hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = Lm k φ := by
  refine exists_weakConv_empProcLInfOf hX hFm hB Lm hfidi fun x hx η hη => ?_
  obtain ⟨m, cell, h⟩ := hosc x hx η hη
  refine ⟨m, cell, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  refine (measure_mono fun ω hω => ?_).trans hn
  obtain ⟨f, g, hfg, hlt⟩ := hω
  refine ⟨f, g, hfg, ?_⟩
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  rw [← empProc_sub (hFi _ f.2) (hFi _ g.2), ← inv_sqrt_mul_centeredSum hX hP ((hFm _ f.2).sub (hFm _ g.2)), abs_mul,
    abs_of_pos (inv_pos.2 hsn), inv_mul_eq_div, lt_div_iff₀ hsn] at hlt
  exact hlt

end DependentEmpiricalProcess
