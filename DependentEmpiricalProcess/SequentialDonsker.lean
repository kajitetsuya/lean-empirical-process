/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.SequentialProcess
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Donsker.SequentialDonsker
import EmpiricalProcess.Donsker.SequentialConverse
import EmpiricalProcess.Symmetrization.Measurability

/-!
# Donsker classes are functionally Donsker, for strongly mixing sequences

* `exists_cells_of_weakConv`: a sequence that converges weakly to a tight limit has small oscillation within the cells of
  a finite partition of the index set.
* `exists_cells_of_weakConv_empProcLInfOf`: then all partial sums have small oscillation within the cells of a partition.
* `exists_weakConv_seqEmpProcLInfOf`: if the empirical process of a strictly stationary strongly mixing sequence converges
  weakly to a tight limit, then so does the sequential empirical process. So every Donsker theorem of this library for
  stationary sequences holds in the functional form.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess LongRunVariance StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

/-- **Weak convergence to a tight limit gives finite partitions.** The oscillation within the cells of a suitable finite
partition of the index set is small with high probability. -/
theorem exists_cells_of_weakConv {ι T : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → LInf T} {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    [∀ n, IsProbabilityMeasure (μ n)]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) (hw : WeakConv μ Z l ν)
    {x η : ℝ} (hx : 0 < x) (hη : 0 < η) : ∃ (m : ℕ) (cell : T → Fin m), ∀ᶠ n in l,
      μ n {ω | ∃ s t : T, cell s = cell t ∧ x < |Z n ω s - Z n ω t|} ≤ ENNReal.ofReal η := by
  obtain ⟨htb, heq⟩ := asymptoticallyEquicontinuous_truncDist_of_weakConv hν hw
  let _ := truncPseudoMetric ν
  obtain ⟨δ, hδ, hlim⟩ := heq x η hx hη
  obtain ⟨S, hS, hcov⟩ := Metric.totallyBounded_iff.1 htb (δ / 2) (half_pos hδ)
  have : Finite S := hS
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  have h1 : ∀ t : T, ∃ y : S, dist t y < δ / 2 := fun t => by
    obtain ⟨y, hy, hty⟩ := mem_iUnion₂.1 (hcov (mem_univ t))
    exact ⟨⟨y, hy⟩, hty⟩
  choose y hy using h1
  refine ⟨m, fun t => e (y t), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlim] with n hn
  refine (measure_mono ?_).trans hn.le
  rintro ω ⟨s, t, hst, h⟩
  have h2 : y s = y t := e.injective hst
  refine ⟨s, t, ?_, h⟩
  have h3 := dist_triangle_right s t (y s : T)
  have h4 := hy s
  have h5 := hy t
  rw [← h2] at h5
  linarith

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}

omit [IsProbabilityMeasure μ] in
theorem seqProcLInf_eq (hXm : ∀ i, Measurable (X i)) {P : Measure 𝒳} (hP : ∀ i, μ.map (X i) = P)
    (hfm : ∀ f ∈ 𝓕, Measurable f) (hB : IsPointwiseCenteredBounded P 𝓕) (hB' : IsCenteredBounded μ X 𝓕) (n : ℕ) (ω : Ω) :
    seqProcLInf hB' n ω = seqEmpProcLInfOf P hB n fun i => X i ω := by
  ext p
  rw [seqProcLInf_apply, seqEmpProcLInfOf_apply, seqEmpProc, centeredSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hP i, integral_map (hXm i).aemeasurable (hfm _ p.2.2).aestronglyMeasurable]

/-- **The oscillation of all partial sums.** If the empirical process converges weakly to a tight limit, the partial sums up to
the time `n` have small oscillation at the scale `√n` within the cells of a finite partition of the class. -/
theorem exists_cells_of_weakConv_empProcLInfOf [Nonempty 𝓕] (hXm : ∀ i, Measurable (X i)) (hPi : ∀ i, μ.map (X i) = μ.map (X 0))
    (hE : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F) (hfm : ∀ f ∈ 𝓕, Measurable f) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν)
    {x η : ℝ} (hx : 0 < x) (hη : 0 < η) : ∃ (m : ℕ) (cell : 𝓕 → Fin m), ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      μ {ω | ∃ f g : 𝓕, cell f = cell g ∧ x * √n < |centeredSum μ X k (fun y => f.1 y - g.1 y) ω|} ≤ ENNReal.ofReal η := by
  have : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  have hfi : ∀ f ∈ 𝓕, Integrable f (μ.map (X 0)) := fun f hf =>
    ((hE.memLp_two 0).integrable one_le_two).mono' (hfm f hf).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hfF f hf x)
  obtain ⟨m, cell, hcell⟩ := exists_cells_of_weakConv hν hw hx hη
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hcell
  refine ⟨m, cell, eventually_forall_measure_le (l := atTop) (N := fun n : ℕ => n) (μ := fun _ => μ) (X := fun _ => X)
    tendsto_id (fun _ => hXm) (fun _ => hPi) hE hfm hfF hx hη (n₀ := n₀) (.of_forall fun n k hk _ => ?_)⟩
  refine (measure_mono ?_).trans (hn₀ k hk)
  rintro ω ⟨f, g, hfg, h1⟩
  refine ⟨f, g, hfg, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [centeredSum] at h1
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  rw [empProcLInfOf_apply, empProcLInfOf_apply, ← empProc_sub (hfi _ f.2) (hfi _ g.2),
    ← inv_sqrt_mul_centeredSum hXm hPi ((hfm _ f.2).sub (hfm _ g.2)), abs_mul, abs_of_pos (inv_pos.2 hs),
    lt_inv_mul_iff₀ hs, mul_comm]
  exact h1

/-- **Donsker classes are functionally Donsker.** If the empirical process of a strictly stationary strongly mixing
sequence converges weakly in `ℓ^∞(𝓕)` to a tight limit, the sequential empirical process
`(s, f) ↦ n^(-1/2) ∑ i < ⌊n s⌋, (f (X i) - P f)` converges weakly in `ℓ^∞([0, 1] × 𝓕)` to a tight limit with centered
normal finite-dimensional distributions, with the covariances `min s t` times the long-run covariances. The envelope
satisfies the condition for the central limit theorem of Doukhan, Massart, and Rio. -/
theorem exists_weakConv_seqEmpProcLInfOf [Nonempty 𝓕] (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (h𝓕 : IsPointwiseMeasurable 𝓕) (hF : Measurable F)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hFb : betaNormSq (μ.map (X 0)) b F ≠ ∞)
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν) :
    ∃ ν' : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInfOf (μ.map (X 0)) hB n fun i => X i ω) atTop ν' ∧
      ∀ k (φ : Fin k → Icc (0 : ℝ) 1 × 𝓕), ν'.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        min ((φ i).1 : ℝ) (φ j).1 * longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i).2 (φ j).2) := by
  have hXm := hX.measurable
  have hPi := (hst.isPairwiseStationary hXm).map_eq
  have : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF _ (Classical.arbitrary 𝓕).2 x)
  have hE : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F := isUniformEnvelope_of_betaNormSq_ne_top hF hF0 hFb
  have hFi : Integrable F (μ.map (X 0)) := (hE.memLp_two 0).integrable one_le_two
  have hFX : ∀ i, Integrable (fun ω => F (X i ω)) μ := fun i => by
    have h1 : Integrable F (μ.map (X i)) := by rw [hPi i]; exact hFi
    exact h1.comp_measurable (hXm i)
  obtain ⟨hfm, 𝓖, h𝓖, h𝓖c, happrox⟩ := h𝓕
  have hfi : ∀ f ∈ 𝓕, Integrable f (μ.map (X 0)) := fun f hf =>
    hFi.mono' (hfm f hf).aestronglyMeasurable (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF f hf x)
  have hfX : ∀ f ∈ 𝓕, ∀ i, Integrable (fun ω => f (X i ω)) μ := fun f hf i =>
    (hFX i).mono' ((hfm f hf).comp (hXm i)).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hfF f hf _)
  have hB' : IsCenteredBounded μ X 𝓕 := isCenteredBounded_of_envelope hfF hFX
  have key := exists_weakConv_seqProcLInf (l := atTop) (N := fun n : ℕ => n) (μ := fun _ => μ) (𝒢 := fun _ => 𝒢)
    (ℱ := fun _ => ℱ) (X := fun _ => X) (Γ := lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) tendsto_id (fun _ => hX)
    (fun _ => hst) hb hE hfm hfF h𝓖 h𝓖c happrox (fun k f g => tendsto_const_nhds) (fun x hx η hη => ?_) fun _ => hB'
  · simpa only [seqProcLInf_eq hXm hPi hfm hB hB'] using key
  exact exists_cells_of_weakConv_empProcLInfOf hXm hPi hE hfm hfF hB hν hw hx hη

end DependentEmpiricalProcess
