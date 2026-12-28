/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Sequential

/-!
# Theorem 2.12.1: functionally Donsker implies Donsker

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12.1,
Theorem 2.12.1 (p. 317): a class is functionally Donsker iff it is Donsker. The direction
"Donsker ⇒ functionally Donsker" is `exists_weakConv_seqEmpProcLInf` in
`EmpiricalProcess.Donsker.Sequential`. This file proves the other direction as in the book's
proof (p. 317): `𝔾ₙ(f) = ℤₙ(1, f)`, and the restriction `z ↦ z(1, ·)` from
`ℓ^∞([0, 1] × 𝓕)` to `ℓ^∞(𝓕)` is continuous, so the continuous mapping theorem applies.

## Main results

* `restrictOneLInf`: the restriction map `z ↦ z(1, ·)`, `1`-Lipschitz.
* `exists_weakConv_empProcLInfOf_of_seqEmpProcLInf`: **Theorem 2.12.1, "functionally Donsker ⇒
  Donsker"**, for any sequence `X` on any probability space (no independence or law
  hypothesis is used: the statement is a deterministic consequence of `ℤₙ(1, ·) = 𝔾ₙ`). The
  limit is the image of the functional limit under the restriction, and it is tight.
* `isDonsker_of_seqEmpProcLInf`: the same on the canonical space, in the form of the library's
  `IsDonsker`.

## Conventions

The sequential process `seqEmpProcLInf` of the library is defined for classes with an integrable
envelope (its paths must be bounded); the converse is stated for such classes. This envelope is
a restriction of this file, not of the book: the book's Theorem 2.12.1 has no envelope
hypothesis. The converse in the book's generality, for the process `seqEmpProcLInfOf` defined
under pointwise finiteness alone, is `IsFunctionalDonsker.isDonsker` in
`EmpiricalProcess.Donsker.SequentialDonsker`. The book's "functionally Donsker" requires a tight
limit, which is a hypothesis here.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The restriction `z ↦ z(1, ·)` from `ℓ^∞([0, 1] × T)` to `ℓ^∞(T)` (p. 317). -/
noncomputable def restrictOneLInf {T : Type*} (z : LInf (Set.Icc (0 : ℝ) 1 × T)) : LInf T :=
  ⟨fun t => z ((1 : Set.Icc (0 : ℝ) 1), t), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨t, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

@[simp]
theorem restrictOneLInf_apply {T : Type*} (z : LInf (Set.Icc (0 : ℝ) 1 × T)) (t : T) :
    restrictOneLInf z t = z ((1 : Set.Icc (0 : ℝ) 1), t) := rfl

theorem lipschitzWith_restrictOneLInf {T : Type*} :
    LipschitzWith 1 (restrictOneLInf (T := T)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) ((1 : Set.Icc (0 : ℝ) 1), t)
  simpa using h

theorem continuous_restrictOneLInf {T : Type*} : Continuous (restrictOneLInf (T := T)) :=
  lipschitzWith_restrictOneLInf.continuous

/-- The image of a tight Borel probability measure under a continuous map between metric spaces
is tight: `ν(K) ≤ (ν ∘ g⁻¹)(g K)` and `g K` is compact. -/
theorem tight_map_of_continuous {D E : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [BorelSpace D] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {ν : Measure D} (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K) {g : D → E} (hg : Continuous g) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν.map g K := by
  intro ε hε
  obtain ⟨K, hK, hνK⟩ := hν ε hε
  refine ⟨g '' K, hK.image hg, hνK.trans ?_⟩
  rw [Measure.map_apply hg.measurable (hK.image hg).isClosed.measurableSet]
  exact measure_mono (subset_preimage_image g K)

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- `ℤₙ(1, ·) = 𝔾ₙ` as elements of `ℓ^∞(𝓕)` (p. 316). -/
theorem restrictOneLInf_seqEmpProcLInf {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : ℕ) (x : ℕ → 𝒳) :
    restrictOneLInf (seqEmpProcLInf P hGi hG n x) =
      empProcLInfOf P (isPointwiseCenteredBounded_of_envelope hGi hG) (fun i : Fin n => x i) := by
  ext f
  rw [restrictOneLInf_apply, seqEmpProcLInf_apply, empProcLInfOf_apply]
  exact seqEmpProc_one P n x f

/-- **Theorem 2.12.1, "functionally Donsker ⇒ Donsker"** (van der Vaart and Wellner (2023),
p. 317, first paragraph of the proof). If the sequential empirical process
`ℤₙ(s, f) = n^{-1/2} ∑_{i<⌊ns⌋} (f(Xᵢ) − Pf)` of a class with an integrable envelope converges
weakly in `ℓ^∞([0, 1] × 𝓕)` to a tight Borel probability measure `ν`, then the empirical process
`𝔾ₙ = ℤₙ(1, ·)` converges weakly in `ℓ^∞(𝓕)` to the tight law `ν ∘ R⁻¹`, `R z = z(1, ·)`.
No independence or identical distribution is used. The integrable envelope `G` is a restriction
of the library (it is needed to define `seqEmpProcLInf`); the book's theorem has no such
hypothesis. -/
theorem exists_weakConv_empProcLInfOf_of_seqEmpProcLInf {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInf P hGi hG n (fun i => X i ω))
      atTop ν) :
    IsProbabilityMeasure (ν.map restrictOneLInf) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν.map restrictOneLInf K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf P
        (isPointwiseCenteredBounded_of_envelope hGi hG) (fun i : Fin n => X i ω)) atTop
        (ν.map restrictOneLInf) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff continuous_restrictOneLInf.aemeasurable).2 ‹_›,
    tight_map_of_continuous hνt continuous_restrictOneLInf, ?_⟩
  have h := hw.map continuous_restrictOneLInf
  simp_rw [restrictOneLInf_seqEmpProcLInf] at h
  exact h

/-- **Theorem 2.12.1, "functionally Donsker ⇒ Donsker"**, on the canonical space `(𝒳^∞, P^∞)`
and for the library's predicate `IsDonsker` (p. 317). -/
theorem isDonsker_of_seqEmpProcLInf [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInf P hGi hG n (fun i => canonSample i ω)) atTop ν) :
    IsDonsker P 𝓕 := by
  obtain ⟨h1, h2, h3⟩ := exists_weakConv_empProcLInfOf_of_seqEmpProcLInf hGi hG hνt hw
  exact ⟨isPointwiseCenteredBounded_of_envelope hGi hG, _, h1, h2, h3⟩

end EmpiricalProcess
