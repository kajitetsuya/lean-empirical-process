/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethod

/-!
# Example 3.10.2 on a domain `D_φ ≠ D`

van der Vaart and Wellner (2023), Example 3.10.2 (p. 519): for maps `φ : D_φ ⊂ ℝᵏ → ℝᵐ`,
Hadamard differentiability is equivalent to the usual differentiability of calculus.
`hadamardDiff_univ_iff_hasFDerivAt` (`EmpiricalProcess.Statistics.DeltaMethod`) treats
`D_φ = D`; here the domain `D_φ` is an arbitrary subset of a finite-dimensional space, and the
usual differentiability is differentiability within `D_φ` (Mathlib's `HasFDerivWithinAt`).

## Main declarations

* `hadamardDiff_univ_iff_hasFDerivWithinAt`: **Example 3.10.2**, finite-dimensional case, for
  any domain `D_φ`.
-/

namespace EmpiricalProcess

open Filter Topology Set Metric

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {φ : D → E} {Dφ : Set D} {θ : D}

/-- **Example 3.10.2** (p. 519), finite-dimensional case on a domain `D_φ ⊆ D`: for a
finite-dimensional `D`, Hadamard differentiability at `θ` within `D_φ` (tangentially to `D`)
with derivative the continuous linear map `φ'` is equivalent to differentiability at `θ` within
`D_φ` in the usual (Fréchet) sense. The equivalence holds for each fixed `φ'`; when `D_φ` is thin
(e.g. empty interior, or `θ ∉ closure D_φ`) both sides may hold for many `φ'`, and the book's
identification of the derivative with the matrix of partial derivatives (which needs interior
points) is not restated. -/
theorem hadamardDiff_univ_iff_hasFDerivWithinAt [FiniteDimensional ℝ D] {φ' : D →L[ℝ] E} :
    HadamardDiff φ Dφ θ univ φ' ↔ HasFDerivWithinAt φ φ' Dφ θ := by
  refine ⟨fun hd => ?_, fun hf => HasFDerivWithinAt.hadamardDiff hf univ⟩
  rw [hasFDerivWithinAt_iff_tendsto, tendsto_iff_seq_tendsto]
  intro x hx
  obtain ⟨hx0, hmem⟩ := tendsto_nhdsWithin_iff.1 hx
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  by_cases hfr : ∃ᶠ j in atTop, x (ns j) = θ
  · obtain ⟨ms, hms, hms'⟩ := extraction_of_frequently_atTop hfr
    refine ⟨ms, tendsto_const_nhds.congr fun j => ?_⟩
    simp [hms' j]
  · have hne : ∃ᶠ j in atTop, x (ns j) ≠ θ ∧ x (ns j) ∈ Dφ :=
      (not_frequently.1 hfr).frequently.and_eventually (hns.eventually hmem)
    obtain ⟨ms, hms, hne'⟩ := extraction_of_frequently_atTop hne
    set y : ℕ → D := fun j => x (ns (ms j)) with hy
    have hy0 : Tendsto (fun j => y j - θ) atTop (𝓝 0) := by
      have := (hx0.comp (hns.comp hms.tendsto_atTop)).sub_const θ
      simpa [Function.comp_def, sub_self] using this
    set t : ℕ → ℝ := fun j => ‖y j - θ‖ with ht
    have htpos : ∀ j, 0 < t j := fun j => norm_pos_iff.2 (sub_ne_zero.2 (hne' j).1)
    set u : ℕ → D := fun j => (t j)⁻¹ • (y j - θ) with hu
    have hus : ∀ j, u j ∈ sphere (0 : D) 1 := fun j => by
      rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos (htpos j), inv_mul_cancel₀ (htpos j).ne']
    obtain ⟨a, -, ψ, hψ, hua⟩ := (isCompact_sphere (0 : D) 1).tendsto_subseq hus
    have ht0 : Tendsto (fun j => t (ψ j)) atTop (𝓝 0) := by
      have := (hy0.norm).comp hψ.tendsto_atTop
      simpa [Function.comp_def] using this
    have hyu : ∀ j, y j = θ + t j • u j := fun j => by
      rw [hu, smul_smul, mul_inv_cancel₀ (htpos j).ne', one_smul, add_sub_cancel]
    have key := hd.tendsto (fun j => t (ψ j)) (fun j => u (ψ j)) a trivial
      (fun j => (htpos _).ne') ht0 hua (fun j => by rw [← hyu]; exact (hne' (ψ j)).2)
    have hlin := ((φ'.continuous.tendsto a).comp hua)
    have hdiff := (key.sub hlin).norm
    rw [sub_self, norm_zero] at hdiff
    refine ⟨ms ∘ ψ, hdiff.congr fun j => ?_⟩
    simp only [Function.comp_apply]
    change ‖(t (ψ j))⁻¹ • (φ (θ + t (ψ j) • u (ψ j)) - φ θ) - φ' (u (ψ j))‖ =
      ‖y (ψ j) - θ‖⁻¹ * ‖φ (y (ψ j)) - φ θ - φ' (y (ψ j) - θ)‖
    rw [← hyu]
    have hy' : y (ψ j) - θ = t (ψ j) • u (ψ j) := by rw [hyu]; abel
    have htn : ‖y (ψ j) - θ‖ = t (ψ j) := rfl
    have hre : (t (ψ j))⁻¹ • (φ (y (ψ j)) - φ θ) - φ' (u (ψ j)) =
        (t (ψ j))⁻¹ • (φ (y (ψ j)) - φ θ - t (ψ j) • φ' (u (ψ j))) := by
      rw [smul_sub (t (ψ j))⁻¹ (φ (y (ψ j)) - φ θ), smul_smul, inv_mul_cancel₀ (htpos _).ne',
        one_smul]
    rw [hre, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (htpos _), htn, ← map_smul, ← hy']

end EmpiricalProcess
