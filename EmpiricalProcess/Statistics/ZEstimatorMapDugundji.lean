/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DugundjiExtension
import EmpiricalProcess.Statistics.ZEstimatorMap

/-!
# The zero map with the inverse of the derivative extended by Dugundji's theorem

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.7, Lemma 3.10.36 (p. 544): the derivative of the zero map is
`z ↦ −Ψ̇_{θ₀}⁻¹(z(θ₀))`, where `Ψ̇_{θ₀}⁻¹` is the continuous inverse of `Ψ̇_{θ₀}` on its range.
The library's directional forms `ZEstimator.hadamardDirDiff_zeroMap` and
`ZEstimator.hadamardDirDiff_zeroMap_linf` (`Statistics/ZEstimatorMap.lean`) need a map
`G : 𝕃 → E` on all of `𝕃`, continuous at `0` and at the points `−z(θ₀)`, inverting the
derivative on the cone `ℝ₊ Ψ'(Θ − θ₀)`. Here `G` is constructed by Dugundji's extension theorem
from any `G₀` that is continuous on a closed set `R ⊆ 𝕃` containing that cone (for instance
the closure of the range of `Ψ̇_{θ₀}`, to which the continuous inverse of a bounded-below linear
`Ψ̇_{θ₀}` extends when `E` is complete) and inverts the derivative there.

## Main results

* `ZEstimator.hadamardDirDiff_zeroMap_dugundji` — `ZEstimator.hadamardDirDiff_zeroMap` (the
  perturbation form) with `G` continuous only on a closed set containing the cone.
* `ZEstimator.hadamardDirDiff_zeroMap_linf_dugundji` — the same for the book's setting
  `D = ℓ^∞(Θ, 𝕃)` (`ZEstimator.hadamardDirDiff_zeroMap_linf`, with the book's identifiability
  hypothesis).

## Literature input

Dugundji (1951), Theorem 4.1 (J. Dugundji, *An extension of Tietze's theorem*, Pacific J. Math.
1 (1951), 353–367), proved in `Statistics/DugundjiExtension.lean`
(`exists_continuous_extension_of_isClosed`). No result enters as a hypothesis.

## Deviations

* The extension of the book's continuous inverse from the range of `Ψ̇_{θ₀}` to its closure is
  not carried out: `G₀` is assumed continuous on a closed set `R` containing the cone.
* Off `R` (at `z` with `−z(θ₀) ∉ R`, where the book's formula is undefined; see the module
  docstring of `Statistics/ZEstimatorMap.lean`) the derivative is the value of the Dugundji
  extension, a continuous but otherwise arbitrary choice, and in general not linear; so only
  Hadamard *directional* differentiability is obtained, as in the directional forms.
-/

namespace EmpiricalProcess

open Set
open scoped ENNReal

namespace ZEstimator

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Lemma 3.10.36, general directional form, with the inverse given on a closed set**
(van der Vaart and Wellner (2023), p. 544): the hypotheses of
`ZEstimator.hadamardDirDiff_zeroMap`, except that `G₀ : 𝕃 → E` need only be continuous on a
closed set `R ⊆ 𝕃` containing the cone `{tΨ'(θ − θ₀) : θ ∈ Θ, t > 0}` and invert `Ψ'` there.
Then Dugundji's extension (Dugundji (1951), Theorem 4.1) of `G₀|_R` is a continuous
`G : 𝕃 → E` with `G = G₀` on `R`, and `φ` is Hadamard directionally differentiable at `0`
tangentially to `evalContSubmodule ev Θ θ₀` with derivative `z ↦ G(−ev_{θ₀}(z))`. -/
theorem hadamardDirDiff_zeroMap_dugundji {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Θ : Set E} {θ0 : E} {Ψ Ψ' : E → F} {ev : E → D →L[ℝ] F} {C : ℝ} {φ : D → E}
    {Dφ : Set D} (hφ : ∀ d ∈ Dφ, φ d ∈ Θ ∧ Ψ (φ d) + ev (φ d) d = 0) (hφ0 : φ 0 = θ0)
    (hzero : Ψ θ0 = 0)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ ∈ Θ, ‖Ψ θ‖ < δ → ‖θ - θ0‖ < ε)
    (hev : ∀ θ ∈ Θ, ‖ev θ‖ ≤ C) (hdiff : FrechetDirDiff Ψ Θ θ0 Ψ') {G₀ : F → E} {R : Set F}
    (hR : IsClosed R) (hG₀ : ContinuousOn G₀ R)
    (hcone : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → t • Ψ' (θ - θ0) ∈ R)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G₀ (t • Ψ' (θ - θ0)) = t • (θ - θ0)) :
    ∃ G : F → E, Continuous G ∧ EqOn G G₀ R ∧
      HadamardDirDiff φ Dφ 0 (evalContSubmodule ev Θ θ0) (fun z => G (-(ev θ0 z))) := by
  obtain ⟨G, hG, hGR, -⟩ := exists_continuous_extension_of_isClosed hR hG₀
  exact ⟨G, hG, hGR, hadamardDirDiff_zeroMap hφ hφ0 hzero hident hev hdiff hG.continuousAt
    (fun θ hθ t ht => by rw [hGR (hcone θ hθ t ht)]; exact hGinv θ hθ t ht)
    (fun _ _ => hG.continuousAt)⟩

/-- **Lemma 3.10.36** (van der Vaart and Wellner (2023), p. 544), in the book's setting
`D = ℓ^∞(Θ, 𝕃)` and directional form, with the inverse given on a closed set: the hypotheses of
`ZEstimator.hadamardDirDiff_zeroMap_linf` (`Ψ` one-to-one on `Θ` with inverse continuous at
`0`), except that `G₀` need only be continuous on a closed set `R ⊆ 𝕃` containing the cone
`{tΨ'(θ − θ₀) : θ ∈ Θ, t > 0}` and invert `Ψ'` there. Then Dugundji's extension (Dugundji
(1951), Theorem 4.1) of `G₀|_R` is a continuous `G` with `G = G₀` on `R`, and `φ` is Hadamard
directionally differentiable at `Ψ` tangentially to the maps continuous at `θ₀`, with
derivative `z ↦ G(−z(θ₀))`. -/
theorem hadamardDirDiff_zeroMap_linf_dugundji {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ)
    {Ψ Ψ' : E → F} {Ψb : lp (fun _ : Θ => F) ∞} (hΨb : ∀ θ (hθ : θ ∈ Θ), Ψb ⟨θ, hθ⟩ = Ψ θ)
    (hinj : InjOn Ψ Θ) (hzero : Ψ θ0 = 0)
    (hinv : ContinuousWithinAt (Function.invFunOn Ψ Θ) (Ψ '' Θ) 0)
    (hdiff : FrechetDirDiff Ψ Θ θ0 Ψ') {G₀ : F → E} {R : Set F} (hR : IsClosed R)
    (hG₀ : ContinuousOn G₀ R) (hcone : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → t • Ψ' (θ - θ0) ∈ R)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G₀ (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    {φ : lp (fun _ : Θ => F) ∞ → E} {Dφ : Set (lp (fun _ : Θ => F) ∞)}
    (hφ : ∀ z ∈ Dφ, ∃ h : φ z ∈ Θ, z ⟨φ z, h⟩ = 0) (hΨD : Ψb ∈ Dφ) :
    ∃ G : F → E, Continuous G ∧ EqOn G G₀ R ∧
      HadamardDirDiff φ Dφ Ψb (evalContSubmodule (linfEval F Θ) Θ θ0)
        (fun z => G (-(z ⟨θ0, hθ0⟩))) := by
  obtain ⟨G, hG, hGR, -⟩ := exists_continuous_extension_of_isClosed hR hG₀
  exact ⟨G, hG, hGR, hadamardDirDiff_zeroMap_linf hθ0 hΨb hinj hzero hinv hdiff hG.continuousAt
    (fun θ hθ t ht => by rw [hGR (hcone θ hθ t ht)]; exact hGinv θ hθ t ht)
    (fun _ _ => hG.continuousAt) hφ hΨD⟩

end ZEstimator

end EmpiricalProcess
