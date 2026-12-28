/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess

/-!
# Example: joint limit law of two sample quantiles

For an i.i.d. sample from the uniform law on `[0, 1]`, the centered and `√n`-scaled sample
quantiles at two levels `0 < p ≤ q < 1` converge jointly to a centered Gaussian vector whose
covariance matrix is that of a Brownian bridge at `p` and `q`, namely `min(s, t) − st`
(`uniform_pair`). For the first and third quartiles the variances are `3/16` and the covariance
is `1/16` (`uniform_quartiles`).

The example specializes the library's quantile-process theorem
`weakConv_empiricalQuantileProcess_marginals` (van der Vaart and Wellner (2023), Example 3.10.25,
p. 533: the functional delta method for the inverse map). The caller supplies one hypothesis,
the local expansion of the distribution function at the quantiles with positive slope, uniformly
over the levels `u ∈ [p, q]`. For the uniform law the distribution function is the identity near
`[p, q]`, so the slope is `1` and the remainder vanishes (`hexp` in the proof of `uniform_pair`).

Positive semidefiniteness of the covariance matrix (`bridgeMatrix_posSemidef`) is used for the
second conjunct of the conclusions. Mathlib's `multivariateGaussian 0 S` is the Dirac mass at `0`
when `S` is not positive semidefinite, so the conjunct `cov[…; G] = S i j` certifies that `G` is
the intended Gaussian law.

The sample is the coordinate process `canonSample` under `canonLaw unifUnitIcc`, the law of an
i.i.d. sequence on `ℝ^ℕ`. `empCdfLInf` is the empirical distribution function as an element of
`ℓ^∞`. `genInvLInf T B` is the left-continuous inverse `u ↦ inf {x : u ≤ B x}` restricted to the
levels `u ∈ T` (for the empirical distribution function, an order statistic); by
convention it is `0` if that map is unbounded on `T`, which does not occur in this example.
-/

open MeasureTheory ProbabilityTheory Filter Set
open EmpiricalProcess

namespace EmpiricalProcessExamples.Quartiles

/-- The two endpoints, indexed in increasing order. -/
def levels (p q : ℝ) (hpq : p ≤ q) : Fin 2 → Icc p q :=
  ![⟨p, le_rfl, hpq⟩, ⟨q, hpq, le_rfl⟩]

/-- The matrix `(min(rᵢ, rⱼ) − rᵢ rⱼ)ᵢⱼ`, the covariance of a Brownian bridge at `r`. -/
noncomputable def bridgeMatrix (r : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => min (r i) (r j) - r i * r j

private theorem bridgeMatrix_posSemidef (r : Fin 2 → ℝ) (hr : ∀ i, r i ∈ Icc 0 1) :
    (bridgeMatrix r).PosSemidef := by
  let f : Fin 2 → ℝ → ℝ := fun i => negIicDiv (r i) 1
  have hS := posSemidef_empiricalCovMatrix (μ := canonLaw unifUnitIcc) (X := canonSample)
    (f := f) (fun i => memLp_comp_canonSample_zero (memLp_negIicDiv unifUnitIcc (r i) 1))
  have hEq : empiricalCovMatrix (canonLaw unifUnitIcc) canonSample f = bridgeMatrix r := by
    ext i j
    rw [empiricalCovMatrix_canonLaw_apply unifUnitIcc (fun i => measurable_negIicDiv (r i) 1)]
    rw [covariance_negIicDiv, (monotone_cdf unifUnitIcc).map_min, cdf_unifUnitIcc (hr i),
      cdf_unifUnitIcc (hr j)]
    simp [bridgeMatrix]
  exact hEq ▸ hS

/-- Joint weak convergence for two interior uniform quantiles, including the
covariances of the actual Gaussian law. -/
theorem uniform_pair {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    let r := levels p q hpq
    let S := bridgeMatrix (fun i => (r i : ℝ))
    let G := multivariateGaussian 0 S
    WeakConv (fun _ : ℕ => canonLaw unifUnitIcc) (fun n ω => coordVec r
      (Real.sqrt n •
        (genInvLInf (Icc p q) (empCdfLInf (fun i : Fin n => canonSample i ω)) -
          genInvLInf (Icc p q) (cdfLInf unifUnitIcc)))) atTop G ∧
    (∀ i j, cov[fun x => x i, fun x => x j; G] = S i j) := by
  dsimp only
  have hexp : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc p q, ∀ x,
      |x - id u| < δ → |cdf unifUnitIcc x - u - 1 * (x - id u)| ≤ η * |x - id u| := by
    intro η hη
    refine ⟨min p (1 - q), lt_min hp (sub_pos.mpr hq), ?_⟩
    intro u hu x hx
    have hx' : |x - u| < min p (1 - q) := hx
    obtain ⟨hl, hh⟩ := abs_lt.mp hx'
    have hx01 : x ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hu.1, min_le_left p (1 - q)],
       by linarith [hu.2, min_le_right p (1 - q)]⟩
    rw [cdf_unifUnitIcc hx01]
    simp only [id, one_mul, sub_self, abs_zero]
    positivity
  obtain ⟨L, _, hL, hMarginal⟩ := weakConv_empiricalQuantileProcess_marginals unifUnitIcc
    (ξ := id) (a := fun _ => 1) (a₀ := 1) one_pos (fun _ _ => le_rfl) hexp
  let r := levels p q hpq
  have hMap := hL.map (continuous_coordVec r)
  have hLaw : L.map (coordVec r) =
      multivariateGaussian 0 (bridgeMatrix (fun i => (r i : ℝ))) := by
    simpa [bridgeMatrix] using hMarginal 2 r
  rw [hLaw] at hMap
  refine ⟨hMap, covariance_eval_multivariateGaussian (bridgeMatrix_posSemidef _ ?_)⟩
  intro i
  exact ⟨hp.le.trans (r i).property.1, (r i).property.2.trans hq.le⟩

/-- The quartile vector converges jointly to a centered Gaussian law whose covariance matrix has
diagonal entries 3/16 and off-diagonal entries 1/16. These are its actual covariances. -/
theorem uniform_quartiles :
    let r := levels (1 / 4) (3 / 4) (by norm_num)
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 16, 1 / 16; 1 / 16, 3 / 16]
    let G := multivariateGaussian 0 S
    WeakConv (fun _ : ℕ => canonLaw unifUnitIcc) (fun n ω => coordVec r
      (Real.sqrt n •
        (genInvLInf (Icc (1 / 4 : ℝ) (3 / 4))
            (empCdfLInf (fun i : Fin n => canonSample i ω)) -
          genInvLInf (Icc (1 / 4 : ℝ) (3 / 4)) (cdfLInf unifUnitIcc)))) atTop G ∧
    (∀ i j, cov[fun x => x i, fun x => x j; G] = S i j) := by
  dsimp only
  have h := uniform_pair (p := 1 / 4) (q := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  have hS : bridgeMatrix (fun i => (levels (1 / 4) (3 / 4) (by norm_num) i : ℝ)) =
      !![3 / 16, 1 / 16; 1 / 16, 3 / 16] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [levels, bridgeMatrix, min_def]
  rw [hS] at h
  exact h

end EmpiricalProcessExamples.Quartiles
