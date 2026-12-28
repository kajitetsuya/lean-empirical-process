/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.SudakovSharp
import EmpiricalProcess.Donsker.SudakovEntropy
import EmpiricalProcess.Donsker.LipschitzGaussianization

/-!
# Sudakov's inequality with the constant `√(2π log 2)` in entropy form

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., Appendix
A.2, Proposition A.2.6 (p. 607), first assertion, in covering- and packing-number form with the
book's constant `√(2π log 2)` and the book's functional: with `A = univ` the bound is the book's
`ε √(log N(ε, T, ρ)) ≤ √(2π log 2) E sup_{t ∈ T} 𝔾ₜ` (with `d = ρ`), and for `A ⊆ T` it is the same
bound for the restricted process.

The Gaussian conventions are those of `EmpiricalProcess.Donsker.SudakovEntropy`: `ν` is a Borel
law on `ℓ^∞(T)` whose finite-dimensional marginals are centered Gaussian with covariance kernel
`Γ` (`ν.map (coordVec c) = multivariateGaussian 0 (Γ(cᵢ, cⱼ))`), the pseudometric of `T` is
dominated by the intrinsic (standard-deviation) semimetric,
`d(s, t)² ≤ Γ(s, s) − 2 Γ(s, t) + Γ(t, t)` (equality is allowed: `d = ρ`), and
`∫ ‖z‖ dν < ∞`. Covering numbers `N(ε, A)` and packing numbers `D(ε, A)` are Mathlib's
`Metric.coveringNumber` and `Metric.packingNumber` (in `ℕ∞`, read in `ℕ` through `toNat`).

## Main results

* `mul_sqrt_log_coveringNumber_le_gaussSup`, `mul_sqrt_log_packingNumber_le_gaussSup`:
  **Proposition A.2.6, first assertion, with the book's constant**: for every `A ⊆ T` and
  `ε > 0`, `N(ε, A) ≤ D(ε, A) < ∞` and
  `ε √(log D(ε, A)) ≤ √(2π log 2) E sup_{t ∈ A} 𝔾ₜ` (`gaussSup ν A`); `A = univ` gives the
  book's `N(ε, T, ρ)` and `E sup_{t ∈ T} 𝔾ₜ`.
* `mul_sqrt_log_card_le_gaussSup`: the same bound for every finite `ε`-separated `F ⊆ A`
  (Mathlib's `IsSeparated`: pairwise distance `> ε`; the book's proof uses `≥ ε`), with `#F` in
  place of `D(ε, A)`.
* `gaussSup_nonneg`: `E sup_{t ∈ A} 𝔾ₜ ≥ 0`.
* `mul_sqrt_log_coveringNumber_le_gaussSup_example`: non-vacuity, for the law of the path
  `t ↦ ξ t` on `[0, 1]`, `ξ ~ N(0, 1)`, whose intrinsic semimetric is `|s − t|`.

## Route

The book's: the coordinates of a finite `ε`-separated set `F = {t₁, …, t_N}` form the centered
Gaussian vector `√S ξ` (`S = (Γ(tᵢ, tⱼ))`, `LipschitzGaussianization.map_mulVec_gaussPi`), whose
increments are at least `ε`; `SudakovSharp.sudakov_minoration_sharp` (Slepian's inequality and
`E max_{i ≤ N} Zᵢ ≥ (π log 2)^{−1/2} √(log N)`) gives
`ε √(log N) ≤ √(2π log 2) E maxᵢ 𝔾_{tᵢ} ≤ √(2π log 2) E sup_{t ∈ A} 𝔾ₜ`, and a bound on all
separated subsets bounds the packing number.

## Deviations

* The book states the bound for a separable Gaussian process with `ρ` its intrinsic semimetric;
  here the process is a law on `ℓ^∞(T)` (bounded paths) and any pseudometric `d ≤ ρ` is allowed
  (separation in `d` implies separation in `ρ`).
* The integrability `∫ ‖z‖ dν < ∞` is a hypothesis, as in `EmpiricalProcess.Donsker.SudakovEntropy`
  (true for such laws via Proposition A.2.3, not formalized in this generality).
* Covering numbers are Mathlib's: closed balls with centres in the set, where the book uses
  open balls with arbitrary centres. A closed `ε'`-ball lies in the open `ε`-ball for `ε' < ε`,
  so the book's `N_book(ε) ≤ N(ε')` for every `ε' < ε`; hence
  `ε' √(log N_book(ε)) ≤ √(2π log 2) E sup 𝔾`, and letting `ε' ↑ ε` gives the book's bound for
  every `ε`, hence its `sup_{ε > 0}` form. The bound is proved for packing numbers
  (`N(ε, A) ≤ D(ε, A)`).
* The book's `sup_{ε > 0}` is stated as a bound for every `ε > 0`.
-/

namespace EmpiricalProcess
namespace SudakovEntropySharp

open MeasureTheory ProbabilityTheory Set Filter Metric LipschitzDonsker GaussianComparison
  GaussianApprox WithLp
open scoped ENNReal NNReal Topology Matrix MatrixOrder Matrix.Norms.L2Operator

variable {T : Type*}

/-! ### The supremum of a path over a set -/

/-- `sup_{t ∈ A} z(t)` for `z ∈ ℓ^∞(T)` (`0` for `A = ∅`). -/
noncomputable def supOn (A : Set T) (z : LInf T) : ℝ := ⨆ t : A, z t

lemma bddAbove_range_apply (z : LInf T) (A : Set T) : BddAbove (range fun t : A => z t) :=
  ⟨‖z‖, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (abs_apply_le_norm z t)⟩

lemma apply_le_supOn {A : Set T} (z : LInf T) {t : T} (ht : t ∈ A) : z t ≤ supOn A z :=
  le_ciSup (bddAbove_range_apply z A) (⟨t, ht⟩ : A)

lemma supOn_empty (z : LInf T) : supOn ∅ z = 0 := by
  simp [supOn]

lemma abs_supOn_le (A : Set T) (z : LInf T) : |supOn A z| ≤ ‖z‖ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · rw [supOn_empty, abs_zero]; exact norm_nonneg _
  · have : Nonempty A := ⟨⟨t₀, ht₀⟩⟩
    rw [abs_le]
    constructor
    · have h1 := apply_le_supOn z ht₀
      have h2 := abs_apply_le_norm z t₀
      linarith [neg_abs_le (z t₀)]
    · exact ciSup_le fun t => (le_abs_self _).trans (abs_apply_le_norm z t)

lemma supOn_le_add (A : Set T) (z w : LInf T) : supOn A z ≤ supOn A w + ‖z - w‖ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp [supOn_empty]
  · have : Nonempty A := ⟨⟨t₀, ht₀⟩⟩
    refine ciSup_le fun t => ?_
    have h1 := apply_le_supOn w t.2
    have h2 : z t - w t ≤ ‖z - w‖ := by
      have := (le_abs_self _).trans (abs_apply_le_norm (z - w) t)
      simpa using this
    linarith

lemma lipschitzWith_supOn (A : Set T) : LipschitzWith 1 (supOn A) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
    have h1 := supOn_le_add A z w
    have h2 := supOn_le_add A w z
    rw [norm_sub_rev] at h2
    constructor <;> linarith

/-- The functional `E sup_{t ∈ A} 𝔾ₜ` of Sudakov's inequality, for a law `ν` on `ℓ^∞(T)`. -/
noncomputable def gaussSup (ν : Measure (LInf T)) (A : Set T) : ℝ := ∫ z, supOn A z ∂ν

/-! ### Sudakov's inequality with the constant `√(2π log 2)` -/

section Sudakov

variable [PseudoMetricSpace T] {ν : Measure (LInf T)} {Γ : T → T → ℝ}

omit [PseudoMetricSpace T] in
lemma integrable_norm_of_lintegral (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) :
    Integrable (fun z : LInf T => ‖z‖) ν :=
  ⟨continuous_norm.aestronglyMeasurable, by
    simpa [HasFiniteIntegral, eNorm_norm] using lt_top_iff_ne_top.2 hint⟩

omit [PseudoMetricSpace T] in
lemma integrable_supOn (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (A : Set T) : Integrable (supOn A) ν :=
  (integrable_norm_of_lintegral hint).mono' (lipschitzWith_supOn A).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_supOn_le A z)

/-- The finite step: `n + 1` separated points. -/
lemma mul_sqrt_log_card_le_gaussSup_of_card
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) {A : Set T} {ε : ℝ≥0} {F : Finset T}
    (hFA : (F : Set T) ⊆ A) (hsep : IsSeparated (ε : ℝ≥0∞) (F : Set T)) {n : ℕ}
    (hn : F.card = n + 1) :
    (ε : ℝ) * √(Real.log F.card) ≤ √(2 * Real.pi * Real.log 2) * gaussSup ν A := by
  classical
  have hcardF : Fintype.card F = n + 1 := by rw [Fintype.card_coe, hn]
  set e := Fintype.equivFinOfCardEq hcardF
  set c : Fin (n + 1) → T := fun i => (e.symm i : T) with hcdef
  have hcF : ∀ i, c i ∈ F := fun i => (e.symm i).2
  have hcinj : Function.Injective c := fun i j hij => e.symm.injective (Subtype.ext hij)
  set Sm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => Γ (c i) (c j)
  set M := CFC.sqrt Sm with hMdef
  have hsepM : ∀ i j, i ≠ j → (ε : ℝ) ^ 2 ≤ ∑ k, (M i k - M j k) ^ 2 := by
    intro i j hij
    have hd : (ε : ℝ≥0∞) < edist (c i) (c j) := hsep (hcF i) (hcF j) (hcinj.ne hij)
    have hd' : (ε : ℝ) < dist (c i) (c j) := by
      rw [edist_dist] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.2).1 (by simpa using hd)
    rw [hMdef, sum_cfcSqrt_sub_sq (hpsd _ c)]
    simp only [Matrix.of_apply]
    exact (pow_le_pow_left₀ ε.2 hd'.le 2).trans (hdist _ _)
  have hsharp := SudakovSharp.sudakov_minoration_sharp M ε.2 hsepM
  -- transfer `E max (Mξ)` to `ν`
  have hsym : Mᵀ = M := by
    have h := (CFC.sqrt_nonneg Sm).isSelfAdjoint
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hMM : M * Mᵀ = Sm := by rw [hsym]; exact CFC.sqrt_mul_sqrt_self Sm (hpsd _ c).nonneg
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x => vmax (ofLp x) with hg
  have hgc : Continuous g := continuous_vmax.comp (PiLp.continuous_ofLp 2 _)
  have hm : Measurable fun ξ : Fin (n + 1) → ℝ => toLp 2 (M *ᵥ ξ) := by fun_prop
  have hcm : Measurable (coordVec c) := (continuous_coordVec c).measurable
  have hgle : ∀ z : LInf T, g (coordVec c z) ≤ supOn A z := fun z =>
    Finset.sup'_le _ _ fun j _ => by
      simpa [coordVec] using apply_le_supOn z (hFA (hcF j))
  have hgabs : ∀ z : LInf T, |g (coordVec c z)| ≤ ‖z‖ := fun z => by
    rw [abs_le]
    constructor
    · have h1 : z (c 0) ≤ g (coordVec c z) := by
        have := le_vmax (ofLp (coordVec c z)) 0
        simpa [coordVec, hg] using this
      linarith [neg_abs_le (z (c 0)), abs_apply_le_norm z (c 0)]
    · exact (hgle z).trans ((le_abs_self _).trans (abs_supOn_le A z))
  have hgint : Integrable (fun z => g (coordVec c z)) ν :=
    (integrable_norm_of_lintegral hint).mono'
      (hgc.comp (continuous_coordVec c)).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hgabs z)
  have hE : ∫ ξ, vmax (M *ᵥ ξ) ∂gaussPi (Fin (n + 1)) ≤ gaussSup ν A := by
    calc ∫ ξ, vmax (M *ᵥ ξ) ∂gaussPi (Fin (n + 1))
        = ∫ ξ, g (toLp 2 (M *ᵥ ξ)) ∂gaussPi (Fin (n + 1)) := by simp [hg]
      _ = ∫ x, g x ∂((gaussPi (Fin (n + 1))).map fun ξ => toLp 2 (M *ᵥ ξ)) :=
          (integral_map hm.aemeasurable hgc.aestronglyMeasurable).symm
      _ = ∫ x, g x ∂(ν.map (coordVec c)) := by
          rw [LipschitzGaussianization.map_mulVec_gaussPi, hMM, hν]
      _ = ∫ z, g (coordVec c z) ∂ν :=
          integral_map hcm.aemeasurable hgc.aestronglyMeasurable
      _ ≤ gaussSup ν A := integral_mono hgint (integrable_supOn hint A) hgle
  have hC : 0 ≤ √(2 * Real.pi * Real.log 2) := Real.sqrt_nonneg _
  rw [hn]
  push_cast
  exact hsharp.trans (mul_le_mul_of_nonneg_left hE hC)

lemma gaussSup_nonneg
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (A : Set T) : 0 ≤ gaussSup ν A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp [gaussSup, supOn_empty]
  have h := mul_sqrt_log_card_le_gaussSup_of_card hν hpsd hdist hint (A := A) (ε := 0)
    (F := {t₀}) (by simpa using ht₀) (by simp) (n := 0) (by simp)
  have hC : 0 < √(2 * Real.pi * Real.log 2) :=
    Real.sqrt_pos.2 (by have := Real.log_pos one_lt_two; positivity)
  simp only [NNReal.coe_zero, zero_mul] at h
  exact nonneg_of_mul_nonneg_right (by linarith) hC

/-- **Sudakov's inequality with the book's constant, finite separated sets** (van der Vaart and
Wellner (2023), Proposition A.2.6, first assertion, p. 607). Let `ν` be a Borel law on
`ℓ^∞(T)` whose finite-dimensional marginals are centered Gaussian with covariance kernel `Γ`,
let the pseudometric of `T` be dominated by the intrinsic semimetric,
`d(s, t)² ≤ Γ(s, s) − 2 Γ(s, t) + Γ(t, t)`, and let `∫ ‖z‖ dν < ∞`. Then for every `A ⊆ T`,
`ε ≥ 0` and finite `ε`-separated `F ⊆ A` (pairwise distance `> ε`, Mathlib's `IsSeparated`;
the book's proof uses `≥ ε`), `ε √(log #F) ≤ √(2π log 2) E sup_{t ∈ A} 𝔾ₜ`. -/
theorem mul_sqrt_log_card_le_gaussSup
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) {A : Set T} {ε : ℝ≥0} {F : Finset T}
    (hFA : (F : Set T) ⊆ A) (hsep : IsSeparated (ε : ℝ≥0∞) (F : Set T)) :
    (ε : ℝ) * √(Real.log F.card) ≤ √(2 * Real.pi * Real.log 2) * gaussSup ν A := by
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero, Real.sqrt_zero, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (gaussSup_nonneg hν hpsd hdist hint A)
  · exact mul_sqrt_log_card_le_gaussSup_of_card hν hpsd hdist hint hFA hsep
      (n := F.card - 1) (by omega)

/-- **Sudakov's inequality with the book's constant, packing form** (van der Vaart and Wellner
(2023), Proposition A.2.6, first assertion, p. 607): under the hypotheses of
`mul_sqrt_log_card_le_gaussSup`, for every `A ⊆ T` and `ε > 0`, `D(ε, A) < ∞` and
`ε √(log D(ε, A)) ≤ √(2π log 2) E sup_{t ∈ A} 𝔾ₜ`. -/
theorem mul_sqrt_log_packingNumber_le_gaussSup
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (A : Set T) {ε : ℝ≥0} (hε : 0 < ε) :
    packingNumber ε A ≠ ⊤ ∧ (ε : ℝ) * √(Real.log (packingNumber ε A).toNat)
      ≤ √(2 * Real.pi * Real.log 2) * gaussSup ν A := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hX : 0 ≤ √(2 * Real.pi * Real.log 2) * gaussSup ν A :=
    mul_nonneg (Real.sqrt_nonneg _) (gaussSup_nonneg hν hpsd hdist hint A)
  have h : packingNumber ε A ≤
      ⌊Real.exp ((√(2 * Real.pi * Real.log 2) * gaussSup ν A / ε) ^ 2)⌋₊ :=
    packingNumber_le_of_forall_finset fun F hFA hsep => Nat.le_floor
      (natCast_le_exp_of_mul_sqrt_log_le hε'
        (mul_sqrt_log_card_le_gaussSup hν hpsd hdist hint hFA hsep))
  exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) h,
    SudakovEntropy.mul_sqrt_log_toNat_le hε' hX h⟩

/-- **Sudakov's inequality with the book's constant, covering form** (van der Vaart and Wellner
(2023), Proposition A.2.6, first assertion, p. 607): under the hypotheses of
`mul_sqrt_log_card_le_gaussSup`, for every `A ⊆ T` and `ε > 0`, `N(ε, A) < ∞` and
`ε √(log N(ε, A)) ≤ √(2π log 2) E sup_{t ∈ A} 𝔾ₜ`, i.e.
`sup_{ε > 0} ε √(log N(ε, A, d)) ≤ √(2π log 2) E sup_{t ∈ A} 𝔾ₜ`. Covering numbers are
Mathlib's (closed balls with centres in `A`; the book uses open balls with arbitrary centres).
Since the book's `N_book(ε) ≤ N(ε')` for every `ε' < ε`, letting `ε' ↑ ε` gives the book's
`ε √(log N_book(ε, A)) ≤ √(2π log 2) E sup_{t ∈ A} 𝔾ₜ`; `A = univ` is the book's statement.
Non-vacuity:
`mul_sqrt_log_coveringNumber_le_gaussSup_example`. -/
theorem mul_sqrt_log_coveringNumber_le_gaussSup
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (A : Set T) {ε : ℝ≥0} (hε : 0 < ε) :
    coveringNumber ε A ≠ ⊤ ∧ (ε : ℝ) * √(Real.log (coveringNumber ε A).toNat)
      ≤ √(2 * Real.pi * Real.log 2) * gaussSup ν A := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hX : 0 ≤ √(2 * Real.pi * Real.log 2) * gaussSup ν A :=
    mul_nonneg (Real.sqrt_nonneg _) (gaussSup_nonneg hν hpsd hdist hint A)
  have h : coveringNumber ε A ≤
      ⌊Real.exp ((√(2 * Real.pi * Real.log 2) * gaussSup ν A / ε) ^ 2)⌋₊ :=
    (coveringNumber_le_packingNumber ε A).trans
      (packingNumber_le_of_forall_finset fun F hFA hsep => Nat.le_floor
        (natCast_le_exp_of_mul_sqrt_log_le hε'
          (mul_sqrt_log_card_le_gaussSup hν hpsd hdist hint hFA hsep)))
  exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) h,
    SudakovEntropy.mul_sqrt_log_toNat_le hε' hX h⟩

end Sudakov

/-! ### Non-vacuity: the process `t ↦ ξ t` on `[0, 1]` -/

section Example

/-- The path `t ↦ ξ₀ t` on `[0, 1]`, as an element of `ℓ^∞([0, 1])`. -/
noncomputable def linPath (ξ : Fin 1 → ℝ) : LInf (Icc (0 : ℝ) 1) :=
  ⟨fun t => ξ 0 * t.1, memℓp_infty_iff.2 ⟨|ξ 0|, by
    rintro _ ⟨t, rfl⟩
    simp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) t.2.2⟩⟩

lemma linPath_apply (ξ : Fin 1 → ℝ) (t : Icc (0 : ℝ) 1) : linPath ξ t = ξ 0 * t.1 := rfl

lemma norm_linPath_le (ξ : Fin 1 → ℝ) : ‖linPath ξ‖ ≤ |ξ 0| :=
  lp.norm_le_of_forall_le (abs_nonneg _) fun t => by
    rw [linPath_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) t.2.2

lemma continuous_linPath : Continuous linPath :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun ξ ξ' => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
    have : (linPath ξ - linPath ξ') t = (ξ - ξ') 0 * t.1 := by
      simp [linPath_apply, sub_mul]
    rw [this, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1]
    refine (mul_le_of_le_one_right (abs_nonneg _) t.2.2).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (ξ - ξ') 0)

/-- **Non-vacuity of `mul_sqrt_log_coveringNumber_le_gaussSup`**: the law `ν` of the path
`t ↦ ξ t` on `T = [0, 1]` with `ξ ~ N(0, 1)`, a Borel law on `ℓ^∞([0, 1])` with centered Gaussian
marginals of covariance kernel `Γ(s, t) = s t`, whose intrinsic semimetric is the usual metric
`|s − t|`, satisfies all the hypotheses (with `d = ρ`); the conclusion is Sudakov's bound with
the book's constant for every `A ⊆ [0, 1]`. -/
theorem mul_sqrt_log_coveringNumber_le_gaussSup_example (A : Set (Icc (0 : ℝ) 1)) {ε : ℝ≥0}
    (hε : 0 < ε) :
    coveringNumber ε A ≠ ⊤ ∧ (ε : ℝ) * √(Real.log (coveringNumber ε A).toNat)
      ≤ √(2 * Real.pi * Real.log 2) * gaussSup ((gaussPi (Fin 1)).map linPath) A := by
  classical
  have hm : Measurable linPath := continuous_linPath.measurable
  have hmat : ∀ k (c : Fin k → Icc (0 : ℝ) 1),
      (Matrix.of fun i j => (c i).1 * (c j).1) =
        (Matrix.of fun (j : Fin k) (_ : Fin 1) => (c j).1) *
          (Matrix.of fun (j : Fin k) (_ : Fin 1) => (c j).1)ᵀ := fun k c => by
    ext i j
    simp [Matrix.mul_apply]
  refine mul_sqrt_log_coveringNumber_le_gaussSup (Γ := fun s t => s.1 * t.1) (fun k c => ?_)
    (fun k c => ?_) (fun s t => ?_) ?_ A hε
  · set Mc : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun j _ => (c j).1
    have hcomp : coordVec c ∘ linPath = fun ξ : Fin 1 → ℝ => toLp 2 (Mc *ᵥ ξ) := by
      funext ξ
      simp only [Function.comp_apply, coordVec, linPath_apply]
      congr 1
      funext j
      simp [Mc, Matrix.mulVec, dotProduct, mul_comm]
    rw [Measure.map_map (continuous_coordVec c).measurable hm, hcomp,
      LipschitzGaussianization.map_mulVec_gaussPi, hmat]
  · rw [hmat]
    have := Matrix.posSemidef_self_mul_conjTranspose
      (Matrix.of fun (j : Fin k) (_ : Fin 1) => (c j).1)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
    ring_nf
    exact le_rfl
  · rw [lintegral_map measurable_eNorm hm]
    have hI : Integrable (fun ξ : Fin 1 → ℝ => ‖linPath ξ‖) (gaussPi (Fin 1)) :=
      (integrable_coord 0).abs.mono' continuous_linPath.norm.aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs, abs_norm]; exact norm_linPath_le ξ)
    have := hI.hasFiniteIntegral
    simp only [HasFiniteIntegral, eNorm_norm] at this
    exact this.ne

end Example

end SudakovEntropySharp
end EmpiricalProcess
