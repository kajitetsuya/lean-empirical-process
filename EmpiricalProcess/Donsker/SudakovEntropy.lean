/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzDonsker

/-!
# Sudakov's inequality in entropy form; Lemma 2.10.17, second assertion

van der Vaart and Wellner (2023), Proposition A.2.6 (p. 607) for Gaussian laws on `ℓ^∞(T)`, in
the covering-number form, and Lemma 2.10.17 (p. 286, proof p. 287), second assertion.

The Gaussian conventions are those of `EmpiricalProcess.Donsker.LipschitzDonsker`: `ν` is a Borel
probability law on `ℓ^∞(T)` whose finite-dimensional marginals are centred Gaussian with
covariance kernel `Γ` (`ν.map (coordVec c) = multivariateGaussian 0 (Γ(cᵢ, cⱼ))`), the
pseudometric of `T` is dominated by the intrinsic (standard-deviation) semimetric,
`d(s, t)² ≤ Γ(s, s) − 2 Γ(s, t) + Γ(t, t)` (equality is allowed: `d = ρ`), and
`∫ ‖z‖ dν < ∞`. Covering numbers `N(ε, A)` and packing numbers `D(ε, A)` are Mathlib's
`Metric.coveringNumber` and `Metric.packingNumber` (in `ℕ∞`, read in `ℕ` through `toNat`).

## Main results

* `mul_sqrt_log_coveringNumber_le_of_gaussian`, `mul_sqrt_log_packingNumber_le_of_gaussian`:
  **Sudakov's inequality** (Proposition A.2.6, first assertion, entropy form): for every `ε > 0`
  and `A ⊆ T`, `N(ε, A) ≤ D(ε, A) < ∞` and
  `ε √(log D(ε, A)) ≤ (√2 / (1 − e⁻¹)) E sup_{s,t ∈ A} |𝔾ₛ − 𝔾ₜ| + √(log 16) ε`.
* `tendsto_mul_sqrt_log_coveringNumber_of_gaussian`,
  `tendsto_mul_sqrt_log_packingNumber_of_gaussian`: **Proposition A.2.6, second assertion**:
  if almost all paths are uniformly continuous, then `ε √(log N(ε, A)) → 0` as `ε ↓ 0`.
* `card_le_packingNumber_mul`, `exists_packingNumber_le_of_le_add`,
  `tendsto_sq_mul_log_packingNumber_of_le_add`: an abstract entropy
  transfer: if `d(s, t)² ≤ ρ(e s, e t)² + (m s − m t)²` with `m` bounded on `A`, small
  `ρ`-entropy of `e(A)` (`ε² log D_ρ(ε) → 0`) gives small `d`-entropy of `A`.
* `tendsto_sq_mul_log_packingNumber_of_gaussian_add`,
  `tendsto_sq_mul_log_coveringNumber_of_gaussian_add`: **Lemma 2.10.17, second assertion**, in
  the form: `ε² log D(ε, A, d) → 0` for any pseudometric `d` with
  `d(s, t)² ≤ ρ(s, t)² + (m s − m t)²`, `ρ` dominated by the intrinsic semimetric of a Gaussian
  law with uniformly continuous paths and `m` bounded on `A`; the covering form follows from
  `N ≤ D`. With `d` the `L₂(P)` semimetric, `ρ = ρ_P`, `m f = P f`, this is the book's
  assertion `ε² log N(ε, 𝓕, L₂(P)) → 0` for pre-Gaussian `𝓕` with `‖P‖_𝓕 < ∞` (up to the
  open/closed-ball convention for covering numbers), because
  `‖f − g‖²_{P,2} = ρ_P(f, g)² + (P f − P g)²`.

## Deviations (the library's own)

* Sudakov constants: `C = √2/(1 − e⁻¹)` and the additive `√(log 16) ε` instead of the book's
  `√(2π log 2)` and `0`, and the functional `E sup_{s,t ∈ A} |𝔾ₛ − 𝔾ₜ|` (at most `2 E ‖𝔾‖_A`)
  instead of `E sup_{t ∈ A} 𝔾ₜ`; see `LipschitzDonsker.sudakovBound_gaussIncrSup`. The additive
  term does not affect the limit statements.
  For finitely many points the book's constant is
  `SudakovSharp.sudakov_minoration_sharp` (`EmpiricalProcess.Probability.SudakovSharp`); the
  entropy form with the book's constant and functional is
  `SudakovEntropySharp.mul_sqrt_log_coveringNumber_le_gaussSup`
  (`EmpiricalProcess.Probability.SudakovEntropySharp`).
* The integrability `∫ ‖z‖ dν < ∞` is a hypothesis, as in
  `LipschitzDonsker.exists_packingNumber_le_of_gaussian` (true for such laws via Proposition
  A.2.3, not formalized in this generality).
* Lemma 2.10.17, second assertion: the book applies the first assertion to the Gaussian process
  `𝔾 + ξ P` (`ξ ~ N(0,1)` independent of the Brownian bridge `𝔾`), whose intrinsic semimetric is
  the `L₂(P)` semimetric. Here the shift `ξ P` is handled by a direct covering argument
  (`card_le_packingNumber_mul`): `m(A)` is a bounded subset of `ℝ`, whose entropy is only
  logarithmic. No Gaussian law is constructed; the index set with the two semimetrics is
  represented by a map `e : T → U` (for the book, the identity of `𝓕` from `L₂(P)` to `ρ_P`).
  Packing numbers replace covering numbers (`N ≤ D`, `Metric.coveringNumber_le_packingNumber`).
* Covering numbers are Mathlib's: closed balls with centres in the set, where the book uses
  open balls with arbitrary centres; the statements hold up to this open/closed-ball convention,
  which does not affect the limits.
* Non-vacuity: the Gaussian theorems are instantiated only with the degenerate zero process on a
  point (see the examples); genuine laws such as Brownian motion or the Brownian bridge satisfy
  the hypotheses but are not constructed here.
-/

namespace EmpiricalProcess
namespace SudakovEntropy

open MeasureTheory ProbabilityTheory Set Filter Metric LipschitzDonsker
open scoped ENNReal NNReal Topology

/-! ### From bounds on `N` to bounds on `ε √(log N)` -/

section Elementary

/-- If `N ≤ ⌊exp ((X/ε)²)⌋` with `ε > 0` and `X ≥ 0`, then `ε √(log N) ≤ X` (with `N` read in
`ℕ`). -/
theorem mul_sqrt_log_toNat_le {N : ℕ∞} {ε X : ℝ} (hε : 0 < ε) (hX : 0 ≤ X)
    (h : N ≤ ⌊Real.exp ((X / ε) ^ 2)⌋₊) : ε * √(Real.log N.toNat) ≤ X := by
  have h1 : N.toNat ≤ ⌊Real.exp ((X / ε) ^ 2)⌋₊ := by
    simpa using ENat.toNat_le_toNat h (ENat.natCast_ne_top _)
  have hN : (N.toNat : ℝ) ≤ Real.exp ((X / ε) ^ 2) :=
    (Nat.cast_le.2 h1).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlog : Real.log N.toNat ≤ (X / ε) ^ 2 := by
    rcases Nat.eq_zero_or_pos N.toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · calc Real.log N.toNat ≤ Real.log (Real.exp ((X / ε) ^ 2)) :=
            Real.log_le_log (by exact_mod_cast hpos) hN
        _ = _ := Real.log_exp _
  have hs : √(Real.log N.toNat) ≤ X / ε := by
    calc √(Real.log N.toNat) ≤ √((X / ε) ^ 2) := Real.sqrt_le_sqrt hlog
      _ = X / ε := Real.sqrt_sq (div_nonneg hX hε.le)
  calc ε * √(Real.log N.toNat) ≤ ε * (X / ε) := mul_le_mul_of_nonneg_left hs hε.le
    _ = X := by field_simp

/-- If for every `η > 0` and all small `ε > 0`, `N(ε) ≤ exp ((η/ε)²)`, then
`ε √(log N(ε)) → 0` as `ε ↓ 0`. -/
theorem tendsto_mul_sqrt_log_toNat {N : ℝ≥0 → ℕ∞}
    (h : ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
      N ε ≤ ⌊Real.exp ((η / ε) ^ 2)⌋₊) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * √(Real.log (N ε).toNat)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨ε₀, hε₀, hb⟩ := h (r / 2) (by positivity)
  have hmem : {ε : ℝ≥0 | (ε : ℝ) < ε₀} ∈ 𝓝[>] (0 : ℝ≥0) :=
    mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds
      (show (0 : ℝ≥0) < ⟨ε₀, hε₀.le⟩ from hε₀))) fun x hx => NNReal.coe_lt_coe.2 hx
  filter_upwards [hmem, self_mem_nhdsWithin] with ε hεlt hεpos
  have hεpos' : 0 < ε := hεpos
  have hε' : (0 : ℝ) < ε := hεpos'
  have hle := mul_sqrt_log_toNat_le hε' (by positivity) (hb ε hεpos' hεlt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

/-- If for every `η > 0` and all small `ε > 0`, `N(ε) ≤ exp ((η/ε)²)`, then
`ε² log N(ε) → 0` as `ε ↓ 0`. -/
theorem tendsto_sq_mul_log_toNat {N : ℝ≥0 → ℕ∞}
    (h : ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
      N ε ≤ ⌊Real.exp ((η / ε) ^ 2)⌋₊) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) ^ 2 * Real.log (N ε).toNat) (𝓝[>] 0) (𝓝 0) := by
  have key := (tendsto_mul_sqrt_log_toNat h).pow 2
  rw [zero_pow two_ne_zero] at key
  refine key.congr fun ε => ?_
  rw [mul_pow, Real.sq_sqrt (Real.log_natCast_nonneg _)]

end Elementary

/-! ### Sudakov's inequality in entropy form -/

section Sudakov

variable {T : Type*} [PseudoMetricSpace T] {ν : Measure (LInf T)} {Γ : T → T → ℝ}

/-- `D(ε, A) ≤ ⌊exp (((C Φ(A) + b ε)/ε)²)⌋` from the Sudakov-type bound of
`LipschitzDonsker.sudakovBound_gaussIncrSup`. -/
theorem packingNumber_le_of_gaussian
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (A : Set T) {ε : ℝ≥0} (hε : 0 < ε) :
    packingNumber ε A ≤ ⌊Real.exp (((√2 / (1 - Real.exp (-1)) * gaussIncrSup ν A
      + √(Real.log 16) * ε) / ε) ^ 2)⌋₊ :=
  packingNumber_le_of_forall_finset fun _ hFA hsep => Nat.le_floor
    ((sudakovBound_gaussIncrSup (A := A) hν hpsd hdist hint).card_le subset_rfl hε hFA hsep)

/-- **Sudakov's inequality, packing form** (vdV&W (2023), Proposition A.2.6, first assertion,
p. 607, with the library's constants). For a Gaussian law `ν` on `ℓ^∞(T)` as in the module
docstring, every `A ⊆ T` and `ε > 0`: `D(ε, A) < ∞` and
`ε √(log D(ε, A)) ≤ (√2 / (1 − e⁻¹)) E sup_{s,t ∈ A} |𝔾ₛ − 𝔾ₜ| + √(log 16) ε`.

Deviation: the book has `sup_ε ε √(log N(ε, T, ρ)) ≤ √(2π log 2) E sup_t 𝔾ₜ`; the constants, the
additive term and the functional are the library's (`sudakovBound_gaussIncrSup`). -/
theorem mul_sqrt_log_packingNumber_le_of_gaussian
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (A : Set T) {ε : ℝ≥0} (hε : 0 < ε) :
    packingNumber ε A ≠ ⊤ ∧ (ε : ℝ) * √(Real.log (packingNumber ε A).toNat)
      ≤ √2 / (1 - Real.exp (-1)) * gaussIncrSup ν A + √(Real.log 16) * ε := by
  have h := packingNumber_le_of_gaussian hν hpsd hdist hint A hε
  have he1 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith
  have hΦ : 0 ≤ gaussIncrSup ν A := ENNReal.toReal_nonneg
  exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) h,
    mul_sqrt_log_toNat_le (by exact_mod_cast hε) (by positivity) h⟩

/-- **Sudakov's inequality, covering form** (vdV&W (2023), Proposition A.2.6, first assertion,
p. 607, with the library's constants): under the hypotheses of
`mul_sqrt_log_packingNumber_le_of_gaussian`, `N(ε, A) < ∞` and
`ε √(log N(ε, A)) ≤ (√2 / (1 − e⁻¹)) E sup_{s,t ∈ A} |𝔾ₛ − 𝔾ₜ| + √(log 16) ε`. -/
theorem mul_sqrt_log_coveringNumber_le_of_gaussian
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (A : Set T) {ε : ℝ≥0} (hε : 0 < ε) :
    coveringNumber ε A ≠ ⊤ ∧ (ε : ℝ) * √(Real.log (coveringNumber ε A).toNat)
      ≤ √2 / (1 - Real.exp (-1)) * gaussIncrSup ν A + √(Real.log 16) * ε := by
  have h := (coveringNumber_le_packingNumber ε A).trans
    (packingNumber_le_of_gaussian hν hpsd hdist hint A hε)
  have he1 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith
  have hΦ : 0 ≤ gaussIncrSup ν A := ENNReal.toReal_nonneg
  exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) h,
    mul_sqrt_log_toNat_le (by exact_mod_cast hε) (by positivity) h⟩

/-- **Proposition A.2.6, second assertion, packing form** (vdV&W (2023), p. 607; see also
Lemma 2.10.17, p. 286). For a Gaussian law `ν` on `ℓ^∞(T)` as in the module docstring whose
paths are almost surely uniformly continuous, `ε √(log D(ε, A)) → 0` as `ε ↓ 0`, for every
`A ⊆ T`.

Deviation: the book assumes almost all paths bounded and uniformly continuous; boundedness is
built into the law on `ℓ^∞(T)`, and `∫ ‖z‖ dν < ∞` is an explicit hypothesis (true via
Proposition A.2.3, not formalized in this generality). This is the square root of
`LipschitzDonsker.tendsto_sq_mul_log_packingNumber_of_gaussian`. -/
theorem tendsto_mul_sqrt_log_packingNumber_of_gaussian
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (huc : ∀ᵐ z ∂ν, UniformContinuous fun t => z t)
    (A : Set T) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * √(Real.log (packingNumber ε A).toNat))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_mul_sqrt_log_toNat fun _ hη =>
    exists_packingNumber_le_of_gaussian hν hpsd hdist hint huc hη

/-- **Proposition A.2.6, second assertion** (vdV&W (2023), p. 607; the book refers to
Lemma 2.10.17): for a Gaussian law `ν` on `ℓ^∞(T)` as in the module docstring whose paths are
almost surely uniformly continuous, `ε √(log N(ε, A)) → 0` as `ε ↓ 0`, for every `A ⊆ T`.
Deviations as in `tendsto_mul_sqrt_log_packingNumber_of_gaussian`; covering numbers are
Mathlib's (closed balls with internal centres; the book's use open balls), up to which
convention the statement holds. -/
theorem tendsto_mul_sqrt_log_coveringNumber_of_gaussian
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (huc : ∀ᵐ z ∂ν, UniformContinuous fun t => z t)
    (A : Set T) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * √(Real.log (coveringNumber ε A).toNat))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_mul_sqrt_log_toNat fun _ hη => by
    obtain ⟨ε₀, hε₀, h⟩ := exists_packingNumber_le_of_gaussian hν hpsd hdist hint huc hη
      (A := A)
    exact ⟨ε₀, hε₀, fun ε hε hlt => (coveringNumber_le_packingNumber ε A).trans (h ε hε hlt)⟩

end Sudakov

/-! ### Entropy transfer under a bounded real shift -/

section Transfer

variable {T U : Type*} [PseudoMetricSpace T] [PseudoMetricSpace U]

/-- **Counting step.** Let `d(s, t)² ≤ ρ(e s, e t)² + (m s − m t)²` with `|m| ≤ M` on `A`. Every
finite `ε`-separated `F ⊆ A` has at most `D_ρ(ε/3, e(A)) · (4M/ε + 2)` points: points of `F`
in the same `ρ`-ball of radius `ε/3` around a maximal `ε/3`-separated subset of `e(A)` and in
the same interval `[k ε/2, (k+1) ε/2)` for `m` are within `d`-distance `(5/6) ε`. -/
theorem card_le_packingNumber_mul (e : T → U) (m : T → ℝ) {A : Set T} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ A, |m t| ≤ M)
    (hd : ∀ s t, dist s t ^ 2 ≤ dist (e s) (e t) ^ 2 + (m s - m t) ^ 2) {ε : ℝ≥0}
    (hε : 0 < ε) (hfin : packingNumber (ε / 3) (e '' A) ≠ ⊤) {F : Finset T}
    (hFA : (F : Set T) ⊆ A) (hsep : IsSeparated (ε : ℝ≥0∞) (F : Set T)) :
    (F.card : ℝ) ≤ (packingNumber (ε / 3) (e '' A)).toNat * (4 * M / ε + 2) := by
  classical
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  set r : ℝ≥0 := ε / 3 with hrdef
  have hr : (r : ℝ) = ε / 3 := by rw [hrdef, NNReal.coe_div]; norm_num
  set w : ℝ := (ε : ℝ) / 2 with hwdef
  have hw : 0 < w := by positivity
  set G := maximalSeparatedSet r (e '' A) with hGdef
  have hGfin : G.Finite := by
    rw [← Set.encard_ne_top_iff, hGdef, encard_maximalSeparatedSet hfin]; exact hfin
  have hGcard : hGfin.toFinset.card = (packingNumber r (e '' A)).toNat := by
    rw [← encard_maximalSeparatedSet hfin, hGfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
  have hcov := isCover_maximalSeparatedSet hfin
  have hcov' : ∀ s, ∃ c : U, s ∈ A → c ∈ G ∧ dist (e s) c ≤ ε / 3 := fun s => by
    by_cases hs : s ∈ A
    · obtain ⟨c, hcG, hc⟩ := hcov (mem_image_of_mem e hs)
      refine ⟨c, fun _ => ⟨hcG, ?_⟩⟩
      have hc' : edist (e s) c ≤ (r : ℝ≥0∞) := hc
      rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist] at hc'
      rwa [← hr]
    · exact ⟨e s, fun h => absurd h hs⟩
  choose c hc using hcov'
  have hcG : ∀ s ∈ A, c s ∈ G := fun s hs => (hc s hs).1
  have hcd : ∀ s ∈ A, dist (e s) (c s) ≤ ε / 3 := fun s hs => (hc s hs).2
  set lo : ℤ := ⌊-M / w⌋
  set hi : ℤ := ⌊M / w⌋
  let φ : T → U × ℤ := fun s => (c s, ⌊m s / w⌋)
  have hmaps : Set.MapsTo φ (F : Set T) (hGfin.toFinset ×ˢ Finset.Icc lo hi : Finset _) := by
    intro s hs
    have hsA := hFA hs
    simp only [Finset.coe_product, Finset.coe_Icc, Set.Finite.coe_toFinset, Set.mem_prod,
      Set.mem_Icc, φ]
    have hm := abs_le.1 (hM s hsA)
    refine ⟨hcG s hsA, Int.floor_mono ?_, Int.floor_mono ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith) hw.le
    · exact div_le_div_of_nonneg_right (by linarith) hw.le
  have hinj : Set.InjOn φ (F : Set T) := by
    intro s hs t ht hst
    by_contra hne
    have hlt := hsep hs ht hne
    simp only [φ, Prod.mk.injEq] at hst
    obtain ⟨hcst, hk⟩ := hst
    have h1 : dist (e s) (e t) ≤ 2 * (ε / 3) := by
      have h0 := dist_triangle (e s) (c s) (e t)
      have h2 := hcd s (hFA hs)
      have h3 := hcd t (hFA ht)
      rw [hcst] at h0 h2
      rw [dist_comm (e t)] at h3
      linarith
    have h4 : |m s - m t| < w := by
      have := Int.abs_sub_lt_one_of_floor_eq_floor hk
      rw [← sub_div, abs_div, abs_of_pos hw, div_lt_one hw] at this
      exact this
    have h5 : dist s t ≤ ε := by
      have hd' := hd s t
      have h6 : dist (e s) (e t) ^ 2 ≤ (2 * (ε / 3)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg h1 2
      have h7 : (m s - m t) ^ 2 ≤ w ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4.le 2
      have h8 : dist s t ^ 2 ≤ (ε : ℝ) ^ 2 := by rw [hwdef] at h7; nlinarith
      by_contra h9
      push Not at h9
      nlinarith [dist_nonneg (x := s) (y := t)]
    have : edist s t ≤ (ε : ℝ≥0∞) := by
      rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist]; exact h5
    exact absurd hlt (not_lt.2 this)
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product, hGcard] at hcard
  have hlohi : lo ≤ hi + 1 := by
    have : lo ≤ hi := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hw.le)
    omega
  have hIcc : ((Finset.Icc lo hi).card : ℝ) ≤ 4 * M / ε + 2 := by
    have hz := Int.card_Icc_of_le lo hi hlohi
    have hcast : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) + 1 - lo := by
      rw [← Int.cast_natCast, hz]; push_cast; ring
    rw [hcast]
    have h1 : (hi : ℝ) ≤ M / w := Int.floor_le _
    have h2 : -M / w - 1 < (lo : ℝ) := Int.sub_one_lt_floor _
    have h3 : M / w = 2 * M / ε := by rw [hwdef]; field_simp
    have h4 : -M / w = -(2 * M / ε) := by rw [neg_div, h3]
    have h5 : 4 * M / ε = 2 * (2 * M / ε) := by ring
    linarith
  calc (F.card : ℝ) ≤ ((packingNumber r (e '' A)).toNat * (Finset.Icc lo hi).card : ℕ) := by
        exact_mod_cast hcard
    _ = (packingNumber r (e '' A)).toNat * ((Finset.Icc lo hi).card : ℝ) := by push_cast; ring
    _ ≤ (packingNumber r (e '' A)).toNat * (4 * M / ε + 2) :=
        mul_le_mul_of_nonneg_left hIcc (Nat.cast_nonneg _)

/-- **Entropy transfer** (the library's replacement for the passage from `𝔾` to `𝔾 + ξ P` in
the proof of Lemma 2.10.17, second assertion, vdV&W (2023), p. 287). Let
`d(s, t)² ≤ ρ(e s, e t)² + (m s − m t)²` for a map `e : (T, d) → (U, ρ)` and a function `m`
bounded on `A`. If `e(A)` has small `ρ`-entropy (for every `η > 0` and all small `ε > 0`,
`D_ρ(ε, e(A)) ≤ exp ((η/ε)²)`), then so has `A`: for every `η > 0` and all small `ε > 0`,
`D_d(ε, A) ≤ exp ((η/ε)²)`. -/
theorem exists_packingNumber_le_of_le_add (e : T → U) (m : T → ℝ) {A : Set T}
    {M : ℝ} (hM : ∀ t ∈ A, |m t| ≤ M)
    (hd : ∀ s t, dist s t ^ 2 ≤ dist (e s) (e t) ^ 2 + (m s - m t) ^ 2)
    (hU : ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
      packingNumber ε (e '' A) ≤ ⌊Real.exp ((η / ε) ^ 2)⌋₊)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
      packingNumber ε A ≤ ⌊Real.exp ((η / ε) ^ 2)⌋₊ := by
  set M' := max M 0 with hM'def
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hM' : ∀ t ∈ A, |m t| ≤ M' := fun t ht => (hM t ht).trans (le_max_left _ _)
  obtain ⟨ε₁, hε₁, h₁⟩ := hU (η / 6) (by positivity)
  set ε₀ := min (3 * ε₁) (min 1 (3 * η ^ 2 / (4 * (4 * M' + 1)))) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀, fun ε hε hlt => packingNumber_le_of_forall_finset fun F hFA hsep => ?_⟩
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hlt1 : (ε : ℝ) < 3 * ε₁ := hlt.trans_le (min_le_left _ _)
  have hlt2 : (ε : ℝ) ≤ 1 := hlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlt3 : (ε : ℝ) ≤ 3 * η ^ 2 / (4 * (4 * M' + 1)) :=
    hlt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr : ((ε / 3 : ℝ≥0) : ℝ) = ε / 3 := by rw [NNReal.coe_div]; norm_num
  have hpack := h₁ (ε / 3) (by positivity) (by rw [hr]; linarith)
  have hfin : packingNumber (ε / 3) (e '' A) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hpack
  have hP : ((packingNumber (ε / 3) (e '' A)).toNat : ℝ) ≤ Real.exp ((η / (2 * ε)) ^ 2) := by
    have h1 : (packingNumber (ε / 3) (e '' A)).toNat
        ≤ ⌊Real.exp ((η / 6 / ((ε / 3 : ℝ≥0) : ℝ)) ^ 2)⌋₊ := by
      simpa using ENat.toNat_le_toNat hpack (ENat.natCast_ne_top _)
    have h2 : η / 6 / ((ε / 3 : ℝ≥0) : ℝ) = η / (2 * ε) := by rw [hr]; field_simp; ring
    rw [h2] at h1
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le (Real.exp_pos _).le)
  have hcnt := card_le_packingNumber_mul e m hM0 hM' hd hε hfin hFA hsep
  -- `4M/ε + 2 ≤ exp (3η²/(4ε²))` for small `ε`
  have hK : 4 * M' / ε + 2 ≤ Real.exp (3 * η ^ 2 / (4 * ε ^ 2)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h1 : (4 * M' + 1) * ε ≤ 3 * η ^ 2 / 4 := by
      rw [le_div_iff₀ (by positivity)] at hlt3; nlinarith
    have h2 : 4 * M' * ε + ε ^ 2 ≤ 3 * η ^ 2 / 4 := by nlinarith
    rw [div_add_one (by positivity), div_add' _ _ _ hε'.ne', div_le_div_iff₀ hε' (by positivity)]
    nlinarith
  refine Nat.le_floor ?_
  calc (F.card : ℝ) ≤ (packingNumber (ε / 3) (e '' A)).toNat * (4 * M' / ε + 2) := hcnt
    _ ≤ Real.exp ((η / (2 * ε)) ^ 2) * Real.exp (3 * η ^ 2 / (4 * ε ^ 2)) :=
        mul_le_mul hP hK (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((η / ε) ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring

/-- **Entropy transfer, limit form**: under the hypotheses of
`exists_packingNumber_le_of_le_add`, `ε² log D_d(ε, A) → 0` as `ε ↓ 0`. -/
theorem tendsto_sq_mul_log_packingNumber_of_le_add (e : T → U) (m : T → ℝ) {A : Set T}
    {M : ℝ} (hM : ∀ t ∈ A, |m t| ≤ M)
    (hd : ∀ s t, dist s t ^ 2 ≤ dist (e s) (e t) ^ 2 + (m s - m t) ^ 2)
    (hU : ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
      packingNumber ε (e '' A) ≤ ⌊Real.exp ((η / ε) ^ 2)⌋₊) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) ^ 2 * Real.log (packingNumber ε A).toNat)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_sq_mul_log_packingNumber fun _ hη => exists_packingNumber_le_of_le_add e m hM hd hU hη

end Transfer

/-! ### Lemma 2.10.17, second assertion -/

section Shift

variable {T U : Type*} [PseudoMetricSpace T] [PseudoMetricSpace U] {ν : Measure (LInf U)}
  {Γ : U → U → ℝ}

/-- **Lemma 2.10.17, second assertion** (vdV&W (2023), p. 286, proof p. 287). Let `ν` be a
Gaussian law on `ℓ^∞(U)` as in the module docstring (marginals centred Gaussian with kernel `Γ`,
the pseudometric `ρ` of `U` dominated by the intrinsic semimetric, `∫ ‖z‖ dν < ∞`) with almost
surely `ρ`-uniformly continuous paths, i.e. a pre-Gaussian index set. Let `(T, d)` be another
pseudometric space with a map `e : T → U` and a function `m : T → ℝ` bounded on `A ⊆ T` such
that `d(s, t)² ≤ ρ(e s, e t)² + (m s − m t)²`. Then `ε² log D(ε, A, d) → 0` as `ε ↓ 0`.

For the book's statement take `U` = `𝓕` with `ρ_P`, `T` = `𝓕` with the `L₂(P)` semimetric,
`e` the identity and `m f = P f` (`‖P‖_𝓕 < ∞`): `‖f − g‖²_{P,2} = ρ_P(f, g)² + (P f − P g)²`.

Deviations: packing numbers in place of covering numbers (`N ≤ D`; the covering form is
`tendsto_sq_mul_log_coveringNumber_of_gaussian_add`, up to the open/closed-ball convention for
covering numbers); `∫ ‖z‖ dν < ∞` is a hypothesis; the shift `ξ P` of the book's proof is
replaced by the covering argument of `tendsto_sq_mul_log_packingNumber_of_le_add`. For
countable Donsker classes the assertion is also `IsDonsker.hasSmallL2Entropy`. -/
theorem tendsto_sq_mul_log_packingNumber_of_gaussian_add
    (hν : ∀ k (c : Fin k → U), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → U), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (huc : ∀ᵐ z ∂ν, UniformContinuous fun t => z t)
    (e : T → U) (m : T → ℝ) {A : Set T} {M : ℝ} (hM : ∀ t ∈ A, |m t| ≤ M)
    (hd : ∀ s t, dist s t ^ 2 ≤ dist (e s) (e t) ^ 2 + (m s - m t) ^ 2) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) ^ 2 * Real.log (packingNumber ε A).toNat)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_sq_mul_log_packingNumber_of_le_add e m hM hd fun _ hη =>
    exists_packingNumber_le_of_gaussian hν hpsd hdist hint huc hη

/-- **Lemma 2.10.17, second assertion, covering form** (vdV&W (2023), p. 286): under the
hypotheses of `tendsto_sq_mul_log_packingNumber_of_gaussian_add`, `ε² log N(ε, A, d) → 0` as
`ε ↓ 0`, with Mathlib's covering numbers (closed balls with centres in `A`; the book's covering
numbers use open balls with arbitrary centres, which does not affect the limit). -/
theorem tendsto_sq_mul_log_coveringNumber_of_gaussian_add
    (hν : ∀ k (c : Fin k → U), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → U), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (huc : ∀ᵐ z ∂ν, UniformContinuous fun t => z t)
    (e : T → U) (m : T → ℝ) {A : Set T} {M : ℝ} (hM : ∀ t ∈ A, |m t| ≤ M)
    (hd : ∀ s t, dist s t ^ 2 ≤ dist (e s) (e t) ^ 2 + (m s - m t) ^ 2) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) ^ 2 * Real.log (coveringNumber ε A).toNat)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_sq_mul_log_toNat fun _ hη => by
    obtain ⟨ε₀, hε₀, h⟩ := exists_packingNumber_le_of_le_add e m hM hd
      (fun _ hη' => exists_packingNumber_le_of_gaussian hν hpsd hdist hint huc hη') hη
    exact ⟨ε₀, hε₀, fun ε hε hlt => (coveringNumber_le_packingNumber ε A).trans (h ε hε hlt)⟩

end Shift

/-! ### Non-vacuity -/

section Examples

/-- The entropy transfer applies non-trivially: `T = ℝ` with `d(s, t) = |s − t|`, `U` a point
(`ρ = 0`) and `m` the identity on `[0, 1]`; so `ε² log D(ε, [0, 1]) → 0`. -/
example : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) ^ 2 * Real.log (packingNumber ε (Icc (0 : ℝ) 1)).toNat)
    (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_sq_mul_log_packingNumber_of_le_add (U := Unit) (fun _ => ()) id
    (M := 1) (fun t ht => ?_) (fun s t => ?_) fun η hη => ⟨1, one_pos, fun ε hε _ => ?_⟩
  · rw [id, abs_le]; exact ⟨by linarith [ht.1], ht.2⟩
  · simp [Real.dist_eq, sq_abs]
  · refine (packingNumber_le_encard_self _).trans ?_
    have : ((fun _ : ℝ => ()) '' Icc (0 : ℝ) 1).encard ≤ 1 :=
      Set.encard_le_one_iff.2 fun _ _ _ _ => rfl
    refine this.trans ?_
    exact_mod_cast Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg _))

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The hypotheses of the Gaussian form of Lemma 2.10.17 (second assertion) are satisfiable:
`U` a point with the zero process (`ν = δ₀`, `Γ = 0`), `T = ℝ`, `A = [0, 1]`, `m` the identity.
Genuine laws (Brownian motion, the Brownian bridge) satisfy the hypotheses but are not
constructed in the library. -/
example : Tendsto
    (fun ε : ℝ≥0 => (ε : ℝ) ^ 2 * Real.log (coveringNumber ε (Icc (0 : ℝ) 1)).toNat)
    (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_sq_mul_log_coveringNumber_of_gaussian_add (ν := Measure.dirac (0 : LInf Unit))
    (Γ := fun _ _ => 0) (fun k c => ?_) (fun k c => ?_) (fun s t => by simp) ?_
    (Eventually.of_forall fun z => ?_) (fun _ => ()) id (M := 1) (fun t ht => ?_)
    (fun s t => ?_)
  · rw [Measure.map_dirac' (continuous_coordVec c).measurable]
    have h0 : (Matrix.of fun (_ : Fin k) (_ : Fin k) => (0 : ℝ)) = 0 := rfl
    have hc0 : coordVec c (0 : LInf Unit) = 0 := by ext j; simp [coordVec]
    rw [h0, hc0, multivariateGaussian, CFC.sqrt_zero]
    simp
  · exact Matrix.PosSemidef.zero
  · rw [lintegral_dirac' _ (measurable_enorm)]
    simp
  · exact Metric.uniformContinuous_iff.2 fun ε hε => ⟨1, one_pos, fun {a b} _ => by
      rw [Subsingleton.elim a b, dist_self]; exact hε⟩
  · rw [id, abs_le]; exact ⟨by linarith [ht.1], ht.2⟩
  · simp [Real.dist_eq, sq_abs]

end Examples

end SudakovEntropy
end EmpiricalProcess
