/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.MetricSpace.CoveringNumbers
import EmpiricalProcess.Donsker.LipschitzGaussian
import EmpiricalProcess.Weak.MarginalLimit

/-!
# Lemma 2.10.17 and further pieces of the proof of Theorem 2.10.8

van der Vaart and Wellner (2023), §2.10.3, Lemma 2.10.17 (p. 286, proof pp. 286–287), one of the
three lemmas used in the Gaussianization part of the proof of Theorem 2.10.8 (pp. 287–289; the
assembly part is `EmpiricalProcess.Donsker.LipschitzTransform`, Lemma 2.10.18 and the Slepian
step are `EmpiricalProcess.Donsker.LipschitzGaussian`).

## Main results

* `SudakovBound`, `SudakovBound.exists_mul_sqrt_log_card_le`,
  `SudakovBound.exists_packingNumber_le`: **Lemma 2.10.17, abstract form.** In a pseudo-extended
  metric space, let a set functional `Φ` satisfy a Sudakov-type bound
  `ε √(log #F) ≤ C Φ(S) + b ε` for finite `ε`-separated `F ⊆ S ⊆ A`, and let `Φ(S) → 0`
  uniformly over sets of diameter `≤ δ` as `δ ↓ 0`. Then `ε² log D(ε, A) → 0`
  (`tendsto_sq_mul_log_packingNumber`, `SudakovBound.tendsto_sq_mul_log_packingNumber`). This
  is the book's covering argument (`m = N(δ)` cells, `N(ε, ⋃ Aⱼ) ≤ m maxⱼ N(ε, Aⱼ)`), with no
  Gaussian structure.
* `sudakovBound_gaussIncrSup`: the Sudakov-type bound for any Borel law `ν` on `ℓ^∞(T)` with
  centred Gaussian marginals of covariance kernel `Γ`, `T` carrying the intrinsic semimetric
  and `∫ ‖z‖ dν < ∞`, with `Φ(S) = E sup_{s,t ∈ S} |𝔾ₛ − 𝔾ₜ|`; it reduces to the library's
  Sudakov minoration (`GaussianComparison.sudakov_minoration`) through the representation of
  `multivariateGaussian 0 S` by `√S ξ` (`lintegral_multivariateGaussian_eq`,
  `sum_cfcSqrt_sub_sq`).
* `exists_lintegral_pathOsc_lt`: `E sup_{d(s,t) ≤ δ} |𝔾ₛ − 𝔾ₜ| → 0` for a.s. uniformly
  continuous paths with `∫ ‖z‖ dν < ∞` (monotone convergence; the path modulus is lower
  semicontinuous on `ℓ^∞(T)`, hence Borel).
* `exists_packingNumber_le_of_gaussian`, `tendsto_sq_mul_log_packingNumber_of_gaussian`:
  **Lemma 2.10.17** (first assertion) for Gaussian laws on `ℓ^∞(T)` with uniformly continuous
  paths and `∫ ‖z‖ dν < ∞` (an explicit hypothesis): `ε² log D(ε, A, d) → 0` for every
  `A ⊆ T`.

## Deviations (the library's own)

* Packing numbers `D(ε, ·)` (Mathlib's `Metric.packingNumber`, strict separation) replace the
  book's covering numbers; `N(ε) ≤ D(ε)` (`Metric.coveringNumber_le_packingNumber`), so the
  statement is stronger (up to the open/closed-ball convention for covering numbers).
* The Sudakov constants are the library's: `C = √2 / (1 − e⁻¹)`, `b = √(log 16)` (the book:
  `C = 3`, `b = 0`); `b ε → 0` does not affect the limit.
* `Φ(S) = E sup_{s,t ∈ S} |𝔾ₛ − 𝔾ₜ|` instead of `E* ‖𝔾‖_{S − s}` (for `s ∈ S`); the two are
  within a factor `2` of each other.
* The intrinsic semimetric enters only through `d(s, t)² ≤ Γ(s, s) − 2 Γ(s, t) + Γ(t, t)`, so
  any smaller pseudometric on `T` is allowed.
* "Pre-Gaussian" is encoded as: a Borel probability law on `ℓ^∞(T)` with the given Gaussian
  marginals, almost all paths uniformly continuous for the intrinsic semimetric, and
  `∫ ‖z‖ dν < ∞`. The integrability is an explicit hypothesis; it is true for every such law
  (via total boundedness of `T` and Proposition A.2.3), which is not formalized in this
  generality; for a tight law it follows from
  `exists_lintegral_exp_mul_sq_norm_lt_top_of_isGaussian`
  (`EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`). Genuine infinite-index laws satisfy
  all hypotheses, e.g. Brownian motion on `[0, 1]` with
  `d(s, t) = √|s − t|`, whose law lives on the closed separable subspace `C[0, 1] ⊆ ℓ^∞([0, 1])`;
  the file's non-vacuity example is only the degenerate one-point case.

## Related results elsewhere in the library

* The second assertion of Lemma 2.10.17 for Gaussian laws on `ℓ^∞(T)` (any index set, via a
  bounded shift `m`, e.g. `m f = P f`) and Proposition A.2.6 in covering-number form are in
  `EmpiricalProcess.Donsker.SudakovEntropy`.
* The second assertion of Lemma 2.10.17, for countable `IsDonskerL2` classes with an `L₂(P)`
  envelope, is `IsDonskerL2.hasSmallL2Entropy` (`EmpiricalProcess.Donsker.LipschitzHypotheses`),
  proved by Sudakov minoration for the Gaussian multiplier process at a fixed sample rather than
  via `𝔾 + ξ P`.
* Lemma 2.10.16 and Problem 2.10.2 are in `EmpiricalProcess.Donsker.LipschitzGaussianization`.
* Theorem 2.10.8 for countable Donsker classes with square-integrable envelopes is
  `isDonsker_compClass_of_isDonsker` (`EmpiricalProcess.Donsker.LipschitzHypotheses`); for
  countable and pointwise measurable Donsker classes with `‖P‖ < ∞` and no envelope moment it
  is in `EmpiricalProcess.Donsker.LipschitzDonskerGeneral`, and the second assertion of
  Lemma 2.10.17 for such countable classes is `IsDonsker.hasSmallL2Entropy`
  (`EmpiricalProcess.Donsker.LipschitzEmpiricalNorm`).
-/

namespace EmpiricalProcess
namespace LipschitzDonsker

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology

/-! ### The covering-number argument of Lemma 2.10.17 -/

section Abstract

variable {T : Type*} [PseudoEMetricSpace T]

/-- **Sudakov-type bound** for a set functional `Φ` on subsets of `A` (the abstract form of the
use of Sudakov's inequality A.2.6 in the proof of Lemma 2.10.17, vdV&W (2023), p. 286): for
every `S ⊆ A`, every `ε > 0` and every finite `ε`-separated `F ⊆ S`,
`ε √(log #F) ≤ C Φ(S) + b ε`. The book has `Φ(S) = E* ‖𝔾‖_{S − s}`, `C = 3` and `b = 0`; the
additive term `b ε` (the library's own) absorbs the shift in the library's Sudakov minoration. -/
def SudakovBound (A : Set T) (Φ : Set T → ℝ) (C b : ℝ) : Prop :=
  ∀ S ⊆ A, ∀ ε : ℝ≥0, 0 < ε → ∀ F : Finset T, (F : Set T) ⊆ S →
    IsSeparated (ε : ℝ≥0∞) (F : Set T) → (ε : ℝ) * √(Real.log F.card) ≤ C * Φ S + b * ε

/-- From `ε √(log n) ≤ X` with `ε > 0`: `n ≤ exp ((X / ε)²)`. -/
theorem natCast_le_exp_of_mul_sqrt_log_le {n : ℕ} {ε X : ℝ} (hε : 0 < ε)
    (h : ε * √(Real.log n) ≤ X) : (n : ℝ) ≤ Real.exp ((X / ε) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero]; exact (Real.exp_pos _).le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : √(Real.log n) ≤ X / ε := by rw [le_div_iff₀ hε]; linarith
  have h2 : Real.log n ≤ (X / ε) ^ 2 := by
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    calc Real.log n = √(Real.log n) ^ 2 := (Real.sq_sqrt hl).symm
      _ ≤ (X / ε) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn').symm
    _ ≤ _ := Real.exp_le_exp.2 h2

/-- A packing number is at most `N` once every finite separated subset has at most `N`
points. -/
theorem packingNumber_le_of_forall_finset {S : Set T} {ε : ℝ≥0} {N : ℕ}
    (h : ∀ F : Finset T, (F : Set T) ⊆ S → IsSeparated (ε : ℝ≥0∞) (F : Set T) → F.card ≤ N) :
    packingNumber ε S ≤ N := by
  refine iSup₂_le fun C hC => iSup_le fun hsep => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hDC, hD⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hDfin : D.Finite := Set.finite_of_encard_eq_coe (k := N + 1) (by rw [hD]; rfl)
  have := h hDfin.toFinset (by simpa using hDC.trans hC) (by simpa using hsep.subset hDC)
  have hc : (hDfin.toFinset.card : ℕ∞) = N + 1 := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hD]
  have : ((N + 1 : ℕ) : ℕ∞) ≤ N := by rw [Nat.cast_add, Nat.cast_one, ← hc]; exact_mod_cast this
  exact absurd (ENat.natCast_le_natCast.1 this) (by omega)

/-- Under a Sudakov-type bound, finite `ε`-separated subsets of `S ⊆ A` have at most
`exp (((C Φ(S) + b ε) / ε)²)` points. -/
theorem SudakovBound.card_le {A : Set T} {Φ : Set T → ℝ} {C b : ℝ} (h : SudakovBound A Φ C b)
    {S : Set T} (hS : S ⊆ A) {ε : ℝ≥0} (hε : 0 < ε) {F : Finset T} (hF : (F : Set T) ⊆ S)
    (hsep : IsSeparated (ε : ℝ≥0∞) (F : Set T)) :
    (F.card : ℝ) ≤ Real.exp (((C * Φ S + b * ε) / ε) ^ 2) :=
  natCast_le_exp_of_mul_sqrt_log_le (by exact_mod_cast hε) (h S hS ε hε F hF hsep)

/-- `√(log (a b)) ≤ √(log a) + √(log b)` for natural numbers `a, b ≥ 1`. -/
theorem sqrt_log_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    √(Real.log ((a : ℝ) * b)) ≤ √(Real.log a) + √(Real.log b) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  rw [Real.log_mul ha'.ne' hb'.ne', Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hla, Real.sq_sqrt hlb, Real.sqrt_nonneg (Real.log a),
    Real.sqrt_nonneg (Real.log b), mul_nonneg (Real.sqrt_nonneg (Real.log a))
      (Real.sqrt_nonneg (Real.log b))]

/-- **Lemma 2.10.17, abstract form** (vdV&W (2023), p. 286, first assertion; proof pp. 286–287).
Let `Φ` be a functional on subsets of `A` satisfying a Sudakov-type bound
(`SudakovBound A Φ C b`) and small on sets of small diameter: for every `η > 0` there is
`δ > 0` with `Φ(S) ≤ η` whenever `S ⊆ A` has all distances at most `δ`. Then
`ε √(log D(ε, A)) → 0` as `ε ↓ 0`, in the form: for every `η > 0` there is `ε₀ > 0` such that
every finite `ε`-separated subset `F` of `A` with `0 < ε < ε₀` has `ε √(log #F) ≤ η`.

The proof is the book's: take a maximal `δ/2`-separated set of `m` centres (finite by the
bound at scale `δ/2`) and partition `F` by nearest-centre assignment (the closed `δ/2`-balls
`Aⱼ` around the centres may overlap), so that `#F ≤ m · maxⱼ #(F ∩ Aⱼ)` and
`ε √(log #F) ≤ ε √(log m) + C maxⱼ Φ(Aⱼ) + b ε`. The book bounds `Φ(Aⱼ)` by
`E* ‖𝔾‖_{𝓕_δ}`; here this is the smallness hypothesis. Packing numbers replace the book's
covering numbers (they are larger: `Metric.coveringNumber_le_packingNumber`). -/
theorem SudakovBound.exists_mul_sqrt_log_card_le {A : Set T} {Φ : Set T → ℝ} {C b : ℝ}
    (h : SudakovBound A Φ C b) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hsmall : ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ S ⊆ A,
      (∀ s ∈ S, ∀ t ∈ S, edist s t ≤ δ) → Φ S ≤ η)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ → ∀ F : Finset T,
      (F : Set T) ⊆ A → IsSeparated (ε : ℝ≥0∞) (F : Set T) → (ε : ℝ) * √(Real.log F.card) ≤ η := by
  classical
  obtain ⟨δ, hδ, hΦ⟩ := hsmall (η / (2 * (C + 1))) (by positivity)
  set r : ℝ≥0 := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  -- the packing number at scale `r` is finite
  set N₀ : ℕ := ⌊Real.exp (((C * Φ A + b * r) / r) ^ 2)⌋₊
  have hpack : packingNumber r A ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top N₀) (packingNumber_le_of_forall_finset ?_)
    intro F hF hsep
    exact Nat.le_floor (h.card_le subset_rfl hr0 hF hsep)
  set M := maximalSeparatedSet r A with hMdef
  have hMfin : M.Finite := by
    refine Set.encard_ne_top_iff.1 ?_
    rw [hMdef, encard_maximalSeparatedSet hpack]; exact hpack
  have hcov := isCover_maximalSeparatedSet hpack
  set Mf := hMfin.toFinset
  set m := Mf.card
  set ε₀ : ℝ := η / (2 * (√(Real.log m) + b + 1)) with hε₀
  refine ⟨ε₀, by positivity, fun ε hε hεlt F hF hsep => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp; exact hη.le
  -- assign each point of `F` to a centre
  have hc : ∀ a ∈ F, ∃ c ∈ M, edist a c ≤ r := fun a ha => by
    obtain ⟨c, hcM, hd⟩ := hcov (hF ha)
    exact ⟨c, hcM, hd⟩
  choose! cof hcofM hcofd using hc
  have hmaps : ∀ a ∈ F, cof a ∈ Mf := fun a ha => hMfin.mem_toFinset.2 (hcofM a ha)
  have hMne : Mf.Nonempty := ⟨_, hmaps _ hFne.choose_spec⟩
  obtain ⟨c₀, hc₀, hmax⟩ := Mf.exists_max_image (fun c => (F.filter fun a => cof a = c).card) hMne
  set G := F.filter fun a => cof a = c₀
  have hcard : F.card ≤ m * G.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact (Finset.sum_le_card_nsmul _ _ _ fun c hc => hmax c hc).trans_eq (smul_eq_mul _ _)
  have hG1 : 1 ≤ G.card := by
    by_contra h0
    push Not at h0
    have : m * G.card = 0 := by rw [Nat.lt_one_iff.1 h0, mul_zero]
    have := Finset.card_pos.2 hFne
    omega
  have hm1 : 1 ≤ m := Finset.card_pos.2 hMne
  -- the cell of `c₀`
  set S : Set T := {a | a ∈ A ∧ edist a c₀ ≤ r}
  have hSA : S ⊆ A := fun a ha => ha.1
  have hGS : (G : Set T) ⊆ S := fun a ha => by
    simp only [G, Finset.coe_filter, mem_ofPred_eq] at ha
    exact ⟨hF ha.1, ha.2 ▸ hcofd a ha.1⟩
  have hdiam : ∀ s ∈ S, ∀ t ∈ S, edist s t ≤ δ := fun s hs t ht => by
    calc edist s t ≤ edist s c₀ + edist t c₀ := edist_triangle_right _ _ _
      _ ≤ r + r := add_le_add hs.2 ht.2
      _ = δ := by rw [← ENNReal.coe_add, hr, add_halves]
  have hΦS := hΦ S hSA hdiam
  have hGsep : IsSeparated (ε : ℝ≥0∞) (G : Set T) :=
    hsep.subset (by simp only [G, Finset.coe_filter]; exact fun a ha => ha.1)
  have hGb := h S hSA ε hε G hGS hGsep
  have hε' : (0 : ℝ) ≤ ε := ε.2
  have hlog : √(Real.log F.card) ≤ √(Real.log m) + √(Real.log G.card) := by
    refine le_trans (Real.sqrt_le_sqrt (Real.log_le_log ?_ ?_)) (sqrt_log_mul_le hm1 hG1)
    · exact_mod_cast Finset.card_pos.2 hFne
    · exact_mod_cast hcard
  have hC1 : C * (η / (2 * (C + 1))) ≤ η / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hεb : (ε : ℝ) * (√(Real.log m) + b) ≤ η / 2 := by
    have h1 : (ε : ℝ) * (√(Real.log m) + b + 1) ≤ η / 2 := by
      have := hεlt.le
      rw [hε₀, le_div_iff₀ (by positivity)] at this
      nlinarith [Real.sqrt_nonneg (Real.log m)]
    nlinarith
  calc (ε : ℝ) * √(Real.log F.card) ≤ ε * (√(Real.log m) + √(Real.log G.card)) :=
        mul_le_mul_of_nonneg_left hlog hε'
    _ = ε * √(Real.log m) + ε * √(Real.log G.card) := by ring
    _ ≤ ε * √(Real.log m) + (C * Φ S + b * ε) := by gcongr
    _ ≤ ε * √(Real.log m) + (C * (η / (2 * (C + 1))) + b * ε) := by gcongr
    _ ≤ η := by nlinarith

/-- **Lemma 2.10.17, abstract form, in packing numbers**: under the hypotheses of
`SudakovBound.exists_mul_sqrt_log_card_le`, for every `η > 0` and all small `ε > 0`,
`D(ε, A) ≤ exp ((η / ε)²)`, i.e. `ε² log D(ε, A) ≤ η²`. -/
theorem SudakovBound.exists_packingNumber_le {A : Set T} {Φ : Set T → ℝ} {C b : ℝ}
    (h : SudakovBound A Φ C b) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hsmall : ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ S ⊆ A,
      (∀ s ∈ S, ∀ t ∈ S, edist s t ≤ δ) → Φ S ≤ η)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
      packingNumber ε A ≤ ⌊Real.exp ((η / ε) ^ 2)⌋₊ := by
  obtain ⟨ε₀, hε₀, hF⟩ := h.exists_mul_sqrt_log_card_le hC hb hsmall hη
  refine ⟨ε₀, hε₀, fun ε hε hεlt => packingNumber_le_of_forall_finset fun F hFA hsep => ?_⟩
  exact Nat.le_floor (natCast_le_exp_of_mul_sqrt_log_le (by exact_mod_cast hε)
    (hF ε hε hεlt F hFA hsep))

/-- **From the explicit bound to the limit**: if for every `η > 0` and all small `ε > 0`,
`D(ε, A) ≤ exp ((η / ε)²)`, then `ε² log D(ε, A) → 0` as `ε ↓ 0` (with `D(ε, A)` read in `ℕ`;
it is finite for small `ε`). -/
theorem tendsto_sq_mul_log_packingNumber {A : Set T}
    (h : ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
      packingNumber ε A ≤ ⌊Real.exp ((η / ε) ^ 2)⌋₊) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) ^ 2 * Real.log (packingNumber ε A).toNat)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨ε₀, hε₀, hb⟩ := h (√(r / 2)) (by positivity)
  have hmem : {ε : ℝ≥0 | (ε : ℝ) < ε₀} ∈ 𝓝[>] (0 : ℝ≥0) :=
    mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds
      (show (0 : ℝ≥0) < ⟨ε₀, hε₀.le⟩ from hε₀))) fun x hx => NNReal.coe_lt_coe.2 hx
  filter_upwards [hmem, self_mem_nhdsWithin] with ε hεlt hεpos
  have hεpos' : 0 < ε := hεpos
  have hP := hb ε hεpos' hεlt
  set N := (packingNumber ε A).toNat
  have hN : (N : ℝ) ≤ Real.exp ((√(r / 2) / ε) ^ 2) := by
    have h1 : N ≤ ⌊Real.exp ((√(r / 2) / ε) ^ 2)⌋₊ := by
      simpa using ENat.toNat_le_toNat hP (ENat.natCast_ne_top _)
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlog : Real.log N ≤ (√(r / 2) / ε) ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · calc Real.log N ≤ Real.log (Real.exp ((√(r / 2) / ε) ^ 2)) :=
            Real.log_le_log (by exact_mod_cast hpos) hN
        _ = _ := Real.log_exp _
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hε' : (0 : ℝ) < ε := hεpos'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc (ε : ℝ) ^ 2 * Real.log N ≤ ε ^ 2 * (√(r / 2) / ε) ^ 2 := by gcongr
    _ = r / 2 := by rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
    _ < r := half_lt_self hr

/-- **Lemma 2.10.17, abstract form, as a limit**: under the hypotheses of
`SudakovBound.exists_mul_sqrt_log_card_le`, `ε² log D(ε, A) → 0` as `ε ↓ 0`. -/
theorem SudakovBound.tendsto_sq_mul_log_packingNumber {A : Set T} {Φ : Set T → ℝ} {C b : ℝ}
    (h : SudakovBound A Φ C b) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hsmall : ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ S ⊆ A,
      (∀ s ∈ S, ∀ t ∈ S, edist s t ≤ δ) → Φ S ≤ η) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) ^ 2 * Real.log (packingNumber ε A).toNat)
      (𝓝[>] 0) (𝓝 0) :=
  LipschitzDonsker.tendsto_sq_mul_log_packingNumber fun _ hη =>
    h.exists_packingNumber_le hC hb hsmall hη

end Abstract

/-! ### Lemma 2.10.17 for Gaussian processes -/

section Gaussian

open GaussianComparison GaussianApprox WithLp
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-- Increments of the symmetric square root of a positive semidefinite matrix:
`∑ₖ (√S_{ik} − √S_{jk})² = S_{ii} − 2 S_{ij} + S_{jj}`. -/
theorem sum_cfcSqrt_sub_sq {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (i j : n) :
    ∑ k, (CFC.sqrt S i k - CFC.sqrt S j k) ^ 2 = S i i - 2 * S i j + S j j := by
  set A := CFC.sqrt S
  have hsym : ∀ a b, A a b = A b a := by
    intro a b
    have h := congrFun (congrFun (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq a) b
    rw [Matrix.star_apply, star_trivial] at h
    exact h.symm
  have hAA : A * A = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have e : ∀ a b, S a b = ∑ k, A a k * A b k := fun a b => by
    rw [← hAA, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym k b]
  rw [e, e, e, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The multivariate normal law as the image of i.i.d. standard normals under the symmetric
square root of the covariance matrix, for lower integrals. -/
theorem lintegral_multivariateGaussian_eq {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) {g : EuclideanSpace ℝ n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂multivariateGaussian 0 S =
      ∫⁻ ξ, g (toLp 2 (CFC.sqrt S *ᵥ ξ)) ∂gaussPi n := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop), lintegral_map hg (by fun_prop)]
  simp

variable {T : Type*}

/-- `‖z s − z t‖ ≤ 2 ‖z‖` in `ℓ^∞(T)`, in `[0, ∞]`. -/
theorem enorm_apply_sub_le (z : LInf T) (s t : T) : ‖z s - z t‖ₑ ≤ 2 * ‖z‖ₑ := by
  have h1 : ∀ u, ‖z u‖ₑ ≤ ‖z‖ₑ := fun u => by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero z u)
  calc ‖z s - z t‖ₑ ≤ ‖z s‖ₑ + ‖z t‖ₑ := enorm_sub_le
    _ ≤ ‖z‖ₑ + ‖z‖ₑ := add_le_add (h1 s) (h1 t)
    _ = 2 * ‖z‖ₑ := (two_mul _).symm

/-- The Gaussian functional of Lemma 2.10.17: `Φ(S) = E sup_{s, t ∈ S} |𝔾ₛ − 𝔾ₜ|` for a law `ν`
on `ℓ^∞(T)` (the book uses `E* ‖𝔾‖_{S − s}` for `s ∈ S`, which lies between `Φ(S)/2` and
`Φ(S)`). As a `toReal` it is `0` when the expectation is infinite; it is meaningful only under
`∫⁻ ‖z‖ₑ dν < ∞`, which all theorems using it assume. -/
noncomputable def gaussIncrSup (ν : Measure (LInf T)) (S : Set T) : ℝ :=
  (∫⁻ z, ⨆ s ∈ S, ⨆ t ∈ S, ‖z s - z t‖ₑ ∂ν).toReal

/-- The modulus `sup_{d(s, t) ≤ δ} |z s − z t|` of a path. -/
noncomputable def pathOsc [PseudoEMetricSpace T] (δ : ℝ≥0) (z : LInf T) : ℝ≥0∞ :=
  ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖z s - z t‖ₑ

/-- The path modulus is lower semicontinuous, hence Borel measurable on `ℓ^∞(T)`. -/
theorem measurable_pathOsc [PseudoEMetricSpace T] (δ : ℝ≥0) :
    Measurable (pathOsc (T := T) δ) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun s => lowerSemicontinuous_iSup fun t =>
    lowerSemicontinuous_iSup fun _ => ?_
  exact (((lp.evalCLM ℝ (fun _ : T => ℝ) ∞ s).continuous.sub
    (lp.evalCLM ℝ (fun _ : T => ℝ) ∞ t).continuous).enorm).lowerSemicontinuous

/-- The path modulus is monotone in the radius. -/
theorem pathOsc_mono [PseudoEMetricSpace T] {δ δ' : ℝ≥0} (h : δ ≤ δ') (z : LInf T) :
    pathOsc δ z ≤ pathOsc δ' z :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun hst =>
    ⟨hst.trans (ENNReal.coe_le_coe.2 h), le_rfl⟩

/-- `sup_{d(s, t) ≤ δ} |z s − z t| ≤ 2 ‖z‖`. -/
theorem pathOsc_le [PseudoEMetricSpace T] (δ : ℝ≥0) (z : LInf T) :
    pathOsc δ z ≤ 2 * ‖z‖ₑ :=
  iSup_le fun s => iSup_le fun t => iSup_le fun _ => enorm_apply_sub_le z s t

/-- **Mean modulus of continuity** (the step `E* ‖𝔾‖_{𝓕_δ} → 0` of the proof of
Lemma 2.10.17, p. 287): for a measure `ν` on `ℓ^∞(T)`, `T` pseudo-extended metric, if almost all
paths are uniformly continuous and `∫ ‖z‖ dν < ∞`, then `E sup_{d(s, t) ≤ δ} |𝔾ₛ − 𝔾ₜ| → 0` as
`δ ↓ 0` (monotone convergence; no Gaussianity is used). -/
theorem exists_lintegral_pathOsc_lt [PseudoEMetricSpace T] {ν : Measure (LInf T)}
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞)
    (huc : ∀ᵐ z ∂ν, UniformContinuous fun t => z t) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∫⁻ z, pathOsc δ z ∂ν < η := by
  set f : ℕ → LInf T → ℝ≥0∞ := fun n => pathOsc ((n : ℝ≥0) + 1)⁻¹ with hf
  have hanti : Antitone f := fun m n hmn z =>
    pathOsc_mono (inv_anti₀ (by positivity) (by gcongr)) z
  have hfin : ∫⁻ z, f 0 z ∂ν ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ z, 2 * ‖z‖ₑ ∂ν) ?_ (lintegral_mono fun z =>
      pathOsc_le _ z)
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) hint
  have hlim := lintegral_iInf (fun n => measurable_pathOsc _) hanti hfin
  have hzero : ∫⁻ z, ⨅ n, f n z ∂ν = 0 := by
    rw [← lintegral_zero (μ := ν)]
    refine lintegral_congr_ae (huc.mono fun z hz => ?_)
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨δ, hδ, hzδ⟩ := EMetric.uniformContinuous_iff_le.1 hz ε (by exact_mod_cast hε)
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    refine (iInf_le _ n).trans ?_
    rw [zero_add]
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
    have hd : edist s t ≤ δ := by
      refine hst.trans (le_trans ?_ hn.le)
      rw [ENNReal.coe_inv (by positivity)]
      push_cast
      exact ENNReal.inv_le_inv.2 le_self_add
    rw [← edist_eq_enorm_sub]
    exact hzδ hd
  rw [hzero] at hlim
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 (hlim ▸ hη)
  exact ⟨((n : ℝ≥0) + 1)⁻¹, by positivity, hn⟩

variable [PseudoMetricSpace T] {ν : Measure (LInf T)}

/-- `e √(2π) ≤ 7`. -/
theorem exp_one_mul_sqrt_two_pi_le_seven : Real.exp 1 * √(2 * Real.pi) ≤ 7 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hs : √(2 * Real.pi) ≤ 2.51 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have := Real.sqrt_nonneg (2 * Real.pi)
  nlinarith [Real.exp_pos 1]

/-- **Sudakov's inequality for a Gaussian law on `ℓ^∞(T)`** (vdV&W (2023), Proposition A.2.6,
p. 607, in the library's weaker form `GaussianComparison.sudakov_minoration`), in the form
`SudakovBound` used for Lemma 2.10.17. Let `ν` be a Borel law on `ℓ^∞(T)` whose marginals are
centred Gaussian with covariance kernel `Γ`, and let the pseudometric of `T` be dominated by
the intrinsic (standard-deviation) semimetric, `d(s, t)² ≤ Γ(s, s) − 2 Γ(s, t) + Γ(t, t)`. If
`∫ ‖z‖ dν < ∞`, then for every `A ⊆ T`, `S ⊆ A` and finite `ε`-separated `F ⊆ S`,
`ε √(log #F) ≤ (√2 / (1 − e⁻¹)) E sup_{s, t ∈ S} |𝔾ₛ − 𝔾ₜ| + √(log 16) ε`. The constants are the
library's own (the book: `ε √(log N) ≤ 3 E* ‖𝔾‖_{S − s}`, `s ∈ S`). -/
theorem sudakovBound_gaussIncrSup {Γ : T → T → ℝ}
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) {A : Set T} :
    SudakovBound A (gaussIncrSup ν) (√2 / (1 - Real.exp (-1))) (√(Real.log 16)) := by
  classical
  intro S _ ε hε F hFS hsep
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have he1 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith
  have hΦ0 : 0 ≤ gaussIncrSup ν S := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ √2 / (1 - Real.exp (-1)) := by positivity
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, Real.sqrt_zero, mul_zero]; positivity
  obtain ⟨n, hn⟩ : ∃ n, F.card = n + 1 := ⟨F.card - 1, by omega⟩
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  set cst := Real.exp 1 * √(2 * Real.pi) with hcst
  have hc7 : cst ≤ 7 := exp_one_mul_sqrt_two_pi_le_seven
  have hcpos : 0 < cst := by positivity
  by_cases hbig : cst ≤ n
  swap
  · -- few points: `#F ≤ 16`
    have hle : √(Real.log F.card) ≤ √(Real.log 16) := by
      refine Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hpos) ?_)
      rw [hn]; push_cast; linarith [not_le.1 hbig]
    have := mul_le_mul_of_nonneg_left hle hε'.le
    nlinarith [mul_nonneg hC0 hΦ0]
  -- enumerate `F`
  have hcardF : Fintype.card F = n + 1 := by rw [Fintype.card_coe, hn]
  set e := Fintype.equivFinOfCardEq hcardF
  set c : Fin (n + 1) → T := fun i => (e.symm i : T) with hcdef
  have hcF : ∀ i, c i ∈ F := fun i => (e.symm i).2
  have hcinj : Function.Injective c := fun i j hij => e.symm.injective (Subtype.ext hij)
  set Sm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => Γ (c i) (c j)
  set A := CFC.sqrt Sm
  set A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i k => A i k - A 0 k
  have hsepA : ∀ i j, i ≠ j → (ε : ℝ) ^ 2 ≤ ∑ k, (A' i k - A' j k) ^ 2 := by
    intro i j hij
    have hd : (ε : ℝ≥0∞) < edist (c i) (c j) := hsep (hcF i) (hcF j) (hcinj.ne hij)
    have hd' : (ε : ℝ) < dist (c i) (c j) := by
      rw [edist_dist] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.2).1 (by simpa using hd)
    have hs : ∑ k, (A' i k - A' j k) ^ 2 = Γ (c i) (c i) - 2 * Γ (c i) (c j) + Γ (c j) (c j) := by
      simp only [A', sub_sub_sub_cancel_right]
      rw [sum_cfcSqrt_sub_sq (hpsd _ c)]
      simp
    rw [hs]
    exact (pow_le_pow_left₀ ε.2 hd'.le 2).trans (hdist _ _)
  have hsud := sudakov_minoration A' ε.2 hsepA hbig
  -- the expected maximum is bounded by the functional
  have hA'v : ∀ ξ, A' *ᵥ ξ = fun i => (A *ᵥ ξ) i - (A *ᵥ ξ) 0 := fun ξ => by
    funext i
    simp only [Matrix.mulVec, dotProduct, A', sub_mul, Finset.sum_sub_distrib]
  have hv0 : ∀ ξ, 0 ≤ vmax (A' *ᵥ ξ) := fun ξ => by
    rw [hA'v]
    have := le_vmax (fun i => (A *ᵥ ξ) i - (A *ᵥ ξ) 0) 0
    simpa using this
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (vmax fun i => x i - x 0) with hg
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (continuous_vmax.comp ?_).measurable
    exact continuous_pi fun i =>
      ((PiLp.continuous_apply 2 _ i).sub (PiLp.continuous_apply 2 _ 0))
  have hcm : Measurable (coordVec c) := (continuous_coordVec c).measurable
  have hfin : ∫⁻ z, ⨆ s ∈ S, ⨆ t ∈ S, ‖z s - z t‖ₑ ∂ν ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ z, 2 * ‖z‖ₑ ∂ν) ?_ (lintegral_mono fun z =>
      iSup₂_le fun s _ => iSup₂_le fun t _ => enorm_apply_sub_le z s t)
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) hint
  have hE : ∫ ξ, vmax (A' *ᵥ ξ) ∂gaussPi (Fin (n + 1)) ≤ gaussIncrSup ν S := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hv0)
      (continuous_vmax.comp (continuous_mulVec A')).aestronglyMeasurable]
    refine ENNReal.toReal_mono hfin ?_
    calc ∫⁻ ξ, ENNReal.ofReal (vmax (A' *ᵥ ξ)) ∂gaussPi (Fin (n + 1))
        = ∫⁻ ξ, g (toLp 2 (A *ᵥ ξ)) ∂gaussPi (Fin (n + 1)) := by
          refine lintegral_congr fun ξ => ?_
          simp only [hg, hA'v]
      _ = ∫⁻ x, g x ∂multivariateGaussian 0 Sm :=
          (lintegral_multivariateGaussian_eq Sm hgm).symm
      _ = ∫⁻ z, g (coordVec c z) ∂ν := by rw [← hν, lintegral_map hgm hcm]
      _ ≤ ∫⁻ z, ⨆ s ∈ S, ⨆ t ∈ S, ‖z s - z t‖ₑ ∂ν := by
          refine lintegral_mono fun z => ?_
          obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup'
            (Finset.univ_nonempty (α := Fin (n + 1)))
            fun i => (coordVec c z) i - (coordVec c z) 0
          simp only [hg, vmax]
          rw [hi]
          simp only [coordVec, PiLp.toLp_apply]
          refine le_trans ?_ (le_iSup₂_of_le (c i) (hFS (hcF i))
            (le_iSup₂_of_le (c 0) (hFS (hcF 0)) le_rfl))
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  -- combine
  have hlogsplit : √(Real.log F.card) ≤ √(Real.log (n / cst)) + √(Real.log 16) := by
    have hq : 1 ≤ (n : ℝ) / cst := (one_le_div hcpos).2 hbig
    have h16 : (F.card : ℝ) ≤ (n / cst) * 16 := by
      rw [hn]; push_cast
      rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]
      nlinarith
    have hl1 : 0 ≤ Real.log (n / cst) := Real.log_nonneg hq
    calc √(Real.log F.card) ≤ √(Real.log ((n / cst) * 16)) :=
          Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hpos) h16)
      _ = √(Real.log (n / cst) + Real.log 16) := by
          rw [Real.log_mul (by positivity) (by norm_num)]
      _ ≤ √(Real.log (n / cst)) + √(Real.log 16) := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [Real.sq_sqrt hl1, Real.sq_sqrt hl16,
            Real.sqrt_nonneg (Real.log (n / cst)), Real.sqrt_nonneg (Real.log 16),
            mul_nonneg (Real.sqrt_nonneg (Real.log (n / cst))) (Real.sqrt_nonneg (Real.log 16))]
  have hmain : (ε : ℝ) * √(Real.log (n / cst)) ≤
      √2 / (1 - Real.exp (-1)) * gaussIncrSup ν S := by
    have h2 := hsud.trans hE
    rw [div_mul_eq_mul_div, le_div_iff₀ he1]
    have hs2 : 0 < √2 := by positivity
    calc (ε : ℝ) * √(Real.log (n / cst)) * (1 - Real.exp (-1))
        = √2 * ((1 - Real.exp (-1)) / √2 * ε * √(Real.log (n / cst))) := by
          field_simp
      _ ≤ √2 * gaussIncrSup ν S := mul_le_mul_of_nonneg_left h2 hs2.le
  calc (ε : ℝ) * √(Real.log F.card) ≤ ε * (√(Real.log (n / cst)) + √(Real.log 16)) :=
        mul_le_mul_of_nonneg_left hlogsplit hε'.le
    _ = ε * √(Real.log (n / cst)) + √(Real.log 16) * ε := by ring
    _ ≤ _ := by linarith

/-- **Lemma 2.10.17** (vdV&W (2023), p. 286, first assertion), for a Gaussian law on `ℓ^∞(T)`:
let `ν` be a Borel probability measure on `ℓ^∞(T)` with centred Gaussian marginals of
covariance kernel `Γ` (positive semidefinite on finite families), let the pseudometric of `T`
satisfy `d(s, t)² ≤ Γ(s, s) − 2 Γ(s, t) + Γ(t, t)` (with equality, the intrinsic semimetric:
the book's `ρ_P` when `ν` is the `P`-Brownian bridge), and let almost all paths be uniformly
`d`-continuous with `∫ ‖z‖ dν < ∞` (a pre-Gaussian class, §2.1.2, p. 138). Then for every
`A ⊆ T`, `ε² log D(ε, A, d) → 0`: for every `η > 0` and all small `ε > 0`,
`D(ε, A, d) ≤ exp ((η / ε)²)` (limit form: `tendsto_sq_mul_log_packingNumber_of_gaussian`).

Deviations: packing numbers `D` in place of the book's covering numbers `N ≤ D`
(`Metric.coveringNumber_le_packingNumber`); the integrability `∫ ‖z‖ dν < ∞` is a hypothesis
(true for every such law via total boundedness of `T` and Proposition A.2.3, not formalized in
this generality; for a tight law see `exists_lintegral_exp_mul_sq_norm_lt_top_of_isGaussian`);
the Sudakov constants are the library's (`sudakovBound_gaussIncrSup`). The second assertion
(`ε² log N(ε, 𝓕, L₂(P)) → 0`) is `IsDonskerL2.hasSmallL2Entropy` for countable classes, and
`SudakovEntropy.tendsto_sq_mul_log_packingNumber_of_gaussian_add` for Gaussian laws on
`ℓ^∞`. -/
theorem exists_packingNumber_le_of_gaussian {Γ : T → T → ℝ}
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (huc : ∀ᵐ z ∂ν, UniformContinuous fun t => z t)
    {A : Set T} {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
      packingNumber ε A ≤ ⌊Real.exp ((η / ε) ^ 2)⌋₊ := by
  have he1 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith
  refine (sudakovBound_gaussIncrSup hν hpsd hdist hint).exists_packingNumber_le
    (by positivity) (Real.sqrt_nonneg _) (fun η' hη' => ?_) hη
  obtain ⟨δ, hδ, hlt⟩ := exists_lintegral_pathOsc_lt hint huc (ENNReal.ofReal_pos.2 hη')
  refine ⟨δ, hδ, fun S _ hS => ENNReal.toReal_le_of_le_ofReal hη'.le (le_trans ?_ hlt.le)⟩
  exact lintegral_mono fun z => iSup₂_le fun s hs => iSup₂_le fun t ht =>
    le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le (hS s hs t ht) le_rfl))

/-- **Lemma 2.10.17** (first assertion) for Gaussian laws on `ℓ^∞(T)`, as a limit:
`ε² log D(ε, A, d) → 0` as `ε ↓ 0`, under the hypotheses of
`exists_packingNumber_le_of_gaussian`. -/
theorem tendsto_sq_mul_log_packingNumber_of_gaussian {Γ : T → T → ℝ}
    (hν : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i j => Γ (c i) (c j)))
    (hpsd : ∀ k (c : Fin k → T), (Matrix.of fun i j => Γ (c i) (c j)).PosSemidef)
    (hdist : ∀ s t, dist s t ^ 2 ≤ Γ s s - 2 * Γ s t + Γ t t)
    (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞) (huc : ∀ᵐ z ∂ν, UniformContinuous fun t => z t)
    (A : Set T) :
    Tendsto (fun ε : ℝ≥0 => (ε : ℝ) ^ 2 * Real.log (packingNumber ε A).toNat)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_sq_mul_log_packingNumber fun _ hη =>
    exists_packingNumber_le_of_gaussian hν hpsd hdist hint huc hη

end Gaussian

/-! ### Non-vacuity -/

section Examples

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The hypotheses of `exists_packingNumber_le_of_gaussian` are satisfiable (degenerate case:
the zero process on a one-point index set). Genuine infinite-index examples, such as Brownian
motion on `[0, 1]` with `d(s, t) = √|s − t|` (law on the closed separable subspace
`C[0, 1] ⊆ ℓ^∞([0, 1])`), satisfy the hypotheses but are not constructed in the library. -/
example : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
    packingNumber ε (univ : Set Unit) ≤ ⌊Real.exp ((1 / ε) ^ 2)⌋₊ := by
  refine exists_packingNumber_le_of_gaussian (ν := Measure.dirac (0 : LInf Unit))
    (Γ := fun _ _ => 0) (fun k c => ?_) (fun k c => ?_) (fun s t => by simp) ?_
    (Eventually.of_forall fun z => ?_) one_pos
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

end Examples

end LipschitzDonsker
end EmpiricalProcess
