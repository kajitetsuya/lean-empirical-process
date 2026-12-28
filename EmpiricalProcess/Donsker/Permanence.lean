/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Entropy.Packing
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.VC.HullEntropy
import EmpiricalProcess.Maximal.SubGaussian
import EmpiricalProcess.Maximal.FiniteMax
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Permanence under transformation (§2.10)

van der Vaart and Wellner (2023), §2.10, pp. 280–295. The permanence theorems for the
predicates `IsGlivenkoCantelli` and `IsDonskerL2` of `EmpiricalProcess.Donsker.Predicates`
(Theorems 2.10.1–2.10.2), and the quantitative ingredients of §2.10, in general form. The
Donsker permanence results are proved for the `L₂(P)` form `IsDonskerL2`; the converse of
Problem 2.1.2 (Theorem 1.5.7, necessity), `IsDonsker.isDonskerL2` in
`EmpiricalProcess.Donsker.Characterization`, transfers them to the book's `IsDonsker`
(e.g. `IsDonsker.lpPointwiseClosure` there). `IsDonskerL2.isDonsker` gives the book's property
under an integrable envelope.
Finite unions (`IsDonskerL2.union`), `IsDonsker.mono`, bounded linear images
(`IsDonsker.linearImage`) and pairwise sums for the book's predicate are in
`EmpiricalProcess.Donsker.Unions`.

## Main results

* `IsGlivenkoCantelli.mono`, `IsDonskerL2.mono`: **Theorem 2.10.1 (i), (ii)** (p. 281),
  subclasses; (ii) in the `L₂(P)` form.
* `lpPointwiseClosure`, `IsGlivenkoCantelli.lpPointwiseClosure`,
  `IsDonskerL2.lpPointwiseClosure`: **Theorem 2.10.2 (i), (ii)** (p. 281), closures `𝓕̄₁` and
  `𝓕̄₂` (pointwise and `L_r(P)` limits); (ii) in the `L₂(P)` form.
* `sum_mul_dist_comp_le`, `exists_sum_mul_dist_comp_lt`, `exists_avg_dist_comp_lt`:
  **Lemma 2.10.6** (p. 283). The book's proof is by contradiction through Prohorov's theorem; the
  library proves an explicit inequality instead: if `ω_φ(η) ≤ ε` is a modulus of `φ` on `K` and
  `B` bounds the oscillation of `φ` on `K`, then for nonnegative weights `wᵢ`,
  `∑ wᵢ d(φ aᵢ, φ bᵢ) ≤ ε ∑ wᵢ + (B / η) ∑ wᵢ d(aᵢ, bᵢ)`. The book's statement (`K ⊂ ℝ^k` compact,
  `φ` continuous, uniform weights `1/n`, any norm) is the special case
  `exists_avg_dist_comp_lt`, for `K` compact in any pseudometric space and any sub-probability
  weights (`exists_sum_mul_dist_comp_lt`).
* `compClass`: the class `φ ∘ (𝓕₁, …, 𝓕ₖ)` of p. 280, for a finite index type `ι`.
* `lpPackingNumber_compClass_le`, `lpPackingNumber_compClass_le_envelope`: the entropy bound in
  **Theorem 2.10.22** (p. 290) under the Hölder–Lipschitz condition (2.10.21), in packing
  numbers (see "Deviations"). `enorm_mul_sub_mul_rpow_two_le` verifies (2.10.21) for products
  (Example 2.10.25).
* `exists_lintegral_sup_le_of_tail`, `exists_lintegral_sup_le_of_tail'`: **Lemma 2.10.18**
  (p. 287), the maximal inequality for finitely many variables concentrated around medians, with
  Borell's inequality (2.10.19) as a hypothesis (discharged in `Donsker/GaussianMaxima.lean`).

## Deviations and conventions (the library's own)

* **Lemma 2.10.6.** The general form allows any pseudometric spaces, any set `K` on which `φ` is
  uniformly continuous and bounded, and any nonnegative weights. The explicit constant
  `δ = ε η / (2 max(B, 1))` is the library's.
* **Theorem 2.10.22.** The condition (2.10.21) is written as
  `|φ∘f(x) − φ∘g(x)|² ≤ ∑ᵢ Lᵢ(x) |fᵢ(x) − gᵢ(x)|^{pᵢ}` with `Lᵢ = L²_{α,i}` (`[0, ∞]`-valued)
  and `pᵢ = 2αᵢ`; any `pᵢ > 0` is allowed (the book has `αᵢ ∈ (0, 1]`). The measures are
  `Rᵢ = Lᵢ · Q` without normalization (the book normalizes `Rᵢ` to a probability measure, which
  does not change the entropy number, Problem 2.10.5), and `Q` is any measure (the book takes
  finitely discrete `Q`, inside a supremum). The library states entropy bounds for packing
  numbers (`lpPackingNumber`), so the bound reads `D(2ε‖L·F^α‖_{Q,2}, φ(𝓕), L₂(Q)) ≤
  ∏ᵢ D(ε^{1/αᵢ}‖Fᵢ‖_{Rᵢ,2αᵢ}, 𝓕ᵢ, L_{2αᵢ}(Rᵢ))`: covering numbers on the right are replaced by
  the (larger) packing numbers, and the covering number on the left by the packing number at twice
  the radius (`N(ε) ≤ D(ε)` and `D(2ε) ≤ N(ε)`, p. 147). The book's net in its proof is a
  covering net; the library uses maximal separated sets, which are nets of the same radius.
* **Lemma 2.10.18.** Borell's inequality A.2.1 is not used in this file (it is proved for
  countable index sets in `Probability/BorellTIS.lean` and applied to this lemma in
  `Donsker/GaussianMaxima.lean`). Here the concentration (2.10.19)
  enters as a hypothesis, in the weaker sub-Gaussian form `P(|Yᵢ − Mᵢ| > x) ≤ 2e^{−x²/(2σᵢ²)}`
  (`subGaussianTail`), for any real random variables `Yᵢ` and any centres `Mᵢ` (not necessarily
  medians). No Gaussian structure, separability or independence is used. The expectations are
  lower integrals of positive parts, `E Y⁺`. The universal constant `K` is existential, built from
  the constants of Lemmas 2.2.1–2.2.2 in the library.

## Not formalized

* Theorem 2.10.3 (symmetric convex hulls) is not in this file: part (i) is in
  `EmpiricalProcess.Donsker.PermanenceGlivenkoCantelli`, part (ii) in
  `EmpiricalProcess.Donsker.ConvexHullDonsker`.
* Theorem 2.10.5 (continuous transformations of Glivenko–Cantelli classes) is not in this file:
  an entropy form is in `EmpiricalProcess.Donsker.GlivenkoCantelliPermanence`, the book's form
  for pointwise measurable classes in `EmpiricalProcess.Donsker.GlivenkoCantelliComposition`,
  for `P`-measurable classes in `EmpiricalProcess.Donsker.GlivenkoCantelliCompositionMeasurable`
  and for general classes (given a consistent lifting) in
  `EmpiricalProcess.Donsker.GlivenkoCantelliCompositionGeneral`.
* Theorem 2.10.8, Corollary 2.10.15 and Examples 2.10.9–2.10.13 (Lipschitz transformations,
  sums, finite unions, products) are not in this file: Theorem 2.10.8 is in
  `EmpiricalProcess.Donsker.LipschitzDonskerGeneral` (countable classes, classes with a dense
  countable subclass, and pointwise measurable classes without square-integrable envelopes) and
  `EmpiricalProcess.Donsker.LipschitzPointwise` (pointwise measurable classes with
  square-integrable envelopes), its assembly step and condition (2.10.7) for
  Examples 2.10.9–2.10.12 in `EmpiricalProcess.Donsker.LipschitzTransform`, and
  Corollary 2.10.15 and the Donsker conclusions of Examples 2.10.9–2.10.13 in
  `EmpiricalProcess.Donsker.PermanenceGlivenkoCantelli`.
  Finite unions `𝓕 ∪ 𝓖` in the `L₂(P)` form are proved directly (without
  Theorem 2.10.8) in `EmpiricalProcess.Donsker.Unions` (`IsDonskerL2.union`), and sums `𝓕 + 𝓖`
  for the book's predicate there as bounded linear images (`IsDonsker.add_of_union`). The
  Donsker conclusion of Theorem 2.10.22 (whose transfer passes to the weighted measures
  `Lᵢ · Q`) is in `EmpiricalProcess.Donsker.UniformEntropyPermanence`, through the equality of
  the uniform entropy over finitely discrete and over empirical measures
  (`EmpiricalProcess.Donsker.UniformEntropyDiscrete`).
* Examples 2.10.28–2.10.30 (partitions): Example 2.10.30 is in
  `EmpiricalProcess.Donsker.PartitionExamples`, Example 2.10.29 in
  `EmpiricalProcess.Donsker.ConvexSetsExample` and, with the "in particular" clause, in
  `EmpiricalProcess.Donsker.ConvexSetsBronstein`, Example 2.10.28 in
  `EmpiricalProcess.Donsker.SmoothPartition` and, in the book's form, in
  `EmpiricalProcess.Donsker.SmoothPartitionInterior`.
  Theorems 2.10.26–2.10.27 are in `EmpiricalProcess.Donsker.PermanenceGlivenkoCantelli`
  (`isGlivenkoCantelli_of_partition`, `isDonskerL2_of_partition`, `isDonsker_of_partition`),
  with direct proofs (almost sure for 2.10.26; square-integrable envelope for 2.10.27).
* Examples 2.10.23–2.10.25 (powers, square roots, products) are not in this file: see
  `EmpiricalProcess.Donsker.UniformEntropyPermanence` (Example 2.10.24 for `α = 1` and
  `α = 1/2`) and `EmpiricalProcess.Donsker.UniformEntropySqrt` (Example 2.10.24 for every
  `α ∈ [1/2, 1]` under a positive lower envelope).
* Lemma 2.10.16 (needs the multiplier theorems) and Lemma 2.10.17 (needs Sudakov's inequality in
  covering-number form; the finite-point minoration is `GaussianComparison.sudakov_minoration`,
  for finite index sets and with the library's constant, not the book's).
* The integral form of Theorem 2.10.22 (the change of variables `ε^{1/αᵢ} ↦ ε` in the uniform
  entropy integrals) and its Donsker consequence are not in this file: see
  `EmpiricalProcess.Donsker.UniformEntropyPermanence`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Lemma 2.10.6 -/

section Averaging

variable {ι α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- **Lemma 2.10.6, explicit form** (p. 283; the book's proof is by contradiction). If
`d(x, y) < η` implies `d(φ x, φ y) ≤ ε` on `K` and `B` bounds `d(φ x, φ y)` on `K`, then for
nonnegative weights, `∑ wᵢ d(φ aᵢ, φ bᵢ) ≤ ε ∑ wᵢ + (B / η) ∑ wᵢ d(aᵢ, bᵢ)`. -/
theorem sum_mul_dist_comp_le (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    {K : Set α} {φ : α → β} {η ε B : ℝ} (hη : 0 < η)
    (hmod : ∀ x ∈ K, ∀ y ∈ K, dist x y < η → dist (φ x) (φ y) ≤ ε)
    (hB : ∀ x ∈ K, ∀ y ∈ K, dist (φ x) (φ y) ≤ B) {a b : ι → α}
    (ha : ∀ i ∈ s, a i ∈ K) (hb : ∀ i ∈ s, b i ∈ K) :
    ∑ i ∈ s, w i * dist (φ (a i)) (φ (b i)) ≤
      ε * ∑ i ∈ s, w i + B / η * ∑ i ∈ s, w i * dist (a i) (b i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hB0 : 0 ≤ B := dist_nonneg.trans (hB _ (ha i hi) _ (ha i hi))
  have hterm : dist (φ (a i)) (φ (b i)) ≤ ε + B / η * dist (a i) (b i) := by
    rcases lt_or_ge (dist (a i) (b i)) η with h | h
    · have h1 := hmod _ (ha i hi) _ (hb i hi) h
      have h2 : 0 ≤ B / η * dist (a i) (b i) := by positivity
      linarith
    · have hε : 0 ≤ ε :=
        dist_nonneg.trans (hmod _ (ha i hi) _ (ha i hi) (by simpa using hη))
      have h1 : B ≤ B / η * dist (a i) (b i) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        exact mul_le_mul_of_nonneg_left h hB0
      have h2 := hB _ (ha i hi) _ (hb i hi)
      linarith
  calc w i * dist (φ (a i)) (φ (b i)) ≤ w i * (ε + B / η * dist (a i) (b i)) :=
        mul_le_mul_of_nonneg_left hterm (hw i hi)
    _ = ε * w i + B / η * (w i * dist (a i) (b i)) := by ring

/-- **Lemma 2.10.6, general form** (p. 283): for `K` compact and `φ` continuous on `K`, for every
`ε > 0` there is `δ > 0` such that, for all finitely many points `aᵢ, bᵢ ∈ K` and nonnegative
weights with `∑ wᵢ ≤ 1`, `∑ wᵢ d(aᵢ, bᵢ) < δ` implies `∑ wᵢ d(φ aᵢ, φ bᵢ) < ε`. -/
theorem exists_sum_mul_dist_comp_lt {K : Set α} (hK : IsCompact K) {φ : α → β}
    (hφ : ContinuousOn φ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a b : ι → α),
      (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i ≤ 1 → (∀ i ∈ s, a i ∈ K) → (∀ i ∈ s, b i ∈ K) →
      ∑ i ∈ s, w i * dist (a i) (b i) < δ → ∑ i ∈ s, w i * dist (φ (a i)) (φ (b i)) < ε := by
  have huc : UniformContinuousOn φ K := hK.uniformContinuousOn_of_continuous hφ
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (hK.image_of_continuousOn hφ).isBounded
  set B : ℝ := max C 1 with hBdef
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨ε * η / (2 * B), by positivity, fun s w a b hw hw1 ha hb hsum => ?_⟩
  have hmain := sum_mul_dist_comp_le s hw hη (K := K) (φ := φ) (ε := ε / 2) (B := B)
    (fun x hx y hy hxy => (hmod x hx y hy hxy).le)
    (fun x hx y hy => (hC (mem_image_of_mem φ hx) (mem_image_of_mem φ hy)).trans
      (le_max_left _ _)) ha hb
  have h1 : ε / 2 * ∑ i ∈ s, w i ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_left hw1 (half_pos hε).le
    linarith
  have h2 : B / η * ∑ i ∈ s, w i * dist (a i) (b i) < ε / 2 := by
    have hBη : 0 < B / η := div_pos hB0 hη
    calc B / η * ∑ i ∈ s, w i * dist (a i) (b i) < B / η * (ε * η / (2 * B)) :=
          mul_lt_mul_of_pos_left hsum hBη
      _ = ε / 2 := by field_simp
  linarith

/-- **Lemma 2.10.6** (p. 283), the book's form: for `K` compact and `φ` continuous on `K`, for
every `ε > 0` there is `δ > 0` such that for all `n` and `a₁, …, aₙ, b₁, …, bₙ ∈ K`,
`n⁻¹ ∑ d(aᵢ, bᵢ) < δ` implies `n⁻¹ ∑ d(φ aᵢ, φ bᵢ) < ε`. The book has `K ⊂ ℝ^k` with the
distance of a norm and `φ` real-valued; here `K` lies in any pseudometric space. -/
theorem exists_avg_dist_comp_lt {K : Set α} (hK : IsCompact K) {φ : α → β}
    (hφ : ContinuousOn φ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (a b : Fin n → α), (∀ i, a i ∈ K) → (∀ i, b i ∈ K) →
      (n : ℝ)⁻¹ * ∑ i, dist (a i) (b i) < δ →
      (n : ℝ)⁻¹ * ∑ i, dist (φ (a i)) (φ (b i)) < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_sum_mul_dist_comp_lt hK hφ hε
  refine ⟨δ, hδ, fun n a b ha hb hsum => ?_⟩
  have hw1 : ∑ _i : Fin n, (n : ℝ)⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (by exact_mod_cast hn.ne')]
  have := h Finset.univ (fun _ => (n : ℝ)⁻¹) a b (fun _ _ => by positivity) hw1
    (fun i _ => ha i) (fun i _ => hb i) (by rwa [← Finset.mul_sum])
  rwa [← Finset.mul_sum] at this

end Averaging

/-! ### Theorem 2.10.22: entropy under Hölder–Lipschitz transformations -/

section Entropy

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]

/-- The class `φ ∘ (𝓕₁, …, 𝓕ₖ)` (p. 280): all functions `x ↦ φ(f₁(x), …, fₖ(x))` with
`fᵢ ∈ 𝓕ᵢ`, for a finite index type `ι` in place of `{1, …, k}`. -/
def compClass (φ : (ι → ℝ) → ℝ) (𝓕 : ι → Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  (fun f : ι → 𝒳 → ℝ => fun x => φ fun i => f i x) '' Set.pi univ 𝓕

/-- The `L₂(Q)` transfer in the proof of Theorem 2.10.22 (p. 290): under the pointwise condition
`|φ∘f − φ∘g|² ≤ ∑ᵢ Lᵢ |fᵢ − gᵢ|^{pᵢ}`, `‖φ∘f − φ∘g‖²_{Q,2} ≤ ∑ᵢ ‖fᵢ − gᵢ‖^{pᵢ}_{Rᵢ,pᵢ}` with
`Rᵢ = Lᵢ · Q`. -/
theorem eLpNorm_comp_sub_rpow_two_le {Q : Measure 𝒳} {φ : (ι → ℝ) → ℝ} {L : ι → 𝒳 → ℝ≥0∞}
    (hL : ∀ i, Measurable (L i)) {p : ι → ℝ} (hp : ∀ i, 0 < p i) {f g : ι → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hcomp : AEStronglyMeasurable
      ((fun x => φ fun i => f i x) - fun x => φ fun i => g i x) Q)
    (hLip : ∀ x, ‖φ (fun i => f i x) - φ (fun i => g i x)‖ₑ ^ (2 : ℝ) ≤
      ∑ i, L i x * ‖f i x - g i x‖ₑ ^ p i) :
    eLpNorm ((fun x => φ fun i => f i x) - fun x => φ fun i => g i x) 2 Q ^ (2 : ℝ) ≤
      ∑ i, eLpNorm (f i - g i) (ENNReal.ofReal (p i)) (Q.withDensity (L i)) ^ p i := by
  have hmeas : ∀ i, Measurable fun x => ‖f i x - g i x‖ₑ ^ p i := fun i =>
    ((hf i).sub (hg i)).eNorm.pow_const _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hcomp]
  rw [← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  calc ∫⁻ x, ‖φ (fun i => f i x) - φ (fun i => g i x)‖ₑ ^ (2 : ℝ) ∂Q
      ≤ ∫⁻ x, ∑ i, L i x * ‖f i x - g i x‖ₑ ^ p i ∂Q := lintegral_mono hLip
    _ = ∑ i, ∫⁻ x, L i x * ‖f i x - g i x‖ₑ ^ p i ∂Q :=
        lintegral_finsetSum' _ fun i _ => ((hL i).mul (hmeas i)).aemeasurable
    _ = ∑ i, eLpNorm (f i - g i) (ENNReal.ofReal (p i)) (Q.withDensity (L i)) ^ p i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hp0 : ENNReal.ofReal (p i) ≠ 0 := by simpa using hp i
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
          ((hf i).sub (hg i)).aestronglyMeasurable, ← ENNReal.rpow_mul,
          ENNReal.toReal_ofReal (hp i).le, one_div, inv_mul_cancel₀ (hp i).ne',
          ENNReal.rpow_one]
        exact (lintegral_withDensity_eq_lintegral_mul _ (hL i) (hmeas i)).symm

/-- **Theorem 2.10.22, entropy bound** (p. 290), general radii. Let `𝓕ᵢ` be classes of
measurable functions and `φ` satisfy the Hölder–Lipschitz condition (2.10.21) in the form
`|φ∘f(x) − φ∘g(x)|² ≤ ∑ᵢ Lᵢ(x) |fᵢ(x) − gᵢ(x)|^{pᵢ}` on `𝓕₁ × ⋯ × 𝓕ₖ` (book: `Lᵢ = L²_{α,i}`,
`pᵢ = 2αᵢ`). If `∑ᵢ εᵢ^{pᵢ} ≤ ρ²`, then
`D(2ρ, φ(𝓕), L₂(Q)) ≤ ∏ᵢ D(εᵢ, 𝓕ᵢ, L_{pᵢ}(Rᵢ))` with `Rᵢ = Lᵢ · Q`. -/
theorem lpPackingNumber_compClass_le (Q : Measure 𝒳) {𝓕 : ι → Set (𝒳 → ℝ)}
    (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) {φ : (ι → ℝ) → ℝ} {L : ι → 𝒳 → ℝ≥0∞}
    (hL : ∀ i, Measurable (L i)) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hLip : ∀ f g : ι → 𝒳 → ℝ, (∀ i, f i ∈ 𝓕 i) → (∀ i, g i ∈ 𝓕 i) → ∀ x,
      ‖φ (fun i => f i x) - φ (fun i => g i x)‖ₑ ^ (2 : ℝ) ≤
        ∑ i, L i x * ‖f i x - g i x‖ₑ ^ p i)
    (hm : ∀ h ∈ compClass φ 𝓕, AEStronglyMeasurable h Q)
    (ε : ι → ℝ≥0∞) {ρ : ℝ≥0∞} (hρ : ∑ i, ε i ^ p i ≤ ρ ^ (2 : ℝ)) :
    lpPackingNumber 2 Q (2 * ρ) (compClass φ 𝓕) ≤
      ∏ i, lpPackingNumber (ENNReal.ofReal (p i)) (Q.withDensity (L i)) (ε i) (𝓕 i) := by
  classical
  set D : ι → ℕ∞ := fun i =>
    lpPackingNumber (ENNReal.ofReal (p i)) (Q.withDensity (L i)) (ε i) (𝓕 i) with hD
  -- the case of an empty factor class
  by_cases hempty : ∃ j, 𝓕 j = ∅
  · obtain ⟨j, hj⟩ := hempty
    have : compClass φ 𝓕 = ∅ := by
      rw [compClass, Set.image_eq_empty]
      exact Set.pi_eq_empty (mem_univ j) hj
    rw [this]
    refine (lpPackingNumber_le_of_forall_finset (M := 0) fun S hS _ => ?_).trans zero_le
    have : S = ∅ := by
      ext f; simp only [Finset.notMem_empty, iff_false]; exact fun hf => hS hf
    simp [this]
  push Not at hempty
  by_cases htop : ∃ j, D j = ⊤
  · -- an infinite factor: all factors are at least `1`, so the product is `⊤`
    obtain ⟨j, hj⟩ := htop
    have hone : ∀ i, 1 ≤ D i := by
      intro i
      obtain ⟨f, hf⟩ := hempty i
      refine le_iSup₂_of_le {f} (singleton_subset_iff.2 hf)
        (le_iSup_of_le (pairwise_singleton _ _) ?_)
      simp
    have : ∏ i, D i = ⊤ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hj]
      exact top_le_iff.1 (le_mul_of_one_le_right' (Finset.one_le_prod fun i _ => hone i))
    rw [this]
    exact le_top
  push Not at htop
  -- nets for each factor
  have hnet := fun i => exists_finset_net_of_lpPackingNumber_le
    (le_of_eq (ENat.natCast_toNat (htop i)).symm)
  choose S hS hScard hSnet using hnet
  set T : Finset (𝒳 → ℝ) :=
    (Fintype.piFinset S).image fun g : ι → 𝒳 → ℝ => fun x => φ fun i => g i x with hTdef
  have hTnet : ∀ h ∈ compClass φ 𝓕, ∃ c ∈ T, eLpNorm (h - c) 2 Q ≤ ρ := by
    rintro h ⟨f, hf, rfl⟩
    have hf' : ∀ i, f i ∈ 𝓕 i := fun i => hf i (mem_univ i)
    choose g hgS hg using fun i => hSnet i (f i) (hf' i)
    have hg' : ∀ i, g i ∈ 𝓕 i := fun i => hS i (hgS i)
    refine ⟨fun x => φ fun i => g i x,
      Finset.mem_image.2 ⟨g, Fintype.mem_piFinset.2 hgS, rfl⟩, ?_⟩
    have hmf := hm _ ⟨f, fun i _ => hf' i, rfl⟩
    have hmg := hm _ ⟨g, fun i _ => hg' i, rfl⟩
    have hsq := eLpNorm_comp_sub_rpow_two_le hL hp (fun i => h𝓕 i _ (hf' i))
      (fun i => h𝓕 i _ (hg' i)) (hmf.sub hmg) (hLip f g hf' hg')
    have : eLpNorm ((fun x => φ fun i => f i x) - fun x => φ fun i => g i x) 2 Q ^ (2 : ℝ) ≤
        ρ ^ (2 : ℝ) :=
      hsq.trans ((Finset.sum_le_sum fun i _ =>
        ENNReal.rpow_le_rpow (hg i) (hp i).le).trans hρ)
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 this
  refine (lpPackingNumber_two_mul_le_card one_le_two (N := T) hTnet).trans ?_
  calc (T.card : ℕ∞) ≤ (Fintype.piFinset S).card := by exact_mod_cast Finset.card_image_le
    _ = ∏ i, ((S i).card : ℕ∞) := by rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ i, D i := Finset.prod_le_prod fun i _ => by
        rw [← ENat.natCast_toNat (htop i)]; exact_mod_cast hScard i

/-- **Theorem 2.10.22, entropy bound** (p. 290), the book's normalization by envelopes. With
measurable envelopes `Fᵢ` (`|f| ≤ Fᵢ` is not needed for the inequality) and
`‖L·F^α‖²_{Q,2} = ∫ ∑ᵢ Lᵢ Fᵢ^{pᵢ} dQ`, for every `ε`,
`D(2ε‖L·F^α‖_{Q,2}, φ(𝓕), L₂(Q)) ≤ ∏ᵢ D(ε^{2/pᵢ}‖Fᵢ‖_{Rᵢ,pᵢ}, 𝓕ᵢ, L_{pᵢ}(Rᵢ))`.
With `pᵢ = 2αᵢ` and `Lᵢ = L²_{α,i}` this is the display in the book's proof, in packing numbers
and with unnormalized `Rᵢ` (Problem 2.10.5). -/
theorem lpPackingNumber_compClass_le_envelope (Q : Measure 𝒳) {𝓕 : ι → Set (𝒳 → ℝ)}
    (h𝓕 : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) {φ : (ι → ℝ) → ℝ} {L : ι → 𝒳 → ℝ≥0∞}
    (hL : ∀ i, Measurable (L i)) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hLip : ∀ f g : ι → 𝒳 → ℝ, (∀ i, f i ∈ 𝓕 i) → (∀ i, g i ∈ 𝓕 i) → ∀ x,
      ‖φ (fun i => f i x) - φ (fun i => g i x)‖ₑ ^ (2 : ℝ) ≤
        ∑ i, L i x * ‖f i x - g i x‖ₑ ^ p i)
    (hm : ∀ h ∈ compClass φ 𝓕, AEStronglyMeasurable h Q)
    {F : ι → 𝒳 → ℝ} (hF : ∀ i, Measurable (F i)) (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q
        (2 * (ε * (∫⁻ x, ∑ i, L i x * ‖F i x‖ₑ ^ p i ∂Q) ^ (1 / 2 : ℝ))) (compClass φ 𝓕) ≤
      ∏ i, lpPackingNumber (ENNReal.ofReal (p i)) (Q.withDensity (L i))
        (ε ^ (2 / p i) * eLpNorm (F i) (ENNReal.ofReal (p i)) (Q.withDensity (L i))) (𝓕 i) := by
  refine lpPackingNumber_compClass_le Q h𝓕 hL hp hLip hm _ ?_
  have hmeas : ∀ i, Measurable fun x => ‖F i x‖ₑ ^ p i := fun i => (hF i).eNorm.pow_const _
  have hterm : ∀ i, (ε ^ (2 / p i) * eLpNorm (F i) (ENNReal.ofReal (p i))
      (Q.withDensity (L i))) ^ p i = ε ^ (2 : ℝ) * ∫⁻ x, L i x * ‖F i x‖ₑ ^ p i ∂Q := by
    intro i
    have hp0 : ENNReal.ofReal (p i) ≠ 0 := by simpa using hp i
    rw [ENNReal.mul_rpow_of_nonneg _ _ (hp i).le, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ (hp i).ne',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        (hF i).aestronglyMeasurable, ← ENNReal.rpow_mul, ENNReal.toReal_ofReal (hp i).le,
      one_div, inv_mul_cancel₀ (hp i).ne', ENNReal.rpow_one,
      lintegral_withDensity_eq_lintegral_mul _ (hL i) (hmeas i)]
    rfl
  have hsum : ∫⁻ x, ∑ i, L i x * ‖F i x‖ₑ ^ p i ∂Q =
      ∑ i, ∫⁻ x, L i x * ‖F i x‖ₑ ^ p i ∂Q :=
    lintegral_finsetSum' _ fun i _ => ((hL i).mul (hmeas i)).aemeasurable
  simp_rw [hterm]
  rw [← Finset.mul_sum, hsum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul]
  norm_num

/-- `‖x‖ₑ²` as `ofReal (x²)`. -/
theorem enorm_rpow_two_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) zero_le_two,
    Real.rpow_two, sq_abs]

/-- **Example 2.10.25** (p. 291), the condition (2.10.21) for products: if `|a'| ≤ F` and
`|b| ≤ G`, then `|ab − a'b'|² ≤ 2G²|a − a'|² + 2F²|b − b'|²`, i.e. (2.10.21) for `φ(u, v) = uv`
with `Lᵢ = (2G², 2F²)` and `pᵢ = (2, 2)` (the book's `L_α = (G, F)` omits the factor `2`). -/
theorem enorm_mul_sub_mul_rpow_two_le {a a' b b' F G : ℝ} (ha' : |a'| ≤ F) (hb : |b| ≤ G) :
    ‖a * b - a' * b'‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * G ^ 2) * ‖a - a'‖ₑ ^ (2 : ℝ) +
        ENNReal.ofReal (2 * F ^ 2) * ‖b - b'‖ₑ ^ (2 : ℝ) := by
  simp only [enorm_rpow_two_eq_ofReal_sq]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (a - a') ^ 2 * b ^ 2 ≤ (a - a') ^ 2 * G ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) hb 2
  have h2 : a' ^ 2 * (b - b') ^ 2 ≤ F ^ 2 * (b - b') ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs a']
    exact pow_le_pow_left₀ (abs_nonneg a') ha' 2
  have hsplit : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [hsplit]
  nlinarith [sq_nonneg ((a - a') * b - a' * (b - b'))]

end Entropy

/-! ### Lemma 2.10.18: maxima of variables concentrated around centres -/

section FiniteMax

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A sub-Gaussian tail around a centre gives `‖Y − m‖_{ψ₂} ≤ √6 σ` (Lemma 2.2.1, as used in the
proof of Lemma 2.10.18, p. 287). -/
theorem orliczNorm_sub_const_le_of_subGaussianTail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : AEMeasurable Y μ) {m : ℝ} {σ : ℝ≥0∞}
    (h : ∀ x : ℝ, 0 < x → μ {ω | x < |Y ω - m|} ≤ subGaussianTail σ x) :
    orliczNorm (psiExp 2) (fun ω => Y ω - m) μ ≤ (NNReal.sqrt 6 : ℝ≥0∞) * σ := by
  have hm : AEMeasurable (fun ω => Y ω - m) μ := hY.sub_const m
  by_cases h0 : σ = 0
  · rw [h0, mul_zero]
    refine ENNReal_le_of_forall_coe_gt fun r hr => ?_
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (ENNReal.coe_pos.1 hr)
    have hb := orliczNorm_psiExp_le_of_tail (μ := μ) (p := 2) (K := 0) (C := 1 / (r : ℝ) ^ 2)
      one_le_two le_rfl (by positivity) hm fun x hx => (h x hx).trans (by
        simp [subGaussianTail, h0])
    refine hb.trans (le_of_eq ?_)
    rw [add_zero, one_div_one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr0.le,
      ENNReal.ofReal_coe_nnreal]
  by_cases htop : σ = ⊤
  · rw [htop, ENNReal.mul_top (by simp)]
    exact le_top
  set d : ℝ := σ.toReal with hd
  have hd0 : 0 < d := ENNReal.toReal_pos h0 htop
  have hb := orliczNorm_psiExp_le_of_tail (μ := μ) (p := 2) (K := 2) (C := 1 / (2 * d ^ 2))
    one_le_two zero_le_two (by positivity) hm fun x hx => by
      refine (h x hx).trans (le_of_eq ?_)
      simp only [subGaussianTail, h0, ↓reduceIte]
      rw [Real.rpow_two, ← hd]
      congr 2
      field_simp
  refine hb.trans (le_of_eq ?_)
  have h6 : (1 + 2) / (1 / (2 * d ^ 2)) = 6 * d ^ 2 := by field_simp; ring
  rw [h6, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hd0.le,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), hd, ENNReal.ofReal_toReal htop]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp

/-- Finite suprema of almost everywhere measurable `[0, ∞]`-valued functions. -/
theorem aemeasurable_finset_sup_of_mem {μ : Measure Ω} {ι : Type*}
    (I : Finset ι) {Z : ι → Ω → ℝ≥0∞} (hZ : ∀ i ∈ I, AEMeasurable (Z i) μ) :
    AEMeasurable (fun ω => I.sup fun i => Z i ω) μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (hZ a (Finset.mem_insert_self a s)).sup
      (ih fun i hi => hZ i (Finset.mem_insert_of_mem hi))

/-- **Lemma 2.10.18, general form** (p. 287). There are universal constants `C₁, C₂` such that
for any real random variables `Y₁, …, Yₘ` and centres `Mᵢ` with sub-Gaussian concentration
`P(|Yᵢ − Mᵢ| > x) ≤ 2 e^{−x²/(2σᵢ²)}` (the form of (2.10.19) given by Borell's inequality A.2.1,
which here is a hypothesis),
`E maxᵢ Yᵢ⁺ ≤ maxᵢ E Yᵢ⁺ + (C₁ + C₂ √(log(1 + m))) maxᵢ σᵢ`.
The book's `Yᵢ = ‖Zᵢ‖_{Tᵢ}` for separable Gaussian processes, `Mᵢ` a median and
`σᵢ = ‖σ(Z_{i,t})‖_{Tᵢ}`; the coefficient of `max E Yᵢ` is `1`. No independence or Gaussian
structure is used. -/
theorem exists_lintegral_sup_le_of_tail :
    ∃ C₁ C₂ : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {ι : Type*} (I : Finset ι) (Y : ι → Ω → ℝ) (M : ι → ℝ) (σ : ι → ℝ≥0∞),
      (∀ i ∈ I, AEMeasurable (Y i) μ) →
      (∀ i ∈ I, ∀ x : ℝ, 0 < x → μ {ω | x < |Y i ω - M i|} ≤ subGaussianTail (σ i) x) →
      ∫⁻ ω, I.sup (fun i => ENNReal.ofReal (Y i ω)) ∂μ ≤
        I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (Y i ω) ∂μ) +
          (C₁ + C₂ * ENNReal.ofReal (Real.sqrt (Real.log (1 + I.card)))) * I.sup σ := by
  obtain ⟨κ, hκ⟩ := (isYoung_psiExp one_le_two).exists_lintegral_le
  obtain ⟨K, hK⟩ := (isYoung_psiExp one_le_two).exists_finiteMaxBound
    (growthCondition_psiExp one_le_two)
  refine ⟨κ * NNReal.sqrt 6, κ * K * NNReal.sqrt 6, fun {Ω} _ μ _ {ι} I Y M σ hY htail => ?_⟩
  set s6 : ℝ≥0∞ := (NNReal.sqrt 6 : ℝ≥0∞) with hs6
  set Z : ι → Ω → ℝ≥0∞ := fun i ω => ‖Y i ω - M i‖ₑ with hZdef
  have hZm : ∀ i ∈ I, AEMeasurable (Z i) μ := fun i hi => ((hY i hi).sub_const _).eNorm
  have hZψ : ∀ i ∈ I, orliczNormENN (psiExp 2) (Z i) μ ≤ s6 * σ i := fun i hi =>
    orliczNorm_sub_const_le_of_subGaussianTail (hY i hi) (htail i hi)
  have hEZ : ∀ i ∈ I, ∫⁻ ω, Z i ω ∂μ ≤ κ * (s6 * σ i) := fun i hi =>
    (hκ μ (Z i) (hZm i hi)).trans (mul_le_mul_of_nonneg_left (hZψ i hi) zero_le)
  -- the centres
  have hM : ∀ i ∈ I, ENNReal.ofReal (M i) ≤
      ∫⁻ ω, ENNReal.ofReal (Y i ω) ∂μ + κ * (s6 * σ i) := by
    intro i hi
    have hpt : ∀ ω, ENNReal.ofReal (M i) ≤ ENNReal.ofReal (Y i ω) + Z i ω := by
      intro ω
      simp only [hZdef]
      rw [Real.eNorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      have := neg_abs_le (Y i ω - M i)
      linarith
    calc ENNReal.ofReal (M i) = ∫⁻ _, ENNReal.ofReal (M i) ∂μ := by simp
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Y i ω) + Z i ω ∂μ := lintegral_mono hpt
      _ = ∫⁻ ω, ENNReal.ofReal (Y i ω) ∂μ + ∫⁻ ω, Z i ω ∂μ :=
          lintegral_add_left' (hY i hi).ennreal_ofReal _
      _ ≤ _ := add_le_add le_rfl (hEZ i hi)
  -- the pointwise split
  have hsplit : ∀ ω, (I.sup fun i => ENNReal.ofReal (Y i ω)) ≤
      (I.sup fun i => ENNReal.ofReal (M i)) + I.sup fun i => Z i ω := by
    intro ω
    refine Finset.sup_le fun i hi => ?_
    have hpt : ENNReal.ofReal (Y i ω) ≤ ENNReal.ofReal (M i) + Z i ω := by
      simp only [hZdef]
      rw [Real.eNorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      have := le_abs_self (Y i ω - M i)
      linarith
    exact hpt.trans (add_le_add (Finset.le_sup (f := fun i => ENNReal.ofReal (M i)) hi)
      (Finset.le_sup (f := fun i => Z i ω) hi))
  -- the maximum of the deviations
  have hYinv : youngInv (psiExp 2) (I.card : ℝ≥0∞) =
      ENNReal.ofReal (Real.sqrt (Real.log (1 + I.card))) := by
    rw [youngInv_psiExp one_le_two (ENNReal.natCast_ne_top _), Real.sqrt_eq_rpow]
    simp
  have hsupZ : ∫⁻ ω, (I.sup fun i => Z i ω) ∂μ ≤
      κ * (K * ENNReal.ofReal (Real.sqrt (Real.log (1 + I.card))) * (s6 * I.sup σ)) := by
    refine (hκ μ _ (aemeasurable_finset_sup_of_mem I hZm)).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le)
    refine ((hK μ).le_indexed I Z hZm).trans ?_
    rw [hYinv]
    refine mul_le_mul_of_nonneg_left (Finset.sup_le fun i hi => (hZψ i hi).trans ?_) zero_le
    exact mul_le_mul_of_nonneg_left (Finset.le_sup (f := σ) hi) zero_le
  have hsupM : (I.sup fun i => ENNReal.ofReal (M i)) ≤
      I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (Y i ω) ∂μ) + κ * (s6 * I.sup σ) := by
    refine Finset.sup_le fun i hi => (hM i hi).trans (add_le_add ?_ ?_)
    · exact Finset.le_sup (f := fun i => ∫⁻ ω, ENNReal.ofReal (Y i ω) ∂μ) hi
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.le_sup (f := σ) hi) zero_le) zero_le
  calc ∫⁻ ω, I.sup (fun i => ENNReal.ofReal (Y i ω)) ∂μ
      ≤ ∫⁻ ω, (I.sup fun i => ENNReal.ofReal (M i)) + I.sup (fun i => Z i ω) ∂μ :=
        lintegral_mono hsplit
    _ = (I.sup fun i => ENNReal.ofReal (M i)) + ∫⁻ ω, I.sup (fun i => Z i ω) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ (I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (Y i ω) ∂μ) + κ * (s6 * I.sup σ)) +
          κ * (K * ENNReal.ofReal (Real.sqrt (Real.log (1 + I.card))) * (s6 * I.sup σ)) :=
        add_le_add hsupM hsupZ
    _ = _ := by
        push_cast
        ring

/-- **Lemma 2.10.18** (p. 287), the book's form: there is a universal constant `K` such that,
under the hypotheses of `exists_lintegral_sup_le_of_tail`,
`E maxᵢ Yᵢ⁺ ≤ K (maxᵢ E Yᵢ⁺ + √(log m) maxᵢ σᵢ)`. For `m = 1` the right side is `K E Y₁⁺`
(the book assumes `m ≥ 2` without loss of generality). -/
theorem exists_lintegral_sup_le_of_tail' :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {ι : Type*} (I : Finset ι) (Y : ι → Ω → ℝ) (M : ι → ℝ) (σ : ι → ℝ≥0∞),
      (∀ i ∈ I, AEMeasurable (Y i) μ) →
      (∀ i ∈ I, ∀ x : ℝ, 0 < x → μ {ω | x < |Y i ω - M i|} ≤ subGaussianTail (σ i) x) →
      ∫⁻ ω, I.sup (fun i => ENNReal.ofReal (Y i ω)) ∂μ ≤
        K * (I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (Y i ω) ∂μ) +
          ENNReal.ofReal (Real.sqrt (Real.log I.card)) * I.sup σ) := by
  obtain ⟨C₁, C₂, h⟩ := exists_lintegral_sup_le_of_tail
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := (C₁ : ℝ) / Real.sqrt (Real.log 2) + C₂ * Real.sqrt 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨1 + c.toNNReal, fun {Ω} _ μ _ {ι} I Y M σ hY htail => ?_⟩
  set E := I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (Y i ω) ∂μ) with hE
  have hK1 : (1 : ℝ≥0∞) ≤ ((1 + c.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (le_self_add : (1 : ℝ≥0) ≤ 1 + c.toNNReal)
  rcases le_or_gt I.card 1 with hcard | hcard
  · -- at most one variable
    have hle : ∫⁻ ω, I.sup (fun i => ENNReal.ofReal (Y i ω)) ∂μ ≤ E := by
      rcases I.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · simp
      · have hI : I = {j} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => ?_⟩
          exact Finset.card_le_one.1 hcard i hi j hj
        subst hI
        simp [hE]
    calc _ ≤ E := hle
      _ ≤ E + ENNReal.ofReal (Real.sqrt (Real.log I.card)) * I.sup σ := le_self_add
      _ ≤ _ := le_mul_of_one_le_left' hK1
  · -- at least two variables
    have hm : (2 : ℝ) ≤ I.card := by exact_mod_cast hcard
    set a : ℝ := Real.sqrt (Real.log I.card) with ha
    have hla : Real.log 2 ≤ Real.log I.card := Real.log_le_log two_pos hm
    have ha0 : Real.sqrt (Real.log 2) ≤ a := Real.sqrt_le_sqrt hla
    have hs2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hl2
    have hb : Real.sqrt (Real.log (1 + I.card)) ≤ Real.sqrt 2 * a := by
      rw [ha, ← Real.sqrt_mul zero_le_two]
      refine Real.sqrt_le_sqrt ?_
      rw [← Real.log_rpow (by linarith), Real.rpow_two]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hcoef : (C₁ : ℝ≥0∞) + C₂ * ENNReal.ofReal (Real.sqrt (Real.log (1 + I.card))) ≤
        c.toNNReal * ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_coe_nnreal (p := C₁), ← ENNReal.ofReal_coe_nnreal (p := C₂),
        ← ENNReal.ofReal_mul C₂.coe_nonneg, ← ENNReal.ofReal_add C₁.coe_nonneg
          (by positivity), ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hc0,
        ← ENNReal.ofReal_mul hc0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (C₁ : ℝ) ≤ (C₁ : ℝ) / Real.sqrt (Real.log 2) * a := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hs2]
        exact mul_le_mul_of_nonneg_left ha0 C₁.coe_nonneg
      have h2 : (C₂ : ℝ) * Real.sqrt (Real.log (1 + I.card)) ≤ C₂ * Real.sqrt 2 * a := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb C₂.coe_nonneg
      rw [hc]
      nlinarith
    calc _ ≤ E + (C₁ + C₂ * ENNReal.ofReal (Real.sqrt (Real.log (1 + I.card)))) * I.sup σ :=
          h μ I Y M σ hY htail
      _ ≤ E + c.toNNReal * ENNReal.ofReal a * I.sup σ := by gcongr
      _ ≤ (1 + c.toNNReal : ℝ≥0) * (E + ENNReal.ofReal a * I.sup σ) := by
          push_cast
          rw [add_mul, one_mul, mul_add, mul_assoc]
          gcongr
          · exact le_self_add
          · exact le_add_self

end FiniteMax

/-! ### Theorems 2.10.1–2.10.2: subclasses and closures -/

section Classes

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 2.10.1 (i)** (p. 281): a subclass of a Glivenko–Cantelli class is
Glivenko–Cantelli. -/
theorem IsGlivenkoCantelli.mono {𝓕 𝓖 : Set (𝒳 → ℝ)} (h : IsGlivenkoCantelli P 𝓕)
    (h𝓖 : 𝓖 ⊆ 𝓕) : IsGlivenkoCantelli P 𝓖 := by
  obtain ⟨h1, Δ, hm, hle, hae⟩ := h
  refine ⟨fun f hf => h1 f (h𝓖 hf), Δ, hm,
    fun n ω => (iSup₂_le fun f hf => ?_).trans (hle n ω), hae⟩
  exact le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓕) => ENNReal.ofReal |empDev P canonSample n f ω|)
    f (h𝓖 hf) le_rfl

/-- An `r`-net of `𝓕` (centres anywhere) gives a `2r`-net of a subclass `𝓖` with centres in
`𝓖`, for `p ≥ 1`. -/
theorem exists_finset_net_subset_of_net {p : ℝ≥0∞} (hp : 1 ≤ p) {Q : Measure 𝒳}
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) {r : ℝ≥0∞} (S : Finset (𝒳 → ℝ))
    (hS : ∀ f ∈ 𝓕, ∃ s ∈ S, eLpNorm (f - s) p Q < r) :
    ∃ T : Finset (𝒳 → ℝ), (T : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ t ∈ T, eLpNorm (f - t) p Q < r + r := by
  classical
  let q : (𝒳 → ℝ) → Prop := fun s => ∃ g ∈ 𝓖, eLpNorm (g - s) p Q < r
  let c : (𝒳 → ℝ) → (𝒳 → ℝ) := fun s => if h : q s then h.choose else s
  have hc : ∀ s, q s → c s ∈ 𝓖 ∧ eLpNorm (c s - s) p Q < r := fun s hs => by
    simp only [c, hs, ↓reduceDIte]
    exact hs.choose_spec
  refine ⟨(S.filter q).image c, ?_, fun f hf => ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    exact (hc s (Finset.mem_filter.1 hs).2).1
  obtain ⟨s, hsS, hfs⟩ := hS f (h𝓖 hf)
  have hqs : q s := ⟨f, hf, hfs⟩
  refine ⟨c s, Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hsS, hqs⟩, rfl⟩, ?_⟩
  have he : f - c s = (f - s) - (c s - s) := by abel
  rw [he]
  exact (eLpNorm_sub_le hp).trans_lt (ENNReal.add_lt_add hfs (hc s hqs).2)

theorem ofReal_half_add_half {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Theorem 2.10.1 (ii)** (p. 281) for the `L₂(P)` form `IsDonskerL2`: a subclass of an
`IsDonskerL2` class is `IsDonskerL2`. As in the book, the modulus of continuity does not
increase; total boundedness passes to subclasses through `exists_finset_net_subset_of_net`.
For the book's `IsDonsker`, restriction `ℓ^∞(𝓕) → ℓ^∞(𝓖)` is continuous, so the statement
holds directly; see `IsDonsker.mono` in `EmpiricalProcess.Donsker.Unions`. -/
theorem IsDonskerL2.mono {𝓕 𝓖 : Set (𝒳 → ℝ)} (h : IsDonskerL2 P 𝓕) (h𝓖 : 𝓖 ⊆ 𝓕) :
    IsDonskerL2 P 𝓖 := by
  obtain ⟨h2, hnet, haec⟩ := h
  refine ⟨fun f hf => h2 f (h𝓖 hf), fun ε hε => ?_, fun x hx η hη => ?_⟩
  · obtain ⟨S, -, hS⟩ := hnet (ε / 2) (half_pos hε)
    obtain ⟨T, hT, hTnet⟩ := exists_finset_net_subset_of_net one_le_two h𝓖 S hS
    refine ⟨T, hT, fun f hf => ?_⟩
    obtain ⟨t, ht, hft⟩ := hTnet f hf
    exact ⟨t, ht, hft.trans_le (ofReal_half_add_half hε).le⟩
  · obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
    rintro ω ⟨f, hf, g, hg, hfg⟩
    exact ⟨f, h𝓖 hf, g, h𝓖 hg, hfg⟩

/-- The closure `𝓕̄_r` of p. 280: all `f` that are limits of a sequence `fₘ ∈ 𝓕` both pointwise
(at every argument) and in `L_r(P)`. -/
def lpPointwiseClosure (r : ℝ≥0∞) (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  {f | ∃ u : ℕ → 𝒳 → ℝ, (∀ m, u m ∈ 𝓕) ∧ (∀ z, Tendsto (fun m => u m z) atTop (𝓝 (f z))) ∧
    Tendsto (fun m => eLpNorm (u m - f) r P) atTop (𝓝 0)}

omit [IsProbabilityMeasure P] in
theorem subset_lpPointwiseClosure (r : ℝ≥0∞) (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) :
    𝓕 ⊆ lpPointwiseClosure r P 𝓕 := fun f hf =>
  ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds, by simp⟩

omit [IsProbabilityMeasure P] in
/-- Members of `𝓕̄_r` are in `L_r(P)` when the members of `𝓕` are. -/
theorem memLp_of_mem_lpPointwiseClosure {r : ℝ≥0∞} (hr : 1 ≤ r) {𝓕 : Set (𝒳 → ℝ)}
    (h : ∀ f ∈ 𝓕, MemLp f r P) {f : 𝒳 → ℝ} (hf : f ∈ lpPointwiseClosure r P 𝓕) :
    MemLp f r P := by
  obtain ⟨u, hu, -, hL⟩ := hf
  obtain ⟨m, hm1⟩ := (hL.eventually (gt_mem_nhds zero_lt_one)).exists
  refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr).ne').2 ?_
  have he : f = u m - (u m - f) := by abel
  rw [he]
  exact (eLpNorm_sub_le hr).trans_lt
    (ENNReal.add_lt_top.2 ⟨(h _ (hu m)).eLpNorm_lt_top, hm1.trans ENNReal.one_lt_top⟩)

omit [IsProbabilityMeasure P] in
/-- An `ε`-net of `𝓕` (centres anywhere) is a `2ε`-net of `𝓕̄_r`. -/
theorem net_lpPointwiseClosure {r : ℝ≥0∞} (hr : 1 ≤ r) {𝓕 : Set (𝒳 → ℝ)} {ε : ℝ≥0∞}
    {S : Finset (𝒳 → ℝ)} (hS : ∀ f ∈ 𝓕, ∃ s ∈ S, eLpNorm (f - s) r P < ε) :
    ∀ f ∈ lpPointwiseClosure r P 𝓕, ∃ s ∈ S, eLpNorm (f - s) r P < ε + ε := by
  rintro f ⟨u, hu, -, hL⟩
  obtain ⟨s₀, -, h0⟩ := hS (u 0) (hu 0)
  have hε : 0 < ε := lt_of_le_of_lt zero_le h0
  obtain ⟨m, hm⟩ := (hL.eventually (gt_mem_nhds hε)).exists
  obtain ⟨s, hs, hus⟩ := hS (u m) (hu m)
  refine ⟨s, hs, ?_⟩
  have he : f - s = (u m - s) - (u m - f) := by abel
  rw [he]
  exact (eLpNorm_sub_le hr).trans_lt (ENNReal.add_lt_add hus hm)

/-- The key step of Theorem 2.10.2 (ii): a pair in `𝓕̄₂` with `‖f − g‖_{P,2} < δ` and
`|𝔾ₙ(f − g)| > x` at a sample `y` can be replaced by a pair in `𝓕` with the same properties. -/
theorem exists_pair_of_mem_lpPointwiseClosure {𝓕 : Set (𝒳 → ℝ)} (h2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {f g : 𝒳 → ℝ} (hf : f ∈ lpPointwiseClosure 2 P 𝓕) (hg : g ∈ lpPointwiseClosure 2 P 𝓕)
    {δ x : ℝ} (hfgδ : eLpNorm (f - g) 2 P < ENNReal.ofReal δ) {n : ℕ} (y : Fin n → 𝒳)
    (hfgx : x < |empProc P (f - g) y|) :
    ∃ f' ∈ 𝓕, ∃ g' ∈ 𝓕, eLpNorm (f' - g') 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (f' - g') y| := by
  have hfL := memLp_of_mem_lpPointwiseClosure one_le_two h2 hf
  have hgL := memLp_of_mem_lpPointwiseClosure one_le_two h2 hg
  obtain ⟨u, hu, hupt, huL⟩ := hf
  obtain ⟨v, hv, hvpt, hvL⟩ := hg
  have hw : Tendsto (fun m => eLpNorm ((u m - v m) - (f - g)) 2 P) atTop (𝓝 0) := by
    have hb : Tendsto (fun m => eLpNorm (u m - f) 2 P + eLpNorm (v m - g) 2 P) atTop (𝓝 0) := by
      simpa using huL.add hvL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
      fun m => ?_
    have he : (u m - v m) - (f - g) = (u m - f) - (v m - g) := by abel
    rw [he]
    exact eLpNorm_sub_le one_le_two
  -- the `L₂` distance
  have h1 : ∀ᶠ m in atTop, eLpNorm (u m - v m) 2 P < ENNReal.ofReal δ := by
    have ht : Tendsto (fun m => eLpNorm (f - g) 2 P + eLpNorm ((u m - v m) - (f - g)) 2 P)
        atTop (𝓝 (eLpNorm (f - g) 2 P)) := by
      simpa using tendsto_const_nhds.add hw
    filter_upwards [ht.eventually (gt_mem_nhds hfgδ)] with m hm
    refine lt_of_le_of_lt ?_ hm
    calc eLpNorm (u m - v m) 2 P = eLpNorm ((f - g) - ((f - g) - (u m - v m))) 2 P := by
          congr 1; abel
      _ ≤ eLpNorm (f - g) 2 P + eLpNorm ((f - g) - (u m - v m)) 2 P := eLpNorm_sub_le one_le_two
      _ = _ := by rw [eLpNorm_sub_comm (f - g) (u m - v m)]
  -- the empirical process
  have h2' : ∀ᶠ m in atTop, x < |empProc P (u m - v m) y| := by
    have hint : Tendsto (fun m => ∫ z, (u m - v m) z ∂P) atTop (𝓝 (∫ z, (f - g) z ∂P)) :=
      tendsto_integral_of_eLpNorm_two (fun m => (h2 _ (hu m)).sub (h2 _ (hv m)))
        (hfL.sub hgL) hw
    have ht : Tendsto (fun m => empProc P (u m - v m) y) atTop (𝓝 (empProc P (f - g) y)) := by
      simp only [empProc]
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => ?_)
      exact (((hupt (y i)).sub (hvpt (y i))).sub hint)
    exact ((continuous_abs.tendsto _).comp ht).eventually (lt_mem_nhds hfgx)
  obtain ⟨m, hm1, hm2⟩ := (h1.and h2').exists
  exact ⟨u m, hu m, v m, hv m, hm1, hm2⟩

/-- **Theorem 2.10.2 (ii)** (p. 281) for the `L₂(P)` form `IsDonskerL2`: if `𝓕` is
`IsDonskerL2`, so is its closure `𝓕̄₂` under simultaneous pointwise and `L₂(P)` convergence. As
in the book, the modulus of continuity does not increase
(`exists_pair_of_mem_lpPointwiseClosure`); the same `δ` works. The statement for the book's
`IsDonsker` is `IsDonsker.lpPointwiseClosure` in `EmpiricalProcess.Donsker.Characterization`
(under an integrable envelope). -/
theorem IsDonskerL2.lpPointwiseClosure {𝓕 : Set (𝒳 → ℝ)} (h : IsDonskerL2 P 𝓕) :
    IsDonskerL2 P (lpPointwiseClosure 2 P 𝓕) := by
  obtain ⟨h2, hnet, haec⟩ := h
  refine ⟨fun f hf => memLp_of_mem_lpPointwiseClosure one_le_two h2 hf, fun ε hε => ?_,
    fun x hx η hη => ?_⟩
  · obtain ⟨S, hS𝓕, hS⟩ := hnet (ε / 2) (half_pos hε)
    refine ⟨S, hS𝓕.trans (subset_lpPointwiseClosure 2 P 𝓕), fun f hf => ?_⟩
    obtain ⟨s, hs, hfs⟩ := net_lpPointwiseClosure one_le_two hS f hf
    exact ⟨s, hs, hfs.trans_le (ofReal_half_add_half hε).le⟩
  · obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
    rintro ω ⟨f, hf, g, hg, hfgδ, hfgx⟩
    exact exists_pair_of_mem_lpPointwiseClosure h2 hf hg hfgδ _ hfgx

/-- **Theorem 2.10.2 (i)** (p. 281): if `𝓕` is Glivenko–Cantelli, so is `𝓕̄₁`; the supremum
over `𝓕̄₁` equals that over `𝓕` at every sample, so the same majorants work. Members of `𝓕̄₁`
are integrable as `L₁(P)` limits of integrable functions. (Integrability of the members is part
of `IsGlivenkoCantelli`; for measurable members of a class with `‖ℙₙ − P‖_𝓕 → 0` it is
automatic by the converse of the strong law of large numbers.) -/
theorem IsGlivenkoCantelli.lpPointwiseClosure {𝓕 : Set (𝒳 → ℝ)} (h : IsGlivenkoCantelli P 𝓕) :
    IsGlivenkoCantelli P (lpPointwiseClosure 1 P 𝓕) := by
  obtain ⟨h1, Δ, hm, hle, hae⟩ := h
  refine ⟨fun f hf => memLp_one_iff_integrable.1 (memLp_of_mem_lpPointwiseClosure le_rfl
    (fun g hg => memLp_one_iff_integrable.2 (h1 g hg)) hf), Δ, hm,
    fun n ω => (iSup₂_le fun f hf => ?_).trans (hle n ω), hae⟩
  obtain ⟨u, hu, hupt, huL⟩ := hf
  have hfm : AEStronglyMeasurable f P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => (h1 _ (hu m)).aestronglyMeasurable)
      (ae_of_all _ hupt)
  have hint : Tendsto (fun m => ∫ z, u m z ∂P) atTop (𝓝 (∫ z, f z ∂P)) := by
    refine tendsto_integral_of_L1 f hfm (Eventually.of_forall fun m => h1 _ (hu m)) ?_
    have he : ∀ m, eLpNorm (u m - f) 1 P = ∫⁻ z, ‖u m z - f z‖ₑ ∂P := fun m => by
      rw [eLpNorm_one_eq_lintegral_eNorm ((h1 _ (hu m)).aestronglyMeasurable.sub hfm)]
      rfl
    simpa only [he] using huL
  have ht : Tendsto (fun m => ENNReal.ofReal |empDev P canonSample n (u m) ω|) atTop
      (𝓝 (ENNReal.ofReal |empDev P canonSample n f ω|)) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_abs.tendsto _).comp ?_)
    simp only [empDev]
    exact (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => hupt _)).sub hint
  refine le_of_tendsto' ht fun m => ?_
  exact le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓕) => ENNReal.ofReal |empDev P canonSample n f ω|)
    (u m) (hu m) le_rfl

end Classes

end EmpiricalProcess
