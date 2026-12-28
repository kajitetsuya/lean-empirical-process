/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.IndependentProcessesCLT
import EmpiricalProcess.Symmetrization.HoffmannJorgensenApps
import EmpiricalProcess.Maximal.VCLemma
import EmpiricalProcess.Donsker.BracketingArrays

/-!
# Theorem 2.11.1 without the `θₙ → 0` hypothesis (countable index sets)

van der Vaart and Wellner (2023), §2.11.1, Theorem 2.11.1 (random entropy CLT, p. 297; proof
pp. 297–298). The library's `exists_weakConv_of_randomEntropy` proves the theorem for an
arbitrary index set with `θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in outer probability as a
hypothesis. This file carries out the book's derivation of `θₙ → 0` (second half of the proof,
p. 298) from the Lindeberg condition, the `L₂` condition and the entropy condition (2.11.2), for a
**countable** index set `T`, and so obtains Theorem 2.11.1 under the book's hypotheses up to the
deviations listed below.

## Main declarations

* `lintegral_supNorm_sum_le_of_meanZero`: Proposition A.1.5 (p. 598, mean-zero case, `p = 1`) for
  a finite independent family (`padFin`, `iIndepFun_padFin`: padding to the library's
  `ℕ`-indexed form).
* `lintegral_iSup_sum_boolSign_sq_le`: the single-scale net bound for squared Rademacher sums,
  `E_ε sup |∑ εᵢ aᵢ²| ≤ r(2θ + r) + 2h(θ + r)√(2 log(2M²))` (the finite-net step on p. 298).
* `half_le_measure_abs_sum_sub_le` (Chebyshev), `lintegral_indepCenteredSup_closePairSq_le`
  (Hoffmann-Jørgensen), `lintegral_indepSignedSup_closePairSq_le` (conditional bound),
  `measure_indepSignedSup_closePairSq_lt_le` (symmetrized tail).
* `lintegral_closePairSqSup_le`: **the bound for `E θₙ²` at fixed `n`** for processes bounded by
  `h`: `E θₙ² ≤ 26 c₀ + 864 h² + 2³² (r² + h² Λ²)`.
* `exists_eventually_measure_packingNumber_gt_le`: **Problem 2.11.1** (p. 313).
* `tendsto_measure_dist_pathVec_of_randomEntropy`: **`θₙ → 0` in probability** (p. 298).
* `asymptoticallyEquicontinuous_of_randomEntropy_countable`,
  `exists_weakConv_of_randomEntropy_countable`: **Theorem 2.11.1 for countable `T`**, with the
  Lindeberg condition (through a measurable envelope), the `L₂` condition, (2.11.2) in
  probability and convergence of covariances; Gaussian limit with uniformly continuous paths.

## Deviations and conventions (the library's own)

* `T` is countable. This makes all suprema measurable and replaces the book's measurability
  hypotheses of p. 296 (for signed sums of increments and of squared increments), which are
  automatic for countable `T`. For uncountable `T` with a countable path separant (for example,
  continuous paths) `θₙ → 0` is derived in `EmpiricalProcess.Donsker.RandomEntropySeparable`,
  and for arbitrary `T` under the book's measurability hypotheses in
  `EmpiricalProcess.Donsker.RandomEntropyMeasurable`. Here countability enters through the
  library's Hoffmann-Jørgensen inequality, which needs measurable processes with a countable
  index set.
* Truncation is at a fixed level `h` through a measurable envelope `G_{ni} ≥ |Z_{ni}|`
  (`truncProc`), not at `ηₙ ↓ 0` with the measurable cover `‖Z_{ni}‖*_T`; since the fixed-`n`
  bound is explicit, `h` and the net scale `r` are chosen small at the end.
* The proof route for `E θₙ² → 0` differs from the book's. The book applies Proposition A.1.5 to
  the symmetrized sum `∑ εᵢ aᵢ²` and then desymmetrizes with Lemma 2.3.6. Here the mean-zero form
  of Proposition A.1.5 is applied to the centered sum `∑ (aᵢ² − E aᵢ²)` directly, and its quantile
  is bounded by Chebyshev's inequality and the symmetrization in probability, Lemma 2.3.7,
  followed by the conditional net bound.
* `E G_{ni}² < ∞` is assumed for every `n` (hypothesis `hG2`, inherited from
  `exists_weakConv_of_randomEntropy`), whereas the book's Lindeberg condition gives it only for
  large `n`.
* The book's inequality `c ≤ ζ + ζ√c` for `c = E θₙ²` is replaced by `2θu ≤ θ²/L + Lu²`
  (`L = 73728`), which makes the bound linear in `c` with coefficient `1/2`; numerical constants
  (`26`, `864`, `2³²`, `384`) are the library's own.
* Entropy integrals and packing numbers follow the library's convention (`coveringIntegral`,
  `psiExp 2`), as in `exists_weakConv_of_randomEntropy`.
* No non-vacuity example is given for `exists_weakConv_of_randomEntropy_countable`; its
  hypotheses are those of `exists_weakConv_of_randomEntropy` without `θₙ → 0`, with `T`
  countable.

## Not formalized

* `θₙ → 0` for uncountable index sets is not in this file (with a countable path separant it is
  in `EmpiricalProcess.Donsker.RandomEntropySeparable`, under the book's measurability
  hypotheses in `EmpiricalProcess.Donsker.RandomEntropyMeasurable`).
* Example 2.11.4 beyond the truncation bound, Corollary 2.11.12, Lemma 2.11.21, the partition
  form of Theorem 2.11.9. (Lemma 2.11.6 and Examples 2.11.7–2.11.8 are in
  `EmpiricalProcess.Donsker.MeasurelikeProcesses`; Lemma 2.11.17 is in
  `EmpiricalProcess.Donsker.BernsteinTailIndicator`; Theorem 2.11.11 is in
  `EmpiricalProcess.Donsker.GaussianDominatedCLT`.)
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Padding a finite independent family -/

section Pad

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E] {m : ℕ}

/-- The sequence `0, Y₀, …, Y_{m−1}, 0, 0, …` indexed by `ℕ`, so that the library's partial sums
`S_k = X_1 + ⋯ + X_k` (`partialSum`, `X 0` unused) of `X = padFin Y` give `S_m = ∑ᵢ Yᵢ`. -/
def padFin (Y : Fin m → Ω → E) (k : ℕ) : Ω → E :=
  if h : 1 ≤ k ∧ k ≤ m then Y ⟨k - 1, by omega⟩ else fun _ => 0

theorem measurable_padFin {Y : Fin m → Ω → E} (hY : ∀ i, Measurable (Y i)) (k : ℕ) :
    Measurable (padFin Y k) := by
  unfold padFin
  split_ifs
  · exact hY _
  · exact measurable_const

/-- Padding an independent finite family with zeros keeps it independent. -/
theorem iIndepFun_padFin {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Fin m → Ω → E}
    (hY : iIndepFun Y μ) : iIndepFun (padFin Y) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  set e : Fin m ↪ ℕ := ⟨fun i => i.1 + 1, fun a b h => Fin.ext (by simpa using h)⟩ with he
  have he1 : ∀ i, e i = i.1 + 1 := fun _ => rfl
  set U : Finset (Fin m) := Finset.univ.filter fun i => e i ∈ S with hU
  have hin : ∀ k, (1 ≤ k ∧ k ≤ m) ↔ ∃ i : Fin m, e i = k := fun k => by
    constructor
    · intro hk; exact ⟨⟨k - 1, by omega⟩, by rw [he1]; simp only; omega⟩
    · rintro ⟨i, rfl⟩; rw [he1]; omega
  have hpad : ∀ i : Fin m, padFin Y (e i) = Y i := fun i => by
    have hi : 1 ≤ e i ∧ e i ≤ m := by rw [he1]; omega
    simp only [padFin, hi, and_self, dite_true]
    congr 1
  by_cases hbad : ∃ k ∈ S, ¬ (1 ≤ k ∧ k ≤ m) ∧ (0 : E) ∉ sets k
  · obtain ⟨k, hkS, hk, h0⟩ := hbad
    have hpre : padFin Y k ⁻¹' sets k = ∅ := by
      ext ω; simp [padFin, hk, h0]
    have h1 : (⋂ i ∈ S, padFin Y i ⁻¹' sets i) = ∅ :=
      Set.eq_empty_of_subset (Set.biInter_subset_of_mem hkS) hpre
    rw [h1, measure_empty, Finset.prod_eq_zero hkS (by rw [hpre, measure_empty])]
  have hbad' : ∀ k ∈ S, ¬ (1 ≤ k ∧ k ≤ m) → (0 : E) ∈ sets k := fun k hk hk' => by
    by_contra h0; exact hbad ⟨k, hk, hk', h0⟩
  have hgood : ∀ k ∈ S, ¬ (1 ≤ k ∧ k ≤ m) → padFin Y k ⁻¹' sets k = univ := fun k hk hk' => by
    ext ω; simp [padFin, hk', hbad' k hk hk']
  have hSU : ∀ k ∈ S, (1 ≤ k ∧ k ≤ m) → k ∈ U.map e := fun k hk hk' => by
    obtain ⟨i, rfl⟩ := (hin k).1 hk'
    simp [hU, hk]
  have hUS : U.map e ⊆ S := fun k hk => by
    simp only [Finset.mem_map, hU, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    exact hi
  have hinter : (⋂ k ∈ S, padFin Y k ⁻¹' sets k) = ⋂ i ∈ U, Y i ⁻¹' sets (e i) := by
    ext ω
    simp only [mem_iInter]
    constructor
    · intro h i hi
      have := h (e i) (hUS (Finset.mem_map_of_mem e hi))
      rwa [hpad] at this
    · intro h k hk
      by_cases hk' : 1 ≤ k ∧ k ≤ m
      · obtain ⟨i, rfl⟩ := (hin k).1 hk'
        rw [hpad]
        exact h i (by simpa [hU] using hk)
      · rw [hgood k hk hk']; trivial
  have hprod : ∏ k ∈ S, μ (padFin Y k ⁻¹' sets k) = ∏ i ∈ U, μ (Y i ⁻¹' sets (e i)) := by
    rw [← Finset.prod_subset hUS (fun k hk hkU => ?_), Finset.prod_map]
    · exact Finset.prod_congr rfl fun i _ => by rw [hpad]
    · by_cases hk' : 1 ≤ k ∧ k ≤ m
      · exact absurd (hSU k hk hk') hkU
      · rw [hgood k hk hk', measure_univ]
  rw [hinter, hprod]
  exact hY.measure_inter_preimage_eq_mul U fun i _ => hsets _ (hUS (Finset.mem_map_of_mem e
    (by simpa using ‹_›)))

omit [MeasurableSpace Ω] in
theorem partialSum_padFin {E : Type*} [AddCommGroup E] (Y : Fin m → Ω → E) (ω : Ω) :
    partialSum (padFin Y) m ω = ∑ i, Y i ω := by
  rw [partialSum, seqSum, sum_Ioc_zero_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ m := by omega
  simp only [padFin, hi, and_self, dite_true]
  congr 2

omit [MeasurableSpace Ω] in
theorem maxTerm_padFin_le {E : Type*} [AddCommGroup E] {N : E → ℝ≥0∞}
    (Y : Fin m → Ω → E) (ω : Ω) : maxTerm N (padFin Y) m ω ≤ ⨆ i, N (Y i ω) := by
  refine Finset.sup_le fun k hk => ?_
  have hk' : 1 ≤ k ∧ k ≤ m := by simpa using hk
  simp only [padFin, hk', and_self, dite_true]
  exact le_iSup (fun i => N (Y i ω)) _

end Pad

/-! ### Hoffmann-Jørgensen's inequality for a finite independent family -/

section HJFin

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
  {ι : Type*} [Countable ι]

/-- **Hoffmann-Jørgensen's inequality for a finite family of mean-zero independent processes**
(van der Vaart and Wellner (2023), Proposition A.1.5, p. 598, last sentence, `p = 1`, with the
constants of `lintegral_supNorm_le_of_meanZero`): for independent measurable `Yᵢ : Ω → ℝ^ι`,
`i < m`, with a countable index set `ι` and integrable, mean-zero coordinates, if
`48 P(‖∑ᵢ Yᵢ‖_ι > τ) ≤ 1` then `E ‖∑ᵢ Yᵢ‖_ι ≤ 12 (τ + E maxᵢ ‖Yᵢ‖_ι)`. -/
theorem lintegral_supNorm_sum_le_of_meanZero {Y : Fin m → Ω → ι → ℝ}
    (hYm : ∀ i, Measurable (Y i)) (hY : iIndepFun Y μ)
    (hint : ∀ i t, Integrable (fun ω => Y i ω t) μ) (hmean : ∀ i t, ∫ ω, Y i ω t ∂μ = 0)
    {τ : ℝ≥0∞} (hτ : 48 * μ {ω | τ < supNorm (∑ i, Y i ω)} ≤ 1) :
    ∫⁻ ω, supNorm (∑ i, Y i ω) ∂μ ≤ 12 * (τ + ∫⁻ ω, ⨆ i, supNorm (Y i ω) ∂μ) := by
  have hX := iIndepFun_padFin hY
  have hXm := measurable_padFin hYm
  have hint' : ∀ k t, Integrable (fun ω => padFin Y k ω t) μ := fun k t => by
    unfold padFin; split_ifs
    · exact hint _ t
    · exact integrable_const _
  have hmean' : ∀ k t, ∫ ω, padFin Y k ω t ∂μ = 0 := fun k t => by
    unfold padFin; split_ifs
    · exact hmean _ t
    · simp
  have h := lintegral_supNorm_le_of_meanZero hXm hX hint' hmean' m (τ := τ)
    (by simpa only [partialSum_padFin] using hτ)
  simp only [partialSum_padFin] at h
  refine h.trans ?_
  gcongr with ω
  exact maxTerm_padFin_le Y ω

end HJFin

/-! ### The single-scale net bound for squared Rademacher sums -/

section NetBound

variable {m : ℕ}

/-- Rademacher averages as uniform averages over `{±1}^m`. -/
theorem lintegral_rademacherMeasure_eq_inv_mul_sum (f : (Fin m → Bool) → ℝ≥0∞) :
    ∫⁻ e, f e ∂(rademacherMeasure m) = ((2 : ℝ≥0∞) ^ m)⁻¹ * ∑ e, f e := by
  rw [rademacherMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

/-- `|∑ εᵢ (aᵢ² − bᵢ²)| ≤ ‖a − b‖ ‖a + b‖` (Cauchy–Schwarz). -/
theorem abs_sum_boolSign_sq_sub_sq_le (e : Fin m → Bool) (a b : EuclideanSpace ℝ (Fin m)) :
    |∑ i, boolSign (e i) * (a i ^ 2 - b i ^ 2)| ≤ ‖a - b‖ * ‖a + b‖ := by
  have hsgn : ∀ i, |boolSign (e i)| = 1 := fun i => by cases e i <;> simp [boolSign]
  calc |∑ i, boolSign (e i) * (a i ^ 2 - b i ^ 2)|
      ≤ ∑ i, |boolSign (e i) * (a i ^ 2 - b i ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |a i - b i| * |a i + b i| := Finset.sum_congr rfl fun i _ => by
        rw [abs_mul, hsgn, one_mul, ← abs_mul]; congr 1; ring
    _ ≤ √(∑ i, |a i - b i| ^ 2) * √(∑ i, |a i + b i| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖a - b‖ * ‖a + b‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs]

/-- **The single-scale net bound for squared increments** (the finite-net step in the proof of
Theorem 2.11.1, van der Vaart and Wellner (2023), p. 298). Let `v : α → ℝ^m` have coordinates
bounded by `h > 0`, let `s, t : κ → α` index pairs with `‖v(s k) − v(t k)‖ ≤ θ`, and let the
packing number of `range v` at scale `r/2` be at most `M`. Then
`E_ε sup_k |∑ᵢ εᵢ (vᵢ(s k) − vᵢ(t k))²| ≤ r (2θ + r) + 2h (θ + r) √(2 log (2M²))`.
The proof replaces each increment `a = v(s k) − v(t k)` by `b = π(s k) − π(t k)` for a maximal
`r/2`-separated set (`|∑ εᵢ(aᵢ² − bᵢ²)| ≤ ‖a − b‖ ‖a + b‖ ≤ r(2θ + r)`) and bounds the finite
maximum over the at most `M²` vectors `b²` by the sharp finite maximal inequality for Rademacher
sums (`sum_sup_abs_rademacher_le`), with `∑ᵢ bᵢ⁴ ≤ (2h)² ‖b‖²`. The book uses an `ε`-net of the
increments, Hoeffding's inequality and Lemma 2.2.2 with unspecified constants. -/
theorem lintegral_iSup_sum_boolSign_sq_le {α κ : Type*} (v : α → EuclideanSpace ℝ (Fin m))
    (s t : κ → α) {h r θ : ℝ} (hh : 0 < h) (hr : 0 < r) (hv : ∀ a i, |v a i| ≤ h)
    (hθ : ∀ k, ‖v (s k) - v (t k)‖ ≤ θ) {M : ℕ}
    (hM : Metric.packingNumber (r / 2).toNNReal (range v) ≤ M) :
    ∫⁻ e, ⨆ k, ‖∑ i, boolSign (e i) * (v (s k) i - v (t k) i) ^ 2‖ₑ ∂(rademacherMeasure m) ≤
      ENNReal.ofReal (r * (2 * θ + r) +
        2 * h * (θ + r) * √(2 * Real.log (2 * (M : ℝ) ^ 2))) := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · simp
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hθ k₀)
  set ε : ℝ≥0 := (r / 2).toNNReal with hε
  have hfin : Metric.packingNumber ε (range v) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top M) hM
  set C := Metric.maximalSeparatedSet ε (range v) with hCdef
  have hCsub : C ⊆ range v := Metric.maximalSeparatedSet_subset
  have hCcov := Metric.isCover_maximalSeparatedSet hfin
  have hCcard : C.encard ≤ M := (Metric.encard_maximalSeparatedSet hfin).le.trans hM
  have hCfin : C.Finite := Set.finite_of_encard_le_coe hCcard
  have hπ : ∀ a, ∃ c ∈ C, edist (v a) c ≤ ε := fun a => by
    have := (Metric.isCover_iff_subset_iUnion_closedEBall.1 hCcov) (mem_range_self a)
    simp only [mem_iUnion, Metric.mem_closedEBall, exists_prop] at this
    exact this
  choose π hπC hπd using hπ
  have hπd' : ∀ a, ‖v a - π a‖ ≤ r / 2 := fun a => by
    rw [← dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist]
    refine (hπd a).trans ?_
    rw [hε, ENNReal.ofReal, Real.toNNReal_of_nonneg (by positivity)]
  have hπb : ∀ a i, |π a i| ≤ h := fun a i => by
    obtain ⟨a', ha'⟩ := hCsub (hπC a)
    rw [← ha']; exact hv a' i
  set b : κ → EuclideanSpace ℝ (Fin m) := fun k => π (s k) - π (t k) with hb
  set u : κ → Fin m → ℝ := fun k i => b k i ^ 2 with hu
  set C' := hCfin.toFinset
  set img : Finset (Fin m → ℝ) :=
    (C' ×ˢ C').image fun c : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      fun i => (c.1 i - c.2 i) ^ 2 with himg
  have humem : ∀ k, u k ∈ img := fun k => by
    rw [himg, Finset.mem_image]
    exact ⟨(π (s k), π (t k)), Finset.mem_product.2 ⟨hCfin.mem_toFinset.2 (hπC _),
      hCfin.mem_toFinset.2 (hπC _)⟩, by ext i; simp [hu, hb]⟩
  set V : Finset (Fin m → ℝ) := img.filter fun w => w ∈ range u with hV
  have hVne : V.Nonempty := ⟨u k₀, Finset.mem_filter.2 ⟨humem k₀, mem_range_self k₀⟩⟩
  have hC'card : (C'.card : ℝ) ≤ M := by
    have h1 : (C'.card : ℕ∞) ≤ M := by
      rw [← Set.ncard_eq_toFinset_card C hCfin, Set.Finite.cast_ncard_eq hCfin]
      exact hCcard
    exact_mod_cast h1
  have hVcard : (V.card : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : V.card ≤ C'.card * C'.card :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
        (Finset.card_product _ _).le)
    calc (V.card : ℝ) ≤ C'.card * C'.card := by exact_mod_cast this
      _ ≤ (M : ℝ) * M := by gcongr
      _ = (M : ℝ) ^ 2 := by ring
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  set σ := 2 * h * (θ + r) with hσ
  have hσ0 : 0 < σ := by positivity
  have hbnorm : ∀ k, ‖b k‖ ≤ θ + r := fun k => by
    have h1 : ‖b k - (v (s k) - v (t k))‖ ≤ r := by
      calc ‖b k - (v (s k) - v (t k))‖ = ‖(v (t k) - π (t k)) - (v (s k) - π (s k))‖ := by
            congr 1; simp only [hb]; abel
        _ ≤ ‖v (t k) - π (t k)‖ + ‖v (s k) - π (s k)‖ := norm_sub_le _ _
        _ ≤ r / 2 + r / 2 := add_le_add (hπd' _) (hπd' _)
        _ = r := by ring
    calc ‖b k‖ = ‖(v (s k) - v (t k)) + (b k - (v (s k) - v (t k)))‖ := by congr 1; abel
      _ ≤ ‖v (s k) - v (t k)‖ + ‖b k - (v (s k) - v (t k))‖ := norm_add_le _ _
      _ ≤ θ + r := add_le_add (hθ k) h1
  have hVσ : ∀ w ∈ V, ∑ i, w i ^ 2 ≤ σ ^ 2 := fun w hw => by
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.1 hw).2
    have hbi : ∀ i, |b k i| ≤ 2 * h := fun i => by
      simp only [hb, PiLp.sub_apply]
      exact (abs_sub _ _).trans (by linarith [hπb (s k) i, hπb (t k) i])
    calc ∑ i, u k i ^ 2 = ∑ i, b k i ^ 2 * b k i ^ 2 := by simp [hu, sq]
      _ ≤ ∑ i, (2 * h) ^ 2 * b k i ^ 2 := Finset.sum_le_sum fun i _ => by
          have h2 := pow_le_pow_left₀ (abs_nonneg (b k i)) (hbi i) 2
          rw [sq_abs] at h2
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = (2 * h) ^ 2 * ‖b k‖ ^ 2 := by
          rw [← Finset.mul_sum, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
          simp [Real.norm_eq_abs, sq_abs]
      _ ≤ (2 * h) ^ 2 * (θ + r) ^ 2 := by gcongr; exact hbnorm k
      _ = σ ^ 2 := by rw [hσ]; ring
  have hmax := sum_sup_abs_rademacher_le V hVne hσ0 hVσ
  -- the pointwise bound
  obtain ⟨F, hF⟩ : ∃ F : (Fin m → Bool) → ℝ,
      F = fun e => V.sup' hVne fun w => |∑ i, boolSign (e i) * w i| := ⟨_, rfl⟩
  have hFle : ∀ e, ∀ w ∈ V, |∑ i, boolSign (e i) * w i| ≤ F e := fun e w hw => by
    rw [hF]; exact Finset.le_sup' (s := V) (b := w) (fun w => |∑ i, boolSign (e i) * w i|) hw
  have hF0 : ∀ e, 0 ≤ F e := fun e =>
    (abs_nonneg _).trans (hFle e _ (Finset.mem_filter.2 ⟨humem k₀, mem_range_self k₀⟩))
  have hpt : ∀ e, (⨆ k, ‖∑ i, boolSign (e i) * (v (s k) i - v (t k) i) ^ 2‖ₑ) ≤
      ENNReal.ofReal (r * (2 * θ + r)) + ENNReal.ofReal (F e) := fun e => by
    refine iSup_le fun k => ?_
    obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin m), a = v (s k) - v (t k) := ⟨_, rfl⟩
    have hsplit : ∑ i, boolSign (e i) * (v (s k) i - v (t k) i) ^ 2 =
        ∑ i, boolSign (e i) * (a i ^ 2 - b k i ^ 2) + ∑ i, boolSign (e i) * u k i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ha, hu, PiLp.sub_apply]
      ring
    have h1 : |∑ i, boolSign (e i) * (a i ^ 2 - b k i ^ 2)| ≤ r * (2 * θ + r) := by
      refine (abs_sum_boolSign_sq_sub_sq_le e a (b k)).trans ?_
      have hab : ‖a - b k‖ ≤ r := by
        calc ‖a - b k‖ = ‖(v (s k) - π (s k)) - (v (t k) - π (t k))‖ := by
              congr 1; simp only [ha, hb]; abel
          _ ≤ ‖v (s k) - π (s k)‖ + ‖v (t k) - π (t k)‖ := norm_sub_le _ _
          _ ≤ r / 2 + r / 2 := add_le_add (hπd' _) (hπd' _)
          _ = r := by ring
      have hak : ‖a‖ ≤ θ := ha ▸ hθ k
      have hapb : ‖a + b k‖ ≤ 2 * θ + r :=
        (norm_add_le _ _).trans (by linarith [hbnorm k])
      exact mul_le_mul hab hapb (norm_nonneg _) hr.le
    have h2 : |∑ i, boolSign (e i) * u k i| ≤ F e :=
      hFle e _ (Finset.mem_filter.2 ⟨humem k, mem_range_self k⟩)
    rw [hsplit, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (by positivity) (hF0 e)]
    exact ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (add_le_add h1 h2))
  have hlog : √(2 * Real.log (2 * V.card)) ≤ √(2 * Real.log (2 * (M : ℝ) ^ 2)) := by
    gcongr
  calc ∫⁻ e, ⨆ k, ‖∑ i, boolSign (e i) * (v (s k) i - v (t k) i) ^ 2‖ₑ ∂(rademacherMeasure m)
      ≤ ∫⁻ e, ENNReal.ofReal (r * (2 * θ + r)) + ENNReal.ofReal (F e)
          ∂(rademacherMeasure m) := lintegral_mono hpt
    _ = ENNReal.ofReal (r * (2 * θ + r)) + ((2 : ℝ≥0∞) ^ m)⁻¹ * ∑ e, ENNReal.ofReal (F e) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_rademacherMeasure_eq_inv_mul_sum]
    _ = ENNReal.ofReal (r * (2 * θ + r)) +
          ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹ * ∑ e, F e) := by
        have h2m : ((2 : ℝ≥0∞) ^ m)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
        rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => hF0 e, h2m,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (r * (2 * θ + r)) +
          ENNReal.ofReal (σ * √(2 * Real.log (2 * (M : ℝ) ^ 2))) := by
        refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
        rw [hF]
        exact hmax.trans (mul_le_mul_of_nonneg_left hlog hσ0.le)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end NetBound

/-! ### Squared increments over close pairs -/

section SquaredIncrements

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {T : Type*} [PseudoMetricSpace T]

/-- The squared increments `(Zᵢ(s) − Zᵢ(t))²` indexed by the pairs with `ρ(s, t) < δ`; their
sums `∑ᵢ (Zᵢ(s) − Zᵢ(t))² = dₙ²(s, t)` give the random semimetric of §2.11.1 (p. 297). -/
def closePairSq (Z : Fin m → 𝒳 → T → ℝ) (δ : ℝ) :
    Fin m → 𝒳 → {p : T × T // dist p.1 p.2 < δ} → ℝ :=
  fun i y p => (Z i y p.1.1 - Z i y p.1.2) ^ 2

omit [MeasurableSpace 𝒳] in
theorem closePairSq_nonneg (Z : Fin m → 𝒳 → T → ℝ) (δ : ℝ) (i : Fin m) (y : 𝒳) (p) :
    0 ≤ closePairSq Z δ i y p := sq_nonneg _

omit [MeasurableSpace 𝒳] in
theorem closePairSq_le {Z : Fin m → 𝒳 → T → ℝ} {h : ℝ} (hZ : ∀ i y t, |Z i y t| ≤ h)
    (δ : ℝ) (i : Fin m) (y : 𝒳) (p) : closePairSq Z δ i y p ≤ 4 * h ^ 2 := by
  have h1 : |Z i y p.1.1 - Z i y p.1.2| ≤ 2 * h :=
    (abs_sub _ _).trans (by linarith [hZ i y p.1.1, hZ i y p.1.2])
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  unfold closePairSq
  linarith

theorem measurable_closePairSq {Z : Fin m → 𝒳 → T → ℝ} (hZm : ∀ i t, Measurable fun y => Z i y t)
    (δ : ℝ) (i : Fin m) (p) : Measurable fun y => closePairSq Z δ i y p :=
  ((hZm i p.1.1).sub (hZm i p.1.2)).pow_const 2

omit [MeasurableSpace 𝒳] [PseudoMetricSpace T] in
/-- `‖Zₙ(s) − Zₙ(t)‖² = dₙ²(s, t) = ∑ᵢ (Zᵢ(s) − Zᵢ(t))²` for the vectors `pathVec`. -/
theorem norm_pathVec_sub_sq (Z : Fin m → 𝒳 → T → ℝ) (x : Fin m → 𝒳) (s t : T) :
    ‖pathVec Z x s - pathVec Z x t‖ ^ 2 = ∑ i, (Z i (x i) s - Z i (x i) t) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [pathVec, Real.norm_eq_abs, sq_abs]

end SquaredIncrements

/-! ### The expectation bound for `θₙ²` at a fixed `n` -/

section ThetaBound

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {T : Type*} [PseudoMetricSpace T]
  [Countable T]

/-- **Chebyshev's step** of the proof of Theorem 2.11.1 (p. 298) for the squared increments: if
`0 ≤ gᵢ ≤ 4h²` and `∑ᵢ E gᵢ ≤ c₀`, then `P(|∑ᵢ (gᵢ − E gᵢ)| ≤ τ/2) ≥ 1/2` whenever
`τ² ≥ 32 h² c₀`, since `Var ∑ᵢ gᵢ ≤ ∑ᵢ E gᵢ² ≤ 4h² c₀`. -/
theorem half_le_measure_abs_sum_sub_le (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {f : Fin m → 𝒳 → ℝ} (hfm : ∀ i, Measurable (f i))
    {h c₀ τ : ℝ} (hf0 : ∀ i y, 0 ≤ f i y) (hf4 : ∀ i y, f i y ≤ 4 * h ^ 2)
    (hc₀ : ∑ i, ∫ y, f i y ∂P i ≤ c₀) (hτ : 0 < τ) (hτc : 32 * h ^ 2 * c₀ ≤ τ ^ 2) :
    (2 : ℝ≥0∞)⁻¹ ≤ Measure.pi P
      {y | ‖∑ i, (f i (y i) - ∫ z, f i z ∂P i)‖ₑ ≤ ENNReal.ofReal τ / 2} := by
  have hf2 : ∀ i, MemLp (f i) 2 (P i) := fun i =>
    MemLp.of_bound (hfm i).aestronglyMeasurable (4 * h ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 i y)]; exact hf4 i y)
  have hvar : ∀ i, variance (f i) (P i) ≤ 4 * h ^ 2 * ∫ y, f i y ∂P i := fun i => by
    refine (variance_le_expectation_sq (hfm i).aestronglyMeasurable).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ((hf2 i).integrable_sq)
      (((hf2 i).integrable one_le_two).const_mul (4 * h ^ 2)) fun y => ?_
    simp only [Pi.pow_apply]
    nlinarith [hf0 i y, hf4 i y]
  have hcheb := measure_le_abs_sum_sub_integral_le P hf2 (half_pos hτ)
  have hsum : (∑ i, variance (f i) (P i)) / (τ / 2) ^ 2 ≤ 2⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    calc ∑ i, variance (f i) (P i) ≤ ∑ i, 4 * h ^ 2 * ∫ y, f i y ∂P i :=
          Finset.sum_le_sum fun i _ => hvar i
      _ = 4 * h ^ 2 * ∑ i, ∫ y, f i y ∂P i := by rw [Finset.mul_sum]
      _ ≤ 4 * h ^ 2 * c₀ := by gcongr
      _ ≤ 2⁻¹ * (τ / 2) ^ 2 := by nlinarith
  have hbad : Measure.pi P {y | τ / 2 ≤ |∑ i, (f i (y i) - ∫ z, f i z ∂P i)|} ≤ 2⁻¹ :=
    hcheb.trans ((ENNReal.ofReal_le_ofReal hsum).trans (by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]))
  have hmeas : MeasurableSet {y : Fin m → 𝒳 |
      ‖∑ i, (f i (y i) - ∫ z, f i z ∂P i)‖ₑ ≤ ENNReal.ofReal τ / 2} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ =>
      ((hfm i).comp (measurable_pi_apply i)).sub_const _).eNorm measurable_const
  have hτ4 : ENNReal.ofReal τ / 2 = ENNReal.ofReal (τ / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hcompl : {y : Fin m → 𝒳 |
      ‖∑ i, (f i (y i) - ∫ z, f i z ∂P i)‖ₑ ≤ ENNReal.ofReal τ / 2}ᶜ ⊆
      {y | τ / 2 ≤ |∑ i, (f i (y i) - ∫ z, f i z ∂P i)|} := fun y hy => by
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, hτ4, Real.eNorm_eq_ofReal_abs] at hy
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hy).le
  have h1 := prob_compl_eq_one_sub (μ := Measure.pi P) hmeas
  have h2 : Measure.pi P {y : Fin m → 𝒳 |
      ‖∑ i, (f i (y i) - ∫ z, f i z ∂P i)‖ₑ ≤ ENNReal.ofReal τ / 2}ᶜ ≤ 2⁻¹ :=
    (measure_mono hcompl).trans hbad
  rw [h1] at h2
  have h3 := tsub_le_iff_right.1 h2
  calc (2 : ℝ≥0∞)⁻¹ = 1 - 2⁻¹ := by rw [ENNReal.one_sub_inv_two]
    _ ≤ (2⁻¹ + _) - 2⁻¹ := tsub_le_tsub_right h3 _
    _ = _ := ENNReal.add_sub_cancel_left (by simp)

/-- `θ²(x) = sup_{ρ(s,t)<δ} ∑ᵢ (Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t))² = sup_{ρ(s,t)<δ} dₙ²(s, t)`, the square of
the radius `θₙ` in the proof of Theorem 2.11.1 (p. 298), valued in `[0, ∞]`. -/
noncomputable def closePairSqSup (Z : Fin m → 𝒳 → T → ℝ) (δ : ℝ) (x : Fin m → 𝒳) : ℝ≥0∞ :=
  ⨆ p, ‖∑ i, closePairSq Z δ i (x i) p‖ₑ

omit [MeasurableSpace 𝒳] [Countable T] in
theorem closePairSqSup_le {Z : Fin m → 𝒳 → T → ℝ} {h : ℝ} (hZ : ∀ i y t, |Z i y t| ≤ h)
    (δ : ℝ) (x : Fin m → 𝒳) : closePairSqSup Z δ x ≤ ENNReal.ofReal (m * (4 * h ^ 2)) :=
  iSup_le fun p => by
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => closePairSq_nonneg Z δ i (x i) p)]
    calc ∑ i, closePairSq Z δ i (x i) p ≤ ∑ _i : Fin m, 4 * h ^ 2 :=
          Finset.sum_le_sum fun i _ => closePairSq_le hZ δ i _ p
      _ = m * (4 * h ^ 2) := by simp

omit [MeasurableSpace 𝒳] [Countable T] in
theorem ofReal_sum_closePairSq_le_closePairSqSup (Z : Fin m → 𝒳 → T → ℝ) (δ : ℝ)
    (x : Fin m → 𝒳) (p : {p : T × T // dist p.1 p.2 < δ}) :
    ENNReal.ofReal (∑ i, closePairSq Z δ i (x i) p) ≤ closePairSqSup Z δ x := by
  rw [← abs_of_nonneg (Finset.sum_nonneg fun i _ => closePairSq_nonneg Z δ i (x i) p),
    ← Real.eNorm_eq_ofReal_abs]
  exact le_iSup (fun k => ‖∑ i, closePairSq Z δ i (x i) k‖ₑ) p

theorem measurable_closePairSqSup {Z : Fin m → 𝒳 → T → ℝ}
    (hZm : ∀ i t, Measurable fun y => Z i y t) (δ : ℝ) :
    Measurable (closePairSqSup Z δ) :=
  Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
    (measurable_closePairSq hZm δ i p).comp (measurable_pi_apply i)).eNorm

/-- **Hoffmann-Jørgensen's step** of the proof of Theorem 2.11.1 (p. 298), for bounded processes
on a countable index set: with `V = sup_{ρ(s,t)<δ} |∑ᵢ (gᵢ − E gᵢ)|`, `gᵢ = (Wᵢ(s) − Wᵢ(t))²`,
`48 P(V > τ) ≤ 1` implies `E V ≤ 12 (τ + 4h²)` (`|gᵢ − E gᵢ| ≤ 4h²`). -/
theorem lintegral_indepCenteredSup_closePairSq_le (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {W : Fin m → 𝒳 → T → ℝ}
    (hWm : ∀ i t, Measurable fun y => W i y t) {h δ : ℝ} (hW : ∀ i y t, |W i y t| ≤ h)
    {τ : ℝ≥0∞}
    (hτ : 48 * Measure.pi P {x | τ < indepCenteredSup P (closePairSq W δ) x} ≤ 1) :
    ∫⁻ x, indepCenteredSup P (closePairSq W δ) x ∂(Measure.pi P) ≤
      12 * (τ + ENNReal.ofReal (4 * h ^ 2)) := by
  have hg0 := closePairSq_nonneg W δ
  have hg4 := closePairSq_le hW δ
  have hgm := measurable_closePairSq hWm δ
  have hgi0 : ∀ i p, 0 ≤ ∫ y, closePairSq W δ i y p ∂P i := fun i p =>
    integral_nonneg fun y => hg0 i y p
  have hgint : ∀ i p, Integrable (fun y => closePairSq W δ i y p) (P i) := fun i p =>
    Integrable.of_bound (hgm i p).aestronglyMeasurable (4 * h ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 i y p)]; exact hg4 i y p)
  have hgi4 : ∀ i p, ∫ y, closePairSq W δ i y p ∂P i ≤ 4 * h ^ 2 := fun i p => by
    calc ∫ y, closePairSq W δ i y p ∂P i ≤ ∫ _y, 4 * h ^ 2 ∂P i :=
          integral_mono (hgint i p) (integrable_const _) fun y => hg4 i y p
      _ = 4 * h ^ 2 := by simp
  obtain ⟨X, hX⟩ : ∃ X : Fin m → 𝒳 → {p : T × T // dist p.1 p.2 < δ} → ℝ,
      X = fun i y p => closePairSq W δ i y p - ∫ z, closePairSq W δ i z p ∂P i := ⟨_, rfl⟩
  have hXm : ∀ i, Measurable (X i) := fun i => by
    rw [hX]; exact measurable_pi_iff.2 fun p => (hgm i p).sub_const _
  have hY : iIndepFun (fun i (x : Fin m → 𝒳) => X i (x i)) (Measure.pi P) :=
    iIndepFun_pi fun i => (hXm i).aemeasurable
  have hXb : ∀ i y p, |X i y p| ≤ 4 * h ^ 2 := fun i y p => by
    rw [hX, abs_le]; constructor <;> linarith [hg0 i y p, hg4 i y p, hgi0 i p, hgi4 i p]
  have hint : ∀ i p, Integrable (fun x : Fin m → 𝒳 => X i (x i) p) (Measure.pi P) :=
    fun i p => Integrable.of_bound ((measurable_pi_apply p).comp
      ((hXm i).comp (measurable_pi_apply i))).aestronglyMeasurable
      (4 * h ^ 2) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hXb i (x i) p)
  have hmean : ∀ i p, ∫ x, X i (x i) p ∂(Measure.pi P) = 0 := fun i p => by
    have hI : Integrable (fun x : Fin m → 𝒳 => closePairSq W δ i (x i) p) (Measure.pi P) :=
      Integrable.of_bound ((hgm i p).comp (measurable_pi_apply i)).aestronglyMeasurable
        (4 * h ^ 2) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg0 i (x i) p)]; exact hg4 i (x i) p)
    have hev : ∫ a, closePairSq W δ i (a i) p ∂(Measure.pi P) =
        ∫ z, closePairSq W δ i z p ∂P i :=
      integral_comp_eval (X := fun _ => 𝒳) (μ := P) (i := i)
        (f := fun y => closePairSq W δ i y p) (hgm i p).aestronglyMeasurable
    rw [hX]
    show ∫ x, (closePairSq W δ i (x i) p - ∫ z, closePairSq W δ i z p ∂P i) ∂(Measure.pi P) = 0
    rw [integral_sub hI (integrable_const _), hev, integral_const]
    simp
  have hVeq : ∀ x, supNorm (∑ i, X i (x i)) = indepCenteredSup P (closePairSq W δ) x :=
    fun x => by simp only [supNorm, Finset.sum_apply, indepCenteredSup, hX]
  have h1 := lintegral_supNorm_sum_le_of_meanZero (μ := Measure.pi P)
    (Y := fun i (x : Fin m → 𝒳) => X i (x i))
    (fun i => (hXm i).comp (measurable_pi_apply i)) hY hint hmean (τ := τ)
    (by simpa only [hVeq] using hτ)
  simp only [hVeq] at h1
  refine h1.trans ?_
  gcongr
  calc ∫⁻ x, ⨆ i, supNorm (X i (x i)) ∂(Measure.pi P)
      ≤ ∫⁻ _x, ENNReal.ofReal (4 * h ^ 2) ∂(Measure.pi P) :=
        lintegral_mono fun x => iSup_le fun i => iSup_le fun p => by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hXb i (x i) p)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

omit [MeasurableSpace 𝒳] [Countable T] in
/-- **The conditional step** of the proof of Theorem 2.11.1 (p. 298): at a sample `x` where the
packing number of `(T, dₙ)` at scale `r/2` is at most `M`, the net bound
(`lintegral_iSup_sum_boolSign_sq_le`) and `2θu ≤ θ²/L + L u²` (`L = 73728`) give
`E_ε sup_{ρ(s,t)<δ} |∑ᵢ εᵢ (Wᵢ(s) − Wᵢ(t))²| ≤ (2/L) θ²(x) + (L + 2)(r² + h² Λ²)`,
`Λ = √(2 log (2M²))`. -/
theorem lintegral_indepSignedSup_closePairSq_le {W : Fin m → 𝒳 → T → ℝ} {h r : ℝ} (hh : 0 < h)
    (hr : 0 < r) (hW : ∀ i y t, |W i y t| ≤ h) (δ : ℝ) (x : Fin m → 𝒳) {M : ℕ}
    (hpk : Metric.packingNumber (r / 2).toNNReal (range (pathVec W x)) ≤ M) :
    ∫⁻ e, indepSignedSup (closePairSq W δ) (x, e) ∂(rademacherMeasure m) ≤
      ENNReal.ofReal (2 / 73728) * closePairSqSup W δ x +
        ENNReal.ofReal (73730 * (r ^ 2 + h ^ 2 * √(2 * Real.log (2 * (M : ℝ) ^ 2)) ^ 2)) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = √(2 * Real.log (2 * (M : ℝ) ^ 2)) := ⟨_, rfl⟩
  rw [← hΛ]
  have hΛ0 : 0 ≤ Λ := hΛ ▸ Real.sqrt_nonneg _
  have hfin : closePairSqSup W δ x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (closePairSqSup_le hW δ x)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = √(closePairSqSup W δ x).toReal := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ Real.sqrt_nonneg _
  have hθsq : θ ^ 2 = (closePairSqSup W δ x).toReal := by
    rw [hθ]; exact Real.sq_sqrt ENNReal.toReal_nonneg
  have hv : ∀ a i, |pathVec W x a i| ≤ h := fun a i => hW i (x i) a
  have hθk : ∀ p : {p : T × T // dist p.1 p.2 < δ},
      ‖pathVec W x p.1.1 - pathVec W x p.1.2‖ ≤ θ := fun p => by
    rw [hθ]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_pathVec_sub_sq]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1
      (ofReal_sum_closePairSq_le_closePairSqSup W δ x p)
  have hnet := lintegral_iSup_sum_boolSign_sq_le (pathVec W x)
    (fun p : {p : T × T // dist p.1 p.2 < δ} => p.1.1) (fun p => p.1.2) hh hr hv hθk hpk
  rw [← hΛ] at hnet
  refine (le_of_eq ?_).trans (hnet.trans ?_)
  · rfl
  have hamgm : r * (2 * θ + r) + 2 * h * (θ + r) * Λ ≤
      2 / 73728 * θ ^ 2 + 73730 * (r ^ 2 + h ^ 2 * Λ ^ 2) := by
    have h1 : 2 * r * θ ≤ θ ^ 2 / 73728 + 73728 * r ^ 2 := by
      nlinarith [sq_nonneg (θ - 73728 * r)]
    have h2 : 2 * (h * Λ) * θ ≤ θ ^ 2 / 73728 + 73728 * (h * Λ) ^ 2 := by
      nlinarith [sq_nonneg (θ - 73728 * (h * Λ))]
    have h3 : 2 * (h * Λ) * r ≤ (h * Λ) ^ 2 + r ^ 2 := by nlinarith [sq_nonneg (h * Λ - r)]
    nlinarith
  calc ENNReal.ofReal (r * (2 * θ + r) + 2 * h * (θ + r) * Λ)
      ≤ ENNReal.ofReal (2 / 73728 * θ ^ 2 + 73730 * (r ^ 2 + h ^ 2 * Λ ^ 2)) :=
        ENNReal.ofReal_le_ofReal hamgm
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), hθsq, ENNReal.ofReal_toReal hfin]

/-- **The probability bound for the symmetrized squared increments** (proof of Theorem 2.11.1,
p. 298): on `(𝒳^m, ⊗ Pᵢ) × ({±1}^m, uniform)`, with `S = sup_{ρ(s,t)<δ} |∑ᵢ εᵢ (Wᵢ(s) − Wᵢ(t))²|`,
`P(S > τ/4) ≤ P(D(r/2, T, dₙ) > M) + (4/τ) ((2/L) E θ² + (L + 2)(r² + h² Λ²))`,
by Markov's inequality conditionally on the data and `lintegral_indepSignedSup_closePairSq_le`
on the event `D(r/2, T, dₙ) ≤ M`. -/
theorem measure_indepSignedSup_closePairSq_lt_le (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {W : Fin m → 𝒳 → T → ℝ}
    (hWm : ∀ i t, Measurable fun y => W i y t) {h r τ : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hτ : 0 < τ) (hW : ∀ i y t, |W i y t| ≤ h) (δ : ℝ) (M : ℕ) :
    ((Measure.pi P).prod (rademacherMeasure m))
        {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q} ≤
      Measure.pi P {x | (M : ℕ∞) <
        Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} +
      ENNReal.ofReal (4 / τ) * (ENNReal.ofReal (2 / 73728) *
        ∫⁻ x, closePairSqSup W δ x ∂(Measure.pi P) +
        ENNReal.ofReal (73730 * (r ^ 2 + h ^ 2 * √(2 * Real.log (2 * (M : ℝ) ^ 2)) ^ 2))) := by
  obtain ⟨B, hB⟩ : ∃ B, B = ENNReal.ofReal
      (73730 * (r ^ 2 + h ^ 2 * √(2 * Real.log (2 * (M : ℝ) ^ 2)) ^ 2)) := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨bad, hbad⟩ : ∃ bad : Set (Fin m → 𝒳), bad = {x | (M : ℕ∞) <
      Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} := ⟨_, rfl⟩
  rw [← hbad]
  have hSm : Measurable (indepSignedSup (closePairSq W δ)) := by
    refine measurable_from_prod_countable_left fun e => ?_
    simp only [indepSignedSup]
    exact Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
      ((measurable_closePairSq hWm δ i p).comp (measurable_pi_apply i)).const_mul _).eNorm
  have hE : MeasurableSet {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q} :=
    measurableSet_lt measurable_const hSm
  have h4 : ENNReal.ofReal τ / 4 = ENNReal.ofReal (τ / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h41 : ENNReal.ofReal (4 / τ) * ENNReal.ofReal (τ / 4) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_comm, mul_comm 4 τ,
      div_self (by positivity), ENNReal.ofReal_one]
  have hpt : ∀ x, rademacherMeasure m
      (Prod.mk x ⁻¹' {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q}) ≤
      bad.indicator 1 x + ENNReal.ofReal (4 / τ) *
        (ENNReal.ofReal (2 / 73728) * closePairSqSup W δ x + B) := fun x => by
    by_cases hx : x ∈ bad
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact le_add_right prob_le_one
    rw [indicator_of_notMem hx, zero_add]
    have hc := lintegral_indepSignedSup_closePairSq_le hh hr hW δ x (M := M)
      (not_lt.1 (by rw [hbad] at hx; exact hx))
    rw [← hB] at hc
    have hmk := mul_meas_ge_le_lintegral₀ (μ := rademacherMeasure m)
      (hSm.comp (measurable_prodMk_left (x := x))).aemeasurable (ENNReal.ofReal τ / 4)
    have hsub : Prod.mk x ⁻¹' {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q} ⊆
        {e | ENNReal.ofReal τ / 4 ≤ (indepSignedSup (closePairSq W δ) ∘ Prod.mk x) e} :=
      fun e he => by
        simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply] at he ⊢; exact he.le
    calc rademacherMeasure m
          (Prod.mk x ⁻¹' {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q})
        ≤ rademacherMeasure m
            {e | ENNReal.ofReal τ / 4 ≤ (indepSignedSup (closePairSq W δ) ∘ Prod.mk x) e} :=
          measure_mono hsub
      _ = ENNReal.ofReal (4 / τ) * (ENNReal.ofReal τ / 4 * rademacherMeasure m
            {e | ENNReal.ofReal τ / 4 ≤ (indepSignedSup (closePairSq W δ) ∘ Prod.mk x) e}) := by
          rw [← mul_assoc, h4, h41, one_mul]
      _ ≤ ENNReal.ofReal (4 / τ) *
            ∫⁻ e, (indepSignedSup (closePairSq W δ) ∘ Prod.mk x) e ∂(rademacherMeasure m) := by
          gcongr
      _ ≤ _ := by
          gcongr
          exact hc
  rw [Measure.prod_apply hE]
  have hFm : Measurable fun x => ENNReal.ofReal (4 / τ) *
      (ENNReal.ofReal (2 / 73728) * closePairSqSup W δ x + B) :=
    ((measurable_closePairSqSup hWm δ).const_mul _ |>.add_const _).const_mul _
  calc ∫⁻ x, rademacherMeasure m
        (Prod.mk x ⁻¹' {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q})
        ∂(Measure.pi P)
      ≤ ∫⁻ x, (bad.indicator 1 x + ENNReal.ofReal (4 / τ) *
          (ENNReal.ofReal (2 / 73728) * closePairSqSup W δ x + B)) ∂(Measure.pi P) :=
        lintegral_mono hpt
    _ = ∫⁻ x, bad.indicator 1 x ∂(Measure.pi P) + ∫⁻ x, ENNReal.ofReal (4 / τ) *
          (ENNReal.ofReal (2 / 73728) * closePairSqSup W δ x + B) ∂(Measure.pi P) :=
        lintegral_add_right' _ hFm.aemeasurable
    _ ≤ Measure.pi P bad + _ := by
        gcongr
        exact lintegral_indicator_one_le bad
    _ = _ := by
        rw [lintegral_const_mul _ ((measurable_closePairSqSup hWm δ).const_mul _ |>.add_const _),
          lintegral_add_right _ measurable_const, lintegral_const_mul _
            (measurable_closePairSqSup hWm δ), lintegral_const, measure_univ, mul_one]

/-- **The expectation bound for `θₙ²` at a fixed `n`** (the second half of the proof of
Theorem 2.11.1, van der Vaart and Wellner (2023), p. 298, for truncated processes). Let
`W₁, …, W_m` be independent processes on `(𝒳^m, ⊗ Pᵢ)` indexed by a **countable** semimetric
space `T`, with `|Wᵢ| ≤ h` (`h > 0`), let `δ` be arbitrary and suppose
`∑ᵢ E(Wᵢ(s) − Wᵢ(t))² ≤ c₀` whenever `ρ(s, t) < δ`. Let `r > 0` and `M ∈ ℕ` be such that the
packing number of `(T, dₙ)` at scale `r/2` exceeds `M` with probability at most `1/384`. Then
`E sup_{ρ(s,t)<δ} dₙ²(s, t) ≤ 26 c₀ + 864 h² + 2³² (r² + h² Λ²)`, `Λ = √(2 log (2M²))`.

The proof route differs from the book's, which applies Proposition A.1.5 to the symmetrized sum
`∑ εᵢ aᵢ²` and then desymmetrizes with Lemma 2.3.6. Here the mean-zero Proposition A.1.5 is
applied to the centered squared increments (`lintegral_indepCenteredSup_closePairSq_le`), and its
quantile is bounded through Chebyshev's inequality (`half_le_measure_abs_sum_sub_le`), the
symmetrization Lemma 2.3.7 (`measure_indepCenteredSup_lt_le`) and the conditional net bound
(`measure_indepSignedSup_closePairSq_lt_le`). The book then solves `c ≤ ζ + ζ √c`; here the bound
is linear in `c = E θₙ²` with coefficient `1/2`, and `c < ∞` (from `|Wᵢ| ≤ h`) allows solving
for `c`. The numerical constants are the library's own. Countability of `T` makes all suprema
measurable; it replaces the book's measurability hypothesis of p. 296. -/
theorem lintegral_closePairSqSup_le (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {W : Fin m → 𝒳 → T → ℝ}
    (hWm : ∀ i t, Measurable fun y => W i y t) {h r δ c₀ : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hc₀0 : 0 ≤ c₀) (hW : ∀ i y t, |W i y t| ≤ h)
    (hc₀ : ∀ p : {p : T × T // dist p.1 p.2 < δ}, ∑ i, ∫ y, closePairSq W δ i y p ∂P i ≤ c₀)
    {M : ℕ} (hq : 384 * Measure.pi P {x | (M : ℕ∞) <
      Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} ≤ 1) :
    ∫⁻ x, closePairSqSup W δ x ∂(Measure.pi P) ≤
      ENNReal.ofReal (26 * c₀ + 864 * h ^ 2 +
        2 ^ 32 * (r ^ 2 + h ^ 2 * √(2 * Real.log (2 * (M : ℝ) ^ 2)) ^ 2)) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = √(2 * Real.log (2 * (M : ℝ) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = Measure.pi P {x | (M : ℕ∞) <
      Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} := ⟨_, rfl⟩
  rw [← hqdef] at hq
  rw [← hΛ]
  obtain ⟨c, hc⟩ : ∃ c, c = ∫⁻ x, closePairSqSup W δ x ∂(Measure.pi P) := ⟨_, rfl⟩
  rw [← hc]
  have hcfin : c ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (m * (4 * h ^ 2))) ENNReal.ofReal_ne_top ?_
    calc c ≤ ∫⁻ _x, ENNReal.ofReal (m * (4 * h ^ 2)) ∂(Measure.pi P) :=
          hc ▸ lintegral_mono fun x => closePairSqSup_le hW δ x
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = c.toReal := ⟨_, rfl⟩
  have hcr0 : 0 ≤ cr := hcr ▸ ENNReal.toReal_nonneg
  have hcc : c = ENNReal.ofReal cr := by rw [hcr, ENNReal.ofReal_toReal hcfin]
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = 73730 * (r ^ 2 + h ^ 2 * Λ ^ 2) := ⟨_, rfl⟩
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 / 73728 * cr + Rr := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1536 * X + 32 * h ^ 2 + c₀ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  -- Chebyshev and symmetrization
  have hβ : ∀ p : {p : T × T // dist p.1 p.2 < δ}, (2 : ℝ≥0∞)⁻¹ ≤ Measure.pi P
      {y | ‖∑ i, (closePairSq W δ i (y i) p - ∫ z, closePairSq W δ i z p ∂P i)‖ₑ ≤
        ENNReal.ofReal τ / 2} := fun p =>
    half_le_measure_abs_sum_sub_le P (f := fun i y => closePairSq W δ i y p)
      (fun i => measurable_closePairSq hWm δ i p) (fun i y => closePairSq_nonneg W δ i y p)
      (fun i y => closePairSq_le hW δ i y p) (hc₀ p) hτ0 (by
        have : 32 * h ^ 2 + c₀ ≤ τ := by rw [hτ]; linarith
        nlinarith [sq_nonneg (32 * h ^ 2 - c₀), sq_nonneg h])
  have hsym := measure_indepCenteredSup_lt_le P (closePairSq W δ) hβ
  have hprod := measure_indepSignedSup_closePairSq_lt_le P hWm hh hr hτ0 hW δ M
  rw [← hqdef, ← hc, ← hΛ, ← hRr, hcc] at hprod
  have hXe : ENNReal.ofReal (4 / τ) * (ENNReal.ofReal (2 / 73728) * ENNReal.ofReal cr +
      ENNReal.ofReal Rr) = ENNReal.ofReal (4 * X / τ) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) hRr0,
      ← ENNReal.ofReal_mul (by positivity), hX]
    congr 1; ring
  rw [hXe] at hprod
  have hV : Measure.pi P {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x} ≤
      4 * (q + ENNReal.ofReal (4 * X / τ)) := by
    calc Measure.pi P {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x}
        = 2 * (2⁻¹ * Measure.pi P
            {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x}) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (2 * (q + ENNReal.ofReal (4 * X / τ))) := by
          gcongr 2 * ?_
          exact hsym.trans (by gcongr)
      _ = 4 * (q + ENNReal.ofReal (4 * X / τ)) := by rw [← mul_assoc]; norm_num
  have h48 : 48 * Measure.pi P
      {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x} ≤ 1 := by
    have h1 : 192 * q ≤ 2⁻¹ := by
      calc 192 * q = 2⁻¹ * (384 * q) := by
            rw [← mul_assoc]; congr 1
            rw [show (384 : ℝ≥0∞) = 2 * 192 by norm_num, ← mul_assoc,
              ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2⁻¹ * 1 := by gcongr
        _ = 2⁻¹ := mul_one _
    have h2 : 192 * ENNReal.ofReal (4 * X / τ) ≤ 2⁻¹ := by
      have hle : 192 * (4 * X / τ) ≤ 2⁻¹ := by
        rw [mul_div_assoc', div_le_iff₀ hτ0, hτ]; nlinarith
      calc 192 * ENNReal.ofReal (4 * X / τ) = ENNReal.ofReal (192 * (4 * X / τ)) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal hle
        _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    calc 48 * Measure.pi P {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x}
        ≤ 48 * (4 * (q + ENNReal.ofReal (4 * X / τ))) := by gcongr
      _ = 192 * q + 192 * ENNReal.ofReal (4 * X / τ) := by rw [← mul_assoc, mul_add]; norm_num
      _ ≤ 2⁻¹ + 2⁻¹ := add_le_add h1 h2
      _ = 1 := ENNReal.inv_two_add_inv_two
  have hHJ := lintegral_indepCenteredSup_closePairSq_le P hWm hW h48
  -- `θ² ≤ c₀ + V` pointwise
  have hΘV : ∀ x, closePairSqSup W δ x ≤
      ENNReal.ofReal c₀ + indepCenteredSup P (closePairSq W δ) x := fun x => iSup_le fun p => by
    have h1 : ∑ i, closePairSq W δ i (x i) p ≤
        c₀ + |∑ i, (closePairSq W δ i (x i) p - ∫ z, closePairSq W δ i z p ∂P i)| := by
      have h2 : ∑ i, closePairSq W δ i (x i) p = ∑ i, ∫ z, closePairSq W δ i z p ∂P i +
          ∑ i, (closePairSq W δ i (x i) p - ∫ z, closePairSq W δ i z p ∂P i) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      exact add_le_add (hc₀ p) (le_abs_self _)
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => closePairSq_nonneg W δ i (x i) p)]
    refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
    refine add_le_add le_rfl ?_
    rw [← Real.eNorm_eq_ofReal_abs]
    exact le_iSup (fun k => ‖∑ i, (closePairSq W δ i (x i) k -
      ∫ z, closePairSq W δ i z k ∂P i)‖ₑ) p
  have hcle : c ≤ ENNReal.ofReal (c₀ + 12 * τ + 48 * h ^ 2) := by
    calc c ≤ ∫⁻ x, (ENNReal.ofReal c₀ + indepCenteredSup P (closePairSq W δ) x)
          ∂(Measure.pi P) := hc ▸ lintegral_mono hΘV
      _ = ENNReal.ofReal c₀ + ∫⁻ x, indepCenteredSup P (closePairSq W δ) x ∂(Measure.pi P) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal c₀ + 12 * (ENNReal.ofReal τ + ENNReal.ofReal (4 * h ^ 2)) := by
          gcongr
      _ = ENNReal.ofReal (c₀ + 12 * τ + 48 * h ^ 2) := by
          rw [← ENNReal.ofReal_add hτ0.le (by positivity),
            show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hc₀0 (by positivity)]
          congr 1; ring
  rw [hcc] at hcle ⊢
  have hcr' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcle
  refine ENNReal.ofReal_le_ofReal ?_
  have hRrΛ : 0 ≤ r ^ 2 + h ^ 2 * Λ ^ 2 := by positivity
  rw [hτ, hX, hRr] at hcr'
  nlinarith

end ThetaBound

/-! ### Packing numbers bounded in probability (Problem 2.11.1) -/

section PackingBound

/-- A covering integral at most `1` bounds the packing number at any scale `a ≤ δ`:
`a ψ₂⁻¹(D(a, A)) ≤ ∫₀^δ ψ₂⁻¹(D(ε, A)) dε ≤ 1` gives `D(a, A) ≤ ⌈exp(a⁻²)⌉`. -/
theorem packingNumber_le_of_coveringIntegral_le_one {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} {δ : ℝ≥0} {a : ℝ} (ha : 0 < a) (haδ : a ≤ δ)
    (h : coveringIntegral (psiExp 2) A δ ≤ 1) :
    Metric.packingNumber a.toNNReal A ≤ (⌈Real.exp ((1 / a) ^ 2)⌉₊ : ℕ∞) := by
  have hlow : ENNReal.ofReal a * youngInv (psiExp 2) (Metric.packingNumber a.toNNReal A) ≤
      coveringIntegral (psiExp 2) A δ := by
    unfold coveringIntegral
    calc ENNReal.ofReal a * youngInv (psiExp 2) (Metric.packingNumber a.toNNReal A)
        = ∫⁻ _ε in Ioc (0 : ℝ) a, youngInv (psiExp 2) (Metric.packingNumber a.toNNReal A) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ ε in Ioc (0 : ℝ) a, youngInv (psiExp 2) (Metric.packingNumber ε.toNNReal A) :=
          setLIntegral_mono' measurableSet_Ioc fun ε hε => youngInv_mono _ (by
            exact_mod_cast packingNumber_anti (Real.toNNReal_le_toNNReal hε.2))
      _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc_right haδ)
  have hY : youngInv (psiExp 2) (Metric.packingNumber a.toNNReal A) ≤ ENNReal.ofReal (1 / a) := by
    rw [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_one, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 ha).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hlow.trans h
  induction hD : Metric.packingNumber a.toNNReal A using ENat.recTopCoe with
  | top =>
    rw [hD] at hY
    simp at hY
  | coe k =>
    rw [hD] at hY
    have hk : ((k : ℕ∞) : ℝ≥0∞) = (k : ℝ≥0∞) := rfl
    rw [hk, youngInv_psiExp one_le_two (ENNReal.natCast_ne_top k),
      ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.toReal_natCast,
      ← Real.sqrt_eq_rpow] at hY
    have hlog0 : 0 ≤ Real.log (1 + k) := Real.log_nonneg (by linarith [k.cast_nonneg (α := ℝ)])
    have h2 : Real.log (1 + k) ≤ (1 / a) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hY 2
      rwa [Real.sq_sqrt hlog0] at this
    have h3 : (1 + k : ℝ) ≤ Real.exp ((1 / a) ^ 2) :=
      (Real.log_le_iff_le_exp (by positivity)).1 h2
    have h4 : (k : ℝ) ≤ ⌈Real.exp ((1 / a) ^ 2)⌉₊ := by
      linarith [Nat.le_ceil (Real.exp ((1 / a) ^ 2))]
    exact_mod_cast h4

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ}

omit [∀ n i, IsProbabilityMeasure (P n i)] [PseudoMetricSpace T] in
/-- **Problem 2.11.1** (van der Vaart and Wellner (2023), p. 313, used on p. 298): the entropy
condition (2.11.2) in outer probability, in the library's form, implies that the packing numbers
`D(ε, T, dₙ)` satisfy: for every `ε > 0` and `r > 0` there is `M` with eventually
`P(D(r, T, dₙ) > M) ≤ ε`. This is the form used on p. 298. -/
theorem exists_eventually_measure_packingNumber_gt_le
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ᶠ n in atTop, Measure.pi (P n) {x | (M : ℕ∞) <
      Metric.packingNumber r.toNNReal (range (pathVec (Z n) x))} ≤ ε := by
  obtain ⟨δ, hδ0, hev⟩ := exists_pos_eventually_le_of_forall_antitone
    (u := fun n δ => Measure.pi (P n) {x | ENNReal.ofReal 1 <
      coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) δ})
    (fun δ h1 h2 h3 => hJ δ h1 h2 h3 1 one_pos) hε
  set a : ℝ := min (δ : ℝ) r with ha
  have ha0 : 0 < a := lt_min (by exact_mod_cast hδ0) hr
  refine ⟨⌈Real.exp ((1 / a) ^ 2)⌉₊, ?_⟩
  filter_upwards [hev] with n hn
  refine (measure_mono fun x hx => ?_).trans hn
  simp only [mem_ofPred_eq] at hx ⊢
  by_contra hcon
  rw [not_lt, ENNReal.ofReal_one] at hcon
  have h1 := packingNumber_le_of_coveringIntegral_le_one ha0 (min_le_left _ _) hcon
  have h2 : Metric.packingNumber r.toNNReal (range (pathVec (Z n) x)) ≤
      Metric.packingNumber a.toNNReal (range (pathVec (Z n) x)) :=
    packingNumber_anti (Real.toNNReal_le_toNNReal (min_le_right _ _))
  exact absurd (h2.trans h1) (not_le.2 hx)

end PackingBound

/-! ### Truncation -/

section Truncation

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {T : Type*} [PseudoMetricSpace T]

/-- The truncated processes `Zᵢ 1{Gᵢ ≤ h}` of the proof of Theorem 2.11.1 (p. 298), for an
envelope `Gᵢ ≥ ‖Zᵢ‖_T`; the book truncates at the measurable cover `‖Zᵢ‖*_T`. -/
noncomputable def truncProc (Z : Fin m → 𝒳 → T → ℝ) (G : Fin m → 𝒳 → ℝ) (h : ℝ) :
    Fin m → 𝒳 → T → ℝ :=
  fun i y t => if G i y ≤ h then Z i y t else 0

omit [MeasurableSpace 𝒳] [PseudoMetricSpace T] in
theorem abs_truncProc_le {Z : Fin m → 𝒳 → T → ℝ} {G : Fin m → 𝒳 → ℝ}
    (hG : ∀ i y t, |Z i y t| ≤ G i y) {h : ℝ} (hh : 0 ≤ h) (i : Fin m) (y : 𝒳) (t : T) :
    |truncProc Z G h i y t| ≤ h := by
  unfold truncProc
  split_ifs with hy
  · exact (hG i y t).trans hy
  · simpa using hh

omit [PseudoMetricSpace T] in
theorem measurable_truncProc {Z : Fin m → 𝒳 → T → ℝ} {G : Fin m → 𝒳 → ℝ}
    (hZm : ∀ i t, Measurable fun y => Z i y t) (hGm : ∀ i, Measurable (G i)) (h : ℝ) (i : Fin m)
    (t : T) : Measurable fun y => truncProc Z G h i y t :=
  Measurable.ite (measurableSet_le (hGm i) measurable_const) (hZm i t) measurable_const

omit [MeasurableSpace 𝒳] [PseudoMetricSpace T] in
/-- Truncation decreases `dₙ`, hence the packing numbers of `(T, dₙ)`. -/
theorem packingNumber_range_pathVec_truncProc_le (Z : Fin m → 𝒳 → T → ℝ)
    (G : Fin m → 𝒳 → ℝ) (h : ℝ) (x : Fin m → 𝒳) (ε : ℝ≥0) :
    Metric.packingNumber ε (range (pathVec (truncProc Z G h) x)) ≤
      Metric.packingNumber ε (range (pathVec Z x)) := by
  classical
  set f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun v => WithLp.toLp 2 fun i => if G i (x i) ≤ h then v i else 0 with hf
  have hcomp : pathVec (truncProc Z G h) x = f ∘ pathVec Z x := by
    funext t
    ext i
    simp only [pathVec, truncProc, hf, Function.comp_apply]
  have hlip : ∀ u w, edist (f u) (f w) ≤ (1 : ℝ≥0) * edist u w := fun u w => by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    simp only [hf]
    split_ifs <;> simp
  rw [hcomp, Set.range_comp]
  exact packingNumber_image_le_of_lipschitz hlip (by simp) _

end Truncation

/-! ### `θₙ → 0` and Theorem 2.11.1 for countable index sets -/

section ThetaLimit

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ}

/-- **`θₙ → 0` in probability** (van der Vaart and Wellner (2023), Theorem 2.11.1, second half of
the proof, p. 298), for a **countable** index set `T`. Let `Z_{ni}` be independent processes on
`(𝒳ₙ^{m_n}, ⊗ P_{ni})` with measurable coordinates and a measurable envelope
`G_{ni} ≥ |Z_{ni}(·, t)|`, `G_{ni} ∈ L₂`, satisfying the Lindeberg condition
`∑ᵢ E G_{ni}² 1{G_{ni} > η} → 0`, the `L₂` condition
`sup_{ρ(s,t)<δₙ} ∑ᵢ E(Z_{ni}(s) − Z_{ni}(t))² → 0` and the random entropy condition (2.11.2) in
probability (library form), both for every `δₙ ↓ 0`. Then
`θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in probability for every `δₙ ↓ 0`.

Proof: truncate at a fixed level `h` (`truncProc`; `P(∃ i, G_{ni} > h) → 0` by the Lindeberg
condition), bound `E θₙ²` for the truncated processes by
`26 c₀ + 864 h² + 2³² (r² + h² Λ²)` (`lintegral_closePairSqSup_le`, with `M` from Problem 2.11.1,
`exists_eventually_measure_packingNumber_gt_le`), and choose `r`, then `h`, small. The book keeps
`h = ηₙ ↓ 0`; a fixed `h` suffices here because the bound is explicit. Countability of `T`
replaces the book's measurability hypotheses (p. 296) and makes the suprema measurable. -/
theorem tendsto_measure_dist_pathVec_of_randomEntropy [Countable T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- a real target `e ≤ ε`
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
  set B : ℝ := e * η ^ 2 / 2 with hB
  have hB0 : 0 < B := by positivity
  set r : ℝ := √(B / 2 ^ 34) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = B / 2 ^ 34 := Real.sq_sqrt (by positivity)
  obtain ⟨M, hM⟩ := exists_eventually_measure_packingNumber_gt_le (P := P) (Z := Z) hJ
    (half_pos hr0) (ε := 384⁻¹) (by simp)
  set Λ := √(2 * Real.log (2 * (M : ℝ) ^ 2)) with hΛ
  set h : ℝ := √(B / (4 * (864 + 2 ^ 32 * Λ ^ 2))) with hhdef
  have hh0 : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hh2 : h ^ 2 = B / (4 * (864 + 2 ^ 32 * Λ ^ 2)) := Real.sq_sqrt (by positivity)
  set c₀ : ℝ := B / 104 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have htot : 26 * c₀ + 864 * h ^ 2 + 2 ^ 32 * (r ^ 2 + h ^ 2 * Λ ^ 2) = 3 * B / 4 := by
    have : 864 * h ^ 2 + 2 ^ 32 * (h ^ 2 * Λ ^ 2) = B / 4 := by
      rw [show 864 * h ^ 2 + 2 ^ 32 * (h ^ 2 * Λ ^ 2) = h ^ 2 * (864 + 2 ^ 32 * Λ ^ 2) by ring,
        hh2]
      field_simp
    rw [hc₀, hr2]
    linarith
  -- the three eventual facts
  have hevL2 := (ENNReal.tendsto_nhds_zero.1 (hL2 δ hδa hδp hδ0)) (ENNReal.ofReal c₀)
    (ENNReal.ofReal_pos.2 hc₀0)
  have hbig : Tendsto (fun n => ∑ i, (P n i) {y | h < G n i y}) atTop (𝓝 0) := by
    have hfirst := tendsto_sum_lintegral_indicator_of_sq (P := P) hGm hG2 hGL hh0
    have hmul : Tendsto (fun n => ENNReal.ofReal h⁻¹ * ∑ i, ∫⁻ y,
        ENNReal.ofReal ({x : ℝ | h < x}.indicator id (G n i y)) ∂P n i) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hfirst (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ => zero_le) fun n => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmeas : Measurable fun y => ENNReal.ofReal ({x : ℝ | h < x}.indicator id (G n i y)) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.indicator measurableSet_Ioi).comp
        (hGm n i))
    have hmk := mul_meas_ge_le_lintegral₀ (μ := P n i) hmeas.aemeasurable (ENNReal.ofReal h)
    calc (P n i) {y | h < G n i y}
        ≤ (P n i) {y | ENNReal.ofReal h ≤
            ENNReal.ofReal ({x : ℝ | h < x}.indicator id (G n i y))} := by
          refine measure_mono fun y hy => ?_
          simp only [mem_ofPred_eq] at hy ⊢
          rw [indicator_of_mem (show G n i y ∈ {x : ℝ | h < x} from hy), id]
          exact ENNReal.ofReal_le_ofReal hy.le
      _ = ENNReal.ofReal h⁻¹ * (ENNReal.ofReal h * (P n i) {y | ENNReal.ofReal h ≤
            ENNReal.ofReal ({x : ℝ | h < x}.indicator id (G n i y))}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hh0.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  have hevbig := (ENNReal.tendsto_nhds_zero.1 hbig) (ENNReal.ofReal (e / 2))
    (ENNReal.ofReal_pos.2 (half_pos he0))
  filter_upwards [hevL2, hevbig, hM] with n hnL2 hnbig hnM
  -- the truncated processes
  set W := truncProc (Z n) (G n) h with hWdef
  have hWm : ∀ i t, Measurable fun y => W i y t :=
    measurable_truncProc (hZm n) (hGm n) h
  have hWb : ∀ i y t, |W i y t| ≤ h := abs_truncProc_le (hG n) hh0.le
  have hZ2 : ∀ i t, MemLp (fun y => Z n i y t) 2 (P n i) := fun i t =>
    memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i) t
  have hc : ∀ p : {p : T × T // dist p.1 p.2 < (δ n : ℝ)},
      ∑ i, ∫ y, closePairSq W (δ n) i y p ∂P n i ≤ c₀ := fun p => by
    have h1 : ∑ i, ∫ y, (Z n i y p.1.1 - Z n i y p.1.2) ^ 2 ∂P n i ≤ c₀ := by
      have := (le_iSup_of_le p.1.1 (le_iSup_of_le p.1.2 (le_iSup_of_le p.2 le_rfl))).trans hnL2
      exact (ENNReal.ofReal_le_ofReal_iff hc₀0.le).1 this
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
    refine integral_mono_of_nonneg (ae_of_all _ fun y => closePairSq_nonneg W _ i y p)
      (((hZ2 i p.1.1).sub (hZ2 i p.1.2)).integrable_sq) (ae_of_all _ fun y => ?_)
    simp only [closePairSq, hWdef, truncProc]
    split_ifs <;> simp [sq_nonneg]
  have hq : 384 * Measure.pi (P n) {x | (M : ℕ∞) <
      Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} ≤ 1 := by
    have h1 : Measure.pi (P n) {x | (M : ℕ∞) <
        Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} ≤ 384⁻¹ :=
      by
        refine le_trans (measure_mono ?_) hnM
        intro x hx
        simp only [mem_ofPred_eq] at hx ⊢
        exact hx.trans_le (packingNumber_range_pathVec_truncProc_le _ _ _ _ _)
    calc 384 * _ ≤ 384 * (384 : ℝ≥0∞)⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hθ := lintegral_closePairSqSup_le (P n) hWm hh0 hr0 hc₀0.le hWb hc hq
  rw [← hΛ, htot] at hθ
  -- the event
  have hsub : {x : Fin (m n) → 𝒳 n | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)} ⊆
      (⋃ i, (fun x : Fin (m n) → 𝒳 n => x i) ⁻¹' {y | h < G n i y}) ∪
        {x | ENNReal.ofReal (η ^ 2) ≤ closePairSqSup W (δ n) x} := by
    rintro x ⟨s, t, hst, hlt⟩
    by_cases hall : ∀ i, G n i (x i) ≤ h
    · right
      have hpv : ∀ u, pathVec W x u = pathVec (Z n) x u := fun u => by
        ext i; simp [pathVec, hWdef, truncProc, hall i]
      have h1 : η ^ 2 < ∑ i, closePairSq W (δ n) i (x i) ⟨(s, t), hst⟩ := by
        have h2 : η ^ 2 < ‖pathVec W x s - pathVec W x t‖ ^ 2 := by
          rw [hpv, hpv, ← dist_eq_norm]
          exact pow_lt_pow_left₀ hlt hη.le two_ne_zero
        rw [norm_pathVec_sub_sq] at h2
        exact h2
      exact (ENNReal.ofReal_le_ofReal h1.le).trans
        (ofReal_sum_closePairSq_le_closePairSqSup W (δ n) x ⟨(s, t), hst⟩)
    · left
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact mem_iUnion.2 ⟨i, hi⟩
  have hη2 : ENNReal.ofReal (η ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
        η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}
      ≤ Measure.pi (P n) (⋃ i, (fun x : Fin (m n) → 𝒳 n => x i) ⁻¹' {y | h < G n i y}) +
        Measure.pi (P n) {x | ENNReal.ofReal (η ^ 2) ≤ closePairSqSup W (δ n) x} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (3 * B / 4) / ENNReal.ofReal (η ^ 2) := by
        gcongr
        · refine (measure_iUnion_fintype_le _ _).trans (le_trans (le_of_eq ?_) hnbig)
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (measurePreserving_eval (P n) i).measure_preimage
            (measurableSet_lt measurable_const (hGm n i)).nullMeasurableSet
        · exact (meas_ge_le_lintegral_div
            (measurable_closePairSqSup hWm (δ n)).aemeasurable hη2 ENNReal.ofReal_ne_top).trans
            (by gcongr)
    _ = ENNReal.ofReal (e / 2 + 3 * e / 8) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        rw [hB]
        field_simp
        ring
    _ ≤ ε := (ENNReal.ofReal_le_ofReal (by linarith)).trans heε

end ThetaLimit

/-! ### Theorem 2.11.1 for countable index sets -/

section Theorem2111

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- For a countable index set the measurability hypothesis of p. 296 holds automatically. -/
theorem measurable_indepSignedSup_closePairIncr_of_countable [Countable T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t) (n : ℕ) (δ : ℝ) (e : Fin (m n) → Bool) :
    Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e) := by
  simp only [indepSignedSup, closePairIncr]
  exact Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
    (((hZm n i p.1.1).sub (hZm n i p.1.2)).comp (measurable_pi_apply i)).const_mul _).eNorm

/-- **Theorem 2.11.1, asymptotic equicontinuity, for a countable index set** (van der Vaart and
Wellner (2023), p. 297), with the book's hypotheses up to the deviations listed in the module
documentation: the
Lindeberg condition on norms (through a measurable envelope `G_{ni} ∈ L₂`), the `L₂` condition and
the entropy condition (2.11.2) in outer probability (library form), each for every `δₙ ↓ 0`.
Then `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` is asymptotically uniformly `ρ`-equicontinuous in probability.
The step `θₙ → 0`, a hypothesis of `asymptoticallyEquicontinuous_of_randomEntropy` for general
`T`, is derived here (`tendsto_measure_dist_pathVec_of_randomEntropy`); countability of `T`
replaces the book's measurability hypothesis (p. 296). -/
theorem asymptoticallyEquicontinuous_of_randomEntropy_countable [Countable T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0)) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop :=
  asymptoticallyEquicontinuous_of_randomEntropy
    (fun n i => memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i)) hX
    (fun n δ _ e => measurable_indepSignedSup_closePairIncr_of_countable hZm n δ e) hL2 hJ
    fun δ h1 h2 h3 η hη => tendsto_measure_dist_pathVec_of_randomEntropy hZm G hGm hG2 hG hGL
      hL2 hJ δ h1 h2 h3 η hη

/-- **Theorem 2.11.1 (random entropy CLT) for a countable index set** (van der Vaart and Wellner
(2023), p. 297), with the book's hypotheses up to the deviations listed in the module
documentation: for each `n` let `Z_{n1}, …, Z_{n m_n}` be
independent processes indexed by a countable, totally bounded semimetric space `(T, ρ)`, on
`(𝒳ₙ^{m_n}, ⊗ P_{ni})`, and assume
* the Lindeberg condition on norms, through a measurable envelope `G_{ni} ≥ |Z_{ni}(·, t)|` with
  `E G_{ni}² < ∞` and `∑ᵢ E G_{ni}² 1{G_{ni} > η} → 0` for every `η > 0`;
* `sup_{ρ(s,t)<δₙ} ∑ᵢ E(Z_{ni}(s) − Z_{ni}(t))² → 0` for every `δₙ ↓ 0`;
* (2.11.2): `∫₀^{δₙ} ψ₂⁻¹(D(ε, T, dₙ)) dε → 0` in outer probability for every `δₙ ↓ 0`
  (library convention: packing numbers, `ψ₂⁻¹(m) = √(log(1 + m))`);
* the covariance functions converge pointwise to `K`.
Then `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` converges weakly in `ℓ^∞(T)` to a tight Borel law with
marginals `N(0, (K(tⱼ, tₗ))ⱼₗ)` and almost all paths uniformly `ρ`-continuous.

Compared with `exists_weakConv_of_randomEntropy` (arbitrary `T`), the hypothesis `θₙ → 0` is
removed: it is derived as in the book (p. 298). **Deviations**: `T` is countable (in place of the
book's measurability hypotheses, which are automatic for countable `T`); the envelope `G_{ni}` is
measurable and square integrable for every `n` (e.g. `G_{ni} = sup_t |Z_{ni}(t)|`, measurable
for countable `T` and finite when the paths are bounded); entropy integrals in the library's
convention, which the book's (2.11.2) implies (not formalized). -/
theorem exists_weakConv_of_randomEntropy_countable [Countable T] [Nonempty T]
    (hT : TotallyBounded (univ : Set T))
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_randomEntropy hT hZm hX
    (fun n δ _ e => measurable_indepSignedSup_closePairIncr_of_countable hZm n δ e) G hG2 hG hGL
    hL2 hJ (fun δ h1 h2 h3 η hη => tendsto_measure_dist_pathVec_of_randomEntropy hZm G hGm hG2 hG
      hGL hL2 hJ δ h1 h2 h3 η hη) hK

end Theorem2111

end EmpiricalProcess
