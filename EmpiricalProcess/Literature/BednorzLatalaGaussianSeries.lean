/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaSeries
import EmpiricalProcess.Probability.GeometricBorell
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Gaussian processes on the coordinate set `ℕ`: the series definition of `g(T)`

For the countable coordinate set `I = ℕ`, the canonical Gaussian process of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

is `G_t = ∑ᵢ tᵢ gᵢ` (`t ∈ ℓ²`), the series being almost surely convergent for an i.i.d.
`N(0, 1)` sequence `(gᵢ)` (pp. 1168–1169), and `g(T) = E sup_{t ∈ T} G_t`, with the convention
`E sup_{t ∈ T} G_t = sup_{F ⊆ T finite} E max_{t ∈ F} G_t` (p. 1167). This file works on the
canonical space `ℝ^ℕ` with the infinite product law `N(0, 1)^ℕ` (`GeometricBorell.gaussianSeq`),
proves the almost sure convergence, and identifies the series-based `g(T)` with the
truncation-based `gaussianGSeq T = sup_N E sup_{t ∈ T} ∑_{i < N} tᵢ gᵢ` used for the Bernoulli
conjecture on `ℕ` (and so with `gaussianGIndex T`). It is the Gaussian counterpart of
`bernoulliBSeq_eq_iSup_seriesSupMean`.

## Main declarations

* `firstCoords`, `partialGaussSum`, `gaussSeries`: the first `N` coordinates, the partial sums
  `S_N(t) = ∑_{i < N} tᵢ gᵢ`, and the series `G_t` (a `limUnder`, measurable for every `t`).
* `integral_gaussProc_sq`: `E (∑ᵢ cᵢ gᵢ)² = ∑ᵢ cᵢ²` for a standard Gaussian vector.
* `martingale_partialGaussSum`, `ae_tendsto_partialGaussSum`: the partial sums form a
  martingale for the coordinate filtration; for `t ∈ ℓ²` they converge almost surely to `G_t`.
* `integral_abs_gaussSeries_sub_le`: `E |G_t − S_N(t)| ≤ (∑_{i ≥ N} tᵢ²)^{1/2}`.
* `gaussianGSeq_eq_iSup_gaussSeriesSupMean`, `gaussianGIndex_eq_iSup_gaussSeriesSupMean`:
  **identification of `g(T)`**: for `T ⊆ ℓ²(ℕ)`, the truncation-based `g(T)` equals the
  series-based `sup_{F ⊆ T finite} E max_{t ∈ F} G_t`.
* `gaussianGSeq_eq_iSup_gaussSeriesSupMean_harmonicSeq`: non-vacuity (`T = {t, −t}` with
  `tᵢ = 1/(i + 1)`, `T ⊆ ℓ²`, `T ⊄ ℓ¹`); `gaussSeries_harmonicSeq`: almost sure convergence.

## Method

As for the sign series. The partial sums are a martingale for the filtration of the first
coordinates (`∫_A gₖ = 0` for an event `A` determined by `g₀, …, g_{k−1}`, by reflecting the
`k`-th coordinate, which preserves `N(0, 1)^ℕ`), bounded in `L¹` by `‖t‖₂`
(`E |∑ᵢ cᵢ gᵢ| ≤ (E (∑ᵢ cᵢ gᵢ)²)^{1/2} = ‖c‖₂`, the variance of a sum of independent terms);
Doob's convergence theorem applies. The `L¹` rate follows from Fatou's lemma. For the
identification, `N ↦ E max_F S_N` is nondecreasing (`gaussianG_seqTrunc_mono`, display (4)
of [BL14], p. 1175, for Gaussian sums) and converges to `E max_F G_t`.

## Deviations from [BL14]

* The countable coordinate set is `ℕ` with its order (the series is summed along
  `0, 1, 2, …`). For other countable coordinate sets see
  `EmpiricalProcess.Literature.BednorzLatalaSeriesCountable`.
-/

namespace EmpiricalProcess.BednorzLatala

open Finset Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### Second moments of finite Gaussian sums -/

section FiniteGaussian

variable {n : ℕ}

theorem memLp_two_gaussProc (c : Fin n → ℝ) :
    MemLp (fun g ↦ gaussProc c g) 2 (stdGaussianPi n) := by
  have h : ∀ i : Fin n, MemLp (fun g : Fin n → ℝ ↦ c i * g i) 2 (stdGaussianPi n) := fun i ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i)).const_mul (c i)
  have := memLp_finsetSum' (p := 2) Finset.univ fun i _ ↦ h i
  convert this using 1
  funext g
  simp [gaussProc, Finset.sum_apply]

/-- `E (∑ᵢ cᵢ gᵢ)² = ∑ᵢ cᵢ²` for a standard Gaussian vector `(g₁, …, gₙ)`. -/
theorem integral_gaussProc_sq (c : Fin n → ℝ) :
    ∫ g, gaussProc c g ^ 2 ∂(stdGaussianPi n) = ∑ i, c i ^ 2 := by
  have hvar : Var[fun g ↦ gaussProc c g; stdGaussianPi n] = ∑ i, c i ^ 2 := by
    have h := variance_sum_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
      (X := fun i (x : ℝ) ↦ c i * x) fun i ↦ (memLp_id_gaussianReal 2).const_mul (c i)
    have he : (∑ i, fun ω : Fin n → ℝ ↦ c i * ω i) = fun g ↦ gaussProc c g := by
      funext g; simp [gaussProc, Finset.sum_apply]
    rw [he] at h
    rw [stdGaussianPi, h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_const_mul, show (fun x : ℝ ↦ x) = id from rfl, variance_id_gaussianReal]
    simp
  rw [variance_eq_sub (memLp_two_gaussProc c), integral_gaussProc] at hvar
  simpa [Pi.pow_apply] using hvar

/-- `E |∑ᵢ cᵢ gᵢ| ≤ (∑ᵢ cᵢ²)^{1/2}`. -/
theorem integral_abs_gaussProc_le (c : Fin n → ℝ) :
    ∫ g, |gaussProc c g| ∂(stdGaussianPi n) ≤ √(∑ i, c i ^ 2) := by
  have hm : MemLp (fun g ↦ |gaussProc c g|) 2 (stdGaussianPi n) := (memLp_two_gaussProc c).abs
  have h := variance_nonneg (fun g ↦ |gaussProc c g|) (stdGaussianPi n)
  rw [variance_eq_sub hm] at h
  simp only [Pi.pow_apply, sq_abs] at h
  rw [integral_gaussProc_sq] at h
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  linarith

end FiniteGaussian

/-! ### The canonical space -/

/-- The first `N` coordinates `(ω₀, …, ω_{N−1})` of a real sequence. -/
def firstCoords (N : ℕ) (ω : ℕ → ℝ) : Fin N → ℝ := fun i ↦ ω i

/-- The partial sum `S_N(t) = ∑_{i < N} tᵢ ωᵢ`. -/
def partialGaussSum (t : ℕ → ℝ) (N : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, t i * ω i

/-- The Gaussian series `G_t = ∑ᵢ tᵢ gᵢ`, the limit of the partial sums `S_N(t)`
(`limUnder`; the almost sure limit for `t ∈ ℓ²`, `ae_tendsto_partialGaussSum`). -/
noncomputable def gaussSeries (t : ℕ → ℝ) (ω : ℕ → ℝ) : ℝ :=
  limUnder atTop fun N ↦ partialGaussSum t N ω

theorem measurable_firstCoords (N : ℕ) : Measurable (firstCoords N) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)

/-- The first `N` coordinates of an i.i.d. `N(0, 1)` sequence form a standard Gaussian
vector. -/
theorem measurePreserving_firstCoords (N : ℕ) :
    MeasurePreserving (firstCoords N) GeometricBorell.gaussianSeq (stdGaussianPi N) := by
  refine ⟨measurable_firstCoords N, ?_⟩
  unfold stdGaussianPi
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_firstCoords N) (MeasurableSet.univ_pi hs)]
  classical
  set s' : ℕ → Set ℝ := fun i ↦ if h : i < N then s ⟨i, h⟩ else Set.univ with hs'
  have hpre : firstCoords N ⁻¹' Set.univ.pi s = ((range N : Finset ℕ) : Set ℕ).pi s' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, coe_range, Set.mem_Iio, hs', firstCoords]
    constructor
    · intro h i hi
      simpa [hi] using h ⟨i, hi⟩
    · intro h i
      simpa [i.isLt] using h i i.isLt
  rw [hpre, Measure.infinitePi_pi _ (fun i _ ↦ by
    simp only [hs']; split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ)]
  rw [Finset.prod_range fun i ↦ gaussianReal 0 1 (s' i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [hs', i.isLt]

theorem partialGaussSum_eq (t : ℕ → ℝ) (N : ℕ) (ω : ℕ → ℝ) :
    partialGaussSum t N ω = gaussProc (seqTrunc N t) (firstCoords N ω) := by
  rw [partialGaussSum, gaussProc, ← Fin.sum_univ_eq_sum_range (fun i ↦ t i * ω i)]
  rfl

theorem measurable_partialGaussSum (t : ℕ → ℝ) (N : ℕ) :
    Measurable (partialGaussSum t N) := by
  have : partialGaussSum t N = fun ω ↦ ∑ i ∈ range N, t i * ω i := rfl
  rw [this]
  exact Finset.measurable_sum _ fun i _ ↦ by fun_prop

/-- The Gaussian series is measurable for every real sequence `t`. -/
theorem measurable_gaussSeries (t : ℕ → ℝ) : Measurable (gaussSeries t) :=
  (StronglyMeasurable.limUnder (l := (atTop : Filter ℕ)) (f := fun N ↦ partialGaussSum t N)
    fun N ↦ (measurable_partialGaussSum t N).stronglyMeasurable).measurable

/-- `E φ(g₀, …, g_{N−1}) = ∫ φ d N(0, I_N)` for measurable `φ`. -/
theorem integral_comp_firstCoords (N : ℕ) {φ : (Fin N → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (firstCoords N ω) ∂GeometricBorell.gaussianSeq = ∫ g, φ g ∂(stdGaussianPi N) := by
  have h := integral_map (μ := GeometricBorell.gaussianSeq)
    (measurable_firstCoords N).aemeasurable (f := φ) hφ.aestronglyMeasurable
  rw [(measurePreserving_firstCoords N).map_eq] at h
  exact h.symm

theorem integrable_partialGaussSum (t : ℕ → ℝ) (N : ℕ) :
    Integrable (partialGaussSum t N) GeometricBorell.gaussianSeq := by
  have h := (measurePreserving_firstCoords N).integrable_comp_of_integrable
    (integrable_gaussProc (seqTrunc N t))
  convert h using 1
  funext ω
  exact partialGaussSum_eq t N ω

/-- `E |S_N(t)| ≤ (∑_{i < N} tᵢ²)^{1/2}`. -/
theorem integral_abs_partialGaussSum_le (t : ℕ → ℝ) (N : ℕ) :
    ∫ ω, |partialGaussSum t N ω| ∂GeometricBorell.gaussianSeq ≤ √(∑ i ∈ range N, t i ^ 2) := by
  simp_rw [partialGaussSum_eq t N]
  rw [integral_comp_firstCoords N (φ := fun g ↦ |gaussProc (seqTrunc N t) g|)
    (continuous_abs.measurable.comp (by unfold gaussProc; fun_prop))]
  refine (integral_abs_gaussProc_le _).trans_eq ?_
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i ↦ t i ^ 2) N

/-! ### The martingale and almost sure convergence -/

/-- Reflecting the `k`-th coordinate of a real sequence. -/
def reflectCoord (k : ℕ) (ω : ℕ → ℝ) : ℕ → ℝ := fun j ↦ if j = k then -ω j else ω j

/-- Reflecting one coordinate preserves `N(0, 1)^ℕ`. -/
theorem measurePreserving_reflectCoord (k : ℕ) :
    MeasurePreserving (reflectCoord k) GeometricBorell.gaussianSeq GeometricBorell.gaussianSeq := by
  set f : ℕ → ℝ → ℝ := fun j x ↦ if j = k then -x else x with hf
  have hfm : ∀ j, Measurable (f j) := fun j ↦ by
    simp only [hf]; split_ifs
    · exact measurable_neg
    · exact measurable_id
  have hrefl : reflectCoord k = fun x j ↦ f j (x j) := rfl
  refine ⟨?_, ?_⟩
  · rw [hrefl]
    exact measurable_pi_iff.mpr fun j ↦ (hfm j).comp (measurable_pi_apply j)
  · rw [hrefl, GeometricBorell.gaussianSeq, Measure.infinitePi_map_pi _ hfm]
    congr 1
    funext j
    by_cases hj : j = k
    · simp only [hf, hj, ite_true]
      rw [show (fun x : ℝ ↦ -x) = fun x ↦ -x from rfl, gaussianReal_map_neg, neg_zero]
    · simp only [hf, hj, ite_false]
      exact Measure.map_id

theorem integrable_coord_gaussianSeq (k : ℕ) :
    Integrable (fun ω : ℕ → ℝ ↦ ω k) GeometricBorell.gaussianSeq := by
  have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) GeometricBorell.gaussianSeq
      (gaussianReal 0 1) := ⟨measurable_pi_apply k, Measure.infinitePi_map_eval _ k⟩
  exact hmp.integrable_comp_of_integrable
    ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl)

/-- The coordinate `ωᵢ` is measurable for the `σ`-algebra of the coordinates `≤ n` (`i ≤ n`). -/
private theorem measurable_piLE_coord_real {n i : ℕ} (hi : i ≤ n) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n] fun ω : ℕ → ℝ ↦ ω i := by
  have h := (measurable_pi_apply (⟨i, Set.mem_Iic.2 hi⟩ : Set.Iic n)).comp
    (comap_measurable (m := MeasurableSpace.pi) (@Preorder.restrictLe ℕ _ (fun _ ↦ ℝ) n))
  exact h

/-- For `k > i`, the coordinate `g_k` has integral `0` on every event depending only on
`g_0, …, g_i`. -/
theorem setIntegral_coord_eq_zero {i k : ℕ} (hik : i < k) {s : Set (ℕ → ℝ)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) i] s) :
    ∫ ω in s, ω k ∂GeometricBorell.gaussianSeq = 0 := by
  have hsm : MeasurableSet s := Filtration.piLE.le i _ hs
  obtain ⟨A, -, rfl⟩ := hs
  have hres : ∀ ω, @Preorder.restrictLe ℕ _ (fun _ ↦ ℝ) i (reflectCoord k ω) =
      Preorder.restrictLe i ω := by
    intro ω
    funext j
    have : (j : ℕ) ≠ k := fun h ↦ by have := Set.mem_Iic.1 j.2; omega
    simp [Preorder.restrictLe, reflectCoord, this]
  rw [← integral_indicator hsm]
  set g := (@Preorder.restrictLe ℕ _ (fun _ ↦ ℝ) i ⁻¹' A).indicator
    fun ω : ℕ → ℝ ↦ ω k with hg
  have hgm : Measurable g := (measurable_pi_apply k).indicator hsm
  have hmap := integral_map (μ := GeometricBorell.gaussianSeq)
    (measurePreserving_reflectCoord k).measurable.aemeasurable (f := g)
    hgm.aestronglyMeasurable
  rw [(measurePreserving_reflectCoord k).map_eq] at hmap
  have hneg : ∀ ω, g (reflectCoord k ω) = -g ω := by
    intro ω
    have hmem : reflectCoord k ω ∈ @Preorder.restrictLe ℕ _ (fun _ ↦ ℝ) i ⁻¹' A ↔
        ω ∈ @Preorder.restrictLe ℕ _ (fun _ ↦ ℝ) i ⁻¹' A := by
      simp only [Set.mem_preimage, hres]
    by_cases hω : ω ∈ @Preorder.restrictLe ℕ _ (fun _ ↦ ℝ) i ⁻¹' A
    · rw [hg, Set.indicator_of_mem (hmem.2 hω), Set.indicator_of_mem hω]
      simp [reflectCoord]
    · rw [hg, Set.indicator_of_notMem (fun h ↦ hω (hmem.1 h)), Set.indicator_of_notMem hω,
        neg_zero]
  simp_rw [hneg, integral_neg] at hmap
  linarith

/-- The partial sums `n ↦ ∑_{i ≤ n} tᵢ gᵢ` form a martingale for the coordinate filtration. -/
theorem martingale_partialGaussSum (t : ℕ → ℝ) :
    Martingale (fun n ↦ partialGaussSum t (n + 1)) (Filtration.piLE (X := fun _ : ℕ ↦ ℝ))
      GeometricBorell.gaussianSeq := by
  refine martingale_of_setIntegral_eq_succ (fun n ↦ ?_)
    (fun n ↦ integrable_partialGaussSum t _) fun n s hs ↦ ?_
  · refine Measurable.stronglyMeasurable ?_
    exact Finset.measurable_sum _ fun i hi ↦ measurable_const.mul
      (measurable_piLE_coord_real (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  · have hdiff : (fun ω ↦ partialGaussSum t (n + 1 + 1) ω - partialGaussSum t (n + 1) ω) =
        fun ω ↦ t (n + 1) * ω (n + 1) := by
      funext ω; simp [partialGaussSum, Finset.sum_range_succ]
    have h := integral_sub (μ := GeometricBorell.gaussianSeq.restrict s)
      (integrable_partialGaussSum t (n + 1 + 1)).integrableOn
      (integrable_partialGaussSum t (n + 1)).integrableOn
    rw [hdiff, integral_const_mul,
      setIntegral_coord_eq_zero (Nat.lt_succ_self n) hs, mul_zero] at h
    linarith

/-- **The Gaussian series converges almost surely** for `t ∈ ℓ²` ([BL14], pp. 1168–1169): the
partial sums are an `L¹`-bounded martingale (`E |S_N| ≤ ‖t‖₂`). -/
theorem ae_tendsto_partialGaussSum {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) :
    ∀ᵐ ω ∂GeometricBorell.gaussianSeq,
      Tendsto (fun N ↦ partialGaussSum t N ω) atTop (𝓝 (gaussSeries t ω)) := by
  have hbdd : ∀ n, eLpNorm (partialGaussSum t (n + 1)) 1 GeometricBorell.gaussianSeq ≤
      ENNReal.ofReal √(∑' i, t i ^ 2) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_eNorm,
      ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_partialGaussSum t _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [Real.norm_eq_abs]
    exact (integral_abs_partialGaussSum_le t _).trans
      (Real.sqrt_le_sqrt (ht.sum_le_tsum _ (fun i _ ↦ sq_nonneg _)))
    all_goals exact (integrable_partialGaussSum t _).aestronglyMeasurable
  filter_upwards [(martingale_partialGaussSum t).submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le hbdd).trans_lt ENNReal.ofReal_lt_top)]
    with ω hω
  obtain ⟨c, hc⟩ := hω
  have h : Tendsto (fun N ↦ partialGaussSum t N ω) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).1 hc
  rwa [gaussSeries, h.limUnder_eq]

/-! ### `L¹` rates -/

theorem partialGaussSum_sub_partialGaussSum {N M : ℕ} (h : N ≤ M) (t : ℕ → ℝ)
    (ω : ℕ → ℝ) :
    partialGaussSum t M ω - partialGaussSum t N ω =
      partialGaussSum (fun i ↦ if N ≤ i then t i else 0) M ω := by
  classical
  have hf : (range M).filter (fun i ↦ N ≤ i) = Ico N M := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  simp only [partialGaussSum, ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf,
    ← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]

/-- `E |S_M(t) − S_N(t)| ≤ (∑_{i ≥ N} tᵢ²)^{1/2}` for `N ≤ M`. -/
theorem integral_abs_partialGaussSum_sub_le {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2)
    {N M : ℕ} (h : N ≤ M) :
    ∫ ω, |partialGaussSum t M ω - partialGaussSum t N ω| ∂GeometricBorell.gaussianSeq ≤
      √(tailSq t N) := by
  classical
  simp_rw [partialGaussSum_sub_partialGaussSum h t]
  refine (integral_abs_partialGaussSum_le _ M).trans (Real.sqrt_le_sqrt ?_)
  have hf : (range M).filter (fun i ↦ N ≤ i) = Ico N M := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  have hs : ∑ i ∈ range M, (if N ≤ i then t i else 0) ^ 2 = ∑ i ∈ Ico N M, t i ^ 2 := by
    simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf]
  rw [hs, tailSq, le_sub_iff_add_le, add_comm, Finset.sum_range_add_sum_Ico _ h]
  exact ht.sum_le_tsum _ (fun i _ ↦ sq_nonneg _)

theorem lintegral_abs_gaussSeries_sub_le {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal |gaussSeries t ω - partialGaussSum t N ω| ∂GeometricBorell.gaussianSeq ≤
      ENNReal.ofReal √(tailSq t N) := by
  have hlim : ∀ᵐ ω ∂GeometricBorell.gaussianSeq,
      ENNReal.ofReal |gaussSeries t ω - partialGaussSum t N ω| =
        liminf (fun M ↦ ENNReal.ofReal |partialGaussSum t M ω - partialGaussSum t N ω|)
          atTop := by
    filter_upwards [ae_tendsto_partialGaussSum ht] with ω hω
    have hc : Continuous fun x : ℝ ↦ ENNReal.ofReal |x - partialGaussSum t N ω| :=
      ENNReal.continuous_ofReal.comp (continuous_abs.comp (continuous_id.sub continuous_const))
    exact ((hc.tendsto _).comp hω).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' fun M ↦ ?_).trans ?_
  · exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_partialGaussSum t M).sub (measurable_partialGaussSum t N)))).aemeasurable
  refine liminf_le_of_frequently_le' ((eventually_ge_atTop N).frequently.mono fun M hM ↦ ?_)
  have hi : Integrable (fun ω ↦ |partialGaussSum t M ω - partialGaussSum t N ω|)
      GeometricBorell.gaussianSeq :=
    ((integrable_partialGaussSum t M).sub (integrable_partialGaussSum t N)).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_abs_partialGaussSum_sub_le ht hM)

/-- `G_t` is integrable for `t ∈ ℓ²`. -/
theorem integrable_gaussSeries {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) :
    Integrable (gaussSeries t) GeometricBorell.gaussianSeq := by
  refine ⟨(measurable_gaussSeries t).aestronglyMeasurable, ?_⟩
  have h := lintegral_abs_gaussSeries_sub_le ht 0
  simp only [partialGaussSum, range_zero, sum_empty, sub_zero] at h
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs]
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- `E |G_t − S_N(t)| ≤ (∑_{i ≥ N} tᵢ²)^{1/2}`. -/
theorem integral_abs_gaussSeries_sub_le {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) (N : ℕ) :
    ∫ ω, |gaussSeries t ω - partialGaussSum t N ω| ∂GeometricBorell.gaussianSeq ≤
      √(tailSq t N) := by
  have hi : Integrable (fun ω ↦ |gaussSeries t ω - partialGaussSum t N ω|)
      GeometricBorell.gaussianSeq :=
    ((integrable_gaussSeries ht).sub (integrable_partialGaussSum t N)).abs
  have h := lintegral_abs_gaussSeries_sub_le ht N
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ abs_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 h

/-! ### Identification of `g(T)` -/

private theorem abs_sup'_sub_sup'_le_sum' {τ : Type*} (F : Finset τ) (hF : F.Nonempty)
    (f g : τ → ℝ) : |F.sup' hF f - F.sup' hF g| ≤ ∑ t ∈ F, |f t - g t| := by
  have key : ∀ f g : τ → ℝ, F.sup' hF f ≤ F.sup' hF g + ∑ t ∈ F, |f t - g t| := by
    intro f g
    refine Finset.sup'_le _ _ fun t ht ↦ ?_
    have h1 := Finset.le_sup' g ht
    have h2 : |f t - g t| ≤ ∑ s ∈ F, |f s - g s| :=
      Finset.single_le_sum (f := fun s ↦ |f s - g s|) (fun s _ ↦ abs_nonneg _) ht
    linarith [le_abs_self (f t - g t)]
  rw [abs_le]
  have h1 := key f g
  have h2 := key g f
  simp_rw [abs_sub_comm (g _)] at h2
  constructor <;> linarith

private theorem finSupMean_gauss_mono' {n : ℕ} {F G : Finset (Fin n → ℝ)} (hFG : F ⊆ G) :
    finSupMean (stdGaussianPi n) gaussProc F ≤ finSupMean (stdGaussianPi n) gaussProc G := by
  by_cases hF : F.Nonempty
  · have hG : G.Nonempty := hF.mono hFG
    simp only [finSupMean, hF, hG, ↓reduceDIte]
    exact integral_mono (integrable_supLin integrable_coord hF)
      (integrable_supLin integrable_coord hG) fun g ↦ Finset.sup'_mono _ hFG hF
  · simp only [finSupMean, hF, ↓reduceDIte]; exact finSupMean_gauss_nonneg G

private theorem gaussianG_coe_finset' {n : ℕ} (F : Finset (Fin n → ℝ)) :
    gaussianG (F : Set (Fin n → ℝ)) =
      ENNReal.ofReal (finSupMean (stdGaussianPi n) gaussProc F) := by
  apply le_antisymm
  · exact iSup₂_le fun G hG ↦
      ENNReal.ofReal_le_ofReal (finSupMean_gauss_mono' (Finset.coe_subset.mp hG))
  · exact le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ))
      (_ : (G : Set (Fin n → ℝ)) ⊆ (F : Set (Fin n → ℝ))) ↦
      ENNReal.ofReal (finSupMean (stdGaussianPi n) gaussProc G)) F subset_rfl le_rfl

/-- `E max_{t ∈ F} G_t` for a finite set `F` of sequences (`0` for `F = ∅`). -/
noncomputable def gaussSeriesSupMean (F : Finset (ℕ → ℝ)) : ℝ :=
  if h : F.Nonempty then
    ∫ ω, F.sup' h (fun t ↦ gaussSeries t ω) ∂GeometricBorell.gaussianSeq else 0

private theorem measurable_sup'_fun {Ω : Type*} [MeasurableSpace Ω] {F : Finset (ℕ → ℝ)}
    (hF : F.Nonempty) {X : (ℕ → ℝ) → Ω → ℝ} (hX : ∀ t, Measurable (X t)) :
    Measurable fun ω ↦ F.sup' hF (fun t ↦ X t ω) := by
  have h := Finset.measurable_sup' hF (f := fun t ω ↦ X t ω) fun t _ ↦ hX t
  convert h using 1
  funext ω
  rw [Finset.sup'_apply]

/-- `E max_{t ∈ F} S_N(t)` is the finite-dimensional `E max_{s ∈ F_{<N}} ∑_{i < N} sᵢ gᵢ`. -/
theorem integral_sup'_partialGaussSum (F : Finset (ℕ → ℝ)) (hF : F.Nonempty) (N : ℕ) :
    ∫ ω, F.sup' hF (fun t ↦ partialGaussSum t N ω) ∂GeometricBorell.gaussianSeq =
      finSupMean (stdGaussianPi N) gaussProc (F.image (seqTrunc N)) := by
  classical
  simp only [finSupMean, hF.image, ↓reduceDIte]
  simp_rw [Finset.sup'_image, partialGaussSum_eq]
  exact integral_comp_firstCoords N (φ := fun g ↦ F.sup' hF (fun s ↦ gaussProc (seqTrunc N s) g))
    (measurable_sup'_fun hF fun s ↦ by unfold gaussProc; fun_prop)

theorem integrable_sup'_partialGaussSum (F : Finset (ℕ → ℝ)) (hF : F.Nonempty) (N : ℕ) :
    Integrable (fun ω ↦ F.sup' hF (fun t ↦ partialGaussSum t N ω))
      GeometricBorell.gaussianSeq := by
  refine Integrable.mono' (g := fun ω ↦ ∑ t ∈ F, |partialGaussSum t N ω|)
    (integrable_finsetSum _ fun t _ ↦ (integrable_partialGaussSum t N).abs)
    (measurable_sup'_fun hF fun t ↦ measurable_partialGaussSum t N).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have h := abs_sup'_sub_sup'_le_sum' F hF (fun t ↦ partialGaussSum t N ω) (fun _ ↦ 0)
  simpa only [Finset.sup'_const, sub_zero, Real.norm_eq_abs] using h

theorem integrable_sup'_gaussSeries {F : Finset (ℕ → ℝ)} (hF : F.Nonempty)
    (hT : ∀ t ∈ F, Summable fun i ↦ t i ^ 2) :
    Integrable (fun ω ↦ F.sup' hF (fun t ↦ gaussSeries t ω)) GeometricBorell.gaussianSeq := by
  refine Integrable.mono' (g := fun ω ↦ ∑ t ∈ F, |gaussSeries t ω|)
    (integrable_finsetSum _ fun t ht ↦ (integrable_gaussSeries (hT t ht)).abs)
    (measurable_sup'_fun hF measurable_gaussSeries).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have h := abs_sup'_sub_sup'_le_sum' F hF (fun t ↦ gaussSeries t ω) (fun _ ↦ 0)
  simpa only [Finset.sup'_const, sub_zero, Real.norm_eq_abs] using h

/-- `E max_{t ∈ F} S_N(t) → E max_{t ∈ F} G_t` as `N → ∞`, for a finite nonempty `F ⊆ ℓ²`. -/
theorem tendsto_integral_sup'_partialGaussSum {F : Finset (ℕ → ℝ)} (hF : F.Nonempty)
    (hT : ∀ t ∈ F, Summable fun i ↦ t i ^ 2) :
    Tendsto (fun N ↦ ∫ ω, F.sup' hF (fun t ↦ partialGaussSum t N ω)
      ∂GeometricBorell.gaussianSeq) atTop (𝓝 (gaussSeriesSupMean F)) := by
  simp only [gaussSeriesSupMean, hF, ↓reduceDIte]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun N ↦ ∑ t ∈ F, √(tailSq t N)) atTop (𝓝 0) := by
    have := tendsto_finsetSum F fun t ht ↦
      ((Real.continuous_sqrt.tendsto 0).comp (tendsto_tailSq (hT t ht)))
    simpa only [Function.comp_def, Real.sqrt_zero, sum_const_zero] using this
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbound
  rw [Real.norm_eq_abs, ← integral_sub (integrable_sup'_partialGaussSum F hF N)
    (integrable_sup'_gaussSeries hF hT)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |F.sup' hF (fun t ↦ partialGaussSum t N ω) - F.sup' hF (fun t ↦ gaussSeries t ω)|
        ∂GeometricBorell.gaussianSeq
      ≤ ∫ ω, ∑ t ∈ F, |gaussSeries t ω - partialGaussSum t N ω|
          ∂GeometricBorell.gaussianSeq := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_finsetSum _ fun t ht ↦
            ((integrable_gaussSeries (hT t ht)).sub (integrable_partialGaussSum t N)).abs)
          (ae_of_all _ fun ω ↦ ?_)
        have h := abs_sup'_sub_sup'_le_sum' F hF (fun t ↦ partialGaussSum t N ω)
          (fun t ↦ gaussSeries t ω)
        simp_rw [abs_sub_comm (partialGaussSum _ N ω)] at h
        exact h
    _ = ∑ t ∈ F, ∫ ω, |gaussSeries t ω - partialGaussSum t N ω| ∂GeometricBorell.gaussianSeq :=
        integral_finsetSum _ fun t ht ↦
          ((integrable_gaussSeries (hT t ht)).sub (integrable_partialGaussSum t N)).abs
    _ ≤ ∑ t ∈ F, √(tailSq t N) :=
        Finset.sum_le_sum fun t ht ↦ integral_abs_gaussSeries_sub_le (hT t ht) N

/-- `N ↦ E max_{t ∈ F} S_N(t)` is nondecreasing ([BL14], display (4), p. 1175, for Gaussian
sums). -/
theorem integral_sup'_partialGaussSum_mono (F : Finset (ℕ → ℝ)) (hF : F.Nonempty) :
    Monotone fun N ↦ ∫ ω, F.sup' hF (fun t ↦ partialGaussSum t N ω)
      ∂GeometricBorell.gaussianSeq := by
  classical
  intro N M hNM
  simp only [integral_sup'_partialGaussSum]
  have h := gaussianG_seqTrunc_mono hNM (F : Set (ℕ → ℝ))
  rw [← Finset.coe_image, ← Finset.coe_image, gaussianG_coe_finset', gaussianG_coe_finset',
    ENNReal.ofReal_le_ofReal_iff (finSupMean_gauss_nonneg _)] at h
  exact h

/-- **Identification of `g(T)` with the series definition** ([BL14], pp. 1167–1169): for
`T ⊆ ℓ²(ℕ)`, the truncation-based `g(T) = sup_N E sup_{t ∈ T} ∑_{i < N} tᵢ gᵢ` equals
`sup_{F ⊆ T finite} E max_{t ∈ F} G_t`, where `G_t = ∑ᵢ tᵢ gᵢ` is the almost surely
convergent series under `N(0, 1)^ℕ`. -/
theorem gaussianGSeq_eq_iSup_gaussSeriesSupMean {T : Set (ℕ → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    gaussianGSeq T =
      ⨆ (F : Finset (ℕ → ℝ)) (_ : (F : Set (ℕ → ℝ)) ⊆ T),
        ENNReal.ofReal (gaussSeriesSupMean F) := by
  classical
  apply le_antisymm
  · refine iSup_le fun N ↦ ?_
    simp only [gaussianG, expSup]
    refine iSup₂_le fun G hG ↦ ?_
    obtain ⟨F, hFT, rfl⟩ := Finset.subset_set_image_iff.1 hG
    by_cases hF : F.Nonempty
    · refine le_iSup₂_of_le F hFT (ENNReal.ofReal_le_ofReal ?_)
      rw [← integral_sup'_partialGaussSum F hF N]
      exact (integral_sup'_partialGaussSum_mono F hF).ge_of_tendsto
        (tendsto_integral_sup'_partialGaussSum hF fun t ht ↦ hT t (hFT ht)) N
    · rw [Finset.not_nonempty_iff_eq_empty.1 hF, Finset.image_empty]
      simp only [finSupMean, Finset.not_nonempty_empty, ↓reduceDIte, ENNReal.ofReal_zero]
      exact zero_le
  · refine iSup₂_le fun F hFT ↦ ?_
    by_cases hF : F.Nonempty
    · refine le_of_tendsto' (ENNReal.tendsto_ofReal
        (tendsto_integral_sup'_partialGaussSum hF fun t ht ↦ hT t (hFT ht))) fun N ↦ ?_
      rw [integral_sup'_partialGaussSum F hF N]
      refine le_trans ?_ (le_iSup _ N)
      simp only [gaussianG, expSup]
      refine le_iSup₂_of_le (F.image (seqTrunc N)) ?_ le_rfl
      rw [Finset.coe_image]
      exact Set.image_mono hFT
    · simp only [gaussSeriesSupMean, hF, ↓reduceDIte, ENNReal.ofReal_zero]
      exact zero_le

/-- The index-set form for `I = ℕ`: `gaussianGIndex T` (finite coordinate sets) equals the
series-based `sup_{F ⊆ T finite} E max_{t ∈ F} G_t` for `T ⊆ ℓ²(ℕ)`. -/
theorem gaussianGIndex_eq_iSup_gaussSeriesSupMean {T : Set (ℕ → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    gaussianGIndex T =
      ⨆ (F : Finset (ℕ → ℝ)) (_ : (F : Set (ℕ → ℝ)) ⊆ T),
        ENNReal.ofReal (gaussSeriesSupMean F) := by
  rw [gaussianGIndex_eq_gaussianGSeq, gaussianGSeq_eq_iSup_gaussSeriesSupMean hT]

/-! ### Non-vacuity -/

/-- For `tᵢ = 1/(i + 1)` the series `∑ᵢ tᵢ gᵢ` converges almost surely, while it is not
absolutely convergent at the point `gᵢ = 1` for all `i` (`t ∉ ℓ¹`). -/
theorem gaussSeries_harmonicSeq :
    (∀ᵐ ω ∂GeometricBorell.gaussianSeq, Tendsto (fun N ↦ partialGaussSum harmonicSeq N ω)
      atTop (𝓝 (gaussSeries harmonicSeq ω))) ∧
    ¬ Summable fun i ↦ harmonicSeq i * (fun _ ↦ (1 : ℝ)) i := by
  refine ⟨ae_tendsto_partialGaussSum summable_harmonicSeq_sq, fun hs ↦ ?_⟩
  exact not_summable_harmonicSeq (by simpa using hs)

/-- Non-vacuity of `gaussianGSeq_eq_iSup_gaussSeriesSupMean`: for `T = {t, −t}` with
`tᵢ = 1/(i + 1)`, the hypothesis `T ⊆ ℓ²` holds although `T ⊄ ℓ¹`. -/
theorem gaussianGSeq_eq_iSup_gaussSeriesSupMean_harmonicSeq :
    (∀ t ∈ ({harmonicSeq, -harmonicSeq} : Set (ℕ → ℝ)), Summable fun i ↦ t i ^ 2) ∧
    ¬ Summable harmonicSeq ∧
    gaussianGSeq {harmonicSeq, -harmonicSeq} =
      ⨆ (F : Finset (ℕ → ℝ)) (_ : (F : Set (ℕ → ℝ)) ⊆ {harmonicSeq, -harmonicSeq}),
        ENNReal.ofReal (gaussSeriesSupMean F) := by
  have hT : ∀ t ∈ ({harmonicSeq, -harmonicSeq} : Set (ℕ → ℝ)), Summable fun i ↦ t i ^ 2 := by
    intro t ht
    rcases ht with rfl | rfl
    · exact summable_harmonicSeq_sq
    · simpa only [Pi.neg_apply, neg_sq] using summable_harmonicSeq_sq
  exact ⟨hT, not_summable_harmonicSeq, gaussianGSeq_eq_iSup_gaussSeriesSupMean hT⟩

end EmpiricalProcess.BednorzLatala
