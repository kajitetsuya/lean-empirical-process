/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaIndex
import EmpiricalProcess.Literature.BernoulliConcentrationInfinite
import EmpiricalProcess.Donsker.Rademacher
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.PSeries

/-!
# Bernoulli processes on a countable coordinate set: the series definition

For the coordinate set `I = ℕ`, the Bernoulli process of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

is `X_t = ∑ᵢ tᵢ εᵢ` (`t ∈ ℓ²`), the series being almost surely convergent for an i.i.d.
symmetric sign sequence `(εᵢ)` (p. 1168), and `b(T) = E sup_{t ∈ T} X_t`, with the convention
`E sup_{t ∈ T} X_t = sup_{F ⊆ T finite} E max_{t ∈ F} X_t` (p. 1167). This file constructs the
sign sequence on the canonical space `{−1, 1}^ℕ` with the infinite product law, proves the
almost sure convergence, and identifies the series-based `b(T)` with the truncation-based
`bernoulliBSeq T = sup_N E sup_{t ∈ T} ∑_{i < N} tᵢ εᵢ` used for the Bernoulli conjecture on
`ℕ` (and so with `bernoulliBIndex T`). It also proves the median form of Theorem 2.5 (p. 1176)
for a countable index family on the coordinate set `ℕ`.

## Main declarations

* `signSeqMeasure`, `partialSignSum`, `signSeries`: the law of `(εᵢ)`, the partial sums
  `S_N(t) = ∑_{i < N} tᵢ εᵢ`, and the series `X_t`.
* `martingale_partialSignSum`, `ae_tendsto_partialSignSum`: the partial sums form a martingale
  for the coordinate filtration; for `t ∈ ℓ²` they converge almost surely to `X_t`.
* `integral_abs_signSeries_sub_le`: `E |X_t − S_N(t)| ≤ (∑_{i ≥ N} tᵢ²)^{1/2}`.
* `tendsto_integral_sup'_partialSignSum`: `E max_{t ∈ F} S_N(t) → E max_{t ∈ F} X_t`.
* `bernoulliBSeq_eq_iSup_seriesSupMean`, `bernoulliBIndex_eq_iSup_seriesSupMean`:
  **identification of `b(T)`**: for `T ⊆ ℓ²(ℕ)`, the truncation-based `b(T)` equals the
  series-based `sup_{F ⊆ T finite} E max_{t ∈ F} X_t`.
* `measureReal_seriesShiftedSup_two_level`: `P(S ≤ k) · P(S ≥ k + u) ≤ exp(−u²/(16σ²))` for
  `S = sup_t (aₜ + X_{y_t})` over a countable family with `‖y_t‖₂ ≤ σ` and `S` almost surely
  finite.
* `measureReal_abs_seriesShiftedSup_sub_median_le`: **Theorem 2.5** (p. 1176), median form
  with the paper's constant, `P(|S − m| ≥ u) ≤ 4 exp(−u²/(16σ²))`, for a countable family.
* Non-vacuity: `signSeries_harmonicSeq` (`tᵢ = 1/(i + 1)`: almost sure convergence, absolute
  convergence nowhere), `bernoulliBSeq_eq_iSup_seriesSupMean_harmonicSeq` (`T = {t, −t}`,
  `T ⊆ ℓ²`, `T ⊄ ℓ¹`), `measureReal_abs_seriesShiftedSup_harmonic` (an infinite family whose
  supremum is attained nowhere).

## Method

Almost sure convergence: the partial sums are a martingale for the filtration of the first
coordinates (`∫_A εₖ = 0` for an event `A` determined by `ε₀, …, ε_{k−1}`, by flipping the
`k`-th sign), bounded in `L¹` by `‖t‖₂`; Doob's convergence theorem applies. The `L¹` rate
follows from Fatou's lemma and `E (S_M − S_N)² = ∑_{N ≤ i < M} tᵢ²`. For the identification,
`N ↦ E max_F S_N` is nondecreasing (display (4) of [BL14], p. 1175) and converges to
`E max_F X_t`. For the median form, the two-level inequality for finite families and finite
truncations (`fintypeAvg_ite_shiftedSup_le_mul_fintypeAvg_ite_ge_le`, with Maurey's cost
`|x − y|²/16`) passes to `S_F = max_{t ∈ F} (aₜ + X_{y_t})` by convergence in probability with a
slack `δ`, and to `S` by continuity from below along an exhausting sequence of finite families;
`δ → 0` removes the slack.

## Deviations from [BL14]

* The countable coordinate set is `ℕ` with its order (the paper allows any countable `I`; the
  series is summed along `0, 1, 2, …`). The index family in the median form is countable (the
  paper allows any `T ⊆ ℓ²(I)` with `|S| < ∞` almost surely, leaving measurability implicit);
  probabilities of the events `{S ≤ k}` are outer measures, so no measurability of `S` is
  assumed.
* A median is any `m` with `P(S ≥ m) ≥ 1/2` and `P(S ≤ m) ≥ 1/2`; `σ > 0`, `u ≥ 0`.
* The integrability, Laplace-transform and mean-centred forms of Theorem 2.5 on `ℕ` are in
  `EmpiricalProcess.Literature.BednorzLatalaSeriesLaplace` (for finitely many coordinates see
  `EmpiricalProcess.Literature.BernoulliConcentrationInfinite`).
-/

namespace EmpiricalProcess.BednorzLatala

open Finset Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- The law of a Bernoulli sequence `(εᵢ)_{i ∈ ℕ}`: the infinite product of uniform laws on
`Bool` (`εᵢ = boolSign (ωᵢ)`). -/
noncomputable def signSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ boolUniform

instance : IsProbabilityMeasure signSeqMeasure := by
  unfold signSeqMeasure; infer_instance

/-- The first `N` signs `(ω₀, …, ω_{N−1})` of a sign sequence. -/
def firstSigns (N : ℕ) (ω : ℕ → Bool) : Fin N → Bool := fun i ↦ ω i

/-- The partial sum `S_N(t) = ∑_{i < N} tᵢ εᵢ`. -/
def partialSignSum (t : ℕ → ℝ) (N : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ i ∈ range N, t i * boolSign (ω i)

/-- The sign series `X_t = ∑ᵢ tᵢ εᵢ`, the limit of the partial sums `S_N(t)` (`limUnder`; it is
the almost sure limit for `t ∈ ℓ²`, `ae_tendsto_partialSignSum`). -/
noncomputable def signSeries (t : ℕ → ℝ) (ω : ℕ → Bool) : ℝ :=
  limUnder atTop fun N ↦ partialSignSum t N ω

theorem measurable_firstSigns (N : ℕ) : Measurable (firstSigns N) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)

/-- The first `N` signs of a Bernoulli sequence are uniform on `{−1, 1}ᴺ`. -/
theorem measurePreserving_firstSigns (N : ℕ) :
    MeasurePreserving (firstSigns N) signSeqMeasure (rademacherMeasure N) := by
  refine ⟨measurable_firstSigns N, ?_⟩
  rw [rademacherMeasure_eq_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_firstSigns N) (MeasurableSet.univ_pi hs)]
  classical
  set s' : ℕ → Set Bool := fun i ↦ if h : i < N then s ⟨i, h⟩ else Set.univ with hs'
  have hpre : firstSigns N ⁻¹' Set.univ.pi s = ((range N : Finset ℕ) : Set ℕ).pi s' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, coe_range, Set.mem_Iio, hs',
      firstSigns]
    constructor
    · intro h i hi
      simpa [hi] using h ⟨i, hi⟩
    · intro h i
      simpa [i.isLt] using h i i.isLt
  rw [hpre, signSeqMeasure, Measure.infinitePi_pi _ (fun i _ ↦ by
    simp only [hs']; split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ)]
  rw [Finset.prod_range fun i ↦ boolUniform (s' i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [hs', i.isLt]

/-- `E φ(ε₀, …, ε_{N−1})` is the uniform average of `φ` over `{−1, 1}ᴺ`. -/
theorem integral_comp_firstSigns (N : ℕ) (φ : (Fin N → Bool) → ℝ) :
    ∫ ω, φ (firstSigns N ω) ∂signSeqMeasure = fintypeAvg φ := by
  have h := integral_map (μ := signSeqMeasure) (measurable_firstSigns N).aemeasurable
    (f := φ) (measurable_of_countable φ).aestronglyMeasurable
  rw [(measurePreserving_firstSigns N).map_eq] at h
  rw [← h, integral_rad]
  simp [fintypeAvg, Fintype.card_bool]

theorem integrable_comp_firstSigns (N : ℕ) (φ : (Fin N → Bool) → ℝ) :
    Integrable (fun ω ↦ φ (firstSigns N ω)) signSeqMeasure := by
  have : Integrable φ (signSeqMeasure.map (firstSigns N)) := by
    rw [(measurePreserving_firstSigns N).map_eq]; exact integrable_rad φ
  exact this.comp_measurable (measurable_firstSigns N)

/-- `S_N(t)` is the finite Bernoulli process of the truncation `t_{<N}` at the first `N`
signs. -/
theorem partialSignSum_eq (t : ℕ → ℝ) (N : ℕ) (ω : ℕ → Bool) :
    partialSignSum t N ω = bernoulliProc (seqTrunc N t) (firstSigns N ω) := by
  rw [partialSignSum, bernoulliProc, ← Fin.sum_univ_eq_sum_range (fun i ↦ t i * boolSign (ω i))]
  rfl

theorem integrable_partialSignSum (t : ℕ → ℝ) (N : ℕ) :
    Integrable (partialSignSum t N) signSeqMeasure := by
  simp_rw [funext (partialSignSum_eq t N)]
  exact integrable_comp_firstSigns N _

/-- `E S_N(t)² = ∑_{i < N} tᵢ²`. -/
theorem integral_partialSignSum_sq (t : ℕ → ℝ) (N : ℕ) :
    ∫ ω, partialSignSum t N ω ^ 2 ∂signSeqMeasure = ∑ i ∈ range N, t i ^ 2 := by
  simp_rw [partialSignSum_eq t N]
  rw [integral_comp_firstSigns N (fun e ↦ bernoulliProc (seqTrunc N t) e ^ 2), fintypeAvg,
    sum_bernoulliProc_sq, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ t i ^ 2) N

/-- `E |X| ≤ (E X²)^{1/2}` for uniform averages. -/
private theorem fintypeAvg_abs_le_sqrt {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    fintypeAvg (fun ω ↦ |X ω|) ≤ √(fintypeAvg fun ω ↦ X ω ^ 2) := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ fintypeAvg (fun ω ↦ |X ω|) :=
    mul_nonneg (inv_nonneg.2 hc.le) (sum_nonneg fun ω _ ↦ abs_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) (fun ω ↦ |X ω|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
  simp only [fintypeAvg]
  rw [mul_pow]
  calc (↑(Fintype.card Ω))⁻¹ ^ 2 * (∑ ω, |X ω|) ^ 2
      ≤ (↑(Fintype.card Ω))⁻¹ ^ 2 * (↑(Fintype.card Ω) * ∑ ω, X ω ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (↑(Fintype.card Ω))⁻¹ * ∑ ω, X ω ^ 2 := by field_simp

/-- `E |S_N(t)| ≤ (∑_{i < N} tᵢ²)^{1/2}`. -/
theorem integral_abs_partialSignSum_le (t : ℕ → ℝ) (N : ℕ) :
    ∫ ω, |partialSignSum t N ω| ∂signSeqMeasure ≤ √(∑ i ∈ range N, t i ^ 2) := by
  rw [← integral_partialSignSum_sq]
  simp_rw [partialSignSum_eq t N]
  rw [integral_comp_firstSigns N (fun e ↦ |bernoulliProc (seqTrunc N t) e|),
    integral_comp_firstSigns N (fun e ↦ bernoulliProc (seqTrunc N t) e ^ 2)]
  exact fintypeAvg_abs_le_sqrt _

/-- Flipping the `k`-th sign of a sign sequence. -/
def flipSeqCoord (k : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun j ↦ if j = k then !ω j else ω j

private theorem boolUniform_map_not : boolUniform.map (fun b ↦ !b) = boolUniform := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
  have : (fun b : Bool ↦ !b) ⁻¹' {b} = {!b} := by ext c; cases b <;> cases c <;> simp
  rw [this]
  simp [boolUniform]

/-- Flipping one sign preserves the law of a Bernoulli sequence. -/
theorem measurePreserving_flipSeqCoord (k : ℕ) :
    MeasurePreserving (flipSeqCoord k) signSeqMeasure signSeqMeasure := by
  set f : ℕ → Bool → Bool := fun j b ↦ if j = k then !b else b with hf
  have hfm : ∀ j, Measurable (f j) := fun j ↦ measurable_of_countable _
  have hflip : flipSeqCoord k = fun x j ↦ f j (x j) := rfl
  refine ⟨?_, ?_⟩
  · rw [hflip]
    exact measurable_pi_iff.mpr fun j ↦ (hfm j).comp (measurable_pi_apply j)
  · rw [hflip, signSeqMeasure, Measure.infinitePi_map_pi _ hfm]
    congr 1
    funext j
    by_cases hj : j = k
    · simp only [hf, hj, ite_true]
      exact boolUniform_map_not
    · simp only [hf, hj, ite_false]
      exact Measure.map_id

theorem measurable_boolSign_coord (k : ℕ) :
    Measurable fun ω : ℕ → Bool ↦ boolSign (ω k) :=
  (measurable_of_countable boolSign).comp (measurable_pi_apply k)

/-- The coordinate `ωᵢ` is measurable for the `σ`-algebra of the coordinates `≤ n` (`i ≤ n`). -/
theorem measurable_piLE_coord {n i : ℕ} (hi : i ≤ n) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ Bool) n] fun ω : ℕ → Bool ↦ ω i := by
  have h := (measurable_pi_apply (⟨i, Set.mem_Iic.2 hi⟩ : Set.Iic n)).comp
    (comap_measurable (m := MeasurableSpace.pi) (@Preorder.restrictLe ℕ _ (fun _ ↦ Bool) n))
  exact h

/-- For `k > i`, the sign `ε_k` has integral `0` on every event depending only on `ε_0, …, ε_i`. -/
theorem setIntegral_boolSign_eq_zero {i k : ℕ} (hik : i < k) {s : Set (ℕ → Bool)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Bool) i] s) :
    ∫ ω in s, boolSign (ω k) ∂signSeqMeasure = 0 := by
  have hsm : MeasurableSet s := Filtration.piLE.le i _ hs
  obtain ⟨A, -, rfl⟩ := hs
  have hres : ∀ ω, @Preorder.restrictLe ℕ _ (fun _ ↦ Bool) i (flipSeqCoord k ω) =
      Preorder.restrictLe i ω := by
    intro ω
    funext j
    have : (j : ℕ) ≠ k := fun h ↦ by have := Set.mem_Iic.1 j.2; omega
    simp [Preorder.restrictLe, flipSeqCoord, this]
  rw [← integral_indicator hsm]
  set g := (@Preorder.restrictLe ℕ _ (fun _ ↦ Bool) i ⁻¹' A).indicator
    fun ω : ℕ → Bool ↦ boolSign (ω k) with hg
  have hgm : Measurable g := (measurable_boolSign_coord k).indicator hsm
  have hmap := integral_map (μ := signSeqMeasure)
    (measurePreserving_flipSeqCoord k).measurable.aemeasurable (f := g) hgm.aestronglyMeasurable
  rw [(measurePreserving_flipSeqCoord k).map_eq] at hmap
  have hneg : ∀ ω, g (flipSeqCoord k ω) = -g ω := by
    intro ω
    have hmem : flipSeqCoord k ω ∈ @Preorder.restrictLe ℕ _ (fun _ ↦ Bool) i ⁻¹' A ↔
        ω ∈ @Preorder.restrictLe ℕ _ (fun _ ↦ Bool) i ⁻¹' A := by
      simp only [Set.mem_preimage, hres]
    by_cases hω : ω ∈ @Preorder.restrictLe ℕ _ (fun _ ↦ Bool) i ⁻¹' A
    · rw [hg, Set.indicator_of_mem (hmem.2 hω), Set.indicator_of_mem hω]
      simp only [flipSeqCoord, ite_true]
      cases ω k <;> simp [boolSign]
    · rw [hg, Set.indicator_of_notMem (fun h ↦ hω (hmem.1 h)), Set.indicator_of_notMem hω,
        neg_zero]
  simp_rw [hneg, integral_neg] at hmap
  linarith

/-- The partial sums `n ↦ ∑_{i ≤ n} tᵢ εᵢ` form a martingale for the coordinate filtration. -/
theorem martingale_partialSignSum (t : ℕ → ℝ) :
    Martingale (fun n ↦ partialSignSum t (n + 1)) (Filtration.piLE (X := fun _ : ℕ ↦ Bool))
      signSeqMeasure := by
  refine martingale_of_setIntegral_eq_succ (fun n ↦ ?_) (fun n ↦ integrable_partialSignSum t _)
    fun n s hs ↦ ?_
  · refine Measurable.stronglyMeasurable ?_
    exact Finset.measurable_sum _ fun i hi ↦ measurable_const.mul
      ((measurable_of_countable boolSign).comp
        (measurable_piLE_coord (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
  · have hsm : MeasurableSet s := Filtration.piLE.le n _ hs
    have hdiff : (fun ω ↦ partialSignSum t (n + 1 + 1) ω - partialSignSum t (n + 1) ω) =
        fun ω ↦ t (n + 1) * boolSign (ω (n + 1)) := by
      funext ω; simp [partialSignSum, Finset.sum_range_succ]
    have h := integral_sub (μ := signSeqMeasure.restrict s)
      (integrable_partialSignSum t (n + 1 + 1)).integrableOn
      (integrable_partialSignSum t (n + 1)).integrableOn
    rw [hdiff, integral_const_mul,
      setIntegral_boolSign_eq_zero (Nat.lt_succ_self n) hs, mul_zero] at h
    linarith

theorem measurable_partialSignSum (t : ℕ → ℝ) (N : ℕ) : Measurable (partialSignSum t N) := by
  have : partialSignSum t N = fun ω ↦ ∑ i ∈ range N, t i * boolSign (ω i) := rfl
  rw [this]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_boolSign_coord i).const_mul (t i)

/-- **The sign series converges almost surely** for `t ∈ ℓ²` ([BL14], p. 1168): the partial
sums are an `L¹`-bounded martingale (`E |S_N| ≤ ‖t‖₂`), so Doob's martingale convergence
theorem applies. -/
theorem ae_tendsto_partialSignSum {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) :
    ∀ᵐ ω ∂signSeqMeasure,
      Tendsto (fun N ↦ partialSignSum t N ω) atTop (𝓝 (signSeries t ω)) := by
  have hbdd : ∀ n, eLpNorm (partialSignSum t (n + 1)) 1 signSeqMeasure ≤
      ENNReal.ofReal √(∑' i, t i ^ 2) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_eNorm,
      ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_partialSignSum t _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [Real.norm_eq_abs]
    exact (integral_abs_partialSignSum_le t _).trans
      (Real.sqrt_le_sqrt (ht.sum_le_tsum _ (fun i _ ↦ sq_nonneg _)))
    all_goals exact (integrable_partialSignSum t _).aestronglyMeasurable
  filter_upwards [(martingale_partialSignSum t).submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le hbdd).trans_lt ENNReal.ofReal_lt_top)]
    with ω hω
  obtain ⟨c, hc⟩ := hω
  have h : Tendsto (fun N ↦ partialSignSum t N ω) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).1 hc
  rwa [signSeries, h.limUnder_eq]

/-- The tail `∑_{i ≥ N} tᵢ²`, written as `∑ᵢ tᵢ² − ∑_{i < N} tᵢ²`. -/
noncomputable def tailSq (t : ℕ → ℝ) (N : ℕ) : ℝ := ∑' i, t i ^ 2 - ∑ i ∈ range N, t i ^ 2

theorem tendsto_tailSq {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) :
    Tendsto (tailSq t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := ∑' i, t i ^ 2)).sub ht.hasSum.tendsto_sum_nat
  rw [sub_self] at h
  exact h

/-- `S_M(t) − S_N(t) = S_M(t 𝟙_{[N, ∞)})` for `N ≤ M`. -/
theorem partialSignSum_sub_partialSignSum {N M : ℕ} (h : N ≤ M) (t : ℕ → ℝ) (ω : ℕ → Bool) :
    partialSignSum t M ω - partialSignSum t N ω =
      partialSignSum (fun i ↦ if N ≤ i then t i else 0) M ω := by
  classical
  have hf : (range M).filter (fun i ↦ N ≤ i) = Ico N M := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  simp only [partialSignSum, ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf,
    ← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]

/-- `E |S_M(t) − S_N(t)| ≤ (∑_{i ≥ N} tᵢ²)^{1/2}` for `N ≤ M`. -/
theorem integral_abs_partialSignSum_sub_le {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2)
    {N M : ℕ} (h : N ≤ M) :
    ∫ ω, |partialSignSum t M ω - partialSignSum t N ω| ∂signSeqMeasure ≤ √(tailSq t N) := by
  classical
  simp_rw [partialSignSum_sub_partialSignSum h t]
  refine (integral_abs_partialSignSum_le _ M).trans (Real.sqrt_le_sqrt ?_)
  have hf : (range M).filter (fun i ↦ N ≤ i) = Ico N M := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  have hs : ∑ i ∈ range M, (if N ≤ i then t i else 0) ^ 2 = ∑ i ∈ Ico N M, t i ^ 2 := by
    simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf]
  rw [hs, tailSq, le_sub_iff_add_le, add_comm, Finset.sum_range_add_sum_Ico _ h]
  exact ht.sum_le_tsum _ (fun i _ ↦ sq_nonneg _)

/-- The `L¹` distance from the series to its partial sums: `E |X_t − S_N| ≤ (∑_{i ≥ N} tᵢ²)^{1/2}`
(Fatou's lemma along the almost sure convergence). -/
theorem lintegral_abs_signSeries_sub_le {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal |signSeries t ω - partialSignSum t N ω| ∂signSeqMeasure ≤
      ENNReal.ofReal √(tailSq t N) := by
  have hlim : ∀ᵐ ω ∂signSeqMeasure,
      ENNReal.ofReal |signSeries t ω - partialSignSum t N ω| =
        liminf (fun M ↦ ENNReal.ofReal |partialSignSum t M ω - partialSignSum t N ω|) atTop := by
    filter_upwards [ae_tendsto_partialSignSum ht] with ω hω
    have hc : Continuous fun x : ℝ ↦ ENNReal.ofReal |x - partialSignSum t N ω| :=
      ENNReal.continuous_ofReal.comp (continuous_abs.comp (continuous_id.sub continuous_const))
    exact ((hc.tendsto _).comp hω).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' fun M ↦ ?_).trans ?_
  · exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_partialSignSum t M).sub (measurable_partialSignSum t N)))).aemeasurable
  refine liminf_le_of_frequently_le' ((eventually_ge_atTop N).frequently.mono fun M hM ↦ ?_)
  have hi : Integrable (fun ω ↦ |partialSignSum t M ω - partialSignSum t N ω|)
      signSeqMeasure :=
    ((integrable_partialSignSum t M).sub (integrable_partialSignSum t N)).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_abs_partialSignSum_sub_le ht hM)

theorem aestronglyMeasurable_signSeries {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) :
    AEStronglyMeasurable (signSeries t) signSeqMeasure :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ (measurable_partialSignSum t N).aestronglyMeasurable) (ae_tendsto_partialSignSum ht)

/-- `X_t` is integrable for `t ∈ ℓ²`. -/
theorem integrable_signSeries {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) :
    Integrable (signSeries t) signSeqMeasure := by
  refine ⟨aestronglyMeasurable_signSeries ht, ?_⟩
  have h := lintegral_abs_signSeries_sub_le ht 0
  simp only [partialSignSum, range_zero, sum_empty, sub_zero] at h
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs]
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- `E |X_t − S_N(t)| ≤ (∑_{i ≥ N} tᵢ²)^{1/2}`. -/
theorem integral_abs_signSeries_sub_le {t : ℕ → ℝ} (ht : Summable fun i ↦ t i ^ 2) (N : ℕ) :
    ∫ ω, |signSeries t ω - partialSignSum t N ω| ∂signSeqMeasure ≤ √(tailSq t N) := by
  have hi : Integrable (fun ω ↦ |signSeries t ω - partialSignSum t N ω|) signSeqMeasure :=
    ((integrable_signSeries ht).sub (integrable_partialSignSum t N)).abs
  have h := lintegral_abs_signSeries_sub_le ht N
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ abs_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 h

private theorem sup'_le_sup'_add_sum_abs {τ : Type*} (F : Finset τ) (hF : F.Nonempty)
    (f g : τ → ℝ) : F.sup' hF f ≤ F.sup' hF g + ∑ t ∈ F, |f t - g t| := by
  refine Finset.sup'_le _ _ fun t ht ↦ ?_
  have h1 := Finset.le_sup' g ht
  have h2 : |f t - g t| ≤ ∑ s ∈ F, |f s - g s| :=
    Finset.single_le_sum (f := fun s ↦ |f s - g s|) (fun s _ ↦ abs_nonneg _) ht
  linarith [le_abs_self (f t - g t)]

/-- `|max_F f − max_F g| ≤ ∑_{t ∈ F} |f t − g t|`. -/
private theorem abs_sup'_sub_sup'_le {τ : Type*} (F : Finset τ) (hF : F.Nonempty)
    (f g : τ → ℝ) : |F.sup' hF f - F.sup' hF g| ≤ ∑ t ∈ F, |f t - g t| := by
  rw [abs_le]
  have h1 := sup'_le_sup'_add_sum_abs F hF f g
  have h2 := sup'_le_sup'_add_sum_abs F hF g f
  simp_rw [abs_sub_comm (g _)] at h2
  constructor <;> linarith

/-- `E max_{t ∈ F} X_t` for a finite set `F` of sequences, with `X_t` the sign series
(`0` for `F = ∅`). -/
noncomputable def seriesSupMean (F : Finset (ℕ → ℝ)) : ℝ :=
  if h : F.Nonempty then ∫ ω, F.sup' h (fun t ↦ signSeries t ω) ∂signSeqMeasure else 0

/-- `E max_{t ∈ F} S_N(t)` is the finite-dimensional `E max_{s ∈ F_{<N}} ∑_{i < N} sᵢ εᵢ`. -/
theorem integral_sup'_partialSignSum (F : Finset (ℕ → ℝ)) (hF : F.Nonempty) (N : ℕ) :
    ∫ ω, F.sup' hF (fun t ↦ partialSignSum t N ω) ∂signSeqMeasure =
      finSupMean (rademacherMeasure N) bernoulliProc (F.image (seqTrunc N)) := by
  classical
  simp only [finSupMean, hF.image, ↓reduceDIte]
  simp_rw [Finset.sup'_image, partialSignSum_eq]
  have h := integral_map (μ := signSeqMeasure) (measurable_firstSigns N).aemeasurable
    (f := fun e ↦ F.sup' hF ((fun s ↦ bernoulliProc s e) ∘ seqTrunc N))
    (measurable_of_countable _).aestronglyMeasurable
  rw [(measurePreserving_firstSigns N).map_eq] at h
  rw [h]
  rfl

theorem integrable_sup'_partialSignSum (F : Finset (ℕ → ℝ)) (hF : F.Nonempty) (N : ℕ) :
    Integrable (fun ω ↦ F.sup' hF (fun t ↦ partialSignSum t N ω)) signSeqMeasure := by
  simp_rw [partialSignSum_eq]
  exact integrable_comp_firstSigns N (fun e ↦ F.sup' hF fun t ↦ bernoulliProc (seqTrunc N t) e)

/-- `max_{t ∈ F} X_t` is integrable for a finite nonempty `F ⊆ ℓ²`. -/
theorem integrable_sup'_signSeries {F : Finset (ℕ → ℝ)} (hF : F.Nonempty)
    (hT : ∀ t ∈ F, Summable fun i ↦ t i ^ 2) :
    Integrable (fun ω ↦ F.sup' hF (fun t ↦ signSeries t ω)) signSeqMeasure := by
  have hm : AEStronglyMeasurable (F.sup' hF fun t ↦ signSeries t) signSeqMeasure :=
    Finset.sup'_induction hF (fun t ↦ signSeries t) (p := fun f ↦ AEStronglyMeasurable f _)
      (fun f hf g hg ↦ hf.sup hg) fun t ht ↦ aestronglyMeasurable_signSeries (hT t ht)
  have hm' : AEStronglyMeasurable (fun ω ↦ F.sup' hF (fun t ↦ signSeries t ω))
      signSeqMeasure := by
    convert hm using 1
    funext ω
    rw [Finset.sup'_apply]
  refine Integrable.mono' (g := fun ω ↦ ∑ t ∈ F, |signSeries t ω|)
    (integrable_finsetSum _ fun t ht ↦ (integrable_signSeries (hT t ht)).abs) hm'
    (ae_of_all _ fun ω ↦ ?_)
  have h := abs_sup'_sub_sup'_le F hF (fun t ↦ signSeries t ω) (fun _ ↦ 0)
  simpa only [Finset.sup'_const, sub_zero, Real.norm_eq_abs] using h

/-- `E max_{t ∈ F} S_N(t) → E max_{t ∈ F} X_t` as `N → ∞`, for a finite nonempty `F ⊆ ℓ²`. -/
theorem tendsto_integral_sup'_partialSignSum {F : Finset (ℕ → ℝ)} (hF : F.Nonempty)
    (hT : ∀ t ∈ F, Summable fun i ↦ t i ^ 2) :
    Tendsto (fun N ↦ ∫ ω, F.sup' hF (fun t ↦ partialSignSum t N ω) ∂signSeqMeasure) atTop
      (𝓝 (seriesSupMean F)) := by
  simp only [seriesSupMean, hF, ↓reduceDIte]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun N ↦ ∑ t ∈ F, √(tailSq t N)) atTop (𝓝 0) := by
    have := tendsto_finsetSum F fun t ht ↦
      ((Real.continuous_sqrt.tendsto 0).comp (tendsto_tailSq (hT t ht)))
    simpa only [Function.comp_def, Real.sqrt_zero, sum_const_zero] using this
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbound
  rw [Real.norm_eq_abs, ← integral_sub (integrable_sup'_partialSignSum F hF N)
    (integrable_sup'_signSeries hF hT)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |F.sup' hF (fun t ↦ partialSignSum t N ω) - F.sup' hF (fun t ↦ signSeries t ω)|
        ∂signSeqMeasure
      ≤ ∫ ω, ∑ t ∈ F, |signSeries t ω - partialSignSum t N ω| ∂signSeqMeasure := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_finsetSum _ fun t ht ↦
            ((integrable_signSeries (hT t ht)).sub (integrable_partialSignSum t N)).abs)
          (ae_of_all _ fun ω ↦ ?_)
        have h := abs_sup'_sub_sup'_le F hF (fun t ↦ partialSignSum t N ω)
          (fun t ↦ signSeries t ω)
        simp_rw [abs_sub_comm (partialSignSum _ N ω)] at h
        exact h
    _ = ∑ t ∈ F, ∫ ω, |signSeries t ω - partialSignSum t N ω| ∂signSeqMeasure :=
        integral_finsetSum _ fun t ht ↦
          ((integrable_signSeries (hT t ht)).sub (integrable_partialSignSum t N)).abs
    _ ≤ ∑ t ∈ F, √(tailSq t N) :=
        Finset.sum_le_sum fun t ht ↦ integral_abs_signSeries_sub_le (hT t ht) N

/-- `N ↦ E max_{t ∈ F} S_N(t)` is nondecreasing ([BL14], display (4), p. 1175). -/
theorem integral_sup'_partialSignSum_mono (F : Finset (ℕ → ℝ)) (hF : F.Nonempty) :
    Monotone fun N ↦ ∫ ω, F.sup' hF (fun t ↦ partialSignSum t N ω) ∂signSeqMeasure := by
  classical
  intro N M hNM
  simp only [integral_sup'_partialSignSum]
  have h := bernoulliB_seqTrunc_mono hNM (F : Set (ℕ → ℝ))
  rw [← Finset.coe_image, ← Finset.coe_image, bernoulliB_coe_finset, bernoulliB_coe_finset,
    ENNReal.ofReal_le_ofReal_iff (finSupMean_rad_nonneg _)] at h
  exact h

/-- **Identification of `b(T)` with the series definition** ([BL14], p. 1168): for
`T ⊆ ℓ²(ℕ)`, the truncation-based `b(T) = sup_N E sup_{t ∈ T} ∑_{i < N} tᵢ εᵢ` equals
`sup_{F ⊆ T finite} E max_{t ∈ F} X_t`, where `X_t = ∑ᵢ tᵢ εᵢ` is the almost surely convergent
series under the infinite product of sign laws. -/
theorem bernoulliBSeq_eq_iSup_seriesSupMean {T : Set (ℕ → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    bernoulliBSeq T =
      ⨆ (F : Finset (ℕ → ℝ)) (_ : (F : Set (ℕ → ℝ)) ⊆ T), ENNReal.ofReal (seriesSupMean F) := by
  classical
  apply le_antisymm
  · refine iSup_le fun N ↦ ?_
    simp only [bernoulliB, expSup]
    refine iSup₂_le fun G hG ↦ ?_
    obtain ⟨F, hFT, rfl⟩ := Finset.subset_set_image_iff.1 hG
    by_cases hF : F.Nonempty
    · refine le_iSup₂_of_le F hFT (ENNReal.ofReal_le_ofReal ?_)
      rw [← integral_sup'_partialSignSum F hF N]
      exact (integral_sup'_partialSignSum_mono F hF).ge_of_tendsto
        (tendsto_integral_sup'_partialSignSum hF fun t ht ↦ hT t (hFT ht)) N
    · rw [Finset.not_nonempty_iff_eq_empty.1 hF, Finset.image_empty]
      simp only [finSupMean, Finset.not_nonempty_empty, ↓reduceDIte, ENNReal.ofReal_zero]
      exact zero_le
  · refine iSup₂_le fun F hFT ↦ ?_
    by_cases hF : F.Nonempty
    · refine le_of_tendsto' (ENNReal.tendsto_ofReal
        (tendsto_integral_sup'_partialSignSum hF fun t ht ↦ hT t (hFT ht))) fun N ↦ ?_
      rw [integral_sup'_partialSignSum F hF N]
      refine le_trans ?_ (le_iSup _ N)
      simp only [bernoulliB, expSup]
      refine le_iSup₂_of_le (F.image (seqTrunc N)) ?_ le_rfl
      rw [Finset.coe_image]
      exact Set.image_mono hFT
    · simp only [seriesSupMean, hF, ↓reduceDIte, ENNReal.ofReal_zero]
      exact zero_le

/-- The index-set form for `I = ℕ`: `bernoulliBIndex T` (finite coordinate sets) equals the
series-based `sup_{F ⊆ T finite} E max_{t ∈ F} X_t` for `T ⊆ ℓ²(ℕ)`. -/
theorem bernoulliBIndex_eq_iSup_seriesSupMean {T : Set (ℕ → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    bernoulliBIndex T =
      ⨆ (F : Finset (ℕ → ℝ)) (_ : (F : Set (ℕ → ℝ)) ⊆ T), ENNReal.ofReal (seriesSupMean F) := by
  rw [bernoulliBIndex_eq_bernoulliBSeq, bernoulliBSeq_eq_iSup_seriesSupMean hT]

/-! ### Non-vacuity: a conditionally convergent sign series -/

/-- The sequence `tᵢ = 1/(i + 1)`, in `ℓ²(ℕ)` but not in `ℓ¹(ℕ)`. -/
noncomputable def harmonicSeq (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem summable_harmonicSeq_sq : Summable fun i ↦ harmonicSeq i ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  refine h.congr fun i ↦ ?_
  simp only [harmonicSeq, div_pow, one_pow]
  push_cast
  rfl

theorem not_summable_harmonicSeq : ¬ Summable harmonicSeq := by
  intro hs
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (hs.congr fun i ↦ ?_))
  simp [harmonicSeq]

/-- For `tᵢ = 1/(i + 1)` the series `∑ᵢ tᵢ εᵢ` converges almost surely, while for every sign
sequence it is not absolutely convergent. -/
theorem signSeries_harmonicSeq :
    (∀ᵐ ω ∂signSeqMeasure, Tendsto (fun N ↦ partialSignSum harmonicSeq N ω)
      atTop (𝓝 (signSeries harmonicSeq ω))) ∧
    ∀ ω : ℕ → Bool, ¬ Summable fun i ↦ harmonicSeq i * boolSign (ω i) := by
  refine ⟨ae_tendsto_partialSignSum summable_harmonicSeq_sq, fun ω hs ↦ ?_⟩
  refine not_summable_harmonicSeq (hs.abs.congr fun i ↦ ?_)
  rw [abs_mul, show |boolSign (ω i)| = 1 by cases ω i <;> simp [boolSign], mul_one,
    abs_of_pos (by simp only [harmonicSeq]; positivity)]

/-- Non-vacuity of `bernoulliBSeq_eq_iSup_seriesSupMean`: for `T = {t, −t}` with
`tᵢ = 1/(i + 1)`, the hypothesis `T ⊆ ℓ²` holds although `T ⊄ ℓ¹`. -/
theorem bernoulliBSeq_eq_iSup_seriesSupMean_harmonicSeq :
    (∀ t ∈ ({harmonicSeq, -harmonicSeq} : Set (ℕ → ℝ)), Summable fun i ↦ t i ^ 2) ∧
    ¬ Summable harmonicSeq ∧
    bernoulliBSeq {harmonicSeq, -harmonicSeq} =
      ⨆ (F : Finset (ℕ → ℝ)) (_ : (F : Set (ℕ → ℝ)) ⊆ {harmonicSeq, -harmonicSeq}),
        ENNReal.ofReal (seriesSupMean F) := by
  have hT : ∀ t ∈ ({harmonicSeq, -harmonicSeq} : Set (ℕ → ℝ)), Summable fun i ↦ t i ^ 2 := by
    intro t ht
    rcases ht with rfl | rfl
    · exact summable_harmonicSeq_sq
    · simpa only [Pi.neg_apply, neg_sq] using summable_harmonicSeq_sq
  exact ⟨hT, not_summable_harmonicSeq, bernoulliBSeq_eq_iSup_seriesSupMean hT⟩

section SeriesMedian

variable {τ : Type*}

private theorem measureReal_le_one' (s : Set (ℕ → Bool)) : signSeqMeasure.real s ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem measureReal_setOf_firstSigns (N : ℕ) (p : (Fin N → Bool) → Prop) [DecidablePred p] :
    signSeqMeasure.real {ω | p (firstSigns N ω)} =
      fintypeAvg (fun e ↦ if p e then (1 : ℝ) else 0) := by
  have hm : MeasurableSet {ω | p (firstSigns N ω)} :=
    measurable_firstSigns N (Set.toFinite {e | p e}).measurableSet
  rw [← integral_indicator_one hm, ← integral_comp_firstSigns N]
  congr 1
  funext ω
  simp [Set.indicator_apply]

/-- The two-level inequality for a finite family and a finite truncation:
`P(S_{F,N} ≤ k) · P(S_{F,N} ≥ k + u) ≤ exp(−u²/(16σ²))`, where
`S_{F,N} = max_{t ∈ F} (aₜ + ∑_{i < N} yₜᵢ εᵢ)`. -/
theorem measureReal_sup'_partialSignSum_two_level (a : τ → ℝ) (y : τ → ℕ → ℝ) (F : Finset τ)
    (hF : F.Nonempty) (N : ℕ) {σ u : ℝ} (k : ℝ) (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy : ∀ t ∈ F, ∑ i ∈ range N, y t i ^ 2 ≤ σ ^ 2) :
    signSeqMeasure.real {ω | F.sup' hF (fun t ↦ a t + partialSignSum (y t) N ω) ≤ k} *
      signSeqMeasure.real {ω | k + u ≤ F.sup' hF (fun t ↦ a t + partialSignSum (y t) N ω)} ≤
        exp (-u ^ 2 / (16 * σ ^ 2)) := by
  classical
  have hS : ∀ ω, F.sup' hF (fun t ↦ a t + partialSignSum (y t) N ω) =
      bernoulliShiftedSup F hF a (fun t ↦ seqTrunc N (y t)) (firstSigns N ω) := fun ω ↦ by
    simp only [partialSignSum_eq, bernoulliShiftedSup]
  simp_rw [hS]
  rw [measureReal_setOf_firstSigns N (fun e ↦ bernoulliShiftedSup F hF a
      (fun t ↦ seqTrunc N (y t)) e ≤ k),
    measureReal_setOf_firstSigns N (fun e ↦ k + u ≤ bernoulliShiftedSup F hF a
      (fun t ↦ seqTrunc N (y t)) e)]
  refine fintypeAvg_ite_shiftedSup_le_mul_fintypeAvg_ite_ge_le F hF a _ k hσ hu fun t ht ↦ ?_
  rw [show ∑ i, seqTrunc N (y t) i ^ 2 = ∑ i ∈ range N, y t i ^ 2 from
    Fin.sum_univ_eq_sum_range (fun i ↦ y t i ^ 2) N]
  exact hy t ht

/-- Removing a vanishing additive slack in the gap: if `P ≤ exp(−(u − δ)²/c)` for all small
`δ > 0`, then `P ≤ exp(−u²/c)`. -/
private theorem le_exp_of_forall_small {P u c : ℝ} (hu : 0 < u)
    (h : ∀ δ : ℝ, 0 < δ → δ < u → P ≤ exp (-(u - δ) ^ 2 / c)) : P ≤ exp (-u ^ 2 / c) := by
  have ht : Tendsto (fun δ : ℝ ↦ exp (-(u - δ) ^ 2 / c)) (𝓝[>] 0) (𝓝 (exp (-u ^ 2 / c))) := by
    have hc : Continuous fun δ : ℝ ↦ exp (-(u - δ) ^ 2 / c) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine ge_of_tendsto ht ?_
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < u := nhdsWithin_le_nhds (Iio_mem_nhds hu)
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδu hδ
  exact h δ hδ hδu

/-- The two-level inequality for a finite family and the series:
`P(S_F ≤ k) · P(S_F ≥ k + u) ≤ exp(−u²/(16σ²))`, where `S_F = max_{t ∈ F} (aₜ + Xₜ)` and
`Xₜ = ∑ᵢ yₜᵢ εᵢ`, if `‖y_t‖₂ ≤ σ` on `F`. -/
theorem measureReal_sup'_signSeries_two_level (a : τ → ℝ) (y : τ → ℕ → ℝ) (F : Finset τ)
    (hF : F.Nonempty) {σ u : ℝ} (k : ℝ) (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy2 : ∀ t ∈ F, Summable fun i ↦ y t i ^ 2) (hyσ : ∀ t ∈ F, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    signSeqMeasure.real {ω | F.sup' hF (fun t ↦ a t + signSeries (y t) ω) ≤ k} *
      signSeqMeasure.real {ω | k + u ≤ F.sup' hF (fun t ↦ a t + signSeries (y t) ω)} ≤
        exp (-u ^ 2 / (16 * σ ^ 2)) := by
  set SF : (ℕ → Bool) → ℝ := fun ω ↦ F.sup' hF (fun t ↦ a t + signSeries (y t) ω) with hSF
  set SN : ℕ → (ℕ → Bool) → ℝ :=
    fun N ω ↦ F.sup' hF (fun t ↦ a t + partialSignSum (y t) N ω) with hSN
  set P₁ := signSeqMeasure.real {ω | SF ω ≤ k}
  set P₂ := signSeqMeasure.real {ω | k + u ≤ SF ω}
  have hP₁ : 0 ≤ P₁ := measureReal_nonneg
  have hP₂ : 0 ≤ P₂ := measureReal_nonneg
  rcases hu.eq_or_lt with hu0 | hu0
  · subst hu0
    have h1 : P₁ ≤ 1 := measureReal_le_one' _
    have h2 : P₂ ≤ 1 := measureReal_le_one' _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      exp_zero]
    nlinarith
  -- almost sure convergence of the truncated maxima
  have hae : ∀ᵐ ω ∂signSeqMeasure, Tendsto (fun N ↦ SN N ω) atTop (𝓝 (SF ω)) := by
    have hall : ∀ᵐ ω ∂signSeqMeasure, ∀ t ∈ F,
        Tendsto (fun N ↦ partialSignSum (y t) N ω) atTop (𝓝 (signSeries (y t) ω)) :=
      (Filter.eventually_all_finset F).2 fun t ht ↦ ae_tendsto_partialSignSum (hy2 t ht)
    filter_upwards [hall] with ω hω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun N ↦ ∑ t ∈ F, |partialSignSum (y t) N ω - signSeries (y t) ω|)
        atTop (𝓝 0) := by
      have := tendsto_finsetSum F fun t ht ↦
        ((continuous_abs.tendsto 0).comp (tendsto_sub_nhds_zero_iff.2 (hω t ht)))
      simpa only [Function.comp_def, abs_zero, sum_const_zero] using this
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hb
    rw [Real.norm_eq_abs]
    have h := abs_sup'_sub_sup'_le F hF (fun t ↦ a t + partialSignSum (y t) N ω)
      (fun t ↦ a t + signSeries (y t) ω)
    simpa only [add_sub_add_left_eq_sub] using h
  have hmeas : ∀ N, AEStronglyMeasurable (SN N) signSeqMeasure := fun N ↦
    (Finset.measurable_sup' hF (f := fun t ω ↦ a t + partialSignSum (y t) N ω) fun t _ ↦
      measurable_const.add (measurable_partialSignSum (y t) N)).aestronglyMeasurable.congr
      (ae_of_all _ fun ω ↦ by simp [hSN, Finset.sup'_apply])
  have hinm := tendstoInMeasure_of_tendsto_ae hmeas hae
  refine le_exp_of_forall_small hu0 fun δ hδ hδu ↦ ?_
  set η := δ / 2 with hη
  have hη0 : 0 < η := by positivity
  set e : ℕ → ℝ := fun N ↦ signSeqMeasure.real {ω | η ≤ |SN N ω - SF ω|} with he
  have hset : ∀ N, {ω | ENNReal.ofReal η ≤ edist (SN N ω) (SF ω)} =
      {ω | η ≤ |SN N ω - SF ω|} := fun N ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  have hlim : Tendsto e atTop (𝓝 0) := by
    have h := hinm (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη0)
    simp_rw [hset] at h
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simp only [Function.comp_def, ENNReal.toReal_zero] at this
    exact this
  have hbound : ∀ N, P₁ * P₂ ≤ exp (-(u - δ) ^ 2 / (16 * σ ^ 2)) + 3 * e N := by
    intro N
    set q₁ := signSeqMeasure.real {ω | SN N ω ≤ k + η}
    set q₂ := signSeqMeasure.real {ω | k + η + (u - δ) ≤ SN N ω}
    have hq := measureReal_sup'_partialSignSum_two_level a y F hF N (k + η) hσ
      (sub_nonneg.2 hδu.le) fun t ht ↦
        ((hy2 t ht).sum_le_tsum _ fun i _ ↦ sq_nonneg _).trans (hyσ t ht)
    have h1 : P₁ ≤ q₁ + e N := by
      refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
      by_cases hc : η ≤ |SN N ω - SF ω|
      · exact Or.inr hc
      · left
        have hω' : SF ω ≤ k := hω
        have := (abs_lt.1 (not_le.1 hc)).2
        show SN N ω ≤ k + η
        linarith
    have h2 : P₂ ≤ q₂ + e N := by
      refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
      by_cases hc : η ≤ |SN N ω - SF ω|
      · exact Or.inr hc
      · left
        have hω' : k + u ≤ SF ω := hω
        have := (abs_lt.1 (not_le.1 hc)).1
        show k + η + (u - δ) ≤ SN N ω
        linarith
    have hq₁ : q₁ ≤ 1 := measureReal_le_one' _
    have hq₂ : q₂ ≤ 1 := measureReal_le_one' _
    have he1 : e N ≤ 1 := measureReal_le_one' _
    have he0 : 0 ≤ e N := measureReal_nonneg
    have hq₁0 : 0 ≤ q₁ := measureReal_nonneg
    have hq₂0 : 0 ≤ q₂ := measureReal_nonneg
    calc P₁ * P₂ ≤ (q₁ + e N) * (q₂ + e N) := mul_le_mul h1 h2 hP₂ (by linarith)
      _ = q₁ * q₂ + e N * (q₁ + q₂ + e N) := by ring
      _ ≤ exp (-(u - δ) ^ 2 / (16 * σ ^ 2)) + e N * 3 := by
          gcongr
          linarith
      _ = _ := by ring
  have ht : Tendsto (fun N ↦ exp (-(u - δ) ^ 2 / (16 * σ ^ 2)) + 3 * e N) atTop
      (𝓝 (exp (-(u - δ) ^ 2 / (16 * σ ^ 2)))) := by
    have := tendsto_const_nhds (x := exp (-(u - δ) ^ 2 / (16 * σ ^ 2))).add (hlim.const_mul 3)
    simpa only [mul_zero, add_zero] using this
  exact ge_of_tendsto' ht hbound

/-- `S(ω) = sup_{t} (aₜ + Xₜ(ω))` for an index family `t ↦ (aₜ, yₜ)`, with `Xₜ = ∑ᵢ yₜᵢ εᵢ` the
sign series (a real `iSup`: meaningful where the family is bounded above). -/
noncomputable def seriesShiftedSup (a : τ → ℝ) (y : τ → ℕ → ℝ) (ω : ℕ → Bool) : ℝ :=
  ⨆ t, a t + signSeries (y t) ω

/-- The two-level inequality for a countable family: if `‖y_t‖₂ ≤ σ` for all `t` and `S` is
almost surely finite, then `P(S ≤ k) · P(S ≥ k + u) ≤ exp(−u²/(16σ²))`. -/
theorem measureReal_seriesShiftedSup_two_level [Countable τ] [Nonempty τ] (a : τ → ℝ)
    (y : τ → ℕ → ℝ)
    (hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun t ↦ a t + signSeries (y t) ω))
    {σ u : ℝ} (k : ℝ) (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    signSeqMeasure.real {ω | seriesShiftedSup a y ω ≤ k} *
      signSeqMeasure.real {ω | k + u ≤ seriesShiftedSup a y ω} ≤
        exp (-u ^ 2 / (16 * σ ^ 2)) := by
  classical
  set S := seriesShiftedSup a y with hS
  set P₁ := signSeqMeasure.real {ω | S ω ≤ k}
  set P₂ := signSeqMeasure.real {ω | k + u ≤ S ω}
  have hP₁ : 0 ≤ P₁ := measureReal_nonneg
  have hP₂ : 0 ≤ P₂ := measureReal_nonneg
  rcases hu.eq_or_lt with hu0 | hu0
  · subst hu0
    have h1 : P₁ ≤ 1 := measureReal_le_one' _
    have h2 : P₂ ≤ 1 := measureReal_le_one' _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      exp_zero]
    nlinarith
  obtain ⟨g, hg⟩ := exists_surjective_nat τ
  set F : ℕ → Finset τ := fun j ↦ (range (j + 1)).image g with hFdef
  have hFne : ∀ j, (F j).Nonempty := fun j ↦ (Finset.nonempty_range_add_one).image g
  have hFmono : Monotone F := fun j j' hjj' ↦
    Finset.image_subset_image (Finset.range_subset_range.2 (by omega))
  set SF : ℕ → (ℕ → Bool) → ℝ :=
    fun j ω ↦ (F j).sup' (hFne j) (fun t ↦ a t + signSeries (y t) ω) with hSF
  refine le_exp_of_forall_small hu0 fun δ hδ hδu ↦ ?_
  set A : ℕ → Set (ℕ → Bool) := fun j ↦ {ω | k + (u - δ) ≤ SF j ω} with hA
  have hAmono : Monotone A := fun j j' hjj' ω hω ↦ by
    have hω' : k + (u - δ) ≤ SF j ω := hω
    show k + (u - δ) ≤ SF j' ω
    exact hω'.trans (Finset.sup'_mono _ (hFmono hjj') _)
  -- `P(S ≤ k) ≤ P(S_{F_j} ≤ k)`
  have h1 : ∀ j, P₁ ≤ signSeqMeasure.real {ω | SF j ω ≤ k} := fun j ↦ by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hbdd] with ω hω hωS
    have hωS' : S ω ≤ k := hωS
    show SF j ω ≤ k
    exact (Finset.sup'_le _ _ fun t _ ↦ le_ciSup hω t).trans hωS'
  -- `P(S ≥ k + u) ≤ P(⋃ⱼ Aⱼ)`
  have h2 : P₂ ≤ signSeqMeasure.real (⋃ j, A j) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hbdd] with ω hω hωS
    have hωS' : k + u ≤ S ω := hωS
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup (f := fun t ↦ a t + signSeries (y t) ω)
      (show S ω - δ < S ω by linarith)
    obtain ⟨j, rfl⟩ := hg t
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    show k + (u - δ) ≤ SF j ω
    have : a (g j) + signSeries (y (g j)) ω ≤ SF j ω :=
      Finset.le_sup' (fun t ↦ a t + signSeries (y t) ω)
        (Finset.mem_image_of_mem g (Finset.self_mem_range_succ j))
    linarith
  have hlim : Tendsto (fun j ↦ P₁ * signSeqMeasure.real (A j)) atTop
      (𝓝 (P₁ * signSeqMeasure.real (⋃ j, A j))) := by
    have h := tendsto_measure_iUnion_atTop (μ := signSeqMeasure) hAmono
    have := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    exact this.const_mul P₁
  have hbound : ∀ j, P₁ * signSeqMeasure.real (A j) ≤ exp (-(u - δ) ^ 2 / (16 * σ ^ 2)) :=
    fun j ↦ (mul_le_mul_of_nonneg_right (h1 j) measureReal_nonneg).trans
      (measureReal_sup'_signSeries_two_level a y (F j) (hFne j) k hσ (sub_nonneg.2 hδu.le)
        (fun t _ ↦ hy2 t) fun t _ ↦ hyσ t)
  exact (mul_le_mul_of_nonneg_left h2 hP₁).trans (le_of_tendsto' hlim hbound)

/-- **Theorem 2.5** of [BL14] (p. 1176), median form with the paper's constant, for a countable
index family and the countable coordinate set `ℕ`: if `‖y_t‖₂ ≤ σ` for all `t` (`σ > 0`) and
`S = sup_t (aₜ + ∑ᵢ yₜᵢ εᵢ)` is almost surely finite, then for every median `m` of `S`,
`P(|S − m| ≥ u) ≤ 4 exp(−u²/(16 σ²))` for `u ≥ 0`. -/
theorem measureReal_abs_seriesShiftedSup_sub_median_le [Countable τ] [Nonempty τ] (a : τ → ℝ)
    (y : τ → ℕ → ℝ)
    (hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun t ↦ a t + signSeries (y t) ω))
    {σ u m : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2)
    (hmed₁ : 1 / 2 ≤ signSeqMeasure.real {ω | m ≤ seriesShiftedSup a y ω})
    (hmed₂ : 1 / 2 ≤ signSeqMeasure.real {ω | seriesShiftedSup a y ω ≤ m}) :
    signSeqMeasure.real {ω | u ≤ |seriesShiftedSup a y ω - m|} ≤
      4 * exp (-u ^ 2 / (16 * σ ^ 2)) := by
  set S := seriesShiftedSup a y
  set E := exp (-u ^ 2 / (16 * σ ^ 2))
  have hU := measureReal_seriesShiftedSup_two_level a y hbdd m hσ hu hy2 hyσ
  have hU' : signSeqMeasure.real {ω | m + u ≤ S ω} ≤ 2 * E := by
    have h0 : 0 ≤ signSeqMeasure.real {ω | m + u ≤ S ω} := measureReal_nonneg
    nlinarith
  have hL := measureReal_seriesShiftedSup_two_level a y hbdd (m - u) hσ hu hy2 hyσ
  rw [sub_add_cancel] at hL
  have hL' : signSeqMeasure.real {ω | S ω ≤ m - u} ≤ 2 * E := by
    have h0 : 0 ≤ signSeqMeasure.real {ω | S ω ≤ m - u} := measureReal_nonneg
    nlinarith
  refine (measureReal_mono (s₂ := {ω | m + u ≤ S ω} ∪ {ω | S ω ≤ m - u}) fun ω hω ↦ ?_).trans
    ((measureReal_union_le _ _).trans (by linarith))
  have hω' : u ≤ |S ω - m| := hω
  rcases le_abs'.1 hω' with h | h
  · exact Or.inr (show S ω ≤ m - u by linarith)
  · exact Or.inl (show m + u ≤ S ω by linarith)

/-! ### Non-vacuity of the countable median form -/

/-- The unit sequence `e₀ = (1, 0, 0, …)`; its sign series is `ε₀`. -/
theorem signSeries_single_zero (ω : ℕ → Bool) :
    signSeries (Pi.single 0 1) ω = boolSign (ω 0) := by
  have h : ∀ N, 1 ≤ N → partialSignSum (Pi.single 0 1) N ω = boolSign (ω 0) := by
    intro N hN
    rw [partialSignSum, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_range.2 hN) h
  have ht : Tendsto (fun N ↦ partialSignSum (Pi.single 0 1) N ω) atTop
      (𝓝 (boolSign (ω 0))) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ (h N hN).symm)
  exact ht.limUnder_eq

/-- Non-vacuity of `measureReal_abs_seriesShiftedSup_sub_median_le` for an infinite family whose
supremum is attained nowhere: `τ = ℕ`, `aₖ = −1/(k + 1)`, `yₖ = e₀`, so `S = ε₀`; every
hypothesis is discharged (`σ = 1`, `m = 0` is a median with both half-probabilities `1/2`), and
at `u = 1` the event `|S| ≥ 1` has probability `1 ≤ 4 exp(−1/16)`. -/
theorem measureReal_abs_seriesShiftedSup_harmonic :
    signSeqMeasure.real {ω | (1 : ℝ) ≤ |seriesShiftedSup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1))
        (fun _ ↦ Pi.single 0 1) ω - 0|} = 1 ∧
    signSeqMeasure.real {ω | (1 : ℝ) ≤ |seriesShiftedSup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1))
        (fun _ ↦ Pi.single 0 1) ω - 0|} ≤ 4 * exp (-(1 : ℝ) ^ 2 / (16 * 1 ^ 2)) := by
  obtain ⟨h1, h2, h3, -⟩ := fintypeAvg_ite_abs_shiftedSup_sub_median_le_single_sign
  have hS : ∀ ω, seriesShiftedSup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ ↦ Pi.single 0 1) ω =
      bernoulliShiftedSup ({0} : Finset ℕ) (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1)
        (firstSigns 1 ω) := by
    intro ω
    have := (bernoulliShiftedISup_harmonic_eq (firstSigns 1 ω)).1
    simp only [seriesShiftedSup, signSeries_single_zero]
    rw [show (fun k : ℕ ↦ -1 / ((k : ℝ) + 1) + boolSign (ω 0)) =
      fun k : ℕ ↦ -1 / ((k : ℝ) + 1) + bernoulliProc (fun _ ↦ (1 : ℝ)) (firstSigns 1 ω) by
        funext k; simp [bernoulliProc, firstSigns]]
    rw [← bernoulliShiftedISup, this]
    simp [bernoulliShiftedSup, bernoulliProc, firstSigns]
  simp_rw [hS]
  rw [measureReal_setOf_firstSigns 1 (fun e ↦ (1 : ℝ) ≤ |bernoulliShiftedSup ({0} : Finset ℕ)
    (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e - 0|)]
  refine ⟨h3, ?_⟩
  have hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun k : ℕ ↦
      -1 / ((k : ℝ) + 1) + signSeries (Pi.single 0 1) ω) := ae_of_all _ fun ω ↦
    ⟨boolSign (ω 0), by
      rintro _ ⟨k, rfl⟩
      show -1 / ((k : ℝ) + 1) + signSeries (Pi.single 0 1) ω ≤ boolSign (ω 0)
      rw [signSeries_single_zero]
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      rw [neg_div]; linarith⟩
  have hsum : Summable fun i ↦ (Pi.single 0 1 : ℕ → ℝ) i ^ 2 := by
    refine summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_
    simp [Finset.mem_singleton.not.1 hi]
  have hnorm : ∑' i, (Pi.single 0 1 : ℕ → ℝ) i ^ 2 ≤ 1 ^ 2 := by
    rw [tsum_eq_single 0 fun i hi ↦ by simp [hi]]
    simp
  have hm₁ := measureReal_setOf_firstSigns 1 (fun e ↦ (0 : ℝ) ≤ bernoulliShiftedSup
    ({0} : Finset ℕ) (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e)
  have hm₂ := measureReal_setOf_firstSigns 1 (fun e ↦ bernoulliShiftedSup
    ({0} : Finset ℕ) (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e ≤ 0)
  have h := measureReal_abs_seriesShiftedSup_sub_median_le (fun k : ℕ ↦ -1 / ((k : ℝ) + 1))
    (fun _ ↦ Pi.single 0 1) hbdd (m := 0) one_pos zero_le_one (fun _ ↦ hsum) (fun _ ↦ hnorm)
    (by simp_rw [hS]; rw [hm₁, h1]) (by simp_rw [hS]; rw [hm₂, h2])
  simp_rw [hS] at h
  rwa [measureReal_setOf_firstSigns 1 (fun e ↦ (1 : ℝ) ≤ |bernoulliShiftedSup ({0} : Finset ℕ)
    (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e - 0|)] at h

end SeriesMedian

end EmpiricalProcess.BednorzLatala
