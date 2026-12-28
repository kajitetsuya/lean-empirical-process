/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BracketingMaximal
import DependentEmpiricalProcess.SequentialProcess
import EmpiricalProcess.Donsker.SequentialConverse

/-!
# Donsker theorems with bracketing for triangular arrays

The rows of the array are strictly stationary and absolutely regular, with a common mixing rate. The class has an envelope
that satisfies the condition of Doukhan, Massart, and Rio uniformly over the rows, and a finite bracketing integral for
the largest of their norms under the distributions of the rows.

* `exists_cells_forall_measure_le`: the oscillation within the cells of a finite partition is small for all large sample
  sizes, uniformly over the rows.
* `exists_weakConv_seqProcLInf_of_betaBracketing`: **the sequential empirical process of a triangular array**.
* `arrayProcLInf`, `exists_weakConv_arrayProcLInf_of_betaBracketing`: the empirical process at the end of the row. This
  needs no pointwise measurability of the class.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess LongRunVariance StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {𝒢 ℱ : ∀ n, ℕ → MeasurableSpace (Ω n)} {X : ∀ n, ℕ → Ω n → 𝒳} {b : ℕ → ℝ} {F : 𝒳 → ℝ} {𝓕 : Set (𝒳 → ℝ)}

/-- Finitely many functions below a uniform envelope have uniformly small tails. -/
theorem IsUniformEnvelope.exists_sum_setLIntegral_le {P : ι → Measure 𝒳} (hF : IsUniformEnvelope P b F) {κ : Type*}
    [Fintype κ] {w : κ → 𝒳 → ℝ} (hwF : ∀ k x, |w k x| ≤ F x) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, ∑ k, ∫⁻ u in Ioo 0 c, betaLength b u * normQuantile (P i) (w k) u ^ 2 ≤ ENNReal.ofReal τ := by
  obtain ⟨c, hc, h⟩ := hF.exists_small (show 0 < τ / (Fintype.card κ + 1) by positivity)
  refine ⟨c, hc, fun i => ?_⟩
  have h1 : ∀ k, ∫⁻ u in Ioo 0 c, betaLength b u * normQuantile (P i) (w k) u ^ 2 ≤
      ENNReal.ofReal (τ / (Fintype.card κ + 1)) := fun k => by
    refine (lintegral_mono fun u => ?_).trans (h i)
    have h2 : normQuantile (P i) (w k) u ≤ normQuantile (P i) F u := tailQuantile_mono_ae (.of_forall fun x => by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF.nonneg x)]
      exact ENNReal.ofReal_le_ofReal (hwF k x)) u
    gcongr
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **Asymptotic equicontinuity with bracketing, uniformly over the rows.** For all `x, η > 0` there are finitely many
cells such that, for all large sample sizes and all rows, the empirical process oscillates by more than `x` within a cell
with outer probability at most `η`. -/
theorem exists_cells_forall_measure_le (hX : ∀ n, IsAbsolutelyRegular (μ n) (𝒢 n) (ℱ n) (X n) b) (hb : Summable b)
    [Nonempty ι] (hPi : ∀ n i, (μ n).map (X n i) = (μ n).map (X n 0))
    (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hJ : betaBracketingIntegral (fun n => (μ n).map (X n 0)) b δ₀ 𝓕 ≠ ∞) {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ (m : ℕ) (cell : 𝓕 → Fin m) (n₀ : ℕ), ∀ k ≥ n₀, ∀ n,
      μ n {ω | ∃ f g : 𝓕, cell f = cell g ∧ x * √k < |centeredSum (μ n) (X n) k (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η := by
  have hP : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff ((hX n).measurable 0).aemeasurable).2 inferInstance
  have n₁ : ι := Classical.arbitrary ι
  have hlim := tendsto_bracketingIntegral_zero (adm := MeasurableBracket)
    (size := betaBracketSize (fun n => (μ n).map (X n 0)) b) hJ hδ₀
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (x * η / 3520) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨δ, hJδ, hδ⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  have hJr : (betaBracketingIntegral (fun n => (μ n).map (X n 0)) b δ 𝓕).toReal ≤ x * η / 3520 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hJδ.le
  obtain ⟨m, m', cell, rep, w, L, hrep, hwm, hwF, hws, hint, hL, hmain⟩ := exists_cells_majorant_family hX
    (P := fun n => (μ n).map (X n 0)) (fun n i => ⟨n, hPi n i⟩) hne hfm hF.measurable hfF hδ hJδ.ne_top
  simp only [hPi] at hmain hws
  have hF2 : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b fun x => 2 * (F x + 0) :=
    hF.mul_add (hX n₁).rate_nonneg hb zero_le_two le_rfl
  obtain ⟨n₀, hn₀⟩ := exists_forall_measure_le_of_majorant (P := fun n => (μ n).map (X n 0)) (hX n₁).rate_anti
    (hX n₁).rate_le_one hb.tendsto_atTop_zero hδ hx hη hJr hrep hwm (fun s k => hws k s 0) hint hL
    (fun τ hτ => hF2.exists_sum_setLIntegral_le (fun k x => by simpa using hwF k x) hτ) hmain
  exact ⟨m, cell, n₀, hn₀⟩

/-- **The sequential empirical process of an absolutely regular triangular array, with bracketing.** The rows are strictly
stationary with a common summable mixing rate, the envelope satisfies the condition of Doukhan, Massart, and Rio uniformly
over the rows, the bracketing integral for the largest of their norms is finite, and the covariances at each lag converge.
Then the sequential empirical process converges weakly in `ℓ^∞([0, 1] × 𝓕)` to a tight limit with centered normal
finite-dimensional distributions, with the covariances `min s t` times the long-run covariances. -/
theorem exists_weakConv_seqProcLInf_of_betaBracketing [l.NeBot] [l.IsCountablyGenerated] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsAbsolutelyRegular (μ n) (𝒢 n) (ℱ n) (X n) b) (hst : ∀ n, IsStationary (μ n) (X n)) (hb : Summable b)
    (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) [Nonempty 𝓕] (h𝓕 : IsPointwiseMeasurable 𝓕)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {δ : ℝ} (hδ : 0 < δ)
    (hJ : betaBracketingIntegral (fun n => (μ n).map (X n 0)) b δ 𝓕 ≠ ∞) {Γ : ℕ → Matrix 𝓕 𝓕 ℝ}
    (hΓ : ∀ k (f g : 𝓕), Tendsto (fun n => cov[fun ω => f.1 (X n 0 ω), fun ω => g.1 (X n k ω); μ n]) l (𝓝 (Γ k f g)))
    (hB : ∀ n, IsCenteredBounded (μ n) (X n) 𝓕) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ (fun n ω => seqProcLInf (hB n) (N n) ω) l ν ∧
      ∀ k (φ : Fin k → Icc (0 : ℝ) 1 × 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (Matrix.of fun i j => min ((φ i).1 : ℝ) (φ j).1 * longRunCovariance Γ (φ i).2 (φ j).2) := by
  obtain ⟨hfm, 𝓖, h𝓖, h𝓖c, happrox⟩ := h𝓕
  have : Nonempty ι := l.nonempty_of_neBot
  have hPi := fun n => ((hst n).isPairwiseStationary (hX n).measurable).map_eq
  refine exists_weakConv_seqProcLInf hN (fun n => (hX n).isStronglyMixing) hst hb hF hfm hfF h𝓖 h𝓖c happrox hΓ
    (fun x hx η hη => ?_) hB
  obtain ⟨m, cell, n₀, h⟩ := exists_cells_forall_measure_le hX hb hPi hF (nonempty_coe_sort.1 inferInstance) hfm hfF hδ hJ hx hη
  exact ⟨m, cell, eventually_forall_measure_le hN (fun n => (hX n).measurable) hPi hF hfm hfF hx hη
    (.of_forall fun n k hk _ => h k hk n)⟩

/-- **The empirical process of a row**, as an element of `ℓ^∞(𝓕)`. -/
noncomputable def arrayProcLInf {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → 𝒳}
    (hB : IsCenteredBounded μ X 𝓕) (N : ℕ) (ω : Ω) : LInf 𝓕 := restrictOneLInf (seqProcLInf hB N ω)

omit [MeasurableSpace 𝒳] in
@[simp]
theorem arrayProcLInf_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → 𝒳}
    (hB : IsCenteredBounded μ X 𝓕) (N : ℕ) (ω : Ω) (f : 𝓕) :
    arrayProcLInf hB N ω f = (√(N : ℝ))⁻¹ * centeredSum μ X N f.1 ω := by
  have h1 : ⌊(N : ℝ) * ((1 : Icc (0 : ℝ) 1) : ℝ)⌋₊ = N := by simp
  rw [arrayProcLInf, restrictOneLInf_apply, seqProcLInf_apply, h1]

/-- **The Donsker theorem with bracketing for absolutely regular triangular arrays.** The conditions are those of
`exists_weakConv_seqProcLInf_of_betaBracketing`, except that the class need not be pointwise measurable, and that the
rows need to be stationary only for pairs of observations. -/
theorem exists_weakConv_arrayProcLInf_of_betaBracketing [l.NeBot] [l.IsCountablyGenerated] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsAbsolutelyRegular (μ n) (𝒢 n) (ℱ n) (X n) b) (hst : ∀ n, IsPairwiseStationary (μ n) (X n)) (hb : Summable b)
    (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) [Nonempty 𝓕] (hfm : ∀ f ∈ 𝓕, Measurable f)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {δ : ℝ} (hδ : 0 < δ)
    (hJ : betaBracketingIntegral (fun n => (μ n).map (X n 0)) b δ 𝓕 ≠ ∞) {Γ : ℕ → Matrix 𝓕 𝓕 ℝ}
    (hΓ : ∀ k (f g : 𝓕), Tendsto (fun n => cov[fun ω => f.1 (X n 0 ω), fun ω => g.1 (X n k ω); μ n]) l (𝓝 (Γ k f g)))
    (hB : ∀ n, IsCenteredBounded (μ n) (X n) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ (fun n ω => arrayProcLInf (hB n) (N n) ω) l ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (Matrix.of fun i j => longRunCovariance Γ (φ i) (φ j)) := by
  classical
  have : Nonempty ι := l.nonempty_of_neBot
  have hPi := fun n => (hst n).map_eq
  have hXm := fun n => (hX n).measurable
  have hPn : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hXm n 0).aemeasurable).2 inferInstance
  have hfi : ∀ (f : 𝓕) n i, Integrable (fun ω => f.1 (X n i ω)) (μ n) := fun f n i => by
    have h1 : Integrable f.1 ((μ n).map (X n i)) := by
      rw [hPi n i]
      exact ((hF.memLp_two n).integrable one_le_two).mono' (hfm _ f.2).aestronglyMeasurable
        (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF _ f.2 x)
    exact h1.comp_measurable (hXm n i)
  refine exists_weakConv_of_tendstoInDistribution (Z := fun n ω => arrayProcLInf (hB n) (N n) ω)
    (fun n f => ?_) (fun k φ => multivariateGaussian 0 (Matrix.of fun i j => longRunCovariance Γ (φ i) (φ j)))
    (fun k φ => ?_) fun x hx η hη => ?_
  · simp only [arrayProcLInf_apply]
    exact (measurable_centeredSum (hXm n) _ (hfm _ f.2)).const_mul _
  · have h1 := tendstoInDistribution_partialSums (h := fun j => (φ j).1) (Γ := fun r => Matrix.of fun i j => Γ r (φ i) (φ j))
      (s := fun _ => 1) hN (fun n => (hX n).isStronglyMixing) hst hb hF (fun j => hfm _ (φ j).2)
      (fun j => hfF _ (φ j).2) (fun r i j => hΓ r _ _) fun j => ⟨zero_le_one, le_rfl⟩
    simp only [mul_one, Nat.floor_natCast, min_self, one_mul] at h1
    simp only [arrayProcLInf_apply]
    exact h1
  obtain ⟨m, cell, n₀, h⟩ := exists_cells_forall_measure_le hX hb hPi hF (nonempty_coe_sort.1 inferInstance) hfm hfF hδ hJ hx hη
  refine ⟨m, cell, ?_⟩
  filter_upwards [hN.eventually_ge_atTop n₀, hN.eventually_gt_atTop 0] with n h1 h2
  refine (measure_mono ?_).trans (h (N n) h1 n)
  rintro ω ⟨f, g, hfg, hlt⟩
  refine ⟨f, g, hfg, ?_⟩
  have hs : 0 < √(N n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h2)
  rw [arrayProcLInf_apply, arrayProcLInf_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hs), lt_inv_mul_iff₀ hs,
    ← centeredSum_sub (hfi f n) (hfi g n), mul_comm] at hlt
  exact hlt

end DependentEmpiricalProcess
