/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.PartialSum
import Mathlib.Probability.ConditionalProbability

/-!
# Examples of partial-sum processes on lattices

van der Vaart and Wellner (2023), §2.12.2 (pp. 319–321): Examples 2.12.4, 2.12.5 and 2.12.8,
the remark on p. 321 bounding condition (2.12.7), and uniform entropy for classes of bounded
VC-dimension in the form required by Theorem 2.12.6 (`exists_weakConv_partialSumLInf` in
`EmpiricalProcess.Donsker.PartialSum`, where Example 2.12.3 is
`exists_weakConv_partialSumLInf_classical`).

## Main results

* `tendsto_iSup_sum_sq_sub_of_symmDiff_le`: (2.12.7) follows from
  `Qₙ(c s △ c t) ≤ L ρ(s, t) + o(1)` for `Qₙ = ∑ᵢ E Y_{ni}² Q_{ni}` (the remark on p. 321 that
  the sum in (2.12.7) is bounded by `Qₙ(C △ D)`).
* **Example 2.12.5**: `partialSumLInf_dirac_apply` (`Sₙ(C) = ∑_{x_{ni} ∈ C} Y_{ni}` for Dirac
  measures) and `dirac_toReal_mul_dirac_toReal` (`Q(C) Q(D) = Q(C ∩ D)`, p. 320).
* **Example 2.12.4**: `exists_weakConv_partialSumLInf_smoothed`: the smoothed (linearly
  interpolated) partial-sum process, with uniform laws `uniformCell n i` on the cells,
  converges to `σ` times Brownian motion; `partialSumLInf_uniformCell_apply` gives the
  interpolation formula.
* **Example 2.12.8**: `exists_weakConv_partialSumLInf_brownianSheet`: the partial-sum process
  on the grid `{1/n, …, 1}^d` indexed by the cells `[0, t]`, `t ∈ [0, 1]^d`, converges to `σ`
  times a Brownian sheet.
* `setPackingNumber_le_of_shatters_card_le`, `setEntropyIntegral_mul_rpow_ne_top`: the uniform
  entropy hypothesis of Theorem 2.12.6 for any class of measurable sets shattering no set of
  more than `V` points (Theorem 2.6.4); `card_le_of_shatters_lowerOrthant`: lower orthants in
  `ι → β` (`β` linearly ordered) shatter no set of more than `#ι` points.

Examples 2.12.4 and 2.12.8 are non-vacuity checks of Theorem 2.12.6 that discharge every
hypothesis; their limits are non-degenerate when `σ² > 0`.

## Deviations from the book

* The weights are `Y_{ni} = m^{-1/2} Yᵢ` for i.i.d. `Yᵢ` with mean zero and any finite variance
  `σ²` (the book: unit variance), and the index set is a parameter space (`[0, 1]` or
  `[0, 1]^d` with the sup metric) mapped to the cells, rather than the class of cells with
  `ρ(C, D) = Q(C △ D)`.
* Cells are indexed from `0`: `Q_{ni}` is uniform on `(i/n, (i+1)/n]` for `i < n` (the book:
  `((i−1)/n, i/n]` for `1 ≤ i ≤ n`); grid points are indexed by `Fin (n^d)` through
  `finFunctionFinEquiv`.
* Example 2.12.8: the book verifies (2.12.7) through weak convergence of the discrete uniform
  measures and a bracketing condition (Problem 2.12.1); here (2.12.7) and the convergence of
  the covariances are obtained by counting grid points. The VC-dimension of the cells is proved
  directly (`card_le_of_shatters_lowerOrthant`).

## Elsewhere

Example 2.12.9 (smoothed partial sums indexed by a VC-class on `[0, 1]^d`, with the convergence
of the covariances for non-nested partitions and the total boundedness of `(𝒞, L₁(λ))`) and the
sufficient conditions for (2.12.7) through uniform convergence of `Qₙ` and bracketing (p. 321,
Problems 2.12.1–2.12.2) are in `EmpiricalProcess.Donsker.PartialSumLatticeExamples`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal symmDiff BoundedContinuousFunction

/-! ### A sufficient condition for (2.12.7) -/

section Sufficient

variable {α : Type*} [MeasurableSpace α] {T : Type*} [PseudoMetricSpace T] {m : ℕ → ℕ}

/-- **The remark on p. 321 bounding (2.12.7) by `Qₙ(C △ D)`.** If the weighted measures
`Qₙ = ∑ᵢ w_{ni} Q_{ni}` (`w_{ni} ≥ 0`, in the theorem `w_{ni} = E Y_{ni}²`) satisfy
`Qₙ(c s △ c t) ≤ L ρ(s, t) + rₙ` with `rₙ → 0`, then
`sup_{ρ(s,t) < δₙ} ∑ᵢ w_{ni} (Q_{ni}(c s) − Q_{ni}(c t))² → 0` for every `δₙ → 0`: each summand is
at most `w_{ni} Q_{ni}(c s △ c t)` since `|Q(C) − Q(D)| ≤ Q(C △ D) ≤ 1`. -/
theorem tendsto_iSup_sum_sq_sub_of_symmDiff_le (Q : ∀ n, Fin (m n) → Measure α)
    [∀ n i, IsProbabilityMeasure (Q n i)] (c : T → Set α) (w : ∀ n, Fin (m n) → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) {L : ℝ} (hL : 0 ≤ L) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hQ : ∀ n s t, ∑ i, w n i * (Q n i (c s ∆ c t)).toReal ≤ L * dist s t + r n)
    (δ : ℕ → ℝ≥0) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n), ENNReal.ofReal
      (∑ i, w n i * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2)) atTop (𝓝 0) := by
  have hbd : ∀ n, (⨆ (s : T) (t : T) (_ : dist s t < δ n), ENNReal.ofReal
      (∑ i, w n i * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2)) ≤
      ENNReal.ofReal (L * δ n + r n) := by
    intro n
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ENNReal.ofReal_le_ofReal ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((hQ n s t).trans ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (hw n i)
      have h1 := abs_toReal_measure_sub_le_symmDiff (Q n i) (c s) (c t)
      have h2 := toReal_measure_mem_Icc (Q n i) (c s)
      have h3 := toReal_measure_mem_Icc (Q n i) (c t)
      have h4 : |(Q n i (c s)).toReal - (Q n i (c t)).toReal| ≤ 1 :=
        abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
      rw [← sq_abs]
      nlinarith [abs_nonneg ((Q n i (c s)).toReal - (Q n i (c t)).toReal)]
    · have := mul_le_mul_of_nonneg_left hst.le hL
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => bot_le) hbd
  rw [show (0 : ℝ≥0∞) = ENNReal.ofReal (L * 0 + 0) by simp]
  exact ENNReal.tendsto_ofReal ((tendsto_const_nhds.mul (NNReal.tendsto_coe.2 hδ)).add hr)

end Sufficient

/-! ### Example 2.12.5: Dirac measures -/

section Dirac

variable {α : Type*} [MeasurableSpace α] {T : Type*} {𝒳 : ℕ → Type*} {m : ℕ → ℕ}

/-- **Example 2.12.5** (p. 319): when every `Q_{ni}` is the Dirac measure at a point `x_{ni}`,
the partial-sum process charges each set with the weights it carries:
`Sₙ(C) = ∑_{i : x_{ni} ∈ C} Y_{ni}` (for measurable `C`). -/
theorem partialSumLInf_dirac_apply (x : ∀ n, Fin (m n) → α) {c : T → Set α}
    (hc : ∀ t, MeasurableSet (c t)) (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ) (n : ℕ)
    (z : Fin (m n) → 𝒳 n) (t : T) [DecidablePred (· ∈ c t)] :
    partialSumLInf (fun n i => Measure.dirac (x n i)) c Y n z t =
      ∑ i ∈ Finset.univ.filter (fun i => x n i ∈ c t), Y n i (z i) := by
  rw [partialSumLInf_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ (hc t)]
  by_cases h : x n i ∈ c t
  · simp [h]
  · simp [h]

/-- For Dirac measures `Q(C) Q(D) = Q(C ∩ D)` (p. 320), so the covariance
`∑ᵢ E Y_{ni}² Q_{ni}(C) Q_{ni}(D)` of the partial-sum process is `Qₙ(C ∩ D)` for the measure
`Qₙ = ∑ᵢ E Y_{ni}² Q_{ni}`. -/
theorem dirac_toReal_mul_dirac_toReal (a : α) {C D : Set α} (hC : MeasurableSet C)
    (hD : MeasurableSet D) :
    (Measure.dirac a C).toReal * (Measure.dirac a D).toReal =
      (Measure.dirac a (C ∩ D)).toReal := by
  rw [Measure.dirac_apply' _ hC, Measure.dirac_apply' _ hD, Measure.dirac_apply' _ (hC.inter hD)]
  by_cases h1 : a ∈ C <;> by_cases h2 : a ∈ D <;> simp [h1, h2]

end Dirac

/-! ### Example 2.12.4: the smoothed partial-sum process -/

section Smoothed

/-- The length `min(x, i + 1) − min(x, i)` of `(-∞, x] ∩ [i, i + 1]` for `x ≥ 0`: the mass that
the uniform law on the `i`-th cell puts on `[0, s]`, with `x = n s`. -/
noncomputable def cellOverlap (x : ℝ) (i : ℕ) : ℝ := min x ((i : ℝ) + 1) - min x i

/-- `min(x, i+1) − min(x, i) ≥ 0`. -/
theorem cellOverlap_nonneg (x : ℝ) (i : ℕ) : 0 ≤ cellOverlap x i := by
  unfold cellOverlap
  have : min x (i : ℝ) ≤ min x ((i : ℝ) + 1) := min_le_min le_rfl (by linarith)
  linarith

/-- `min(x, i+1) − min(x, i) ≤ 1`. -/
theorem cellOverlap_le_one (x : ℝ) (i : ℕ) : cellOverlap x i ≤ 1 := by
  unfold cellOverlap
  rcases le_total x i with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; norm_num
  · rw [min_eq_right h]
    linarith [min_le_right x ((i : ℝ) + 1)]

/-- `x ↦ min(x, i+1) − min(x, i)` is monotone. -/
theorem cellOverlap_mono (i : ℕ) : Monotone fun x => cellOverlap x i := by
  intro x y hxy
  simp only [cellOverlap]
  rcases le_total x i with h1 | h1
  · rw [min_eq_left h1, min_eq_left (by linarith : x ≤ (i : ℝ) + 1), sub_self]
    have := cellOverlap_nonneg y i
    exact this
  · rw [min_eq_right h1, min_eq_right (h1.trans hxy)]
    exact sub_le_sub_right (min_le_min hxy le_rfl) _

/-- `min(x, i+1) − min(x, i) = 1` when `x ≥ i + 1`. -/
theorem cellOverlap_eq_one {x : ℝ} {i : ℕ} (h : (i : ℝ) + 1 ≤ x) : cellOverlap x i = 1 := by
  unfold cellOverlap
  rw [min_eq_right h, min_eq_right (by linarith)]; ring

/-- `∑_{i<n} (min(x, i+1) − min(x, i)) = min(x, n)` for `x ≥ 0` (telescoping). -/
theorem sum_cellOverlap {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i : Fin n, cellOverlap x i = min x n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => cellOverlap x i)]
  have h := Finset.sum_range_sub (fun i : ℕ => min x (i : ℝ)) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, min_eq_right hx] at h
  simpa only [cellOverlap, sub_zero] using h

/-- The uniform probability measure on the cell `(i/n, (i+1)/n]`. -/
noncomputable def uniformCell (n : ℕ) (i : Fin n) : Measure ℝ :=
  ProbabilityTheory.cond volume (Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n))

/-- The uniform law on a cell is a probability measure. -/
instance isProbabilityMeasure_uniformCell (n : ℕ) (i : Fin n) :
    IsProbabilityMeasure (uniformCell n i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos i)
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ (by simp [Real.volume_Ioc])
  rw [Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact div_lt_div_of_pos_right (by linarith) hn

/-- The uniform law on `(i/n, (i+1)/n]` gives `(-∞, s]` the mass `min(n s, i+1) − min(n s, i)`. -/
theorem uniformCell_Iic_toReal {n : ℕ} (i : Fin n) (s : ℝ) :
    (uniformCell n i (Iic s)).toReal = cellOverlap ((n : ℝ) * s) i := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos i)
  have hab : (i : ℝ) / n ≤ ((i : ℝ) + 1) / n := div_le_div_of_nonneg_right (by linarith) hn.le
  rw [uniformCell, ProbabilityTheory.cond_apply measurableSet_Ioc, Ioc_inter_Iic,
    Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab), ENNReal.toReal_ofReal']
  have h1 : ((i : ℝ) + 1) / n - i / n = 1 / n := by ring
  rw [h1, one_div, inv_inv]
  unfold cellOverlap
  have hs1 : s ≤ (i : ℝ) / n ↔ (n : ℝ) * s ≤ i := by rw [le_div_iff₀ hn, mul_comm]
  have hs2 : ((i : ℝ) + 1) / n ≤ s ↔ (i : ℝ) + 1 ≤ n * s := by rw [div_le_iff₀ hn, mul_comm]
  rcases le_total s ((i : ℝ) / n) with h | h
  · have h' := hs1.1 h
    have hle : (i : ℝ) / n ≤ ((i : ℝ) + 1) / n := div_le_div_of_nonneg_right (by linarith) hn.le
    rw [min_eq_right (h.trans hle), max_eq_right (by linarith), min_eq_left h',
      min_eq_left (by linarith)]
    ring
  · rcases le_total s (((i : ℝ) + 1) / n) with h2 | h2
    · have h2' : (n : ℝ) * s ≤ (i : ℝ) + 1 := by
        rw [le_div_iff₀ hn, mul_comm] at h2; exact h2
      have h' : (i : ℝ) ≤ n * s := by rw [div_le_iff₀ hn, mul_comm] at h; exact h
      rw [min_eq_right h2, max_eq_left (by linarith), min_eq_left h2', min_eq_right h']
      field_simp
    · have h2' := hs2.1 h2
      rw [min_eq_left h2, max_eq_left (by linarith), min_eq_right h2', min_eq_right (by linarith)]
      field_simp

/-- `1{i < ⌊x⌋} ≤ min(x, i+1) − min(x, i)` for `x ≥ 0`. -/
theorem indicator_lt_floor_le_cellOverlap {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    (if i < ⌊x⌋₊ then (1 : ℝ) else 0) ≤ cellOverlap x i := by
  split_ifs with h
  · have h1 := Nat.floor_le hx
    have h2 : (i : ℝ) + 1 ≤ ⌊x⌋₊ := by exact_mod_cast h
    rw [cellOverlap_eq_one (by linarith)]
  · exact cellOverlap_nonneg x i

/-- `∑_{i<n} (q_i(y) − q_i(x))² ≤ y − x` for `0 ≤ x ≤ y ≤ n`, with `q_i = cellOverlap · i`. -/
theorem sum_sq_cellOverlap_sub_le {n : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ n) : ∑ i : Fin n, (cellOverlap y i - cellOverlap x i) ^ 2 ≤ y - x := by
  have hsum : ∑ i : Fin n, (cellOverlap y i - cellOverlap x i) = y - x := by
    rw [Finset.sum_sub_distrib, sum_cellOverlap (hx.trans hxy), sum_cellOverlap hx,
      min_eq_left hy, min_eq_left (hxy.trans hy)]
  rw [← hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ cellOverlap y i - cellOverlap x i := sub_nonneg.2 (cellOverlap_mono i hxy)
  have h1 : cellOverlap y i - cellOverlap x i ≤ 1 := by
    linarith [cellOverlap_le_one y i, cellOverlap_nonneg x i]
  nlinarith

/-- **Non-vacuity of Theorem 2.12.6: Example 2.12.4** (p. 319), the smoothed partial-sum process.
On `T = [0, 1]` with `c t = (-∞, t]`, `Q_{ni}` the uniform law on `((i−1)/n, i/n]`
(`uniformCell`, cells indexed from `0`) and `Y_{ni} = n^{-1/2} Yᵢ` for i.i.d. `Yᵢ ~ μ` with mean
zero and finite variance `σ²`, the process
`Sₙ[0, s] = n^{-1/2} (∑_{i ≤ k} Yᵢ + (n s − k) Y_{k+1})` for `k/n ≤ s < (k+1)/n` (the linear
interpolation of the classical partial-sum process; `partialSumLInf_uniformCell_apply`)
converges weakly in `ℓ^∞([0, 1])` to a tight law with the marginals of `σ` times a standard
Brownian motion and almost all paths uniformly continuous. Every hypothesis of Theorem 2.12.6
is discharged: (2.12.7) from `∑ᵢ (q_i(n s) − q_i(n t))² ≤ n |s − t|`, the covariances from
`⌊n min(s, t)⌋ ≤ ∑ᵢ Q_{ni}[0, s] Q_{ni}[0, t] ≤ n min(s, t)`. -/
theorem exists_weakConv_partialSumLInf_smoothed (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp (fun y : ℝ => y) 2 μ) (h0 : ∫ y, y ∂μ = 0) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => μ)
        (partialSumLInf (m := fun n => n) uniformCell
          (fun t : Icc (0 : ℝ) 1 => Iic (t : ℝ)) (fun n _ y => (√(n : ℝ))⁻¹ * y)) atTop ν ∧
      (∀ k (u : Fin k → Icc (0 : ℝ) 1) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec u z) ∂ν = ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun j l => (∫ y, y ^ 2 ∂μ) * min (u j : ℝ) (u l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  set σ2 := ∫ y, y ^ 2 ∂μ with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun y => sq_nonneg y
  have hint : ∀ n : ℕ, ∫ y, ((√(n : ℝ))⁻¹ * y) ^ 2 ∂μ = σ2 / n := fun n => by
    simp_rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [integral_const_mul, div_eq_inv_mul]
  have hq : ∀ (n : ℕ) (i : Fin n) (t : Icc (0 : ℝ) 1),
      (uniformCell n i (Iic (t : ℝ))).toReal = cellOverlap ((n : ℝ) * t) i := fun n i t =>
    uniformCell_Iic_toReal i t
  have hnt : ∀ (n : ℕ) (t : Icc (0 : ℝ) 1), (n : ℝ) * t ≤ n := fun n t =>
    mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2
  -- the equicontinuity condition on the weighted cell masses
  have hequi : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ⨆ (s : Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i : Fin n, (∫ y, ((√(n : ℝ))⁻¹ * y) ^ 2 ∂μ) *
          ((uniformCell n i (Iic (s : ℝ))).toReal - (uniformCell n i (Iic (t : ℝ))).toReal) ^ 2))
        atTop (𝓝 0) := by
    intro δ _ _ hδ
    have hbd : ∀ n : ℕ, (⨆ (s : Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i : Fin n, (∫ y, ((√(n : ℝ))⁻¹ * y) ^ 2 ∂μ) *
          ((uniformCell n i (Iic (s : ℝ))).toReal -
            (uniformCell n i (Iic (t : ℝ))).toReal) ^ 2)) ≤ ENNReal.ofReal (σ2 * δ n) := by
      intro n
      refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ENNReal.ofReal_le_ofReal ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        positivity
      simp only [hint, hq]
      rw [← Finset.mul_sum]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hdist : |(s : ℝ) - t| < δ n := by rwa [Subtype.dist_eq, Real.dist_eq] at hst
      have key : ∑ i : Fin n, (cellOverlap ((n : ℝ) * s) i - cellOverlap ((n : ℝ) * t) i) ^ 2 ≤
          n * |(s : ℝ) - t| := by
        rcases le_total (s : ℝ) t with h | h
        · have h' := sum_sq_cellOverlap_sub_le (n := n) (by positivity [s.2.1])
            (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)) (hnt n t)
          rw [abs_of_nonpos (sub_nonpos.2 h)]
          calc _ = ∑ i : Fin n, (cellOverlap ((n : ℝ) * t) i -
                cellOverlap ((n : ℝ) * s) i) ^ 2 :=
                Finset.sum_congr rfl fun i _ => by ring
            _ ≤ _ := h'
            _ = _ := by ring
        · have h' := sum_sq_cellOverlap_sub_le (n := n) (by positivity [t.2.1])
            (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)) (hnt n s)
          rw [abs_of_nonneg (sub_nonneg.2 h)]
          exact h'.trans (le_of_eq (by ring))
      calc σ2 / n * ∑ i : Fin n, (cellOverlap ((n : ℝ) * s) i -
            cellOverlap ((n : ℝ) * t) i) ^ 2 ≤ σ2 / n * (n * |(s : ℝ) - t|) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = σ2 * |(s : ℝ) - t| := by field_simp
        _ ≤ σ2 * δ n := mul_le_mul_of_nonneg_left hdist.le hσ0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => bot_le)
      hbd
    rw [show (0 : ℝ≥0∞) = ENNReal.ofReal (σ2 * 0) by simp]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (NNReal.tendsto_coe.2 hδ))
  -- covariances
  have hK : ∀ s t : Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => ∑ i : Fin n,
      (∫ y, ((√(n : ℝ))⁻¹ * y) ^ 2 ∂μ) * (uniformCell n i (Iic (s : ℝ))).toReal *
        (uniformCell n i (Iic (t : ℝ))).toReal) atTop (𝓝 (σ2 * min (s : ℝ) t)) := by
    intro s t
    set m := min (s : ℝ) t with hm
    have hm0 : 0 ≤ m := le_min s.2.1 t.2.1
    have hm1 : m ≤ 1 := (min_le_left _ _).trans s.2.2
    have hC : ∀ n : ℕ, ∑ i : Fin n, (∫ y, ((√(n : ℝ))⁻¹ * y) ^ 2 ∂μ) *
        (uniformCell n i (Iic (s : ℝ))).toReal * (uniformCell n i (Iic (t : ℝ))).toReal =
        σ2 / n * ∑ i : Fin n, cellOverlap ((n : ℝ) * s) i * cellOverlap ((n : ℝ) * t) i := by
      intro n
      simp only [hint, hq, mul_assoc]
      rw [← Finset.mul_sum]
    have hup : ∀ n : ℕ, ∑ i : Fin n, cellOverlap ((n : ℝ) * s) i * cellOverlap ((n : ℝ) * t) i
        ≤ n * m := by
      intro n
      have hmin : (n : ℝ) * m = min ((n : ℝ) * s) ((n : ℝ) * t) :=
        mul_min_of_nonneg _ _ (Nat.cast_nonneg n)
      calc _ ≤ ∑ i : Fin n, cellOverlap ((n : ℝ) * m) i := Finset.sum_le_sum fun i _ => by
            rw [hmin, (cellOverlap_mono i).map_min]
            rcases le_total (cellOverlap ((n : ℝ) * s) i) (cellOverlap ((n : ℝ) * t) i) with
              h | h
            · rw [min_eq_left h]
              exact mul_le_of_le_one_right (cellOverlap_nonneg _ _) (cellOverlap_le_one _ _)
            · rw [min_eq_right h]
              exact mul_le_of_le_one_left (cellOverlap_nonneg _ _) (cellOverlap_le_one _ _)
        _ = n * m := by
          rw [sum_cellOverlap (by positivity), min_eq_left
            (mul_le_of_le_one_right (Nat.cast_nonneg n) hm1)]
    have hlo : ∀ n : ℕ, (⌊m * n⌋₊ : ℝ) ≤
        ∑ i : Fin n, cellOverlap ((n : ℝ) * s) i * cellOverlap ((n : ℝ) * t) i := by
      intro n
      have hfl : ⌊(n : ℝ) * m⌋₊ = min ⌊(n : ℝ) * s⌋₊ ⌊(n : ℝ) * t⌋₊ := by
        have hmono : Monotone fun r : ℝ => ⌊(n : ℝ) * r⌋₊ := fun a b hab =>
          Nat.floor_le_floor (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))
        exact hmono.map_min
      rw [mul_comm m, hfl, ← sum_fin_indicator_mul_indicator (natFloor_mul_le s.2.2)]
      refine Finset.sum_le_sum fun i _ => mul_le_mul
        (indicator_lt_floor_le_cellOverlap (by positivity [s.2.1]) i)
        (indicator_lt_floor_le_cellOverlap (by positivity [t.2.1]) i)
        (by split_ifs <;> norm_num) (cellOverlap_nonneg _ _)
    have hlim : Tendsto (fun n : ℕ => σ2 * ((⌊m * n⌋₊ : ℝ) / n)) atTop (𝓝 (σ2 * m)) :=
      ((tendsto_nat_floor_mul_div_atTop hm0).comp tendsto_natCast_atTop_atTop).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hC n]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      calc σ2 * ((⌊m * n⌋₊ : ℝ) / n) = σ2 / n * ⌊m * n⌋₊ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlo n) (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hC n]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      calc σ2 / n * _ ≤ σ2 / n * (n * m) := mul_le_mul_of_nonneg_left (hup n) (by positivity)
        _ = σ2 * m := by field_simp
  obtain ⟨ν, hν, htight, hw, hmarg, hcont⟩ :=
    exists_weakConv_partialSumLInf (T := Icc (0 : ℝ) 1)
    (m := fun n => n) (fun _ _ => μ) uniformCell (fun t => measurableSet_Iic)
    (fun n _ y => (√(n : ℝ))⁻¹ * y) (fun n i => measurable_id.const_mul _)
    (fun n i => h2.const_mul _) isCompact_univ.totallyBounded
    (fun n i => by rw [integral_const_mul, h0, mul_zero]) (B := σ2)
    (fun n => by
      simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hσ0
      · rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne')])
    (fun η hη => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact tendsto_natCast_mul_integral_indicator_inv_sqrt_mul h2 hη)
    (N := fun u => ENNReal.ofReal (8 * Real.exp 1 * (2 + 1 / u) ^ (2 : ℝ)))
    (fun μ' _ ε hε => setPackingNumber_subset_Iic_le μ' (by
      rintro _ ⟨t, rfl⟩
      exact ⟨t, rfl⟩) hε)
    setEntropyIntegral_Iic_ne_top
    hequi (K := fun s t => σ2 * min (s : ℝ) t) hK
  exact ⟨ν, hν, htight, hw, fun k u g => hmarg k u g, hcont⟩

/-- The smoothed partial-sum process of Example 2.12.4 (p. 319) at `s ∈ [0, 1]`:
`Sₙ[0, s] = ∑ᵢ Y_{ni} (min(n s, i + 1) − min(n s, i))`, i.e. `∑_{i < k} Y_{ni} + (n s − k) Y_{nk}`
for `k ≤ n s < k + 1` (cells indexed from `0`): the linear interpolation of the classical
partial-sum process. -/
theorem partialSumLInf_uniformCell_apply {𝒳 : ℕ → Type*} (Y : ∀ n, Fin n → 𝒳 n → ℝ) (n : ℕ)
    (z : Fin n → 𝒳 n) (t : Icc (0 : ℝ) 1) :
    partialSumLInf (m := fun n => n) uniformCell (fun t : Icc (0 : ℝ) 1 => Iic (t : ℝ)) Y n z t =
      ∑ i, Y n i (z i) * cellOverlap ((n : ℝ) * t) i := by
  rw [partialSumLInf_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [uniformCell_Iic_toReal i t]

end Smoothed

/-! ### Uniform entropy for classes of bounded VC-dimension -/

section VCEntropy

variable {α : Type*} [MeasurableSpace α]

/-- **The uniform entropy bound in the form of Theorem 2.12.6** for a class `𝒞` of measurable
sets that shatters no set of more than `V` points (`V` bounds the largest shattered
cardinality, the VC-dimension of p. 200; in the VC-index convention `V(𝒞)` it is `V(𝒞) − 1`):
for every probability measure `μ` and every subclass `A ⊆ 𝒞`,
`D(ε, A, L₂(μ)) ≤ 2 (4e)^V (2 + 1/ε)^{2V}` (Theorem 2.6.4 with the library's constant,
extended to `ε ≥ 1` by monotonicity). The case `V = 1`, `𝒞` = half-lines is
`setPackingNumber_subset_Iic_le`. -/
theorem setPackingNumber_le_of_shatters_card_le (μ : Measure α) [IsProbabilityMeasure μ]
    {𝒞 : Set (Set α)} (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {V : ℕ}
    (hV : ∀ s : Finset α, Shatters 𝒞 s → s.card ≤ V) {A : Set (Set α)} (hA : A ⊆ 𝒞)
    {ε : ℝ} (hε : 0 < ε) :
    (setPackingNumber 2 μ (ENNReal.ofReal ε) A : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * (4 * Real.exp 1) ^ V * (2 + 1 / ε) ^ ((2 : ℝ) * V)) := by
  have hmono : ∀ e, (setPackingNumber 2 μ e A : ℝ≥0∞) ≤ setPackingNumber 2 μ e 𝒞 := fun e =>
    ENat.toENNReal_le.2 (lpPackingNumber_mono (image_mono hA))
  have key : ∀ e : ℝ, 0 < e → e < 1 →
      (setPackingNumber 2 μ (ENNReal.ofReal e) 𝒞 : ℝ≥0∞) ≤
        ENNReal.ofReal (2 * (4 * Real.exp 1) ^ V * (1 / e) ^ ((2 : ℝ) * V)) := by
    intro e he he1
    have h := setPackingNumber_le_haussler μ _ hmeas hV (r := 2) (by norm_num) he he1
    rwa [ENNReal.ofReal_ofNat] at h
  have hK : 0 ≤ 2 * (4 * Real.exp 1) ^ V := by positivity
  have hc : (0 : ℝ) ≤ 2 * V := by positivity
  rcases lt_or_ge ε 1 with h1 | h1
  · refine (hmono _).trans ((key ε hε h1).trans (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hc) hK
    linarith
  · have hanti : (setPackingNumber 2 μ (ENNReal.ofReal ε) 𝒞 : ℝ≥0∞) ≤
        setPackingNumber 2 μ (ENNReal.ofReal (1 / 2)) 𝒞 :=
      ENat.toENNReal_le.2 (lpPackingNumber_anti (ENNReal.ofReal_le_ofReal (by linarith)))
    refine (hmono _).trans (hanti.trans ((key (1 / 2) (by norm_num) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal ?_)))
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) ?_ hc) hK
    have : 0 ≤ 1 / ε := by positivity
    norm_num
    linarith

/-- The bound `N(u) = K (2 + 1/u)^c` (`K, c ≥ 0`) has a finite uniform entropy integral. -/
theorem setEntropyIntegral_mul_rpow_ne_top {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) :
    setEntropyIntegral (fun u => ENNReal.ofReal (K * (2 + 1 / u) ^ c)) 1 ≠ ⊤ := by
  set a := √(Real.log (1 + K) + 2 * c)
  set b := √(c * 1)
  have hpt : ∀ u ∈ Ioc (0 : ℝ) 1,
      youngInv (psiExp 2) (ENNReal.ofReal (K * (2 + 1 / u) ^ c)) ≤
        ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) := by
    intro u hu
    refine (youngInv_psiExp_two_le one_pos hK hc hu.1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hu.1.le _)),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hpt)
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_rpow_neg_half zero_le_one]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

end VCEntropy

/-! ### Example 2.12.8: the Brownian sheet -/

section Sheet

/-- The lower orthant (cell) `[−∞, t] = {x : xₖ ≤ tₖ for all k}` in `ι → β`. -/
def lowerOrthant {ι β : Type*} [LE β] (t : ι → β) : Set (ι → β) := {x | ∀ k, x k ≤ t k}

/-- **Lower orthants form a VC-class of dimension at most `#ι`** (the cells `[0, t]` of
Example 2.12.8): no set of more than `#ι` points is shattered. Given `#ι + 1` points, choose for
each coordinate `k` a point maximizing the `k`-th coordinate; a point `q` not chosen lies in
every orthant containing the chosen points, so the other points cannot be picked out without
`q`. -/
theorem card_le_of_shatters_lowerOrthant {ι β : Type*} [Fintype ι] [LinearOrder β]
    {s : Finset (ι → β)} (hs : Shatters (range (lowerOrthant : (ι → β) → Set (ι → β))) s) :
    s.card ≤ Fintype.card ι := by
  classical
  by_contra hcard
  push Not at hcard
  have hne : s.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hcard)
  have hmax : ∀ k : ι, ∃ p ∈ s, ∀ x ∈ s, x k ≤ p k := fun k =>
    s.exists_max_image (fun x => x k) hne
  choose p hps hp using hmax
  have himg : (Finset.univ.image p).card < s.card :=
    lt_of_le_of_lt (Finset.card_image_le.trans (by rw [Finset.card_univ])) hcard
  obtain ⟨q, hqs, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
  obtain ⟨_, ⟨τ, rfl⟩, hτ⟩ := hs (s.erase q) (Finset.erase_subset q s)
  have hpk : ∀ k, p k ∈ lowerOrthant τ := fun k => by
    have : p k ∈ ((s.erase q : Finset (ι → β)) : Set (ι → β)) := by
      rw [Finset.coe_erase]
      refine ⟨hps k, fun h => hq ?_⟩
      rw [← Set.mem_singleton_iff.1 h]
      exact Finset.mem_image_of_mem p (Finset.mem_univ k)
    rw [← hτ] at this
    exact this.2
  have hqc : q ∈ lowerOrthant τ := fun k => (hp k q hqs).trans (hpk k k)
  have : q ∈ ((s.erase q : Finset (ι → β)) : Set (ι → β)) := by
    rw [← hτ]; exact ⟨hqs, hqc⟩
  simp at this

/-- Lower orthants in `ℝ^d` are measurable. -/
theorem measurableSet_lowerOrthant {d : ℕ} (t : Fin d → ℝ) : MeasurableSet (lowerOrthant t) := by
  have : lowerOrthant t = Set.pi univ fun k => Iic (t k) := by
    ext x
    simp only [lowerOrthant, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Iic]
  rw [this]
  exact MeasurableSet.univ_pi fun k => measurableSet_Iic

/-- The grid point `((e₁ + 1)/n, …, (e_d + 1)/n)` of `{1/n, …, 1}^d`, indexed by `Fin (n^d)`
through `finFunctionFinEquiv`. -/
noncomputable def gridPoint (d n : ℕ) (i : Fin (n ^ d)) : Fin d → ℝ :=
  fun k => (((finFunctionFinEquiv.symm i k : ℕ) : ℝ) + 1) / n

/-- `∑_{e : [d] → [n]} ∏ₖ φₖ(eₖ) = ∏ₖ ∑ⱼ φₖ(j)`. -/
theorem sum_pi_prod {d n : ℕ} (φ : Fin d → Fin n → ℝ) :
    ∑ e : Fin d → Fin n, ∏ k, φ k (e k) = ∏ k, ∑ j, φ k j := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- `1{gᵢ ≤ t} = ∏ₖ 1{eₖ < ⌊n tₖ⌋}` for the grid point `gᵢ` with coordinates `(eₖ + 1)/n`. -/
theorem dirac_gridPoint_lowerOrthant_toReal {d n : ℕ} (hn : 0 < n) (i : Fin (n ^ d))
    (t : Fin d → Icc (0 : ℝ) 1) :
    (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (t k : ℝ))).toReal =
      ∏ k, if ((finFunctionFinEquiv.symm i k : ℕ)) < ⌊(n : ℝ) * t k⌋₊ then (1 : ℝ) else 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_lowerOrthant _), Fintype.prod_boole]
  have hiff : gridPoint d n i ∈ lowerOrthant (fun k => (t k : ℝ)) ↔
      ∀ k, ((finFunctionFinEquiv.symm i k : ℕ)) < ⌊(n : ℝ) * t k⌋₊ :=
    forall_congr' fun k => add_one_div_le_iff_lt_floor hn (t k).2.1
  by_cases h : gridPoint d n i ∈ lowerOrthant (fun k => (t k : ℝ))
  · rw [indicator_of_mem h, Pi.one_apply, ENNReal.toReal_one,
      ite_eq_left_of_eq_true _ _ (eq_true (hiff.1 h))]
  · have h' : ¬ ∀ k, ((finFunctionFinEquiv.symm i k : ℕ)) < ⌊(n : ℝ) * t k⌋₊ :=
      fun h' => h (hiff.2 h')
    rw [indicator_of_notMem h, ENNReal.toReal_zero, ite_eq_right_of_eq_false _ _ (eq_false h')]

/-- `∑ᵢ 1{gᵢ ≤ s} 1{gᵢ ≤ t} = ∏ₖ ⌊n min(sₖ, tₖ)⌋` over the grid points `gᵢ`. -/
theorem sum_dirac_gridPoint_mul {d n : ℕ} (hn : 0 < n) (s t : Fin d → Icc (0 : ℝ) 1) :
    ∑ i : Fin (n ^ d), (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (s k : ℝ))).toReal *
      (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (t k : ℝ))).toReal =
      ∏ k, ((min ⌊(n : ℝ) * s k⌋₊ ⌊(n : ℝ) * t k⌋₊ : ℕ) : ℝ) := by
  simp only [dirac_gridPoint_lowerOrthant_toReal hn]
  rw [finFunctionFinEquiv.symm.sum_comp (fun e : Fin d → Fin n =>
    (∏ k, if ((e k : ℕ)) < ⌊(n : ℝ) * s k⌋₊ then (1 : ℝ) else 0) *
      ∏ k, if ((e k : ℕ)) < ⌊(n : ℝ) * t k⌋₊ then (1 : ℝ) else 0)]
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_pi_prod (fun k (j : Fin n) =>
    (if (j : ℕ) < ⌊(n : ℝ) * s k⌋₊ then (1 : ℝ) else 0) *
      (if (j : ℕ) < ⌊(n : ℝ) * t k⌋₊ then (1 : ℝ) else 0))]
  exact Finset.prod_congr rfl fun k _ => sum_fin_indicator_mul_indicator (natFloor_mul_le (s k).2.2)

/-- `∏ aₖ + ∏ bₖ − 2 ∏ min(aₖ, bₖ) ≤ 2 ∑ |aₖ − bₖ|` for `aₖ, bₖ ∈ [0, 1]`. -/
theorem prod_add_prod_sub_two_mul_prod_min_le {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ k, a k ∈ Icc (0 : ℝ) 1) (hb : ∀ k, b k ∈ Icc (0 : ℝ) 1) :
    ∏ k, a k + ∏ k, b k - 2 * ∏ k, min (a k) (b k) ≤ 2 * ∑ k, |a k - b k| := by
  have hn : ∀ x ∈ Icc (0 : ℝ) 1, ‖x‖ ≤ 1 := fun x hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
  have hm : ∀ k, min (a k) (b k) ∈ Icc (0 : ℝ) 1 :=
    fun k => ⟨le_min (ha k).1 (hb k).1, (min_le_left _ _).trans (ha k).2⟩
  have h1 := norm_prod_sub_prod_le_sum_of_norm_le_one (R := ℝ) Finset.univ
    (a := a) (b := fun k => min (a k) (b k)) (fun k _ => hn _ (ha k)) (fun k _ => hn _ (hm k))
  have h2 := norm_prod_sub_prod_le_sum_of_norm_le_one (R := ℝ) Finset.univ
    (a := b) (b := fun k => min (a k) (b k)) (fun k _ => hn _ (hb k)) (fun k _ => hn _ (hm k))
  simp only [Real.norm_eq_abs] at h1 h2
  have e1 : ∀ k, |a k - min (a k) (b k)| ≤ |a k - b k| := fun k => by
    rcases le_total (a k) (b k) with h | h
    · rw [min_eq_left h, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right h]
  have e2 : ∀ k, |b k - min (a k) (b k)| ≤ |a k - b k| := fun k => by
    rcases le_total (a k) (b k) with h | h
    · rw [min_eq_left h, abs_sub_comm]
    · rw [min_eq_right h, sub_self, abs_zero]; exact abs_nonneg _
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e1 k
  have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e2 k
  linarith [le_abs_self (∏ k, a k - ∏ k, min (a k) (b k)),
    le_abs_self (∏ k, b k - ∏ k, min (a k) (b k))]

/-- The grid-point counterpart of (2.12.7) for the cells `[0, s]`:
`∑ᵢ (1{gᵢ ≤ s} − 1{gᵢ ≤ t})² ≤ n^d · 2 ∑ₖ (|sₖ − tₖ| + 1/n)`. -/
theorem sum_sq_dirac_gridPoint_sub_le {d n : ℕ} (hn : 0 < n) (s t : Fin d → Icc (0 : ℝ) 1) :
    ∑ i : Fin (n ^ d), ((Measure.dirac (gridPoint d n i)
        (lowerOrthant fun k => (s k : ℝ))).toReal -
      (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (t k : ℝ))).toReal) ^ 2 ≤
      (n : ℝ) ^ d * (2 * ∑ k, (|(s k : ℝ) - t k| + 1 / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : ∀ x y : ℝ, (x - y) ^ 2 = x * x + y * y - 2 * (x * y) := fun x y => by ring
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_dirac_gridPoint_mul hn, sum_dirac_gridPoint_mul hn, sum_dirac_gridPoint_mul hn]
  simp only [min_self, Nat.cast_min]
  set a : Fin d → ℝ := fun k => (⌊(n : ℝ) * s k⌋₊ : ℝ) / n with ha
  set b : Fin d → ℝ := fun k => (⌊(n : ℝ) * t k⌋₊ : ℝ) / n with hb
  have hpow : (n : ℝ) ^ d = ∏ _k : Fin d, (n : ℝ) := by simp
  have hA : ∀ f : Fin d → ℝ, ∏ k, f k = (n : ℝ) ^ d * ∏ k, (f k / n) := fun f => by
    rw [Finset.prod_div_distrib, ← hpow, mul_div_cancel₀ _ (pow_ne_zero d hn'.ne')]
  have hmin : ∀ k, min (⌊(n : ℝ) * s k⌋₊ : ℝ) (⌊(n : ℝ) * t k⌋₊ : ℝ) / n = min (a k) (b k) :=
    fun k => by rw [ha, hb, min_div_div_right hn'.le]
  have hunit : ∀ (r : Icc (0 : ℝ) 1), (⌊(n : ℝ) * r⌋₊ : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨by positivity, by
      rw [div_le_one hn']; exact_mod_cast natFloor_mul_le r.2.2⟩
  rw [hA (fun k => (⌊(n : ℝ) * s k⌋₊ : ℝ)), hA (fun k => (⌊(n : ℝ) * t k⌋₊ : ℝ)),
    hA (fun k => min (⌊(n : ℝ) * s k⌋₊ : ℝ) (⌊(n : ℝ) * t k⌋₊ : ℝ))]
  simp only [hmin]
  have key := prod_add_prod_sub_two_mul_prod_min_le a b (fun k => hunit (s k))
    (fun k => hunit (t k))
  have hab : ∀ k, |a k - b k| ≤ |(s k : ℝ) - t k| + 1 / n := fun k => by
    rw [ha, hb, ← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn', add_mul,
      one_div_mul_cancel hn'.ne', mul_comm |(s k : ℝ) - t k|]
    exact abs_natFloor_mul_sub_le n (s k).2.1 (t k).2.1
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hab k
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
  calc (n : ℝ) ^ d * ∏ k, a k + (n : ℝ) ^ d * ∏ k, b k -
        2 * ((n : ℝ) ^ d * ∏ k, min (a k) (b k))
      = (n : ℝ) ^ d * (∏ k, a k + ∏ k, b k - 2 * ∏ k, min (a k) (b k)) := by ring
    _ ≤ (n : ℝ) ^ d * (2 * ∑ k, |a k - b k|) := mul_le_mul_of_nonneg_left key hpos
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hpos

/-- **Non-vacuity of Theorem 2.12.6 in dimension `d`: Example 2.12.8** (p. 321), the
higher-dimensional partial-sum process. On `T = [0, 1]^d` (sup metric) with the cells
`c t = [−∞, t]` (`lowerOrthant`), the `n^d` Dirac measures at the grid points
`{1/n, 2/n, …, 1}^d` (`gridPoint`) and `Y_{ni} = n^{-d/2} Yᵢ` for i.i.d. `Yᵢ ~ μ` with mean zero
and variance `σ²`, the process `Sₙ(t) = n^{-d/2} ∑_{gᵢ ≤ t} Yᵢ` converges weakly in
`ℓ^∞([0, 1]^d)` to a tight law with the marginals of `σ` times a standard Brownian sheet
(covariance `σ² λ([0, s] ∩ [0, t]) = σ² ∏ₖ min(sₖ, tₖ)`), almost all of whose paths are uniformly
continuous; `d ≥ 1`.

Every hypothesis of Theorem 2.12.6 is discharged: the uniform entropy condition from the
VC-dimension bound `card_le_of_shatters_lowerOrthant` (Theorem 2.6.4), (2.12.7) and the
covariances by counting grid points (`sum_sq_dirac_gridPoint_sub_le`,
`sum_dirac_gridPoint_mul`). The book derives (2.12.7) from weak convergence of the discrete
uniform measures and a bracketing condition (Problem 2.12.1); the direct count is used here.
The book's unit variance is generalized to any finite variance; the index set is
`[0, 1]^d` itself rather than the class of cells. -/
theorem exists_weakConv_partialSumLInf_brownianSheet {d : ℕ} (hd : 0 < d) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h2 : MemLp (fun y : ℝ => y) 2 μ) (h0 : ∫ y, y ∂μ = 0) :
    ∃ ν : Measure (LInf (Fin d → Icc (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin d → Icc (0 : ℝ) 1)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin (n ^ d) => μ)
        (partialSumLInf (m := fun n => n ^ d) (fun n i => Measure.dirac (gridPoint d n i))
          (fun t : Fin d → Icc (0 : ℝ) 1 => lowerOrthant fun k => (t k : ℝ))
          (fun n _ y => (√((n ^ d : ℕ) : ℝ))⁻¹ * y)) atTop ν ∧
      (∀ k (u : Fin k → Fin d → Icc (0 : ℝ) 1) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec u z) ∂ν = ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun j l => (∫ y, y ^ 2 ∂μ) * ∏ r, min (u j r : ℝ) (u l r)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have : Nonempty (Fin d → Icc (0 : ℝ) 1) := ⟨fun _ => ⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  set σ2 := ∫ y, y ^ 2 ∂μ with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun y => sq_nonneg y
  have hint : ∀ n : ℕ, ∫ y, ((√((n ^ d : ℕ) : ℝ))⁻¹ * y) ^ 2 ∂μ = σ2 / ((n ^ d : ℕ) : ℝ) :=
    fun n => by
      simp_rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [integral_const_mul, div_eq_inv_mul]
  -- the equicontinuity condition on the weighted cell masses
  have hequi : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ⨆ (s : Fin d → Icc (0 : ℝ) 1) (t : Fin d → Icc (0 : ℝ) 1)
        (_ : dist s t < δ n), ENNReal.ofReal (∑ i : Fin (n ^ d),
          (∫ y, ((√((n ^ d : ℕ) : ℝ))⁻¹ * y) ^ 2 ∂μ) *
          ((Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (s k : ℝ))).toReal -
            (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (t k : ℝ))).toReal) ^ 2))
        atTop (𝓝 0) := by
    intro δ _ _ hδ
    have hbd : ∀ n : ℕ, (⨆ (s : Fin d → Icc (0 : ℝ) 1) (t : Fin d → Icc (0 : ℝ) 1)
        (_ : dist s t < δ n), ENNReal.ofReal (∑ i : Fin (n ^ d),
          (∫ y, ((√((n ^ d : ℕ) : ℝ))⁻¹ * y) ^ 2 ∂μ) *
          ((Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (s k : ℝ))).toReal -
            (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (t k : ℝ))).toReal) ^ 2))
        ≤ ENNReal.ofReal (σ2 * (2 * (d * (δ n + 1 / n)))) := by
      intro n
      refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ENNReal.ofReal_le_ofReal ?_
      simp only [hint]
      rw [← Finset.mul_sum]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Nat.cast_zero, zero_pow hd.ne', div_zero, zero_mul]
        positivity
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hk : ∀ k, |((s k : ℝ)) - t k| + 1 / n ≤ δ n + 1 / n := fun k => by
        have := (dist_le_pi_dist s t k).trans hst.le
        rw [Subtype.dist_eq, Real.dist_eq] at this
        linarith
      have hsum : ∑ k, (|((s k : ℝ)) - t k| + 1 / n) ≤ d * (δ n + 1 / n) := by
        refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_pow]
      calc σ2 / (n : ℝ) ^ d * ∑ i : Fin (n ^ d), ((Measure.dirac (gridPoint d n i)
            (lowerOrthant fun k => (s k : ℝ))).toReal - (Measure.dirac (gridPoint d n i)
              (lowerOrthant fun k => (t k : ℝ))).toReal) ^ 2
          ≤ σ2 / (n : ℝ) ^ d * ((n : ℝ) ^ d * (2 * ∑ k, (|(s k : ℝ) - t k| + 1 / n))) :=
            mul_le_mul_of_nonneg_left (sum_sq_dirac_gridPoint_sub_le hn s t) (by positivity)
        _ = σ2 * (2 * ∑ k, (|(s k : ℝ) - t k| + 1 / n)) := by
            rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero d hn'.ne')]
        _ ≤ σ2 * (2 * (d * (δ n + 1 / n))) := by gcongr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => bot_le)
      hbd
    rw [show (0 : ℝ≥0∞) = ENNReal.ofReal (σ2 * (2 * (d * (0 + 0)))) by simp]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (tendsto_const_nhds.mul ((NNReal.tendsto_coe.2 hδ).add
        tendsto_one_div_atTop_nhds_zero_nat))))
  -- covariances
  have hK : ∀ s t : Fin d → Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => ∑ i : Fin (n ^ d),
      (∫ y, ((√((n ^ d : ℕ) : ℝ))⁻¹ * y) ^ 2 ∂μ) *
        (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (s k : ℝ))).toReal *
        (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (t k : ℝ))).toReal) atTop
        (𝓝 (σ2 * ∏ r, min (s r : ℝ) (t r))) := by
    intro s t
    have hC : ∀ n : ℕ, 0 < n → ∑ i : Fin (n ^ d),
        (∫ y, ((√((n ^ d : ℕ) : ℝ))⁻¹ * y) ^ 2 ∂μ) *
        (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (s k : ℝ))).toReal *
        (Measure.dirac (gridPoint d n i) (lowerOrthant fun k => (t k : ℝ))).toReal =
        σ2 * ∏ r, ((⌊min (s r : ℝ) (t r) * n⌋₊ : ℝ) / n) := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [hint, mul_assoc]
      rw [← Finset.mul_sum, sum_dirac_gridPoint_mul hn, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
      have hfl : ∀ r, min ⌊(n : ℝ) * s r⌋₊ ⌊(n : ℝ) * t r⌋₊ = ⌊min (s r : ℝ) (t r) * n⌋₊ :=
        fun r => by
          have hmono : Monotone fun x : ℝ => ⌊(n : ℝ) * x⌋₊ := fun a b hab =>
            Nat.floor_le_floor (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))
          rw [mul_comm (min _ _)]
          exact (hmono.map_min).symm
      simp only [hfl]
      ring
    have hlim : Tendsto (fun n : ℕ => σ2 * ∏ r, ((⌊min (s r : ℝ) (t r) * n⌋₊ : ℝ) / n)) atTop
        (𝓝 (σ2 * ∏ r, min (s r : ℝ) (t r))) :=
      (tendsto_finsetProd _ fun r _ => (tendsto_nat_floor_mul_div_atTop
        (le_min (s r).2.1 (t r).2.1)).comp tendsto_natCast_atTop_atTop).const_mul _
    exact hlim.congr' ((eventually_gt_atTop 0).mono fun n hn => (hC n hn).symm)
  obtain ⟨ν, hν, htight, hw, hmarg, hcont⟩ :=
    exists_weakConv_partialSumLInf (T := Fin d → Icc (0 : ℝ) 1)
    (m := fun n => n ^ d) (fun _ _ => μ) (fun n i => Measure.dirac (gridPoint d n i))
    (fun t => measurableSet_lowerOrthant _)
    (fun n _ y => (√((n ^ d : ℕ) : ℝ))⁻¹ * y) (fun n i => measurable_id.const_mul _)
    (fun n i => h2.const_mul _) isCompact_univ.totallyBounded
    (fun n i => by rw [integral_const_mul, h0, mul_zero]) (B := σ2)
    (fun n => by
      simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (n ^ d) with h | h
      · rw [h]; simpa using hσ0
      · rw [mul_div_cancel₀ _ (by exact_mod_cast h.ne')])
    (fun η hη => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (tendsto_natCast_mul_integral_indicator_inv_sqrt_mul h2 hη).comp
        (tendsto_pow_atTop hd.ne'))
    (N := fun u => ENNReal.ofReal (2 * (4 * Real.exp 1) ^ d * (2 + 1 / u) ^ ((2 : ℝ) * d)))
    (fun μ' _ ε hε => setPackingNumber_le_of_shatters_card_le μ'
      (𝒞 := range (lowerOrthant : (Fin d → ℝ) → Set (Fin d → ℝ)))
      (by rintro _ ⟨t, rfl⟩; exact measurableSet_lowerOrthant t) (V := d)
      (fun s hs => by simpa using card_le_of_shatters_lowerOrthant hs)
      (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩) hε)
    (setEntropyIntegral_mul_rpow_ne_top (by positivity) (by positivity))
    hequi (K := fun s t => σ2 * ∏ r, min (s r : ℝ) (t r)) hK
  exact ⟨ν, hν, htight, hw, fun k u g => hmarg k u g, hcont⟩

end Sheet

end EmpiricalProcess
