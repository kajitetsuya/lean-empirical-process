/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.IndependentProcessesCLT
import EmpiricalProcess.Donsker.Empirical
import EmpiricalProcess.Maximal.SubGaussian
import EmpiricalProcess.Maximal.UniformEntropy
import EmpiricalProcess.Donsker.Sequential
import EmpiricalProcess.Donsker.EntropyBound
import EmpiricalProcess.Entropy.Haussler
import EmpiricalProcess.VC.Examples

/-!
# Partial-sum processes on lattices

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12.2
"Partial-Sum Processes on Lattices" (pp. 319–322). For independent real `Y_{n1}, …, Y_{n m_n}`
and probability measures `Q_{n1}, …, Q_{n m_n}` on `(α, 𝒜)`, the process
`Sₙ(C) = ∑ᵢ Y_{ni} Q_{ni}(C)` is indexed by a class `𝒞` of measurable sets. Theorem 2.12.6
(p. 320) gives its weak convergence in `ℓ^∞(𝒞)` under a Lindeberg condition, the uniform entropy
condition, condition (2.12.7) and convergence of the covariances.

## Main results

* `exists_weakConv_partialSumLInf`: **Theorem 2.12.6**, for sets `c t` indexed by any totally
  bounded semimetric space `(T, ρ)` (the book's case is `T = 𝒞`, `ρ(C, D) = Q(C △ D)`), with
  the weights `Y_{ni}` realized as measurable functions on arbitrary coordinate spaces. The
  limit is a tight Borel law on `ℓ^∞(T)` with centred Gaussian marginals and almost all paths
  uniformly `ρ`-continuous.
* `exists_weakConv_partialSumLInf_classical`: **Example 2.12.3** (p. 319): the classical
  partial-sum process `n^{-1/2} ∑_{i ≤ nt} Yᵢ` on `[0, 1]` (cells `[0, t]`, Dirac measures at
  `i/n`), with Brownian-motion marginals; a non-vacuity check of Theorem 2.12.6 that exercises
  every hypothesis (half-lines have finite uniform entropy by Theorem 2.6.4).

Ingredients, each of independent use:
* `sqrt_sum_sq_mul_sub_le`, `edist_weightedMeasureVec_le`: the processes `Y_{ni} Q_{ni}` are
  measurelike for `Y_{ni}² Q_{ni}` (the display on p. 319), in the form
  `(∑ᵢ wᵢ² (Qᵢ(C) − Qᵢ(D))²)^{1/2} ≤ (∑ wᵢ²)^{1/2} μ(C △ D)^{1/2}` with `μ` the mixture
  `sqWeightMixture`.
* `youngInv_packingNumber_weightedMeasureVec_le`, `entropyModulus_weightedMeasureVec_le`,
  `exists_pos_eventually_outerLIntegral_entropyModulus_le`: the content of Lemma 2.11.6
  (p. 300: measurelike processes and the uniform entropy condition give the entropy condition
  (2.11.2)), in the forms used for the partial-sum processes.
* `packingNumber_range_le_of_edist_le`, `packingNumber_range_uncurry_le`,
  `packingNumber_range_toLp_le`: packing numbers under domination of distances.
* `entropyModulus_le_of_youngInv_le`, `entropyModulus_eq_zero_of_edist_eq_zero`: bounds on the
  random entropy modulus of Theorem 2.11.1 from scaled packing bounds.
* `entropyModulus_weightedMeasureVec_le`, `entropyModulus_weightedSqIncrVec_le`: pointwise
  entropy bounds for the partial-sum vectors and their squared increments.
* `exists_pos_eventually_measure_sqIncrSup_le`: the random radius
  `θₙ² = sup_{ρ(s,t)<δ} ∑ᵢ Y_{ni}² (Q_{ni}(c s) − Q_{ni}(c t))²` tends to zero in probability.
* `exists_pos_eventually_outerLIntegral_entropyModulus_le`: the random entropy condition in mean
  of `exists_weakConv_of_entropyModulus_of_lindeberg`.
* `measurable_iSup_enorm_sum_mul`: suprema `sup_j |∑ᵢ a_{ji} Vᵢ(xᵢ)|` over arbitrary index sets
  are measurable (lower semicontinuity), which gives the measurability hypothesis of
  Theorem 2.11.1 without separability.

## Deviations from the book (the library's own)

* **Route.** The book applies Theorem 2.11.1 with Lemma 2.11.6. For an uncountable index set
  the library's Theorem 2.11.1 (`EmpiricalProcess.Donsker.IndependentProcessesCLT`) assumes the
  step `θₙ → 0`, which the book derives with Hoffmann-Jørgensen's inequality; for countable `T`
  it is derived (`exists_weakConv_of_randomEntropy_countable`,
  `tendsto_measure_dist_pathVec_of_randomEntropy` in
  `EmpiricalProcess.Donsker.RandomEntropyCountable`). Here `T` is arbitrary, and `θₙ → 0` is
  proved directly for the partial-sum processes: truncation of `Y²` at `η²`, the Lindeberg
  condition, (2.12.7), and symmetrization plus chaining for the centred truncated part, whose
  summands are bounded by `η²`. The conclusion then follows from the mean form
  `exists_weakConv_of_entropyModulus_of_lindeberg`.
* **Index set.** `T` is any totally bounded semimetric space and `c : T → 𝒜`; the book's
  `T = 𝒞` with `ρ = L₁(Q)` is a special case. Total boundedness is a hypothesis; in the book's
  case it follows from the entropy hypothesis with `μ = Q` (finite packing numbers in `L₂(Q)`,
  and `Q(C △ D) = ‖1_C − 1_D‖²_{Q,2}`), p. 320; that derivation is
  `totallyBounded_of_dist_le_measureReal_symmDiff` in
  `EmpiricalProcess.Donsker.PartialSumExamplesMore`.
* **Uniform entropy.** The condition is a bound `D(ε, 𝒞, L₂(μ)) ≤ N(ε)` for every probability
  measure `μ`, with `∫₀¹ ψ₂⁻¹(N(ε)) dε < ∞` (`ψ₂⁻¹(m) = √(log(1 + m))`, packing numbers: the
  library's convention), instead of (2.5.1) over finitely discrete measures. The two forms are
  equivalent up to a factor 2 in `ε` (Problem 2.5.1, p. 197); that equivalence is not
  formalized. It is used only for the mixtures `∑ᵢ Y_{ni}² Q_{ni} / ∑ⱼ Y_{nj}²`. VC classes
  satisfy it by Theorem 2.6.4 (`setPackingNumber_le_haussler`).
* `∑ᵢ E Y_{ni}² = O(1)` is a uniform bound `B` (equivalent, since each term is finite).
* The Lindeberg condition is `∑ᵢ E Y_{ni}² 1{|Y_{ni}| > η} → 0`, as in the book.

## Elsewhere and not formalized

* Examples 2.12.4, 2.12.5 and 2.12.8 are in `EmpiricalProcess.Donsker.PartialSumExamples`;
  Example 2.12.9, the remarks on p. 321 (uniform convergence of `Qₙ` and the bracketing
  sufficient condition for (2.12.7)), Problems 2.12.1–2.12.2 and the derivation of total
  boundedness of `(𝒞, L₁(Q))` from the uniform entropy condition are in
  `EmpiricalProcess.Donsker.PartialSumExamplesMore`.
* Problems 2.12.3–2.12.8 are not formalized here. Problems 2.12.4, 2.12.7 and 2.12.8 are in
  `EmpiricalProcess.Donsker.SequentialProblems`; the reductions toward Problems 2.12.3, 2.12.5
  and 2.12.6 are in `EmpiricalProcess.Donsker.SequentialProblemsMore`, Problem 2.12.3 (through
  Theorem 2.11.9) in `EmpiricalProcess.Donsker.SequentialArray`, and Problems 2.12.5 and 2.12.6
  (partial: limit not identified) in `EmpiricalProcess.Donsker.SequentialHalfLine`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal symmDiff BoundedContinuousFunction

/-! ### Packing numbers under domination of distances -/

section Packing

variable {T X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- If `d(v s, v t) ≤ L d(u s, u t)` with `L > 0`, then `D(ε, range v) ≤ D(ε / L, range u)`. -/
theorem packingNumber_range_le_of_edist_le {v : T → Y} {u : T → X} {L : ℝ≥0} (hL : 0 < L)
    (h : ∀ s t, edist (v s) (v t) ≤ L * edist (u s) (u t)) (ε : ℝ≥0) :
    Metric.packingNumber ε (range v) ≤ Metric.packingNumber (ε / L) (range u) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [range_eq_empty]
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hsep => ?_
  have hpre : ∀ w ∈ C, ∃ t, v t = w := fun w hw => hC hw
  choose! pre hpre using hpre
  have hsep' : ∀ w ∈ C, ∀ w' ∈ C, w ≠ w' →
      ((ε / L : ℝ≥0) : ℝ≥0∞) < edist (u (pre w)) (u (pre w')) := by
    intro w hw w' hw' hne
    have h1 := hsep hw hw' hne
    rw [← hpre w hw, ← hpre w' hw'] at h1
    have h2 := h1.trans_le (h _ _)
    rw [ENNReal.coe_div hL.ne']
    exact ENNReal.div_lt_of_lt_mul' h2
  have hinj : InjOn (fun w => u (pre w)) C := by
    intro w hw w' hw' hww
    by_contra hne
    have := hsep' w hw w' hw' hne
    simp only at hww
    rw [hww, edist_self] at this
    exact absurd this (not_lt.2 bot_le)
  rw [← hinj.encard_image]
  refine le_iSup_of_le ((fun w => u (pre w)) '' C) (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))
  · rintro _ ⟨w, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne
    exact hsep' w hw w' hw' fun h => hne (h ▸ rfl)

/-- **Packing numbers of a two-parameter family.** If
`d(Φ s t, Φ s' t') ≤ L (d(u s, u s') + d(u t, u t'))` and `4 L ε' ≤ ε`, then
`D(ε, {Φ s t}) ≤ D(ε', range u)²`. A form of `packingNumber_image2_le_of_mul_le` in which `Φ`
need not factor through `u`. -/
theorem packingNumber_range_uncurry_le {Φ : T → T → Y} {u : T → X} {L ε ε' : ℝ≥0}
    (h : ∀ s t s' t', edist (Φ s t) (Φ s' t') ≤ L * (edist (u s) (u s') + edist (u t) (u t')))
    (hε : 4 * L * ε' ≤ ε) :
    Metric.packingNumber ε (range (Function.uncurry Φ)) ≤
      Metric.packingNumber ε' (range u) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [range_eq_empty]
  -- a choice of preimages in `range u`
  have hpre : ∀ p ∈ range u, ∃ t, u t = p := fun p hp => hp
  choose! pre hpre using hpre
  set Ψ : X → X → Y := fun p q => Φ (pre p) (pre q)
  have hΨ : ∀ p ∈ range u, ∀ q ∈ range u, ∀ p' ∈ range u, ∀ q' ∈ range u,
      edist (Ψ p q) (Ψ p' q') ≤ L * (edist p p' + edist q q') := by
    intro p hp q hq p' hp' q' hq'
    have := h (pre p) (pre q) (pre p') (pre q')
    rwa [hpre p hp, hpre q hq, hpre p' hp', hpre q' hq'] at this
  have h0 : ∀ s t, edist (Φ s t) (Ψ (u s) (u t)) = 0 := by
    intro s t
    have := h s t (pre (u s)) (pre (u t))
    rw [hpre _ ⟨s, rfl⟩, hpre _ ⟨t, rfl⟩, edist_self, edist_self, add_zero, mul_zero] at this
    exact le_antisymm this bot_le
  have hcmp : ∀ p p' : T × T, edist (Function.uncurry Φ p) (Function.uncurry Φ p') ≤
      (1 : ℝ≥0) * edist (Ψ (u p.1) (u p.2)) (Ψ (u p'.1) (u p'.2)) := by
    intro p p'
    rw [ENNReal.coe_one, one_mul]
    calc edist (Function.uncurry Φ p) (Function.uncurry Φ p')
        ≤ edist (Φ p.1 p.2) (Ψ (u p.1) (u p.2)) +
            edist (Ψ (u p.1) (u p.2)) (Ψ (u p'.1) (u p'.2)) +
            edist (Ψ (u p'.1) (u p'.2)) (Φ p'.1 p'.2) := edist_triangle4 _ _ _ _
      _ = _ := by rw [h0, edist_comm (Ψ (u p'.1) (u p'.2)) (Φ p'.1 p'.2), h0, zero_add,
          add_zero]
  calc Metric.packingNumber ε (range (Function.uncurry Φ))
      ≤ Metric.packingNumber (ε / 1) (range fun p : T × T => Ψ (u p.1) (u p.2)) :=
        packingNumber_range_le_of_edist_le one_pos hcmp ε
    _ ≤ Metric.packingNumber ε (image2 Ψ (range u) (range u)) := by
        rw [div_one]
        refine packingNumber_mono_set ?_ ε
        rintro _ ⟨p, rfl⟩
        exact mem_image2_of_mem ⟨p.1, rfl⟩ ⟨p.2, rfl⟩
    _ ≤ _ := packingNumber_image2_le_of_mul_le hΨ hε

end Packing

/-! ### Indicators in `L₂` of a mixture -/

section Mixture

variable {α : Type*} [MeasurableSpace α] {T : Type*}

/-- Packing numbers of the `L₂(Q)`-classes of a family of functions in `𝓕` are bounded by the
packing number `D(ε, 𝓕, L₂(Q))`. -/
theorem packingNumber_range_toLp_le {Q : Measure α} {f : T → α → ℝ} (hf : ∀ t, MemLp (f t) 2 Q)
    {𝓕 : Set (α → ℝ)} (hf𝓕 : ∀ t, f t ∈ 𝓕) (ε : ℝ≥0) :
    Metric.packingNumber ε (range fun t => (hf t).toLp (f t)) ≤ lpPackingNumber 2 Q ε 𝓕 := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [range_eq_empty]
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hsep => ?_
  have hpre : ∀ w ∈ C, ∃ t, (hf t).toLp (f t) = w := fun w hw => hC hw
  choose! pre hpre using hpre
  have hd : ∀ w ∈ C, ∀ w' ∈ C, edist w w' = eLpNorm (f (pre w) - f (pre w')) 2 Q := by
    intro w hw w' hw'
    calc edist w w' = edist ((hf _).toLp (f (pre w))) ((hf _).toLp (f (pre w'))) := by
          rw [hpre w hw, hpre w' hw']
      _ = _ := Lp.edist_toLp_toLp _ _ _ _
  have hinj : InjOn (fun w => f (pre w)) C := by
    intro w hw w' hw' hww
    rw [← hpre w hw, ← hpre w' hw']
    simp only at hww
    simp_rw [hww]
  rw [← hinj.encard_image]
  refine le_iSup_of_le ((fun w => f (pre w)) '' C) (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))
  · rintro _ ⟨w, -, rfl⟩
    exact hf𝓕 _
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne
    have hne' : w ≠ w' := fun h => hne (h ▸ rfl)
    have h1 : (ε : ℝ≥0∞) < edist w w' := hsep hw hw' hne'
    show (ε : ℝ≥0∞) < eLpNorm (f (pre w) - f (pre w')) 2 Q
    rwa [hd w hw w' hw'] at h1

/-- The mixture `∑ᵢ (wᵢ² / ∑ⱼ wⱼ²) Qᵢ` of measures `Qᵢ` with weights proportional to `wᵢ²`. For
`Qᵢ` probability measures and `w ≠ 0` it is a probability measure
(`isProbabilityMeasure_sqWeightMixture`). -/
noncomputable def sqWeightMixture {m : ℕ} (Q : Fin m → Measure α) (w : Fin m → ℝ) :
    Measure α :=
  ∑ i, ENNReal.ofReal (w i ^ 2 / ∑ j, w j ^ 2) • Q i

theorem sqWeightMixture_apply_toReal {m : ℕ} (Q : Fin m → Measure α)
    [∀ i, IsProbabilityMeasure (Q i)] (w : Fin m → ℝ) (A : Set α) :
    (sqWeightMixture Q w A).toReal = ∑ i, w i ^ 2 / (∑ j, w j ^ 2) * (Q i A).toReal := by
  rw [sqWeightMixture, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _))]

theorem isProbabilityMeasure_sqWeightMixture {m : ℕ} (Q : Fin m → Measure α)
    [∀ i, IsProbabilityMeasure (Q i)] {w : Fin m → ℝ} (hw : 0 < ∑ j, w j ^ 2) :
    IsProbabilityMeasure (sqWeightMixture Q w) := by
  have hfin : sqWeightMixture Q w univ ≠ ⊤ := by
    rw [sqWeightMixture, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal hfin, sqWeightMixture_apply_toReal]
  simp only [measure_univ, ENNReal.toReal_one, mul_one]
  rw [← Finset.sum_div, div_self hw.ne', ENNReal.ofReal_one]

/-- `|Q(C) − Q(D)| ≤ Q(C △ D)` for a finite measure. -/
theorem abs_toReal_measure_sub_le_symmDiff (Q : Measure α) [IsFiniteMeasure Q] (C D : Set α) :
    |(Q C).toReal - (Q D).toReal| ≤ (Q (C ∆ D)).toReal := by
  have h : ∀ A B : Set α, (Q A).toReal ≤ (Q (A ∆ B)).toReal + (Q B).toReal := by
    intro A B
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono fun x hx => ?_).trans (measure_union_le _ _))
    by_cases hB : x ∈ B
    · exact Or.inr hB
    · exact Or.inl (Or.inl ⟨hx, hB⟩)
  have h1 := h C D
  have h2 := h D C
  rw [symmDiff_comm] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **The weighted increment bound.** For probability measures `Qᵢ`, weights `wᵢ` and
`S = ∑ wᵢ²`,
`(∑ᵢ wᵢ² (Qᵢ(C) − Qᵢ(D))²)^{1/2} ≤ S^{1/2} μ(C △ D)^{1/2}` with `μ` the mixture
`∑ᵢ (wᵢ² / S) Qᵢ` (`sqWeightMixture`). (The proof of Theorem 2.12.6, p. 320: the processes
`Y_{ni} Q_{ni}` are measurelike for the measures `Y_{ni}² Q_{ni}`.) -/
theorem sqrt_sum_sq_mul_sub_le {m : ℕ} (Q : Fin m → Measure α)
    [∀ i, IsProbabilityMeasure (Q i)] (w : Fin m → ℝ) (C D : Set α) :
    √(∑ i, (w i * (Q i C).toReal - w i * (Q i D).toReal) ^ 2) ≤
      √(∑ j, w j ^ 2) * √((sqWeightMixture Q w (C ∆ D)).toReal) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [sqWeightMixture_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hq : ∀ A, 0 ≤ (Q i A).toReal ∧ (Q i A).toReal ≤ 1 := fun A =>
    ⟨ENNReal.toReal_nonneg, by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  have hd := abs_toReal_measure_sub_le_symmDiff (Q i) C D
  have hsq : ((Q i C).toReal - (Q i D).toReal) ^ 2 ≤ (Q i (C ∆ D)).toReal := by
    have h1 : |(Q i C).toReal - (Q i D).toReal| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [hq C, hq D], by linarith [hq C, hq D]⟩
    calc ((Q i C).toReal - (Q i D).toReal) ^ 2 = |(Q i C).toReal - (Q i D).toReal| ^ 2 :=
          (sq_abs _).symm
      _ ≤ |(Q i C).toReal - (Q i D).toReal| := by
          nlinarith [abs_nonneg ((Q i C).toReal - (Q i D).toReal)]
      _ ≤ _ := hd
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j)).eq_or_lt with
    hS | hS
  · have hw : w i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (w j)).1 hS.symm i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp [hw]
  · rw [← mul_sub, mul_pow]
    have : (∑ i, w i ^ 2) * ((w i ^ 2 / ∑ j, w j ^ 2) * (Q i (C ∆ D)).toReal) =
        w i ^ 2 * (Q i (C ∆ D)).toReal := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

/-- Minkowski's inequality for finite sums:
`(∑ (aᵢ + bᵢ)²)^{1/2} ≤ (∑ aᵢ²)^{1/2} + (∑ bᵢ²)^{1/2}`. -/
theorem sqrt_sum_sq_add_le {m : ℕ} (a b : Fin m → ℝ) :
    √(∑ i, (a i + b i) ^ 2) ≤ √(∑ i, a i ^ 2) + √(∑ i, b i ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 b)
  rw [← WithLp.toLp_add] at h
  simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Pi.add_apply, Real.norm_eq_abs,
    sq_abs] using h

end Mixture

/-! ### Bounds on the random entropy modulus -/

section EntropyModulus

variable {T : Type*} [PseudoMetricSpace T]

/-- **The entropy modulus from a scaled packing bound.** If
`ψ₂⁻¹(D(ε, range v)) ≤ h(ε / r)` for all `ε > 0` (with `r > 0`), and `θ > 0` bounds the distances
`‖v s − v t‖` over the pairs with `ρ(s, t) < δ`, then
`entropyModulus v δ ≤ r ∫₀^{θ/r} h(u) du`. -/
theorem entropyModulus_le_of_youngInv_le {m : ℕ} {v : T → EuclideanSpace ℝ (Fin m)} {δ r : ℝ}
    (hr : 0 < r) {h : ℝ → ℝ≥0∞}
    (hpack : ∀ ε : ℝ, 0 < ε →
      youngInv (psiExp 2) (packingNumber ε.toNNReal (range v)) ≤ h (ε / r))
    {θ : ℝ≥0} (hθ : 0 < θ) (hadm : ∀ s t, dist s t < δ → edist (v s) (v t) ≤ θ) :
    entropyModulus v δ ≤ ENNReal.ofReal r * ∫⁻ u in Ioc (0 : ℝ) (θ / r), h u := by
  have e1 : r * ((θ : ℝ) / r) = θ := by field_simp
  have hcv := setLIntegral_Ioc_mul_left hr ((θ : ℝ) / r) (fun ε => h (ε / r))
  rw [e1] at hcv
  have e2 : ∀ u : ℝ, r * u / r = u := fun u => by field_simp
  simp only [e2] at hcv
  calc entropyModulus v δ ≤ coveringIntegral (psiExp 2) (range v) θ :=
        iInf_le_of_le θ (iInf_le_of_le hθ (iInf_le_of_le hadm le_rfl))
    _ ≤ ∫⁻ ε in Ioc (0 : ℝ) θ, h (ε / r) :=
        setLIntegral_mono' measurableSet_Ioc fun ε hε => hpack ε hε.1
    _ = _ := hcv

/-- The entropy modulus of a map with all distances zero vanishes. -/
theorem entropyModulus_eq_zero_of_edist_eq_zero {m : ℕ} {v : T → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ s t, edist (v s) (v t) = 0) (δ : ℝ) : entropyModulus v δ = 0 := by
  set c := youngInv (psiExp 2) 1 with hc
  have hct : c ≠ ⊤ := by
    rw [hc, youngInv_psiExp one_le_two ENNReal.one_ne_top]
    exact ENNReal.ofReal_ne_top
  have hbd : ∀ θ : ℝ≥0, 0 < θ → entropyModulus v δ ≤ c * θ := by
    intro θ hθ
    refine (iInf_le_of_le θ (iInf_le_of_le hθ (iInf_le_of_le
      (fun s t _ => (hv s t).le.trans bot_le) le_rfl))).trans ?_
    have hdiam : Metric.ediam (range v) ≤ 0 := Metric.ediam_le fun x hx y hy => by
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact (hv s t).le
    calc coveringIntegral (psiExp 2) (range v) θ ≤ ∫⁻ _ in Ioc (0 : ℝ) θ, c := by
          refine setLIntegral_mono' measurableSet_Ioc fun ε _ => youngInv_mono _ ?_
          have := packingNumber_le_one_of_ediam_le (A := range v) (η := ε.toNNReal)
            (hdiam.trans bot_le)
          exact_mod_cast this
      _ = c * θ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  lift c to ℝ≥0 using hct with c'
  have hpos : 0 < ε / (c' + 1) := div_pos hε (by positivity)
  refine (hbd _ hpos).trans ?_
  rw [zero_add, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have h0 := NNReal.coe_nonneg ε
  nlinarith [NNReal.coe_nonneg c']

end EntropyModulus

/-! ### The vectors of the partial-sum process at a fixed sample -/

section Vectors

variable {α : Type*} [MeasurableSpace α] {T : Type*} {m : ℕ}

/-- `0 ≤ Q(C) ≤ 1` for a probability measure. -/
theorem toReal_measure_mem_Icc (Q : Measure α) [IsProbabilityMeasure Q] (C : Set α) :
    0 ≤ (Q C).toReal ∧ (Q C).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩

/-- The `L₂(Q)`-class of the indicator of a measurable set. -/
noncomputable def indicatorToLp (Q : Measure α) [IsFiniteMeasure Q] {C : Set α}
    (hC : MeasurableSet C) : Lp ℝ 2 Q :=
  (memLp_indicator_const 2 hC.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top Q C))).toLp
    (C.indicator (1 : α → ℝ))

theorem edist_indicatorToLp (Q : Measure α) [IsFiniteMeasure Q] {C D : Set α}
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    edist (indicatorToLp Q hC) (indicatorToLp Q hD) =
      ENNReal.ofReal √((Q (C ∆ D)).toReal) := by
  rw [indicatorToLp, indicatorToLp, Lp.edist_toLp_toLp,
    eLpNorm_indicator_sub_indicator hC hD (by norm_num) (by norm_num),
    ← ENNReal.ofReal_toReal (measure_ne_top Q (C ∆ D)),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ENNReal.toReal_ofReal
      ENNReal.toReal_nonneg, Real.sqrt_eq_rpow]
  norm_num

/-- Packing numbers of indicator classes in `L₂(Q)` are bounded by the set packing numbers. -/
theorem packingNumber_range_indicatorToLp_le (Q : Measure α) [IsFiniteMeasure Q]
    {c : T → Set α} (hc : ∀ t, MeasurableSet (c t)) (ε : ℝ≥0) :
    Metric.packingNumber ε (range fun t => indicatorToLp Q (hc t)) ≤
      setPackingNumber 2 Q ε (range c) :=
  packingNumber_range_toLp_le (f := fun t => (c t).indicator (1 : α → ℝ))
    (𝓕 := (fun C : Set α => C.indicator (1 : α → ℝ)) '' range c) _
    (fun t => ⟨c t, ⟨t, rfl⟩, rfl⟩) ε

/-- The value vector `(wᵢ Qᵢ(c t))ᵢ ∈ ℝ^m` of the partial-sum process at a fixed sample with
weights `wᵢ = Y_{ni}`. -/
noncomputable def weightedMeasureVec (Q : Fin m → Measure α) (c : T → Set α) (w : Fin m → ℝ)
    (t : T) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => w i * (Q i (c t)).toReal

/-- The value vector `(wᵢ (Qᵢ(c s) − Qᵢ(c t))²)ᵢ` of the squared increments. -/
noncomputable def weightedSqIncrVec (Q : Fin m → Measure α) (c : T → Set α) (w : Fin m → ℝ)
    (s t : T) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => w i * ((Q i (c s)).toReal - (Q i (c t)).toReal) ^ 2

instance isFiniteMeasure_sqWeightMixture (Q : Fin m → Measure α)
    [∀ i, IsFiniteMeasure (Q i)] (w : Fin m → ℝ) : IsFiniteMeasure (sqWeightMixture Q w) := by
  refine ⟨?_⟩
  rw [sqWeightMixture, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (measure_lt_top _ _)

variable (Q : Fin m → Measure α) [∀ i, IsProbabilityMeasure (Q i)] {c : T → Set α}
  (hc : ∀ t, MeasurableSet (c t)) (w : Fin m → ℝ)

/-- `‖v s − v t‖ ≤ S^{1/2} ‖1_{c s} − 1_{c t}‖_{L₂(μ)}` for the value vectors, `S = ∑ wᵢ²`, `μ`
the mixture `sqWeightMixture Q w`. -/
theorem edist_weightedMeasureVec_le (s t : T) :
    edist (weightedMeasureVec Q c w s) (weightedMeasureVec Q c w t) ≤
      (√(∑ j, w j ^ 2)).toNNReal *
        edist (indicatorToLp (sqWeightMixture Q w) (hc s))
          (indicatorToLp (sqWeightMixture Q w) (hc t)) := by
  rw [edist_indicatorToLp, edist_dist, EuclideanSpace.dist_eq, ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [weightedMeasureVec, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact sqrt_sum_sq_mul_sub_le Q w _ _

/-- `‖Φ(s, t) − Φ(s', t')‖ ≤ 2 S^{1/2} (‖1_{c s} − 1_{c s'}‖ + ‖1_{c t} − 1_{c t'}‖)` in `L₂(μ)`
for the squared-increment vectors. -/
theorem edist_weightedSqIncrVec_le (s t s' t' : T) :
    edist (weightedSqIncrVec Q c w s t) (weightedSqIncrVec Q c w s' t') ≤
      (2 * √(∑ j, w j ^ 2)).toNNReal *
        (edist (indicatorToLp (sqWeightMixture Q w) (hc s))
            (indicatorToLp (sqWeightMixture Q w) (hc s')) +
          edist (indicatorToLp (sqWeightMixture Q w) (hc t))
            (indicatorToLp (sqWeightMixture Q w) (hc t'))) := by
  set μ := sqWeightMixture Q w
  rw [edist_indicatorToLp, edist_indicatorToLp, edist_dist, EuclideanSpace.dist_eq,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ENNReal.ofReal_coe_nnreal.symm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [weightedSqIncrVec, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  rw [Real.coe_toNNReal _ (by positivity)]
  set q : T → Fin m → ℝ := fun t i => (Q i (c t)).toReal with hq
  set a : Fin m → ℝ := fun i => 2 * |w i * q s i - w i * q s' i| with ha
  set b : Fin m → ℝ := fun i => 2 * |w i * q t i - w i * q t' i| with hb
  have hpt : ∀ i, (w i * (q s i - q t i) ^ 2 - w i * (q s' i - q t' i) ^ 2) ^ 2 ≤
      (a i + b i) ^ 2 := by
    intro i
    have h1 := toReal_measure_mem_Icc (Q i) (c s)
    have h2 := toReal_measure_mem_Icc (Q i) (c t)
    have h3 := toReal_measure_mem_Icc (Q i) (c s')
    have h4 := toReal_measure_mem_Icc (Q i) (c t')
    have hAB : |(q s i - q t i) + (q s' i - q t' i)| ≤ 2 := by
      simp only [hq]
      rw [abs_le]; constructor <;> linarith
    have hA : |(q s i - q t i) - (q s' i - q t' i)| ≤ |q s i - q s' i| + |q t i - q t' i| := by
      have : (q s i - q t i) - (q s' i - q t' i) = (q s i - q s' i) - (q t i - q t' i) := by ring
      rw [this]
      exact abs_sub _ _
    have hdiff : |w i * (q s i - q t i) ^ 2 - w i * (q s' i - q t' i) ^ 2| ≤ a i + b i := by
      have e : w i * (q s i - q t i) ^ 2 - w i * (q s' i - q t' i) ^ 2 =
          w i * (((q s i - q t i) - (q s' i - q t' i)) *
            ((q s i - q t i) + (q s' i - q t' i))) := by ring
      have ea : a i = 2 * (|w i| * |q s i - q s' i|) := by
        simp only [ha]; rw [← mul_sub, abs_mul]
      have eb : b i = 2 * (|w i| * |q t i - q t' i|) := by
        simp only [hb]; rw [← mul_sub, abs_mul]
      rw [e, abs_mul, abs_mul, ea, eb]
      have := mul_le_mul hA hAB (abs_nonneg _) (by positivity)
      nlinarith [abs_nonneg (w i)]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  calc √(∑ i, (w i * (q s i - q t i) ^ 2 - w i * (q s' i - q t' i) ^ 2) ^ 2)
      ≤ √(∑ i, (a i + b i) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hpt i)
    _ ≤ √(∑ i, a i ^ 2) + √(∑ i, b i ^ 2) := sqrt_sum_sq_add_le a b
    _ ≤ 2 * √(∑ j, w j ^ 2) * √((μ (c s ∆ c s')).toReal) +
          2 * √(∑ j, w j ^ 2) * √((μ (c t ∆ c t')).toReal) := by
        have hsc : ∀ u v : T, √(∑ i, (2 * |w i * q u i - w i * q v i|) ^ 2) =
            2 * √(∑ i, (w i * q u i - w i * q v i) ^ 2) := by
          intro u v
          simp_rw [mul_pow, sq_abs, ← Finset.mul_sum]
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [hsc s s', hsc t t', mul_assoc, mul_assoc]
        gcongr
        · exact sqrt_sum_sq_mul_sub_le Q w _ _
        · exact sqrt_sum_sq_mul_sub_le Q w _ _
    _ = _ := by ring

end Vectors

/-! ### Pointwise entropy bounds under a uniform entropy condition -/

section PointwiseEntropy

variable {α : Type*} [MeasurableSpace α] {T : Type*} [PseudoMetricSpace T] {m : ℕ}
  (Q : Fin m → Measure α) [∀ i, IsProbabilityMeasure (Q i)] {c : T → Set α}
  (hc : ∀ t, MeasurableSet (c t)) {N : ℝ → ℝ≥0∞}
  (hN : ∀ μ : Measure α, IsProbabilityMeasure μ → ∀ ε : ℝ, 0 < ε →
    (setPackingNumber 2 μ (ENNReal.ofReal ε) (range c) : ℝ≥0∞) ≤ N ε)
  (w : Fin m → ℝ)

/-- The uniform entropy integral `J(r) = ∫₀^r ψ₂⁻¹(N(u)) du` of a bound `N` on the set packing
numbers (the library's packing / `ψ₂⁻¹` convention). -/
noncomputable def setEntropyIntegral (N : ℝ → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0 : ℝ) r, youngInv (psiExp 2) (N u)

theorem setEntropyIntegral_mono (N : ℝ → ℝ≥0∞) {r r' : ℝ} (h : r ≤ r') :
    setEntropyIntegral N r ≤ setEntropyIntegral N r' :=
  lintegral_mono_set (Ioc_subset_Ioc_right h)

/-- The scale conversion `ofReal (ε / s) = ε₊ / s₊` for `ε ≥ 0`. -/
theorem ofReal_div_eq_coe_toNNReal_div {ε : ℝ} (s : ℝ) (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε / s) = ((ε.toNNReal / s.toNNReal : ℝ≥0) : ℝ≥0∞) := by
  rw [← Real.toNNReal_div hε]
  rfl

include hc hN in
omit [PseudoMetricSpace T] in
/-- **Packing numbers of the value vectors** (Lemma 2.11.6 in the form used in the proof of
Theorem 2.12.6, p. 320): if `S = ∑ wᵢ² > 0`, then
`ψ₂⁻¹(D(ε, {(wᵢ Qᵢ(c t))ᵢ})) ≤ ψ₂⁻¹(N(ε / S^{1/2}))`. -/
theorem youngInv_packingNumber_weightedMeasureVec_le (hS : 0 < ∑ j, w j ^ 2) {ε : ℝ}
    (hε : 0 < ε) :
    youngInv (psiExp 2) (packingNumber ε.toNNReal (range (weightedMeasureVec Q c w))) ≤
      youngInv (psiExp 2) (N (ε / √(∑ j, w j ^ 2))) := by
  have := isProbabilityMeasure_sqWeightMixture Q hS
  have hL : 0 < (√(∑ j, w j ^ 2)).toNNReal := Real.toNNReal_pos.2 (Real.sqrt_pos.2 hS)
  refine youngInv_mono _ ?_
  have h1 := packingNumber_range_le_of_edist_le hL (edist_weightedMeasureVec_le Q hc w)
    ε.toNNReal
  have h2 := packingNumber_range_indicatorToLp_le (sqWeightMixture Q w) hc
    (ε.toNNReal / (√(∑ j, w j ^ 2)).toNNReal)
  have h3 := hN (sqWeightMixture Q w) inferInstance (ε / √(∑ j, w j ^ 2))
    (div_pos hε (Real.sqrt_pos.2 hS))
  rw [ofReal_div_eq_coe_toNNReal_div _ hε.le] at h3
  exact (ENat.toENNReal_le.2 (h1.trans h2)).trans h3

include hc hN in
omit [PseudoMetricSpace T] in
/-- Packing numbers of the squared-increment vectors: if `S = ∑ wᵢ² > 0`, then
`ψ₂⁻¹(D(ε, {(wᵢ (Qᵢ(c s) − Qᵢ(c t))²)ᵢ})) ≤ 2 ψ₂⁻¹(N(ε / (8 S^{1/2})))`. -/
theorem youngInv_packingNumber_weightedSqIncrVec_le (hS : 0 < ∑ j, w j ^ 2) {ε : ℝ}
    (hε : 0 < ε) :
    youngInv (psiExp 2)
        (packingNumber ε.toNNReal (range (Function.uncurry (weightedSqIncrVec Q c w)))) ≤
      2 * youngInv (psiExp 2) (N (ε / (8 * √(∑ j, w j ^ 2)))) := by
  have := isProbabilityMeasure_sqWeightMixture Q hS
  have hs := Real.sqrt_pos.2 hS
  set s := √(∑ j, w j ^ 2)
  have h1 := packingNumber_range_uncurry_le (Φ := weightedSqIncrVec Q c w)
    (L := (2 * s).toNNReal) (ε := ε.toNNReal) (ε' := ε.toNNReal / (8 * s).toNNReal)
    (edist_weightedSqIncrVec_le Q hc w) (by
      rw [← NNReal.coe_le_coe]
      push_cast
      have e : ((8 * s).toNNReal : ℝ) = 8 * s := Real.coe_toNNReal _ (by positivity)
      have e2 : ((2 * s).toNNReal : ℝ) = 2 * s := Real.coe_toNNReal _ (by positivity)
      have e3 : (ε.toNNReal : ℝ) = ε := Real.coe_toNNReal _ hε.le
      simp only [e, e2, e3]
      exact le_of_eq (by field_simp; ring))
  have h2 := packingNumber_range_indicatorToLp_le (sqWeightMixture Q w) hc
    (ε.toNNReal / (8 * s).toNNReal)
  have h3 := hN (sqWeightMixture Q w) inferInstance (ε / (8 * s)) (div_pos hε (by positivity))
  rw [ofReal_div_eq_coe_toNNReal_div _ hε.le] at h3
  have h4 : (packingNumber ε.toNNReal (range (Function.uncurry (weightedSqIncrVec Q c w))) :
      ℝ≥0∞) ≤ N (ε / (8 * s)) ^ 2 := by
    refine (ENat.toENNReal_le.2 h1).trans ?_
    rw [ENat.toENNReal_pow]
    exact pow_le_pow_left₀ bot_le ((ENat.toENNReal_le.2 h2).trans h3) 2
  exact (youngInv_mono _ h4).trans (youngInv_psiExp_two_sq_le _)

/-- The supremum `sup_{ρ(s,t)<δ} ∑ᵢ wᵢ² (Qᵢ(c s) − Qᵢ(c t))²`: the square of the random radius
`θₙ` of the proof of Theorem 2.11.1 (p. 298) for the partial-sum process. -/
noncomputable def sqIncrSup (Q : Fin m → Measure α) (c : T → Set α) (w : Fin m → ℝ) (δ : ℝ) :
    ℝ≥0∞ :=
  ⨆ (s : T) (t : T) (_ : dist s t < δ),
    ENNReal.ofReal (∑ i, w i ^ 2 * ((Q i (c s)).toReal - (Q i (c t)).toReal) ^ 2)

omit [PseudoMetricSpace T] in
theorem sum_sq_mul_sq_sub_le (s t : T) :
    ∑ i, w i ^ 2 * ((Q i (c s)).toReal - (Q i (c t)).toReal) ^ 2 ≤ ∑ j, w j ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := toReal_measure_mem_Icc (Q i) (c s)
  have h2 := toReal_measure_mem_Icc (Q i) (c t)
  have : ((Q i (c s)).toReal - (Q i (c t)).toReal) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (w i)]

theorem sqIncrSup_le (δ : ℝ) : sqIncrSup Q c w δ ≤ ENNReal.ofReal (∑ j, w j ^ 2) :=
  iSup_le fun s => iSup_le fun t => iSup_le fun _ =>
    ENNReal.ofReal_le_ofReal (sum_sq_mul_sq_sub_le Q w s t)

omit [PseudoMetricSpace T] [∀ i, IsProbabilityMeasure (Q i)] in
theorem edist_weightedMeasureVec_eq (s t : T) :
    edist (weightedMeasureVec Q c w s) (weightedMeasureVec Q c w t) =
      ENNReal.ofReal √(∑ i, w i ^ 2 * ((Q i (c s)).toReal - (Q i (c t)).toReal) ^ 2) := by
  rw [edist_dist, EuclideanSpace.dist_eq]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [weightedMeasureVec, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  ring

include hc hN in
/-- **The pointwise bound on the entropy modulus of the partial-sum process.** With
`a = (∑ wᵢ²)^{1/2}`, `J` the entropy integral of `N`, and any `τ ∈ (0, 1]`, `γ > 0`, `M > 0`,
`entropyModulus ≤ a J(τ) + J(1) (γ + M 1{θ² > τ²γ²} + a² / M)`, where `θ² = sqIncrSup`. -/
theorem entropyModulus_weightedMeasureVec_le (δ : ℝ) {τ γ M : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hγ : 0 < γ) (hM : 0 < M) :
    entropyModulus (weightedMeasureVec Q c w) δ ≤
      ENNReal.ofReal √(∑ j, w j ^ 2) * setEntropyIntegral N τ +
        setEntropyIntegral N 1 * (ENNReal.ofReal γ +
          ENNReal.ofReal M * (if ENNReal.ofReal (τ ^ 2 * γ ^ 2) < sqIncrSup Q c w δ then 1
            else 0) + ENNReal.ofReal (∑ j, w j ^ 2) / ENNReal.ofReal M) := by
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j)).eq_or_lt with
    hS | hS
  · rw [entropyModulus_eq_zero_of_edist_eq_zero (fun s t => le_antisymm
      ((edist_weightedMeasureVec_le Q hc w s t).trans (by rw [← hS]; simp)) bot_le)]
    exact bot_le
  set S := ∑ j, w j ^ 2
  set a := √S with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hS
  have haS : a ^ 2 = S := Real.sq_sqrt hS.le
  set W := sqIncrSup Q c w δ
  have hWt : W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sqIncrSup_le Q w (c := c) δ)
  set wr := W.toReal
  have hwr0 : 0 ≤ wr := ENNReal.toReal_nonneg
  have hwrS : wr ≤ S := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (sqIncrSup_le Q w (c := c) δ)
    rwa [ENNReal.toReal_ofReal hS.le] at this
  set θr := max (τ * a) √wr
  have hθ0 : 0 < θr := lt_max_of_lt_left (mul_pos hτ0 ha0)
  have hadm : ∀ s t, dist s t < δ → edist (weightedMeasureVec Q c w s)
      (weightedMeasureVec Q c w t) ≤ θr.toNNReal := by
    intro s t hst
    rw [edist_weightedMeasureVec_eq, ENNReal.ofReal_coe_nnreal.symm.trans
      (by rw [Real.coe_toNNReal _ hθ0.le])]
    refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt ?_).trans (le_max_right _ _))
    have : ENNReal.ofReal (∑ i, w i ^ 2 * ((Q i (c s)).toReal - (Q i (c t)).toReal) ^ 2) ≤ W :=
      le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl))
    exact (ENNReal.ofReal_le_iff_le_toReal hWt).1 this
  have hEM := entropyModulus_le_of_youngInv_le (h := fun u => youngInv (psiExp 2) (N u)) ha0
    (fun ε hε => youngInv_packingNumber_weightedMeasureVec_le Q hc hN w hS hε)
    (Real.toNNReal_pos.2 hθ0) hadm
  rw [Real.coe_toNNReal _ hθ0.le] at hEM
  change _ ≤ ENNReal.ofReal a * setEntropyIntegral N (θr / a) at hEM
  refine hEM.trans ?_
  by_cases hcase : wr ≤ τ ^ 2 * a ^ 2
  · have hsq : √wr ≤ τ * a := by
      rw [show τ ^ 2 * a ^ 2 = (τ * a) ^ 2 by ring] at hcase
      exact Real.sqrt_le_left (by positivity) |>.mpr hcase |>.trans_eq rfl
    have hθr : θr = τ * a := max_eq_left hsq
    have : θr / a = τ := by
      rw [hθr]; field_simp
    rw [this]
    exact le_self_add
  · push Not at hcase
    have hθa : θr / a ≤ 1 := by
      rw [div_le_one ha0]
      refine max_le (by nlinarith) ?_
      rw [ha]
      exact Real.sqrt_le_sqrt hwrS
    refine le_add_left ?_
    rw [mul_comm]
    refine mul_le_mul' (setEntropyIntegral_mono N hθa) ?_
    by_cases hag : a < γ
    · exact le_add_right (le_add_right (ENNReal.ofReal_le_ofReal hag.le))
    · push Not at hag
      have hind : ENNReal.ofReal (τ ^ 2 * γ ^ 2) < W := by
        rw [← ENNReal.ofReal_toReal hWt]
        refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_
        refine lt_of_le_of_lt ?_ hcase
        have := pow_le_pow_left₀ hγ.le hag 2
        nlinarith [sq_nonneg τ]
      have hreal : a ≤ M + a ^ 2 / M := by
        rw [add_div' _ _ _ hM.ne', le_div_iff₀ hM]
        nlinarith [sq_nonneg (a - M)]
      simp only [hind, ↓reduceIte]
      rw [mul_one, add_assoc]
      calc ENNReal.ofReal a ≤ ENNReal.ofReal M + ENNReal.ofReal (a ^ 2 / M) := by
            rw [← ENNReal.ofReal_add hM.le (by positivity)]
            exact ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal M + ENNReal.ofReal S / ENNReal.ofReal M := by
            rw [ENNReal.ofReal_div_of_pos hM, haS]
        _ ≤ _ := le_add_self

end PointwiseEntropy

/-! ### Measurability and moments on product spaces -/

section ProductSpace

variable {𝒳' : Type*} [MeasurableSpace 𝒳'] {k : ℕ}

/-- `x ↦ sup_j |∑ᵢ a_{ji} Vᵢ(xᵢ)|` is measurable for measurable `Vᵢ` and any index set: it is a
lower semicontinuous function of the vector `(Vᵢ(xᵢ))ᵢ`. -/
theorem measurable_iSup_enorm_sum_mul {ι : Type*} (V : Fin k → 𝒳' → ℝ)
    (hV : ∀ i, Measurable (V i)) (a : ι → Fin k → ℝ) :
    Measurable fun x : Fin k → 𝒳' => ⨆ j, ‖∑ i, a j i * V i (x i)‖ₑ := by
  set F : (Fin k → ℝ) → ℝ≥0∞ := fun v => ⨆ j, ‖∑ i, a j i * v i‖ₑ
  have hF : LowerSemicontinuous F := lowerSemicontinuous_iSup fun j =>
    (show Continuous fun v : Fin k → ℝ => ‖∑ i, a j i * v i‖ₑ by fun_prop).lowerSemicontinuous
  exact hF.measurable.comp (measurable_pi_iff.2 fun i => (hV i).comp (measurable_pi_apply i))

/-- `∫⁻ ∑ᵢ fᵢ(xᵢ) d(⊗ Pᵢ) = ∑ᵢ ∫⁻ fᵢ dPᵢ`. -/
theorem lintegral_pi_sum_comp (P : Fin k → Measure 𝒳') [∀ i, IsProbabilityMeasure (P i)]
    (f : Fin k → 𝒳' → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∑ i, f i (x i) ∂Measure.pi P = ∑ i, ∫⁻ y, f i y ∂P i := by
  rw [lintegral_finsetSum (s := Finset.univ) (f := fun i (x : Fin k → 𝒳') => f i (x i))
    fun i _ => (hf i).comp (measurable_pi_apply i)]
  exact Finset.sum_congr rfl fun i _ => (measurePreserving_eval P i).lintegral_comp (hf i)

/-- The second moment of the weight vector: `∫⁻ ∑ᵢ Vᵢ(xᵢ)² = ∑ᵢ E Vᵢ²`. -/
theorem lintegral_ofReal_sum_sq_eq (P : Fin k → Measure 𝒳') [∀ i, IsProbabilityMeasure (P i)]
    {V : Fin k → 𝒳' → ℝ} (hVm : ∀ i, Measurable (V i)) (hV : ∀ i, MemLp (V i) 2 (P i)) :
    ∫⁻ x, ENNReal.ofReal (∑ i, V i (x i) ^ 2) ∂Measure.pi P =
      ENNReal.ofReal (∑ i, ∫ y, V i y ^ 2 ∂P i) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun y => sq_nonneg _),
    lintegral_pi_sum_comp P (fun i y => ENNReal.ofReal (V i y ^ 2))
      fun i => ENNReal.measurable_ofReal.comp ((hVm i).pow_const 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hV i).integrable_sq
    (ae_of_all _ fun y => sq_nonneg _)]

end ProductSpace

/-! ### The entropy modulus of the squared increments -/

section SqIncrEntropy

variable {α : Type*} [MeasurableSpace α] {T : Type*} [PseudoMetricSpace T] {m : ℕ}
  (Q : Fin m → Measure α) [∀ i, IsProbabilityMeasure (Q i)] {c : T → Set α}
  (hc : ∀ t, MeasurableSet (c t)) {N : ℝ → ℝ≥0∞}
  (hN : ∀ μ : Measure α, IsProbabilityMeasure μ → ∀ ε : ℝ, 0 < ε →
    (setPackingNumber 2 μ (ENNReal.ofReal ε) (range c) : ℝ≥0∞) ≤ N ε)
  (w : Fin m → ℝ)

omit [∀ i, IsProbabilityMeasure (Q i)] in
theorem edist_indicatorToLp_le_one (μ : Measure α) [IsProbabilityMeasure μ] {C D : Set α}
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    edist (indicatorToLp μ hC) (indicatorToLp μ hD) ≤ 1 := by
  rw [edist_indicatorToLp, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_le_one]
  exact (toReal_measure_mem_Icc μ _).2

include hc hN in
/-- **The entropy modulus of the squared increments**: for the vectors
`Φ(s, t) = (wᵢ (Qᵢ(c s) − Qᵢ(c t))²)ᵢ` indexed by `T × T`,
`entropyModulus Φ δ ≤ 16 (∑ wᵢ²)^{1/2} J(1)` for every `δ`. -/
theorem entropyModulus_weightedSqIncrVec_le (δ : ℝ) :
    entropyModulus (Function.uncurry (weightedSqIncrVec Q c w)) δ ≤
      ENNReal.ofReal (16 * √(∑ j, w j ^ 2)) * setEntropyIntegral N 1 := by
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j)).eq_or_lt with
    hS | hS
  · have hs0 : √(∑ j, w j ^ 2) = 0 := by rw [← hS, Real.sqrt_zero]
    have h0 : ∀ p p' : T × T, edist (Function.uncurry (weightedSqIncrVec Q c w) p)
        (Function.uncurry (weightedSqIncrVec Q c w) p') = 0 := by
      intro p p'
      have h1 := edist_weightedSqIncrVec_le Q hc w p.1 p.2 p'.1 p'.2
      rw [hs0, mul_zero, Real.toNNReal_zero, ENNReal.coe_zero, zero_mul] at h1
      exact le_antisymm h1 bot_le
    rw [entropyModulus_eq_zero_of_edist_eq_zero h0]
    exact bot_le
  have := isProbabilityMeasure_sqWeightMixture Q hS
  set s := √(∑ j, w j ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 hS
  have hadm : ∀ p p' : T × T, dist p p' < δ →
      edist (Function.uncurry (weightedSqIncrVec Q c w) p)
        (Function.uncurry (weightedSqIncrVec Q c w) p') ≤ (4 * s).toNNReal := by
    intro p p' _
    refine (edist_weightedSqIncrVec_le Q hc w p.1 p.2 p'.1 p'.2).trans ?_
    calc ((2 * s).toNNReal : ℝ≥0∞) * (edist (indicatorToLp (sqWeightMixture Q w) (hc p.1))
            (indicatorToLp (sqWeightMixture Q w) (hc p'.1)) +
          edist (indicatorToLp (sqWeightMixture Q w) (hc p.2))
            (indicatorToLp (sqWeightMixture Q w) (hc p'.2)))
        ≤ ((2 * s).toNNReal : ℝ≥0∞) * (1 + 1) := by
          gcongr <;> exact edist_indicatorToLp_le_one _ _ _
      _ = ((4 * s).toNNReal : ℝ≥0∞) := by
          change ENNReal.ofReal (2 * s) * (1 + 1) = ENNReal.ofReal (4 * s)
          rw [one_add_one_eq_two, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  have hEM := entropyModulus_le_of_youngInv_le (h := fun u => 2 * youngInv (psiExp 2) (N u))
    (r := 8 * s) (by positivity)
    (fun ε hε => youngInv_packingNumber_weightedSqIncrVec_le Q hc hN w hS hε)
    (Real.toNNReal_pos.2 (by positivity)) hadm
  refine hEM.trans ?_
  rw [Real.coe_toNNReal _ (by positivity), lintegral_const_mul' 2 _ (by norm_num)]
  have e : 4 * s / (8 * s) = 1 / 2 := by field_simp; norm_num
  rw [e]
  have e16 : ENNReal.ofReal (16 * s) = ENNReal.ofReal (8 * s) * 2 := by
    rw [show (16 : ℝ) * s = (8 * s) * 2 by ring, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal (8 * s) * (2 * ∫⁻ u in Ioc (0 : ℝ) (1 / 2), youngInv (psiExp 2) (N u))
      = ENNReal.ofReal (16 * s) * setEntropyIntegral N (1 / 2) := by
        rw [e16, mul_assoc]; rfl
    _ ≤ _ := by gcongr; exact setEntropyIntegral_mono N (by norm_num)

end SqIncrEntropy

/-! ### The partial-sum process and the random radius -/

section Process

variable {α : Type*} [MeasurableSpace α] {T : Type*} [PseudoMetricSpace T]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {m : ℕ → ℕ}

/-- The processes `Z_{ni}(y, t) = Y_{ni}(y) Q_{ni}(c t)` of Theorem 2.12.6 (p. 320), on the
`i`-th coordinate space `𝒳ₙ` of the sample. -/
noncomputable def partialSumTerm (Q : ∀ n, Fin (m n) → Measure α) (c : T → Set α)
    (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ) (n : ℕ) (i : Fin (m n)) (y : 𝒳 n) (t : T) : ℝ :=
  Y n i y * (Q n i (c t)).toReal

/-- The truncated squared increments `min(Y_{ni}², η²) (Q_{ni}(c s) − Q_{ni}(c t))²`, indexed by
pairs `(s, t)`. They are used to show that the random radius tends to zero. -/
noncomputable def truncSqIncrTerm (Q : ∀ n, Fin (m n) → Measure α) (c : T → Set α)
    (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ) (η : ℝ) (n : ℕ) (i : Fin (m n)) (y : 𝒳 n) (p : T × T) :
    ℝ :=
  min (Y n i y ^ 2) (η ^ 2) * ((Q n i (c p.1)).toReal - (Q n i (c p.2)).toReal) ^ 2

/-- `∫⁻ ∑ᵢ gᵢ(xᵢ) = ∑ᵢ ∫ gᵢ` for nonnegative integrable `gᵢ`. -/
theorem lintegral_ofReal_sum_comp_eq {𝒳' : Type*} [MeasurableSpace 𝒳'] {k : ℕ}
    (P : Fin k → Measure 𝒳') [∀ i, IsProbabilityMeasure (P i)] {g : Fin k → 𝒳' → ℝ}
    (hgm : ∀ i, Measurable (g i)) (hgi : ∀ i, Integrable (g i) (P i))
    (hg0 : ∀ i y, 0 ≤ g i y) :
    ∫⁻ x, ENNReal.ofReal (∑ i, g i (x i)) ∂Measure.pi P =
      ENNReal.ofReal (∑ i, ∫ y, g i y ∂P i) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i _)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (hg0 i)),
    lintegral_pi_sum_comp P (fun i y => ENNReal.ofReal (g i y))
      fun i => ENNReal.measurable_ofReal.comp (hgm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hgi i) (ae_of_all _ (hg0 i))]

/-- `∫⁻ (∑ᵢ Vᵢ(xᵢ)²)^{1/2} ≤ 1 + ∑ᵢ E Vᵢ²`. -/
theorem lintegral_ofReal_sqrt_sum_sq_le {𝒳' : Type*} [MeasurableSpace 𝒳'] {k : ℕ}
    (P : Fin k → Measure 𝒳') [∀ i, IsProbabilityMeasure (P i)] {V : Fin k → 𝒳' → ℝ}
    (hVm : ∀ i, Measurable (V i)) (hV : ∀ i, MemLp (V i) 2 (P i)) :
    ∫⁻ x, ENNReal.ofReal √(∑ i, V i (x i) ^ 2) ∂Measure.pi P ≤
      ENNReal.ofReal (1 + ∑ i, ∫ y, V i y ^ 2 ∂P i) := by
  have hm : Measurable fun x : Fin k → 𝒳' => ∑ i, V i (x i) ^ 2 :=
    Finset.measurable_sum _ fun i _ => ((hVm i).comp (measurable_pi_apply i)).pow_const 2
  calc ∫⁻ x, ENNReal.ofReal √(∑ i, V i (x i) ^ 2) ∂Measure.pi P
      ≤ ∫⁻ x, (1 + ENNReal.ofReal (∑ i, V i (x i) ^ 2)) ∂Measure.pi P := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          sq_nonneg (V i (x i)))
        nlinarith [sq_nonneg (√(∑ i, V i (x i) ^ 2) - 1)]
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_ofReal_sum_sq_eq P hVm hV, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one
            (Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _)]

variable (P : ∀ n, Fin (m n) → Measure (𝒳 n)) [∀ n i, IsProbabilityMeasure (P n i)]
  (Q : ∀ n, Fin (m n) → Measure α) [∀ n i, IsProbabilityMeasure (Q n i)] {c : T → Set α}
  (hc : ∀ t, MeasurableSet (c t)) (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ)
  (hYm : ∀ n i, Measurable (Y n i)) (hY2 : ∀ n i, MemLp (Y n i) 2 (P n i))

omit [∀ n i, IsProbabilityMeasure (Q n i)] in
include hYm in
theorem measurable_indepSignedSup_partialSumTerm (n : ℕ) (δ : ℝ) (e : Fin (m n) → Bool) :
    Measurable fun x => indepSignedSup (closePairIncr (partialSumTerm Q c Y n) δ) (x, e) := by
  have h := measurable_iSup_enorm_sum_mul (Y n) (hYm n)
    (fun (k : {p : T × T // dist p.1 p.2 < δ}) i =>
      boolSign (e i) * ((Q n i (c k.1.1)).toReal - (Q n i (c k.1.2)).toReal))
  convert h using 1
  funext x
  simp only [indepSignedSup, closePairIncr, partialSumTerm]
  congr 1
  funext k
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [∀ n i, IsProbabilityMeasure (Q n i)] in
include hYm in
theorem measurable_indepSignedSup_truncSqIncrTerm (η : ℝ) (n : ℕ) (δ : ℝ)
    (e : Fin (m n) → Bool) :
    Measurable fun x =>
      indepSignedSup (closePairIncr (truncSqIncrTerm Q c Y η n) δ) (x, e) := by
  have h := measurable_iSup_enorm_sum_mul (fun i y => min (Y n i y ^ 2) (η ^ 2))
    (fun i => ((hYm n i).pow_const 2).min measurable_const)
    (fun (k : {p : (T × T) × (T × T) // dist p.1 p.2 < δ}) i =>
      boolSign (e i) * (((Q n i (c k.1.1.1)).toReal - (Q n i (c k.1.1.2)).toReal) ^ 2 -
        ((Q n i (c k.1.2.1)).toReal - (Q n i (c k.1.2.2)).toReal) ^ 2))
  convert h using 1
  funext x
  simp only [indepSignedSup, closePairIncr, truncSqIncrTerm]
  congr 1
  funext k
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Process

/-! ### The random radius tends to zero -/

section Radius

variable {α : Type*} [MeasurableSpace α] {T : Type*} [PseudoMetricSpace T]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {m : ℕ → ℕ}
  (P : ∀ n, Fin (m n) → Measure (𝒳 n)) [∀ n i, IsProbabilityMeasure (P n i)]
  (Q : ∀ n, Fin (m n) → Measure α) [∀ n i, IsProbabilityMeasure (Q n i)] {c : T → Set α}
  (hc : ∀ t, MeasurableSet (c t)) (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ)
  (hYm : ∀ n i, Measurable (Y n i)) (hY2 : ∀ n i, MemLp (Y n i) 2 (P n i))

/-- `y² − min(y², η²) ≤ y² 1{|y| > η}`. -/
theorem sq_sub_min_le_indicator (η y : ℝ) :
    y ^ 2 - min (y ^ 2) (η ^ 2) ≤ {z : ℝ | η < |z|}.indicator (fun z => z ^ 2) y := by
  by_cases hy : η < |y|
  · rw [indicator_of_mem (show y ∈ {z : ℝ | η < |z|} from hy)]
    linarith [le_min (sq_nonneg y) (sq_nonneg η)]
  · rw [indicator_of_notMem (show y ∉ {z : ℝ | η < |z|} from hy)]
    push Not at hy
    have : y ^ 2 ≤ η ^ 2 := sq_le_sq.2 (hy.trans (le_abs_self η))
    rw [min_eq_left this, sub_self]

theorem measurable_indicator_lt_abs_sq (η : ℝ) :
    Measurable fun z : ℝ => {z : ℝ | η < |z|}.indicator (fun z => z ^ 2) z :=
  (measurable_id.pow_const 2).indicator
    (measurableSet_lt measurable_const continuous_abs.measurable)

include hc hYm hY2 in
/-- **The random radius of the partial-sum process tends to zero in probability** (the step
`θₙ → 0` of the proof of Theorem 2.11.1, p. 298, for the processes of Theorem 2.12.6): under the
hypotheses of Theorem 2.12.6, for all `ε₀, κ > 0` there is `δ > 0` with
`P(sup_{ρ(s,t)<δ} ∑ᵢ Y_{ni}² (Q_{ni}(c s) − Q_{ni}(c t))² > ε₀) ≤ κ` eventually.
The proof splits `Y² = (Y² − min(Y², η²)) + (min(Y², η²) − E min(Y², η²)) + E min(Y², η²)`: the
first part is small by the Lindeberg condition, the last by (2.12.7), and the centred middle part
by symmetrization and chaining with the uniform entropy condition, because its summands are
bounded by `η²` (`entropyModulus_weightedSqIncrVec_le`). This replaces the book's appeal to
Hoffmann-Jørgensen's inequality. -/
theorem exists_pos_eventually_measure_sqIncrSup_le {B : ℝ}
    (hB : ∀ n, ∑ i, ∫ y, Y n i y ^ 2 ∂P n i ≤ B)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i,
      ∫ y, {z : ℝ | η < |z|}.indicator (fun z => z ^ 2) (Y n i y) ∂P n i) atTop (𝓝 0))
    {N : ℝ → ℝ≥0∞}
    (hN : ∀ μ : Measure α, IsProbabilityMeasure μ → ∀ ε : ℝ, 0 < ε →
      (setPackingNumber 2 μ (ENNReal.ofReal ε) (range c) : ℝ≥0∞) ≤ N ε)
    (hJ : setEntropyIntegral N 1 ≠ ⊤)
    (h2127 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n), ENNReal.ofReal
        (∑ i, (∫ y, Y n i y ^ 2 ∂P n i) * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2))
        atTop (𝓝 0))
    {ε₀ κ : ℝ} (hε₀ : 0 < ε₀) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, Measure.pi (P n)
      {x | ENNReal.ofReal ε₀ < sqIncrSup (Q n) c (fun i => Y n i (x i)) δ} ≤
        ENNReal.ofReal κ := by
  have hB0 : 0 ≤ B :=
    (Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _).trans (hB 0)
  set j1 := (setEntropyIntegral N 1).toReal with hj1
  have hJ1 : setEntropyIntegral N 1 = ENNReal.ofReal j1 := (ENNReal.ofReal_toReal hJ).symm
  have hj10 : 0 ≤ j1 := ENNReal.toReal_nonneg
  set Kc : ℝ := (incrementRademacherConst : ℝ) with hKc
  have hKc0 : 0 < Kc := incrementRademacherConst_pos
  set η : ℝ := ε₀ * κ / (192 * Kc * (1 + B) * (j1 + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hLe := (hLind η hη0).eventually (ge_mem_nhds (show (0 : ℝ) < ε₀ * κ / 6 by positivity))
  obtain ⟨δ, hδ, hD⟩ := exists_pos_eventually_le_of_forall_antitone
    (u := fun n (δ : ℝ≥0) => ⨆ (s : T) (t : T) (_ : dist s t < (δ : ℝ)), ENNReal.ofReal
        (∑ i, (∫ y, Y n i y ^ 2 ∂P n i) * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2))
    h2127 (ENNReal.ofReal_pos.2 (show 0 < ε₀ / 3 by positivity))
  refine ⟨δ, NNReal.coe_pos.2 hδ, ?_⟩
  filter_upwards [hD, hLe] with n hDn hLn
  have hmin_m : ∀ i, Measurable fun y => min (Y n i y ^ 2) (η ^ 2) := fun i =>
    ((hYm n i).pow_const 2).min measurable_const
  have hmin_int : ∀ i, Integrable (fun y => min (Y n i y ^ 2) (η ^ 2)) (P n i) := fun i =>
    (hY2 n i).integrable_sq.mono' (hmin_m i).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
        exact min_le_left _ _)
  set Z' := truncSqIncrTerm Q c Y η n with hZ'
  set U := indepCenteredSup (P n) (closePairIncr Z' δ) with hU
  set Lf : (Fin (m n) → 𝒳 n) → ℝ := fun x =>
    ∑ i, {z : ℝ | η < |z|}.indicator (fun z => z ^ 2) (Y n i (x i)) with hLf
  have hthird : ENNReal.ofReal (ε₀ / 3) + ENNReal.ofReal (ε₀ / 3) + ENNReal.ofReal (ε₀ / 3) =
      ENNReal.ofReal ε₀ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  -- the decomposition
  have hsub : {x | ENNReal.ofReal ε₀ < sqIncrSup (Q n) c (fun i => Y n i (x i)) δ} ⊆
      {x | ENNReal.ofReal (ε₀ / 3) < ENNReal.ofReal (Lf x)} ∪
        {x | ENNReal.ofReal (ε₀ / 3) < U x} := by
    intro x hx
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨hL, hUx⟩ := hcon
    have hx' : ENNReal.ofReal ε₀ < sqIncrSup (Q n) c (fun i => Y n i (x i)) δ := hx
    refine absurd hx' (not_lt.2 (iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_))
    have hd : ∀ i, 0 ≤ ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2 ∧
        ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2 ≤ 1 := fun i => by
      have h1 := toReal_measure_mem_Icc (Q n i) (c s)
      have h2 := toReal_measure_mem_Icc (Q n i) (c t)
      exact ⟨sq_nonneg _, by nlinarith⟩
    have hA : ∑ i, (Y n i (x i) ^ 2 - min (Y n i (x i) ^ 2) (η ^ 2)) *
        ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2 ≤ Lf x := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 : 0 ≤ Y n i (x i) ^ 2 - min (Y n i (x i) ^ 2) (η ^ 2) :=
        sub_nonneg.2 (min_le_left _ _)
      exact (mul_le_of_le_one_right h0 (hd i).2).trans (sq_sub_min_le_indicator η _)
    have hk : dist ((s, t) : T × T) (s, s) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact hst
    have hB2 : ENNReal.ofReal (∑ i, (min (Y n i (x i) ^ 2) (η ^ 2) -
        ∫ y, min (Y n i y ^ 2) (η ^ 2) ∂P n i) *
          ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2) ≤ U x := by
      refine le_trans ?_ (le_iSup (fun k => ‖∑ i, (closePairIncr Z' δ i (x i) k -
        ∫ y, closePairIncr Z' δ i y k ∂P n i)‖ₑ) ⟨((s, t), (s, s)), hk⟩)
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_abs_self _))
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hZ', closePairIncr, truncSqIncrTerm, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, sub_zero]
      rw [integral_mul_const]
      ring
    have hC : ENNReal.ofReal (∑ i, (∫ y, min (Y n i y ^ 2) (η ^ 2) ∂P n i) *
        ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2) ≤ ENNReal.ofReal (ε₀ / 3) := by
      refine le_trans (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (integral_mono (hmin_int i) (hY2 n i).integrable_sq
          fun y => min_le_left _ _) (hd i).1)) (le_trans ?_ hDn)
      exact le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl))
    have hsplit : ∑ i, Y n i (x i) ^ 2 * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2 =
        ∑ i, (Y n i (x i) ^ 2 - min (Y n i (x i) ^ 2) (η ^ 2)) *
          ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2 +
        ∑ i, (min (Y n i (x i) ^ 2) (η ^ 2) - ∫ y, min (Y n i y ^ 2) (η ^ 2) ∂P n i) *
          ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2 +
        ∑ i, (∫ y, min (Y n i y ^ 2) (η ^ 2) ∂P n i) *
          ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, ← hthird]
    refine (ENNReal.ofReal_add_le).trans (add_le_add ((ENNReal.ofReal_add_le).trans
      (add_le_add ((ENNReal.ofReal_le_ofReal hA).trans hL) (hB2.trans hUx))) hC)
  -- the two probabilities
  have hε3 : ENNReal.ofReal (ε₀ / 3) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hLm : Measurable fun x : Fin (m n) → 𝒳 n => ENNReal.ofReal (Lf x) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ =>
      (measurable_indicator_lt_abs_sq η).comp ((hYm n i).comp (measurable_pi_apply i)))
  have hprobL : Measure.pi (P n) {x | ENNReal.ofReal (ε₀ / 3) < ENNReal.ofReal (Lf x)} ≤
      ENNReal.ofReal (κ / 2) := by
    refine (measure_lt_le_outerLIntegral_div _ _ hε3 ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (outerLIntegral_le_lintegral hLm fun _ => le_rfl) _).trans ?_
    rw [hLf, lintegral_ofReal_sum_comp_eq (P n)
      (g := fun i y => {z : ℝ | η < |z|}.indicator (fun z => z ^ 2) (Y n i y))
      (fun i => (measurable_indicator_lt_abs_sq η).comp (hYm n i))
      (fun i => (hY2 n i).integrable_sq.mono'
        ((measurable_indicator_lt_abs_sq η).comp (hYm n i)).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun z _ => sq_nonneg z) _)]
          exact Set.indicator_le_self' (fun z _ => sq_nonneg z) _))
      (fun i y => Set.indicator_nonneg (fun z _ => sq_nonneg z) _)]
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ε₀ * κ / 6 := hLn
      _ = κ / 2 * (ε₀ / 3) := by ring
  have hprobU : Measure.pi (P n) {x | ENNReal.ofReal (ε₀ / 3) < U x} ≤ ENNReal.ofReal (κ / 2) := by
    refine (measure_lt_le_outerLIntegral_div _ _ hε3 ENNReal.ofReal_ne_top).trans ?_
    have hZm : ∀ i p, Measurable fun y => Z' i y p := fun i p => (hmin_m i).mul_const _
    have hZi : ∀ i p, Integrable (fun y => Z' i y p) (P n i) := fun i p =>
      (hmin_int i).mul_const _
    have h1 := outerLIntegral_closePairSup_le (P n) Z' hZm hZi δ
      (measurable_indepSignedSup_truncSqIncrTerm Q Y hYm η n δ)
    -- pointwise entropy bound
    have hS : Measurable fun x : Fin (m n) → 𝒳 n =>
        ENNReal.ofReal (16 * η * j1) * ENNReal.ofReal √(∑ i, Y n i (x i) ^ 2) :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun i _ => ((hYm n i).comp (measurable_pi_apply i)).pow_const 2)))
    have hpt : ∀ x : Fin (m n) → 𝒳 n, entropyModulus (pathVec Z' x) δ ≤
        ENNReal.ofReal (16 * η * j1) * ENNReal.ofReal √(∑ i, Y n i (x i) ^ 2) := by
      intro x
      have h := entropyModulus_weightedSqIncrVec_le (Q n) hc hN
        (fun i => min (Y n i (x i) ^ 2) (η ^ 2)) (δ : ℝ)
      refine (le_trans (le_of_eq rfl) h).trans ?_
      rw [hJ1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : √(∑ i, min (Y n i (x i) ^ 2) (η ^ 2) ^ 2) ≤ η * √(∑ i, Y n i (x i) ^ 2) := by
        rw [show η * √(∑ i, Y n i (x i) ^ 2) = √(η ^ 2 * ∑ i, Y n i (x i) ^ 2) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη0.le], Finset.mul_sum]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        have h0 : 0 ≤ min (Y n i (x i) ^ 2) (η ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
        have h1 := min_le_left (Y n i (x i) ^ 2) (η ^ 2)
        have h2 := min_le_right (Y n i (x i) ^ 2) (η ^ 2)
        rw [sq (min _ _)]
        exact mul_le_mul h2 h1 h0 (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 16 * j1 by positivity)]
    have h2 : outerLIntegral (Measure.pi (P n)) (fun x => entropyModulus (pathVec Z' x) δ) ≤
        ENNReal.ofReal (16 * η * j1 * (1 + B)) := by
      refine (outerLIntegral_le_lintegral hS hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl (lintegral_ofReal_sqrt_sum_sq_le (P n) (hYm n) (hY2 n))).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith [hB n]
    calc outerLIntegral (Measure.pi (P n)) U / ENNReal.ofReal (ε₀ / 3)
        ≤ (2 * incrementRademacherConst * ENNReal.ofReal (16 * η * j1 * (1 + B))) /
            ENNReal.ofReal (ε₀ / 3) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = ENNReal.ofReal (2 * Kc * (16 * η * j1 * (1 + B)) / (ε₀ / 3)) := by
          rw [show (2 : ℝ≥0∞) * incrementRademacherConst = ENNReal.ofReal (2 * Kc) by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hKc,
                ENNReal.ofReal_coe_nnreal],
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
      _ ≤ ENNReal.ofReal (κ / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ (by positivity), hη]
          rw [show 2 * Kc * (16 * (ε₀ * κ / (192 * Kc * (1 + B) * (j1 + 1))) * j1 * (1 + B)) =
              ε₀ * κ / 6 * (j1 / (j1 + 1)) by field_simp; ring]
          have : j1 / (j1 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          nlinarith [mul_pos hε₀ hκ]
  calc Measure.pi (P n) {x | ENNReal.ofReal ε₀ < sqIncrSup (Q n) c (fun i => Y n i (x i)) δ}
      ≤ Measure.pi (P n) ({x | ENNReal.ofReal (ε₀ / 3) < ENNReal.ofReal (Lf x)} ∪
          {x | ENNReal.ofReal (ε₀ / 3) < U x}) := measure_mono hsub
    _ ≤ ENNReal.ofReal (κ / 2) + ENNReal.ofReal (κ / 2) :=
        (measure_union_le _ _).trans (add_le_add hprobL hprobU)
    _ = ENNReal.ofReal κ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Radius

/-! ### The entropy condition in mean -/

section EntropyMean

/-- A finite entropy integral is small near zero. -/
theorem exists_setEntropyIntegral_le {N : ℝ → ℝ≥0∞} (hJ : setEntropyIntegral N 1 ≠ ⊤) {ε : ℝ}
    (hε : 0 < ε) : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ setEntropyIntegral N τ ≤ ENNReal.ofReal ε := by
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  obtain ⟨r, hr0, hr⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := μ)
    (f := fun u => youngInv (psiExp 2) (N u)) hJ (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨q, hq0, hqr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr0
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  refine ⟨min 1 q, lt_min one_pos hq0', min_le_left _ _,
    (hr (Ioc 0 (min 1 q)) ?_).le.trans' (le_of_eq ?_)⟩
  · calc μ (Ioc 0 (min 1 q)) ≤ volume (Ioc (0 : ℝ) (min 1 q)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (min 1 q) := by rw [Real.volume_Ioc, sub_zero]
      _ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = q := ENNReal.ofReal_coe_nnreal
      _ < r := hqr
  · unfold setEntropyIntegral
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2]
    exact Ioc_subset_Ioc_right (min_le_left _ _)

variable {α : Type*} [MeasurableSpace α] {T : Type*} [PseudoMetricSpace T]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {m : ℕ → ℕ}
  (P : ∀ n, Fin (m n) → Measure (𝒳 n)) [∀ n i, IsProbabilityMeasure (P n i)]
  (Q : ∀ n, Fin (m n) → Measure α) [∀ n i, IsProbabilityMeasure (Q n i)] {c : T → Set α}
  (hc : ∀ t, MeasurableSet (c t)) (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ)
  (hYm : ∀ n i, Measurable (Y n i)) (hY2 : ∀ n i, MemLp (Y n i) 2 (P n i))

include hc hYm hY2 in
/-- **The random entropy condition in mean for the partial-sum process.** Under the hypotheses
of Theorem 2.12.6, for every `η > 0` there is `δ > 0` with
`E* entropyModulus(Zₙ(x), δ) ≤ η` eventually, `Z_{ni} = Y_{ni} Q_{ni}` (`partialSumTerm`). This is
the hypothesis of `exists_weakConv_of_entropyModulus_of_lindeberg` (Theorem 2.11.1 in mean). -/
theorem exists_pos_eventually_outerLIntegral_entropyModulus_le {B : ℝ}
    (hB : ∀ n, ∑ i, ∫ y, Y n i y ^ 2 ∂P n i ≤ B)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i,
      ∫ y, {z : ℝ | η < |z|}.indicator (fun z => z ^ 2) (Y n i y) ∂P n i) atTop (𝓝 0))
    {N : ℝ → ℝ≥0∞}
    (hN : ∀ μ : Measure α, IsProbabilityMeasure μ → ∀ ε : ℝ, 0 < ε →
      (setPackingNumber 2 μ (ENNReal.ofReal ε) (range c) : ℝ≥0∞) ≤ N ε)
    (hJ : setEntropyIntegral N 1 ≠ ⊤)
    (h2127 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n), ENNReal.ofReal
        (∑ i, (∫ y, Y n i y ^ 2 ∂P n i) * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2))
        atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, outerLIntegral (Measure.pi (P n))
      (fun x => entropyModulus (pathVec (partialSumTerm Q c Y n) x) δ) ≤ ENNReal.ofReal η := by
  have hB0 : 0 ≤ B :=
    (Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _).trans (hB 0)
  set j1 := (setEntropyIntegral N 1).toReal with hj1
  have hJ1 : setEntropyIntegral N 1 = ENNReal.ofReal j1 := (ENNReal.ofReal_toReal hJ).symm
  have hj10 : 0 ≤ j1 := ENNReal.toReal_nonneg
  obtain ⟨τ, hτ0, hτ1, hJτ⟩ := exists_setEntropyIntegral_le hJ
    (show 0 < η / (4 * (1 + B)) by positivity)
  set γ : ℝ := η / (4 * (j1 + 1)) with hγ
  set M : ℝ := 4 * (j1 + 1) * (B + 1) / η with hM
  set κ : ℝ := η / (4 * M * (j1 + 1)) with hκ
  have hγ0 : 0 < γ := by positivity
  have hM0 : 0 < M := by positivity
  have hκ0 : 0 < κ := by positivity
  obtain ⟨δ, hδ, hev⟩ := exists_pos_eventually_measure_sqIncrSup_le P Q hc Y hYm hY2 hB hLind
    hN hJ h2127 (show 0 < τ ^ 2 * γ ^ 2 by positivity) hκ0
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  set A := {x : Fin (m n) → 𝒳 n |
    ENNReal.ofReal (τ ^ 2 * γ ^ 2) < sqIncrSup (Q n) c (fun i => Y n i (x i)) δ}
  set Sx : (Fin (m n) → 𝒳 n) → ℝ := fun x => ∑ i, Y n i (x i) ^ 2 with hSx
  have hSm : Measurable Sx :=
    Finset.measurable_sum _ fun i _ => ((hYm n i).comp (measurable_pi_apply i)).pow_const 2
  set A' := toMeasurable (Measure.pi (P n)) A
  set F : (Fin (m n) → 𝒳 n) → ℝ≥0∞ := fun x =>
    setEntropyIntegral N τ * ENNReal.ofReal √(Sx x) +
      (ENNReal.ofReal (j1 * γ) + ENNReal.ofReal (j1 * M) * A'.indicator 1 x +
        ENNReal.ofReal (j1 / M) * ENNReal.ofReal (Sx x)) with hF
  have hm1 : Measurable fun x => setEntropyIntegral N τ * ENNReal.ofReal √(Sx x) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hSm))
  have hm3 : Measurable fun x => ENNReal.ofReal (j1 * M) * A'.indicator 1 x :=
    measurable_const.mul (measurable_one.indicator (measurableSet_toMeasurable _ _))
  have hm4 : Measurable fun x => ENNReal.ofReal (j1 / M) * ENNReal.ofReal (Sx x) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hSm)
  have hFm : Measurable F := hm1.add ((measurable_const.add hm3).add hm4)
  have hpt : ∀ x, entropyModulus (pathVec (partialSumTerm Q c Y n) x) δ ≤ F x := by
    intro x
    have h := entropyModulus_weightedMeasureVec_le (Q n) hc hN (fun i => Y n i (x i)) δ hτ0 hτ1
      hγ0 hM0
    have hif : (if ENNReal.ofReal (τ ^ 2 * γ ^ 2) <
        sqIncrSup (Q n) c (fun i => Y n i (x i)) δ then (1 : ℝ≥0∞) else 0) ≤
        A'.indicator 1 x := by
      split_ifs with hx
      · have hxA : x ∈ A' := subset_toMeasurable _ _ hx
        simp [indicator_of_mem hxA]
      · exact bot_le
    have e2 : ENNReal.ofReal j1 * ENNReal.ofReal γ = ENNReal.ofReal (j1 * γ) :=
      (ENNReal.ofReal_mul hj10).symm
    have e3 : ENNReal.ofReal j1 * (ENNReal.ofReal M * (if ENNReal.ofReal (τ ^ 2 * γ ^ 2) <
        sqIncrSup (Q n) c (fun i => Y n i (x i)) δ then (1 : ℝ≥0∞) else 0)) ≤
        ENNReal.ofReal (j1 * M) * A'.indicator 1 x := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hj10]
      exact mul_le_mul' le_rfl hif
    have e4 : ENNReal.ofReal j1 * (ENNReal.ofReal (Sx x) / ENNReal.ofReal M) =
        ENNReal.ofReal (j1 / M) * ENNReal.ofReal (Sx x) := by
      rw [← ENNReal.ofReal_div_of_pos hM0, ← ENNReal.ofReal_mul hj10,
        ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    refine (le_trans (le_of_eq rfl) h).trans ?_
    change ENNReal.ofReal √(Sx x) * setEntropyIntegral N τ + setEntropyIntegral N 1 *
      (ENNReal.ofReal γ + ENNReal.ofReal M * (if ENNReal.ofReal (τ ^ 2 * γ ^ 2) <
        sqIncrSup (Q n) c (fun i => Y n i (x i)) δ then (1 : ℝ≥0∞) else 0) +
          ENNReal.ofReal (Sx x) / ENNReal.ofReal M) ≤ F x
    rw [hJ1, mul_comm (ENNReal.ofReal √(Sx x)), mul_add, mul_add, e2, e4]
    exact add_le_add le_rfl (add_le_add (add_le_add le_rfl e3) le_rfl)
  have hint : ∫⁻ x, F x ∂Measure.pi (P n) =
      setEntropyIntegral N τ * ∫⁻ x, ENNReal.ofReal √(Sx x) ∂Measure.pi (P n) +
        (ENNReal.ofReal (j1 * γ) + ENNReal.ofReal (j1 * M) * Measure.pi (P n) A +
          ENNReal.ofReal (j1 / M) * ∫⁻ x, ENNReal.ofReal (Sx x) ∂Measure.pi (P n)) := by
    simp only [hF]
    rw [lintegral_add_left hm1, lintegral_add_left (hm3.const_add _),
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one
        (measurableSet_toMeasurable _ _), measure_toMeasurable,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJτ)]
  have hS1 := lintegral_ofReal_sqrt_sum_sq_le (P n) (hYm n) (hY2 n)
  have hS2 := lintegral_ofReal_sum_sq_eq (P n) (hYm n) (hY2 n)
  have t1 : j1 * γ ≤ η / 4 := by
    rw [hγ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have t2 : j1 * M * κ ≤ η / 4 := by
    have : j1 * M * κ = j1 * η / (4 * (j1 + 1)) := by rw [hκ]; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have t3 : j1 / M * B ≤ η / 4 := by
    have hMe : η / 4 * M = (j1 + 1) * (B + 1) := by rw [hM]; field_simp
    rw [div_mul_eq_mul_div, div_le_iff₀ hM0, hMe]
    nlinarith
  calc outerLIntegral (Measure.pi (P n))
        (fun x => entropyModulus (pathVec (partialSumTerm Q c Y n) x) δ)
      ≤ ∫⁻ x, F x ∂Measure.pi (P n) := outerLIntegral_le_lintegral hFm hpt
    _ ≤ ENNReal.ofReal (η / (4 * (1 + B))) * ENNReal.ofReal (1 + B) +
          (ENNReal.ofReal (j1 * γ) + ENNReal.ofReal (j1 * M) * ENNReal.ofReal κ +
            ENNReal.ofReal (j1 / M) * ENNReal.ofReal B) := by
        rw [hint]
        gcongr
        · exact hS1.trans (ENNReal.ofReal_le_ofReal (by linarith [hB n]))
        · exact hS2.le.trans (ENNReal.ofReal_le_ofReal (hB n))
    _ = ENNReal.ofReal (η / (4 * (1 + B)) * (1 + B) + (j1 * γ + j1 * M * κ + j1 / M * B)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal η := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : η / (4 * (1 + B)) * (1 + B) = η / 4 := by field_simp
        linarith

end EntropyMean

/-! ### Theorem 2.12.6 -/

section Theorem

variable {α : Type*} [MeasurableSpace α] {T : Type*} [PseudoMetricSpace T]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {m : ℕ → ℕ}

/-- The partial-sum process `Sₙ(t) = ∑ᵢ Y_{ni} Q_{ni}(c t)` (p. 319, with `C = c t`) at the sample
`x`, as an element of `ℓ^∞(T)`; its sup norm is at most `∑ᵢ |Y_{ni}(xᵢ)|`. -/
noncomputable def partialSumLInf (Q : ∀ n, Fin (m n) → Measure α)
    [∀ n i, IsProbabilityMeasure (Q n i)] (c : T → Set α) (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ)
    (n : ℕ) (x : Fin (m n) → 𝒳 n) : LInf T :=
  ⟨fun t => ∑ i, Y n i (x i) * (Q n i (c t)).toReal, memℓp_infty ⟨∑ i, |Y n i (x i)|, by
    rintro _ ⟨t, rfl⟩
    show |∑ i, Y n i (x i) * (Q n i (c t)).toReal| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h := toReal_measure_mem_Icc (Q n i) (c t)
    rw [abs_mul, abs_of_nonneg h.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h.2⟩⟩

omit [PseudoMetricSpace T] [∀ n, MeasurableSpace (𝒳 n)] in
theorem partialSumLInf_apply (Q : ∀ n, Fin (m n) → Measure α)
    [∀ n i, IsProbabilityMeasure (Q n i)] (c : T → Set α) (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ)
    (n : ℕ) (x : Fin (m n) → 𝒳 n) (t : T) :
    partialSumLInf Q c Y n x t = ∑ i, Y n i (x i) * (Q n i (c t)).toReal := rfl

theorem indicator_lt_abs_sq_eq {η : ℝ} (y : ℝ) :
    {x : ℝ | η < x}.indicator (fun x => x ^ 2) |y| =
      {z : ℝ | η < |z|}.indicator (fun z => z ^ 2) y := by
  by_cases h : η < |y|
  · rw [indicator_of_mem (show |y| ∈ {x : ℝ | η < x} from h),
      indicator_of_mem (show y ∈ {z : ℝ | η < |z|} from h), sq_abs]
  · rw [indicator_of_notMem (show |y| ∉ {x : ℝ | η < x} from h),
      indicator_of_notMem (show y ∉ {z : ℝ | η < |z|} from h)]

variable (P : ∀ n, Fin (m n) → Measure (𝒳 n)) [∀ n i, IsProbabilityMeasure (P n i)]
  (Q : ∀ n, Fin (m n) → Measure α) [∀ n i, IsProbabilityMeasure (Q n i)] {c : T → Set α}
  (hc : ∀ t, MeasurableSet (c t)) (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ)
  (hYm : ∀ n i, Measurable (Y n i)) (hY2 : ∀ n i, MemLp (Y n i) 2 (P n i))

include hc hYm hY2 in
/-- **Theorem 2.12.6** (van der Vaart and Wellner (2023), p. 320), in a general form. For each
`n` let `Q_{n1}, …, Q_{n m_n}` be probability measures on `(α, 𝒜)` and `Y_{n1}, …, Y_{n m_n}`
independent real random variables, realized as `Y_{ni}(xᵢ)` on `(∏ᵢ 𝒳ₙ, ⊗ᵢ P_{ni})`, with mean
zero and
* `∑ᵢ E Y_{ni}² ≤ B` for all `n`, and the Lindeberg condition
  `∑ᵢ E Y_{ni}² 1{|Y_{ni}| > η} → 0` for every `η > 0`;
* the uniform entropy condition: `D(ε, 𝒞, L₂(μ)) ≤ N(ε)` for every probability measure `μ`, for
  the class `𝒞 = {c t : t ∈ T}` of measurable sets, with `∫₀¹ ψ₂⁻¹(N(ε)) dε < ∞`;
* (2.12.7): `sup_{ρ(s,t)<δₙ} ∑ᵢ E Y_{ni}² (Q_{ni}(c s) − Q_{ni}(c t))² → 0` for every `δₙ ↓ 0`;
* convergence of the covariances `∑ᵢ E Y_{ni}² Q_{ni}(c s) Q_{ni}(c t) → K(s, t)`.
Here `(T, ρ)` is any totally bounded semimetric space indexing the sets. Then
`Sₙ(t) = ∑ᵢ Y_{ni} Q_{ni}(c t)` converges weakly in `ℓ^∞(T)` to a tight Borel law with centred
Gaussian marginals of covariance `K`, almost all of whose paths are uniformly `ρ`-continuous.

**Relation to the book.** The book's statement is `T = 𝒞` with `ρ(C, D) = Q(C △ D)` for a
probability measure `Q`; there total boundedness of `(𝒞, ρ)` follows from the entropy
hypothesis with `μ = Q` (p. 320), and is assumed here instead, since `T` is general. The book's
`O(1)` is the bound `B`. The uniform entropy condition is used for the mixtures
`∑ᵢ Y_{ni}² Q_{ni} / ∑ⱼ Y_{nj}²` only: the measurelike property (p. 319) is
`edist_weightedMeasureVec_le`, and Lemma 2.11.6 (p. 300) is
`exists_pos_eventually_outerLIntegral_entropyModulus_le`. It is stated over all probability
measures, in the library's packing / `ψ₂⁻¹` form, not over finitely discrete ones as in (2.5.1);
the two are equivalent up to a factor 2 in `ε` (Problem 2.5.1, p. 197, not formalized).
The book's proof applies Theorem 2.11.1, whose step `θₙ → 0` (p. 298) the library derives only
for countable index sets (`exists_weakConv_of_randomEntropy_countable`); here, for arbitrary
`T`, it is proved for these processes
(`exists_pos_eventually_measure_sqIncrSup_le`), and the theorem follows from the mean form
`exists_weakConv_of_entropyModulus_of_lindeberg`. The measurability hypotheses of
Theorem 2.11.1 hold because the suprema are lower semicontinuous functions of `(Y_{ni})ᵢ`
(`measurable_iSup_enorm_sum_mul`), so no countable-subclass argument is needed. -/
theorem exists_weakConv_partialSumLInf [Nonempty T] (hT : TotallyBounded (univ : Set T))
    (hY0 : ∀ n i, ∫ y, Y n i y ∂P n i = 0) {B : ℝ}
    (hB : ∀ n, ∑ i, ∫ y, Y n i y ^ 2 ∂P n i ≤ B)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i,
      ∫ y, {z : ℝ | η < |z|}.indicator (fun z => z ^ 2) (Y n i y) ∂P n i) atTop (𝓝 0))
    {N : ℝ → ℝ≥0∞}
    (hN : ∀ μ : Measure α, IsProbabilityMeasure μ → ∀ ε : ℝ, 0 < ε →
      (setPackingNumber 2 μ (ENNReal.ofReal ε) (range c) : ℝ≥0∞) ≤ N ε)
    (hJ : ∫⁻ u in Ioc (0 : ℝ) 1, youngInv (psiExp 2) (N u) ≠ ⊤)
    (h2127 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n), ENNReal.ofReal
        (∑ i, (∫ y, Y n i y ^ 2 ∂P n i) * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2))
        atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, (∫ y, Y n i y ^ 2 ∂P n i) *
      (Q n i (c s)).toReal * (Q n i (c t)).toReal) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) (partialSumLInf Q c Y) atTop ν ∧
      (∀ k (u : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec u z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (u j) (u l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hZint : ∀ n i t, ∫ y, partialSumTerm Q c Y n i y t ∂P n i = 0 := fun n i t => by
    simp only [partialSumTerm]
    rw [integral_mul_const, hY0, zero_mul]
  refine exists_weakConv_of_entropyModulus_of_lindeberg (Z := partialSumTerm Q c Y) hT
    (fun n i t => (hYm n i).mul_const _) (fun n x t => ?_)
    (fun n δ _ e => measurable_indepSignedSup_partialSumTerm Q Y hYm n δ e)
    (fun η hη => exists_pos_eventually_outerLIntegral_entropyModulus_le P Q hc Y hYm hY2 hB
      hLind hN hJ h2127 hη)
    (fun n i y => |Y n i y|) (fun n i => (hY2 n i).abs) (fun n i y t => ?_)
    (fun η hη => ?_) (fun s t => ?_)
  · rw [partialSumLInf_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hZint, sub_zero]; rfl
  · have h := toReal_measure_mem_Icc (Q n i) (c t)
    simp only [partialSumTerm]
    rw [abs_mul, abs_of_nonneg h.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h.2
  · simp_rw [indicator_lt_abs_sq_eq]
    exact hLind η hη
  · refine (hK s t).congr fun n => Finset.sum_congr rfl fun i _ => ?_
    rw [hZint, hZint]
    simp only [partialSumTerm, sub_zero]
    rw [← integral_mul_const, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)

end Theorem

/-! ### Example 2.12.3: the classical partial-sum process -/

section Example

/-- The uniform entropy bound for half-lines: for every probability measure `μ` on `ℝ` and every
subclass `A` of `{(-∞, t]}`, `D(ε, A, L₂(μ)) ≤ 8e (2 + 1/ε)²` (Theorem 2.6.4 with `V = 1`, the
library's constant `K = 2`, and monotonicity of packing numbers for `ε ≥ 1`). -/
theorem setPackingNumber_subset_Iic_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Set (Set ℝ)} (hA : A ⊆ range (Iic : ℝ → Set ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (setPackingNumber 2 μ (ENNReal.ofReal ε) A : ℝ≥0∞) ≤
      ENNReal.ofReal (8 * Real.exp 1 * (2 + 1 / ε) ^ (2 : ℝ)) := by
  have hV : ∀ s : Finset ℝ, Shatters (range (Iic : ℝ → Set ℝ)) s → s.card ≤ 1 := fun s hs => by
    have h1 := (card_le_vcDim hs).trans (vcDim_Iic_le_one (α := ℝ))
    exact_mod_cast h1
  have hmeas : ∀ C ∈ range (Iic : ℝ → Set ℝ), MeasurableSet C := by
    rintro _ ⟨t, rfl⟩
    exact measurableSet_Iic
  have hmono : ∀ e, (setPackingNumber 2 μ e A : ℝ≥0∞) ≤
      setPackingNumber 2 μ e (range (Iic : ℝ → Set ℝ)) := fun e =>
    ENat.toENNReal_le.2 (lpPackingNumber_mono (image_mono hA))
  have key : ∀ e : ℝ, 0 < e → e < 1 →
      (setPackingNumber 2 μ (ENNReal.ofReal e) (range (Iic : ℝ → Set ℝ)) : ℝ≥0∞) ≤
        ENNReal.ofReal (8 * Real.exp 1 * (1 / e) ^ 2) := by
    intro e he he1
    have h := setPackingNumber_le_haussler μ _ hmeas hV (r := 2) (by norm_num) he he1
    rw [ENNReal.ofReal_ofNat] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp only [Nat.cast_one, mul_one, pow_one, Real.rpow_two]
    ring
  have hpos := Real.exp_pos 1
  have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rcases lt_or_ge ε 1 with h1 | h1
  · refine (hmono _).trans ((key ε hε h1).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Real.rpow_two]
    have : 0 ≤ 1 / ε := by positivity
    gcongr
    linarith
  · have hanti : (setPackingNumber 2 μ (ENNReal.ofReal ε) (range (Iic : ℝ → Set ℝ)) :
        ℝ≥0∞) ≤ setPackingNumber 2 μ (ENNReal.ofReal (1 / 2)) (range (Iic : ℝ → Set ℝ)) :=
      ENat.toENNReal_le.2 (lpPackingNumber_anti (ENNReal.ofReal_le_ofReal (by linarith)))
    refine (hmono _).trans (hanti.trans ((key (1 / 2) (by norm_num) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal ?_)))
    rw [Real.rpow_two]
    have : 0 ≤ 1 / ε := by positivity
    have h3 : (4 : ℝ) ≤ (2 + 1 / ε) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * Real.exp 1)
    calc 8 * Real.exp 1 * (1 / (1 / 2)) ^ 2 = 8 * Real.exp 1 * 4 := by norm_num
      _ ≤ _ := h4

/-- The half-line entropy bound has a finite entropy integral. -/
theorem setEntropyIntegral_Iic_ne_top :
    setEntropyIntegral (fun u => ENNReal.ofReal (8 * Real.exp 1 * (2 + 1 / u) ^ (2 : ℝ))) 1 ≠
      ⊤ := by
  set a := √(Real.log (1 + 8 * Real.exp 1) + 2 * 2)
  set b := √(2 * 1)
  have hpt : ∀ u ∈ Ioc (0 : ℝ) 1,
      youngInv (psiExp 2) (ENNReal.ofReal (8 * Real.exp 1 * (2 + 1 / u) ^ (2 : ℝ))) ≤
        ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) := by
    intro u hu
    refine (youngInv_psiExp_two_le one_pos (by positivity) (by norm_num) hu.1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hu.1.le _)),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hpt)
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_rpow_neg_half zero_le_one]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

/-- `(i + 1)/n ≤ s ↔ i < ⌊n s⌋` for `n > 0`, `s ≥ 0`. -/
theorem add_one_div_le_iff_lt_floor {n i : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    ((i : ℝ) + 1) / n ≤ s ↔ i < ⌊(n : ℝ) * s⌋₊ := by
  rw [div_le_iff₀ (by exact_mod_cast hn), Nat.lt_iff_add_one_le,
    Nat.le_floor_iff (by positivity)]
  push_cast
  rw [mul_comm]

/-- `Q(c t)` for the Dirac measure at `(i + 1)/n` and `c t = (-∞, t]`. -/
theorem dirac_Iic_toReal {n : ℕ} (hn : 0 < n) (i : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.dirac (((i : ℝ) + 1) / n) (Iic s)).toReal =
      if i < ⌊(n : ℝ) * s⌋₊ then 1 else 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : i < ⌊(n : ℝ) * s⌋₊
  · rw [ite_eq_left_iff.2 (fun h' => absurd h h'),
      indicator_of_mem (show ((i : ℝ) + 1) / n ∈ Iic s from
      (add_one_div_le_iff_lt_floor hn hs).2 h)]
    simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h),
      indicator_of_notMem (show ((i : ℝ) + 1) / n ∉ Iic s from
      fun h' => h ((add_one_div_le_iff_lt_floor hn hs).1 h'))]
    simp

/-- `|⌊n s⌋ − ⌊n t⌋| ≤ n |s − t| + 1`. -/
theorem abs_natFloor_mul_sub_le (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |(⌊(n : ℝ) * s⌋₊ : ℝ) - ⌊(n : ℝ) * t⌋₊| ≤ n * |s - t| + 1 := by
  have h1 := Nat.floor_le (show 0 ≤ (n : ℝ) * s by positivity)
  have h2 := Nat.lt_floor_add_one ((n : ℝ) * s)
  have h3 := Nat.floor_le (show 0 ≤ (n : ℝ) * t by positivity)
  have h4 := Nat.lt_floor_add_one ((n : ℝ) * t)
  have h5 : (n : ℝ) * (s - t) ≤ n * |s - t| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n)
  have h6 : (n : ℝ) * (t - s) ≤ n * |s - t| :=
    mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) (Nat.cast_nonneg n)
  rw [abs_le]
  constructor <;> nlinarith

/-- **Non-vacuity of Theorem 2.12.6: Example 2.12.3** (p. 319) and Donsker's invariance principle
in the form of Theorem 2.12.6. On `T = [0, 1]` with `c t = (-∞, t]`, Dirac measures `Q_{ni}` at
`i/n` (`i = 1, …, n`) and `Y_{ni} = n^{-1/2} Yᵢ` for i.i.d. `Yᵢ ~ μ` with mean zero and finite
variance `σ²`, the partial-sum process `Sₙ(t) = n^{-1/2} ∑_{i ≤ nt} Yᵢ` converges weakly in
`ℓ^∞([0, 1])` to a tight law with the marginals of `σ` times a standard Brownian motion
(covariance `σ² min(s, t)`) and almost all paths uniformly continuous. The limit is
non-degenerate when `σ² > 0`. -/
theorem exists_weakConv_partialSumLInf_classical (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp (fun y : ℝ => y) 2 μ) (h0 : ∫ y, y ∂μ = 0) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => μ)
        (partialSumLInf (m := fun n => n) (fun n (i : Fin n) =>
            Measure.dirac (((i : ℕ) + 1 : ℝ) / n))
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
  have hfloor : ∀ (n : ℕ) (t : Icc (0 : ℝ) 1), ⌊(n : ℝ) * t⌋₊ ≤ n := fun n t =>
    natFloor_mul_le t.2.2
  have hq : ∀ (n : ℕ) (i : Fin n) (t : Icc (0 : ℝ) 1),
      (Measure.dirac ((((i : ℕ) : ℝ) + 1) / n) (Iic (t : ℝ))).toReal =
        if (i : ℕ) < ⌊(n : ℝ) * t⌋₊ then 1 else 0 := fun n i t =>
    dirac_Iic_toReal (Nat.pos_of_ne_zero fun h => (h ▸ i).elim0) i t.2.1
  -- (2.12.7)
  have h2127 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ⨆ (s : Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i : Fin n, (∫ y, ((√(n : ℝ))⁻¹ * y) ^ 2 ∂μ) *
          ((Measure.dirac ((((i : ℕ) : ℝ) + 1) / n) (Iic (s : ℝ))).toReal -
            (Measure.dirac ((((i : ℕ) : ℝ) + 1) / n) (Iic (t : ℝ))).toReal) ^ 2))
        atTop (𝓝 0) := by
    intro δ _ _ hδ
    have hbd : ∀ n : ℕ, (⨆ (s : Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i : Fin n, (∫ y, ((√(n : ℝ))⁻¹ * y) ^ 2 ∂μ) *
          ((Measure.dirac ((((i : ℕ) : ℝ) + 1) / n) (Iic (s : ℝ))).toReal -
            (Measure.dirac ((((i : ℕ) : ℝ) + 1) / n) (Iic (t : ℝ))).toReal) ^ 2)) ≤
        ENNReal.ofReal (σ2 * (δ n + 1 / n)) := by
      intro n
      refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ENNReal.ofReal_le_ofReal ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        positivity
      simp only [hint, hq]
      rw [← Finset.mul_sum]
      have hsq : ∀ a b : Prop, [Decidable a] → [Decidable b] →
          ((if a then (1 : ℝ) else 0) - if b then 1 else 0) ^ 2 =
            (if a then 1 else 0) * (if a then 1 else 0) + (if b then 1 else 0) *
              (if b then 1 else 0) - 2 * ((if a then 1 else 0) * (if b then 1 else 0)) := by
        intro a b _ _
        split_ifs <;> norm_num
      simp only [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_fin_indicator_mul_indicator (hfloor n s), sum_fin_indicator_mul_indicator
        (hfloor n t), sum_fin_indicator_mul_indicator (hfloor n s), min_self, min_self]
      have hd := abs_natFloor_mul_sub_le n s.2.1 t.2.1
      have hdist : |(s : ℝ) - t| < δ n := by rwa [Subtype.dist_eq, Real.dist_eq] at hst
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hmin : ((⌊(n : ℝ) * s⌋₊ : ℝ) + ⌊(n : ℝ) * t⌋₊ - 2 * (min ⌊(n : ℝ) * s⌋₊
          ⌊(n : ℝ) * t⌋₊ : ℕ)) = |(⌊(n : ℝ) * s⌋₊ : ℝ) - ⌊(n : ℝ) * t⌋₊| := by
        rcases le_total ⌊(n : ℝ) * s⌋₊ ⌊(n : ℝ) * t⌋₊ with h | h
        · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast h))]
          ring
        · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]
          ring
      rw [hmin, div_mul_eq_mul_div, div_le_iff₀ hn']
      have : σ2 * (n * |(s : ℝ) - t| + 1) ≤ σ2 * (δ n + 1 / n) * n := by
        rw [mul_assoc, add_mul, one_div_mul_cancel hn'.ne']
        exact mul_le_mul_of_nonneg_left (by nlinarith) hσ0
      nlinarith [mul_le_mul_of_nonneg_left hd hσ0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => bot_le)
      hbd
    rw [show (0 : ℝ≥0∞) = ENNReal.ofReal (σ2 * (0 + 0)) by simp]
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.mul ((NNReal.tendsto_coe.2 hδ).add
      tendsto_one_div_atTop_nhds_zero_nat))
  -- covariances
  have hK : ∀ s t : Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => ∑ i : Fin n,
      (∫ y, ((√(n : ℝ))⁻¹ * y) ^ 2 ∂μ) *
        (Measure.dirac ((((i : ℕ) : ℝ) + 1) / n) (Iic (s : ℝ))).toReal *
        (Measure.dirac ((((i : ℕ) : ℝ) + 1) / n) (Iic (t : ℝ))).toReal) atTop
        (𝓝 (σ2 * min (s : ℝ) t)) := by
    intro s t
    have hC : ∀ n : ℕ, 0 < n → ∑ i : Fin n, (∫ y, ((√(n : ℝ))⁻¹ * y) ^ 2 ∂μ) *
        (Measure.dirac ((((i : ℕ) : ℝ) + 1) / n) (Iic (s : ℝ))).toReal *
        (Measure.dirac ((((i : ℕ) : ℝ) + 1) / n) (Iic (t : ℝ))).toReal =
        σ2 * ((⌊min (s : ℝ) t * n⌋₊ : ℝ) / n) := by
      intro n hn
      simp only [hint, hq, mul_assoc]
      rw [← Finset.mul_sum, sum_fin_indicator_mul_indicator (hfloor n s)]
      have hmono : Monotone fun r : ℝ => ⌊(n : ℝ) * r⌋₊ := fun a b hab =>
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))
      rw [← hmono.map_min, mul_comm (min (s : ℝ) t)]
      ring
    refine Tendsto.congr' ((eventually_gt_atTop 0).mono fun n hn => (hC n hn).symm) ?_
    exact ((tendsto_nat_floor_mul_div_atTop (le_min s.2.1 t.2.1)).comp
      tendsto_natCast_atTop_atTop).const_mul _
  obtain ⟨ν, hν, htight, hw, hmarg, hcont⟩ :=
    exists_weakConv_partialSumLInf (T := Icc (0 : ℝ) 1)
    (m := fun n => n) (fun _ _ => μ) (fun n (i : Fin n) =>
      Measure.dirac (((i : ℕ) + 1 : ℝ) / n)) (fun t => measurableSet_Iic)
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
    h2127 (K := fun s t => σ2 * min (s : ℝ) t) hK
  exact ⟨ν, hν, htight, hw, fun k u g => hmarg k u g, hcont⟩

end Example

end EmpiricalProcess
