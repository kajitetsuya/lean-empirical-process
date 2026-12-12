/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.DonskerMoments
import EmpiricalProcess.Symmetrization.WeakSecondMoment
import EmpiricalProcess.Weak.Refinements

/-!
# Uniform moments and convergence of moments of normalized sums

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Lemma 2.3.9 with the remark after it and the last assertion of Lemma 2.3.11
(pp. 177–178), and Propositions A.1.1, A.1.4 and A.1.5 (pp. 595–598); E. del Barrio, E. Giné and
C. Matrán (1999), *Central limit theorems for the Wasserstein distance between the empirical
and the true distributions*, Ann. Probab. 27, 1009–1071, proof of Theorem 2.1(b)
(pp. 1015–1016) and proof of Theorem 2.4(a) (p. 1025).

## Main results

For i.i.d. `Z_1, Z_2, …` in an additive group with a norm `N` satisfying `IsSupNormLike`
(`supNorm` over a countable index set, or the norm of a separable Banach space), with
`S_n = Z_1 + ⋯ + Z_n` (the instance for the norm of a real normed space is
`isSupNormLike_enorm`):

* **Uniform first moments from stochastic boundedness**
  (`exists_lintegral_maxSum_le_of_stochBounded`): if `‖Z‖ < ∞` almost surely and `‖S_n‖/√n`
  is stochastically bounded, then `E max_{k ≤ n} ‖S_k‖ ≤ C √n` for all `n`. No moment
  condition is assumed. Steps: the maxima are stochastically bounded (Ottaviani,
  `exists_eventually_measure_lt_maxSum_le`); `‖Z‖` has a bounded weak second moment
  (`exists_eventually_sq_mul_measure_lt_le`); `E max_{k ≤ n} ‖Z_k‖ ≤ C √n`
  (`exists_lintegral_maxTerm_le`); Hoffmann-Jørgensen's inequality.
* **Uniform integrability of `‖S_n/√n‖^p`**, `p ≥ 2`, under `E ‖Z‖^p < ∞`
  (`exists_eventually_lintegral_indicator_rpow_le`), from the truncated tail-to-moment bound
  `lintegral_indicator_rpow_le_of_tail`, the moment bound
  `exists_eventually_lintegral_inv_mul_maxSum_rpow_le` and
  `tendsto_lintegral_inv_mul_maxTerm_rpow` (`E (max_k ‖Z_k‖/√n)^p → 0`).

For the empirical process `𝔾ₙ` of an i.i.d. sample and a pointwise measurable class `𝓕`
(Example 2.3.4, p. 174) with an integrable envelope `G`:

* **Uniform first moment** (the case `r = 1` of the remark after Lemma 2.3.9, p. 178), under
  stochastic boundedness instead of weak convergence to a tight Gaussian limit
  (`exists_lintegral_empProcSup_le_of_stochBounded`; countable classes:
  `exists_lintegral_empProcSup_le_of_stochBounded_countable`): if `‖𝔾ₙ‖_𝓕` is stochastically
  bounded, then `sup_n E ‖𝔾ₙ‖_𝓕 < ∞`. The tail statement of the first assertion of
  Lemma 2.3.9 is in `EmpiricalProcess.Symmetrization.UniformTail`.
* **Convergence of moments** (`tendsto_lintegral_enorm_empProcLInf_rpow`; the case
  `r = p = 2`: `tendsto_lintegral_enorm_empProcLInf_sq`): if `P G^p < ∞` for some `p ≥ 2`
  and `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)`, then `E ‖𝔾ₙ‖_𝓕^r → ∫ ‖z‖^r dν < ∞` for `0 < r ≤ p`.
  Supporting: `WeakConv.exists_eventually_measure_lt_enorm_le` (weak convergence gives
  stochastic boundedness), `enorm_empProcLInf_eq` (`‖𝔾ₙ‖_{ℓ^∞(𝓕)} = ‖𝔾ₙ‖_𝓕`).

## Conventions and deviations (the library's own)

* As in `EmpiricalProcess.Probability.HoffmannJorgensen`, `Z 0` is the reference copy for
  identical distribution and `S_n` uses `Z 1, …, Z n`; the empirical process uses the sample
  `X 0, …, X (n − 1)`, transferred to `X 1, …, X n` by equality of laws. Stochastic
  boundedness is written: for every `ε > 0` there is `M` with `P(‖S_n‖ > M √n) ≤ ε` for all
  large `n`. All events are measurable (countable index sets or pointwise measurable classes),
  so outer probabilities and expectations are ordinary ones.
* **Lemma 2.3.9.** The book assumes weak convergence to a tight Gaussian limit and proves
  `x² sup_n P*(‖𝔾ₙ‖_𝓕 > x) → 0`; the remark after the lemma deduces uniform bounds on
  `E*‖𝔾ₙ‖^r_𝓕`, `0 < r < 2`. Here the hypothesis is only stochastic boundedness, as in the
  necessity proof of Theorem 2.1(b) of del Barrio, Giné and Matrán (1999), and the conclusion
  is the uniform bound on the first moment. The tail statement
  `x² sup_n P(‖𝔾ₙ‖_𝓕 > x) → 0` and the bounds for `r < 2` without a moment condition on the
  envelope are in `EmpiricalProcess.Symmetrization.UniformTail` and
  `EmpiricalProcess.Symmetrization.UniformMoments`; those results also assume the weak second
  moment `t² P(‖f(X₀) − Pf‖_𝓕 > t) → 0` (`hwm`), or a tight limit from which it follows.
  Ottaviani's inequality (Proposition A.1.1)
  replaces the Lévy inequality for symmetric summands of the book and Montgomery-Smith's (1994)
  Lévy-type inequality for i.i.d. vectors used by del Barrio, Giné and Matrán; it needs neither
  symmetry nor mean zero.
* **Convergence of moments.** The book states `E*‖𝔾ₙ‖^r_𝓕 → E‖𝔾‖^r_𝓕` for `0 < r < 2`
  (remark after Lemma 2.3.9; Lemma 2.3.11). Here `0 < r ≤ p` under `P G^p < ∞` with `p ≥ 2`,
  which includes the endpoint `r = p`; this is the form of de Acosta and Giné (1979),
  Theorem 5.1, for Banach-space-valued sums, as used by del Barrio, Giné and Matrán (1999),
  p. 1025. Tightness of the limit is not used here. The case `r < 2` without a moment condition
  on the envelope is in `EmpiricalProcess.Symmetrization.UniformMoments`; it assumes a tight
  limit and members in `L₂(P)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-- The norm of a real normed space satisfies `IsSupNormLike`. -/
theorem isSupNormLike_enorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] : IsSupNormLike (fun x : E => ‖x‖ₑ) where
  measurable := continuous_enorm.measurable
  map_zero := enorm_zero
  add_le x y := enorm_add_le x y
  neg x := enorm_neg x
  add_self x := by
    rw [← two_smul ℝ x, enorm_smul]
    congr 1
    rw [Real.enorm_eq_ofReal_abs, abs_two, ENNReal.ofReal_ofNat]

section Sums

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {N : E → ℝ≥0∞} {Z : ℕ → Ω → E}

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [MeasurableAdd₂ E] in
/-- `∑_{i ∈ (a, a + m]} f i = ∑_{j < m} f (a + 1 + j)`. -/
theorem sum_Ioc_add_eq_sum_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a m : ℕ) :
    ∑ i ∈ Ioc a (a + m), f i = ∑ j : Fin m, f (a + 1 + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (Nat.le_add_right a m), ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    ring_nf

omit [AddCommGroup E] [MeasurableAdd₂ E] in
/-- A block `Z_{a+1}, …, Z_{a+m}` of an i.i.d. sequence has the product law. -/
theorem map_block_eq_pi (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (a m : ℕ) :
    μ.map (fun ω (j : Fin m) => Z (a + 1 + j) ω) = Measure.pi fun _ : Fin m => μ.map (Z 0) := by
  have h := hZ.precomp (g := fun j : Fin m => a + 1 + (j : ℕ)) fun i j hij => by
    simpa [Fin.ext_iff] using hij
  rw [iIndepFun_iff_map_fun_eq_pi_map fun j : Fin m => (hZm _).aemeasurable] at h
  simpa only [Function.comp_def, (hid _).map_eq] using h

/-- **Block sums of an i.i.d. sequence**: `‖S_n − S_k‖` has the law of `‖S_{n−k}‖`. -/
theorem measure_lt_norm_partialSum_sub_eq (hN : Measurable N) (hZm : ∀ i, Measurable (Z i))
    (hZ : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) {k n : ℕ} (hkn : k ≤ n)
    (c : ℝ≥0∞) :
    μ {ω | c < N (partialSum Z n ω - partialSum Z k ω)} =
      μ {ω | c < N (partialSum Z (n - k) ω)} := by
  set m := n - k
  have hs : MeasurableSet {y : Fin m → E | c < N (∑ j, y j)} :=
    measurableSet_lt measurable_const
      (hN.comp (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))
  have key : ∀ a, μ {ω | c < N (∑ i ∈ Ioc a (a + m), Z i ω)} =
      (Measure.pi fun _ : Fin m => μ.map (Z 0)) {y | c < N (∑ j, y j)} := fun a => by
    rw [← map_block_eq_pi hZm hZ hid a m,
      Measure.map_apply (measurable_pi_iff.2 fun j => hZm _) hs]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, sum_Ioc_add_eq_sum_fin]
  have h1 : n = k + m := by omega
  have e1 : ∀ ω, partialSum Z n ω - partialSum Z k ω = ∑ i ∈ Ioc k (k + m), Z i ω := fun ω => by
    rw [partialSum_sub Z hkn, ← h1]
  have e2 : ∀ ω, partialSum Z m ω = ∑ i ∈ Ioc 0 (0 + m), Z i ω := fun ω => by
    rw [zero_add]; rfl
  simp_rw [e1, e2]
  rw [key k, key 0]

omit [IsProbabilityMeasure μ] in
/-- An almost surely finite variable has vanishing tails along any levels `c n → ∞`. -/
theorem tendsto_measure_lt_of_ae_ne_top {V : Ω → ℝ≥0∞} (hV : Measurable V)
    (hfin : ∀ᵐ ω ∂μ, V ω ≠ ⊤) [IsFiniteMeasure μ] {c : ℕ → ℝ≥0∞}
    (hc : Tendsto c atTop (𝓝 ⊤)) :
    Tendsto (fun n => μ {ω | c n < V ω}) atTop (𝓝 0) := by
  set s : ℕ → Set Ω := fun k => {ω | (k : ℝ≥0∞) < V ω}
  have hanti : Antitone s := fun k l hkl ω (h : (l : ℝ≥0∞) < V ω) =>
    lt_of_le_of_lt (Nat.cast_le.2 hkl) h
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (measurableSet_lt measurable_const hV).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ k, s k) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hfin)
    simp only [Set.mem_iInter, s, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq, not_not]
    by_contra h
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt h
    exact absurd (hω k) (not_lt.2 hk.le)
  rw [h0] at hlim
  rw [ENNReal.tendsto_nhds_zero] at hlim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := (hlim ε hε).exists_forall_of_atTop
  filter_upwards [hc.eventually (Ioi_mem_nhds (ENNReal.natCast_lt_top K))] with n hn
  exact (measure_mono fun ω (h : c n < V ω) =>
    (show (K : ℝ≥0∞) < V ω from lt_trans hn h)).trans (hK K le_rfl)

end Sums

/-! ### Stochastic boundedness of the maxima -/

section Maxima

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {N : E → ℝ≥0∞} {Z : ℕ → Ω → E}

omit [IsProbabilityMeasure μ] [MeasurableAdd₂ E] in
/-- `max_{k ≤ n} ‖Z_k‖ ≤ 2 max_{k ≤ n} ‖S_k‖`, from `Z_k = S_k − S_{k−1}`. -/
theorem maxTerm_le_two_mul_maxSum (hN : IsSupNormLike N) (n : ℕ) (ω : Ω) :
    maxTerm N Z n ω ≤ 2 * maxSum N Z n ω := by
  refine Finset.sup_le fun k hk => ?_
  obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
  have hS : Z k ω = partialSum Z k ω - partialSum Z (k - 1) ω := by
    rw [partialSum_split Z hk1 le_rfl ω, Finset.Ioc_self, Finset.sum_empty, add_zero,
      add_sub_cancel_left]
  have hk' : N (partialSum Z k ω) ≤ maxSum N Z n ω :=
    le_sup (f := fun k => N (partialSum Z k ω)) hk
  have hk'' : N (partialSum Z (k - 1) ω) ≤ maxSum N Z n ω := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · rw [h0, partialSum_zero, hN.map_zero]; exact zero_le
    · exact le_sup (f := fun k => N (partialSum Z k ω)) (mem_Icc.2 ⟨hpos, by omega⟩)
  rw [hS, two_mul]
  exact (hN.sub_le _ _).trans (add_le_add hk' hk'')

/-- **Stochastic boundedness passes to the maxima** (Ottaviani's inequality, van der Vaart and
Wellner (2023), Proposition A.1.1, p. 595): for an i.i.d. sequence `Z_1, Z_2, …` with
`‖Z‖ < ∞` almost surely, if `‖S_n‖/√n` is stochastically bounded then so is
`max_{k ≤ n} ‖S_k‖/√n`. The book's Lemma 2.3.9 uses Lévy's inequality for symmetric summands
instead; Ottaviani's inequality needs neither symmetry nor mean zero. -/
theorem exists_eventually_measure_lt_maxSum_le (hN : IsSupNormLike N)
    (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hfin : ∀ᵐ ω ∂μ, N (Z 0 ω) ≠ ⊤)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (partialSum Z n ω)} ≤ ε)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < maxSum N Z n ω} ≤ ε := by
  set s : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal √(n : ℝ) with hsdef
  have hs : Tendsto s atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmono : Monotone s := fun a b hab =>
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Nat.cast_le.2 hab))
  obtain ⟨M₁, hM₁⟩ := hsb (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, hM₂⟩ := hsb 2⁻¹ (by simp)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hM₂
  set M₃ : ℝ≥0 := max M₂ 1
  -- a.s. finiteness of the partial sums
  have hfin' : ∀ m, ∀ᵐ ω ∂μ, N (partialSum Z m ω) ≠ ⊤ := fun m => by
    have hi : ∀ i, ∀ᵐ ω ∂μ, N (Z i ω) ≠ ⊤ := fun i =>
      ((hid i).symm.comp hN.measurable).ae_snd (p := fun x : ℝ≥0∞ => x ≠ ⊤)
        (measurableSet_singleton ⊤).compl hfin
    filter_upwards [ae_all_iff.2 hi] with ω hω
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => hω i)
      (hN.sum_le (Ioc 0 m) fun i => Z i ω)
  have hM3s : Tendsto (fun n => (M₃ : ℝ≥0∞) * s n) atTop (𝓝 ⊤) := by
    have := ENNReal.Tendsto.const_mul (a := (M₃ : ℝ≥0∞)) hs (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top (by simp [M₃])] at this
  have hsmall : ∀ m, Tendsto (fun n => μ {ω | (M₃ : ℝ≥0∞) * s n < N (partialSum Z m ω)})
      atTop (𝓝 0) := fun m =>
    tendsto_measure_lt_of_ae_ne_top (hN.measurable.comp (measurable_partialSum hZm m))
      (hfin' m) hM3s
  have hsmall' : ∀ᶠ n in atTop, ∀ m ∈ range N₂,
      μ {ω | (M₃ : ℝ≥0∞) * s n < N (partialSum Z m ω)} ≤ 2⁻¹ :=
    (eventually_all_finset _).2 fun m _ =>
      (hsmall m).eventually (Iic_mem_nhds (by simp))
  refine ⟨M₁ + M₃, ?_⟩
  filter_upwards [hM₁, hsmall'] with n h1 h2
  have hsup : ((Icc 1 n).sup fun k =>
      μ {ω | (M₃ : ℝ≥0∞) * s n < N (partialSum Z n ω - partialSum Z k ω)}) ≤ 2⁻¹ := by
    refine Finset.sup_le fun k hk => ?_
    have hkn : k ≤ n := (mem_Icc.1 hk).2
    rw [measure_lt_norm_partialSum_sub_eq hN.measurable hZm hZ hid hkn]
    rcases lt_or_ge (n - k) N₂ with hm | hm
    · exact h2 (n - k) (mem_range.2 hm)
    · refine (measure_mono fun ω (hω : (M₃ : ℝ≥0∞) * s n < N (partialSum Z (n - k) ω)) =>
        (show (M₂ : ℝ≥0∞) * s (n - k) < N (partialSum Z (n - k) ω) from
          lt_of_le_of_lt ?_ hω)).trans (hN₂ (n - k) hm)
      exact mul_le_mul' (by exact_mod_cast le_max_left M₂ 1) (hsmono (Nat.sub_le n k))
  have hott := ottaviani hN hZm hZ n ((M₁ : ℝ≥0∞) * s n) ((M₃ : ℝ≥0∞) * s n)
  have hlam : (M₁ : ℝ≥0∞) * s n + (M₃ : ℝ≥0∞) * s n = ((M₁ + M₃ : ℝ≥0) : ℝ≥0∞) * s n := by
    push_cast; ring
  rw [hlam] at hott
  set q := μ {ω | ((M₁ + M₃ : ℝ≥0) : ℝ≥0∞) * s n < maxSum N Z n ω}
  have hhalf : 2⁻¹ * q ≤ ε / 2 := by
    calc 2⁻¹ * q ≤ (1 - 2⁻¹) * q := by
          gcongr
          rw [ENNReal.one_sub_inv_two]
      _ ≤ _ * q := by gcongr
      _ ≤ _ := hott
      _ ≤ ε / 2 := h1
  calc q = 2 * (2⁻¹ * q) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (ε / 2) := by gcongr
    _ = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top


/-- **A bounded weak second moment from stochastic boundedness** (the step (2.5)–(2.6) in the
proof of Theorem 2.1(b) of del Barrio, Giné and Matrán (1999), p. 1015; compare the second
assertion of Lemma 2.3.9 in van der Vaart and Wellner (2023), p. 177): if `‖S_n‖/√n` is
stochastically bounded for an i.i.d. sequence with `‖Z‖ < ∞` almost surely, then
`t² P(‖Z‖ > t)` is bounded for large `t`. The proof: the maxima are stochastically bounded
(`exists_eventually_measure_lt_maxSum_le`), `max_k ‖Z_k‖ ≤ 2 max_k ‖S_k‖`, and Problem 2.3.2
(p. 183, `sum_measure_lt_le_two_mul`) turns `P(max_k ‖Z_k‖ > a√n) ≤ 1/4` into
`n P(‖Z‖ > a√n) ≤ 1/2`. -/
theorem exists_eventually_sq_mul_measure_lt_le (hN : IsSupNormLike N)
    (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hfin : ∀ᵐ ω ∂μ, N (Z 0 ω) ≠ ⊤)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (partialSum Z n ω)} ≤ ε) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < N (Z 0 ω)} ≤ K := by
  obtain ⟨M, hM⟩ := exists_eventually_measure_lt_maxSum_le hN hZm hZ hid hfin hsb
    (ε := 4⁻¹) (by simp)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hM
  set M' : ℝ≥0 := max M 1
  set a : ℝ≥0 := 2 * M'
  have ha : a ≠ 0 := mul_ne_zero two_ne_zero (by simp [M'])
  set V : ℕ → Ω → ℝ≥0∞ := fun k ω => N (Z k ω)
  have hVm : ∀ k, Measurable (V k) := fun k => hN.measurable.comp (hZm k)
  have hV : iIndepFun V μ := hZ.comp (fun _ => N) fun _ => hN.measurable
  set g : ℝ≥0∞ → ℝ≥0∞ := fun u => μ {ω | u < V 0 ω}
  have hg : Antitone g := fun u u' huu' => measure_mono fun ω (h : u' < V 0 ω) =>
    (show u < V 0 ω from lt_of_le_of_lt huu' h)
  have h24 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hgrid : ∀ n ≥ N₀, (a : ℝ≥0∞) ^ 2 * n * g (a * ENNReal.ofReal √(n : ℝ)) ≤
      (a : ℝ≥0∞) ^ 2 * 2⁻¹ := by
    intro n hn
    set x := (a : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ)
    have hmax : μ {ω | x < maxTerm N Z n ω} ≤ 4⁻¹ := by
      refine (measure_mono fun ω (hω : x < maxTerm N Z n ω) => ?_).trans (hN₀ n hn)
      show (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < maxSum N Z n ω
      have hx : x = 2 * ((M' : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ)) := by
        simp only [x, a]; push_cast; ring
      have h2 : 2 * ((M' : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ)) < 2 * maxSum N Z n ω := by
        rw [← hx]; exact lt_of_lt_of_le hω (maxTerm_le_two_mul_maxSum hN n ω)
      have h3 := (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2
      exact lt_of_le_of_lt (mul_le_mul_left (by exact_mod_cast le_max_left M 1) _) h3
    have hhalf : 2 * μ {ω | x < (Icc 1 n).sup fun k => V k ω} ≤ 1 := by
      calc 2 * μ {ω | x < (Icc 1 n).sup fun k => V k ω} ≤ 2 * 4⁻¹ := by gcongr; exact hmax
        _ = 2⁻¹ := h24
        _ ≤ 1 := ENNReal.inv_le_one.2 one_le_two
    have h3 := sum_measure_lt_le_two_mul hVm hV (Icc 1 n) x hhalf
    have hsum : ∑ k ∈ Icc 1 n, μ {ω | x < V k ω} = n * g x := by
      have he : ∀ k, μ {ω | x < V k ω} = g x := fun k =>
        ((hid k).comp hN.measurable).measure_mem_eq (s := {y : ℝ≥0∞ | x < y})
          (measurableSet_lt measurable_const measurable_id)
      rw [Finset.sum_congr rfl fun k _ => he k, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
    have h4 : (n : ℝ≥0∞) * g x ≤ 2⁻¹ := by
      rw [← hsum]
      refine h3.trans ?_
      calc 2 * μ {ω | x < (Icc 1 n).sup fun k => V k ω} ≤ 2 * 4⁻¹ := by gcongr; exact hmax
        _ = 2⁻¹ := h24
    rw [mul_assoc]
    gcongr
  refine ⟨2 * ((a : ℝ≥0∞) ^ 2 * 2⁻¹), ?_, eventually_sq_mul_le_of_grid hg ha hgrid⟩
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (by simp))

omit [MeasurableAdd₂ E] in
/-- **The maximal term under a bounded weak second moment** (the bound (2.7) of del Barrio, Giné
and Matrán (1999), p. 1016; compare Problem 2.3.3, van der Vaart and Wellner (2023), p. 183): if
`t² P(‖Z‖ > t) ≤ K` for large `t` and the `Z_k` are identically distributed, then
`E max_{k ≤ n} ‖Z_k‖ ≤ C √n` for every `n`, with `C < ∞`. -/
theorem exists_lintegral_maxTerm_le (hN : IsSupNormLike N) (hZm : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (ht : ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < N (Z 0 ω)} ≤ K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n : ℕ, ∫⁻ ω, maxTerm N Z n ω ∂μ ≤ C * ENNReal.ofReal √(n : ℝ) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ht
  set T : ℝ≥0 := max t₀ 1
  have hT1 : (1 : ℝ≥0∞) ≤ T := by exact_mod_cast le_max_right t₀ 1
  have hT0 : (T : ℝ≥0∞) ≠ 0 := (lt_of_lt_of_le one_pos hT1).ne'
  refine ⟨T + 4 * K, ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK⟩, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxTerm]
  set s := ENNReal.ofReal √(n : ℝ)
  have hs0 : s ≠ 0 := by
    simp only [s, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hst : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hns : (n : ℝ≥0∞) = s * s := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  set c := (T : ℝ≥0∞) * s
  have hc0 : c ≠ 0 := mul_ne_zero hT0 hs0
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hst
  set V : ℕ → Ω → ℝ≥0∞ := fun k ω => N (Z k ω)
  have hVm : ∀ k, Measurable (V k) := fun k => hN.measurable.comp (hZm k)
  have htail : ∀ u : ℝ≥0∞, c ≤ u → u ≠ ⊤ → u ^ 2 * μ {ω | u < V 0 ω} ≤ K := by
    intro u hcu hut
    have hle : (t₀ : ℝ≥0∞) ≤ u := by
      refine le_trans ?_ hcu
      calc (t₀ : ℝ≥0∞) ≤ T := by exact_mod_cast le_max_left t₀ 1
        _ = T * 1 := (mul_one _).symm
        _ ≤ T * s := by
          gcongr
          simp only [s, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 (by exact_mod_cast hn))
    have h := ht₀ u.toNNReal (by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hut]; exact hle)
    rwa [ENNReal.coe_toNNReal hut] at h
  have hind := lintegral_indicator_le_of_tail (μ := μ) (hVm 0) hc0 hct htail
  have hindm : Measurable fun x : ℝ≥0∞ => {x | c < x}.indicator id x :=
    measurable_id.indicator (measurableSet_lt measurable_const measurable_id)
  have hpt : ∀ ω, maxTerm N Z n ω ≤ c + ∑ k ∈ Icc 1 n, {x | c < x}.indicator id (V k ω) :=
    fun ω => Finset.sup_le fun k hk => (le_add_indicator_id c (V k ω)).trans
      (add_le_add le_rfl (Finset.single_le_sum
        (f := fun k => {x | c < x}.indicator id (V k ω)) (fun _ _ => zero_le) hk))
  have heq : ∀ k, ∫⁻ ω, {x | c < x}.indicator id (V k ω) ∂μ =
      ∫⁻ ω, {x | c < x}.indicator id (V 0 ω) ∂μ := fun k =>
    ((hid k).comp (hindm.comp hN.measurable)).lintegral_eq
  calc ∫⁻ ω, maxTerm N Z n ω ∂μ
      ≤ ∫⁻ ω, (c + ∑ k ∈ Icc 1 n, {x | c < x}.indicator id (V k ω)) ∂μ := lintegral_mono hpt
    _ = c + ∑ k ∈ Icc 1 n, ∫⁻ ω, {x | c < x}.indicator id (V k ω) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum (f := fun k ω => {x | c < x}.indicator id (V k ω)) _
            fun k _ => hindm.comp (hVm k)]
    _ = c + n * ∫⁻ ω, {x | c < x}.indicator id (V 0 ω) ∂μ := by
        rw [Finset.sum_congr rfl fun k _ => heq k, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ c + n * (4 * K * c⁻¹) := by gcongr
    _ = T * s + 4 * K * (T : ℝ≥0∞)⁻¹ * (s * (s * s⁻¹)) := by
        rw [hns, ENNReal.mul_inv (Or.inl hT0) (Or.inl ENNReal.coe_ne_top)]
        ring
    _ = T * s + 4 * K * (T : ℝ≥0∞)⁻¹ * s := by
        rw [ENNReal.mul_inv_cancel hs0 hst, mul_one]
    _ ≤ T * s + 4 * K * 1 * s := by
        gcongr
        exact ENNReal.inv_le_one.2 hT1
    _ = (T + 4 * K) * s := by ring

/-- **Uniform first moments from stochastic boundedness**: for i.i.d. `Z_1, Z_2, …` with
`‖Z‖ < ∞` almost surely, if `‖S_n‖/√n` is stochastically bounded, then
`E max_{k ≤ n} ‖S_k‖ ≤ C √n` for every `n`, with `C < ∞`; in particular
`sup_n E ‖S_n‖/√n < ∞`. No moment of `‖Z‖` is assumed: a weak second moment follows
(`exists_eventually_sq_mul_measure_lt_le`). The proof is that of the necessity part of
Theorem 2.1(b) of del Barrio, Giné and Matrán (1999), pp. 1015–1016, displays (2.5)–(2.10):
Hoffmann-Jørgensen's inequality (van der Vaart and Wellner (2023), Proposition A.1.5, p. 598,
`hoffmannJorgensen_moment`) with the threshold `M √n` from the stochastic boundedness of the
maxima, and the bound on the maximal term (`exists_lintegral_maxTerm_le`). Ottaviani's
inequality replaces Montgomery-Smith's (1994) Lévy-type inequality for i.i.d. vectors used
there. -/
theorem exists_lintegral_maxSum_le_of_stochBounded (hN : IsSupNormLike N)
    (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hfin : ∀ᵐ ω ∂μ, N (Z 0 ω) ≠ ⊤)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (partialSum Z n ω)} ≤ ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n : ℕ, ∫⁻ ω, maxSum N Z n ω ∂μ ≤ C * ENNReal.ofReal √(n : ℝ) := by
  obtain ⟨K, hK, ht⟩ := exists_eventually_sq_mul_measure_lt_le hN hZm hZ hid hfin hsb
  obtain ⟨C₅, hC₅, hmax⟩ := exists_lintegral_maxTerm_le hN hZm hid hK ht
  obtain ⟨M, hM⟩ := exists_eventually_measure_lt_maxSum_le hN hZm hZ hid hfin hsb
    (ε := 8⁻¹) (by simp)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hM
  refine ⟨8 * (M + C₅) + N₀ * C₅, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hC₅⟩),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC₅⟩, fun n => ?_⟩
  set s := ENNReal.ofReal √(n : ℝ)
  rcases lt_or_ge n N₀ with hn | hn
  · calc ∫⁻ ω, maxSum N Z n ω ∂μ ≤ ∫⁻ ω, n * maxTerm N Z n ω ∂μ :=
          lintegral_mono fun ω => maxSum_le_mul_maxTerm hN n ω
      _ = n * ∫⁻ ω, maxTerm N Z n ω ∂μ := lintegral_const_mul _ (measurable_maxTerm hN hZm n)
      _ ≤ N₀ * (C₅ * s) := by gcongr; exact hmax n
      _ ≤ (8 * (M + C₅) + N₀ * C₅) * s := by rw [add_mul, ← mul_assoc]; exact le_add_self
  have hτ : 4 ^ (1 : ℝ) * μ {ω | (M : ℝ≥0∞) * s < maxSum N Z n ω} ≤ 2⁻¹ := by
    rw [ENNReal.rpow_one]
    calc 4 * μ {ω | (M : ℝ≥0∞) * s < maxSum N Z n ω} ≤ 4 * 8⁻¹ := by gcongr; exact hN₀ n hn
      _ = 2⁻¹ := by
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
          ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hHJ := hoffmannJorgensen_moment hN hZm hZ n one_pos hτ
  simp only [ENNReal.rpow_one] at hHJ
  calc ∫⁻ ω, maxSum N Z n ω ∂μ ≤ 2 * 4 * ((M : ℝ≥0∞) * s + ∫⁻ ω, maxTerm N Z n ω ∂μ) := hHJ
    _ ≤ 2 * 4 * ((M : ℝ≥0∞) * s + C₅ * s) := by gcongr; exact hmax n
    _ = 8 * (M + C₅) * s := by ring
    _ ≤ (8 * (M + C₅) + N₀ * C₅) * s := by gcongr; exact le_self_add

omit [MeasurableAdd₂ E] [IsProbabilityMeasure μ] in
/-- `‖S_n‖ ≤ max_{k ≤ n} ‖S_k‖`. -/
theorem norm_partialSum_le_maxSum (hN : IsSupNormLike N) (n : ℕ) (ω : Ω) :
    N (partialSum Z n ω) ≤ maxSum N Z n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [partialSum_zero, hN.map_zero]; exact zero_le
  · exact le_sup (f := fun k => N (partialSum Z k ω)) (mem_Icc.2 ⟨hn, le_rfl⟩)

end Maxima

/-! ### The empirical process: `sup_n E ‖𝔾ₙ‖_𝓕 < ∞` from stochastic boundedness -/

section EmpProc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

omit [IsProbabilityMeasure μ] in
/-- The centred evaluations `Zᵢ(h) = h(Xᵢ) − P h` over a countable class of measurable
functions with an integrable envelope are measurable, i.i.d. and finite. -/
theorem centredEval_iid (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓗 : Set (𝒳 → ℝ)} (hm : ∀ h ∈ 𝓗, Measurable h)
    {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0))) (hG : ∀ h ∈ 𝓗, ∀ z, |h z| ≤ G z) :
    (∀ i, Measurable (centredEval (μ.map (X 0)) 𝓗 X i)) ∧
      iIndepFun (centredEval (μ.map (X 0)) 𝓗 X) μ ∧
      (∀ i, IdentDistrib (centredEval (μ.map (X 0)) 𝓗 X i)
        (centredEval (μ.map (X 0)) 𝓗 X 0) μ μ) ∧
      ∀ ω, supNorm (centredEval (μ.map (X 0)) 𝓗 X 0 ω) ≠ ⊤ := by
  set P := μ.map (X 0)
  set φ : 𝒳 → 𝓗 → ℝ := fun z h => (h : 𝒳 → ℝ) z - ∫ y, (h : 𝒳 → ℝ) y ∂P
  have hφ : Measurable φ := measurable_pi_iff.2 fun h => (hm h h.2).sub_const _
  refine ⟨fun i => hφ.comp (hX i), hind.comp (fun _ => φ) fun _ => hφ,
    fun i => (hid i).comp hφ, fun ω => ?_⟩
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := G (X 0 ω) + ∫ y, G y ∂P))
    (iSup_le fun h => ?_)
  exact enorm_sub_integral_le hGi (hG h h.2) (X 0 ω)

omit [MeasurableSpace Ω] in
/-- `‖𝔾ₙ‖_𝓗` at `X₁, …, Xₙ` is `‖S_n‖/√n` for the centred evaluations, in the form
`{M < ‖𝔾ₙ‖_𝓗} = {M √n < ‖S_n‖}` for `n ≥ 1`. -/
theorem setOf_lt_empProcSup_succ_eq {P : Measure 𝒳} (𝓗 : Set (𝒳 → ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (M : ℝ≥0∞) :
    {ω | M < empProcSup P 𝓗 (fun i : Fin n => X (i + 1) ω)} =
      {ω | M * ENNReal.ofReal √(n : ℝ) < supNorm (partialSum (centredEval P 𝓗 X) n ω)} := by
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs0 : ENNReal.ofReal √(n : ℝ) ≠ 0 := by simpa using hpos
  ext ω
  simp only [Set.mem_ofPred_eq, empProcSup_succ_eq, ENNReal.ofReal_inv_of_pos hpos]
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inl hs0)
    (Or.inl ENNReal.ofReal_ne_top)]

/-- **`sup_n E ‖𝔾ₙ‖_𝓗 < ∞` from stochastic boundedness, countable classes** (uniform first
moment, the case `r = 1` of the remark after Lemma 2.3.9 of van der Vaart and Wellner (2023),
p. 178, under stochastic boundedness instead of weak convergence to a tight Gaussian limit, as
in the necessity proof of Theorem 2.1(b) of del Barrio, Giné and Matrán (1999),
pp. 1015–1016; the tail statement of the first assertion is not derived): for an i.i.d.
sequence with law `P` and a countable class `𝓗` of measurable functions with an integrable
envelope, if `‖𝔾ₙ‖_𝓗` is stochastically bounded (for every `ε > 0` there is `M` with
`P(‖𝔾ₙ‖_𝓗 > M) ≤ ε` for all large `n`), then `E ‖𝔾ₙ‖_𝓗 ≤ C` for every `n`, with `C < ∞`.
No square-integrability and no weak convergence is assumed. This is
`exists_lintegral_maxSum_le_of_stochBounded` for `Zᵢ(h) = h(Xᵢ) − P h`. -/
theorem exists_lintegral_empProcSup_le_of_stochBounded_countable (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓗 : Set (𝒳 → ℝ)}
    (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {G : 𝒳 → ℝ}
    (hGi : Integrable G (μ.map (X 0))) (hG : ∀ h ∈ 𝓗, ∀ z, |h z| ≤ G z)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) < empProcSup (μ.map (X 0)) 𝓗 (fun i : Fin n => X i ω)} ≤ ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n : ℕ, ∫⁻ ω, empProcSup (μ.map (X 0)) 𝓗 (fun i : Fin n => X i ω) ∂μ ≤ C := by
  have : Countable 𝓗 := hc.to_subtype
  set P := μ.map (X 0)
  have hlaw : ∀ i, μ.map (X i) = P := fun i => (hid i).map_eq
  set Z := centredEval P 𝓗 X
  obtain ⟨hZm, hZ, hZid, hZfin⟩ := centredEval_iid hX hind hid hm hGi hG
  have hN := isSupNormLike_supNorm (T := 𝓗)
  have hFm := measurable_empProcSup (P := P) hc hm
  have hsb' : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < supNorm (partialSum Z n ω)} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hsb ε hε
    refine ⟨M, ?_⟩
    filter_upwards [hM, eventually_ge_atTop 1] with n h hn
    rwa [← setOf_lt_empProcSup_succ_eq 𝓗 hn, measure_sample_succ_eq hX hind hlaw (hFm n)]
  obtain ⟨C, hC, hCn⟩ := exists_lintegral_maxSum_le_of_stochBounded hN hZm hZ hZid
    (ae_of_all _ hZfin) hsb'
  refine ⟨C, hC, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empProcSup, empProc]
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set s := ENNReal.ofReal √(n : ℝ)
  have hs0 : s ≠ 0 := by simpa [s] using hpos
  rw [← lintegral_sample_succ_eq hX hind hlaw (hFm n)]
  simp_rw [empProcSup_succ_eq, ENNReal.ofReal_inv_of_pos hpos]
  calc ∫⁻ ω, s⁻¹ * supNorm (partialSum Z n ω) ∂μ
      = s⁻¹ * ∫⁻ ω, supNorm (partialSum Z n ω) ∂μ :=
        lintegral_const_mul _ (hN.measurable.comp (measurable_partialSum hZm n))
    _ ≤ s⁻¹ * ∫⁻ ω, maxSum supNorm Z n ω ∂μ :=
        by gcongr with ω; exact norm_partialSum_le_maxSum hN n ω
    _ ≤ s⁻¹ * (C * s) := by gcongr; exact hCn n
    _ = C := by
        rw [mul_comm C, ← mul_assoc, ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]

/-- **`sup_n E ‖𝔾ₙ‖_𝓕 < ∞` from stochastic boundedness** (van der Vaart and Wellner (2023),
the case `r = 1` of the remark after Lemma 2.3.9, p. 178; in the general form of the proof of
Theorem 2.1(b) of del Barrio, Giné and Matrán (1999), pp. 1015–1016): for an i.i.d. sequence
and a pointwise measurable class `𝓕` (Example 2.3.4, p. 174) with an integrable envelope, if
`‖𝔾ₙ‖_𝓕` is stochastically bounded then `E ‖𝔾ₙ‖_𝓕 ≤ C` for all `n`, with `C < ∞`.

Deviation: the book's hypothesis is weak convergence to a tight Gaussian limit and its
conclusion is `x² sup_n P*(‖𝔾ₙ‖_𝓕 > x) → 0`, whose consequence (the remark after Lemma 2.3.9)
is the uniform bound on `E*‖𝔾ₙ‖^r_𝓕` for `r < 2`. Here only stochastic boundedness is assumed
and the conclusion is the uniform bound on the first moment; the tail statement
`x² sup_n P(‖𝔾ₙ‖_𝓕 > x) → 0` and the bounds for other `r < 2` are not derived. The statement
also assumes a pointwise measurable class and an integrable envelope, which the book's lemma
does not need. -/
theorem exists_lintegral_empProcSup_le_of_stochBounded (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) < empProcSup (μ.map (X 0)) 𝓕 (fun i : Fin n => X i ω)} ≤ ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n : ℕ, ∫⁻ ω, empProcSup (μ.map (X 0)) 𝓕 (fun i : Fin n => X i ω) ∂μ ≤ C := by
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have heq : ∀ n (y : Fin n → 𝒳), empProcSup (μ.map (X 0)) 𝓕 y =
      empProcSup (μ.map (X 0)) 𝓖 y := fun n y =>
    empProcSup_eq_of_pointwise h𝓖𝓕 (fun f hf => (h𝓕m f hf).aestronglyMeasurable) happrox
      hGi hG y
  simp_rw [heq] at hsb ⊢
  exact exists_lintegral_empProcSup_le_of_stochBounded_countable hX hind hid h𝓖c
    (fun f hf => h𝓕m f (h𝓖𝓕 hf)) hGi (fun f hf => hG f (h𝓖𝓕 hf)) hsb

end EmpProc

/-! ### Moments of order `p ≥ 2` and uniform integrability -/

section Tail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **A truncated moment from a Hoffmann-Jørgensen-type tail inequality**: if
`P(Y > c t) ≤ a P(Y > t)² + P(W > t)` for every `t`, then for every `s`,
`E Y^p 1{Y > c s} ≤ 2 c^p (a P(Y > s) E Y^p + E W^p)`. This is the truncated form of the step
from the tail inequality to the moment inequality in the proof of Proposition A.1.5 of van der
Vaart and Wellner (2023), p. 598 (`lintegral_rpow_le_of_tail`); it gives the uniform
integrability of `‖S_n/√n‖^p` used for the convergence of moments. -/
theorem lintegral_indicator_rpow_le_of_tail [IsProbabilityMeasure μ] {Y W : Ω → ℝ≥0∞}
    (hY : Measurable Y) (hW : Measurable W) {p : ℝ} (hp : 0 < p) {c a : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤)
    (htail : ∀ t, μ {ω | c * t < Y ω} ≤ a * μ {ω | t < Y ω} ^ 2 + μ {ω | t < W ω})
    (s : ℝ≥0∞) :
    ∫⁻ ω, {ω | c * s < Y ω}.indicator (fun ω => Y ω ^ p) ω ∂μ ≤
      2 * c ^ p * (a * μ {ω | s < Y ω} * ∫⁻ ω, Y ω ^ p ∂μ + ∫⁻ ω, W ω ^ p ∂μ) := by
  set A := {ω | c * s < Y ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hY
  set Y' : Ω → ℝ≥0∞ := A.indicator Y
  have hY' : Measurable Y' := hY.indicator hA
  have hind_eq : (fun ω => A.indicator (fun ω => Y ω ^ p) ω) = fun ω => Y' ω ^ p := by
    funext ω
    by_cases h : ω ∈ A
    · simp [Y', Set.indicator_of_mem h]
    · simp [Y', Set.indicator_of_notMem h, ENNReal.zero_rpow_of_pos hp]
  rw [hind_eq]
  set I := ∫⁻ ω, Y ω ^ p ∂μ
  set J := ∫⁻ ω, W ω ^ p ∂μ
  set q := μ {ω | s < Y ω}
  let t : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r ^ p⁻¹
  have ht_mono : Monotone t := fun r u hru =>
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hru) (inv_nonneg.2 hp.le)
  have hanti : ∀ V : Ω → ℝ≥0∞, Antitone fun r => μ {ω | t r < V ω} := fun V r u hru =>
    measure_mono fun ω h => lt_of_le_of_lt (ht_mono hru) h
  have hLC : ∀ V : Ω → ℝ≥0∞, Measurable V →
      ∫⁻ ω, V ω ^ p ∂μ = ∫⁻ r in Set.Ioi (0 : ℝ), μ {ω | t r < V ω} := by
    intro V hV
    rw [lintegral_eq_lintegral_meas_ofReal_lt (hV.pow_const p)]
    refine lintegral_congr fun r => congrArg μ (Set.ext fun ω => ?_)
    exact (ENNReal.rpow_inv_lt_iff hp).symm
  have hY'c : Measurable fun ω => Y' ω / c := hY'.div_const c
  have hI : ∫⁻ ω, Y' ω ^ p ∂μ = c ^ p * ∫⁻ ω, (Y' ω / c) ^ p ∂μ := by
    rw [← lintegral_const_mul _ (hY'c.pow_const p)]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_div_cancel hc0 hc]
  have hset2 : ∀ r, {ω | t r < Y' ω / c} = {ω | c * t r < Y' ω} := by
    intro r; ext ω
    simp only [Set.mem_ofPred_eq]
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc), mul_comm]
  set ind : ℝ → ℝ≥0∞ := {r : ℝ | ENNReal.ofReal r ≤ s ^ p}.indicator 1
  have hind_meas : Measurable ind :=
    measurable_one.indicator (measurableSet_le ENNReal.measurable_ofReal measurable_const)
  have hptw : ∀ r, μ {ω | c * t r < Y' ω} ≤
      ind r * μ A + a * q * μ {ω | t r < Y ω} + μ {ω | t r < W ω} := by
    intro r
    by_cases hr : t r ≤ s
    · have : ind r = 1 := by
        simp only [ind]
        rw [Set.indicator_of_mem (show r ∈ {r : ℝ | ENNReal.ofReal r ≤ s ^ p} from
          (ENNReal.rpow_inv_le_iff hp).1 hr)]
        rfl
      rw [this, one_mul]
      refine le_add_right (le_add_right (measure_mono fun ω hω => ?_))
      by_contra hA'
      have hω' : c * t r < Y' ω := hω
      simp only [Y', Set.indicator_of_notMem hA'] at hω'
      exact absurd hω' (not_lt.2 zero_le)
    · replace hr := not_le.1 hr
      have hmono : μ {ω | t r < Y ω} ≤ q := measure_mono fun ω h => lt_trans hr h
      calc μ {ω | c * t r < Y' ω} ≤ μ {ω | c * t r < Y ω} :=
            measure_mono fun ω h => lt_of_lt_of_le h (Set.indicator_le_self A Y ω)
        _ ≤ a * μ {ω | t r < Y ω} ^ 2 + μ {ω | t r < W ω} := htail _
        _ ≤ a * q * μ {ω | t r < Y ω} + μ {ω | t r < W ω} := by
            rw [sq, ← mul_assoc]
            gcongr
        _ ≤ _ := add_le_add (le_add_left le_rfl) le_rfl
  have hint : ∫⁻ ω, (Y' ω / c) ^ p ∂μ ≤ s ^ p * μ A + a * q * I + J := by
    rw [hLC _ hY'c]
    simp_rw [hset2]
    calc ∫⁻ r in Set.Ioi (0 : ℝ), μ {ω | c * t r < Y' ω}
        ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
            (ind r * μ A + a * q * μ {ω | t r < Y ω} + μ {ω | t r < W ω}) :=
          lintegral_mono hptw
      _ = (∫⁻ r in Set.Ioi (0 : ℝ), ind r) * μ A +
            a * q * (∫⁻ r in Set.Ioi (0 : ℝ), μ {ω | t r < Y ω}) +
            ∫⁻ r in Set.Ioi (0 : ℝ), μ {ω | t r < W ω} := by
          rw [lintegral_add_right _ (hanti W).measurable,
            lintegral_add_left (hind_meas.mul_const _), lintegral_mul_const _ hind_meas,
            lintegral_const_mul _ (hanti Y).measurable]
      _ = s ^ p * μ A + a * q * I + J := by
          rw [← hLC Y hY, ← hLC W hW,
            lintegral_indicator_one (measurableSet_le ENNReal.measurable_ofReal measurable_const),
            volume_Ioi_ofReal_le]
  have hMarkov : ∀ V : Ω → ℝ≥0∞, Measurable V →
      s ^ p * μ {ω | s < V ω} ≤ ∫⁻ ω, V ω ^ p ∂μ := by
    intro V hV
    calc s ^ p * μ {ω | s < V ω} ≤ s ^ p * μ {ω | s ^ p ≤ V ω ^ p} := by
          refine mul_le_mul' le_rfl (measure_mono fun ω hω => ?_)
          have h' : s < V ω := hω
          exact ENNReal.rpow_le_rpow h'.le hp.le
      _ ≤ ∫⁻ ω, V ω ^ p ∂μ := mul_meas_ge_le_lintegral₀ (hV.pow_const p).aemeasurable _
  have hA_le : s ^ p * μ A ≤ a * q * I + J := by
    calc s ^ p * μ A ≤ s ^ p * (a * q ^ 2 + μ {ω | s < W ω}) := by gcongr; exact htail s
      _ = a * q * (s ^ p * q) + s ^ p * μ {ω | s < W ω} := by ring
      _ ≤ a * q * I + J := by gcongr; exacts [hMarkov Y hY, hMarkov W hW]
  calc ∫⁻ ω, Y' ω ^ p ∂μ = c ^ p * ∫⁻ ω, (Y' ω / c) ^ p ∂μ := hI
    _ ≤ c ^ p * (s ^ p * μ A + a * q * I + J) := by gcongr
    _ ≤ c ^ p * ((a * q * I + J) + a * q * I + J) := by gcongr
    _ = 2 * c ^ p * (a * q * I + J) := by ring

end Tail

section Moments

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {N : E → ℝ≥0∞} {Z : ℕ → Ω → E}

omit [IsProbabilityMeasure μ] in
/-- `{ω | x < s⁻¹ V ω} = {ω | x s < V ω}` for `0 < s < ∞`. -/
theorem setOf_lt_inv_mul_eq {s : ℝ≥0∞} (hs0 : s ≠ 0) (hst : s ≠ ⊤) (x : ℝ≥0∞)
    (V : Ω → ℝ≥0∞) : {ω | x < s⁻¹ * V ω} = {ω | x * s < V ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inl hs0) (Or.inl hst)]

omit [IsProbabilityMeasure μ] in
/-- `n (√n)^{-p} ≤ 1` for `n ≥ 1` and `p ≥ 2`. -/
theorem natCast_mul_inv_rpow_le_one {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 2 ≤ p) :
    (n : ℝ≥0∞) * (ENNReal.ofReal √(n : ℝ))⁻¹ ^ p ≤ 1 := by
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [ENNReal.inv_rpow, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by linarith)]
  have hsp : (n : ℝ) ≤ √(n : ℝ) ^ p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 / 2 * p) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h0 : ENNReal.ofReal (√(n : ℝ) ^ p) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hpos p
  calc (n : ℝ≥0∞) * (ENNReal.ofReal (√(n : ℝ) ^ p))⁻¹
      ≤ ENNReal.ofReal (√(n : ℝ) ^ p) * (ENNReal.ofReal (√(n : ℝ) ^ p))⁻¹ := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hsp
    _ = 1 := ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top

omit [MeasurableAdd₂ E] in
/-- **The maximal term in `L_p`, `p ≥ 2`** (compare Problem 2.3.3, van der Vaart and Wellner
(2023), p. 183, and the condition `E max_{i ≤ n} ‖X_i‖^p / n^{p/2} → 0` in the discussion
after Proposition A.1.5, p. 599): if the `Z_k` are identically distributed with `E ‖Z‖^p < ∞`,
then `E (max_{k ≤ n} ‖Z_k‖/√n)^p → 0`. -/
theorem tendsto_lintegral_inv_mul_maxTerm_rpow (hN : IsSupNormLike N)
    (hZm : ∀ i, Measurable (Z i)) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) {p : ℝ}
    (hp : 2 ≤ p) (hV : ∫⁻ ω, N (Z 0 ω) ^ p ∂μ ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ((ENNReal.ofReal √(n : ℝ))⁻¹ * maxTerm N Z n ω) ^ p ∂μ)
      atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  set s : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal √(n : ℝ) with hsdef
  have hs : Tendsto s atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  set V : ℕ → Ω → ℝ≥0∞ := fun k ω => N (Z k ω)
  have hVm : ∀ k, Measurable (V k) := fun k => hN.measurable.comp (hZm k)
  have hVfin : ∀ᵐ ω ∂μ, V 0 ω ≠ ⊤ := by
    filter_upwards [ae_lt_top ((hVm 0).pow_const p) hV] with ω hω
    intro htop
    simp [V, htop, ENNReal.top_rpow_of_pos hp0] at hω
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  set δ : ℝ≥0∞ := (ε / 2) ^ p⁻¹
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hδ0 : δ ≠ 0 := by
    simp only [δ, ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and, not_lt]
    exact ⟨fun h => absurd h hε2, fun _ => (inv_pos.2 hp0).le⟩
  have hδt : δ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp0.le)
    (ENNReal.div_ne_top hεt two_ne_zero)
  have hδp : δ ^ p = ε / 2 := ENNReal.rpow_inv_rpow hp0.ne' _
  set F : ℕ → Ω → ℝ≥0∞ := fun n ω => {x | δ * s n < x}.indicator (fun x => x ^ p) (V 0 ω)
  have hFm : ∀ n, Measurable (F n) := fun n =>
    (measurable_id.pow_const p).indicator (measurableSet_lt measurable_const measurable_id)
      |>.comp (hVm 0)
  have hδs : Tendsto (fun n => δ * s n) atTop (𝓝 ⊤) := by
    have := ENNReal.Tendsto.const_mul (a := δ) hs (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top hδ0] at this
  have hF : Tendsto (fun n => ∫⁻ ω, F n ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
      (fun ω => V 0 ω ^ p) hFm
      (fun n => Eventually.of_forall fun ω => Set.indicator_le_self _ _ _) hV ?_
    · simpa using h
    filter_upwards [hVfin] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδs.eventually (Ioi_mem_nhds (lt_top_iff_ne_top.2 hω))] with n hn
    simp only [F]
    rw [Set.indicator_of_notMem (show V 0 ω ∉ {x | δ * s n < x} from not_lt.2 hn.le)]
  filter_upwards [hF.eventually (Iic_mem_nhds (ENNReal.half_pos hε.ne')),
    eventually_ge_atTop 1] with n hFn hn
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs0 : s n ≠ 0 := by simpa [s] using hpos
  have hst : s n ≠ ⊤ := ENNReal.ofReal_ne_top
  set c := δ * s n
  have hne : (Icc 1 n).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hn⟩⟩
  have hpt : ∀ ω, maxTerm N Z n ω ^ p ≤
      c ^ p + ∑ k ∈ Icc 1 n, {x | c < x}.indicator (fun x => x ^ p) (V k ω) := by
    intro ω
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup _ hne fun k => V k ω
    rw [maxTerm, hjeq]
    have hsingle := Finset.single_le_sum
      (f := fun k => {x | c < x}.indicator (fun x => x ^ p) (V k ω)) (fun _ _ => zero_le) hj
    by_cases hc : c < V j ω
    · rw [Set.indicator_of_mem (show V j ω ∈ {x | c < x} from hc)] at hsingle
      exact le_add_left hsingle
    · exact le_add_right (ENNReal.rpow_le_rpow (not_lt.1 hc) hp0.le)
  have hindm : Measurable fun x : ℝ≥0∞ => {x | c < x}.indicator (fun x => x ^ p) x :=
    (measurable_id.pow_const p).indicator (measurableSet_lt measurable_const measurable_id)
  have heq : ∀ k, ∫⁻ ω, {x | c < x}.indicator (fun x => x ^ p) (V k ω) ∂μ =
      ∫⁻ ω, F n ω ∂μ := fun k =>
    ((hid k).comp (hindm.comp hN.measurable)).lintegral_eq
  have hmax : ∫⁻ ω, maxTerm N Z n ω ^ p ∂μ ≤ c ^ p + n * ∫⁻ ω, F n ω ∂μ := by
    calc ∫⁻ ω, maxTerm N Z n ω ^ p ∂μ
        ≤ ∫⁻ ω, (c ^ p + ∑ k ∈ Icc 1 n, {x | c < x}.indicator (fun x => x ^ p) (V k ω)) ∂μ :=
          lintegral_mono hpt
      _ = c ^ p + ∑ k ∈ Icc 1 n, ∫⁻ ω, {x | c < x}.indicator (fun x => x ^ p) (V k ω) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum (f := fun k ω => {x | c < x}.indicator (fun x => x ^ p) (V k ω))
              _ fun k _ => hindm.comp (hVm k)]
      _ = c ^ p + n * ∫⁻ ω, F n ω ∂μ := by
          rw [Finset.sum_congr rfl fun k _ => heq k, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
  calc ∫⁻ ω, ((s n)⁻¹ * maxTerm N Z n ω) ^ p ∂μ
      = (s n)⁻¹ ^ p * ∫⁻ ω, maxTerm N Z n ω ^ p ∂μ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        exact lintegral_const_mul _ ((measurable_maxTerm hN hZm n).pow_const p)
    _ ≤ (s n)⁻¹ ^ p * (c ^ p + n * ∫⁻ ω, F n ω ∂μ) := by gcongr
    _ = δ ^ p + (n * (s n)⁻¹ ^ p) * ∫⁻ ω, F n ω ∂μ := by
        rw [mul_add, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        congr 1
        · congr 1
          show (s n)⁻¹ * (δ * s n) = δ
          rw [mul_comm δ, ← mul_assoc, ENNReal.inv_mul_cancel hs0 hst, one_mul]
        · ring
    _ ≤ ε / 2 + 1 * (ε / 2) := by
        rw [hδp]
        gcongr
        exact natCast_mul_inv_rpow_le_one hn hp
    _ = ε := by rw [one_mul, ENNReal.add_halves]

/-- **Uniform `p`-th moments of the normalized maxima**, `p ≥ 2`: for i.i.d. `Z_1, Z_2, …` with
`E ‖Z‖^p < ∞` and `‖S_n‖/√n` stochastically bounded,
`E (max_{k ≤ n} ‖S_k‖/√n)^p ≤ B < ∞` for all large `n`. This is Hoffmann-Jørgensen's inequality
(van der Vaart and Wellner (2023), Proposition A.1.5, p. 598, `hoffmannJorgensen_moment`) with
the threshold `M √n` (`exists_eventually_measure_lt_maxSum_le`) and
`tendsto_lintegral_inv_mul_maxTerm_rpow`. -/
theorem exists_eventually_lintegral_inv_mul_maxSum_rpow_le (hN : IsSupNormLike N)
    (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (partialSum Z n ω)} ≤ ε)
    {p : ℝ} (hp : 2 ≤ p) (hV : ∫⁻ ω, N (Z 0 ω) ^ p ∂μ ≠ ⊤) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, ((ENNReal.ofReal √(n : ℝ))⁻¹ * maxSum N Z n ω) ^ p ∂μ ≤ B := by
  have hp0 : 0 < p := by linarith
  have hfin : ∀ᵐ ω ∂μ, N (Z 0 ω) ≠ ⊤ := by
    filter_upwards [ae_lt_top ((hN.measurable.comp (hZm 0)).pow_const p) hV] with ω hω
    intro htop
    simp [htop, ENNReal.top_rpow_of_pos hp0] at hω
  have h4 : (4 : ℝ≥0∞) ^ p ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have h4t : (4 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
  obtain ⟨M, hM⟩ := exists_eventually_measure_lt_maxSum_le hN hZm hZ hid hfin hsb
    (ε := (4 ^ p)⁻¹ * 2⁻¹) (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 h4t) (by simp))
  have hJ := tendsto_lintegral_inv_mul_maxTerm_rpow hN hZm hid hp hV
  refine ⟨2 * 4 ^ p * ((M : ℝ≥0∞) ^ p + 1), ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofNat_ne_top h4t) (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hp0.le
    ENNReal.coe_ne_top, ENNReal.one_ne_top⟩), ?_⟩
  filter_upwards [hM, hJ.eventually (Iic_mem_nhds one_pos), eventually_ge_atTop 1]
    with n hMn hJn hn
  set s := ENNReal.ofReal √(n : ℝ)
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs0 : s ≠ 0 := by simpa [s] using hpos
  have hst : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hτ : 4 ^ p * μ {ω | (M : ℝ≥0∞) * s < maxSum N Z n ω} ≤ 2⁻¹ := by
    calc 4 ^ p * μ {ω | (M : ℝ≥0∞) * s < maxSum N Z n ω} ≤ 4 ^ p * ((4 ^ p)⁻¹ * 2⁻¹) := by
          gcongr
      _ = 2⁻¹ := by rw [← mul_assoc, ENNReal.mul_inv_cancel h4 h4t, one_mul]
  have hHJ := hoffmannJorgensen_moment hN hZm hZ n hp0 hτ
  have hsc : ∀ V : Ω → ℝ≥0∞, Measurable V →
      ∫⁻ ω, (s⁻¹ * V ω) ^ p ∂μ = s⁻¹ ^ p * ∫⁻ ω, V ω ^ p ∂μ := fun V hV => by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact lintegral_const_mul _ (hV.pow_const p)
  rw [hsc _ (measurable_maxSum hN hZm n)]
  rw [hsc _ (measurable_maxTerm hN hZm n)] at hJn
  have hMs : s⁻¹ ^ p * ((M : ℝ≥0∞) * s) ^ p = (M : ℝ≥0∞) ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_comm (M : ℝ≥0∞), ← mul_assoc,
      ENNReal.inv_mul_cancel hs0 hst, one_mul]
  calc s⁻¹ ^ p * ∫⁻ ω, maxSum N Z n ω ^ p ∂μ
      ≤ s⁻¹ ^ p * (2 * 4 ^ p * (((M : ℝ≥0∞) * s) ^ p + ∫⁻ ω, maxTerm N Z n ω ^ p ∂μ)) := by
        gcongr
    _ = 2 * 4 ^ p * (s⁻¹ ^ p * ((M : ℝ≥0∞) * s) ^ p +
        s⁻¹ ^ p * ∫⁻ ω, maxTerm N Z n ω ^ p ∂μ) := by ring
    _ ≤ 2 * 4 ^ p * ((M : ℝ≥0∞) ^ p + 1) := by rw [hMs]; gcongr

/-- **Uniform integrability of `‖S_n/√n‖^p`**, `p ≥ 2`: for i.i.d. `Z_1, Z_2, …` with
`E ‖Z‖^p < ∞` and `‖S_n‖/√n` stochastically bounded, for every `ε > 0` there is `K` with
`E (‖S_n‖/√n)^p 1{‖S_n‖/√n > K} ≤ ε` for all large `n`. The proof applies
`lintegral_indicator_rpow_le_of_tail` to the normalized maxima with Hoffmann-Jørgensen's tail
inequality (van der Vaart and Wellner (2023), Proposition A.1.4, p. 597, `hoffmannJorgensen`),
the moment bound `exists_eventually_lintegral_inv_mul_maxSum_rpow_le` and
`tendsto_lintegral_inv_mul_maxTerm_rpow`. Compare de Acosta and Giné (1979), Theorem 5.1, as
used by del Barrio, Giné and Matrán (1999), proof of Theorem 2.4(a), p. 1025. -/
theorem exists_eventually_lintegral_indicator_rpow_le (hN : IsSupNormLike N)
    (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (partialSum Z n ω)} ≤ ε)
    {p : ℝ} (hp : 2 ≤ p) (hV : ∫⁻ ω, N (Z 0 ω) ^ p ∂μ ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, {ω | (K : ℝ≥0∞) < (ENNReal.ofReal √(n : ℝ))⁻¹ * N (partialSum Z n ω)}.indicator
        (fun ω => ((ENNReal.ofReal √(n : ℝ))⁻¹ * N (partialSum Z n ω)) ^ p) ω ∂μ ≤ ε := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨B, hB, hBn⟩ := exists_eventually_lintegral_inv_mul_maxSum_rpow_le hN hZm hZ hid hsb
    hp hV
  have hJ := tendsto_lintegral_inv_mul_maxTerm_rpow hN hZm hid hp hV
  have h4t : (4 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
  set D := 2 * 4 ^ p * B * B
  have hD : D ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h4t) hB) hB
  have hinv : Tendsto (fun t : ℝ≥0 => D * ((t : ℝ≥0∞) ^ p)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ≥0 => ((t : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.inv_top]
      exact tendsto_inv_iff.2 (ENNReal.tendsto_coe_nhds_top.2 tendsto_id)
    have h2 : Tendsto (fun t : ℝ≥0 => ((t : ℝ≥0∞))⁻¹ ^ p) atTop (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp h1
      rwa [ENNReal.zero_rpow_of_pos hp0] at this
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr hD)
    rw [mul_zero] at h3
    exact h3.congr fun t => by rw [ENNReal.inv_rpow]
  obtain ⟨t, ht, ht1⟩ := ((hinv.eventually (Iic_mem_nhds (ENNReal.half_pos hε.ne'))).and
    (eventually_ge_atTop 1)).exists
  have htp0 : (t : ℝ≥0∞) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (by exact_mod_cast (zero_lt_one.trans_le ht1)) ENNReal.coe_ne_top).ne'
  have htpt : (t : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
  have hJ' : Tendsto (fun n : ℕ => 2 * 4 ^ p *
      ∫⁻ ω, ((ENNReal.ofReal √(n : ℝ))⁻¹ * maxTerm N Z n ω) ^ p ∂μ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2 * 4 ^ p) hJ
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h4t))
    rwa [mul_zero] at this
  refine ⟨4 * t, ?_⟩
  filter_upwards [hBn, hJ'.eventually (Iic_mem_nhds (ENNReal.half_pos hε.ne')),
    eventually_ge_atTop 1] with n hBn' hJn hn
  set s := ENNReal.ofReal √(n : ℝ)
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs0 : s ≠ 0 := by simpa [s] using hpos
  have hst : s ≠ ⊤ := ENNReal.ofReal_ne_top
  set Y : Ω → ℝ≥0∞ := fun ω => s⁻¹ * maxSum N Z n ω
  set W : Ω → ℝ≥0∞ := fun ω => s⁻¹ * maxTerm N Z n ω
  have hYm : Measurable Y := (measurable_maxSum hN hZm n).const_mul _
  have hWm : Measurable W := (measurable_maxTerm hN hZm n).const_mul _
  have htail : ∀ u, μ {ω | 4 * u < Y ω} ≤ 1 * μ {ω | u < Y ω} ^ 2 + μ {ω | u < W ω} := by
    intro u
    have h := hoffmannJorgensen hN hZm hZ n (u * s) (u * s)
    rw [one_mul]
    simp only [Y, W]
    rw [setOf_lt_inv_mul_eq hs0 hst, setOf_lt_inv_mul_eq hs0 hst,
      setOf_lt_inv_mul_eq hs0 hst]
    convert h using 3
    ring_nf
  have hmain := lintegral_indicator_rpow_le_of_tail hYm hWm hp0 (by norm_num) (by norm_num)
    htail (t : ℝ≥0∞)
  have hMarkov : (t : ℝ≥0∞) ^ p * μ {ω | (t : ℝ≥0∞) < Y ω} ≤ ∫⁻ ω, Y ω ^ p ∂μ := by
    calc (t : ℝ≥0∞) ^ p * μ {ω | (t : ℝ≥0∞) < Y ω}
        ≤ (t : ℝ≥0∞) ^ p * μ {ω | (t : ℝ≥0∞) ^ p ≤ Y ω ^ p} := by
          refine mul_le_mul' le_rfl (measure_mono fun ω hω => ?_)
          have h' : (t : ℝ≥0∞) < Y ω := hω
          exact ENNReal.rpow_le_rpow h'.le hp0.le
      _ ≤ ∫⁻ ω, Y ω ^ p ∂μ := mul_meas_ge_le_lintegral₀ (hYm.pow_const p).aemeasurable _
  have hq : μ {ω | (t : ℝ≥0∞) < Y ω} ≤ ((t : ℝ≥0∞) ^ p)⁻¹ * B := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl htp0) (Or.inl htpt),
      mul_comm]
    exact hMarkov.trans hBn'
  have hpt : ∀ ω, {ω | ((4 * t : ℝ≥0) : ℝ≥0∞) < s⁻¹ * N (partialSum Z n ω)}.indicator
      (fun ω => (s⁻¹ * N (partialSum Z n ω)) ^ p) ω ≤
      {ω | 4 * (t : ℝ≥0∞) < Y ω}.indicator (fun ω => Y ω ^ p) ω := by
    intro ω
    have hle : s⁻¹ * N (partialSum Z n ω) ≤ Y ω :=
      mul_le_mul' le_rfl (norm_partialSum_le_maxSum hN n ω)
    by_cases h : ((4 * t : ℝ≥0) : ℝ≥0∞) < s⁻¹ * N (partialSum Z n ω)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ((4 * t : ℝ≥0) : ℝ≥0∞) <
          s⁻¹ * N (partialSum Z n ω)} from h)]
      have h' : 4 * (t : ℝ≥0∞) < Y ω := by
        have : ((4 * t : ℝ≥0) : ℝ≥0∞) = 4 * (t : ℝ≥0∞) := by push_cast; ring
        rw [← this]; exact lt_of_lt_of_le h hle
      rw [Set.indicator_of_mem (show ω ∈ {ω | 4 * (t : ℝ≥0∞) < Y ω} from h')]
      exact ENNReal.rpow_le_rpow hle hp0.le
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ((4 * t : ℝ≥0) : ℝ≥0∞) <
          s⁻¹ * N (partialSum Z n ω)} from h)]
      exact zero_le
  calc _ ≤ ∫⁻ ω, {ω | 4 * (t : ℝ≥0∞) < Y ω}.indicator (fun ω => Y ω ^ p) ω ∂μ :=
        lintegral_mono hpt
    _ ≤ 2 * 4 ^ p * (1 * μ {ω | (t : ℝ≥0∞) < Y ω} * ∫⁻ ω, Y ω ^ p ∂μ +
        ∫⁻ ω, W ω ^ p ∂μ) := hmain
    _ = 2 * 4 ^ p * (μ {ω | (t : ℝ≥0∞) < Y ω} * ∫⁻ ω, Y ω ^ p ∂μ) +
        2 * 4 ^ p * ∫⁻ ω, W ω ^ p ∂μ := by ring
    _ ≤ 2 * 4 ^ p * ((((t : ℝ≥0∞) ^ p)⁻¹ * B) * B) + ε / 2 := by gcongr
    _ = D * ((t : ℝ≥0∞) ^ p)⁻¹ + ε / 2 := by simp only [D]; ring
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves ε

end Moments

/-! ### Convergence of moments of the empirical process -/

section Convergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Weak convergence gives stochastically bounded norms** (the portmanteau theorem, van der
Vaart and Wellner (2023), Theorem 1.3.4, p. 17, (i) ⇒ (iii), on the closed sets
`{‖z‖ ≥ k}`): if `Y_n ⇝ ν` with `ν` a Borel probability measure, then for every `ε > 0` there
is `M` with `P*(‖Y_n‖ > M) ≤ ε` for all large `n`. -/
theorem WeakConv.exists_eventually_measure_lt_enorm_le {D : Type*} [SeminormedAddCommGroup D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {Y : ℕ → Ω → D} {ν : Measure D}
    [IsProbabilityMeasure ν] (hw : WeakConv (fun _ : ℕ => μ) Y atTop ν) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop, μ {ω | (M : ℝ≥0∞) < ‖Y n ω‖ₑ} ≤ ε := by
  set F : ℕ → Set D := fun k => {z | (k : ℝ) ≤ ‖z‖}
  have hFc : ∀ k, IsClosed (F k) := fun k => isClosed_le continuous_const continuous_norm
  have hanti : Antitone F := fun k l hkl z (hz : (l : ℝ) ≤ ‖z‖) =>
    (show (k : ℝ) ≤ ‖z‖ from le_trans (Nat.cast_le.2 hkl) hz)
  have hlim := tendsto_measure_iInter_atTop (μ := ν)
    (fun k => (hFc k).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : ⋂ k, F k = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
    exact absurd (Set.mem_iInter.1 hz k) (not_le.2 hk)
  rw [h0, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  have hls := hw.limsup_measure_le_of_isClosed (hFc k)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt hls hk)] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn.le
  have hω' : ((k : ℝ≥0) : ℝ≥0∞) < ‖Y n ω‖ₑ := hω
  rw [← ofReal_norm, show ((k : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal k by simp,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg k)] at hω'
  exact hω'.le

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳}

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- `‖𝔾ₙ‖_{ℓ^∞(𝓕)} = ‖𝔾ₙ‖_𝓕` at every sample. -/
theorem enorm_empProcLInf_eq {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (y : Fin n → 𝒳) :
    ‖empProcLInf P hGi hG y‖ₑ = empProcSup P 𝓕 y := by
  have hle := empProcSup_le_enorm_empProcLInf subset_rfl hGi hG y
  refine le_antisymm ?_ hle
  have hne : empProcSup P 𝓕 y ≠ ⊤ := ne_top_of_le_ne_top enorm_ne_top hle
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal (lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun f => ?_)
  rw [empProcLInf_apply, Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hne]
  exact le_iSup₂_of_le (f : 𝒳 → ℝ) f.2 le_rfl

/-- **Convergence of moments of the empirical process** (van der Vaart and Wellner (2023), the
remark after Lemma 2.3.9 and the last assertion of Lemma 2.3.11, p. 178, extended to the
endpoint): for an i.i.d. sequence, a pointwise measurable class `𝓕` (Example 2.3.4, p. 174)
with an envelope `G` satisfying `P G^p < ∞` for some `p ≥ 2`, if `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` for a
Borel probability measure `ν`, then `E ‖𝔾ₙ‖_𝓕^r → ∫ ‖z‖^r dν < ∞` for every `0 < r ≤ p`,
including `r = p`.

Deviations: the book states the convergence for `0 < r < 2` (from the first assertion of
Lemma 2.3.9, without a moment condition on the envelope); here `r ≤ p` with `P G^p < ∞`,
`p ≥ 2`, which reaches the endpoint `r = p`, in the manner of de Acosta and Giné (1979),
Theorem 5.1, for sums in a Banach space (used by del Barrio, Giné and Matrán (1999), proof of
Theorem 2.4(a), p. 1025). Tightness of `ν` is not needed. The proof: uniform integrability of
`‖𝔾ₙ‖_𝓕^p` (`exists_eventually_lintegral_indicator_rpow_le`, from Hoffmann-Jørgensen's
inequalities) and Theorem 1.11.3 (i), p. 68 (`tendsto_outerLIntegral_of_unifIntegrable`). -/
theorem tendsto_lintegral_enorm_empProcLInf_rpow (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {p : ℝ} (hp : 2 ≤ p)
    (hGp : ∫⁻ z, ‖G z‖ₑ ^ p ∂(μ.map (X 0)) ≠ ⊤) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν) {r : ℝ} (hr : 0 < r) (hrp : r ≤ p) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ‖empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)‖ₑ ^ r ∂μ) atTop (𝓝 (∫⁻ z, ‖z‖ₑ ^ r ∂ν)) ∧
      ∫⁻ z, ‖z‖ₑ ^ r ∂ν < ⊤ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have : Countable 𝓖 := h𝓖c.to_subtype
  set P := μ.map (X 0)
  have hlaw : ∀ i, μ.map (X i) = P := fun i => (hid i).map_eq
  set Y : ℕ → Ω → LInf 𝓕 := fun n ω => empProcLInf P hGi hG (fun i : Fin n => X i ω)
  have h𝓖m : ∀ f ∈ 𝓖, Measurable f := fun f hf => h𝓕m f (h𝓖𝓕 hf)
  have hG𝓖 : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z := fun f hf => hG f (h𝓖𝓕 hf)
  have hnorm : ∀ n (y : Fin n → 𝒳), ‖empProcLInf P hGi hG y‖ₑ = empProcSup P 𝓖 y :=
    fun n y => (enorm_empProcLInf_eq hGi hG y).trans (empProcSup_eq_of_pointwise h𝓖𝓕
      (fun f hf => (h𝓕m f hf).aestronglyMeasurable) happrox hGi hG y)
  have hFm := measurable_empProcSup (P := P) h𝓖c h𝓖m
  set Z := centredEval P 𝓖 X
  obtain ⟨hZm, hZ, hZid, hZfin⟩ := centredEval_iid hX hind hid h𝓖m hGi hG𝓖
  have hN := isSupNormLike_supNorm (T := 𝓖)
  -- stochastic boundedness, from the weak convergence
  have hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < supNorm (partialSum Z n ω)} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hw.exists_eventually_measure_lt_enorm_le hε
    refine ⟨M, ?_⟩
    filter_upwards [hM, eventually_ge_atTop 1] with n h hn
    change μ {ω | (M : ℝ≥0∞) < ‖empProcLInf P hGi hG (fun i : Fin n => X i ω)‖ₑ} ≤ ε at h
    simp only [hnorm] at h
    rwa [← setOf_lt_empProcSup_succ_eq 𝓖 hn, measure_sample_succ_eq hX hind hlaw (hFm n)]
  -- the `p`-th moment of `‖Z‖`
  have hV : ∫⁻ ω, supNorm (Z 0 ω) ^ p ∂μ ≠ ⊤ := by
    set c : ℝ≥0∞ := ‖∫ y, G y ∂P‖ₑ
    have hpt : ∀ ω, supNorm (Z 0 ω) ≤ ‖G (X 0 ω)‖ₑ + c := fun ω => by
      refine iSup_le fun h => (enorm_sub_integral_le hGi (hG𝓖 h h.2) (X 0 ω)).trans ?_
      refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
      · rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      · show _ ≤ ‖∫ y, G y ∂P‖ₑ
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    have hGX : AEMeasurable (fun z => ‖G z‖ₑ ^ p) (μ.map (X 0)) :=
      hGi.1.aemeasurable.enorm.pow_const p
    have hint : ∫⁻ ω, ‖G (X 0 ω)‖ₑ ^ p ∂μ ≠ ⊤ := by
      rwa [← lintegral_map' hGX (hX 0).aemeasurable]
    have hGm : AEMeasurable (fun ω => ‖G (X 0 ω)‖ₑ ^ p) μ :=
      hGX.comp_aemeasurable (hX 0).aemeasurable
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, 2 ^ (p - 1) * (‖G (X 0 ω)‖ₑ ^ p + c ^ p) ∂μ) ?_
      (lintegral_mono fun ω => (ENNReal.rpow_le_rpow (hpt ω) hp0.le).trans
        (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith)))
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      ENNReal.ofNat_ne_top), lintegral_add_right' _ aemeasurable_const, lintegral_const,
      measure_univ, mul_one]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
      (ENNReal.add_ne_top.2 ⟨hint, ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top⟩)
  -- uniform integrability
  have hUI : Tendsto (fun M : ℝ => limsup (fun n => outerLIntegral μ fun ω =>
      {ω' | M < |‖Y n ω'‖ ^ r|}.indicator (fun ω' => ENNReal.ofReal |‖Y n ω'‖ ^ r|) ω) atTop)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_eventually_lintegral_indicator_rpow_le hN hZm hZ hZid hsb hp hV hε
    filter_upwards [eventually_ge_atTop (max 1 ((K : ℝ) ^ r))] with M hM
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hK, eventually_ge_atTop 1] with n hn hn1
    set U : Ω → ℝ≥0∞ := fun ω => {x | (K : ℝ≥0∞) < x}.indicator (fun x => x ^ p)
      (empProcSup P 𝓖 (fun i : Fin n => X i ω))
    have hindm : Measurable fun x : ℝ≥0∞ => {x | (K : ℝ≥0∞) < x}.indicator (fun x => x ^ p) x :=
      (measurable_id.pow_const p).indicator (measurableSet_lt measurable_const measurable_id)
    have hUm : Measurable U := hindm.comp ((hFm n).comp (measurable_pi_iff.2 fun i => hX _))
    have hpt : ∀ ω, {ω' | M < |‖Y n ω'‖ ^ r|}.indicator
        (fun ω' => ENNReal.ofReal |‖Y n ω'‖ ^ r|) ω ≤ U ω := by
      intro ω
      set a := ‖Y n ω‖
      have ha0 : 0 ≤ a := norm_nonneg _
      have hae : ENNReal.ofReal a = empProcSup P 𝓖 (fun i : Fin n => X i ω) := by
        rw [ofReal_norm]; exact hnorm n _
      by_cases h : M < |a ^ r|
      · rw [Set.indicator_of_mem (show ω ∈ {ω' | M < |‖Y n ω'‖ ^ r|} from h)]
        rw [abs_of_nonneg (Real.rpow_nonneg ha0 r)] at h ⊢
        have h1 : 1 < a := by
          by_contra h1
          have := Real.rpow_le_one ha0 (not_lt.1 h1) hr.le
          linarith [le_max_left 1 ((K : ℝ) ^ r)]
        have hKa : (K : ℝ) < a := by
          by_contra hKa
          have := Real.rpow_le_rpow ha0 (not_lt.1 hKa) hr.le
          linarith [le_max_right 1 ((K : ℝ) ^ r)]
        show _ ≤ {x | (K : ℝ≥0∞) < x}.indicator (fun x => x ^ p)
          (empProcSup P 𝓖 (fun i : Fin n => X i ω))
        have hKa' : (K : ℝ≥0∞) < ENNReal.ofReal a := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg K.2).2 hKa
        rw [← hae, Set.indicator_of_mem (show ENNReal.ofReal a ∈ {x | (K : ℝ≥0∞) < x} from
          hKa'), ENNReal.ofReal_rpow_of_nonneg ha0 hp0.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h1.le hrp)
      · rw [Set.indicator_of_notMem (show ω ∉ {ω' | M < |‖Y n ω'‖ ^ r|} from h)]
        exact zero_le
    calc outerLIntegral μ (fun ω => {ω' | M < |‖Y n ω'‖ ^ r|}.indicator
          (fun ω' => ENNReal.ofReal |‖Y n ω'‖ ^ r|) ω)
        ≤ ∫⁻ ω, U ω ∂μ := outerLIntegral_le_lintegral hUm hpt
      _ = ∫⁻ ω, {x | (K : ℝ≥0∞) < x}.indicator (fun x => x ^ p)
            (empProcSup P 𝓖 (fun i : Fin n => X (i + 1) ω)) ∂μ :=
          (lintegral_sample_succ_eq hX hind hlaw (hindm.comp (hFm n))).symm
      _ ≤ ε := by
          refine le_of_eq_of_le ?_ hn
          refine lintegral_congr fun ω => ?_
          simp only [empProcSup_succ_eq,
            ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 (by exact_mod_cast hn1 : (0 : ℝ) < n))]
          rfl
  -- Theorem 1.11.3
  have hf0 : ∀ z : LInf 𝓕, 0 ≤ ‖z‖ ^ r := fun z => Real.rpow_nonneg (norm_nonneg _) r
  have hc : ∀ z ∈ (Set.univ : Set (LInf 𝓕)), ContinuousAt (fun z : LInf 𝓕 => ‖z‖ ^ r) z :=
    fun z _ => (continuous_norm.rpow_const fun _ => Or.inr hr.le).continuousAt
  have hw' : WeakConv (fun _ : ℕ => μ) Y atTop (ν.map id) := by rwa [Measure.map_id]
  have hlim := tendsto_outerLIntegral_of_unifIntegrable hf0 hc measurable_id
    (fun _ => Set.mem_univ _) hw' hUI
  have hfin := lintegral_lt_top_of_unifIntegrable hf0 hc measurable_id
    (fun _ => Set.mem_univ _) hw' hUI
  have hconv : ∀ z : LInf 𝓕, ENNReal.ofReal (‖z‖ ^ r) = ‖z‖ₑ ^ r := fun z => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
  simp only [hconv, id] at hlim hfin
  refine ⟨hlim.congr fun n => ?_, hfin⟩
  refine outerLIntegral_of_measurable ?_
  simp only [Y, hnorm]
  exact ((hFm n).comp (measurable_pi_iff.2 fun i => hX _)).pow_const r

/-- **Convergence of the second moment of `‖𝔾ₙ‖_𝓕`**: the case `r = p = 2` of
`tendsto_lintegral_enorm_empProcLInf_rpow`, for an envelope `G ∈ L₂(P)`. -/
theorem tendsto_lintegral_enorm_empProcLInf_sq (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hG2 : MemLp G 2 (μ.map (X 0))) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ‖empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)‖ₑ ^ 2 ∂μ) atTop (𝓝 (∫⁻ z, ‖z‖ₑ ^ 2 ∂ν)) ∧
      ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν < ⊤ := by
  have hGp : ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂(μ.map (X 0)) ≠ ⊤ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hG2.eLpNorm_lt_top).ne
  have h := tendsto_lintegral_enorm_empProcLInf_rpow hX hind hid hpm hGi hG le_rfl hGp hw
    two_pos le_rfl
  simpa only [ENNReal.rpow_two] using h

end Convergence

end EmpiricalProcess
