/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KolmogorovSmirnovPower
import EmpiricalProcess.Statistics.LANTriangular

/-!
# Local asymptotic power: Example 3.11.13 and Problems 3.11.4–3.11.5

van der Vaart and Wellner (2023), §3.11, Example 3.11.13 (p. 555) and Problems and Complements
4–5 (p. 558).

## Main results

* `tendsto_measure_norm_gt_of_isDonsker_of_integral_ne` (**Example 3.11.13, consistency**):
  the generalized Kolmogorov–Smirnov test that rejects when `√n‖ℙₙ − P₀‖_𝓕 > c` is consistent
  against every fixed alternative `P` for which `𝓕` is `P`-Donsker and `‖P − P₀‖_𝓕 > 0`: the
  power `Pⁿ(√n‖ℙₙ − P₀‖_𝓕 > c)` tends to `1` for every `c`.
* `tendsto_measure_lt_of_weakConv_of_tendsto_crit`: the power `Qα(Tα > Ĉα)` of a test with
  data-dependent critical values `Ĉα → c` in probability converges to `L(c, ∞)` when
  `Tα ⇝ L` and `L{c} = 0`; `tendsto_measure_lt_of_contiguous` (**Problem 3.11.4, the reading
  formalized here**): under contiguous alternatives `Qα ◁ Pα`, critical values that converge in
  `Pα`-probability (such as bootstrap or permutation quantiles, §3.9) converge in
  `Qα`-probability, so the local power is `L(c, ∞)` with `L` the limit law of the statistic
  under the alternatives (from Theorem 3.11.12 and the continuous mapping theorem). The §3.9
  objects (the independence process, `Kₙ` and the bootstrap critical values) are treated in
  `EmpiricalProcess.Statistics.IndependenceLocalPower`; the convergence of the permutation
  critical values is the book's claim (p. 517) and is not formalized.
* `tendsto_measure_lt_cvmMeanStat_of_differentiableInQuadraticMean` (**Problem 3.11.5, the
  statistic `Bₙ`**): for i.i.d. observations from alternatives `Pₙ` on `[0, 1]` satisfying
  (3.11.10) at the uniform law with score `h`, the local power of the test rejecting when
  `Bₙ = ∫₀¹ √n(𝔽ₙ(t) − t) dt > c` converges to `N(μ_h, 1/12)(c, ∞)` with
  `μ_h = ∫₀¹ (1 − x) h(x) dx = ∫₀¹ ∫₀ᵗ h dx dt`.

## Readings of the open-ended problems

* Problem 3.11.4 asks to "use Theorem 3.11.12 to investigate the local asymptotic power of the
  bootstrap and permutation independence tests" of §3.9. Formalized: the reduction of the local
  power to the limit law of the statistic under the alternatives, given that the critical
  values converge in probability under the null (`tendsto_measure_lt_of_contiguous`). The
  limit of the independence process `√n(ℍₙ − ℙₙ × ℚₙ)` under alternatives `Hₙ` satisfying
  (3.11.10) at `H = P × Q` (a shift `H((f − Pf)(g − Qg)h)` of the null limit `Z_{P×Q}`) and the
  local power of the bootstrap test are in `EmpiricalProcess.Statistics.IndependenceLocalPower`.
  Not formalized: the convergence of the permutation critical values of §3.9.
* Problem 3.11.5 asks to "investigate the local asymptotic power" of the tests based on `Aₙ⁺`
  and `Bₙ`. Formalized for `Bₙ`, with the explicit limit `N(μ_h, 1/12)(c, ∞)`; the level-`α`
  test uses `c = z_α/√12`. For `Aₙ⁺ = ∫₀¹ (√n(𝔽ₙ − F₀))⁺ dt` the limit is the law of
  `∫₀¹ (𝔾(t) + Δ_h(t))⁺ dt` (`𝔾` a Brownian bridge, `Δ_h(t) = ∫₀ᵗ h`), which has no closed form;
  it is formalized in `EmpiricalProcess.Statistics.LocalPowerPositivePart`
  (`posPartStat_localPower_of_differentiableInQuadraticMean`: convergence of the power for every
  `c` outside a countable set, the atoms of the limit law), with the functional
  `z ↦ ∫₀¹ z(t)⁺ dt` defined through a lower integral so that it is Lipschitz on all of `ℓ^∞`.

Non-vacuity `example`s follow each main theorem.

## Deviations

* Example 3.11.13: `‖P − P₀‖_𝓕 > 0` is used as `Pf₀ ≠ P₀f₀` for some `f₀ ∈ 𝓕`; the statistic
  `√n(ℙₙ − P₀)` is placed in `ℓ^∞(𝓕)` under the pointwise boundedness
  `sup_f |f(x) − P₀f| < ∞` (`IsPointwiseCenteredBounded`). Probabilities of possibly
  non-measurable events are outer probabilities, as elsewhere in the library.
* Problem 3.11.5: the alternatives are assumed to be supported on `[0, 1]` (the problem's
  "distribution function `F` on `[0, 1]`").
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Example 3.11.13: consistency against fixed alternatives -/

section Consistency

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ P : Measure 𝒳} [IsProbabilityMeasure P₀]
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P₀] [IsProbabilityMeasure P] in
/-- The empirical process centered at `P₀` is the one centered at `P` plus the drift
`√n(Pf − P₀f)`. -/
theorem empProc_eq_add_sqrt_mul {n : ℕ} (f : 𝒳 → ℝ) (y : Fin n → 𝒳) :
    empProc P₀ f y = empProc P f y + Real.sqrt n * (∫ x, f x ∂P - ∫ x, f x ∂P₀) := by
  simp only [empProc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have hnn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have key : ∀ a : ℝ, (Real.sqrt n)⁻¹ * (n * a) = Real.sqrt n * a := fun a => by
    have e : (Real.sqrt n)⁻¹ * (n * a) = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) * a := by
      rw [← hnn]; ring
    rw [e, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [mul_sub, mul_sub, key, key]
  ring

omit [IsProbabilityMeasure P₀] in
/-- **Example 3.11.13, consistency** (p. 555): if `𝓕` is `P`-Donsker and `Pf₀ ≠ P₀f₀` for some
`f₀ ∈ 𝓕` (so `‖P − P₀‖_𝓕 > 0`), then for every `c` the power of the Kolmogorov–Smirnov test,
`Pⁿ(√n‖ℙₙ − P₀‖_𝓕 > c)` (an outer probability), tends to `1`. Proof:
`√n‖ℙₙ − P₀‖_𝓕 ≥ √n|Pf₀ − P₀f₀| − ‖√n(ℙₙ − P)‖_𝓕`, and `√n(ℙₙ − P)` converges weakly under `P`,
so it is bounded in probability. `P₀` need not be a probability measure. -/
theorem tendsto_measure_norm_gt_of_isDonsker_of_integral_ne {𝓕 : Set (𝒳 → ℝ)}
    (hB₀ : IsPointwiseCenteredBounded P₀ 𝓕) (hD : IsDonsker P 𝓕) {f₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕)
    (hne : ∫ x, f₀ x ∂P ≠ ∫ x, f₀ x ∂P₀) (c : ℝ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {y | c < ‖empProcLInfOf P₀ hB₀ y‖})
      atTop (𝓝 1) := by
  obtain ⟨hB, ν, hν, -, hconv⟩ := hD
  have hpi : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun _ y => empProcLInfOf P hB y) atTop ν :=
    (weakConv_canonLaw_seqTake_iff P (X := fun _ y => empProcLInfOf P hB y)).1 hconv
  set d := |∫ x, f₀ x ∂P - ∫ x, f₀ x ∂P₀| with hd
  have hd0 : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
  set μ : ∀ n : ℕ, Measure (Fin n → 𝒳) := fun n => Measure.pi fun _ : Fin n => P
  set S : ∀ n : ℕ, Set (Fin n → 𝒳) := fun n => {y | c < ‖empProcLInfOf P₀ hB₀ y‖}
  -- the complement is contained in `{‖√n(ℙₙ − P)‖ > k}` for large `n`
  have hsub : ∀ k : ℝ, ∀ᶠ n : ℕ in atTop, (S n)ᶜ ⊆ {y | k < ‖empProcLInfOf P hB y‖} := by
    intro k
    have ht : Tendsto (fun n : ℕ => Real.sqrt n * d) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hd0
    filter_upwards [ht.eventually_gt_atTop (k + c)] with n hn y hy
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_lt] at hy ⊢
    have h1 : |empProc P₀ f₀ y| ≤ ‖empProcLInfOf P₀ hB₀ y‖ := by
      have := lp.norm_apply_le_norm ENNReal.top_ne_zero (empProcLInfOf P₀ hB₀ y) ⟨f₀, hf₀⟩
      simpa using this
    have h2 : |empProc P f₀ y| ≤ ‖empProcLInfOf P hB y‖ := by
      have := lp.norm_apply_le_norm ENNReal.top_ne_zero (empProcLInfOf P hB y) ⟨f₀, hf₀⟩
      simpa using this
    rw [empProc_eq_add_sqrt_mul (P := P)] at h1
    have h3 : Real.sqrt n * d ≤ |empProc P f₀ y + Real.sqrt n * (∫ x, f₀ x ∂P - ∫ x, f₀ x ∂P₀)| +
        |empProc P f₀ y| := by
      have e : Real.sqrt n * d = |Real.sqrt n * (∫ x, f₀ x ∂P - ∫ x, f₀ x ∂P₀)| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have := abs_sub (empProc P f₀ y + Real.sqrt n * (∫ x, f₀ x ∂P - ∫ x, f₀ x ∂P₀))
        (empProc P f₀ y)
      rwa [add_sub_cancel_left, ← e] at this
    linarith
  -- the complement has probability tending to `0`
  have hcompl : Tendsto (fun n => μ n (S n)ᶜ) atTop (𝓝 0) := by
    have hk : ∀ k : ℕ, limsup (fun n => μ n (S n)ᶜ) atTop ≤ ν {z | (k : ℝ) ≤ ‖z‖} := by
      intro k
      refine le_trans (limsup_le_limsup ?_) (hpi.limsup_measure_norm_gt_le k)
      filter_upwards [hsub k] with n hn
      exact measure_mono hn
    have hν0 : Tendsto (fun k : ℕ => ν {z : LInf 𝓕 | (k : ℝ) ≤ ‖z‖}) atTop (𝓝 0) := by
      have hanti : Antitone fun k : ℕ => {z : LInf 𝓕 | (k : ℝ) ≤ ‖z‖} :=
        fun a b hab z hz => (by exact_mod_cast hab : (a : ℝ) ≤ b).trans hz
      have h := tendsto_measure_iInter_atTop (μ := ν) (fun k =>
        (measurableSet_le measurable_const measurable_norm).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
      have hempty : ⋂ k : ℕ, {z : LInf 𝓕 | (k : ℝ) ≤ ‖z‖} = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
        obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
        exact absurd (mem_iInter.1 hz k) (not_le.2 hk)
      rwa [hempty, measure_empty] at h
    have hls : limsup (fun n => μ n (S n)ᶜ) atTop ≤ 0 := ge_of_tendsto' hν0 hk
    exact tendsto_of_le_liminf_of_limsup_le (zero_le) hls
  have hlow : Tendsto (fun n => 1 - μ n (S n)ᶜ) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hcompl (Or.inl ENNReal.one_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    (fun n => prob_le_one)
  have h := measure_union_le (μ := μ n) (S n) (S n)ᶜ
  rw [union_compl_self, measure_univ] at h
  exact tsub_le_iff_right.2 h

/-- Non-vacuity of `tendsto_measure_norm_gt_of_isDonsker_of_integral_ne`: the singleton class
`{𝟙_{(−∞, 1/2]}}`, the null law `P₀` uniform on `[0, 1]` (`P₀f = 1/2`) and the alternative
`P = δ₀` (`Pf = 1`). -/
example (c : ℝ) : ∃ hB₀ : IsPointwiseCenteredBounded (volume.restrict (Icc (0 : ℝ) 1))
      ({(Iic (1 / 2 : ℝ)).indicator fun _ => (1 : ℝ)} : Set (ℝ → ℝ)),
    Tendsto (fun n => (Measure.pi fun _ : Fin n => Measure.dirac (0 : ℝ))
      {y | c < ‖empProcLInfOf (volume.restrict (Icc (0 : ℝ) 1)) hB₀ y‖}) atTop (𝓝 1) := by
  set f : ℝ → ℝ := (Iic (1 / 2 : ℝ)).indicator fun _ => (1 : ℝ) with hf
  have hfm : Measurable f := measurable_const.indicator measurableSet_Iic
  have hf1 : ∀ x, |f x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Iic (1 / 2 : ℝ)
    · simp only [f]; rw [indicator_of_mem hx]; norm_num
    · simp only [f]; rw [indicator_of_notMem hx]; norm_num
  have hB₀ : IsPointwiseCenteredBounded (volume.restrict (Icc (0 : ℝ) 1)) ({f} : Set (ℝ → ℝ)) :=
    fun x => (Set.finite_range _).bddAbove
  refine ⟨hB₀, tendsto_measure_norm_gt_of_isDonsker_of_integral_ne hB₀
    (isDonsker_singleton hfm (memLp_of_abs_le_one hfm hf1 2)) rfl ?_ c⟩
  have h0 : f 0 = 1 := by simp [f]
  have hset : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [integral_dirac, h0, hf, integral_indicator_const _ measurableSet_Iic,
    measureReal_restrict_apply measurableSet_Iic, hset, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

end Consistency

/-! ### Power with data-dependent critical values (Problem 3.11.4) -/

section CriticalValues

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- **Power with data-dependent critical values**: if `Tα ⇝ L` (a law on `ℝ`), `Ĉα → c` in
outer probability and `L{c} = 0`, then `P*(Ĉα < Tα) → L(c, ∞)`. -/
theorem tendsto_measure_lt_of_weakConv_of_tendsto_crit {T C : ∀ i, Ω i → ℝ} {L : Measure ℝ}
    [IsProbabilityMeasure L] {c : ℝ} (hT : WeakConv μ T l L)
    (hC : ∀ ε > 0, Tendsto (fun i => μ i {ω | ε < |C i ω - c|}) l (𝓝 0)) (hc : L {c} = 0) :
    Tendsto (fun i => μ i {ω | C i ω < T i ω}) l (𝓝 (L (Ioi c))) := by
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδ
  have hδ0 : ∀ k, 0 < δ k := fun k => by positivity
  -- lower bound
  have hlow : ∀ k, L (Ioi (c + δ k)) ≤ liminf (fun i => μ i {ω | C i ω < T i ω}) l := by
    intro k
    have h1 := hT.le_liminf_one_sub_measure_of_isOpen (isOpen_Ioi (a := c + δ k))
    refine h1.trans ((liminf_le_liminf (Eventually.of_forall fun i => ?_)).trans
      (ENNReal.liminf_add_of_right_tendsto_zero (hC (δ k) (hδ0 k))
        (fun i => μ i {ω | C i ω < T i ω})).le)
    show (1 : ℝ≥0∞) - μ i {ω | T i ω ∉ Ioi (c + δ k)} ≤
      μ i {ω | C i ω < T i ω} + μ i {ω | δ k < |C i ω - c|}
    refine tsub_le_iff_right.2 ?_
    calc (1 : ℝ≥0∞) = μ i univ := measure_univ.symm
      _ ≤ μ i {ω | T i ω ∉ Ioi (c + δ k)} + (μ i {ω | C i ω < T i ω} +
          μ i {ω | δ k < |C i ω - c|}) := by
        refine (measure_mono fun ω _ => ?_).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
        by_cases h1 : T i ω ∈ Ioi (c + δ k)
        · by_cases h2 : δ k < |C i ω - c|
          · exact Or.inr (Or.inr h2)
          · refine Or.inr (Or.inl ?_)
            have := (abs_le.1 (not_lt.1 h2)).2
            simp only [mem_Ioi] at h1
            show C i ω < T i ω
            linarith
        · exact Or.inl h1
      _ = _ := by ring
  -- upper bound
  have hup : ∀ k, limsup (fun i => μ i {ω | C i ω < T i ω}) l ≤ L (Ici (c - δ k)) := by
    intro k
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun i => ?_)) (le_trans
      (ENNReal.limsup_add_of_right_tendsto_zero (hC (δ k) (hδ0 k))
        (fun i => μ i {ω | T i ω ∈ Ici (c - δ k)})).le
      (hT.limsup_measure_le_of_isClosed (isClosed_Ici (a := c - δ k))))
    show μ i {ω | C i ω < T i ω} ≤
      μ i {ω | T i ω ∈ Ici (c - δ k)} + μ i {ω | δ k < |C i ω - c|}
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    change C i ω < T i ω at hω
    by_cases h2 : δ k < |C i ω - c|
    · exact Or.inr h2
    · refine Or.inl ?_
      have := (abs_le.1 (not_lt.1 h2)).1
      show c - δ k ≤ T i ω
      linarith
  -- pass to the limit in `k`
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hIoi : Tendsto (fun k => L (Ioi (c + δ k))) atTop (𝓝 (L (Ioi c))) := by
    have hmono : Monotone fun k => Ioi (c + δ k) := fun a b hab => Ioi_subset_Ioi (by
      simp only [hδ]
      gcongr)
    have hU : ⋃ k, Ioi (c + δ k) = Ioi c := by
      ext x
      simp only [mem_iUnion, mem_Ioi]
      constructor
      · rintro ⟨k, hk⟩; linarith [hδ0 k]
      · intro hx
        obtain ⟨k, hk⟩ := ((hδt.const_add c).eventually (gt_mem_nhds (by simpa using hx))).exists
        exact ⟨k, hk⟩
    rw [← hU]
    exact tendsto_measure_iUnion_atTop hmono
  have hIci : Tendsto (fun k => L (Ici (c - δ k))) atTop (𝓝 (L (Ioi c))) := by
    have hanti : Antitone fun k => Ici (c - δ k) := fun a b hab => Ici_subset_Ici.2 (by
      simp only [hδ]
      gcongr)
    have hI : ⋂ k, Ici (c - δ k) = Ici c := by
      ext x
      simp only [mem_iInter, mem_Ici]
      constructor
      · intro hx
        by_contra hlt
        obtain ⟨k, hk⟩ := ((hδt.const_sub c).eventually (lt_mem_nhds (by simpa using
          (not_le.1 hlt)))).exists
        linarith [hx k]
      · intro hx k; linarith [hδ0 k]
    have h := tendsto_measure_iInter_atTop (μ := L)
      (fun k => measurableSet_Ici.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have heq : L (Ici c) = L (Ioi c) := by
      refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
      rw [← Set.insert_Ioi, insert_eq]
      exact (measure_union_le _ _).trans (by rw [hc, zero_add])
    rwa [hI, heq] at h
  exact tendsto_of_le_liminf_of_limsup_le (le_of_tendsto' hIoi hlow) (ge_of_tendsto' hIci hup)

variable {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]

/-- **Problem 3.11.4, local power with data-dependent critical values** (p. 558, the reading
formalized here): let `Qα ◁ Pα` (local alternatives contiguous to the null laws `Pα`), let the
critical values `Ĉα` converge to `c` in outer `Pα`-probability (as the bootstrap critical values
of §3.9 do under the null; for the permutation critical values this is the book's claim, p. 517,
not formalized), and let the statistic satisfy `Tα ⇝ L` under `Qα`
(by Theorem 3.11.12 and the continuous mapping theorem, `L` is the law of a functional of the
shifted null limit). If `L{c} = 0`, the local power `Qα*(Ĉα < Tα)` converges to `L(c, ∞)`. -/
theorem tendsto_measure_lt_of_contiguous (hQP : Contiguous Q μ l) {T C : ∀ i, Ω i → ℝ}
    {L : Measure ℝ} [IsProbabilityMeasure L] {c : ℝ} (hT : WeakConv Q T l L)
    (hC : ∀ ε > 0, Tendsto (fun i => μ i {ω | ε < |C i ω - c|}) l (𝓝 0)) (hc : L {c} = 0) :
    Tendsto (fun i => Q i {ω | C i ω < T i ω}) l (𝓝 (L (Ioi c))) :=
  tendsto_measure_lt_of_weakConv_of_tendsto_crit hT
    (fun ε hε => hQP.tendsto_measure le_rfl _ (hC ε hε)) hc

/-- A constant net converges weakly to its own law. -/
theorem weakConv_const_id (L : Measure ℝ) [IsProbabilityMeasure L] :
    WeakConv (fun _ : ℕ => L) (fun _ x => x) atTop L := by
  intro f
  refine tendsto_const_nhds.congr fun n => ?_
  rw [outerExp_eq_integral (isBoundedMap_comp f _) f.continuous.measurable]

/-- Non-vacuity of `tendsto_measure_lt_of_weakConv_of_tendsto_crit` and
`tendsto_measure_lt_of_contiguous`: the constant net `N(0, 1)` with `T = id`, constant critical
values `Ĉ = 0` and `Qα = μα` (trivially contiguous); the limit is `N(0, 1)(0, ∞)`. -/
example : Tendsto (fun _ : ℕ => gaussianReal 0 1 {x : ℝ | (0 : ℝ) < x}) atTop
    (𝓝 (gaussianReal 0 1 (Ioi 0))) :=
  tendsto_measure_lt_of_contiguous (μ := fun _ : ℕ => gaussianReal 0 1)
    (Q := fun _ => gaussianReal 0 1) (C := fun _ _ => 0) (fun _ _ _ _ h => h)
    (weakConv_const_id _) (fun ε hε => by simp [not_lt.2 hε.le])
    (by have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
        exact measure_singleton 0)

end CriticalValues

/-! ### Problem 3.11.5: the statistic `Bₙ` -/

section MeanStatistic

/-- The empirical distribution function `𝔽ₙ(t) = n⁻¹ #{i : yᵢ ≤ t}`. -/
noncomputable def empDistFun {n : ℕ} (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (Iic t).indicator (fun _ => (1 : ℝ)) (y i)

/-- The statistic `Bₙ = ∫₀¹ √n(𝔽ₙ(t) − t) dt` of Problem 3.11.5. -/
noncomputable def cvmMeanStat {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, Real.sqrt n * (empDistFun y t - t)

theorem integral_Icc_indicator_Iic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in Icc (0 : ℝ) 1, (Iic t).indicator (fun _ => (1 : ℝ)) x = 1 - x := by
  have : (fun t => (Iic t).indicator (fun _ => (1 : ℝ)) x) = (Ici x).indicator (fun _ => 1) := by
    funext t
    by_cases h : x ≤ t
    · rw [indicator_of_mem (show x ∈ Iic t from h), indicator_of_mem (show t ∈ Ici x from h)]
    · rw [indicator_of_notMem (show x ∉ Iic t from h), indicator_of_notMem (show t ∉ Ici x from h)]
  have hset : Ici x ∩ Icc (0 : ℝ) 1 = Icc x 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hx.1.trans h1, h2⟩
  rw [this, integral_indicator_const _ measurableSet_Ici, measureReal_restrict_apply
    measurableSet_Ici, hset, Real.volume_real_Icc_of_le hx.2, smul_eq_mul, mul_one]

/-- `∫₀¹ (1 − x) dx = 1/2`. -/
theorem integral_one_sub_unitInterval :
    ∫ x, (1 - x) ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id, intervalIntegral.integral_const]
  norm_num

/-- `∫₀¹ x dx = 1/2`. -/
theorem integral_id_unitInterval : ∫ x, x ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- `∫₀¹ (1 − x)² dx = 1/3`. -/
theorem integral_one_sub_sq_unitInterval :
    ∫ x, (1 - x) ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1 / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2), integral_pow]
  norm_num

/-- For observations in `[0, 1]`, `Bₙ = n^{-1/2} ∑ᵢ ((1 − yᵢ) − 1/2)`, the empirical process at
`x ↦ 1 − x` under the uniform law. -/
theorem cvmMeanStat_eq_empProc {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    cvmMeanStat y = empProc (volume.restrict (Icc (0 : ℝ) 1)) (fun x => 1 - x) y := by
  have hrw : ∀ i : Fin n, (fun t => (Iic t).indicator (fun _ => (1 : ℝ)) (y i)) =
      (Ici (y i)).indicator (fun _ => 1) := fun i => by
    funext t
    by_cases h : y i ≤ t
    · rw [indicator_of_mem (show y i ∈ Iic t from h),
        indicator_of_mem (show t ∈ Ici (y i) from h)]
    · rw [indicator_of_notMem (show y i ∉ Iic t from h),
        indicator_of_notMem (show t ∉ Ici (y i) from h)]
  have hint : ∀ i : Fin n, Integrable (fun t => (Iic t).indicator (fun _ => (1 : ℝ)) (y i))
      (volume.restrict (Icc (0 : ℝ) 1)) := fun i => by
    rw [hrw i]; exact (integrable_const 1).indicator measurableSet_Ici
  have hsum : Integrable (fun t => ∑ i, (Iic t).indicator (fun _ => (1 : ℝ)) (y i))
      (volume.restrict (Icc (0 : ℝ) 1)) := integrable_finsetSum _ fun i _ => hint i
  have hid : Integrable (fun t : ℝ => t) (volume.restrict (Icc (0 : ℝ) 1)) :=
    continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1)
  have hsub := integral_sub (hsum.const_mul ((n : ℝ)⁻¹)) hid
  simp only [cvmMeanStat, empDistFun, empProc]
  rw [integral_const_mul, hsub, integral_const_mul,
    integral_finsetSum _ fun i _ => hint i, integral_id_unitInterval,
    integral_one_sub_unitInterval,
    Finset.sum_congr rfl fun i _ => integral_Icc_indicator_Iic (hy i),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hnn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (n : ℝ)⁻¹ = (Real.sqrt n * Real.sqrt n)⁻¹ := by rw [← hnn]
  have key : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have key2 : (Real.sqrt n)⁻¹ * n = Real.sqrt n := by
    rw [← key, mul_assoc, inv_mul_cancel₀ hn0, mul_one]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  linear_combination ((n : ℝ) - ∑ i, y i) * key + (1 / 2) * key2

/-- `Var(1 − X) = 1/12` for `X` uniform on `[0, 1]`. -/
theorem variance_one_sub_unitInterval :
    Var[fun x : ℝ => 1 - x; volume.restrict (Icc (0 : ℝ) 1)] = 1 / 12 := by
  have hb : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖1 - x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have h2 : MemLp (fun x : ℝ => 1 - x) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (measurable_const.sub measurable_id).aestronglyMeasurable 1 hb
  rw [variance_eq_sub h2]
  simp only [Pi.pow_apply]
  rw [integral_one_sub_sq_unitInterval, integral_one_sub_unitInterval]
  norm_num

/-- **Problem 3.11.5, the statistic `Bₙ`** (p. 558): let `X₁, …, Xₙ` be i.i.d. from
alternatives `Pₙ` on `[0, 1]` (`Pₙ([0, 1]ᶜ) = 0`) satisfying (3.11.10) at the uniform law `F₀`
with a measurable score `h`. Then for every `c` the local power of the test rejecting when
`Bₙ = ∫₀¹ √n(𝔽ₙ(t) − t) dt > c` converges to `N(μ_h, 1/12)(c, ∞)`, with
`μ_h = ∫₀¹ (1 − x) h(x) dx` (`= ∫₀¹ ∫₀ᵗ h(x) dx dt`, the integrated shift of Theorem 3.11.12).
Under the null hypothesis (`h = 0`) the limit is `N(0, 1/12)`, so the level-`α` test takes
`c = z_α/√12` and has local power `1 − Φ(z_α − √12 μ_h)`. Proof: `Bₙ` is the empirical process
at `x ↦ 1 − x` (`cvmMeanStat_eq_empProc`), whose limit under the alternatives is the shifted
Gaussian law given by Theorem 3.11.12 for the class `{x ↦ 1 − x}`. -/
theorem tendsto_measure_lt_cvmMeanStat_of_differentiableInQuadraticMean {Pn : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (Pn n)] {h : ℝ → ℝ} (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean (volume.restrict (Icc (0 : ℝ) 1)) Pn h)
    (hsupp : ∀ n, Pn n (Icc (0 : ℝ) 1)ᶜ = 0) (c : ℝ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => Pn n) {y | c < cvmMeanStat y}) atTop
      (𝓝 (gaussianReal (∫ x, (1 - x) * h x ∂(volume.restrict (Icc (0 : ℝ) 1))) (1 / 12)
        (Ioi c))) := by
  set P := volume.restrict (Icc (0 : ℝ) 1) with hPdef
  have : IsProbabilityMeasure P := ⟨by simp [hPdef]⟩
  set g : ℝ → ℝ := fun x => 1 - x with hgdef
  have hgm : Measurable g := measurable_const.sub measurable_id
  have hb : ∀ᵐ x ∂P, ‖g x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hg2 : MemLp g 2 P := MemLp.of_bound hgm.aestronglyMeasurable 1 hb
  have hFm : ∀ f ∈ ({g} : Set (ℝ → ℝ)), Measurable f := fun f hf => by
    rw [mem_singleton_iff.1 hf]; exact hgm
  have hF2 : ∀ f ∈ ({g} : Set (ℝ → ℝ)), MemLp f 2 P := fun f hf => by
    rw [mem_singleton_iff.1 hf]; exact hg2
  obtain ⟨hB, ν, hν, htight, hnull, cv, hcv, -, halt⟩ :=
    weakConv_empProc_of_differentiableInQuadraticMean hhm hdqm (isDonsker_singleton hgm hg2)
      hFm hF2 (M := |∫ x, g x ∂P|) (fun f hf => by rw [mem_singleton_iff.1 hf])
  have hh2 := memLp_two_of_differentiableInQuadraticMean hhm hdqm
  have hh0 := integral_eq_zero_of_differentiableInQuadraticMean hhm hdqm
  obtain ⟨-, -, hcoord⟩ :=
    map_add_absolutelyContinuous_of_weakConv_empProc hhm hh2 hh0 hB hFm hF2 htight hnull hcv
  set g₀ : ({g} : Set (ℝ → ℝ)) := ⟨g, rfl⟩
  have hT := halt.map (continuous_apply_linf g₀)
  have hlaw : (ν.map (· + cv)).map (fun z : LInf ({g} : Set (ℝ → ℝ)) => z g₀) =
      gaussianReal (∫ x, (1 - x) * h x ∂P) (1 / 12) := by
    have hadd : Continuous fun x : LInf ({g} : Set (ℝ → ℝ)) => x + cv :=
      continuous_id.add continuous_const
    rw [Measure.map_map (continuous_apply_linf g₀).measurable hadd.measurable]
    have hcomp : (fun z : LInf ({g} : Set (ℝ → ℝ)) => z g₀) ∘ (· + cv) =
        (· + cv g₀) ∘ (fun z : LInf ({g} : Set (ℝ → ℝ)) => z g₀) := by
      funext z; rfl
    rw [hcomp, ← Measure.map_map (measurable_add_const _) (continuous_apply_linf g₀).measurable,
      hcoord g₀, gaussianReal_map_add_const, zero_add, hcv g₀]
    congr 1
    show (Var[g; P]).toNNReal = 1 / 12
    rw [hgdef, hPdef, variance_one_sub_unitInterval]
    rw [show ((1 : ℝ) / 12) = ((1 / 12 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]
  rw [hlaw] at hT
  have hc : gaussianReal (∫ x, (1 - x) * h x ∂P) (1 / 12) {c} = 0 := by
    have : NullSingletonClass (gaussianReal (∫ x, (1 - x) * h x ∂P) (1 / 12)) :=
      nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton c
  have hlim := tendsto_measure_lt_of_weakConv_of_tendsto_crit (C := fun _ _ => c) hT
    (fun ε hε => by simp [not_lt.2 hε.le]) hc
  refine hlim.congr fun n => measure_congr ?_
  have hall : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => Pn n), ∀ i, y i ∈ Icc (0 : ℝ) 1 := by
    have h0 := measure_pi_exists_mem_le_sum (P := fun _ : Fin n => Pn n)
      (A := fun _ => (Icc (0 : ℝ) 1)ᶜ) (fun _ => measurableSet_Icc.compl)
    simp only [hsupp, Finset.sum_const_zero, nonpos_iff_eq_zero] at h0
    rw [ae_iff]
    simpa using h0
  filter_upwards [hall] with y hy
  show c < empProcLInfOf P hB y g₀ ↔ c < cvmMeanStat y
  rw [cvmMeanStat_eq_empProc hy, empProcLInfOf_apply]

/-- Non-vacuity of `tendsto_measure_lt_cvmMeanStat_of_differentiableInQuadraticMean`: the
alternatives `dPₙ = (1 + g/√n) dx` on `[0, 1]` with `g = 2·𝟙_{(−∞, 1/2]} − 1` (so `Pg = 0`,
`|g| ≤ 1`) satisfy its hypotheses. -/
example (c : ℝ) : Tendsto (fun n => (Measure.pi fun _ : Fin n =>
      linPath (volume.restrict (Icc (0 : ℝ) 1))
        (fun x => 2 * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x - 1) n)
      {y | c < cvmMeanStat y}) atTop
    (𝓝 (gaussianReal (∫ x, (1 - x) * (2 * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x - 1)
      ∂(volume.restrict (Icc (0 : ℝ) 1))) (1 / 12) (Ioi c))) := by
  set P := volume.restrict (Icc (0 : ℝ) 1) with hPdef
  have : IsProbabilityMeasure P := ⟨by simp [hPdef]⟩
  set g : ℝ → ℝ := fun x => 2 * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x - 1
  have hgm : Measurable g :=
    (measurable_const.mul (measurable_const.indicator measurableSet_Iic)).sub measurable_const
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Iic (1 / 2 : ℝ)
    · simp only [g]; rw [indicator_of_mem hx]; norm_num
    · simp only [g]; rw [indicator_of_notMem hx]; norm_num
  have hg0 : ∫ x, g x ∂P = 0 := by
    have hI : P (Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      have hset : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) := by
        ext t
        simp only [mem_inter_iff, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [hPdef, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc]
      norm_num
    simp only [g]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic |>.const_mul 2)
      (integrable_const 1), integral_const_mul, integral_indicator_const _ measurableSet_Iic,
      measureReal_def, hI, ENNReal.toReal_ofReal (by norm_num), integral_const]
    simp
  have := isProbabilityMeasure_linPath hgm hg1 hg0
  refine tendsto_measure_lt_cvmMeanStat_of_differentiableInQuadraticMean hgm
    (differentiableInQuadraticMean_linPath hgm hg1) (fun n => ?_) c
  exact withDensity_absolutelyContinuous _ _ (by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty])

end MeanStatistic

end EmpiricalProcess
