/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyDiscrete

/-!
# Uniform entropy over all discrete measures: the book's `J`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14.1
(p. 330): the uniform entropy integral
`J(δ, 𝓕 | F, L₂) = sup_Q ∫₀^δ √(1 + log N(ε‖F‖_{Q,2}, 𝓕, L₂(Q))) dε`
takes its supremum over **all discrete** probability measures `Q` with `‖F‖_{Q,2} > 0`, whereas
the uniform entropy condition (2.5.1) (p. 192) takes it over finitely discrete ones, and the
library's `uniformEntropyIntegral` over empirical measures. This file shows that **all three
coincide**, at the level of the integrand of (2.5.1) in every `L_r` (`0 < r < ∞`) and of the
integral `J` with the supremum outside the integral. With
`EmpiricalProcess.Donsker.UniformEntropyDiscrete`, every result of the library stated with
`uniformEntropyIntegral` (in §2.13 and §2.14) therefore holds with the book's `J`.

## Main definitions

* `IsCountablyDiscrete Q`: `Q = ∑_{j ∈ ℕ} wⱼ δ_{xⱼ}` with weights `wⱼ ∈ [0, ∞)` (a discrete
  measure; finitely supported measures are included, with `wⱼ = 0` eventually).
* `countablyDiscreteUniformEntropyIntegrand r 𝓕 F ε`: the integrand of (2.5.1) in `L_r` with
  the supremum over all discrete probability measures with `‖F‖_{Q,r} ≠ 0`.
* `countablyDiscreteUniformEntropyIntegral 𝓕 F δ`: the book's `J(δ, 𝓕 | F, L₂)` (p. 330), in the
  library's packing / `ψ₂⁻¹` form.

## Main results

* `tendsto_eLpNorm_truncation`: for a discrete `Q = ∑ⱼ wⱼ δ_{xⱼ}` and its truncations
  `Q_N = ∑_{j<N} wⱼ δ_{xⱼ}`, `‖g‖_{Q_N,r} → ‖g‖_{Q,r}` for **every** function `g` (no
  measurability; `0 < r < ∞`).
* `eventually_pairwise_truncation`: a finite set separated at radius `ρ` in `L_r(Q)` is separated
  at every radius `ρ_N ≤ ρ` in `L_r(Q_N)` for all large `N`.
* `countablyDiscreteUniformEntropyIntegrand_eq`: the integrand of (2.5.1) over all discrete
  probability measures equals `lpUniformEntropyIntegrand` (empirical measures), hence also
  `finitelyDiscreteUniformEntropyIntegrand`.
* `countablyDiscreteUniformEntropyIntegral_eq`: **the book's `J` equals the library's
  `uniformEntropyIntegral`**, for a measurable envelope and every `δ`.
* `countablyDiscreteUniformEntropyIntegral_eq_finitelyDiscrete`: the same with the supremum over
  finitely discrete probability measures.

## Conventions and remarks

* Packing numbers `D` and `ψ₂⁻¹(m) = √log(1 + m)` replace covering numbers `N` and
  `√(1 + log N)`, as in `uniformEntropyIntegral`.
* The radius is `ε ‖F‖_{Q,r}` in `[0, ∞]`. When `‖F‖_{Q,2} = ∞` (possible for a discrete `Q`),
  the radius is `∞` for `ε > 0` and the packing number is at most `1`, matching the book's
  `N(∞, 𝓕, L₂(Q)) = 1`. (The library's `uniformEntropyIntegral` uses `ε ‖F‖.toReal`, which agrees
  with this for empirical measures and measurable `F`.)
* Proof: a discrete `Q` is the increasing limit of its finite truncations `Q_N ≤ Q`. A finite
  separated set survives the passage to `Q_N` for large `N` (`‖F‖_{Q_N} ≤ ‖F‖_Q` and
  `‖f − g‖_{Q_N} ↑ ‖f − g‖_Q`); for the integral `J` (supremum outside the integral) the
  pointwise bound `D_Q(u) ≤ liminf_N D_{Q_N}(u)` is integrated with Fatou's lemma, and each
  `Q_N` is handled by `measureEntropyIntegral_le_uniformEntropyIntegral`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Discrete measures and their truncations -/

/-- A measure is **discrete** if it is a countable nonnegative combination of Dirac masses,
`Q = ∑_{j ∈ ℕ} wⱼ δ_{xⱼ}` with `wⱼ ∈ [0, ∞)` (p. 330: the book's `Q` are, in addition,
probability measures). -/
def IsCountablyDiscrete (Q : Measure 𝒳) : Prop :=
  ∃ (x : ℕ → 𝒳) (w : ℕ → ℝ≥0), Q = Measure.sum fun j => (w j : ℝ≥0∞) • Measure.dirac (x j)

/-- The truncation `Q_N = ∑_{j<N} wⱼ δ_{xⱼ}` of a discrete measure. -/
noncomputable def discreteTruncation (x : ℕ → 𝒳) (w : ℕ → ℝ≥0) (N : ℕ) : Measure 𝒳 :=
  ∑ j ∈ Finset.range N, (w j : ℝ≥0∞) • Measure.dirac (x j)

theorem isFinitelyDiscrete_discreteTruncation (x : ℕ → 𝒳) (w : ℕ → ℝ≥0) (N : ℕ) :
    IsFinitelyDiscrete (discreteTruncation x w N) :=
  ⟨N, fun j => x j, fun j => w j, by
    rw [discreteTruncation, Finset.sum_range (fun j => (w j : ℝ≥0∞) • Measure.dirac (x j))]⟩

theorem discreteTruncation_le (x : ℕ → 𝒳) (w : ℕ → ℝ≥0) (N : ℕ) :
    discreteTruncation x w N ≤ Measure.sum fun j => (w j : ℝ≥0∞) • Measure.dirac (x j) := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.sum_apply _ hs, discreteTruncation, Measure.coe_finsetSum, Finset.sum_apply]
  exact ENNReal.sum_le_tsum _

theorem le_discreteTruncation (x : ℕ → 𝒳) (w : ℕ → ℝ≥0) {j N : ℕ} (hj : j < N) :
    (w j : ℝ≥0∞) • Measure.dirac (x j) ≤ discreteTruncation x w N := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [discreteTruncation, Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.single_le_sum (f := fun i => ((w i : ℝ≥0∞) • Measure.dirac (x i)) s)
    (fun _ _ => zero_le) (Finset.mem_range.2 hj)

/-- **`L_r` norms along the truncations of a discrete measure.** For every function `g` (no
measurability is needed) and `0 < r < ∞`, `‖g‖_{Q_N,r} → ‖g‖_{Q,r}` as `N → ∞`. -/
theorem tendsto_eLpNorm_truncation (x : ℕ → 𝒳) (w : ℕ → ℝ≥0) {r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hr : r ≠ ⊤) (g : 𝒳 → ℝ) :
    Tendsto (fun N => eLpNorm g r (discreteTruncation x w N)) atTop
      (𝓝 (eLpNorm g r (Measure.sum fun j => (w j : ℝ≥0∞) • Measure.dirac (x j)))) := by
  set μ : ℕ → Measure 𝒳 := fun j => (w j : ℝ≥0∞) • Measure.dirac (x j) with hμ
  by_cases hg : AEStronglyMeasurable g (Measure.sum μ)
  · have hgN : ∀ N, AEStronglyMeasurable g (discreteTruncation x w N) := fun N =>
      hg.mono_measure (discreteTruncation_le x w N)
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr (hgN _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr hg, discreteTruncation,
      lintegral_finsetSum_measure, lintegral_sum_measure]
    have hc : Continuous fun t : ℝ≥0∞ => t ^ (1 / r.toReal) :=
      ENNReal.continuous_rpow_const
    exact (hc.tendsto _).comp (ENNReal.tendsto_nat_tsum _)
  · obtain ⟨j, hj⟩ : ∃ j, ¬ AEStronglyMeasurable g (μ j) := by
      by_contra h
      push Not at h
      exact hg (aestronglyMeasurable_sum_measure_iff.2 h)
    rw [eLpNorm_of_not_aestronglyMeasurable hg]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with N hN
    rw [eLpNorm_of_not_aestronglyMeasurable fun h => hj (h.mono_measure
      (le_discreteTruncation x w hN))]

/-- **Finite separated sets pass to the truncations.** If the finite set `T` is separated at
radius `ρ` in `L_r(Q)`, `Q` discrete, and `ρ_N ≤ ρ` for all `N`, then for all large `N` the set
`T` is separated at radius `ρ_N` in `L_r(Q_N)`. -/
theorem eventually_pairwise_truncation (x : ℕ → 𝒳) (w : ℕ → ℝ≥0) {r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hr : r ≠ ⊤) {T : Set (𝒳 → ℝ)} (hT : T.Finite) {ρ : ℝ≥0∞} {ρN : ℕ → ℝ≥0∞}
    (hρ : ∀ N, ρN N ≤ ρ)
    (hsep : T.Pairwise fun f g =>
      ρ < eLpNorm (f - g) r (Measure.sum fun j => (w j : ℝ≥0∞) • Measure.dirac (x j))) :
    ∀ᶠ N in atTop, T.Pairwise fun f g => ρN N < eLpNorm (f - g) r (discreteTruncation x w N) := by
  have hev : ∀ᶠ N in atTop, ∀ f ∈ T, ∀ g ∈ T, f ≠ g →
      ρN N < eLpNorm (f - g) r (discreteTruncation x w N) := by
    refine (eventually_all_finite hT).2 fun f hf => (eventually_all_finite hT).2 fun g hg => ?_
    by_cases hfg : f = g
    · exact Eventually.of_forall fun _ h => absurd hfg h
    · exact ((tendsto_eLpNorm_truncation x w hr0 hr (f - g)).eventually
        (lt_mem_nhds (hsep hf hg hfg))).mono fun N hN _ => (hρ N).trans_lt hN
  exact hev.mono fun N hN f hf g hg hfg => hN f hf g hg hfg

/-- A bound on `ψ₂⁻¹` of the sizes of all finite separated subsets bounds `ψ₂⁻¹` of the packing
number. -/
theorem youngInv_lpPackingNumber_le_of_forall_finite {r : ℝ≥0∞} {Q : Measure 𝒳} {ρ : ℝ≥0∞}
    {𝓕 : Set (𝒳 → ℝ)} {b : ℝ≥0∞}
    (h : ∀ T ⊆ 𝓕, T.Finite → T.Pairwise (fun f g => ρ < eLpNorm (f - g) r Q) →
      youngInv (psiExp 2) (T.encard : ℝ≥0∞) ≤ b) :
    youngInv (psiExp 2) (lpPackingNumber r Q ρ 𝓕) ≤ b := by
  set D := lpPackingNumber r Q ρ 𝓕 with hD
  by_cases hDtop : D = ⊤
  · rw [hDtop, ENat.toENNReal_top, youngInv_top, ← iSup_youngInv_psiExp_two_natCast]
    refine iSup_le fun M => ?_
    have hM : (M : ℕ∞) < D := by rw [hDtop]; exact ENat.natCast_lt_top M
    obtain ⟨S, hS, hsep, hSM⟩ : ∃ S ⊆ 𝓕, S.Pairwise
        (fun f g => ρ < eLpNorm (f - g) r Q) ∧ (M : ℕ∞) < S.encard := by
      rw [hD, lpPackingNumber] at hM
      simp only [lt_iSup_iff] at hM
      obtain ⟨S, hS, hsep, h⟩ := hM
      exact ⟨S, hS, hsep, h⟩
    obtain ⟨T, hTS, hTc⟩ := exists_subset_encard_eq hSM.le
    have hTfin : T.Finite := by
      rw [← Set.encard_ne_top_iff, hTc]; exact ENat.natCast_ne_top M
    have := h T (hTS.trans hS) hTfin (hsep.mono hTS)
    rwa [hTc, ENat.toENNReal_coe] at this
  · obtain ⟨S, hS, hsep, hcard⟩ := exists_separated_encard_eq_lpPackingNumber hDtop
    have hSfin : S.Finite := Set.encard_ne_top_iff.1 (hcard ▸ hDtop)
    rw [hD, ← hcard]
    exact h S hS hSfin hsep

/-- A discrete measure with `‖F‖_{Q,r} ≠ 0` has truncations with `‖F‖_{Q_N,r} ≠ 0` for all large
`N`. -/
theorem eventually_eLpNorm_truncation_ne_zero (x : ℕ → 𝒳) (w : ℕ → ℝ≥0) {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hr : r ≠ ⊤) {F : 𝒳 → ℝ}
    (hF : eLpNorm F r (Measure.sum fun j => (w j : ℝ≥0∞) • Measure.dirac (x j)) ≠ 0) :
    ∀ᶠ N in atTop, eLpNorm F r (discreteTruncation x w N) ≠ 0 :=
  (tendsto_eLpNorm_truncation x w hr0 hr F).eventually_ne hF

/-! ### Empirical measures are discrete -/

/-- Finitely discrete measures on a nonempty space are discrete. -/
theorem IsFinitelyDiscrete.isCountablyDiscrete [Nonempty 𝒳] {Q : Measure 𝒳}
    (hQ : IsFinitelyDiscrete Q) : IsCountablyDiscrete Q := by
  classical
  obtain ⟨m, x, w, rfl⟩ := hQ
  refine ⟨fun j => if h : j < m then x ⟨j, h⟩ else Classical.arbitrary 𝒳,
    fun j => if h : j < m then w ⟨j, h⟩ else 0, ?_⟩
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.coe_finsetSum, Finset.sum_apply,
    tsum_eq_sum (s := Finset.range m) fun j hj => by
      rw [Finset.mem_range] at hj
      simp [hj]]
  rw [Finset.sum_range (fun j => ((((if h : j < m then w ⟨j, h⟩ else 0 : ℝ≥0)) : ℝ≥0∞) •
    Measure.dirac (if h : j < m then x ⟨j, h⟩ else Classical.arbitrary 𝒳)) s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

/-- Empirical measures of nonempty samples are discrete. -/
theorem isCountablyDiscrete_empiricalMeasure {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) :
    IsCountablyDiscrete (empiricalMeasure y) :=
  have : Nonempty 𝒳 := ⟨y ⟨0, hn⟩⟩
  (isFinitelyDiscrete_empiricalMeasure y).isCountablyDiscrete

/-! ### The integrand of (2.5.1) over discrete measures -/

/-- The integrand of the uniform entropy condition (2.5.1) in `L_r`, with the supremum over all
discrete probability measures `Q` with `‖F‖_{Q,r} ≠ 0` (the family of p. 330), in packing /
`ψ₂⁻¹` form. -/
noncomputable def countablyDiscreteUniformEntropyIntegrand (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ))
    (F : 𝒳 → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Measure 𝒳) (_ : IsCountablyDiscrete Q) (_ : IsProbabilityMeasure Q)
    (_ : eLpNorm F r Q ≠ 0),
    youngInv (psiExp 2) (lpPackingNumber r Q (ENNReal.ofReal ε * eLpNorm F r Q) 𝓕)

/-- At a discrete measure `Q` (not necessarily a probability measure) with `‖F‖_{Q,r} ≠ 0`,
`ψ₂⁻¹(D(ε ‖F‖_{Q,r}, 𝓕, L_r(Q))) ≤ lpUniformEntropyIntegrand r 𝓕 F ε` (`0 < r < ∞`). -/
theorem youngInv_lpPackingNumber_le_lpUniformEntropyIntegrand_of_isCountablyDiscrete
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) {Q : Measure 𝒳} (hQ : IsCountablyDiscrete Q)
    {F : 𝒳 → ℝ} (hF : eLpNorm F r Q ≠ 0) (𝓕 : Set (𝒳 → ℝ)) (ε : ℝ) :
    youngInv (psiExp 2) (lpPackingNumber r Q (ENNReal.ofReal ε * eLpNorm F r Q) 𝓕) ≤
      lpUniformEntropyIntegrand r 𝓕 F ε := by
  obtain ⟨x, w, rfl⟩ := hQ
  refine youngInv_lpPackingNumber_le_of_forall_finite fun T hT hTfin hsep => ?_
  have hρ : ∀ N, ENNReal.ofReal ε * eLpNorm F r (discreteTruncation x w N) ≤
      ENNReal.ofReal ε * eLpNorm F r
        (Measure.sum fun j => (w j : ℝ≥0∞) • Measure.dirac (x j)) := fun N => by
    gcongr
    exact discreteTruncation_le x w N
  obtain ⟨N, hN0, hNsep⟩ := ((eventually_eLpNorm_truncation_ne_zero x w hr0 hr hF).and
    (eventually_pairwise_truncation x w hr0 hr hTfin hρ hsep)).exists
  refine le_trans ?_ (youngInv_lpPackingNumber_le_lpUniformEntropyIntegrand
    (isFinitelyDiscrete_discreteTruncation x w N) hN0 𝓕 ε)
  exact youngInv_mono _ (ENat.toENNReal_le.2 (le_iSup₂_of_le T hT (le_iSup_of_le hNsep le_rfl)))

/-- **The integrand of (2.5.1) over all discrete probability measures is the library's**: for
`0 < r < ∞`, every class, envelope and `ε`,
`countablyDiscreteUniformEntropyIntegrand r 𝓕 F ε = lpUniformEntropyIntegrand r 𝓕 F ε`; by
`finitelyDiscreteUniformEntropyIntegrand_eq` it is also the supremum over finitely discrete
probability measures. -/
theorem countablyDiscreteUniformEntropyIntegrand_eq {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤)
    (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (ε : ℝ) :
    countablyDiscreteUniformEntropyIntegrand r 𝓕 F ε = lpUniformEntropyIntegrand r 𝓕 F ε := by
  refine le_antisymm (iSup_le fun Q => iSup_le fun hQ => iSup_le fun _ => iSup_le fun hF =>
    youngInv_lpPackingNumber_le_lpUniformEntropyIntegrand_of_isCountablyDiscrete hr0 hr hQ hF
      𝓕 ε) ?_
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have hn := pos_of_eLpNorm_empiricalMeasure_ne_zero hy
  have := isProbabilityMeasure_empiricalMeasure y hn
  exact le_iSup_of_le (empiricalMeasure y) (le_iSup_of_le
    (isCountablyDiscrete_empiricalMeasure hn y) (le_iSup_of_le this (le_iSup_of_le hy le_rfl)))

/-- The integrand of (2.5.1) over discrete probability measures equals the one over finitely
discrete probability measures (`0 < r < ∞`). -/
theorem countablyDiscreteUniformEntropyIntegrand_eq_finitelyDiscrete {r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hr : r ≠ ⊤) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (ε : ℝ) :
    countablyDiscreteUniformEntropyIntegrand r 𝓕 F ε =
      finitelyDiscreteUniformEntropyIntegrand r 𝓕 F ε := by
  rw [countablyDiscreteUniformEntropyIntegrand_eq hr0 hr,
    finitelyDiscreteUniformEntropyIntegrand_eq]

/-! ### The book's uniform entropy integral `J` -/

/-- **The uniform entropy integral `J(δ, 𝓕 | F, L₂)` of p. 330**, with the supremum over all
discrete probability measures `Q` with `‖F‖_{Q,2} ≠ 0`, outside the integral, in the library's
packing / `ψ₂⁻¹` form: `sup_Q ∫₀^δ ψ₂⁻¹(D(u ‖F‖_{Q,2}, 𝓕, L₂(Q))) du`. -/
noncomputable def countablyDiscreteUniformEntropyIntegral (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ)
    (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Measure 𝒳) (_ : IsCountablyDiscrete Q) (_ : IsProbabilityMeasure Q)
    (_ : eLpNorm F 2 Q ≠ 0),
    ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2)
      (lpPackingNumber 2 Q (ENNReal.ofReal u * eLpNorm F 2 Q) 𝓕)

/-- The entropy integral at a discrete measure `Q` (not necessarily a probability measure) with
`‖F‖_{Q,2} ≠ 0` is at most the library's `J(δ, 𝓕 | F)`, for a measurable envelope. Fatou's lemma
along the truncations `Q_N`. -/
theorem lintegral_youngInv_lpPackingNumber_le_uniformEntropyIntegral {Q : Measure 𝒳}
    (hQ : IsCountablyDiscrete Q) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : eLpNorm F 2 Q ≠ 0)
    (𝓕 : Set (𝒳 → ℝ)) (δ : ℝ) :
    ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2)
        (lpPackingNumber 2 Q (ENNReal.ofReal u * eLpNorm F 2 Q) 𝓕) ≤
      uniformEntropyIntegral 𝓕 F δ := by
  obtain ⟨x, w, rfl⟩ := hQ
  set Q := Measure.sum fun j => (w j : ℝ≥0∞) • Measure.dirac (x j)
  set QN := discreteTruncation x w
  set g : ℕ → ℝ → ℝ≥0∞ := fun N u => youngInv (psiExp 2)
    (lpPackingNumber 2 (QN N) (ENNReal.ofReal u * eLpNorm F 2 (QN N)) 𝓕) with hg
  have hr0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have hr : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  -- pointwise: the integrand at `Q` is at most the `liminf` of those at `Q_N`
  have hpt : ∀ u, youngInv (psiExp 2) (lpPackingNumber 2 Q (ENNReal.ofReal u * eLpNorm F 2 Q) 𝓕)
      ≤ liminf (fun N => g N u) atTop := by
    intro u
    refine youngInv_lpPackingNumber_le_of_forall_finite fun T hT hTfin hsep => ?_
    have hρ : ∀ N, ENNReal.ofReal u * eLpNorm F 2 (QN N) ≤ ENNReal.ofReal u * eLpNorm F 2 Q :=
      fun N => by gcongr; exact discreteTruncation_le x w N
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_pairwise_truncation x w hr0 hr hTfin hρ hsep] with N hN
    exact youngInv_mono _ (ENat.toENNReal_le.2 (le_iSup₂_of_le T hT (le_iSup_of_le hN le_rfl)))
  -- each `g N` is antitone in `u`, hence measurable
  have hmeas : ∀ N, AEMeasurable (g N) (volume.restrict (Ioc (0 : ℝ) δ)) := by
    intro N
    refine (Antitone.measurable fun u v huv => ?_).aemeasurable
    exact youngInv_mono _ (ENat.toENNReal_le.2 (lpPackingNumber_anti (by gcongr)))
  -- the integrals at `Q_N` are eventually bounded by `J`
  have hN : ∀ᶠ N in atTop, ∫⁻ u in Ioc (0 : ℝ) δ, g N u ≤ uniformEntropyIntegral 𝓕 F δ := by
    filter_upwards [eventually_eLpNorm_truncation_ne_zero x w hr0 hr hF] with N hN0
    have hfd := isFinitelyDiscrete_discreteTruncation x w N
    have htop : eLpNorm F 2 (discreteTruncation x w N) ≠ ⊤ := hfd.eLpNorm_ne_top hFm hr0 hr
    have := measureEntropyIntegral_le_uniformEntropyIntegral hfd hFm hN0 𝓕 δ
    unfold measureEntropyIntegral at this
    simp_rw [coe_toNNReal_mul_toReal_eq htop] at this
    exact this
  calc _ ≤ ∫⁻ u in Ioc (0 : ℝ) δ, liminf (fun N => g N u) atTop := lintegral_mono hpt
    _ ≤ liminf (fun N => ∫⁻ u in Ioc (0 : ℝ) δ, g N u) atTop := lintegral_liminf_le' hmeas
    _ ≤ limsup (fun N => ∫⁻ u in Ioc (0 : ℝ) δ, g N u) atTop := liminf_le_limsup
    _ ≤ _ := limsup_le_of_le (by isBoundedDefault) hN

/-- **The book's `J` equals the library's** (p. 330): for a measurable envelope `F` and every
`δ`, `J(δ, 𝓕 | F, L₂)` with the supremum over all discrete probability measures
(`countablyDiscreteUniformEntropyIntegral`) equals `uniformEntropyIntegral` (supremum over
empirical measures). -/
theorem countablyDiscreteUniformEntropyIntegral_eq (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ}
    (hF : Measurable F) (δ : ℝ) :
    countablyDiscreteUniformEntropyIntegral 𝓕 F δ = uniformEntropyIntegral 𝓕 F δ := by
  refine le_antisymm (iSup_le fun Q => iSup_le fun hQ => iSup_le fun _ => iSup_le fun hFQ =>
    lintegral_youngInv_lpPackingNumber_le_uniformEntropyIntegral hQ hF hFQ 𝓕 δ) ?_
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have hn := pos_of_eLpNorm_empiricalMeasure_ne_zero hy
  have := isProbabilityMeasure_empiricalMeasure y hn
  refine le_iSup_of_le (empiricalMeasure y) (le_iSup_of_le
    (isCountablyDiscrete_empiricalMeasure hn y) (le_iSup_of_le this (le_iSup_of_le hy ?_)))
  unfold sampleEntropyIntegral
  simp_rw [coe_toNNReal_mul_toReal_eq (eLpNorm_empiricalMeasure_ne_top y hF)]
  exact le_rfl

/-- The book's `J` (discrete measures, p. 330) equals `J` with the supremum over finitely discrete
probability measures, for a measurable envelope. -/
theorem countablyDiscreteUniformEntropyIntegral_eq_finitelyDiscrete (𝓕 : Set (𝒳 → ℝ))
    {F : 𝒳 → ℝ} (hF : Measurable F) (δ : ℝ) :
    countablyDiscreteUniformEntropyIntegral 𝓕 F δ =
      finitelyDiscreteUniformEntropyIntegral 𝓕 F δ := by
  rw [countablyDiscreteUniformEntropyIntegral_eq 𝓕 hF,
    finitelyDiscreteUniformEntropyIntegral_eq 𝓕 hF]

/-- **Non-vacuity**: a genuinely countably supported probability measure is discrete:
`Q = ∑_{j ∈ ℕ} 2^{-(j+1)} δ_{xⱼ}` for any sequence `x`. -/
theorem isCountablyDiscrete_geometric (x : ℕ → 𝒳) :
    IsCountablyDiscrete (Measure.sum fun j => (((1 / 2 : ℝ≥0) ^ (j + 1) : ℝ≥0) : ℝ≥0∞) •
      Measure.dirac (x j)) :=
  ⟨x, fun j => (1 / 2 : ℝ≥0) ^ (j + 1), rfl⟩

end EmpiricalProcess
