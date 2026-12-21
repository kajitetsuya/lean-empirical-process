/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodLenglartPredictable
import Mathlib.Probability.Process.LocalProperty

/-!
# Theorem 1.14.27 for compensators with jumps, and localization

van der Vaart and Wellner (2023), §1.14.2.4, pp. 103–104: **Theorem 1.14.27** (tightness
through the predictable quadratic variation) for cadlag martingales whose predictable quadratic
variation may jump, first for square-integrable martingales and then for locally
square-integrable martingales by localization.

## Main declarations

* `asymptoticallyTight_skorokhodHalfLine_of_increment_bound`: the proof of Theorem 1.14.27 with
  Lenglart's inequality for increments as a hypothesis: if `P(|X_{κ'} − X_κ| > r) ≤ η / r² +
  P(A_{κ'} − A_κ ≥ η)` at stopping times `κ ≤ κ'` with finitely many values, `Aₙ(0) = 0`, the
  marginals of `Aₙ` are asymptotically tight and the modulus of `Aₙ` tends to zero in
  probability, then `Xₙ` is asymptotically tight in `D[0, ∞)`.
* `asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator`: Theorem 1.14.27 for
  square-integrable martingales with an almost surely nondecreasing, level-announceable
  (predictable) compensator `Aₙ` (`Xₙ² − Aₙ` a martingale), in modulus form;
  `..._limitPoints` in the book's form (asymptotically tight compensators whose weak limit points
  have continuous paths).
* `IsSqIntegrableCompensated`: the pair `(X, A)` of a square-integrable martingale and a
  nondecreasing level-announceable compensator; Mathlib's `ProbabilityTheory.Locally` of it is
  the book's "locally square-integrable martingale with predictable quadratic variation `A`".
* `measure_lt_abs_sub_le_of_locally`: Lenglart's inequality for increments for locally
  square-integrable martingales, by localization.
* `asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator` and
  `..._limitPoints`: **Theorem 1.14.27** for locally square-integrable martingales.

## Conventions and deviations

* **The predictable quadratic variation** enters through its defining properties: `Aₙ` is
  almost surely nondecreasing, `Aₙ(0) = 0`, `Xₙ² − Aₙ` is a (local) martingale, and `Aₙ` is
  level-announceable (`IsLevelAnnounceable`), the stopping-time property of right-continuous
  nondecreasing processes predictable relative to `ℱₙ` (equivalently to the right-continuous
  `ℱₙ₊`, which has the same predictable σ-field) that Lenglart's inequality uses (Jacod and
  Shiryaev (1987), proof of Lemma I.3.30(a); see
  `EmpiricalProcess.Weak.SkorokhodLenglartPredictable`). Predictability
  itself, the Doob–Meyer decomposition and the uniqueness of `⟨Xₙ⟩` are not formalized and not
  used.
* **Localization** uses Mathlib's `Locally`: a localizing sequence `Tₖ ↑ ∞` with the stopped
  pairs `(Xₙ, Aₙ)^{Tₖ} 1{Tₖ > 0}` square-integrable martingales with compensators. Joint
  localization of `Xₙ` and of `Xₙ² − Aₙ` is no loss, by taking minima of localizing sequences
  (stopping a martingale at the smaller time preserves the martingale property by optional
  stopping, which uses the right-continuity of the cadlag `Xₙ` and `Aₙ`).
  The filtrations need not satisfy the usual conditions.
* `Xₙ(0) = 0` is weakened to the asymptotic tightness of `Xₙ(0)`; the paths of `Xₙ` are cadlag
  (maps into `D[0, ∞)`) and `Xₙ` is adapted.
* **Non-vacuity**: `Xₙ(t) = ξ 1{t ≥ 1} / (n + 1)` for a fair sign `ξ` revealed at time `1`,
  with the deterministic compensator `Aₙ(t) = 1{t ≥ 1} / (n + 1)²`, which jumps at `1`; it is
  level-announceable by `isLevelAnnounceable_of_deterministic`. The modulus form applies, and so
  does the localized form, with the nontrivial localizing sequence `Tₖ = k + 1`. The two
  `_limitPoints` forms are exercised only on the degenerate example `Xₙ = ξ` constant in time
  with `Aₙ = 0`, where the continuity of the limit points follows from that of `Aₙ`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### The proof of Theorem 1.14.27 from Lenglart's inequality for increments -/

section Generic

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℝ≥0 (m n)}
  {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}

/-- **The proof of Theorem 1.14.27** (p. 104) from Lenglart's inequality for increments: let `Xₙ`
be maps into `D[0, ∞)` with coordinate processes adapted to filtrations `ℱₙ` on `[0, ∞)` and
`Xₙ(0)` asymptotically tight, and let `Aₙ` be processes with `Aₙ(0) = 0` almost surely such that
`P(|Xₙ(κ') − Xₙ(κ)| > r) ≤ η / r² + P(Aₙ(κ') − Aₙ(κ) ≥ η)` for all stopping times `κ ≤ κ'` with
finitely many values, `r > 0` and `η > 0`. If the marginals `Aₙ(t)` are asymptotically tight
and the modulus of continuity of `Aₙ` on every `[0, T]` tends to zero in probability along every
`δₙ → 0`, then `Xₙ` is asymptotically tight in `D[0, ∞)`.

The hypothesis on `Aₙ` is the modulus form of "asymptotically tight with continuous weak limit
points" (`tendsto_measure_halfLineModulus_of_continuous_limitPoints'`). The proof is the book's:
Lenglart's inequality gives Aldous's condition and the tightness of the marginals, and
Corollary 1.14.19 (`asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes`) concludes. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_increment_bound
    (hXa : ∀ n, StronglyAdapted (ℱ n) fun t ω => X n ω t)
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hkey : ∀ n (κ κ' : Ω n → ℝ≥0), IsFiniteStoppingTime (ℱ n) κ →
      IsFiniteStoppingTime (ℱ n) κ' → (∀ ω, κ ω ≤ κ' ω) → ∀ r η : ℝ, 0 < r → 0 < η →
      μ n {ω | r < |X n ω (κ' ω) - X n ω (κ ω)|} ≤ ENNReal.ofReal (η / r ^ 2) +
        μ n {ω | η ≤ A n ω (κ' ω) - A n ω (κ ω)})
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0)
    (hAt : ∀ t, AsymptoticallyTight μ (fun n ω => A n ω t) atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  have hXmeas : ∀ n t, Measurable fun ω => X n ω t := fun n t =>
    (hXa n t).measurable.mono ((ℱ n).le t) le_rfl
  have hconst : ∀ n (c : ℝ≥0), IsStoppingTime (ℱ n) (fun _ : Ω n => (c : WithTop ℝ≥0)) ∧
      (range fun _ : Ω n => c).Finite := fun n c =>
    ⟨isStoppingTime_coe_iff.2 fun _ => MeasurableSet.const _, finite_range_const⟩
  refine asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes hXmeas dense_univ
    (fun t _ => ?_) fun c τ hτ δ hδ0 hδa hδ r hr => ?_
  · -- tightness of the marginals
    refine asymptoticallyTight_of_forall_limsup_lt_abs_le fun ε hε => ?_
    obtain ⟨R₀, hR₀⟩ := hX0.exists_limsup_norm_gt_le (show 0 < ε / 3 by positivity)
    obtain ⟨R, hR⟩ := (hAt t).exists_limsup_norm_gt_le (show 0 < ε / 3 by positivity)
    set η : ℝ := max R 0 + 1 with hη
    have hη0 : 0 < η := by positivity
    set r : ℝ := Real.sqrt (3 * η / ε) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hηr : η / r ^ 2 = ε / 3 := by
      rw [hr, Real.sq_sqrt (by positivity)]
      field_simp
    refine ⟨max R₀ 0 + r, ?_⟩
    have hbound : ∀ n, μ n {ω | max R₀ 0 + r < |X n ω t|} ≤
        μ n {ω | R₀ < ‖X n ω 0‖} + (ENNReal.ofReal (ε / 3) + μ n {ω | R < ‖A n ω t‖}) :=
      fun n => by
      have h := hkey n (fun _ => 0) (fun _ => t) (hconst n 0) (hconst n t) (fun _ => zero_le)
        r η hr0 hη0
      rw [hηr] at h
      calc μ n {ω | max R₀ 0 + r < |X n ω t|}
          ≤ μ n ({ω | R₀ < ‖X n ω 0‖} ∪ {ω | r < |X n ω t - X n ω 0|}) := by
            refine measure_mono fun ω hω => ?_
            simp only [mem_ofPred_eq, mem_union, Real.norm_eq_abs] at hω ⊢
            by_contra hcon
            push Not at hcon
            have := abs_sub_abs_le_abs_sub (X n ω t) (X n ω 0)
            have := le_max_left R₀ 0
            linarith [hcon.1, hcon.2]
        _ ≤ μ n {ω | R₀ < ‖X n ω 0‖} + μ n {ω | r < |X n ω t - X n ω 0|} :=
            measure_union_le _ _
        _ ≤ μ n {ω | R₀ < ‖X n ω 0‖} + (ENNReal.ofReal (ε / 3) + μ n {ω | R < ‖A n ω t‖}) := by
            refine add_le_add le_rfl (h.trans (add_le_add le_rfl (measure_mono_ae ?_)))
            filter_upwards [hA0 n] with ω hω hmem
            simp only [hω, sub_zero] at hmem
            simp only [Real.norm_eq_abs]
            have := le_max_left R 0
            exact lt_of_lt_of_le (by linarith) (hmem.trans (le_abs_self _))
    calc limsup (fun n => μ n {ω | max R₀ 0 + r < |X n ω t|}) atTop
        ≤ limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖} +
            (ENNReal.ofReal (ε / 3) + μ n {ω | R < ‖A n ω t‖})) atTop :=
          limsup_mono_ennreal hbound
      _ ≤ limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖}) atTop +
            limsup (fun n => ENNReal.ofReal (ε / 3) + μ n {ω | R < ‖A n ω t‖}) atTop :=
          limsup_add_le_ennreal _ _
      _ = limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖}) atTop + (ENNReal.ofReal (ε / 3) +
            limsup (fun n => μ n {ω | R < ‖A n ω t‖}) atTop) := by
          rw [limsup_const_add atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
      _ ≤ ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) :=
          add_le_add hR₀ (add_le_add le_rfl hR)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · -- Aldous's condition
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with hεt | hεt
    · exact Eventually.of_forall fun _ => hεt ▸ le_top
    have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    set e := ε.toReal with he_def
    set η : ℝ := r ^ 2 * e / 2 with hη
    have hη0 : 0 < η := by positivity
    have hηr : η / r ^ 2 = e / 2 := by rw [hη]; field_simp
    set T : ℝ≥0 := Real.toNNReal (c + δ 0) with hT
    have hev := ENNReal.tendsto_nhds_zero.1 (hAc T (η / 2) (by positivity) δ hδ)
      (ENNReal.ofReal (e / 2)) (ENNReal.ofReal_pos.2 (by positivity))
    filter_upwards [hev] with n hn
    have hτ0 : ∀ ω, 0 ≤ τ n ω := fun ω => ((hτ n).1 ω).1
    have hτc : ∀ ω, τ n ω ≤ c := fun ω => ((hτ n).1 ω).2
    have hδn : δ n ≤ δ 0 := hδa (Nat.zero_le n)
    obtain ⟨hκst, hκf⟩ := isStoppingTime_toNNReal_add_of_isFinitelyDiscreteStoppingTime
      (hXa n) (hXmeas n) (hτ n) le_rfl
    obtain ⟨hκ'st, hκ'f⟩ := isStoppingTime_toNNReal_add_of_isFinitelyDiscreteStoppingTime
      (hXa n) (hXmeas n) (hτ n) (hδ0 n).le
    have hle : ∀ ω, Real.toNNReal (τ n ω + 0) ≤ Real.toNNReal (τ n ω + δ n) := fun ω =>
      Real.toNNReal_le_toNNReal (by linarith [hδ0 n])
    have hK : ∀ ω, Real.toNNReal (τ n ω + δ n) ≤ T := fun ω =>
      Real.toNNReal_le_toNNReal (by linarith [hτc ω])
    have h := hkey n _ _ ⟨hκst, hκf⟩ ⟨hκ'st, hκ'f⟩ hle r η hr hη0
    rw [hηr] at h
    calc μ n {ω | r < dist (X n ω (Real.toNNReal (τ n ω + δ n)))
            (X n ω (Real.toNNReal (τ n ω)))}
        ≤ μ n {ω | r < |X n ω (Real.toNNReal (τ n ω + δ n)) -
            X n ω (Real.toNNReal (τ n ω + 0))|} := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_ofPred_eq, Real.dist_eq, add_zero] at hω ⊢
          exact hω
      _ ≤ ENNReal.ofReal (e / 2) + μ n {ω | η ≤ A n ω (Real.toNNReal (τ n ω + δ n)) -
            A n ω (Real.toNNReal (τ n ω + 0))} := h
      _ ≤ ENNReal.ofReal (e / 2) + μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧
            |(s : ℝ) - t| ≤ δ n ∧ η / 2 < |A n ω s - A n ω t|} := by
          refine add_le_add le_rfl (measure_mono fun ω hmem => ?_)
          refine ⟨Real.toNNReal (τ n ω + δ n), Real.toNNReal (τ n ω + 0), hK ω,
            (hle ω).trans (hK ω), ?_, ?_⟩
          · rw [Real.coe_toNNReal _ (by linarith [hτ0 ω, hδ0 n]),
              Real.coe_toNNReal _ (by linarith [hτ0 ω]), add_zero, add_sub_cancel_left,
              abs_of_pos (hδ0 n)]
          · exact lt_of_lt_of_le (half_lt_self hη0) (hmem.trans (le_abs_self _))
      _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := add_le_add le_rfl hn
      _ = ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
            ENNReal.ofReal_toReal hεt]

/-- **Theorem 1.14.27** (p. 104) for cadlag square-integrable martingales whose compensator may
jump: let `Xₙ` be maps into `D[0, ∞)` whose coordinate processes are square-integrable
martingales for filtrations `ℱₙ` on `[0, ∞)`, with `Xₙ(0)` asymptotically tight, and let `Aₙ` be
processes with `Xₙ² − Aₙ` a martingale, `Aₙ(0) = 0`, almost surely nondecreasing paths, and
level-announceable (`IsLevelAnnounceable`, the property of predictable processes used by
Lenglart's inequality). If the marginals `Aₙ(t)` are asymptotically tight and the modulus of
continuity of `Aₙ` on every `[0, T]` tends to zero in probability along every `δₙ → 0`, then `Xₙ`
is asymptotically tight in `D[0, ∞)`.

Deviations: square-integrable martingales and `Xₙ² − Aₙ` a true martingale (the localized form
is `asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator`); predictability
of `⟨Xₙ⟩` enters as level announceability; `Xₙ(0) = 0` is weakened to asymptotic tightness; the
limit-point hypothesis is in modulus form (`..._limitPoints` takes the book's form). This
contains `asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator`, by
`isLevelAnnounceable_of_continuous`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator
    (hX : ∀ n, Martingale (fun t ω => X n ω t) (ℱ n) (μ n))
    (hX2 : ∀ n t, MemLp (fun ω => X n ω t) 2 (μ n))
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hY : ∀ n, Martingale (fun t ω => X n ω t ^ 2 - A n ω t) (ℱ n) (μ n))
    (hA : ∀ n, ∀ᵐ ω ∂μ n, Monotone (A n ω))
    (hann : ∀ n, IsLevelAnnounceable (ℱ n) (μ n) fun t ω => A n ω t)
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0)
    (hAt : ∀ t, AsymptoticallyTight μ (fun n ω => A n ω t) atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_increment_bound (fun n => (hX n).stronglyAdapted) hX0
    (fun n _ _ hκ hκ' hle _ _ hr hη =>
      measure_lt_abs_sub_le_of_isLevelAnnounceable (X := fun t ω => X n ω t)
        (A := fun t ω => A n ω t) (hX n) (hX2 n) (hY n) (hA n) (hann n) hκ hκ' hle hr hη)
    hA0 hAt hAc

/-- `asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator` contains
`asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator`: a compensator with almost
surely nondecreasing and continuous paths is adapted and level-announceable
(`isLevelAnnounceable_of_continuous`). -/
example (hX : ∀ n, Martingale (fun t ω => X n ω t) (ℱ n) (μ n))
    (hX2 : ∀ n t, MemLp (fun ω => X n ω t) 2 (μ n))
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hY : ∀ n, Martingale (fun t ω => X n ω t ^ 2 - A n ω t) (ℱ n) (μ n))
    (hA : ∀ n, ∀ᵐ ω ∂μ n, Monotone (A n ω) ∧ Continuous (A n ω))
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0)
    (hAt : ∀ t, AsymptoticallyTight μ (fun n ω => A n ω t) atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator hX hX2 hX0 hY
    (fun n => (hA n).mono fun _ h => h.1)
    (fun n => isLevelAnnounceable_of_continuous
      (stronglyAdapted_of_martingale_sq_sub (X := fun t ω => X n ω t)
        (A := fun t ω => A n ω t) (hX n) (hY n)) (hA n))
    hA0 hAt hAc

variable [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]

/-- **Theorem 1.14.27** (p. 104) for cadlag square-integrable martingales with a compensator that
may jump, in the book's form: the compensators `Aₙ` are maps into `D[0, ∞)` with measurable
coordinates, asymptotically tight, and all their weak limit points (along subsequences) are
concentrated on continuous paths. The other hypotheses and the deviations are those of
`asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator_limitPoints
    (hX : ∀ n, Martingale (fun t ω => X n ω t) (ℱ n) (μ n))
    (hX2 : ∀ n t, MemLp (fun ω => X n ω t) 2 (μ n))
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop)
    {A : ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hY : ∀ n, Martingale (fun t ω => X n ω t ^ 2 - A n ω t) (ℱ n) (μ n))
    (hA : ∀ n, ∀ᵐ ω ∂μ n, Monotone (A n ω))
    (hann : ∀ n, IsLevelAnnounceable (ℱ n) (μ n) fun t ω => A n ω t)
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0) (hAm : ∀ n t, Measurable fun ω => A n ω t)
    (hAtight : AsymptoticallyTight μ A atTop)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure (SkorokhodHalfLine ℝ),
      IsProbabilityMeasure L → WeakConv (fun k => μ (φ k)) (fun k => A (φ k)) atTop L →
        ∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator (A := fun n ω t => A n ω t)
    hX hX2 hX0 hY hA hann hA0 (fun t => hAtight.apply_skorokhodHalfLine t)
    fun T ε hε δ hδ => by
      simpa only [Real.dist_eq] using
        tendsto_measure_halfLineModulus_of_continuous_limitPoints' hAtight hAm hlim T hε hδ

end Generic

/-! ### Localization -/

section Local

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 m0}

/-- The pair `Y = (X, A)` consists of a **square-integrable martingale `X` and a compensator `A`**
of `X²` that is almost surely nondecreasing and level-announceable: `X` is a martingale with
`X_t ∈ L²`, `X² − A` is a martingale, and `A` has the stopping-time property of predictable
processes used by Lenglart's inequality (`IsLevelAnnounceable`). `Locally` of this property
(Mathlib's `ProbabilityTheory.Locally`) is the book's "locally square-integrable martingale `X`
with predictable quadratic variation `A`" (p. 103), with predictability in the form above. -/
structure IsSqIntegrableCompensated (ℱ : Filtration ℝ≥0 m0) (μ : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ × ℝ) : Prop where
  martingale : Martingale (fun t ω => (Y t ω).1) ℱ μ
  memLp : ∀ t, MemLp (fun ω => (Y t ω).1) 2 μ
  martingale_sq_sub : Martingale (fun t ω => (Y t ω).1 ^ 2 - (Y t ω).2) ℱ μ
  monotone : ∀ᵐ ω ∂μ, Monotone fun t => (Y t ω).2
  isLevelAnnounceable : IsLevelAnnounceable ℱ μ fun t ω => (Y t ω).2

/-- Before a localizing time, the stopped process agrees with the process. -/
theorem stoppedProcess_indicator_apply_of_lt {E : Type*} [Zero E] (Y : ℝ≥0 → Ω → E)
    (τ : Ω → WithTop ℝ≥0) {t T : ℝ≥0} {ω : Ω} (htT : t ≤ T) (hT : (T : WithTop ℝ≥0) < τ ω) :
    stoppedProcess (fun i => {ω | ⊥ < τ ω}.indicator (Y i)) τ t ω = Y t ω := by
  have hle : (t : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.2 htT).trans hT.le
  have hbot : ω ∈ {ω | ⊥ < τ ω} := bot_le.trans_lt hT
  simp only [stoppedProcess, min_eq_left hle, indicator_of_mem hbot]
  rfl

variable [IsProbabilityMeasure μ]

/-- **Lenglart's inequality for increments, by localization**: if `(X, A)` is locally a
square-integrable martingale with a nondecreasing, level-announceable compensator
(`Locally (IsSqIntegrableCompensated ℱ μ)`), then for stopping times `σ ≤ σ'` with finitely many
values, `r > 0` and `η > 0`, `P(|X_{σ'} − X_σ| > r) ≤ η / r² + P(A_{σ'} − A_σ ≥ η)`. The
stopped processes satisfy the inequality, they agree with `(X, A)` up to time `max σ'` on
`{Tₖ > max σ'}`, and `P(Tₖ ≤ max σ') → 0`. -/
theorem measure_lt_abs_sub_le_of_locally {X A : ℝ≥0 → Ω → ℝ}
    (hloc : Locally (IsSqIntegrableCompensated ℱ μ) ℱ (fun t ω => (X t ω, A t ω)) μ)
    {σ σ' : Ω → ℝ≥0} (hσ : IsFiniteStoppingTime ℱ σ) (hσ' : IsFiniteStoppingTime ℱ σ')
    (hle : ∀ ω, σ ω ≤ σ' ω) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    μ {ω | r < |X (σ' ω) ω - X (σ ω) ω|} ≤
      ENNReal.ofReal (η / r ^ 2) + μ {ω | η ≤ A (σ' ω) ω - A (σ ω) ω} := by
  obtain ⟨τ, hτ, hp⟩ := hloc
  obtain ⟨T, hT⟩ := hσ'.2.bddAbove
  have hσ'T : ∀ ω, σ' ω ≤ T := fun ω => hT ⟨ω, rfl⟩
  set Y : ℕ → ℝ≥0 → Ω → ℝ × ℝ := fun k => stoppedProcess
    (fun i => {ω | ⊥ < τ k ω}.indicator ((fun t ω => (X t ω, A t ω)) i)) (τ k) with hYdef
  have hYeq : ∀ k ω t, t ≤ T → (T : WithTop ℝ≥0) < τ k ω → Y k t ω = (X t ω, A t ω) :=
    fun k ω t htT hTτ => stoppedProcess_indicator_apply_of_lt _ (τ k) htT hTτ
  set B : ℕ → Set Ω := fun k => {ω | τ k ω ≤ T} with hB
  set E := {ω | r < |X (σ' ω) ω - X (σ ω) ω|} with hE
  set F := {ω | η ≤ A (σ' ω) ω - A (σ ω) ω} with hF
  have hbound : ∀ k, μ E ≤ ENNReal.ofReal (η / r ^ 2) + μ F + 2 * μ (B k) := by
    intro k
    have h := measure_lt_abs_sub_le_of_isLevelAnnounceable (X := fun t ω => (Y k t ω).1)
      (A := fun t ω => (Y k t ω).2) (hp k).martingale (hp k).memLp (hp k).martingale_sq_sub
      (hp k).monotone (hp k).isLevelAnnounceable hσ hσ' hle hr hη
    have h1 : E ⊆ B k ∪ {ω | r < |(Y k (σ' ω) ω).1 - (Y k (σ ω) ω).1|} := by
      intro ω hω
      by_cases hk : ω ∈ B k
      · exact Or.inl hk
      · right
        have hTτ : (T : WithTop ℝ≥0) < τ k ω := not_le.1 hk
        simp only [mem_ofPred_eq]
        rw [hYeq k ω _ (hσ'T ω) hTτ, hYeq k ω _ ((hle ω).trans (hσ'T ω)) hTτ]
        exact hω
    have h2 : {ω | η ≤ (Y k (σ' ω) ω).2 - (Y k (σ ω) ω).2} ⊆ B k ∪ F := by
      intro ω hω
      by_cases hk : ω ∈ B k
      · exact Or.inl hk
      · right
        have hTτ : (T : WithTop ℝ≥0) < τ k ω := not_le.1 hk
        simp only [mem_ofPred_eq] at hω
        rw [hYeq k ω _ (hσ'T ω) hTτ, hYeq k ω _ ((hle ω).trans (hσ'T ω)) hTτ] at hω
        exact hω
    calc μ E ≤ μ (B k) + μ {ω | r < |(Y k (σ' ω) ω).1 - (Y k (σ ω) ω).1|} :=
          (measure_mono h1).trans (measure_union_le _ _)
      _ ≤ μ (B k) + (ENNReal.ofReal (η / r ^ 2) + (μ (B k) + μ F)) :=
          add_le_add le_rfl (h.trans (add_le_add le_rfl
            ((measure_mono h2).trans (measure_union_le _ _))))
      _ = ENNReal.ofReal (η / r ^ 2) + μ F + 2 * μ (B k) := by ring
  have hBlim : Tendsto (fun k => μ (B k)) atTop (𝓝 0) := by
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
      (A := ∅) MeasurableSet.empty (fun k => ℱ.le T _ ((hτ.isStoppingTime k).measurableSet_le T))
      ?_
    · rwa [measure_empty] at this
    filter_upwards [hτ.tendsto_top] with ω hω
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))] with k hk
    simp only [mem_empty_iff_false, iff_false, not_le]
    exact hk
  have hfin : Tendsto (fun k => ENNReal.ofReal (η / r ^ 2) + μ F + 2 * μ (B k)) atTop
      (𝓝 (ENNReal.ofReal (η / r ^ 2) + μ F + 2 * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hBlim (Or.inr ENNReal.ofNat_ne_top))
  rw [mul_zero, add_zero] at hfin
  exact ge_of_tendsto' hfin hbound

end Local

section LocalTheorem

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℝ≥0 (m n)}
  {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}

/-- **Theorem 1.14.27** (p. 104) for locally square-integrable martingales: let `Xₙ` be maps into
`D[0, ∞)` with coordinate processes adapted to `ℱₙ` and `Xₙ(0)` asymptotically tight, and let
`Aₙ` be processes with `Aₙ(0) = 0` such that `(Xₙ, Aₙ)` is locally a square-integrable martingale
with a nondecreasing, level-announceable compensator (`Locally (IsSqIntegrableCompensated ...)`:
a localizing sequence `Tₖ ↑ ∞` with the stopped `Xₙ` square-integrable martingales and the
stopped `Xₙ² − Aₙ` martingales). If the marginals `Aₙ(t)` are asymptotically tight and the
modulus of continuity of `Aₙ` on every `[0, T]` tends to zero in probability along every
`δₙ → 0`, then `Xₙ` is asymptotically tight in `D[0, ∞)`.

Deviations: predictability of `⟨Xₙ⟩` enters as level announceability of the stopped
compensators; `Xₙ(0) = 0` is weakened to asymptotic tightness; the limit-point hypothesis is in
modulus form (`..._limitPoints` takes the book's form). -/
theorem asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator
    (hXa : ∀ n, StronglyAdapted (ℱ n) fun t ω => X n ω t)
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hloc : ∀ n, Locally (IsSqIntegrableCompensated (ℱ n) (μ n)) (ℱ n)
      (fun t ω => (X n ω t, A n ω t)) (μ n))
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0)
    (hAt : ∀ t, AsymptoticallyTight μ (fun n ω => A n ω t) atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_increment_bound hXa hX0
    (fun n _ _ hκ hκ' hle _ _ hr hη =>
      measure_lt_abs_sub_le_of_locally (X := fun t ω => X n ω t) (A := fun t ω => A n ω t)
        (hloc n) hκ hκ' hle hr hη)
    hA0 hAt hAc

variable [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]

/-- **Theorem 1.14.27** (p. 104) for locally square-integrable martingales, in the book's form:
the compensators `Aₙ` are maps into `D[0, ∞)` with measurable coordinates, asymptotically tight,
with all weak limit points concentrated on continuous paths. The other hypotheses and the
deviations are those of
`asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator_limitPoints
    (hXa : ∀ n, StronglyAdapted (ℱ n) fun t ω => X n ω t)
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop)
    {A : ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hloc : ∀ n, Locally (IsSqIntegrableCompensated (ℱ n) (μ n)) (ℱ n)
      (fun t ω => (X n ω t, A n ω t)) (μ n))
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0) (hAm : ∀ n t, Measurable fun ω => A n ω t)
    (hAtight : AsymptoticallyTight μ A atTop)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure (SkorokhodHalfLine ℝ),
      IsProbabilityMeasure L → WeakConv (fun k => μ (φ k)) (fun k => A (φ k)) atTop L →
        ∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator
    (A := fun n ω t => A n ω t) hXa hX0 hloc hA0 (fun t => hAtight.apply_skorokhodHalfLine t)
    fun T ε hε δ hδ => by
      simpa only [Real.dist_eq] using
        tendsto_measure_halfLineModulus_of_continuous_limitPoints' hAtight hAm hlim T hε hδ

end LocalTheorem

/-! ### Non-vacuity: a compensator with a jump -/

section Examples

/-- The fair coin on `Bool`. -/
private noncomputable def coinJ : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coinJ :=
  ⟨by simp [coinJ, ENNReal.inv_two_add_inv_two]⟩

/-- The fair sign `ξ = ±1`. -/
private def signJ (ω : Bool) : ℝ := if ω then 1 else -1

private theorem integral_signJ : ∫ ω, signJ ω ∂coinJ = 0 := by
  rw [coinJ, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  simp [signJ]

/-- The filtration on `[0, ∞)` that is trivial before time `1` and full from time `1` on. -/
private noncomputable def stepJ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if 1 ≤ t then inferInstance else ⊥
  mono' s t hst := by
    beta_reduce
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hst) h2
    · exact bot_le
    · exact le_rfl
  le' t := by
    split_ifs
    · exact le_rfl
    · exact bot_le

/-- A process that is `0` before time `1` and `g` from time `1` on, for a centered `g`, is a
martingale for `stepJ`. -/
private theorem martingale_stepJ {g : Bool → ℝ} (hg : ∫ ω, g ω ∂coinJ = 0) :
    Martingale (fun t ω => if 1 ≤ t then g ω else 0) stepJ coinJ := by
  refine ⟨fun t => ?_, fun {i j} hij => ?_⟩
  · by_cases ht : 1 ≤ t
    · have : stepJ t = (inferInstance : MeasurableSpace Bool) := by
        change (if 1 ≤ t then (inferInstance : MeasurableSpace Bool) else ⊥) = _
        simp only [ht, ↓reduceIte]
      simp only [ht, ↓reduceIte]
      rw [this]
      exact (measurable_of_countable _).stronglyMeasurable
    · simp only [ht, ↓reduceIte]
      exact stronglyMeasurable_const
  · by_cases hi : 1 ≤ i
    · have hj : 1 ≤ j := hi.trans hij
      have : stepJ i = (inferInstance : MeasurableSpace Bool) := by
        change (if 1 ≤ i then (inferInstance : MeasurableSpace Bool) else ⊥) = _
        simp only [hi, ↓reduceIte]
      simp only [hi, hj, ↓reduceIte]
      rw [this, condExp_of_stronglyMeasurable le_rfl
        (measurable_of_countable _).stronglyMeasurable Integrable.of_finite]
    · have : stepJ i = ⊥ := by
        change (if 1 ≤ i then (inferInstance : MeasurableSpace Bool) else ⊥) = _
        simp only [hi, ↓reduceIte]
      simp only [hi, ↓reduceIte]
      rw [this, condExp_bot]
      refine Eventually.of_forall fun ω => ?_
      split_ifs
      · exact hg
      · simp

/-- The path `c ξ 1{t ≥ 1}` in `D[0, ∞)`. -/
private noncomputable def jumpPathJ (c : ℝ) (ω : Bool) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk ((Ici 1).indicator fun _ => c * signJ ω) (isCadlag_indicator_Ici 1 _)

private theorem jumpPathJ_apply (c : ℝ) (ω : Bool) (t : ℝ≥0) :
    jumpPathJ c ω t = if 1 ≤ t then c * signJ ω else 0 := by
  simp [jumpPathJ, indicator, mem_Ici]

/-- The amplitude `1 / (n + 1)`. -/
private noncomputable def ampJ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem ampJ_pos (n : ℕ) : 0 < ampJ n := by unfold ampJ; positivity

private theorem ampJ_le_one (n : ℕ) : ampJ n ≤ 1 := by
  unfold ampJ
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The compensator `1{t ≥ 1} / (n + 1)²`, deterministic with a jump at `1`. -/
private noncomputable def compJ (n : ℕ) (t : ℝ≥0) : ℝ := if 1 ≤ t then ampJ n ^ 2 else 0

private theorem monotone_compJ (n : ℕ) : Monotone (compJ n) := fun s t hst => by
  unfold compJ
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hst) h2
  · positivity
  · exact le_rfl

private theorem martingale_jumpPathJ (n : ℕ) :
    Martingale (fun t ω => jumpPathJ (ampJ n) ω t) stepJ coinJ := by
  have : (fun t ω => jumpPathJ (ampJ n) ω t) =
      fun t ω => if 1 ≤ t then ampJ n * signJ ω else 0 := by
    funext t ω; exact jumpPathJ_apply _ _ _
  rw [this]
  exact martingale_stepJ (by rw [integral_const_mul, integral_signJ, mul_zero])

private theorem martingale_sq_sub_compJ (n : ℕ) :
    Martingale (fun t ω => jumpPathJ (ampJ n) ω t ^ 2 - compJ n t) stepJ coinJ := by
  have : (fun t ω => jumpPathJ (ampJ n) ω t ^ 2 - compJ n t) =
      fun t (ω : Bool) => if 1 ≤ t then (0 : ℝ) else 0 := by
    funext t ω
    rw [jumpPathJ_apply, compJ]
    by_cases ht : 1 ≤ t <;> cases ω <;> simp [ht, signJ]
  rw [this]
  exact martingale_stepJ (by simp)

private theorem asymptoticallyTight_jumpPathJ_zero :
    AsymptoticallyTight (fun _ : ℕ => coinJ) (fun n ω => jumpPathJ (ampJ n) ω 0) atTop := by
  refine asymptoticallyTight_of_forall_mem (isCompact_singleton (x := (0 : ℝ))) fun n ω => ?_
  show jumpPathJ (ampJ n) ω 0 ∈ ({0} : Set ℝ)
  rw [jumpPathJ_apply]
  simp

private theorem asymptoticallyTight_compJ (t : ℝ≥0) :
    AsymptoticallyTight (fun _ : ℕ => coinJ) (fun n (_ : Bool) => compJ n t) atTop := by
  refine asymptoticallyTight_of_forall_mem (K := Icc (0 : ℝ) 1) isCompact_Icc fun n _ => ?_
  show compJ n t ∈ Icc (0 : ℝ) 1
  unfold compJ
  split_ifs
  · exact ⟨sq_nonneg _, pow_le_one₀ (ampJ_pos n).le (ampJ_le_one n)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The jump `1 / (n + 1)²` of the compensator vanishes, so its modulus tends to zero. -/
private theorem tendsto_modulus_compJ (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (δ : ℕ → ℝ) :
    Tendsto (fun n => coinJ {_ω : Bool | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
      ε < |compJ n s - compJ n t|}) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  refine measure_mono_null (fun ω hω => ?_) measure_empty
  obtain ⟨s, t, -, -, -, hlt⟩ := hω
  have hcn : ampJ n ≤ ampJ N := by
    unfold ampJ
    have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsq : ampJ n ^ 2 ≤ ampJ n := by nlinarith [ampJ_pos n, ampJ_le_one n]
  have habs : |compJ n s - compJ n t| ≤ ampJ n ^ 2 := by
    unfold compJ
    split_ifs <;> simp [abs_of_nonneg (sq_nonneg (ampJ n)), sq_nonneg]
  have hcN : ampJ N < ε := hN
  linarith

/-- **Non-vacuity of Theorem 1.14.27 with a jumping compensator**
(`asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator`): `Xₙ(t) = ξ 1{t ≥ 1} / (n + 1)`
for a fair sign `ξ` revealed at time `1` is a nonconstant square-integrable martingale with the
deterministic compensator `Aₙ(t) = 1{t ≥ 1} / (n + 1)²`, which jumps at `1` and is
level-announceable by `isLevelAnnounceable_of_deterministic`. -/
example : AsymptoticallyTight (fun _ : ℕ => coinJ) (fun n => jumpPathJ (ampJ n)) atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator (ℱ := fun _ => stepJ)
    (A := fun n _ t => compJ n t) martingale_jumpPathJ (fun _ _ => MemLp.of_discrete)
    asymptoticallyTight_jumpPathJ_zero martingale_sq_sub_compJ
    (fun n => Eventually.of_forall fun _ => monotone_compJ n)
    (fun n => isLevelAnnounceable_of_deterministic (monotone_compJ n))
    (fun _ => Eventually.of_forall fun _ => by simp [compJ]) asymptoticallyTight_compJ
    fun T _ hε δ _ => tendsto_modulus_compJ T hε δ

/-- The pair `(Xₙ, Aₙ)` of the jump example. -/
private noncomputable def pairJ (n : ℕ) (t : ℝ≥0) (ω : Bool) : ℝ × ℝ :=
  (jumpPathJ (ampJ n) ω t, compJ n t)

private theorem isSqIntegrableCompensated_pairJ (n : ℕ) :
    IsSqIntegrableCompensated stepJ coinJ (pairJ n) where
  martingale := martingale_jumpPathJ n
  memLp := fun _ => MemLp.of_discrete
  martingale_sq_sub := martingale_sq_sub_compJ n
  monotone := Eventually.of_forall fun _ => monotone_compJ n
  isLevelAnnounceable := isLevelAnnounceable_of_deterministic (monotone_compJ n)

/-- The deterministic localizing sequence `Tₖ = k + 1`. -/
private noncomputable def locJ (k : ℕ) (_ : Bool) : WithTop ℝ≥0 := (((k : ℝ≥0) + 1 : ℝ≥0) :)

private theorem isLocalizingSequence_locJ : IsLocalizingSequence stepJ locJ coinJ := by
  have hlim' : Tendsto (fun k : ℕ => ((((k : ℝ≥0) + 1 : ℝ≥0)) : WithTop ℝ≥0)) atTop (𝓝 ⊤) := by
    refine (WithTop.tendsto_nhds_top_iff _).2 fun i => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt i
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N : ℝ≥0) ≤ k := Nat.cast_le.2 hk
    exact WithTop.coe_lt_coe.2 (hN.trans_le (le_add_right hNk))
  refine ⟨⟨fun k => isStoppingTime_const _ _, Eventually.of_forall fun _ => hlim'⟩,
    Eventually.of_forall fun _ i j hij => ?_⟩
  exact WithTop.coe_le_coe.2 (add_le_add_left (Nat.cast_le.2 hij) 1)

private theorem pairJ_apply (n : ℕ) (t : ℝ≥0) (ω : Bool) :
    pairJ n t ω = (if 1 ≤ t then ampJ n * signJ ω else 0, if 1 ≤ t then ampJ n ^ 2 else 0) := by
  simp only [pairJ, jumpPathJ_apply, compJ]

/-- The pair stopped at `Tₖ = k + 1 ≥ 1` is the pair itself, as it is constant after time `1`. -/
private theorem stoppedProcess_pairJ (n k : ℕ) :
    stoppedProcess (fun i => {ω | ⊥ < locJ k ω}.indicator (pairJ n i)) (locJ k) = pairJ n := by
  funext t ω
  have hk : (1 : ℝ≥0) ≤ (k : ℝ≥0) + 1 := le_add_self
  have hbot : ω ∈ {ω | ⊥ < locJ k ω} :=
    (WithTop.coe_lt_coe.2 (by positivity : (0 : ℝ≥0) < (k : ℝ≥0) + 1) :
      ((0 : ℝ≥0) : WithTop ℝ≥0) < (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0))
  have hmin : (min (t : WithTop ℝ≥0) (locJ k ω)).untopA = min t ((k : ℝ≥0) + 1) := by
    simp only [locJ, ← WithTop.coe_min]
    rfl
  simp only [stoppedProcess]
  rw [indicator_of_mem hbot, hmin, pairJ_apply, pairJ_apply]
  simp only [le_min_iff, hk, and_true]

/-- **Non-vacuity of Theorem 1.14.27 for locally square-integrable martingales**
(`asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator`), on the jump example
with the nontrivial localizing sequence `Tₖ = k + 1` (deterministic, as is the compensator). -/
example : AsymptoticallyTight (fun _ : ℕ => coinJ) (fun n => jumpPathJ (ampJ n)) atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator
    (ℱ := fun _ => stepJ) (A := fun n _ t => compJ n t)
    (fun n => (martingale_jumpPathJ n).stronglyAdapted) asymptoticallyTight_jumpPathJ_zero
    (fun n => ⟨locJ, isLocalizingSequence_locJ, fun k => by
      show IsSqIntegrableCompensated stepJ coinJ
        (stoppedProcess (fun i => {ω | ⊥ < locJ k ω}.indicator (pairJ n i)) (locJ k))
      rw [stoppedProcess_pairJ]
      exact isSqIntegrableCompensated_pairJ n⟩)
    (fun _ => Eventually.of_forall fun _ => by simp [compJ]) asymptoticallyTight_compJ
    fun T _ hε δ _ => tendsto_modulus_compJ T hε δ

/-! #### The `_limitPoints` forms, on a degenerate example -/

/-- The filtration on `[0, ∞)` in which everything is known at time `0`. -/
private noncomputable def fullJ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
  Filtration.const ℝ≥0 _ le_rfl

/-- On the full filtration every process constant in time is a martingale. -/
private theorem fullJ_apply (t : ℝ≥0) : fullJ t = (inferInstance : MeasurableSpace Bool) :=
  rfl

private theorem martingale_fullJ (g : Bool → ℝ) :
    Martingale (fun (_ : ℝ≥0) ω => g ω) fullJ coinJ := by
  refine ⟨fun t => ?_, fun {i j} _ => ?_⟩
  · rw [fullJ_apply]
    exact (measurable_of_countable _).stronglyMeasurable
  · rw [fullJ_apply, condExp_of_stronglyMeasurable le_rfl
      (measurable_of_countable _).stronglyMeasurable Integrable.of_finite]

/-- The zero path. -/
private noncomputable def zeroPathJ : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun _ => 0) IsCadlag.const

private theorem continuous_zeroPathJ : Continuous ⇑zeroPathJ := by
  simp only [zeroPathJ, SkorokhodHalfLine.coe_mk]
  exact continuous_const

/-- The constant path `ξ`. -/
private noncomputable def signPathJ (ω : Bool) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun _ => signJ ω) IsCadlag.const

private theorem signJ_mem_Icc (ω : Bool) : signJ ω ∈ Icc (-1 : ℝ) 1 := by
  cases ω <;> norm_num [signJ]

/-- **Non-vacuity of**
`asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator_limitPoints`,
on a degenerate example: `Xₙ = ξ` constant in time with compensator `Aₙ = 0`; the weak limit
points of `Aₙ` are continuous by `ae_continuous_of_weakConv_of_ae_continuous`. A zero compensator
forces a martingale constant in time, so the example exercises the hypotheses only in a
degenerate way. -/
example [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)] :
    AsymptoticallyTight (fun _ : ℕ => coinJ) (fun _ => signPathJ) atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_predictable_compensator_limitPoints
    (ℱ := fun _ => fullJ) (A := fun _ _ => zeroPathJ) (fun _ => martingale_fullJ signJ)
    (fun _ _ => MemLp.of_discrete)
    (asymptoticallyTight_of_forall_mem isCompact_Icc fun _ ω => signJ_mem_Icc ω)
    (fun _ => martingale_fullJ fun ω => signJ ω ^ 2 - 0)
    (fun _ => Eventually.of_forall fun _ => monotone_const)
    (fun _ => isLevelAnnounceable_of_deterministic (a := fun _ => 0) monotone_const)
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ _ => measurable_const)
    (asymptoticallyTight_of_forall_mem (isCompact_singleton (x := zeroPathJ)) fun _ _ => rfl)
    fun φ _ L _ hconv => ae_continuous_of_weakConv_of_ae_continuous
      (μ := fun _ : ℕ => coinJ) (A := fun _ (_ : Bool) => zeroPathJ)
      (fun _ => Eventually.of_forall fun _ => continuous_zeroPathJ) φ L hconv

/-- **Non-vacuity of
`asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator_limitPoints`**, on the
same degenerate example, with the trivial localizing sequence. -/
example [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)] :
    AsymptoticallyTight (fun _ : ℕ => coinJ) (fun _ => signPathJ) atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator_limitPoints
    (ℱ := fun _ => fullJ) (A := fun _ _ => zeroPathJ)
    (fun _ => (martingale_fullJ signJ).stronglyAdapted)
    (asymptoticallyTight_of_forall_mem isCompact_Icc fun _ ω => signJ_mem_Icc ω)
    (fun _ => Locally.of_prop
      { martingale := martingale_fullJ signJ
        memLp := fun _ => MemLp.of_discrete
        martingale_sq_sub := martingale_fullJ fun ω => signJ ω ^ 2 - 0
        monotone := Eventually.of_forall fun _ => monotone_const
        isLevelAnnounceable := isLevelAnnounceable_of_deterministic (a := fun _ => 0)
          monotone_const })
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ _ => measurable_const)
    (asymptoticallyTight_of_forall_mem (isCompact_singleton (x := zeroPathJ)) fun _ _ => rfl)
    fun φ _ L _ hconv => ae_continuous_of_weakConv_of_ae_continuous
      (μ := fun _ : ℕ => coinJ) (A := fun _ (_ : Bool) => zeroPathJ)
      (fun _ => Eventually.of_forall fun _ => continuous_zeroPathJ) φ L hconv

end Examples

end EmpiricalProcess
