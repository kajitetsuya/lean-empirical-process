/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodMartingaleJumps
import EmpiricalProcess.Weak.SkorokhodHalfLineCriteria

/-!
# Theorem 1.14.29: tightness of semimartingales

van der Vaart and Wellner (2023), §1.14.2.4, pp. 105–107: **Theorem 1.14.29** (tightness of
semimartingales through their characteristics), in the form of its proof: a decomposition of
`Xₙ` into a locally square-integrable martingale, a drift with dominated increments and a
"big-jump" remainder that is uniformly small on compacta.

## Main declarations

* `asymptoticallyTight_skorokhodHalfLine_of_increment_bound_drift`: the proof of
  Theorem 1.14.27 from an increment bound with a drift term.
* `asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift`: if
  `Xₙ − Xₙ(0) = Mₙ + Bₙ` with `Mₙ` locally square-integrable with compensator `Vₙ`, and the
  increments of `Vₙ` and the absolute increments of `Bₙ` are bounded by those of a nondecreasing
  `Aₙ` that is asymptotically tight with continuous limit points (modulus form), then `Xₙ` is
  asymptotically tight in `D[0, ∞)`; `..._limitPoints` in the book's form.
* `halfLineModulus_le_add_of_dist_le`: the modulus `w'_{∞, T}` moves by at most `2 c` under a
  perturbation of size `c` on `[0, T + 2δ]`.
* `asymptoticallyTight_skorokhodHalfLine_of_forall_approx`: `Xₙ` is asymptotically tight if for
  every `T, ε, η` it is, outside probability `η` (asymptotically), uniformly within `ε` on `[0, T]`
  of an asymptotically tight sequence.
* `asymptoticallyTight_skorokhodHalfLine_of_semimartingale_decomposition`: **Theorem 1.14.29**
  in decomposition form: for every truncation level `K`, `Xₙ = Xₙ(0) + M_{n,K} + B_{n,K} +
  (big jumps)`, with `⟨M_{n,K}⟩` and `B_{n,K}` dominated by `c_K Aₙ`.
* `asymptoticallyTight_skorokhodHalfLine_of_counting_compensator`: point processes (and more
  generally `Xₙ = Xₙ(0) + Mₙ + Λₙ` with `⟨Mₙ⟩ = Λₙ`) with continuous compensators `Λₙ` that are
  asymptotically tight with continuous limit points are asymptotically tight.

## Conventions and deviations

* **Characteristics.** The book states Theorem 1.14.29 for the characteristic triplet
  `(B, ⟨X^c⟩, ν)` of a semimartingale, through the jump measure `μ^X`, its compensator `ν^X` and
  the canonical decomposition `X = X(0) + X^c + h ∗ (μ^X − ν^X) + h̄ ∗ μ^X + B^X` (Jacod and
  Shiryaev (1987), II.2.34). Random measures, their compensators and the canonical decomposition
  are not formalized. The theorem here takes as hypotheses the properties of the decomposition
  that the book's proof derives from them (pp. 106–107): for every truncation level `K`,
  `Xₙ = Xₙ(0) + M_{n,K} + B_{n,K} + h̄_K ∗ μₙ`, where `M_{n,K} = X^c_n + h_K ∗ (μₙ − νₙ)` is a
  locally square-integrable martingale whose predictable quadratic variation (the modified second
  characteristic, Jacod and Shiryaev (1987), II.2.17) and the predictable drift `B_{n,K}` have
  increments bounded by those of `c_K Aₙ`, and `sup_{t ≤ T} |h̄_K ∗ μₙ(t)| → 0` in probability as
  `n → ∞` followed by `K → ∞` (the book's Lenglart argument from `νₙ([0, T] × {|y| > K}) → 0`;
  its abstract step, for a counting process and its compensator, is
  `measure_one_le_le_of_compensator`).
  The last condition is weakened to: for every `T, ε, η` some `K` has
  `limsup_n P(sup_{t ≤ T} |Xₙ(t) − Y_{n,K}(t)| > ε) < η`.
* **The book's final step** (Prohorov, a diagonal argument, and continuity of addition at
  continuous summands) is replaced by the modulus criterion of Theorem 1.14.17
  (`asymptoticallyTight_skorokhodHalfLine_iff_halfLineModulus`) and
  `halfLineModulus_le_add_of_dist_le`. The drift `B_{n,K}` is handled together with the
  martingale through Aldous's condition, so the continuity of the limit points of `B_{n,K}`, used
  by the book for the continuity of addition, is not needed.
* Predictability of the predictable quadratic variations enters as level announceability
  (`IsLevelAnnounceable`), as in `EmpiricalProcess.Weak.SkorokhodMartingaleJumps`; `Xₙ(0) = 0`
  is weakened to asymptotic tightness of `Xₙ(0)`; the limit-point hypothesis on `Aₙ` is in modulus
  form, with `..._limitPoints` taking the book's form.
* **Non-vacuity**: counting processes with a jump at an exponential time and their random,
  continuous compensators, in `EmpiricalProcess.Weak.SkorokhodExponentialJump`, exercise
  `asymptoticallyTight_skorokhodHalfLine_of_counting_compensator` and
  `asymptoticallyTight_skorokhodHalfLine_of_semimartingale_decomposition` (hence the drift and
  approximation theorems); the `_limitPoints` forms are exercised there on a degenerate example.
* **Misprints in the proof of Theorem 1.14.29** (p. 106): "`G̃_{n,K}` Lenglart-dominates
  `G_{n,L}`" should read `G_{n,K}`; `P(sup_{0<t≤T} |ΔXₙ(t)| > K) = P(G_{n,K}(T) > 1)` should read
  `P(G_{n,K}(T) ≥ 1)` (`G_{n,K}` counts the jumps bigger than `K`); on p. 107 the modified second
  characteristic of `M_{n,K}` involves the jumps of `B_{n,K}`, not of `Bₙ`; also on p. 107,
  in "the special semimartingale `Xₙ − h̄ ∗ μ^X`" the function `h̄` should be `h̄_K`, and
  "de decomposed" should read "be decomposed".
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Theorem 1.14.27 with a drift term -/

section Drift

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℝ≥0 (m n)}
  {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}

/-- **The proof of Theorem 1.14.27 with a drift** (p. 104): as
`asymptoticallyTight_skorokhodHalfLine_of_increment_bound`, with the increment bound
`P(|Xₙ(κ') − Xₙ(κ)| > r) ≤ η / r² + P(Aₙ(κ') − Aₙ(κ) ≥ η / 4) + P(Aₙ(κ') − Aₙ(κ) ≥ r / 4)` at
stopping times `κ ≤ κ'` with finitely many values. The last term accounts for a drift whose
increments are bounded by those of `Aₙ`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_increment_bound_drift
    (hXa : ∀ n, StronglyAdapted (ℱ n) fun t ω => X n ω t)
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hkey : ∀ n (κ κ' : Ω n → ℝ≥0), IsFiniteStoppingTime (ℱ n) κ →
      IsFiniteStoppingTime (ℱ n) κ' → (∀ ω, κ ω ≤ κ' ω) → ∀ r η : ℝ, 0 < r → 0 < η →
      μ n {ω | r < |X n ω (κ' ω) - X n ω (κ ω)|} ≤ ENNReal.ofReal (η / r ^ 2) +
        μ n {ω | η / 4 ≤ A n ω (κ' ω) - A n ω (κ ω)} +
        μ n {ω | r / 4 ≤ A n ω (κ' ω) - A n ω (κ ω)})
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0)
    (hAt : ∀ t, AsymptoticallyTight μ (fun n ω => A n ω t) atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  have hXmeas : ∀ n t, Measurable fun ω => X n ω t := fun n t =>
    (hXa n t).measurable.mono ((ℱ n).le t) le_rfl
  have hconst : ∀ n (c : ℝ≥0), IsFiniteStoppingTime (ℱ n) (fun _ : Ω n => c) :=
    fun n c => isFiniteStoppingTime_const c
  refine asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes hXmeas dense_univ
    (fun t _ => ?_) fun c τ hτ δ hδ0 hδa hδ r hr => ?_
  · -- tightness of the marginals
    refine asymptoticallyTight_of_forall_limsup_lt_abs_le fun ε hε => ?_
    obtain ⟨R₀, hR₀⟩ := hX0.exists_limsup_norm_gt_le (show 0 < ε / 4 by positivity)
    obtain ⟨R, hR⟩ := (hAt t).exists_limsup_norm_gt_le (show 0 < ε / 4 by positivity)
    set a : ℝ := max R 0 + 1 with ha
    have ha0 : 0 < a := by positivity
    have hRa : R < a := by have := le_max_left R 0; linarith
    set η : ℝ := 4 * a with hη
    have hη0 : 0 < η := by positivity
    set r : ℝ := max (Real.sqrt (4 * η / ε)) (4 * a) with hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hηr : η / r ^ 2 ≤ ε / 4 := by
      have h1 : Real.sqrt (4 * η / ε) ≤ r := le_max_left _ _
      have h2 : 4 * η / ε ≤ r ^ 2 := by
        calc 4 * η / ε = Real.sqrt (4 * η / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h2
      nlinarith
    have hra : a ≤ r / 4 := by have := le_max_right (Real.sqrt (4 * η / ε)) (4 * a); linarith
    refine ⟨max R₀ 0 + r, ?_⟩
    have hbound : ∀ n, μ n {ω | max R₀ 0 + r < |X n ω t|} ≤
        μ n {ω | R₀ < ‖X n ω 0‖} + (ENNReal.ofReal (ε / 4) +
          (μ n {ω | R < ‖A n ω t‖} + μ n {ω | R < ‖A n ω t‖})) := fun n => by
      have h := hkey n (fun _ => 0) (fun _ => t) (hconst n 0) (hconst n t) (fun _ => zero_le)
        r η hr0 hη0
      have hA1 : μ n {ω | η / 4 ≤ A n ω t - A n ω 0} ≤ μ n {ω | R < ‖A n ω t‖} := by
        refine measure_mono_ae ?_
        filter_upwards [hA0 n] with ω hω hmem
        simp only [hω, sub_zero, Real.norm_eq_abs] at hmem ⊢
        have : η / 4 = a := by rw [hη]; ring
        linarith [le_abs_self (A n ω t)]
      have hA2 : μ n {ω | r / 4 ≤ A n ω t - A n ω 0} ≤ μ n {ω | R < ‖A n ω t‖} := by
        refine measure_mono_ae ?_
        filter_upwards [hA0 n] with ω hω hmem
        simp only [hω, sub_zero, Real.norm_eq_abs] at hmem ⊢
        linarith [le_abs_self (A n ω t)]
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
        _ ≤ μ n {ω | R₀ < ‖X n ω 0‖} + (ENNReal.ofReal (ε / 4) +
            (μ n {ω | R < ‖A n ω t‖} + μ n {ω | R < ‖A n ω t‖})) := by
            refine add_le_add le_rfl (h.trans ?_)
            rw [add_assoc]
            exact add_le_add (ENNReal.ofReal_le_ofReal hηr) (add_le_add hA1 hA2)
    calc limsup (fun n => μ n {ω | max R₀ 0 + r < |X n ω t|}) atTop
        ≤ limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖} + (ENNReal.ofReal (ε / 4) +
            (μ n {ω | R < ‖A n ω t‖} + μ n {ω | R < ‖A n ω t‖}))) atTop :=
          limsup_mono_ennreal hbound
      _ ≤ limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖}) atTop +
            limsup (fun n => ENNReal.ofReal (ε / 4) +
              (μ n {ω | R < ‖A n ω t‖} + μ n {ω | R < ‖A n ω t‖})) atTop :=
          limsup_add_le_ennreal _ _
      _ = limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖}) atTop + (ENNReal.ofReal (ε / 4) +
            limsup (fun n => μ n {ω | R < ‖A n ω t‖} + μ n {ω | R < ‖A n ω t‖}) atTop) := by
          rw [limsup_const_add atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
      _ ≤ limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖}) atTop + (ENNReal.ofReal (ε / 4) +
            (limsup (fun n => μ n {ω | R < ‖A n ω t‖}) atTop +
              limsup (fun n => μ n {ω | R < ‖A n ω t‖}) atTop)) :=
          add_le_add le_rfl (add_le_add le_rfl (limsup_add_le_ennreal _ _))
      _ ≤ ENNReal.ofReal (ε / 4) + (ENNReal.ofReal (ε / 4) +
            (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4))) :=
          add_le_add hR₀ (add_le_add le_rfl (add_le_add hR hR))
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · -- Aldous's condition
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with hεt | hεt
    · exact Eventually.of_forall fun _ => hεt ▸ le_top
    have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    set e := ε.toReal with he_def
    set η : ℝ := r ^ 2 * e / 3 with hη
    have hη0 : 0 < η := by positivity
    have hηr : η / r ^ 2 = e / 3 := by rw [hη]; field_simp
    set θ : ℝ := min (η / 4) (r / 4) / 2 with hθ
    have hθ0 : 0 < θ := by positivity
    have hθη : θ < η / 4 := by
      have := min_le_left (η / 4) (r / 4); rw [hθ]; linarith
    have hθr : θ < r / 4 := by
      have := min_le_right (η / 4) (r / 4); rw [hθ]; linarith
    set T : ℝ≥0 := Real.toNNReal (c + δ 0) with hT
    have hev := ENNReal.tendsto_nhds_zero.1 (hAc T θ hθ0 δ hδ)
      (ENNReal.ofReal (e / 3)) (ENNReal.ofReal_pos.2 (by positivity))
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
    set S := {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
      θ < |A n ω s - A n ω t|} with hS
    have hsub : ∀ b : ℝ, θ < b → {ω | b ≤ A n ω (Real.toNNReal (τ n ω + δ n)) -
        A n ω (Real.toNNReal (τ n ω + 0))} ⊆ S := fun b hb ω hmem => by
      refine ⟨Real.toNNReal (τ n ω + δ n), Real.toNNReal (τ n ω + 0), hK ω,
        (hle ω).trans (hK ω), ?_, ?_⟩
      · rw [Real.coe_toNNReal _ (by linarith [hτ0 ω, hδ0 n]),
          Real.coe_toNNReal _ (by linarith [hτ0 ω]), add_zero, add_sub_cancel_left,
          abs_of_pos (hδ0 n)]
      · exact lt_of_lt_of_le hb ((show b ≤ _ from hmem).trans (le_abs_self _))
    calc μ n {ω | r < dist (X n ω (Real.toNNReal (τ n ω + δ n)))
            (X n ω (Real.toNNReal (τ n ω)))}
        ≤ μ n {ω | r < |X n ω (Real.toNNReal (τ n ω + δ n)) -
            X n ω (Real.toNNReal (τ n ω + 0))|} := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_ofPred_eq, Real.dist_eq, add_zero] at hω ⊢
          exact hω
      _ ≤ ENNReal.ofReal (e / 3) + μ n S + μ n S :=
          h.trans (add_le_add (add_le_add le_rfl (measure_mono (hsub _ hθη)))
            (measure_mono (hsub _ hθr)))
      _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) :=
          add_le_add (add_le_add le_rfl hn) hn
      _ = ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          rw [show e / 3 + e / 3 + e / 3 = e by ring, ENNReal.ofReal_toReal hεt]

/-- **Theorem 1.14.27 with a drift**, the case `K = ∞` of the proof of Theorem 1.14.29
(pp. 106–107): let `Xₙ` be maps into `D[0, ∞)` with coordinate processes adapted to filtrations
`ℱₙ` and `Xₙ(0)` asymptotically tight, and suppose that almost surely
`Xₙ(t) − Xₙ(0) = (Mₙ(t) − Mₙ(0)) + (Bₙ(t) − Bₙ(0))` for all `t`, where `(Mₙ, Vₙ)` is locally a
square-integrable martingale with a nondecreasing, level-announceable compensator
(`Locally (IsSqIntegrableCompensated ...)`, the book's "locally square-integrable martingale
with predictable quadratic variation `Vₙ`"), and the increments of `Vₙ` and the absolute
increments of the drift `Bₙ` are almost surely bounded by those of `Aₙ`:
`Vₙ(t) − Vₙ(s) ≤ Aₙ(t) − Aₙ(s)` and `|Bₙ(t) − Bₙ(s)| ≤ Aₙ(t) − Aₙ(s)` for `s ≤ t`. If
`Aₙ(0) = 0`, the marginals `Aₙ(t)` are asymptotically tight and the modulus of continuity of `Aₙ`
on every `[0, T]` tends to zero in probability along every `δₙ → 0`, then `Xₙ` is asymptotically
tight in `D[0, ∞)`.

No adaptedness, predictability or bounded variation of `Bₙ` is assumed: only the domination of
its increments. Lenglart's inequality for `Mₙ` (`measure_lt_abs_sub_le_of_locally`) and the
domination give the increment bound of
`asymptoticallyTight_skorokhodHalfLine_of_increment_bound_drift`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift
    (hXa : ∀ n, StronglyAdapted (ℱ n) fun t ω => X n ω t)
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop) {M V B A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hdec : ∀ n, ∀ᵐ ω ∂μ n, ∀ t,
      X n ω t - X n ω 0 = (M n ω t - M n ω 0) + (B n ω t - B n ω 0))
    (hloc : ∀ n, Locally (IsSqIntegrableCompensated (ℱ n) (μ n)) (ℱ n)
      (fun t ω => (M n ω t, V n ω t)) (μ n))
    (hV : ∀ n, ∀ᵐ ω ∂μ n, ∀ s t, s ≤ t → V n ω t - V n ω s ≤ A n ω t - A n ω s)
    (hB : ∀ n, ∀ᵐ ω ∂μ n, ∀ s t, s ≤ t → |B n ω t - B n ω s| ≤ A n ω t - A n ω s)
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0)
    (hAt : ∀ t, AsymptoticallyTight μ (fun n ω => A n ω t) atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_increment_bound_drift hXa hX0
    (fun n κ κ' hκ hκ' hle r η hr hη => ?_) hA0 hAt hAc
  have hM := measure_lt_abs_sub_le_of_locally (X := fun t ω => M n ω t)
    (A := fun t ω => V n ω t) (hloc n) hκ hκ' hle (show 0 < r / 2 by positivity)
    (show 0 < η / 4 by positivity)
  have hrη : η / 4 / (r / 2) ^ 2 = η / r ^ 2 := by field_simp; ring
  rw [hrη] at hM
  have h1 : μ n {ω | r < |X n ω (κ' ω) - X n ω (κ ω)|} ≤
      μ n {ω | r / 2 < |M n ω (κ' ω) - M n ω (κ ω)|} +
        μ n {ω | r / 4 ≤ A n ω (κ' ω) - A n ω (κ ω)} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hdec n, hB n] with ω hω hωB hmem
    simp only [mem_ofPred_eq, mem_union] at hmem ⊢
    have hX : X n ω (κ' ω) - X n ω (κ ω) =
        (M n ω (κ' ω) - M n ω (κ ω)) + (B n ω (κ' ω) - B n ω (κ ω)) := by
      have h1 := hω (κ' ω)
      have h2 := hω (κ ω)
      linarith
    have hBk := hωB _ _ (hle ω)
    by_contra hcon
    push Not at hcon
    rw [hX] at hmem
    have := abs_add_le (M n ω (κ' ω) - M n ω (κ ω)) (B n ω (κ' ω) - B n ω (κ ω))
    linarith [hcon.1, hcon.2]
  have h2 : μ n {ω | η / 4 ≤ V n ω (κ' ω) - V n ω (κ ω)} ≤
      μ n {ω | η / 4 ≤ A n ω (κ' ω) - A n ω (κ ω)} := by
    refine measure_mono_ae ?_
    filter_upwards [hV n] with ω hω hmem
    exact (show η / 4 ≤ _ from hmem).trans (hω _ _ (hle ω))
  calc μ n {ω | r < |X n ω (κ' ω) - X n ω (κ ω)|}
      ≤ μ n {ω | r / 2 < |M n ω (κ' ω) - M n ω (κ ω)|} +
          μ n {ω | r / 4 ≤ A n ω (κ' ω) - A n ω (κ ω)} := h1
    _ ≤ ENNReal.ofReal (η / r ^ 2) + μ n {ω | η / 4 ≤ A n ω (κ' ω) - A n ω (κ ω)} +
          μ n {ω | r / 4 ≤ A n ω (κ' ω) - A n ω (κ ω)} :=
        add_le_add (hM.trans (add_le_add le_rfl h2)) le_rfl

variable [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]

/-- **Theorem 1.14.27 with a drift**, with the dominating process in the book's form: `Aₙ` are
maps into `D[0, ∞)` with measurable coordinates, asymptotically tight, and all their weak limit
points are concentrated on continuous paths. The other hypotheses are those of
`asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift_limitPoints
    (hXa : ∀ n, StronglyAdapted (ℱ n) fun t ω => X n ω t)
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop) {M V B : ∀ n, Ω n → ℝ≥0 → ℝ}
    {A : ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hdec : ∀ n, ∀ᵐ ω ∂μ n, ∀ t,
      X n ω t - X n ω 0 = (M n ω t - M n ω 0) + (B n ω t - B n ω 0))
    (hloc : ∀ n, Locally (IsSqIntegrableCompensated (ℱ n) (μ n)) (ℱ n)
      (fun t ω => (M n ω t, V n ω t)) (μ n))
    (hV : ∀ n, ∀ᵐ ω ∂μ n, ∀ s t, s ≤ t → V n ω t - V n ω s ≤ A n ω t - A n ω s)
    (hB : ∀ n, ∀ᵐ ω ∂μ n, ∀ s t, s ≤ t → |B n ω t - B n ω s| ≤ A n ω t - A n ω s)
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0) (hAm : ∀ n t, Measurable fun ω => A n ω t)
    (hAtight : AsymptoticallyTight μ A atTop)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure (SkorokhodHalfLine ℝ),
      IsProbabilityMeasure L → WeakConv (fun k => μ (φ k)) (fun k => A (φ k)) atTop L →
        ∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift (A := fun n ω t => A n ω t)
    hXa hX0 hdec hloc hV hB hA0 (fun t => hAtight.apply_skorokhodHalfLine t)
    fun T ε hε δ hδ => by
      simpa only [Real.dist_eq] using
        tendsto_measure_halfLineModulus_of_continuous_limitPoints' hAtight hAm hlim T hε hδ

end Drift

/-! ### Uniform approximation -/

section Approx

variable {E : Type*} [PseudoMetricSpace E]

/-- **The modulus under a small perturbation**: if `d(z(t), w(t)) ≤ c` for `t ≤ T + 2δ`, then
`w'_{∞, T}(z, δ) ≤ w'_{∞, T}(w, δ) + 2c` (`T > 0`, `δ ≥ 0`). A partition for `w` is cut at its
last point before `T` and closed by a point in `[T, T + 2δ]`; the blocks of the new partition are
contained in blocks of the old one and in `[0, T + 2δ)`. -/
theorem halfLineModulus_le_add_of_dist_le {z w : ℝ≥0 → E} {T δ c : ℝ} (hT : 0 < T)
    (hδ : 0 ≤ δ) (hzw : ∀ t : ℝ≥0, (t : ℝ) ≤ T + 2 * δ → dist (z t) (w t) ≤ c) :
    halfLineModulus z T δ ≤ halfLineModulus w T δ + ENNReal.ofReal (2 * c) := by
  classical
  unfold halfLineModulus
  rw [ENNReal.iInf_add]
  refine le_iInf fun P => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hP => ?_
  obtain ⟨h0, ⟨pl, hpl, hTpl⟩, huniq, hsp⟩ := hP
  set P' : Finset ℝ≥0 := P.filter fun p : ℝ≥0 => (p : ℝ) < T with hP'
  have hP'ne : P'.Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, by simpa using hT⟩⟩
  set pp := P'.max' hP'ne with hpp
  have hppm := Finset.mem_filter.1 (P'.max'_mem hP'ne)
  have hppT : (pp : ℝ) < T := hppm.2
  have hlepp : ∀ p ∈ P', p ≤ pp := fun p hp => P'.le_max' p hp
  set q : ℝ≥0 := min pl (Real.toNNReal (max T ((pp : ℝ) + 2 * δ))) with hq
  have hqT : T ≤ (q : ℝ) := by
    rw [hq, NNReal.coe_min, Real.coe_toNNReal _ (le_max_of_le_left hT.le)]
    exact le_min hTpl (le_max_left _ _)
  have hqle : (q : ℝ) ≤ T + 2 * δ := by
    rw [hq, NNReal.coe_min, Real.coe_toNNReal _ (le_max_of_le_left hT.le)]
    exact (min_le_right _ _).trans (max_le (by linarith) (by linarith))
  have hpppl : pp < pl := by
    have : (pp : ℝ) < pl := lt_of_lt_of_le hppT hTpl
    exact_mod_cast this
  have hqsp : (pp : ℝ) + δ < q := by
    rw [hq, NNReal.coe_min, Real.coe_toNNReal _ (le_max_of_le_left hT.le)]
    refine lt_min (hsp _ hppm.1 _ hpl hpppl) ?_
    rcases eq_or_lt_of_le hδ with h | h
    · rw [← h]; simp only [add_zero, mul_zero]; exact lt_max_of_lt_left hppT
    · exact lt_max_of_lt_right (by linarith)
  set Q := insert q P' with hQ
  have hQP' : ∀ p ∈ Q, p ≠ q → p ∈ P' := fun p hp hpq => by
    rcases Finset.mem_insert.1 hp with h | h
    · exact absurd h hpq
    · exact h
  have hQpart : IsHalfLinePartition T δ Q := by
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h0, by simpa using hT⟩),
      ⟨q, Finset.mem_insert_self _ _, hqT⟩, fun p hp p' hp' hTp hTp' => ?_,
      fun p hp p' hp' hpp' => ?_⟩
    · have hpq : p = q := by
        by_contra hne
        exact absurd hTp (not_le.2 (Finset.mem_filter.1 (hQP' p hp hne)).2)
      have hp'q : p' = q := by
        by_contra hne
        exact absurd hTp' (not_le.2 (Finset.mem_filter.1 (hQP' p' hp' hne)).2)
      rw [hpq, hp'q]
    · by_cases hp'q : p' = q
      · have hpq : p ≠ q := fun h => (hpp'.ne (h.trans hp'q.symm))
        have hpP' := hQP' p hp hpq
        rw [hp'q]
        have := hlepp p hpP'
        have : (p : ℝ) ≤ pp := by exact_mod_cast this
        linarith
      · have hpq : p ≠ q := by
          intro h
          have h' := (Finset.mem_filter.1 (hQP' p' hp' hp'q)).2
          have : (q : ℝ) < p' := by rw [← h]; exact_mod_cast hpp'
          linarith
        exact hsp _ (Finset.mem_filter.1 (hQP' p hp hpq)).1 _
          (Finset.mem_filter.1 (hQP' p' hp' hp'q)).1 hpp'
  refine (halfLineModulus_le hQpart).trans ?_
  unfold halfLineBlockOsc
  refine iSup₂_le fun p hp => iSup₂_le fun t ⟨hpt, hnext, hlast⟩ => ?_
  obtain ⟨q', hq', htq'⟩ := hlast
  -- `p ≠ q`: no point of `Q` lies after `q`
  have hpq : p ≠ q := by
    rintro rfl
    have hq'q : q' = q := by
      by_contra hne
      have h' := (Finset.mem_filter.1 (hQP' q' hq' hne)).2
      have : (q : ℝ) < q' := by exact_mod_cast hpt.trans_lt htq'
      linarith
    rw [hq'q] at htq'
    exact absurd hpt (not_le.2 htq')
  have hpP' := Finset.mem_filter.1 (hQP' p hp hpq)
  have hpqlt : p < q := by
    have : (p : ℝ) < q := lt_of_lt_of_le hpP'.2 hqT
    exact_mod_cast this
  have htq : t < q := hnext q (Finset.mem_insert_self _ _) hpqlt
  have htT : (t : ℝ) ≤ T + 2 * δ := by
    have : (t : ℝ) < q := by exact_mod_cast htq
    linarith
  have hpT : (p : ℝ) ≤ T + 2 * δ := by
    have : (p : ℝ) ≤ t := by exact_mod_cast hpt
    linarith
  -- `t` lies in the block of `p` in `P`
  have hblock : edist (w t) (w p) ≤ halfLineBlockOsc w P := by
    refine edist_le_halfLineBlockOsc hpP'.1 hpt (fun r hr hpr => ?_) ⟨pl, hpl, ?_⟩
    · by_cases hrT : (r : ℝ) < T
      · exact hnext r (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hr, hrT⟩)) hpr
      · have hrpl : r = pl := huniq r hr pl hpl (not_lt.1 hrT) hTpl
        rw [hrpl]
        exact htq.trans_le (min_le_left _ _)
    · exact htq.trans_le (min_le_left _ _)
  calc edist (z t) (z p) ≤ edist (z t) (w t) + edist (w t) (w p) + edist (w p) (z p) :=
        edist_triangle4 _ _ _ _
    _ ≤ ENNReal.ofReal c + halfLineBlockOsc w P + ENNReal.ofReal c := by
        refine add_le_add (add_le_add ?_ hblock) ?_
        · rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hzw t htT)
        · rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal (hzw p hpT)
    _ = halfLineBlockOsc w P + ENNReal.ofReal (2 * c) := by
        rcases le_or_gt 0 c with hc | hc
        · rw [two_mul, ENNReal.ofReal_add hc hc]; ring
        · have : ENNReal.ofReal c = 0 := ENNReal.ofReal_eq_zero.2 hc.le
          rw [this, ENNReal.ofReal_eq_zero.2 (by linarith)]; ring

end Approx

section ApproxTheorem

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

/-- **Tightness by uniform approximation** (the last step of the proof of Theorem 1.14.29,
p. 107): let `Xᵢ` be maps into `D[0, ∞)` (real values), and suppose that for every `T`, `ε > 0`
and `η > 0` there is an index `K` such that `Xᵢ` is uniformly within `ε` on `[0, T]` of `Y_{K,i}`
outside an event of asymptotic outer probability less than `η`, where each `(Y_{K,i})ᵢ` is
asymptotically tight. Then `Xᵢ` is asymptotically tight.

The book's argument (Prohorov's theorem, a diagonal argument, and continuity of addition at
continuous summands) requires the approximation `Y_{K,i}` to be a sum whose second summand has
continuous limit points. Here the proof is through the modulus criterion of Theorem 1.14.17
(`asymptoticallyTight_skorokhodHalfLine_iff_halfLineModulus`) and
`halfLineModulus_le_add_of_dist_le`, which needs no such structure. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_forall_approx {κ : Type*}
    {X : ∀ i, Ω i → SkorokhodHalfLine ℝ} {Y : κ → ∀ i, Ω i → SkorokhodHalfLine ℝ}
    (hY : ∀ K, AsymptoticallyTight μ (Y K) l)
    (happrox : ∀ T ε η : ℝ, 0 < ε → 0 < η → ∃ K, limsup (fun i => μ i {ω | ∃ t : ℝ≥0,
      (t : ℝ) ≤ T ∧ ε < |X i ω t - Y K i ω t|}) l < ENNReal.ofReal η) :
    AsymptoticallyTight μ X l := by
  refine asymptoticallyTight_skorokhodHalfLine_of_halfLineModulus dense_univ (fun t _ => ?_) ?_
  · refine asymptoticallyTight_of_forall_limsup_lt_abs_le fun ε hε => ?_
    obtain ⟨K, hK⟩ := happrox t 1 (ε / 2) one_pos (by positivity)
    obtain ⟨R, hR⟩ := ((hY K).apply_skorokhodHalfLine t).exists_limsup_norm_gt_le
      (show 0 < ε / 2 by positivity)
    refine ⟨R + 1, ?_⟩
    have hsub : ∀ i, {ω | R + 1 < |X i ω t|} ⊆ {ω | R < ‖Y K i ω t‖} ∪
        {ω | ∃ s : ℝ≥0, (s : ℝ) ≤ t ∧ 1 < |X i ω s - Y K i ω s|} := fun i ω hω => by
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt,
        Real.norm_eq_abs] at hω hcon
      have h1 := hcon.2 t le_rfl
      have h2 := abs_sub_abs_le_abs_sub (X i ω t) (Y K i ω t)
      linarith [hcon.1]
    calc limsup (fun i => μ i {ω | R + 1 < |X i ω t|}) l
        ≤ limsup (fun i => μ i {ω | R < ‖Y K i ω t‖} +
            μ i {ω | ∃ s : ℝ≥0, (s : ℝ) ≤ t ∧ 1 < |X i ω s - Y K i ω s|}) l :=
          limsup_mono_ennreal fun i => (measure_mono (hsub i)).trans (measure_union_le _ _)
      _ ≤ limsup (fun i => μ i {ω | R < ‖Y K i ω t‖}) l + limsup (fun i =>
            μ i {ω | ∃ s : ℝ≥0, (s : ℝ) ≤ t ∧ 1 < |X i ω s - Y K i ω s|}) l :=
          limsup_add_le_ennreal _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hR hK.le
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · intro T hT ε η hε hη
    obtain ⟨K, hK⟩ := happrox (T + 2) (ε / 4) (η / 2) (by positivity) (by positivity)
    obtain ⟨_, _, _, hwY⟩ := asymptoticallyTight_skorokhodHalfLine_iff_halfLineModulus.1 (hY K)
    obtain ⟨δ, hδ, hδY⟩ := hwY T hT (ε / 2) (η / 2) (by positivity) (by positivity)
    refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
    have hsub : ∀ i, {ω | ENNReal.ofReal ε < halfLineModulus (X i ω) T (min δ 1)} ⊆
        {ω | ENNReal.ofReal (ε / 2) < halfLineModulus (Y K i ω) T δ} ∪
          {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T + 2 ∧ ε / 4 < |X i ω t - Y K i ω t|} := fun i ω hω => by
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hω hcon
      have hle := halfLineModulus_le_add_of_dist_le (z := X i ω) (w := Y K i ω) (c := ε / 4) hT
        (le_min hδ.le zero_le_one) fun t ht => by
          rw [Real.dist_eq]
          refine hcon.2 t ?_
          have := min_le_right δ 1
          linarith
      have hmono := halfLineModulus_mono (Y K i ω) T (min_le_left δ 1)
      have : halfLineModulus (X i ω) T (min δ 1) ≤ ENNReal.ofReal ε := by
        calc halfLineModulus (X i ω) T (min δ 1)
            ≤ halfLineModulus (Y K i ω) T (min δ 1) + ENNReal.ofReal (2 * (ε / 4)) := hle
          _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
              refine add_le_add (hmono.trans hcon.1) (le_of_eq ?_)
              congr 1; ring
          _ = ENNReal.ofReal ε := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact absurd hω (not_lt.2 this)
    calc limsup (fun i => μ i {ω | ENNReal.ofReal ε < halfLineModulus (X i ω) T (min δ 1)}) l
        ≤ limsup (fun i => μ i {ω | ENNReal.ofReal (ε / 2) < halfLineModulus (Y K i ω) T δ} +
            μ i {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T + 2 ∧ ε / 4 < |X i ω t - Y K i ω t|}) l :=
          limsup_mono_ennreal fun i => (measure_mono (hsub i)).trans (measure_union_le _ _)
      _ ≤ limsup (fun i => μ i {ω | ENNReal.ofReal (ε / 2) < halfLineModulus (Y K i ω) T δ}) l +
            limsup (fun i => μ i {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T + 2 ∧
              ε / 4 < |X i ω t - Y K i ω t|}) l :=
          limsup_add_le_ennreal _ _
      _ < ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := ENNReal.add_lt_add hδY hK
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- A real sequence that agrees almost surely with an asymptotically tight one, multiplied by a
constant, is asymptotically tight. -/
theorem asymptoticallyTight_of_ae_eq_const_mul {Y Z : ∀ i, Ω i → ℝ}
    (hZ : AsymptoticallyTight μ Z l) (c : ℝ) (hYZ : ∀ i, ∀ᵐ ω ∂μ i, Y i ω = c * Z i ω) :
    AsymptoticallyTight μ Y l := by
  refine asymptoticallyTight_of_forall_limsup_lt_abs_le fun ε hε => ?_
  obtain ⟨R, hR⟩ := hZ.exists_limsup_norm_gt_le hε
  refine ⟨(|c| + 1) * max R 0, (limsup_mono_ennreal fun i => measure_mono_ae ?_).trans hR⟩
  filter_upwards [hYZ i] with ω hω hmem
  simp only [hω, abs_mul, Real.norm_eq_abs] at hmem ⊢
  by_contra hcon
  push Not at hcon
  have h1 : |c| * |Z i ω| ≤ (|c| + 1) * max R 0 :=
    mul_le_mul (by linarith) (hcon.trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  linarith

end ApproxTheorem

/-! ### The big-jump step: counting processes with small compensators -/

section BigJumps

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 m0}

/-- **Lenglart's inequality for a counting process and its compensator** (the big-jump step of
the proof of Theorem 1.14.29, p. 106): let `G` be a nonnegative adapted process with `G(0) = 0`
(for instance the number of jumps bigger than `K`) and `G̃` an almost surely nondecreasing,
level-announceable process with `G̃(0) = 0` (its compensator) such that `G − G̃` is a martingale.
Then `P(G(T) ≥ 1) ≤ η + P(G̃(T) ≥ η)` for every `T` and `η > 0`. By optional sampling `G̃`
Lenglart-dominates `G`, and `measure_exists_mem_le_le_of_isLevelAnnounceable` applies with
`ε = 1`. -/
theorem measure_one_le_le_of_compensator {G G' : ℝ≥0 → Ω → ℝ}
    (hM : Martingale (fun t ω => G t ω - G' t ω) ℱ μ) (hGa : StronglyAdapted ℱ G)
    (hGi : ∀ t, Integrable (G t) μ) (hG'i : ∀ t, Integrable (G' t) μ)
    (hG0 : ∀ t ω, 0 ≤ G t ω) (hGzero : ∀ ω, G 0 ω = 0) (hG'zero : ∀ ω, G' 0 ω = 0)
    (hG'm : ∀ᵐ ω ∂μ, Monotone fun t => G' t ω) (hann : IsLevelAnnounceable ℱ μ G')
    (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    μ {ω | 1 ≤ G T ω} ≤ ENNReal.ofReal η + μ {ω | η ≤ G' T ω} := by
  have h := measure_exists_mem_le_le_of_isLevelAnnounceable (μ := μ) (Z := G) (A := G')
    (σ := fun _ => 0) (τ := fun _ => T) (isFiniteStoppingTime_const 0)
    (isFiniteStoppingTime_const T) (fun _ => zero_le)
    (fun t ε => by
      simp only [zero_le, true_and]
      exact measurableSet_le measurable_const ((hGa t).measurable))
    (fun κ hκ _ hκT => ?_) hG'm hann (by simpa [hG'zero] using hG'i T) {T} one_pos hη
  · calc μ {ω | 1 ≤ G T ω}
        ≤ μ {ω | ∃ t ∈ ({T} : Finset ℝ≥0), (0 : ℝ≥0) ≤ t ∧ t ≤ T ∧ 1 ≤ G t ω} :=
          measure_mono fun ω hω => ⟨T, Finset.mem_singleton_self T, zero_le, le_rfl, hω⟩
      _ ≤ _ := h
      _ = ENNReal.ofReal η + μ {ω | η ≤ G' T ω} := by simp [hG'zero]
  · have h0 : IsFiniteStoppingTime ℱ (fun _ : Ω => (0 : ℝ≥0)) := isFiniteStoppingTime_const 0
    have hopt := (integral_apply_eq_of_martingale hM h0.1 hκ.1 h0.2 hκ.2 (fun _ => zero_le)
      hκT).2
    simp only [hGzero, hG'zero, sub_zero, integral_zero] at hopt
    have hGκ : Integrable (fun ω => G (κ ω) ω) μ :=
      integrable_apply_of_finite_range hGi hκ.1 hκ.2
    have hG'κ : Integrable (fun ω => G' (κ ω) ω) μ :=
      integrable_apply_of_finite_range hG'i hκ.1 hκ.2
    rw [integral_sub hGκ hG'κ, eq_comm, sub_eq_zero] at hopt
    rw [← ofReal_integral_eq_lintegral_ofReal hGκ (Eventually.of_forall fun ω => hG0 _ ω), hopt]
    simp only [hG'zero, sub_zero]
    refine (ofReal_integral_eq_lintegral_ofReal hG'κ ?_).le
    filter_upwards [hG'm] with ω hω
    simpa [hG'zero] using hω (zero_le : (0 : ℝ≥0) ≤ κ ω)

end BigJumps

/-! ### Theorem 1.14.29 -/

section Semimartingale

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℝ≥0 (m n)}
  {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}

/-- **Theorem 1.14.29** (pp. 105–107), in the form of its proof: let `Xₙ` be maps into `D[0, ∞)`
with `Xₙ(0)` asymptotically tight, and let `Aₙ` be processes with `Aₙ(0) = 0`, asymptotically
tight marginals and modulus of continuity on every `[0, T]` tending to zero in probability along
every `δₙ → 0` (the book's `A_{Xₙ}`, asymptotically tight with continuous limit points). Suppose
that for every truncation level `K` (in any index type) there are adapted maps `Y_{K,n}` into
`D[0, ∞)` with, almost surely, `Y_{K,n}(t) = Xₙ(0) + (M_{K,n}(t) − M_{K,n}(0)) + (B_{K,n}(t) −
B_{K,n}(0))` for all `t`, where:

* `(M_{K,n}, V_{K,n})` is locally a square-integrable martingale with a nondecreasing,
  level-announceable compensator (the book's `M_{n,K} = X^c_n + h_K ∗ (μₙ − νₙ)` with its
  predictable quadratic variation, the modified second characteristic);
* the increments of `V_{K,n}` and the absolute increments of the drift `B_{K,n}` (the book's
  `B_{n,K}`) are almost surely bounded by those of `c_K Aₙ`;
* the big-jump remainder `Xₙ − Y_{K,n}` (the book's `h̄_K ∗ μₙ`) is uniformly small on compacta:
  for every `T, ε, η > 0` some `K` has `limsup_n P(sup_{t ≤ T} |Xₙ(t) − Y_{K,n}(t)| > ε) < η`.

Then `Xₙ` is asymptotically tight in `D[0, ∞)`.

The passage from the book's hypotheses on the characteristics `(Bₙ, ⟨X^c_n⟩, νₙ)` to these
properties (the canonical decomposition with truncation `h_K`, the bound on the modified second
characteristic, and Lenglart's inequality for the jumps bigger than `K`) needs jump measures and
their compensators, which are not formalized; see the module docstring. Each `Y_{K,n}` is
asymptotically tight by `asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift` (with the
dominating process `c_K Aₙ`), and `asymptoticallyTight_skorokhodHalfLine_of_forall_approx`
concludes. The book's "`n → ∞` followed by `K → ∞`" is weakened to the existence of one `K` for
each `T, ε, η`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_semimartingale_decomposition {κ : Type*}
    {Y : κ → ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hYa : ∀ K n, StronglyAdapted (ℱ n) fun t ω => Y K n ω t)
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop)
    {M V B : κ → ∀ n, Ω n → ℝ≥0 → ℝ} {A : ∀ n, Ω n → ℝ≥0 → ℝ} {c : κ → ℝ≥0}
    (hY : ∀ K n, ∀ᵐ ω ∂μ n, ∀ t,
      Y K n ω t = X n ω 0 + (M K n ω t - M K n ω 0) + (B K n ω t - B K n ω 0))
    (hloc : ∀ K n, Locally (IsSqIntegrableCompensated (ℱ n) (μ n)) (ℱ n)
      (fun t ω => (M K n ω t, V K n ω t)) (μ n))
    (hV : ∀ K n, ∀ᵐ ω ∂μ n, ∀ s t, s ≤ t →
      V K n ω t - V K n ω s ≤ c K * (A n ω t - A n ω s))
    (hB : ∀ K n, ∀ᵐ ω ∂μ n, ∀ s t, s ≤ t →
      |B K n ω t - B K n ω s| ≤ c K * (A n ω t - A n ω s))
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0)
    (hAt : ∀ t, AsymptoticallyTight μ (fun n ω => A n ω t) atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0))
    (hjump : ∀ T ε η : ℝ, 0 < ε → 0 < η → ∃ K, limsup (fun n => μ n {ω | ∃ t : ℝ≥0,
      (t : ℝ) ≤ T ∧ ε < |X n ω t - Y K n ω t|}) atTop < ENNReal.ofReal η) :
    AsymptoticallyTight μ X atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_forall_approx (fun K => ?_) hjump
  refine asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift (hYa K)
    (asymptoticallyTight_of_ae_eq_const_mul hX0 1 fun n => ?_) (M := M K) (V := V K)
    (B := B K) (A := fun n ω t => (c K : ℝ) * A n ω t) (fun n => ?_) (hloc K)
    (fun n => (hV K n).mono fun _ h s t hst => (h s t hst).trans_eq (mul_sub _ _ _))
    (fun n => (hB K n).mono fun _ h s t hst => (h s t hst).trans_eq (mul_sub _ _ _))
    (fun n => ?_) (fun t => asymptoticallyTight_of_ae_eq_const_mul (hAt t) (c K)
      fun n => Eventually.of_forall fun _ => rfl) fun T ε hε δ hδ => ?_
  · filter_upwards [hY K n] with ω hω
    rw [hω 0]; ring
  · filter_upwards [hY K n] with ω hω t
    rw [hω t, hω 0]; ring
  · filter_upwards [hA0 n] with ω hω
    rw [hω, mul_zero]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hAc T (ε / ((c K : ℝ) + 1)) (by positivity) δ hδ) (fun n => zero_le)
      fun n => measure_mono fun ω ⟨s, t, hs, ht, hst, hlt⟩ => ⟨s, t, hs, ht, hst, ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)] at hlt
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg (A n ω s - A n ω t)]

/-- **Point processes with continuous compensators** (Theorem 1.14.29 for semimartingales
`Xₙ = Xₙ(0) + Mₙ + Λₙ` whose martingale part has predictable quadratic variation `Λₙ`): let
`Xₙ` be adapted maps into `D[0, ∞)` with `Xₙ(0)` asymptotically tight, and let `Λₙ` be adapted
processes with almost surely nondecreasing and continuous paths and `Λₙ(0) = 0`, such that
`Mₙ = Xₙ − Xₙ(0) − Λₙ` is a square-integrable martingale and `Mₙ² − Λₙ` is a martingale. If the
marginals `Λₙ(t)` are asymptotically tight and the modulus of continuity of `Λₙ` on every
`[0, T]` tends to zero in probability along every `δₙ → 0`, then `Xₙ` is asymptotically tight in
`D[0, ∞)`.

For a counting process `Xₙ` with continuous compensator `Λₙ` the martingale `Mₙ = Xₙ − Λₙ` has
jumps of size `1` and predictable quadratic variation `Λₙ`, which is the hypothesis on `Mₙ² − Λₙ`
here. In the book's notation, `B = Λₙ` (for a truncation function with `h(1) = 1`),
`⟨X^c⟩ = 0`, `νₙ(dt, dy) = dΛₙ(t) δ₁(dy)`, so `A_{Xₙ} = 2Λₙ` and `νₙ([0, T] × {|y| > K}) = 0`
for `K ≥ 1`. The proof is the case `K = ∞` of
`asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift`, with `Vₙ = Bₙ = Aₙ = Λₙ`;
level announceability follows from continuity (`isLevelAnnounceable_of_continuous`). -/
theorem asymptoticallyTight_skorokhodHalfLine_of_counting_compensator
    (hXa : ∀ n, StronglyAdapted (ℱ n) fun t ω => X n ω t)
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop) {Λ : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hM : ∀ n, Martingale (fun t ω => X n ω t - X n ω 0 - Λ n ω t) (ℱ n) (μ n))
    (hM2 : ∀ n t, MemLp (fun ω => X n ω t - X n ω 0 - Λ n ω t) 2 (μ n))
    (hMΛ : ∀ n, Martingale (fun t ω => (X n ω t - X n ω 0 - Λ n ω t) ^ 2 - Λ n ω t) (ℱ n)
      (μ n))
    (hΛa : ∀ n, StronglyAdapted (ℱ n) fun t ω => Λ n ω t)
    (hΛ : ∀ n, ∀ᵐ ω ∂μ n, Monotone (Λ n ω) ∧ Continuous (Λ n ω))
    (hΛ0 : ∀ n, ∀ᵐ ω ∂μ n, Λ n ω 0 = 0)
    (hΛt : ∀ t, AsymptoticallyTight μ (fun n ω => Λ n ω t) atTop)
    (hΛc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |Λ n ω s - Λ n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift hXa hX0
    (M := fun n ω t => X n ω t - X n ω 0 - Λ n ω t) (V := Λ) (B := Λ) (A := Λ)
    (fun n => Eventually.of_forall fun ω t => by ring)
    (fun n => Locally.of_prop
      { martingale := hM n
        memLp := hM2 n
        martingale_sq_sub := hMΛ n
        monotone := (hΛ n).mono fun _ h => h.1
        isLevelAnnounceable := isLevelAnnounceable_of_continuous (hΛa n)
          ((hΛ n).mono fun _ h => ⟨h.1, h.2⟩) })
    (fun n => Eventually.of_forall fun _ _ _ _ => le_rfl)
    (fun n => (hΛ n).mono fun _ h s t hst => by
      rw [abs_of_nonneg (sub_nonneg.2 (h.1 hst))])
    hΛ0 hΛt hΛc

variable [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]

/-- **Point processes with continuous compensators**, with the compensators in the book's form:
`Λₙ` are maps into `D[0, ∞)` with measurable coordinates, asymptotically tight, and all their
weak limit points are concentrated on continuous paths. The other hypotheses are those of
`asymptoticallyTight_skorokhodHalfLine_of_counting_compensator`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_counting_compensator_limitPoints
    (hXa : ∀ n, StronglyAdapted (ℱ n) fun t ω => X n ω t)
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop)
    {Λ : ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hM : ∀ n, Martingale (fun t ω => X n ω t - X n ω 0 - Λ n ω t) (ℱ n) (μ n))
    (hM2 : ∀ n t, MemLp (fun ω => X n ω t - X n ω 0 - Λ n ω t) 2 (μ n))
    (hMΛ : ∀ n, Martingale (fun t ω => (X n ω t - X n ω 0 - Λ n ω t) ^ 2 - Λ n ω t) (ℱ n)
      (μ n))
    (hΛa : ∀ n, StronglyAdapted (ℱ n) fun t ω => Λ n ω t)
    (hΛ : ∀ n, ∀ᵐ ω ∂μ n, Monotone (Λ n ω) ∧ Continuous (Λ n ω))
    (hΛ0 : ∀ n, ∀ᵐ ω ∂μ n, Λ n ω 0 = 0) (hΛm : ∀ n t, Measurable fun ω => Λ n ω t)
    (hΛtight : AsymptoticallyTight μ Λ atTop)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure (SkorokhodHalfLine ℝ),
      IsProbabilityMeasure L → WeakConv (fun k => μ (φ k)) (fun k => Λ (φ k)) atTop L →
        ∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_counting_compensator (Λ := fun n ω t => Λ n ω t)
    hXa hX0 hM hM2 hMΛ hΛa hΛ hΛ0 (fun t => hΛtight.apply_skorokhodHalfLine t)
    fun T ε hε δ hδ => by
      simpa only [Real.dist_eq] using
        tendsto_measure_halfLineModulus_of_continuous_limitPoints' hΛtight hΛm hlim T hε hδ

end Semimartingale

end EmpiricalProcess
