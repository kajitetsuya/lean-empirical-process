/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLineCriteria

/-!
# Theorem 1.14.18 and Corollary 1.14.19: stopping-time criteria on `D[0, ∞)`

van der Vaart and Wellner (2023), §1.14.2, p. 97: **Theorem 1.14.18** (tightness in `D[0, ∞)`
through the two-sided increments at stopping times, without end point conditions) and
**Corollary 1.14.19** (Aldous's condition), under the additional hypothesis that
`sup_{t ≤ T} ‖Xₙ(t)‖` is bounded in outer probability for every `T`.

## Main declarations

* `halfLineNaturalFiltration`: the natural filtration `σ(X(s) : s ≤ t)` of a random element of
  `D[0, ∞)`; an `Xₙ`-stopping time is a stopping time of this filtration.
* `dist_IccExtend_taperRestrict_add_le`, `dist_IccExtend_taperRestrict_sub_le`: the increments
  of the tapered restriction `(z g_m)|[0, m]` are those of `z` up to `δ ‖z(τ)‖`.
* `skorokhodNaturalFiltration_taperRestrict_le`: stopping times of the tapered restriction are
  stopping times of the path.
* `asymptoticallyTight_taperRestrict_of_stoppingTimes`: the tapered restrictions are
  asymptotically tight, by Theorem 1.14.8 on `D[0, m]`;
  `asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes`: **Theorem 1.14.18** with the
  additional hypothesis; `asymptoticallyTight_skorokhodHalfLine_of_aldous_sup`:
  **Corollary 1.14.19** with the additional hypothesis.
* Non-vacuity: moving jumps `1{1 + 1/(n + 1) ≤ ·}` (Theorem 1.14.18; they violate Aldous's
  condition) and moving ramps (Corollary 1.14.19).

## Conventions and deviations

* Values in a separable real Banach space with its Borel σ-field (the book: `ℝ`); the maps
  `Xₙ` need only have measurable coordinates and the measures need only be s-finite (the book:
  Borel measurable maps, probability measures), as in Theorem 1.14.8
  (`asymptoticallyTight_skorokhodSpace_of_stoppingTimes`). Stopping times are exact stopping
  times of the natural filtration, finitely discrete with values in some `[0, c]` ("uniformly
  bounded"); random times are measurable; "`δₙ ↓ 0`" means positive, nonincreasing and tending to
  `0`; paths are evaluated at real times through `t ↦ z(t ∨ 0)`.
* **Additional hypothesis.** Both results assume that `‖Xₙ‖_T = sup_{t ≤ T} ‖Xₙ(t)‖` is bounded
  in outer probability for every `T` (stochastic boundedness of `‖Xₙ‖_T`; it is necessary for
  asymptotic tightness by the last sentence of Theorem 1.14.17,
  `AsymptoticallyTight.iSup_dist_apply_skorokhodHalfLine`). The book's statements do not have
  it. The proof here applies Theorem 1.14.8 to the tapered restrictions `(Xₙ g_m)|[0, m]`, whose
  end point condition holds trivially; their increments differ from those of `Xₙ` by at most
  `δₙ ‖Xₙ(τₙ)‖`, which is where the bound on `‖Xₙ‖_m` enters. The book's own proof ("the same
  lines as the proof of Theorem 1.14.8") runs the oscillation-time argument of Theorem 1.14.8
  directly on `[0, ∞)`; that argument derives the modulus of `Xₙ`, hence the bound on `‖Xₙ‖_T`,
  from the hypotheses. The formal Theorem 1.14.8 on a restriction `Xₙ|[0, c]` cannot be used
  for this, since it needs its increment condition for increments truncated at `c`, which does
  not follow from the book's condition on `[0, ∞)`.
* The additional hypothesis follows from the book's hypotheses, and the book's forms of
  Theorem 1.14.18 and Corollary 1.14.19 are in
  `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### The natural filtration on `D[0, ∞)` -/

section Filtration

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- **The natural filtration of a random element of `D[0, ∞)`**: `𝓕ₜ = σ(X(s) : s ≤ t)`, for
the process `t ↦ X(t ∨ 0)` indexed by `ℝ`. An `X`-stopping time (p. 97) is a stopping time of
this filtration. -/
noncomputable def halfLineNaturalFiltration (X : Ω → SkorokhodHalfLine E)
    (hX : ∀ t, Measurable fun ω => X ω t) : Filtration ℝ mΩ :=
  Filtration.natural (β := fun _ => E) (fun t ω => X ω (Real.toNNReal t))
    fun _ => (hX _).stronglyMeasurable

theorem measurable_halfLineNaturalFiltration {X : Ω → SkorokhodHalfLine E}
    (hX : ∀ t, Measurable fun ω => X ω t) {s t : ℝ} (hst : s ≤ t) :
    Measurable[halfLineNaturalFiltration X hX t] fun ω => X ω (Real.toNNReal s) :=
  ((Filtration.stronglyAdapted_natural (β := fun _ => E)
    (u := fun t ω => X ω (Real.toNNReal t)) (fun _ => (hX _).stronglyMeasurable)
    s).measurable).mono ((halfLineNaturalFiltration X hX).mono hst) le_rfl

end Filtration

/-! ### The tapered restrictions -/

section Tapered

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

open SkorokhodHalfLine

theorem IccExtend_taperRestrict_of_mem (z : SkorokhodHalfLine B) (m : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) m) :
    IccExtend (Nat.cast_nonneg m) (taperRestrict m z) s =
      halfLineTaper m s • z (Real.toNNReal s) := by
  rw [IccExtend_of_mem _ _ hs, taperRestrict_apply]
  congr 1
  apply congrArg
  apply NNReal.eq
  rw [Real.coe_toNNReal _ hs.1]
  rfl

theorem IccExtend_taperRestrict_of_ge (z : SkorokhodHalfLine B) (m : ℕ) {s : ℝ}
    (hs : (m : ℝ) - 1 ≤ s) : IccExtend (Nat.cast_nonneg m) (taperRestrict m z) s = 0 := by
  rw [IccExtend_apply, taperRestrict_apply, halfLineTaper_of_ge, zero_smul]
  show (m : ℝ) - 1 ≤ max 0 (min (m : ℝ) s)
  exact le_max_of_le_right (le_min (by linarith) hs)

/-- **Forward increments of the tapered restriction**: for `0 ≤ τ ≤ m` and `0 ≤ δ < 1`,
`d((z g_m)(τ + δ), (z g_m)(τ)) ≤ d(z(τ + δ), z(τ)) + δ ‖z(τ)‖` (times beyond `m` are projected
to `m`). -/
theorem dist_IccExtend_taperRestrict_add_le (z : SkorokhodHalfLine B) (m : ℕ) {τ δ : ℝ}
    (hτ0 : 0 ≤ τ) (hτm : τ ≤ m) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    dist (IccExtend (Nat.cast_nonneg m) (taperRestrict m z) (τ + δ))
        (IccExtend (Nat.cast_nonneg m) (taperRestrict m z) τ) ≤
      dist (z (Real.toNNReal (τ + δ))) (z (Real.toNNReal τ)) + δ * ‖z (Real.toNNReal τ)‖ := by
  have hpos : 0 ≤ dist (z (Real.toNNReal (τ + δ))) (z (Real.toNNReal τ)) +
      δ * ‖z (Real.toNNReal τ)‖ := by positivity
  by_cases hτ : (m : ℝ) - 1 ≤ τ
  · rw [IccExtend_taperRestrict_of_ge z m hτ, IccExtend_taperRestrict_of_ge z m (by linarith),
      dist_self]
    exact hpos
  push Not at hτ
  rw [IccExtend_taperRestrict_of_mem z m ⟨by linarith, by linarith⟩,
    IccExtend_taperRestrict_of_mem z m ⟨hτ0, hτm⟩, dist_eq_norm, dist_eq_norm]
  set a := z (Real.toNNReal (τ + δ))
  set b := z (Real.toNNReal τ)
  have key : halfLineTaper m (τ + δ) • a - halfLineTaper m τ • b =
      halfLineTaper m (τ + δ) • (a - b) + (halfLineTaper m (τ + δ) - halfLineTaper m τ) • b := by
    rw [smul_sub, sub_smul]; abel
  have hL : |halfLineTaper m (τ + δ) - halfLineTaper m τ| ≤ δ := by
    have := (lipschitzWith_halfLineTaper m).dist_le_mul (τ + δ) τ
    rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left,
      abs_of_nonneg hδ0] at this
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr
  · exact (mul_le_of_le_one_left (norm_nonneg _) (abs_halfLineTaper_le_one _ _))

/-- **Backward increments of the tapered restriction**: for `0 ≤ v ≤ τ ≤ m` and `v ≤ δ`,
`d((z g_m)(τ), (z g_m)(τ − v)) ≤ d(z(τ), z(τ − v)) + δ ‖z(τ)‖`. -/
theorem dist_IccExtend_taperRestrict_sub_le (z : SkorokhodHalfLine B) (m : ℕ) {τ δ v : ℝ}
    (hτm : τ ≤ m) (hv0 : 0 ≤ v) (hvτ : v ≤ τ) (hvδ : v ≤ δ) :
    dist (IccExtend (Nat.cast_nonneg m) (taperRestrict m z) τ)
        (IccExtend (Nat.cast_nonneg m) (taperRestrict m z) (τ - v)) ≤
      dist (z (Real.toNNReal τ)) (z (Real.toNNReal (τ - v))) + δ * ‖z (Real.toNNReal τ)‖ := by
  rw [IccExtend_taperRestrict_of_mem z m ⟨by linarith, hτm⟩,
    IccExtend_taperRestrict_of_mem z m ⟨by linarith, by linarith⟩, dist_eq_norm, dist_eq_norm]
  set b := z (Real.toNNReal τ)
  set c := z (Real.toNNReal (τ - v))
  have key : halfLineTaper m τ • b - halfLineTaper m (τ - v) • c =
      halfLineTaper m (τ - v) • (b - c) + (halfLineTaper m τ - halfLineTaper m (τ - v)) • b := by
    rw [smul_sub, sub_smul]; abel
  have hL : |halfLineTaper m τ - halfLineTaper m (τ - v)| ≤ δ := by
    have := (lipschitzWith_halfLineTaper m).dist_le_mul τ (τ - v)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_cancel,
      abs_of_nonneg hv0] at this
    exact this.trans hvδ
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr
  · exact (mul_le_of_le_one_left (norm_nonneg _) (abs_halfLineTaper_le_one _ _))

/-- The left limit of the tapered restriction at the end point `m` vanishes. -/
theorem leftLim_taperRestrict (z : SkorokhodHalfLine B) {m : ℕ} (hm : (0 : ℝ) < m) :
    leftLim (taperRestrict m z) ⟨m, hm.le, le_rfl⟩ = 0 := by
  have hzero : ∀ t : Icc (0 : ℝ) m, (m : ℝ) - 1 ≤ t → taperRestrict m z t = 0 := fun t ht => by
    rw [taperRestrict_apply, halfLineTaper_of_ge ht, zero_smul]
  rcases eq_or_ne (𝓝[<] (⟨m, hm.le, le_rfl⟩ : Icc (0 : ℝ) m)) ⊥ with h | h
  · rw [leftLim_eq_of_eq_bot _ h]
    exact hzero _ (by show (m : ℝ) - 1 ≤ m; linarith)
  · have : (𝓝[<] (⟨m, hm.le, le_rfl⟩ : Icc (0 : ℝ) m)).NeBot := ⟨h⟩
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    have hmem : {t : Icc (0 : ℝ) m | (m : ℝ) - 1 < t} ∈
        𝓝[<] (⟨m, hm.le, le_rfl⟩ : Icc (0 : ℝ) m) :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_subtypeVal).mem_nhds
        (show (m : ℝ) - 1 < m by linarith))
    filter_upwards [hmem] with t ht
    exact (hzero t ht.le).symm

end Tapered

/-! ### Convergence in outer probability with a vanishing linear error -/

section Error

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- If `Uₙ ≤ Vₙ + δₙ Wₙ` eventually, `Vₙ → 0` in outer probability, `δₙ → 0` and `Wₙ` is bounded
in outer probability, then `Uₙ → 0` in outer probability. -/
theorem tendsto_measure_lt_of_le_add_mul {U V W : ∀ n, Ω n → ℝ} {δ : ℕ → ℝ}
    (hδ0 : ∀ n, 0 ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hUV : ∀ᶠ n in atTop, ∀ ω, U n ω ≤ V n ω + δ n * W n ω)
    (hV : ∀ r > 0, Tendsto (fun n => μ n {ω | r < V n ω}) atTop (𝓝 0))
    (hW : ∀ η > 0, ∃ R : ℝ, limsup (fun n => μ n {ω | R < W n ω}) atTop < ENNReal.ofReal η)
    {r : ℝ} (hr : 0 < r) : Tendsto (fun n => μ n {ω | r < U n ω}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have hε2 : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεt two_ne_zero
  have hε2' : 0 < (ε / 2).toReal :=
    ENNReal.toReal_pos (ENNReal.div_pos_iff.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩).ne' hε2
  obtain ⟨R, hR⟩ := hW _ hε2'
  rw [ENNReal.ofReal_toReal hε2] at hR
  have e1 := (ENNReal.tendsto_nhds_zero.1 (hV (r / 2) (half_pos hr))) (ε / 2)
    (ENNReal.div_pos_iff.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩)
  have e2 := eventually_lt_of_limsup_lt hR
  have e3 : ∀ᶠ n in atTop, δ n * R ≤ r / 2 := by
    have := hδ.mul_const R
    rw [zero_mul] at this
    exact (this.eventually (ge_mem_nhds (half_pos hr))).mono fun n h => h
  filter_upwards [e1, e2, e3, hUV] with n h1 h2 h3 h4
  calc μ n {ω | r < U n ω} ≤ μ n ({ω | r / 2 < V n ω} ∪ {ω | R < W n ω}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hω
        have := mul_le_mul_of_nonneg_left hc.2 (hδ0 n)
        linarith [h4 ω]
    _ ≤ μ n {ω | r / 2 < V n ω} + μ n {ω | R < W n ω} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2.le
    _ = ε := ENNReal.add_halves ε

end Error

/-! ### Theorem 1.14.18 -/

section Theorem

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
  [BorelSpace B] [SecondCountableTopology B] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodHalfLine B}

open SkorokhodHalfLine

omit [SecondCountableTopology B] in
theorem measurable_taperRestrict_apply (hX : ∀ n t, Measurable fun ω => X n ω t) (m n : ℕ)
    (t : Icc (0 : ℝ) m) : Measurable fun ω => taperRestrict m (X n ω) t :=
  (hX n _).const_smul _

/-- **Stopping times of the tapered restriction are stopping times of the path**: the natural
filtration of `(Xₙ g_m)|[0, m]` is coarser than that of `Xₙ`. -/
theorem skorokhodNaturalFiltration_taperRestrict_le (hX : ∀ n t, Measurable fun ω => X n ω t)
    (m n : ℕ) : skorokhodNaturalFiltration (Nat.cast_nonneg m)
      (fun ω => taperRestrict m (X n ω)) (measurable_taperRestrict_apply hX m n) ≤
        halfLineNaturalFiltration (X n) (hX n) := by
  intro t
  refine iSup₂_le fun j hj => Measurable.comap_le ?_
  set p : Icc (0 : ℝ) m := projIcc (0 : ℝ) m (Nat.cast_nonneg m) j with hp
  have hpt : (⟨p, p.2.1⟩ : ℝ≥0) = Real.toNNReal (min (p : ℝ) t) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal']
    show (p : ℝ) = max (min (p : ℝ) t) 0
    have hpv : (p : ℝ) = max 0 (min (m : ℝ) j) := rfl
    rcases le_or_gt 0 t with ht | ht
    · have : (p : ℝ) ≤ t := by
        rw [hpv]; exact max_le ht ((min_le_right _ _).trans hj)
      rw [min_eq_left this, max_eq_left p.2.1]
    · have : (p : ℝ) = 0 := by
        rw [hpv]; exact max_eq_left ((min_le_right _ _).trans (hj.trans ht.le))
      rw [this, min_eq_right ht.le, max_eq_right ht.le]
  have : (fun ω => IccExtend (Nat.cast_nonneg m) (taperRestrict m (X n ω)) j) =
      fun ω => halfLineTaper m p • X n ω (Real.toNNReal (min (p : ℝ) t)) := by
    funext ω
    rw [IccExtend_apply, taperRestrict_apply, ← hpt]
    rfl
  show Measurable[halfLineNaturalFiltration (X n) (hX n) t]
    fun ω => IccExtend (Nat.cast_nonneg m) (taperRestrict m (X n ω)) j
  rw [this]
  exact (measurable_halfLineNaturalFiltration (hX n) (min_le_right _ _)).const_smul _

omit [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] in
/-- A bound on `‖Xₙ‖_T` in outer probability bounds `‖Xₙ(τ)‖` at times `τ ≤ T`. -/
theorem exists_limsup_norm_apply_lt {T : ℝ} (hT : 0 ≤ T)
    (hsup : ∀ η > 0, ∃ R : ℝ, limsup (fun n => μ n {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧
      R < ‖X n ω t‖}) atTop < ENNReal.ofReal η) {τ : ∀ n, Ω n → ℝ} (hτ : ∀ n ω, τ n ω ≤ T)
    {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, limsup (fun n => μ n {ω |
      R < ‖X n ω (Real.toNNReal (τ n ω))‖}) atTop < ENNReal.ofReal η := by
  obtain ⟨R, hR⟩ := hsup η hη
  refine ⟨R, lt_of_le_of_lt (limsup_mono_ennreal fun n => measure_mono fun ω hω => ?_) hR⟩
  refine ⟨Real.toNNReal (τ n ω), ?_, hω⟩
  rw [Real.coe_toNNReal']
  exact max_le (hτ n ω) hT

/-- **The tapered restrictions under the conditions of Theorem 1.14.18** (p. 97), with the
additional bound on `‖Xₙ‖_m`: `(Xₙ g_m)|[0, m]` is asymptotically tight in `D[0, m]`, by
Theorem 1.14.8 (`asymptoticallyTight_skorokhodSpace_of_stoppingTimes`): its end point condition
holds since the tapered path vanishes on `[m − 1, m]`, its stopping times are `Xₙ`-stopping
times, and its increments are those of `Xₙ` up to `δₙ ‖Xₙ(τₙ)‖`. -/
theorem asymptoticallyTight_taperRestrict_of_stoppingTimes [CompleteSpace B]
    [∀ n, SFinite (μ n)] (hX : ∀ n t, Measurable fun ω => X n ω t) {S : Set ℝ≥0}
    (hS : Dense S) (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hsup : ∀ T : ℝ, ∀ η > 0, ∃ R : ℝ, limsup (fun n => μ n {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧
      R < ‖X n ω t‖}) atTop < ENNReal.ofReal η)
    (hstart : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (Real.toNNReal (δ n))) (X n ω 0)}) atTop
        (𝓝 0))
    (h3 : ∀ c : ℝ, ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (halfLineNaturalFiltration (X n) (hX n)) 0 c
        (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ v : ∀ n, Ω n → ℝ, (∀ n, Measurable (v n)) →
      (∀ n ω, 0 ≤ v n ω ∧ v n ω ≤ min (δ n) (τ n ω)) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r < min
        (dist (X n ω (Real.toNNReal (τ n ω + δ n))) (X n ω (Real.toNNReal (τ n ω))))
        (dist (X n ω (Real.toNNReal (τ n ω))) (X n ω (Real.toNNReal (τ n ω - v n ω))))})
        atTop (𝓝 0))
    (m : ℕ) : AsymptoticallyTight μ (fun n ω => taperRestrict m (X n ω)) atTop := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · set z₀ : SkorokhodHalfLine B := SkorokhodHalfLine.mk (fun _ => 0) IsCadlag.const
    have : ∀ z : SkorokhodHalfLine B, taperRestrict 0 z = taperRestrict 0 z₀ := fun z =>
      SkorokhodSpace.ext fun t => by
        rw [taperRestrict_apply, taperRestrict_apply,
          halfLineTaper_of_ge (by push_cast; linarith [t.2.1])]
        simp
    simp_rw [this]
    exact asymptoticallyTight_const _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set S' : Set (Icc (0 : ℝ) m) := {t | (⟨t, t.2.1⟩ : ℝ≥0) ∈ S ∨ (t : ℝ) = m} with hS'
  have hS'd : Dense S' := (dense_setOf_mk_mem hS hm').mono fun t ht => Or.inl ht
  refine asymptoticallyTight_skorokhodSpace_of_stoppingTimes hm'
    (measurable_taperRestrict_apply hX m) hS'd (Or.inr rfl) (fun t ht => ?_)
    (fun ε hε δ hδ0 hδa hδ => ?_) (fun ε hε δ hδ0 hδa hδ => ?_)
    fun τ hτ δ hδ0 hδa hδ v hv hvb r hr => ?_
  · -- marginals
    simp_rw [taperRestrict_apply]
    rcases ht with ht | ht
    · exact (hmarg _ ht).comp_continuous (continuous_const_smul (halfLineTaper m t))
    · simp_rw [halfLineTaper_of_ge (show (m : ℝ) - 1 ≤ t by rw [ht]; linarith), zero_smul]
      exact asymptoticallyTight_const _
  · -- the start
    have hδ1 : ∀ᶠ n in atTop, δ n < 1 := hδ.eventually (gt_mem_nhds one_pos)
    refine tendsto_measure_lt_of_le_add_mul (V := fun n ω =>
      dist (X n ω (Real.toNNReal (δ n))) (X n ω 0)) (W := fun n ω => ‖X n ω 0‖)
      (fun n => (hδ0 n).le) hδ ?_ (fun r hr => hstart r hr δ hδ0 hδa hδ) ?_ hε
    · filter_upwards [hδ1] with n hn ω
      have := dist_IccExtend_taperRestrict_add_le (X n ω) m le_rfl hm'.le (hδ0 n).le hn
      simpa only [zero_add, Real.toNNReal_zero] using this
    · intro η hη
      obtain ⟨R, hR⟩ := hsup 0 η hη
      refine ⟨R, lt_of_le_of_lt (limsup_mono_ennreal fun n => measure_mono
        fun ω hω => ?_) hR⟩
      simp only [mem_ofPred_eq] at hω ⊢
      exact ⟨0, by simp, hω⟩
  · -- the end point
    have hδ1 : ∀ᶠ n in atTop, δ n ≤ 1 := hδ.eventually (ge_mem_nhds one_pos)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ1] with n hn
    have : ∀ ω, dist (taperRestrict m (X n ω) (projIcc (0 : ℝ) m hm'.le (m - δ n)))
        (leftLim (taperRestrict m (X n ω)) ⟨m, right_mem_Icc.2 hm'.le⟩) = 0 := fun ω => by
      rw [leftLim_taperRestrict (X n ω) hm', taperRestrict_apply, halfLineTaper_of_ge,
        zero_smul, dist_self]
      show (m : ℝ) - 1 ≤ max 0 (min (m : ℝ) (m - δ n))
      exact le_max_of_le_right (le_min (by linarith) (by linarith))
    simp only [this, not_lt.2 hε.le, ofPred_false, measure_empty]
  · -- the increments at stopping times
    have hτ' : ∀ n, IsFinitelyDiscreteStoppingTime (halfLineNaturalFiltration (X n) (hX n)) 0
        (m : ℝ) (τ n) := fun n =>
      ⟨(hτ n).1, (hτ n).2.1, fun t =>
        skorokhodNaturalFiltration_taperRestrict_le hX m n t _ ((hτ n).2.2 t)⟩
    have hτm : ∀ n ω, τ n ω ≤ m := fun n ω => ((hτ n).1 ω).2
    have hτ0 : ∀ n ω, 0 ≤ τ n ω := fun n ω => ((hτ n).1 ω).1
    have hδ1 : ∀ᶠ n in atTop, δ n < 1 := hδ.eventually (gt_mem_nhds one_pos)
    refine tendsto_measure_lt_of_le_add_mul (W := fun n ω => ‖X n ω (Real.toNNReal (τ n ω))‖)
      (fun n => (hδ0 n).le) hδ ?_
      (h3 m τ hτ' δ hδ0 hδa hδ v hv fun n ω => ⟨(hvb n ω).1, by
        simpa only [sub_zero] using (hvb n ω).2⟩)
      (fun η hη => exists_limsup_norm_apply_lt hm'.le (hsup m) hτm hη) hr
    filter_upwards [hδ1] with n hn ω
    have hv0 := (hvb n ω).1
    have hvδ : v n ω ≤ δ n := (hvb n ω).2.trans (min_le_left _ _)
    have hvτ : v n ω ≤ τ n ω := by linarith [(hvb n ω).2.trans (min_le_right _ _)]
    have h1 := dist_IccExtend_taperRestrict_add_le (X n ω) m (hτ0 n ω) (hτm n ω) (hδ0 n).le hn
    have h2 := dist_IccExtend_taperRestrict_sub_le (X n ω) m (hτm n ω) hv0 hvτ hvδ
    rw [← min_add_add_right]
    exact min_le_min h1 h2

/-- **Theorem 1.14.18** (p. 97), with an additional hypothesis: a sequence of maps `Xₙ` into
`D[0, ∞)` with measurable coordinates and values in a separable real Banach space (the book:
Borel measurable maps, real values) is asymptotically tight if
* `Xₙ(t)` is asymptotically tight for every `t` in a dense subset of `[0, ∞)`;
* **(additional)** `sup_{t ≤ T} ‖Xₙ(t)‖` is bounded in outer probability for every `T`;
* `Xₙ(δₙ) − Xₙ(0) → 0` in outer probability for every `δₙ ↓ 0`; and
* for every finitely discrete, uniformly bounded sequence of `Xₙ`-stopping times `τₙ`, every
  `δₙ ↓ 0` and all measurable `vₙ` with `0 ≤ vₙ ≤ δₙ ∧ τₙ`,
  `‖Xₙ(τₙ + δₙ) − Xₙ(τₙ)‖ ∧ ‖Xₙ(τₙ) − Xₙ(τₙ − vₙ)‖ → 0` in outer probability.

The additional hypothesis is necessary for the conclusion
(`AsymptoticallyTight.iSup_dist_apply_skorokhodHalfLine`) but is not part of the book's
statement; see the module docstring for why it is needed by the proof here. It follows from
the other hypotheses (`limsup_measure_exists_lt_norm_lt_of_stoppingTimes`), so the book's form
is `asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements`. Further
deviations, all generalizations: the measures need only be s-finite, and the stopping times are
exact stopping times of `halfLineNaturalFiltration`. The proof applies Theorem 1.14.8 to the
tapered restrictions (`asymptoticallyTight_taperRestrict_of_stoppingTimes`) and Lemma 1.14.12
(iv) (`asymptoticallyTight_skorokhodHalfLine_iff_taperRestrict`). -/
theorem asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes [CompleteSpace B]
    [∀ n, SFinite (μ n)] (hX : ∀ n t, Measurable fun ω => X n ω t) {S : Set ℝ≥0}
    (hS : Dense S) (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hsup : ∀ T : ℝ, ∀ η > 0, ∃ R : ℝ, limsup (fun n => μ n {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧
      R < ‖X n ω t‖}) atTop < ENNReal.ofReal η)
    (hstart : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (Real.toNNReal (δ n))) (X n ω 0)}) atTop
        (𝓝 0))
    (h3 : ∀ c : ℝ, ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (halfLineNaturalFiltration (X n) (hX n)) 0 c
        (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ v : ∀ n, Ω n → ℝ, (∀ n, Measurable (v n)) →
      (∀ n ω, 0 ≤ v n ω ∧ v n ω ≤ min (δ n) (τ n ω)) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r < min
        (dist (X n ω (Real.toNNReal (τ n ω + δ n))) (X n ω (Real.toNNReal (τ n ω))))
        (dist (X n ω (Real.toNNReal (τ n ω))) (X n ω (Real.toNNReal (τ n ω - v n ω))))})
        atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_iff_taperRestrict.2 fun m =>
    asymptoticallyTight_taperRestrict_of_stoppingTimes hX hS hmarg hsup hstart h3 m

/-- **Corollary 1.14.19 (Aldous's condition)** (p. 97), with the additional hypothesis of
Theorem 1.14.18 here: a sequence of maps `Xₙ` into `D[0, ∞)` with measurable coordinates and
values in a separable real Banach space is asymptotically tight if `Xₙ(t)` is asymptotically
tight for every `t` in a dense set, `sup_{t ≤ T} ‖Xₙ(t)‖` is bounded in outer probability for
every `T` (**additional**, not in the book), and `‖Xₙ(τₙ + δₙ) − Xₙ(τₙ)‖ → 0` in outer
probability for every finitely discrete, uniformly bounded sequence of `Xₙ`-stopping times `τₙ`
and every `δₙ ↓ 0`. As on p. 97, Aldous's condition gives the start condition (`τₙ = 0`) and
the two-sided condition of Theorem 1.14.18 (the minimum is at most the forward increment). -/
theorem asymptoticallyTight_skorokhodHalfLine_of_aldous_sup [CompleteSpace B]
    [∀ n, SFinite (μ n)] (hX : ∀ n t, Measurable fun ω => X n ω t) {S : Set ℝ≥0}
    (hS : Dense S) (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hsup : ∀ T : ℝ, ∀ η > 0, ∃ R : ℝ, limsup (fun n => μ n {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧
      R < ‖X n ω t‖}) atTop < ENNReal.ofReal η)
    (haldous : ∀ c : ℝ, ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (halfLineNaturalFiltration (X n) (hX n)) 0 c
        (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r <
        dist (X n ω (Real.toNNReal (τ n ω + δ n))) (X n ω (Real.toNNReal (τ n ω)))})
        atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes hX hS hmarg hsup
    (fun ε hε δ hδ0 hδa hδ => ?_) fun c τ hτ δ hδ0 hδa hδ v _ _ r hr => ?_
  · have := haldous 0 (fun _ _ => 0)
      (fun n => isFinitelyDiscreteStoppingTime_const _ ⟨le_rfl, le_rfl⟩) δ hδ0 hδa hδ ε hε
    simpa only [zero_add, Real.toNNReal_zero] using this
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (haldous c τ hτ δ hδ0 hδa hδ r hr) (fun n => zero_le) fun n => measure_mono ?_
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    exact lt_of_lt_of_le hω (min_le_left _ _)

end Theorem

/-! ### Non-vacuity -/

section Examples

/-- At most one of the two increments of a jump path around a time can be nonzero. -/
theorem min_dist_halfLineJump_eq_zero (b : ℝ≥0) (τ δ v : ℝ) (hδ : 0 ≤ δ) (hv : 0 ≤ v) :
    min (dist (halfLineJump b (Real.toNNReal (τ + δ))) (halfLineJump b (Real.toNNReal τ)))
      (dist (halfLineJump b (Real.toNNReal τ)) (halfLineJump b (Real.toNNReal (τ - v)))) =
        0 := by
  by_cases hbτ : b ≤ Real.toNNReal τ
  · have : b ≤ Real.toNNReal (τ + δ) := hbτ.trans (Real.toNNReal_le_toNNReal (by linarith))
    simp only [halfLineJump_apply, hbτ, this, ↓reduceIte, dist_self]
    exact min_eq_left dist_nonneg
  · have : ¬ b ≤ Real.toNNReal (τ - v) := fun h =>
      hbτ (h.trans (Real.toNNReal_le_toNNReal (by linarith)))
    simp only [halfLineJump_apply, hbτ, this, ↓reduceIte, dist_self]
    exact min_eq_right dist_nonneg

/-- The moving jumps `1{1 + 1/(n + 1) ≤ ·}` on a one-point probability space. -/
private noncomputable def movingJumpStop (n : ℕ) (_ : Unit) : SkorokhodHalfLine ℝ :=
  halfLineJump (1 + 1 / (n + 1))

private theorem movingJumpStop_mem (n : ℕ) (ω : Unit) (t : ℝ≥0) :
    movingJumpStop n ω t = 0 ∨ movingJumpStop n ω t = 1 := by
  simp only [movingJumpStop, halfLineJump_apply]
  split_ifs <;> simp

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes`**: the moving jumps
`1{1 + 1/(n + 1) ≤ ·}` on a one-point probability space satisfy its hypotheses (they violate
Aldous's condition, at the times `τₙ = 1 + 1/(n + 1) − δₙ/2`). -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) movingJumpStop atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes (fun _ _ => measurable_const)
    dense_univ (fun t _ => asymptoticallyTight_of_forall_mem (K := {0, 1})
      (Set.toFinite _).isCompact fun n ω => ?_) (fun T η hη => ⟨1, ?_⟩)
    (fun ε hε δ hδ0 _ hδ => ?_) fun c τ _ δ hδ0 _ _ v _ hvb r hr => ?_
  · rcases movingJumpStop_mem n ω t with h | h <;> simp [h]
  · have : ∀ n, {ω : Unit | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ 1 < ‖movingJumpStop n ω t‖} = ∅ :=
      fun n => eq_empty_of_forall_notMem fun ω ⟨t, _, ht⟩ => by
        rcases movingJumpStop_mem n ω t with h | h <;> rw [h] at ht <;> norm_num at ht
    simp only [this, measure_empty]
    exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)).trans_lt
      (ENNReal.ofReal_pos.2 hη)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ.eventually (gt_mem_nhds one_pos)] with n hn
    have h1 : ¬ (1 + 1 / (n + 1) : ℝ≥0) ≤ Real.toNNReal (δ n) := by
      rw [not_le, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hδ0 n).le]
      push_cast
      have : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
      linarith
    have h2 : ¬ (1 + 1 / (n + 1) : ℝ≥0) ≤ 0 := not_le.2 (by positivity)
    refine (measure_mono_null (fun ω hω => absurd hω ?_) measure_empty).symm
    simp only [mem_ofPred_eq, movingJumpStop, halfLineJump_apply, h1, h2, ↓reduceIte,
      dist_self, not_lt]
    exact hε.le
  · refine tendsto_const_nhds.congr fun n =>
      (measure_mono_null (fun ω hω => absurd hω ?_) measure_empty).symm
    simp only [mem_ofPred_eq, movingJumpStop, not_lt]
    rw [min_dist_halfLineJump_eq_zero _ _ _ _ (hδ0 n).le (hvb n ω).1]
    exact hr.le

/-- The moving ramps `t ↦ g_{3 + 1/(n + 1)}(t)`, continuous and `1`-Lipschitz, with values in
`[0, 1]`. -/
private noncomputable def movingRamp (n : ℕ) (_ : Unit) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun t => halfLineTaper (3 + 1 / (n + 1)) t)
    ((continuous_halfLineTaper _).comp NNReal.continuous_coe).isCadlag

private theorem movingRamp_apply (n : ℕ) (ω : Unit) (t : ℝ≥0) :
    movingRamp n ω t = halfLineTaper (3 + 1 / (n + 1)) t := rfl

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_aldous_sup`**: the moving ramps
satisfy Aldous's condition (their increments over `δₙ` are at most `δₙ`) and the other
hypotheses. -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) movingRamp atTop := by
  have hval : ∀ (n : ℕ) (ω : Unit) (t : ℝ≥0), movingRamp n ω t ∈ Icc (0 : ℝ) 1 :=
    fun n ω t => ⟨halfLineTaper_nonneg _ _, halfLineTaper_le_one _ _⟩
  refine asymptoticallyTight_skorokhodHalfLine_of_aldous_sup (fun _ _ => measurable_const)
    dense_univ (fun t _ => asymptoticallyTight_of_forall_mem (K := Icc 0 1) isCompact_Icc
      fun n ω => hval n ω t) (fun T η hη => ⟨1, ?_⟩) fun c τ hτ δ hδ0 _ hδ r hr => ?_
  · have : ∀ n, {ω : Unit | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ 1 < ‖movingRamp n ω t‖} = ∅ :=
      fun n => eq_empty_of_forall_notMem fun ω ⟨t, _, ht⟩ => by
        have := hval n ω t
        rw [Real.norm_eq_abs, abs_of_nonneg this.1] at ht
        linarith [this.2]
    simp only [this, measure_empty]
    exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)).trans_lt
      (ENNReal.ofReal_pos.2 hη)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ.eventually (gt_mem_nhds hr)] with n hn
    refine (measure_mono_null (fun ω hω => absurd hω ?_) measure_empty).symm
    have hτ0 := ((hτ n).1 ω).1
    have hd : dist ((Real.toNNReal (τ n ω + δ n) : ℝ≥0) : ℝ) (Real.toNNReal (τ n ω)) ≤ δ n := by
      rw [Real.coe_toNNReal _ (by linarith [hδ0 n]), Real.coe_toNNReal _ hτ0, Real.dist_eq,
        add_sub_cancel_left, abs_of_pos (hδ0 n)]
    have := (lipschitzWith_halfLineTaper (3 + 1 / (n + 1))).dist_le_mul
      ((Real.toNNReal (τ n ω + δ n) : ℝ≥0) : ℝ) (Real.toNNReal (τ n ω))
    rw [NNReal.coe_one, one_mul] at this
    simp only [mem_ofPred_eq, movingRamp_apply, not_lt]
    exact (this.trans hd).trans hn.le

end Examples

end EmpiricalProcess
