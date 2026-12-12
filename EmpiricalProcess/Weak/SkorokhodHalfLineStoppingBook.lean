/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLineStoppingCriteria
import EmpiricalProcess.Weak.SkorokhodHalfLineMeasurable

/-!
# Theorem 1.14.18 and Corollary 1.14.19 in the book's form

van der Vaart and Wellner (2023), §1.14.2, p. 97: **Theorem 1.14.18** (tightness in `D[0, ∞)`
through the two-sided increments at stopping times) and **Corollary 1.14.19** (Aldous's
condition), without end point conditions and without any hypothesis on
`sup_{t ≤ T} ‖Xₙ(t)‖`.

## Main declarations

* `AsymptoticallyTight.tendsto_measure_exists_lt_dist_skorokhodHalfLine`: if `Xα` is
  asymptotically tight in `D[0, ∞)` and `Xα(t) → c` in outer probability for every `t` in a
  dense set, then `sup_{t ≤ T} d(Xα(t), c) → 0` in outer probability, for every `T`.
* `exists_limsup_lt_of_forall_tendsto_atTop`: a quantity that tends to zero along every
  `Rₙ → ∞` is bounded in the sense of "bounded in probability".
* `halfLineNaturalFiltration_le_of_apply_eq`: a process that is a measurable function of `Xₙ`
  at each time has a coarser natural filtration.
* `tendsto_measure_exists_lt_norm_of_stoppingTimes`,
  `limsup_measure_exists_lt_norm_lt_of_stoppingTimes`: the hypotheses of Theorem 1.14.18 imply
  that `sup_{t ≤ T} ‖Xₙ(t)‖` is bounded in outer probability.
* `asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements`: **Theorem 1.14.18**;
  `asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements'`: the book's form for Borel
  measurable maps.
* `asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes`: **Corollary 1.14.19**.
* Non-vacuity: moving jumps `1{1 + 1/(n + 1) ≤ ·}` (Theorem 1.14.18; they violate Aldous's
  condition) and moving ramps (Corollary 1.14.19), with no bound on the paths among the
  hypotheses.

## Proof

The bound on `sup_{t ≤ T} ‖Xₙ(t)‖` is derived from the hypotheses, without circularity, and the
theorem with that bound as an extra hypothesis
(`asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes`) is then applied. For a sequence
`Rₙ ≥ 1` with `Rₙ → ∞`, the real processes `Uₙ(t) = min(1, ‖Xₙ(t)‖ / Rₙ)` take values in
`[0, 1]`, so they satisfy the extra bound trivially. Their increments are at most those of `Xₙ`,
their stopping times are `Xₙ`-stopping times, and `Uₙ(t) → 0` in outer probability at every `t`
where `Xₙ(t)` is asymptotically tight. Hence `Uₙ` is asymptotically tight in `D[0, ∞)`, and
Theorem 1.14.17 (the modulus `w'_{∞, T}` and the second inequality of p. 96) turns marginal
convergence to `0` on a dense set into `sup_{t ≤ T} Uₙ(t) → 0` in outer probability, that is,
`P*(sup_{t ≤ T} ‖Xₙ(t)‖ > Rₙ) → 0`. Since `Rₙ → ∞` is arbitrary, `sup_{t ≤ T} ‖Xₙ(t)‖` is
bounded in outer probability.

The book's proof ("the same lines as the proof of Theorem 1.14.8") reruns the oscillation-time
argument on `[0, ∞)`; the route here derives the sup bound by clipping and then uses
Theorem 1.14.8 on the tapered restrictions.

## Conventions and deviations

* Values in a separable real Banach space with its Borel σ-field (the book: `ℝ`); the maps
  `Xₙ` need only have measurable coordinates and the measures need only be s-finite (the book:
  Borel measurable maps, probability measures). Stopping times are exact stopping times of
  `halfLineNaturalFiltration`, finitely discrete with values in some `[0, c]` ("uniformly
  bounded"), which makes the hypothesis weaker than the book's; random times `vₙ` are
  measurable; "`δₙ ↓ 0`" means positive, nonincreasing and tending to `0`; paths are evaluated at
  real times through `t ↦ z(t ∨ 0)`.
* `AsymptoticallyTight.tendsto_measure_exists_lt_dist_skorokhodHalfLine` holds for nets and
  values in a complete metric space.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### Uniform convergence to a constant on compacta from marginal convergence -/

section SupConvergence

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {E : Type*} [MetricSpace E] {X : ∀ i, Ω i → SkorokhodHalfLine E}

/-- **Marginal convergence to a constant on a dense set gives uniform convergence on compacta**
for asymptotically tight nets in `D[0, ∞)`: if `Xα` is asymptotically tight, with values in a
complete metric space, and `d(Xα(t), c) → 0` in outer probability for every `t` in a dense set
`S`, then `sup_{t ≤ T} d(Xα(t), c) → 0` in outer probability for every `T`. The proof combines
the modulus condition of Theorem 1.14.17 (p. 95, `AsymptoticallyTight.limsup_halfLineModulus_lt`)
with the second inequality of p. 96 (`edist_le_two_mul_halfLineModulus_add`) over a finite subset
of `S` meeting every interval of length `δ`. -/
theorem AsymptoticallyTight.tendsto_measure_exists_lt_dist_skorokhodHalfLine [CompleteSpace E]
    (h : AsymptoticallyTight μ X l) {S : Set ℝ≥0} (hS : Dense S) {c : E}
    (hmarg : ∀ t ∈ S, ∀ r > 0, Tendsto (fun i => μ i {ω | r < dist (X i ω t) c}) l (𝓝 0))
    (T : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => μ i {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ r < dist (X i ω t) c}) l (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have hε2 : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεt two_ne_zero
  have hε2pos : 0 < ε / 2 := ENNReal.div_pos_iff.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩
  have hη : 0 < (ε / 2).toReal := ENNReal.toReal_pos hε2pos.ne' hε2
  set T₀ := max T 0 with hT₀
  obtain ⟨δ, hδ, hlim⟩ := h.limsup_halfLineModulus_lt (T := T₀ + 1)
    (by positivity) (ε := r / 3) (by positivity) hη
  rw [ENNReal.ofReal_toReal hε2] at hlim
  obtain ⟨F, hFS, hF⟩ := exists_finset_subset_forall_exists_mem hS T₀ hδ
  have hsum : Tendsto (fun i => ∑ s ∈ F, μ i {ω | r / 3 < dist (X i ω s) c}) l (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := F)]
    exact tendsto_finsetSum _ fun s hs => hmarg s (hFS hs) _ (by positivity)
  have e1 := eventually_lt_of_limsup_lt hlim
  have e2 := (ENNReal.tendsto_nhds_zero.1 hsum) (ε / 2) hε2pos
  filter_upwards [e1, e2] with i h1 h2
  calc μ i {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ r < dist (X i ω t) c}
      ≤ μ i ({ω | ENNReal.ofReal (r / 3) < halfLineModulus (X i ω) (T₀ + 1) δ} ∪
          ⋃ s ∈ F, {ω | r / 3 < dist (X i ω s) c}) := by
        refine measure_mono fun ω ⟨t, htT, hrt⟩ => ?_
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_lt] at hc
        have hb := edist_le_two_mul_halfLineModulus_add (z := X i ω) (T := T₀) (T' := T₀ + 1)
          (by linarith) hF (e := c) (M := ENNReal.ofReal (r / 3))
          (fun s hs => by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hc.2 s hs))
          (t := t) (htT.trans (le_max_left _ _))
        have hb' : edist (X i ω t) c ≤ ENNReal.ofReal r := by
          have h2 : 2 * halfLineModulus (X i ω) (T₀ + 1) δ ≤ 2 * ENNReal.ofReal (r / 3) := by
            gcongr; exact hc.1
          refine hb.trans ((add_le_add_left h2 _).trans (le_of_eq ?_))
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
        rw [edist_dist] at hb'
        exact absurd ((ENNReal.ofReal_le_ofReal_iff hr.le).1 hb') (not_le.2 hrt)
    _ ≤ μ i {ω | ENNReal.ofReal (r / 3) < halfLineModulus (X i ω) (T₀ + 1) δ} +
          ∑ s ∈ F, μ i {ω | r / 3 < dist (X i ω s) c} :=
        (measure_union_le _ _).trans (by gcongr; exact measure_biUnion_finset_le _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2
    _ = ε := ENNReal.add_halves ε

end SupConvergence

/-! ### Boundedness in probability from convergence along every `Rₙ → ∞` -/

/-- **Boundedness from convergence along every sequence `Rₙ → ∞`**: if `f n (Rₙ) → 0` for every
sequence `Rₙ ≥ 1` with `Rₙ → ∞`, then for every `η > 0` some `R` has
`limsup f n R < η`. Applied to `f n R = P*(‖Yₙ‖ > R)` this is the familiar equivalence of
"bounded in probability" with "`P*(‖Yₙ‖ > Rₙ) → 0` for every `Rₙ → ∞`". -/
theorem exists_limsup_lt_of_forall_tendsto_atTop {f : ℕ → ℝ → ℝ≥0∞}
    (h : ∀ R : ℕ → ℝ, (∀ n, 1 ≤ R n) → Tendsto R atTop atTop →
      Tendsto (fun n => f n (R n)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, limsup (fun n => f n R) atTop < ENNReal.ofReal η := by
  classical
  by_contra hc
  push Not at hc
  have hη2 : ENNReal.ofReal (η / 2) < ENNReal.ofReal η :=
    (ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη)
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ENNReal.ofReal (η / 2) < f n ((k : ℝ) + 1) := fun k =>
    frequently_lt_of_lt_limsup (by isBoundedDefault) (hη2.trans_le (hc _))
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hfreq
  set g : ℕ → ℕ := fun n => Nat.findGreatest (fun j => φ j ≤ n) n with hg
  have hgφ : ∀ k, g (φ k) = k := fun k => by
    apply le_antisymm
    · have := Nat.findGreatest_spec (P := fun j => φ j ≤ φ k) (hφ.id_le k) le_rfl
      exact hφ.le_iff_le.1 this
    · exact Nat.le_findGreatest (hφ.id_le k) le_rfl
  have hgtop : Tendsto g atTop atTop := by
    refine tendsto_atTop_atTop.2 fun k => ⟨φ k, fun n hn => ?_⟩
    exact Nat.le_findGreatest ((hφ.id_le k).trans hn) hn
  have hR := h (fun n => (g n : ℝ) + 1) (fun n => by
      have : (0 : ℝ) ≤ g n := Nat.cast_nonneg _
      linarith)
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hgtop))
  have hsub := hR.comp hφ.tendsto_atTop
  have hev := (ENNReal.tendsto_nhds_zero.1 hsub) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (half_pos hη))
  obtain ⟨k, hk⟩ := hev.exists
  have := hφP k
  simp only [comp_apply, hgφ] at hk
  exact absurd hk (not_le.2 this)

/-! ### Filtrations of functions of a process -/

section Filtration

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [MetricSpace F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F]

/-- **The natural filtration of a function of a process is coarser**: if `Y(t) = f(X(t))` for a
measurable `f`, then `σ(Y(s) : s ≤ t) ⊆ σ(X(s) : s ≤ t)`, so `Y`-stopping times are
`X`-stopping times. -/
theorem halfLineNaturalFiltration_le_of_apply_eq {X : Ω → SkorokhodHalfLine E}
    (hX : ∀ t, Measurable fun ω => X ω t) {Y : Ω → SkorokhodHalfLine F}
    (hY : ∀ t, Measurable fun ω => Y ω t) {f : E → F} (hf : Measurable f)
    (hYX : ∀ ω t, Y ω t = f (X ω t)) :
    halfLineNaturalFiltration Y hY ≤ halfLineNaturalFiltration X hX := by
  intro t
  refine iSup₂_le fun j hj => Measurable.comap_le ?_
  have : (fun ω => Y ω (Real.toNNReal j)) = fun ω => f (X ω (Real.toNNReal j)) :=
    funext fun ω => hYX ω _
  show Measurable[halfLineNaturalFiltration X hX t] fun ω => Y ω (Real.toNNReal j)
  rw [this]
  exact hf.comp (measurable_halfLineNaturalFiltration hX hj)

end Filtration

/-! ### The bound on `sup_{t ≤ T} ‖Xₙ(t)‖` -/

section SupBound

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
  [BorelSpace B] [SecondCountableTopology B] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodHalfLine B}

/-- The clipped norm `min(1, ‖x‖ / R)`. -/
private noncomputable def clipNorm (R : ℝ) (x : B) : ℝ := min 1 (‖x‖ / R)

omit [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] in
private theorem clipNorm_mem (R : ℝ) (hR : 0 < R) (x : B) : clipNorm R x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

omit [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] in
private theorem continuous_clipNorm (R : ℝ) : Continuous (clipNorm (B := B) R) :=
  continuous_const.min (continuous_norm.div_const _)

omit [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] in
private theorem dist_clipNorm_le {R : ℝ} (hR : 1 ≤ R) (x y : B) :
    dist (clipNorm R x) (clipNorm R y) ≤ dist x y := by
  have hR0 : 0 < R := by linarith
  rw [Real.dist_eq, clipNorm, clipNorm]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [← sub_div, abs_div, abs_of_pos hR0, div_le_iff₀ hR0, dist_eq_norm]
  exact (abs_norm_sub_norm_le x y).trans (le_mul_of_one_le_right (norm_nonneg _) hR)

/-- The clipped paths `t ↦ min(1, ‖z(t)‖ / R)`. -/
private noncomputable def clipPath (R : ℝ) (z : SkorokhodHalfLine B) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (clipNorm R ∘ (z : ℝ≥0 → B)) (z.isCadlag.continuous_comp
    (continuous_clipNorm R))

omit [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] in
private theorem clipPath_apply (R : ℝ) (z : SkorokhodHalfLine B) (t : ℝ≥0) :
    clipPath R z t = clipNorm R (z t) := rfl

omit [NormedSpace ℝ B] in
/-- **The hypotheses of Theorem 1.14.18 force `P*(sup_{t ≤ T} ‖Xₙ(t)‖ > Rₙ) → 0`** for every
`Rₙ ≥ 1` with `Rₙ → ∞`. The clipped processes `min(1, ‖Xₙ‖ / Rₙ)` satisfy the hypotheses of
`asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes` (their values lie in `[0, 1]`), so they
are asymptotically tight, and their marginals tend to `0` in outer probability on `S`; then
`AsymptoticallyTight.tendsto_measure_exists_lt_dist_skorokhodHalfLine` applies. -/
theorem tendsto_measure_exists_lt_norm_of_stoppingTimes [∀ n, SFinite (μ n)]
    (hX : ∀ n t, Measurable fun ω => X n ω t) {S : Set ℝ≥0}
    (hS : Dense S) (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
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
    (T : ℝ) {R : ℕ → ℝ} (hR1 : ∀ n, 1 ≤ R n) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => μ n {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ R n < ‖X n ω t‖}) atTop (𝓝 0) := by
  have hR0 : ∀ n, 0 < R n := fun n => by linarith [hR1 n]
  set U : ∀ n, Ω n → SkorokhodHalfLine ℝ := fun n ω => clipPath (R n) (X n ω) with hUdef
  have hUapp : ∀ n ω t, U n ω t = clipNorm (R n) (X n ω t) := fun _ _ _ => rfl
  have hU : ∀ n t, Measurable fun ω => U n ω t := fun n t =>
    (continuous_clipNorm (R n)).measurable.comp (hX n t)
  have hfilt : ∀ n, halfLineNaturalFiltration (U n) (hU n) ≤
      halfLineNaturalFiltration (X n) (hX n) := fun n =>
    halfLineNaturalFiltration_le_of_apply_eq (hX n) (hU n)
      (continuous_clipNorm (R n)).measurable (hUapp n)
  have hval : ∀ n ω t, U n ω t ∈ Icc (0 : ℝ) 1 := fun n ω t => clipNorm_mem _ (hR0 n) _
  have hdist : ∀ n ω s t, dist (U n ω s) (U n ω t) ≤ dist (X n ω s) (X n ω t) :=
    fun n ω s t => dist_clipNorm_le (hR1 n) _ _
  -- the clipped processes are asymptotically tight
  have htight : AsymptoticallyTight μ U atTop := by
    refine asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes hU hS
      (fun t _ => asymptoticallyTight_of_forall_mem (K := Icc 0 1) isCompact_Icc
        fun n ω => hval n ω t) (fun T' η hη => ⟨1, ?_⟩) (fun ε hε δ hδ0 hδa hδ => ?_)
      fun c τ hτ δ hδ0 hδa hδ v hv hvb r hr => ?_
    · have : ∀ n, {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T' ∧ 1 < ‖U n ω t‖} = ∅ :=
        fun n => eq_empty_of_forall_notMem fun ω ⟨t, _, ht⟩ => by
          have := hval n ω t
          rw [Real.norm_eq_abs, abs_of_nonneg this.1] at ht
          linarith [this.2]
      simp only [this, measure_empty]
      exact (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun _ => le_rfl)).trans_lt (ENNReal.ofReal_pos.2 hη)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hstart ε hε δ hδ0 hδa hδ) (fun n => zero_le) fun n => measure_mono fun ω hω => ?_
      exact lt_of_lt_of_le hω (hdist n ω _ _)
    · have hτ' : ∀ n, IsFinitelyDiscreteStoppingTime (halfLineNaturalFiltration (X n) (hX n)) 0
          c (τ n) := fun n =>
        ⟨(hτ n).1, (hτ n).2.1, fun t => hfilt n t _ ((hτ n).2.2 t)⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h3 c τ hτ' δ hδ0 hδa hδ v hv hvb r hr) (fun n => zero_le)
        fun n => measure_mono fun ω hω => ?_
      exact lt_of_lt_of_le hω (min_le_min (hdist n ω _ _) (hdist n ω _ _))
  -- the marginals of the clipped processes tend to `0`
  have hmarg0 : ∀ t ∈ S, ∀ r > 0, Tendsto (fun n => μ n {ω | r < dist (U n ω t) 0}) atTop
      (𝓝 0) := by
    intro t ht r hr
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    have hη : 0 < ε.toReal / 2 := half_pos (ENNReal.toReal_pos hε.ne' hεt)
    obtain ⟨M, hM⟩ := (hmarg t ht).exists_limsup_norm_gt_le hη
    have hlt : ENNReal.ofReal (ε.toReal / 2) < ε := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal hη.le hεt]
      exact half_lt_self (ENNReal.toReal_pos hε.ne' hεt)
    have e1 := eventually_lt_of_limsup_lt (hM.trans_lt hlt)
    have e2 : ∀ᶠ n in atTop, M ≤ r * R n :=
      (hR.const_mul_atTop hr).eventually_ge_atTop M
    filter_upwards [e1, e2] with n h1 h2
    refine le_trans (measure_mono fun ω hω => ?_) h1.le
    simp only [mem_ofPred_eq, dist_zero_right, hUapp, clipNorm, Real.norm_eq_abs] at hω ⊢
    have h0 : 0 ≤ min 1 (‖X n ω t‖ / R n) := le_min zero_le_one (div_nonneg (norm_nonneg _)
      (hR0 n).le)
    rw [abs_of_nonneg h0] at hω
    have : r < ‖X n ω t‖ / R n := lt_of_lt_of_le hω (min_le_right _ _)
    rw [lt_div_iff₀ (hR0 n)] at this
    linarith
  have hsupU := htight.tendsto_measure_exists_lt_dist_skorokhodHalfLine hS hmarg0 T
    one_half_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsupU (fun n => zero_le)
    fun n => measure_mono fun ω ⟨t, htT, ht⟩ => ⟨t, htT, ?_⟩
  rw [dist_zero_right, hUapp, Real.norm_eq_abs, clipNorm,
    min_eq_left ((one_le_div (hR0 n)).2 ht.le), abs_one]
  norm_num

omit [NormedSpace ℝ B] in
/-- **The hypotheses of Theorem 1.14.18 bound `sup_{t ≤ T} ‖Xₙ(t)‖` in outer probability**: for
every `T` and `η > 0` some `R` has `limsup P*(sup_{t ≤ T} ‖Xₙ(t)‖ > R) < η`. This is the
additional hypothesis of `asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes`, derived from
the book's hypotheses (it is also necessary for tightness, by the last sentence of
Theorem 1.14.17). -/
theorem limsup_measure_exists_lt_norm_lt_of_stoppingTimes [∀ n, SFinite (μ n)]
    (hX : ∀ n t, Measurable fun ω => X n ω t) {S : Set ℝ≥0}
    (hS : Dense S) (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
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
    (T : ℝ) {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, limsup (fun n => μ n {ω | ∃ t : ℝ≥0,
      (t : ℝ) ≤ T ∧ R < ‖X n ω t‖}) atTop < ENNReal.ofReal η :=
  exists_limsup_lt_of_forall_tendsto_atTop (f := fun n R => μ n {ω | ∃ t : ℝ≥0,
      (t : ℝ) ≤ T ∧ R < ‖X n ω t‖})
    (fun _ hR1 hR => tendsto_measure_exists_lt_norm_of_stoppingTimes hX hS hmarg hstart h3 T
      hR1 hR) hη

end SupBound

/-! ### Theorem 1.14.18 and Corollary 1.14.19 -/

section Theorem

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
  [BorelSpace B] [SecondCountableTopology B] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodHalfLine B}

/-- **Theorem 1.14.18** (p. 97): a sequence of maps `Xₙ` into `D[0, ∞)` with measurable
coordinates and values in a separable real Banach space (the book: Borel measurable maps, real
values) is asymptotically tight if
* `Xₙ(t)` is asymptotically tight for every `t` in a dense subset of `[0, ∞)`;
* `Xₙ(δₙ) − Xₙ(0) → 0` in outer probability for every `δₙ ↓ 0`; and
* for every finitely discrete, uniformly bounded sequence of `Xₙ`-stopping times `τₙ`, every
  `δₙ ↓ 0` and all measurable `vₙ` with `0 ≤ vₙ ≤ δₙ ∧ τₙ`,
  `‖Xₙ(τₙ + δₙ) − Xₙ(τₙ)‖ ∧ ‖Xₙ(τₙ) − Xₙ(τₙ − vₙ)‖ → 0` in outer probability.

These are the book's hypotheses; no bound on `sup_{t ≤ T} ‖Xₙ(t)‖` is assumed. Deviations, all
generalizations: the measures need only be s-finite, and the stopping times are exact stopping
times of `halfLineNaturalFiltration`. The proof derives the bound on `sup_{t ≤ T} ‖Xₙ(t)‖`
(`limsup_measure_exists_lt_norm_lt_of_stoppingTimes`) and applies
`asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements [CompleteSpace B]
    [∀ n, SFinite (μ n)] (hX : ∀ n t, Measurable fun ω => X n ω t) {S : Set ℝ≥0}
    (hS : Dense S) (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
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
  asymptoticallyTight_skorokhodHalfLine_of_stoppingTimes hX hS hmarg
    (fun T _ hη => limsup_measure_exists_lt_norm_lt_of_stoppingTimes hX hS hmarg hstart h3 T hη)
    hstart h3

omit [NormedSpace ℝ B] [SecondCountableTopology B] in
/-- The coordinates of a Borel measurable map into `D[0, ∞)` are measurable
(`measurable_skorokhodHalfLine_apply`, Lemma 1.14.14, p. 95). -/
theorem measurable_apply_of_measurable_skorokhodHalfLine
    [MeasurableSpace (SkorokhodHalfLine B)] [BorelSpace (SkorokhodHalfLine B)] {Ω' : Type*}
    [MeasurableSpace Ω'] {Y : Ω' → SkorokhodHalfLine B} (hY : Measurable Y) (t : ℝ≥0) :
    Measurable fun ω => Y ω t :=
  ((measurable_skorokhodHalfLine_apply (E := B) t).mono BorelSpace.measurable_eq.ge
    le_rfl).comp hY

/-- **Theorem 1.14.18** (p. 97) in the book's form for Borel measurable maps `Xₙ` into
`D[0, ∞)` (with the Borel σ-field of the Skorokhod topology), values in a separable real Banach
space: the coordinates are then measurable (`measurable_skorokhodHalfLine_apply`, Lemma 1.14.14),
and `asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements` applies. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements' [CompleteSpace B]
    [MeasurableSpace (SkorokhodHalfLine B)] [BorelSpace (SkorokhodHalfLine B)]
    [∀ n, SFinite (μ n)] (hXm : ∀ n, Measurable (X n)) {S : Set ℝ≥0}
    (hS : Dense S) (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hstart : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (Real.toNNReal (δ n))) (X n ω 0)}) atTop
        (𝓝 0))
    (h3 : ∀ c : ℝ, ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (halfLineNaturalFiltration (X n)
        (measurable_apply_of_measurable_skorokhodHalfLine (hXm n))) 0 c (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ v : ∀ n, Ω n → ℝ, (∀ n, Measurable (v n)) →
      (∀ n ω, 0 ≤ v n ω ∧ v n ω ≤ min (δ n) (τ n ω)) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r < min
        (dist (X n ω (Real.toNNReal (τ n ω + δ n))) (X n ω (Real.toNNReal (τ n ω))))
        (dist (X n ω (Real.toNNReal (τ n ω))) (X n ω (Real.toNNReal (τ n ω - v n ω))))})
        atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements _ hS hmarg hstart h3

/-- **Corollary 1.14.19 (Aldous's condition)** (p. 97): a sequence of maps `Xₙ` into `D[0, ∞)`
with measurable coordinates and values in a separable real Banach space (the book: Borel
measurable maps, real values) is asymptotically tight if `Xₙ(t)` is asymptotically tight for
every `t` in a dense set and `‖Xₙ(τₙ + δₙ) − Xₙ(τₙ)‖ → 0` in outer probability for every finitely
discrete, uniformly bounded sequence of `Xₙ`-stopping times `τₙ` and every `δₙ ↓ 0`. As on
p. 97, Aldous's condition gives the start condition of Theorem 1.14.18 (`τₙ = 0`) and its
two-sided condition (the minimum is at most the forward increment); no bound on
`sup_{t ≤ T} ‖Xₙ(t)‖` is assumed. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes [CompleteSpace B]
    [∀ n, SFinite (μ n)] (hX : ∀ n t, Measurable fun ω => X n ω t) {S : Set ℝ≥0}
    (hS : Dense S) (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (haldous : ∀ c : ℝ, ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (halfLineNaturalFiltration (X n) (hX n)) 0 c
        (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r <
        dist (X n ω (Real.toNNReal (τ n ω + δ n))) (X n ω (Real.toNNReal (τ n ω)))})
        atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements hX hS hmarg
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

/-- The moving jumps `1{1 + 1/(n + 1) ≤ ·}` on a one-point probability space. -/
private noncomputable def movingJumpBook (n : ℕ) (_ : Unit) : SkorokhodHalfLine ℝ :=
  halfLineJump (1 + 1 / (n + 1))

private theorem movingJumpBook_mem (n : ℕ) (ω : Unit) (t : ℝ≥0) :
    movingJumpBook n ω t = 0 ∨ movingJumpBook n ω t = 1 := by
  simp only [movingJumpBook, halfLineJump_apply]
  split_ifs <;> simp

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements`**: the moving
jumps `1{1 + 1/(n + 1) ≤ ·}` on a one-point probability space satisfy its hypotheses (they
violate Aldous's condition, at the times `τₙ = 1 + 1/(n + 1) − δₙ/2`). -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) movingJumpBook atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements
    (fun _ _ => measurable_const) dense_univ
    (fun t _ => asymptoticallyTight_of_forall_mem (K := {0, 1})
      (Set.toFinite _).isCompact fun n ω => ?_)
    (fun ε hε δ hδ0 _ hδ => ?_) fun c τ _ δ hδ0 _ _ v _ hvb r hr => ?_
  · rcases movingJumpBook_mem n ω t with h | h <;> simp [h]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ.eventually (gt_mem_nhds one_pos)] with n hn
    have h1 : ¬ (1 + 1 / (n + 1) : ℝ≥0) ≤ Real.toNNReal (δ n) := by
      rw [not_le, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hδ0 n).le]
      push_cast
      have : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
      linarith
    have h2 : ¬ (1 + 1 / (n + 1) : ℝ≥0) ≤ 0 := not_le.2 (by positivity)
    refine (measure_mono_null (fun ω hω => absurd hω ?_) measure_empty).symm
    simp only [mem_ofPred_eq, movingJumpBook, halfLineJump_apply, h1, h2, ↓reduceIte,
      dist_self, not_lt]
    exact hε.le
  · refine tendsto_const_nhds.congr fun n =>
      (measure_mono_null (fun ω hω => absurd hω ?_) measure_empty).symm
    simp only [mem_ofPred_eq, movingJumpBook, not_lt]
    rw [min_dist_halfLineJump_eq_zero _ _ _ _ (hδ0 n).le (hvb n ω).1]
    exact hr.le

/-- The moving ramps `t ↦ g_{3 + 1/(n + 1)}(t)`, continuous and `1`-Lipschitz, with values in
`[0, 1]`. -/
private noncomputable def movingRampBook (n : ℕ) (_ : Unit) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun t => halfLineTaper (3 + 1 / (n + 1)) t)
    ((continuous_halfLineTaper _).comp NNReal.continuous_coe).isCadlag

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes`**: the
moving ramps satisfy Aldous's condition (their increments over `δₙ` are at most `δₙ`) and have
asymptotically tight marginals. -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) movingRampBook atTop := by
  have hval : ∀ (n : ℕ) (ω : Unit) (t : ℝ≥0), movingRampBook n ω t ∈ Icc (0 : ℝ) 1 :=
    fun n ω t => ⟨halfLineTaper_nonneg _ _, halfLineTaper_le_one _ _⟩
  refine asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes
    (fun _ _ => measurable_const) dense_univ
    (fun t _ => asymptoticallyTight_of_forall_mem (K := Icc 0 1) isCompact_Icc
      fun n ω => hval n ω t) fun c τ hτ δ hδ0 _ hδ r hr => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hδ.eventually (gt_mem_nhds hr)] with n hn
  refine (measure_mono_null (fun ω hω => absurd hω ?_) measure_empty).symm
  have hτ0 := ((hτ n).1 ω).1
  have hd : dist ((Real.toNNReal (τ n ω + δ n) : ℝ≥0) : ℝ) (Real.toNNReal (τ n ω)) ≤ δ n := by
    rw [Real.coe_toNNReal _ (by linarith [hδ0 n]), Real.coe_toNNReal _ hτ0, Real.dist_eq,
      add_sub_cancel_left, abs_of_pos (hδ0 n)]
  have := (lipschitzWith_halfLineTaper (3 + 1 / (n + 1))).dist_le_mul
    ((Real.toNNReal (τ n ω + δ n) : ℝ≥0) : ℝ) (Real.toNNReal (τ n ω))
  rw [NNReal.coe_one, one_mul] at this
  simp only [mem_ofPred_eq, not_lt]
  exact (this.trans hd).trans hn.le

end Examples

end EmpiricalProcess
