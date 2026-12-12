/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.MarginalLimit
import EmpiricalProcess.Weak.Representation

/-!
# Theorem 1.5.4: tightness plus marginal convergence

van der Vaart and Wellner (2023), Theorem 1.5.4 (p. 34), sufficiency: a net
`Xα : Ωα → ℓ^∞(T)` that is asymptotically tight and whose finite-dimensional marginals
`(Xα(t₁), …, Xα(t_k))` converge weakly converges weakly to a tight Borel probability measure on
`ℓ^∞(T)` with those marginals. This is the "if" half of the first sentence of the theorem; the
converse is in `Weak.Marginals`, and the second clause (a version of the limiting process with
bounded paths) is not formalized. The marginals of the limit are identified through integrals
of bounded continuous functions on `ℝ^k`. The index set is assumed nonempty (`ℓ^∞(∅)` is a point).

The proof differs from the book's (Prohorov's theorem 1.3.9 for nets, Lemma 1.5.2 for
asymptotic measurability, then uniqueness of limit points through Lemma 1.5.3); here
`limFun_neg` gives `lim E* f(Xα) + lim E*(−f)(Xα) = 0`, which replaces Lemma 1.5.2.
Here the limit `L(f) = lim E* f(Xα)` is shown to exist for every
bounded continuous `f` directly: on a high-probability enlargement of a compact `K` given by
asymptotic tightness, `f(Xα)` is uniformly close to `f(step(Xα(t₁), …, Xα(t_k)))` for a finite
cover of `T` on whose pieces `K` oscillates little (`eventually_abs_outerExp_sub_integral_le`),
and the right side converges by marginal convergence. The functional `L` is linear, positive,
normalized and tight, hence integration against a tight Borel probability measure
(`exists_probabilityMeasure_of_tight_functional`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {T : Type*} [Nonempty T]
  {X : ∀ i, Ω i → LInf T}

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Approximation data for `f` at accuracy `ε`: a compact, a radius, a finite cover of `T`, a
choice of pieces and representatives, satisfying the hypotheses of
`eventually_abs_outerExp_sub_integral_le` for `f` and for `−f`. -/
theorem exists_approx_data (htight : AsymptoticallyTight μ X l) (f : LInf T →ᵇ ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (K : Set (LInf T)) (δ : ℝ) (k : ℕ) (P : Fin k → Set T) (jf : T → Fin k)
      (c : Fin k → T), 0 < δ ∧
      limsup (fun i => μ i {ω | X i ω ∉ thickening δ K}) l <
        ENNReal.ofReal (ε / (4 * ‖f‖ + 4)) ∧
      (∀ z ∈ K, ∀ w w' : LInf T, dist w z < 8 * δ → dist w' z < 8 * δ → |f w - f w'| < ε) ∧
      (∀ t, t ∈ P (jf t)) ∧ (∀ t, c (jf t) ∈ P (jf t)) ∧
      ∀ z ∈ K, ∀ j, ∀ s ∈ P j, ∀ t ∈ P j, |z s - z t| ≤ δ := by
  classical
  set ε' := ε / (4 * ‖f‖ + 4) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨K, hK, hKlim⟩ := htight (ε' / 2) (half_pos hε'0)
  obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact f.continuous hK hε
  set δ := θ / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k, P, hcov, hosc⟩ := exists_partition_osc_le hK hδ0
  let jf : T → Fin k := fun t => (hcov t).choose
  let c : Fin k → T := fun j => if h : (P j).Nonempty then h.some else Classical.arbitrary T
  refine ⟨K, δ, k, P, jf, c, hδ0, ?_, ?_, fun t => (hcov t).choose_spec, fun t => ?_, hosc⟩
  · exact lt_of_le_of_lt (hKlim δ hδ0)
      ((ENNReal.ofReal_lt_ofReal_iff hε'0).2 (half_lt_self hε'0))
  · intro z hz w w' hw hw'
    exact hθ z hz w w' (by rw [hδ] at hw; linarith) (by rw [hδ] at hw'; linarith)
  · have h : (P (jf t)).Nonempty := ⟨t, (hcov t).choose_spec⟩
    simp only [c]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact h.some_mem

variable (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))

/-- **The limit of outer expectations exists** for every bounded continuous `f`. -/
theorem exists_tendsto_outerExp [l.NeBot] (htight : AsymptoticallyTight μ X l)
    (hmarg : ∀ k (c : Fin k → T), WeakConv μ (fun i ω => coordVec c (X i ω)) l (Lm k c))
    (f : LInf T →ᵇ ℝ) : ∃ L : ℝ, Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 L) := by
  refine exists_tendsto_of_forall_eventually_near fun ε hε => ?_
  obtain ⟨K, δ, k, P, jf, c, hδ, hK, hθ, hjf, hc, hosc⟩ :=
    exists_approx_data htight f (show 0 < ε / 3 by positivity)
  refine ⟨∫ v, f (realStep jf v) ∂(Lm k c), ?_⟩
  have := eventually_abs_outerExp_sub_integral_le f (by positivity) hδ hK hθ hjf hc hosc
    (hmarg k c)
  filter_upwards [this] with i hi
  linarith

section Functional

variable [l.NeBot] (htight : AsymptoticallyTight μ X l)
  (hmarg : ∀ k (c : Fin k → T), WeakConv μ (fun i ω => coordVec c (X i ω)) l (Lm k c))

include htight hmarg

/-- The limit functional `L(f) = lim E* f(Xα)`. -/
noncomputable def limFun (f : LInf T →ᵇ ℝ) : ℝ :=
  (exists_tendsto_outerExp Lm htight hmarg f).choose

theorem tendsto_limFun (f : LInf T →ᵇ ℝ) :
    Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 (limFun Lm htight hmarg f)) :=
  (exists_tendsto_outerExp Lm htight hmarg f).choose_spec

theorem limFun_neg (f : LInf T →ᵇ ℝ) :
    limFun Lm htight hmarg (-f) = -limFun Lm htight hmarg f := by
  refine eq_neg_of_add_eq_zero_left (le_antisymm ?_ ?_)
  · -- `L(−f) + L(f) ≤ 6ε` for every `ε > 0`
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨K, δ, k, P, jf, c, hδ, hK, hθ, hjf, hc, hosc⟩ :=
      exists_approx_data htight f (show 0 < ε / 6 by positivity)
    have h1 := eventually_abs_outerExp_sub_integral_le f (by positivity) hδ hK hθ hjf hc hosc
      (hmarg k c)
    have hK' : limsup (fun i => μ i {ω | X i ω ∉ thickening δ K}) l <
        ENNReal.ofReal (ε / 6 / (4 * ‖-f‖ + 4)) := by rwa [norm_neg]
    have hθ' : ∀ z ∈ K, ∀ w w' : LInf T, dist w z < 8 * δ → dist w' z < 8 * δ →
        |(-f) w - (-f) w'| < ε / 6 := fun z hz w w' hw hw' => by
      have := hθ z hz w w' hw hw'
      have e : (-f) w - (-f) w' = -(f w - f w') := by simp; ring
      rw [e, abs_neg]; exact this
    have h2 := eventually_abs_outerExp_sub_integral_le (-f) (by positivity) hδ hK' hθ' hjf hc
      hosc (hmarg k c)
    have hl1 := le_of_tendsto ((tendsto_limFun Lm htight hmarg f).sub_const
      (∫ v, f (realStep jf v) ∂(Lm k c))).abs (h1.mono fun i hi => hi)
    have hl2 := le_of_tendsto ((tendsto_limFun Lm htight hmarg (-f)).sub_const
      (∫ v, (-f) (realStep jf v) ∂(Lm k c))).abs (h2.mono fun i hi => hi)
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at hl2
    rw [abs_le] at hl1 hl2
    linarith [hl1.1, hl1.2, hl2.1, hl2.2]
  · -- `0 ≤ L(−f) + L(f)`, from `0 = E* 0 ≤ E*(−f) + E* f`
    have hsum : Tendsto (fun i => (outerExp (μ i) fun ω => (-f) (X i ω)) +
        outerExp (μ i) fun ω => f (X i ω)) l
        (𝓝 (limFun Lm htight hmarg (-f) + limFun Lm htight hmarg f)) :=
      (tendsto_limFun Lm htight hmarg (-f)).add (tendsto_limFun Lm htight hmarg f)
    refine ge_of_tendsto' hsum fun i => ?_
    have := outerExp_add_le (μ := μ i) (isBoundedMap_comp (-f) (X i)) (isBoundedMap_comp f (X i))
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, neg_add_cancel] at this
    rw [outerExp_const] at this
    simpa using this

theorem limFun_add_le (f g : LInf T →ᵇ ℝ) :
    limFun Lm htight hmarg (f + g) ≤ limFun Lm htight hmarg f + limFun Lm htight hmarg g := by
  refine le_of_tendsto_of_tendsto' (tendsto_limFun Lm htight hmarg (f + g))
    ((tendsto_limFun Lm htight hmarg f).add (tendsto_limFun Lm htight hmarg g)) fun i => ?_
  have := outerExp_add_le (μ := μ i) (isBoundedMap_comp f (X i)) (isBoundedMap_comp g (X i))
  simpa using this

theorem limFun_add (f g : LInf T →ᵇ ℝ) :
    limFun Lm htight hmarg (f + g) = limFun Lm htight hmarg f + limFun Lm htight hmarg g := by
  refine le_antisymm (limFun_add_le Lm htight hmarg f g) ?_
  have h := limFun_add_le Lm htight hmarg (f + g) (-g)
  rw [show f + g + -g = f by abel, limFun_neg] at h
  linarith

theorem limFun_smul (a : ℝ) (f : LInf T →ᵇ ℝ) :
    limFun Lm htight hmarg (a • f) = a * limFun Lm htight hmarg f := by
  have hpos : ∀ b : ℝ, 0 < b → limFun Lm htight hmarg (b • f) = b * limFun Lm htight hmarg f := by
    intro b hb
    refine tendsto_nhds_unique (tendsto_limFun Lm htight hmarg (b • f)) ?_
    have := (tendsto_limFun Lm htight hmarg f).const_mul b
    refine this.congr fun i => ?_
    rw [← outerExp_const_mul (isBoundedMap_comp f (X i)) hb]
    rfl
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h := hpos (-a) (neg_pos.2 ha)
    rw [show a • f = -((-a) • f) by ext x; simp, limFun_neg, h]
    ring
  · have h0 : limFun Lm htight hmarg 0 = 0 := by
      have := limFun_neg Lm htight hmarg 0
      rw [neg_zero] at this
      linarith
    rw [zero_smul, zero_mul, h0]
  · exact hpos a ha

theorem limFun_nonneg (f : LInf T →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ limFun Lm htight hmarg f :=
  ge_of_tendsto' (tendsto_limFun Lm htight hmarg f) fun i =>
    const_le_outerExp (isBoundedMap_comp f (X i)) fun _ => hf _

theorem limFun_one : limFun Lm htight hmarg 1 = 1 :=
  tendsto_nhds_unique (tendsto_limFun Lm htight hmarg 1) (by
    simp only [BoundedContinuousFunction.coe_one, Pi.one_apply]
    simp_rw [outerExp_const]
    exact tendsto_const_nhds)

/-- **The limit functional is tight**: for the compact of asymptotic tightness at level `ε/2`,
`L f ≥ 1 − ε` whenever `f ≥ 0` and `f ≥ 1` on the compact. -/
theorem limFun_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (LInf T), IsCompact K ∧ ∀ f : LInf T →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∀ x ∈ K, 1 ≤ f x) →
      1 - ε ≤ limFun Lm htight hmarg f := by
  obtain ⟨K, hK, hKlim⟩ := htight (ε / 2) (half_pos hε)
  refine ⟨K, hK, fun f hf0 hf1 => ?_⟩
  refine le_of_forall_pos_le_add fun ζ hζ => ?_
  obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact f.continuous hK hζ
  have hev : ∀ᶠ i in l, μ i {ω | X i ω ∉ thickening θ K} < ENNReal.ofReal ε :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt (hKlim θ hθ0)
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)))
  suffices key : 1 - ε - ζ ≤ limFun Lm htight hmarg f by linarith
  refine ge_of_tendsto (tendsto_limFun Lm htight hmarg f) (hev.mono fun i hi => ?_)
  set A := {ω | X i ω ∉ thickening θ K}
  have hpt : ∀ ω, 1 - ζ ≤ f (X i ω) + A.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]; linarith [hf0 (X i ω)]
    · rw [indicator_of_notMem hω]
      obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 (not_not.1 hω)
      have := hθ z hz (X i ω) z hd (by rw [dist_self]; exact hθ0)
      have := hf1 z hz
      rw [abs_lt] at *
      linarith
  have h1 : 1 - ζ ≤ outerExp (μ i) (fun ω => f (X i ω)) + ((μ i) A).toReal := by
    have := outerExp_mono (μ := μ i) (⟨|1 - ζ|, fun _ => le_rfl⟩ : IsBoundedMap fun _ : Ω i =>
      1 - ζ) ((isBoundedMap_comp f (X i)).add ⟨1, fun ω => by
        by_cases h : ω ∈ A <;> simp [h]⟩) hpt
    rw [outerExp_const] at this
    refine this.trans ?_
    have := outerExp_add_indicator_le (μ := μ i) (isBoundedMap_comp f (X i)) A zero_le_one
    simpa using this
  have h2 : ((μ i) A).toReal ≤ ε := (ENNReal.toReal_lt_of_lt_ofReal hi).le
  linarith

end Functional

/-- **Theorem 1.5.4, sufficiency** (p. 34): an asymptotically tight net in `ℓ^∞(T)` whose
finite-dimensional marginals converge weakly converges weakly to a tight Borel probability
measure `ν` on `ℓ^∞(T)`, whose marginals are the limits of the marginals (identified through
integrals of bounded continuous functions). The converse is
`asymptoticallyTight_and_marginals_of_weakConv` (and the equivalence `weakConv_tight_iff`) in
`Weak.Marginals`; the versions clause of the theorem is not formalized. -/
theorem exists_weakConv_of_asymptoticallyTight [l.NeBot] (htight : AsymptoticallyTight μ X l)
    (hmarg : ∀ k (c : Fin k → T), WeakConv μ (fun i ω => coordVec c (X i ω)) l (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l ν ∧
      ∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c) := by
  obtain ⟨ν, hν, hint, htν⟩ := exists_probabilityMeasure_of_tight_functional
    (limFun Lm htight hmarg) (limFun_add Lm htight hmarg) (limFun_smul Lm htight hmarg)
    (limFun_nonneg Lm htight hmarg) (limFun_one Lm htight hmarg)
    fun ε hε => limFun_tight Lm htight hmarg hε
  refine ⟨ν, hν, htν, fun f => ?_, fun k c g => ?_⟩
  · rw [hint]; exact tendsto_limFun Lm htight hmarg f
  · have h := hint (g.compContinuous ⟨coordVec c, continuous_coordVec c⟩)
    rw [show (∫ z, (g.compContinuous ⟨coordVec c, continuous_coordVec c⟩) z ∂ν) =
      ∫ z, g (coordVec c z) ∂ν from rfl] at h
    rw [h]
    exact tendsto_nhds_unique (tendsto_limFun Lm htight hmarg _) (hmarg k c g)

end EmpiricalProcess
