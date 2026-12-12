/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.WeakConvergence
import EmpiricalProcess.Weak.Representation
import EmpiricalProcess.Weak.TightMarginal

/-!
# Weak convergence through approximating maps; spaces of locally bounded functions

van der Vaart and Wellner (2023), §1.6, pp. 41–44, together with the library's general
machinery behind the sufficiency halves of Theorems 1.5.4, 1.6.1 and 1.8.4.

## Main declarations

* `asymptoticallyTight_of_forall_isCompact`: in a complete space, compacts that may depend on the
  enlargement `δ` suffice for asymptotic tightness (used in the proofs of Theorem 1.6.1 and
  Lemma 1.8.1).
* `exists_weakConv_of_tendsto_outerExp`: an asymptotically tight, asymptotically measurable net
  for which every `lim E* f(Xα)` exists converges weakly to a tight Borel probability measure
  (replaces Prohorov's theorem 1.3.9 and Lemma 1.3.12 in the "unique limit point" arguments).
* `IsCompactApprox`, `exists_weakConv_of_approx`: weak convergence of an asymptotically tight
  net from weak convergence of `P_j(Xα)` for maps `P_j` approximating the identity near compacts.
* `eq_of_map_eq_of_isCompactApprox`: tight measures with equal images under such maps are equal
  (the general form of Lemmas 1.5.3 and 1.8.3).
* `LInfLoc S`: the space `ℓ^∞(T₁, T₂, …)` (p. 41), with its metric; `LInfLoc.completeSpace`
  (completeness, p. 41); restrictions `res`, extension by zero `extend`, `ofFun`, `toFun`,
  `ofFun_toFun`; `LInfLoc.tendsto_iff_forall_tendsto_res` (convergence is uniform convergence
  on every `Tᵢ`, p. 41).
* `asymptoticallyTight_linfLoc`, `exists_weakConv_linfLoc`, `WeakConv.res_linfLoc`,
  `weakConv_linfLoc_iff`: **Theorem 1.6.1** (p. 41), with the limit's restrictions identified.
* `exists_weakConv_linfLoc_of_marginals`: the remark after Theorem 1.6.1 (p. 42): marginal
  convergence plus asymptotic tightness of every restriction.

## Conventions and deviations (the library's own)

* `ℓ^∞(T₁, T₂, …)` is encoded as compatible families `(zₙ)ₙ`, `zₙ ∈ ℓ^∞(Sₙ)` (with `Sₙ` the
  book's `T_{n+1}`); this makes the metric a genuine metric without assuming `T = ⋃ₙ Sₙ`, and
  values off `⋃ₙ Sₙ` are not part of an element. The metric is the book's
  `∑ᵢ (‖z₁ − z₂‖_{Tᵢ} ∧ 1) 2^{-i}`. The sets are arbitrary for the space and its completeness;
  the weak convergence results assume them increasing, as the book does.
* "Converges weakly to a tight limit" is stated with an explicit tight Borel probability measure
  (`ENNReal.ofReal (1 − ε) ≤ ν K` for a compact `K`).
* The proof of Theorem 1.6.1 differs from the book's: instead of one compact obtained by a
  diagonal argument it uses, for each `δ`, the extension by zero of one compact of `ℓ^∞(Sₙ)`;
  instead of Lemma 1.3.13 and Prohorov's theorem it uses `exists_weakConv_of_approx` with the
  maps "restrict to `Sₙ`, extend by zero".

## Not formalized

* Lemma 1.6.2, Corollary 1.6.3, Problems 1.6.1–1.6.3, 1.6.5, 1.6.6 and a substitute for
  Problem 1.6.4 (convex processes) are in `EmpiricalProcess.Weak.ConvexProcesses`.
* The statement that under asymptotic equicontinuity the limit has continuous paths on each
  `Tᵢ` is available only through Addendum 1.5.8 (`ae_uniformContinuous_of_weakConv`) applied to
  the restrictions.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

/-! ### Tightness from compacts that may depend on the enlargement -/

section TightCriterion

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {E : Type*} [PseudoMetricSpace E] [CompleteSpace E] {X : ∀ i, Ω i → E}

/-- **Asymptotic tightness from `δ`-dependent compacts** (the library's own form of the
compactness step in the proofs of Theorem 1.5.6, p. 35, and Lemma 1.8.1, p. 50). In a complete
space, a net is asymptotically tight as soon as for all `ε, δ > 0` some compact `C` (which may
depend on `δ`) has `limsup P*(Xα ∉ C^δ) ≤ ε`. The proof of Lemma 1.8.1 in the book exhibits
such `δ`-dependent compacts only; this lemma supplies the missing passage to one compact. -/
theorem asymptoticallyTight_of_forall_isCompact
    (h : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ C : Set E, IsCompact C ∧
      limsup (fun i => μ i {ω | X i ω ∉ thickening δ C}) l ≤ ENNReal.ofReal ε) :
    AsymptoticallyTight μ X l := by
  classical
  intro ε hε
  set e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hedef
  have he : ∀ m, 0 < e m := fun m => by positivity
  set η : ℕ → ℝ := fun m => ε / 2 * (1 / 2) ^ m with hηdef
  have hη : ∀ m, 0 < η m := fun m => by positivity
  choose C hC hCl using fun m => h (η m) (e m / 2) (hη m) (half_pos (he m))
  have hnet : ∀ m, ∃ Z : Finset E, C m ⊆ ⋃ z ∈ Z, ball z (e m / 2) := fun m => by
    obtain ⟨t, htf, hts⟩ := Metric.totallyBounded_iff.1 (hC m).totallyBounded _ (half_pos (he m))
    exact ⟨htf.toFinset, by simpa using hts⟩
  choose Z hZ using hnet
  set K : ℕ → Set E := fun m => ⋃ z ∈ Z m, closedBall z (e m) with hKdef
  have hKc : ∀ m, IsClosed (K m) := fun m =>
    (Z m).finite_toSet.isClosed_biUnion fun z _ => isClosed_closedBall
  have hKZ : ∀ m, K m ⊆ ⋃ z ∈ Z m, closedBall z (e m) := fun m => le_rfl
  have hthick : ∀ m, thickening (e m / 2) (C m) ⊆ K m := by
    intro m x hx
    obtain ⟨c, hc, hxc⟩ := mem_thickening_iff.1 hx
    obtain ⟨z, hz, hcz⟩ := mem_iUnion₂.1 (hZ m hc)
    refine mem_iUnion₂.2 ⟨z, hz, mem_closedBall.2 ?_⟩
    have := dist_triangle x c z
    rw [mem_ball] at hcz
    linarith
  have hr : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨⋂ m, K m, isCompact_iInter_of_cover hKc hr hKZ, fun δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := exists_iInter_le_subset_thickening hKc hr hKZ hδ
  have hsub : ∀ i, {ω | X i ω ∉ thickening δ (⋂ j, K j)} ⊆
      ⋃ q ∈ Finset.range (m + 1), {ω | X i ω ∉ thickening (e q / 2) (C q)} := by
    intro i ω hω
    by_contra hout
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hout
    exact hω (hm (mem_iInter₂.2 fun q hq => hthick q (hout q hq)))
  calc limsup (fun i => μ i {ω | X i ω ∉ thickening δ (⋂ j, K j)}) l
      ≤ limsup (fun i => ∑ q ∈ Finset.range (m + 1),
          μ i {ω | X i ω ∉ thickening (e q / 2) (C q)}) l :=
        limsup_mono_ennreal fun i => (measure_mono (hsub i)).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ q ∈ Finset.range (m + 1),
          limsup (fun i => μ i {ω | X i ω ∉ thickening (e q / 2) (C q)}) l :=
        limsup_sum_le_ennreal _ _
    _ ≤ ∑ q ∈ Finset.range (m + 1), ENNReal.ofReal (η q) := Finset.sum_le_sum fun q _ => hCl q
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => (hη q).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hg := sum_geometric_two_le (m + 1)
        have : ∑ q ∈ Finset.range (m + 1), η q =
            ε / 2 * ∑ q ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ q := by
          rw [Finset.mul_sum]
        rw [this]
        nlinarith

end TightCriterion

/-! ### Weak convergence through convergent outer expectations and approximating maps -/

section Engine

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [MetricSpace D]
  [MeasurableSpace D] [BorelSpace D] {X : ∀ i, Ω i → D}

omit [∀ i, MeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (μ i)] [MetricSpace D]
  [MeasurableSpace D] [BorelSpace D] in
/-- Two bounded maps that differ by at most `ε` off a set `A` and by at most `c` everywhere have
outer expectations within `ε + c P*(A)`. -/
theorem abs_outerExp_sub_le_of_near {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {a b : Ω' → ℝ} (ha : IsBoundedMap a) (hb : IsBoundedMap b)
    (A : Set Ω') {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (hnear : ∀ ω, ω ∉ A → |a ω - b ω| ≤ ε)
    (hbd : ∀ ω, |a ω - b ω| ≤ c) :
    |outerExp ν a - outerExp ν b| ≤ ε + c * (ν A).toReal := by
  have key : ∀ {a b : Ω' → ℝ}, IsBoundedMap a → IsBoundedMap b →
      (∀ ω, ω ∉ A → |a ω - b ω| ≤ ε) → (∀ ω, |a ω - b ω| ≤ c) →
      outerExp ν a ≤ outerExp ν b + (ε + c * (ν A).toReal) := by
    intro a b ha hb hn hbd
    have hpt : a ≤ fun ω => (b ω + ε) + A.indicator (fun _ => c) ω := by
      intro ω
      by_cases hω : ω ∈ A
      · simp only [indicator_of_mem hω]
        linarith [(abs_le.1 (hbd ω)).2]
      · simp only [indicator_of_notMem hω, add_zero]
        linarith [(abs_le.1 (hn ω hω)).2]
    have hbε : IsBoundedMap fun ω => b ω + ε := hb.add_const ε
    have hind : IsBoundedMap (A.indicator fun _ : Ω' => c) := ⟨c, fun ω => by
      by_cases h : ω ∈ A <;> simp [h, abs_of_nonneg hc, hc]⟩
    calc outerExp ν a ≤ outerExp ν (fun ω => (b ω + ε) + A.indicator (fun _ => c) ω) :=
          outerExp_mono ha (hbε.add hind) hpt
      _ ≤ outerExp ν (fun ω => b ω + ε) + c * (ν A).toReal := outerExp_add_indicator_le hbε A hc
      _ = outerExp ν b + (ε + c * (ν A).toReal) := by rw [outerExp_add_const hb]; ring
  rw [abs_le]
  constructor
  · have := key hb ha (fun ω hω => by rw [abs_sub_comm]; exact hnear ω hω)
      (fun ω => by rw [abs_sub_comm]; exact hbd ω)
    linarith
  · have := key ha hb hnear hbd
    linarith

/-- **Weak convergence from convergent outer expectations** (the library's own form of the
"unique limit point" step in the proofs of Theorems 1.5.4, 1.6.1 and 1.8.4 of van der Vaart and
Wellner 2023, pp. 34, 42, 50). An asymptotically tight and asymptotically measurable net in a
metric space for which `lim E* f(Xα)` exists for every bounded continuous `f` converges weakly
to a tight Borel probability measure. Prohorov's theorem (Theorem 1.3.9) is not used: the limit
functional is linear by asymptotic measurability, and is represented by a measure through
`exists_probabilityMeasure_of_tight_functional`. -/
theorem exists_weakConv_of_tendsto_outerExp [l.NeBot] (htight : AsymptoticallyTight μ X l)
    (hmeas : AsymptoticallyMeasurable μ X l)
    (hlim : ∀ f : D →ᵇ ℝ, ∃ a : ℝ,
      Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 a)) :
    ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l ν := by
  choose Λ hΛ using hlim
  have hneg : ∀ f, Λ (-f) = -Λ f := by
    intro f
    have h1 : Tendsto (fun i => (outerExp (μ i) fun ω => f (X i ω)) +
        outerExp (μ i) fun ω => (-f) (X i ω)) l (𝓝 0) := by
      refine (hmeas f).congr fun i => ?_
      rw [innerExp_comp_neg]
      ring
    have := tendsto_nhds_unique ((hΛ f).add (hΛ (-f))) h1
    linarith
  have hadd_le : ∀ f g, Λ (f + g) ≤ Λ f + Λ g := fun f g =>
    le_of_tendsto_of_tendsto' (hΛ (f + g)) ((hΛ f).add (hΛ g)) fun i => by
      have := outerExp_add_le (μ := μ i) (isBoundedMap_comp f (X i)) (isBoundedMap_comp g (X i))
      simpa using this
  have hadd : ∀ f g, Λ (f + g) = Λ f + Λ g := by
    intro f g
    refine le_antisymm (hadd_le f g) ?_
    have h := hadd_le (f + g) (-g)
    rw [show f + g + -g = f by abel, hneg] at h
    linarith
  have hsmul : ∀ (a : ℝ) f, Λ (a • f) = a * Λ f := by
    intro a f
    have hpos : ∀ b : ℝ, 0 < b → Λ (b • f) = b * Λ f := by
      intro b hb
      refine tendsto_nhds_unique (hΛ (b • f)) ?_
      refine ((hΛ f).const_mul b).congr fun i => ?_
      rw [← outerExp_const_mul (isBoundedMap_comp f (X i)) hb]
      rfl
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := hpos (-a) (neg_pos.2 ha)
      rw [show a • f = -((-a) • f) by ext x; simp, hneg, h]
      ring
    · have h0 : Λ 0 = 0 := by
        have := hneg 0
        rw [neg_zero] at this
        linarith
      rw [zero_smul, zero_mul, h0]
    · exact hpos a ha
  have hnonneg : ∀ f : D →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f := fun f hf =>
    ge_of_tendsto' (hΛ f) fun i => const_le_outerExp (isBoundedMap_comp f (X i)) fun _ => hf _
  have hone : Λ 1 = 1 :=
    tendsto_nhds_unique (hΛ 1) (by
      simp only [BoundedContinuousFunction.coe_one, Pi.one_apply]
      simp_rw [outerExp_const]
      exact tendsto_const_nhds)
  have htightΛ : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧
      ∀ f : D →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∀ x ∈ K, 1 ≤ f x) → 1 - ε ≤ Λ f := by
    intro ε hε
    obtain ⟨K, hK, hKlim⟩ := htight (ε / 2) (half_pos hε)
    refine ⟨K, hK, fun f hf0 hf1 => ?_⟩
    refine le_of_forall_pos_le_add fun ζ hζ => ?_
    obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact f.continuous hK hζ
    have hev : ∀ᶠ i in l, μ i {ω | X i ω ∉ thickening θ K} < ENNReal.ofReal ε :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt (hKlim θ hθ0)
        ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)))
    suffices key : 1 - ε - ζ ≤ Λ f by linarith
    refine ge_of_tendsto (hΛ f) (hev.mono fun i hi => ?_)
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
  obtain ⟨ν, hν, hint, htν⟩ := exists_probabilityMeasure_of_tight_functional Λ hadd hsmul
    hnonneg hone htightΛ
  exact ⟨ν, hν, htν, fun f => by rw [hint]; exact hΛ f⟩

omit [MeasurableSpace D] [BorelSpace D] in
/-- The approximation property used in `exists_weakConv_of_approx`: maps `P j : D → D` such
that on a neighbourhood `K^δ` of any compact `K` some `P j` moves points by less than `ε`. -/
def IsCompactApprox {J : Type*} (P : J → D → D) : Prop :=
  ∀ K : Set D, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ j, ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ thickening δ K, dist (P j z) z < ε

omit [MeasurableSpace D] [BorelSpace D] in
/-- The basic estimate behind `exists_weakConv_of_approx`: for an asymptotically tight net and
approximating maps, `E* f(Xα)` and `E* f(P_j Xα)` are eventually `ε`-close, simultaneously for
`f` and `−f`. -/
theorem exists_eventually_abs_outerExp_sub_le (htight : AsymptoticallyTight μ X l)
    {J : Type*} {P : J → D → D} (hP : IsCompactApprox P) (f : D →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, ∀ᶠ i in l,
      |outerExp (μ i) (fun ω => f (X i ω)) - outerExp (μ i) (fun ω => f (P j (X i ω)))| ≤ ε ∧
      |outerExp (μ i) (fun ω => (-f) (X i ω)) - outerExp (μ i) (fun ω => (-f) (P j (X i ω)))|
        ≤ ε := by
  set η := ε / (4 * ‖f‖ + 4) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨K, hK, hKlim⟩ := htight (η / 2) (half_pos hη)
  obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact f.continuous hK (half_pos hε)
  obtain ⟨j, δ₀, hδ₀, hj⟩ := hP K hK (θ / 2) (half_pos hθ0)
  set δ := min δ₀ (θ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hθ0)
  refine ⟨j, ?_⟩
  have hev : ∀ᶠ i in l, μ i {ω | X i ω ∉ thickening δ K} < ENNReal.ofReal η :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt (hKlim δ hδ)
      ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη)))
  filter_upwards [hev] with i hi
  set A := {ω | X i ω ∉ thickening δ K}
  have hA : (μ i A).toReal ≤ η := (ENNReal.toReal_lt_of_lt_ofReal hi).le
  have hnear : ∀ ω, ω ∉ A → |f (X i ω) - f (P j (X i ω))| ≤ ε / 2 := by
    intro ω hω
    have hω' : X i ω ∈ thickening δ K := not_not.1 hω
    obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 hω'
    have h1 : dist (P j (X i ω)) (X i ω) < θ / 2 :=
      hj _ (thickening_mono (min_le_left _ _) K hω')
    have h2 : dist (X i ω) z < θ / 2 := lt_of_lt_of_le hd (min_le_right _ _)
    have h3 : dist (P j (X i ω)) z < θ := by
      have := dist_triangle (P j (X i ω)) (X i ω) z
      linarith
    exact (hθ z hz (X i ω) (P j (X i ω)) (by linarith) h3).le
  have hbd : ∀ ω, |f (X i ω) - f (P j (X i ω))| ≤ 2 * ‖f‖ := fun ω => by
    rw [← Real.dist_eq]; exact f.dist_le_two_norm _ _
  have hfin : ε / 2 + 2 * ‖f‖ * η ≤ ε := by
    rw [hηdef]
    have h4 : 2 * ‖f‖ * (ε / (4 * ‖f‖ + 4)) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg f]
    linarith
  have hc : 0 ≤ 2 * ‖f‖ := by positivity
  have hcA : 2 * ‖f‖ * (μ i A).toReal ≤ 2 * ‖f‖ * η := mul_le_mul_of_nonneg_left hA hc
  constructor
  · refine (abs_outerExp_sub_le_of_near (isBoundedMap_comp f (X i))
      (isBoundedMap_comp f (P j ∘ X i)) A hc (half_pos hε).le hnear hbd).trans ?_
    linarith
  · have hnear' : ∀ ω, ω ∉ A → |(-f) (X i ω) - (-f) (P j (X i ω))| ≤ ε / 2 := fun ω hω => by
      have := hnear ω hω
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply]
      rw [show -f (X i ω) - -f (P j (X i ω)) = -(f (X i ω) - f (P j (X i ω))) by ring, abs_neg]
      exact this
    have hbd' : ∀ ω, |(-f) (X i ω) - (-f) (P j (X i ω))| ≤ 2 * ‖f‖ := fun ω => by
      have := hbd ω
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply]
      rw [show -f (X i ω) - -f (P j (X i ω)) = -(f (X i ω) - f (P j (X i ω))) by ring, abs_neg]
      exact this
    refine (abs_outerExp_sub_le_of_near (isBoundedMap_comp (-f) (X i))
      (isBoundedMap_comp (-f) (P j ∘ X i)) A hc (half_pos hε).le hnear' hbd').trans ?_
    linarith

/-- **Weak convergence through approximating maps** (the library's own unification of the
sufficiency parts of Theorems 1.5.4, 1.6.1 and 1.8.4 of van der Vaart and Wellner 2023,
pp. 34, 42, 50). Let `Xα` be an asymptotically tight net in a metric space `D`, and let
`P j : D → D` be maps (no continuity or measurability is required) that approximate the identity
uniformly near every compact (`IsCompactApprox`). If every net `P j (Xα)` converges weakly, then
`Xα` converges weakly to a tight Borel probability measure. For `ℓ^∞(T₁, T₂, …)` the `P j` are
"restrict to `T_j` and extend by zero"; in a Hilbert space they are the orthogonal projections
onto finite-dimensional subspaces. -/
theorem exists_weakConv_of_approx [l.NeBot] (htight : AsymptoticallyTight μ X l)
    {J : Type*} {P : J → D → D} (hP : IsCompactApprox P) (L : J → Measure D)
    (hconv : ∀ j, WeakConv μ (fun i ω => P j (X i ω)) l (L j)) :
    ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l ν := by
  refine exists_weakConv_of_tendsto_outerExp htight (fun f => ?_) (fun f => ?_)
  · -- asymptotic measurability: `E* f(Xα) + E*(−f)(Xα) → 0`
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_eventually_abs_outerExp_sub_le htight hP f (show 0 < ε / 8 by
      positivity)
    have h1 := Metric.tendsto_nhds.1 (hconv j f) (ε / 8) (by positivity)
    have h2 := Metric.tendsto_nhds.1 (hconv j (-f)) (ε / 8) (by positivity)
    filter_upwards [hj, h1, h2] with i hi hi1 hi2
    rw [innerExp_comp_neg, Real.dist_eq, sub_zero, sub_neg_eq_add]
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg,
      Real.dist_eq] at hi1 hi2 hi ⊢
    rw [abs_lt] at hi1 hi2
    rw [abs_le, abs_le] at hi
    obtain ⟨⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hi
    rw [abs_lt]
    constructor <;> linarith [hi1.1, hi1.2, hi2.1, hi2.2]
  · refine exists_tendsto_of_forall_eventually_near fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_eventually_abs_outerExp_sub_le htight hP f (half_pos hε)
    refine ⟨∫ x, f x ∂(L j), ?_⟩
    have h1 := Metric.tendsto_nhds.1 (hconv j f) (ε / 2) (half_pos hε)
    filter_upwards [hj, h1] with i hi hi1
    rw [Real.dist_eq] at hi1
    calc _ ≤ |outerExp (μ i) (fun ω => f (X i ω)) - outerExp (μ i) (fun ω => f (P j (X i ω)))|
          + |outerExp (μ i) (fun ω => f (P j (X i ω))) - ∫ x, f x ∂(L j)| := abs_sub_le _ _ _
      _ ≤ ε := by linarith [hi.1]

end Engine

/-! ### The space `ℓ^∞(T₁, T₂, …)` -/

section Space

variable {T : Type*}

/-- **The space `ℓ^∞(T₁, T₂, …)`** (§1.6, p. 41) of real functions on `⋃ₙ Tₙ` that are bounded
on every `Tₙ`, encoded (the library's own convention) as compatible families of restrictions
`zₙ ∈ ℓ^∞(Tₙ)`: `zₘ(t) = zₙ(t)` for `t ∈ Tₘ ∩ Tₙ`. A function `z` on `T = ⋃ₙ Tₙ` bounded on each
`Tₙ` gives such a family (`LInfLoc.ofFun`) and every family arises in this way
(`LInfLoc.toFun`, `LInfLoc.ofFun_toFun`). The sets `S n` (the book's `T_{n+1}`) are arbitrary
here; the theorems below assume them increasing, as the book does. -/
structure LInfLoc (S : ℕ → Set T) where
  /-- The restriction `z|_{Sₙ} ∈ ℓ^∞(Sₙ)`. -/
  res : ∀ n, LInf (S n)
  compat : ∀ m n (t : T) (hm : t ∈ S m) (hn : t ∈ S n), res m ⟨t, hm⟩ = res n ⟨t, hn⟩

variable {S : ℕ → Set T}

namespace LInfLoc

theorem ext' {x y : LInfLoc S} (h : ∀ n, x.res n = y.res n) : x = y := by
  cases x; cases y; congr; exact funext h

theorem summable_term (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    Summable fun n => min (a n) 1 * (1 / 2 : ℝ) ^ (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (le_min (ha n) zero_le_one)
    (by positivity)) (fun n => ?_) ((summable_geometric_two).mul_left (1 / 2))
  calc min (a n) 1 * (1 / 2 : ℝ) ^ (n + 1) ≤ 1 * (1 / 2) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = 1 / 2 * (1 / 2) ^ n := by ring

/-- The metric `d(z, w) = ∑ₙ (‖z − w‖_{Sₙ} ∧ 1) 2^{-(n+1)}` (p. 41, with `i = n + 1`). -/
noncomputable instance : MetricSpace (LInfLoc S) where
  dist x y := ∑' n, min (dist (x.res n) (y.res n)) 1 * (1 / 2 : ℝ) ^ (n + 1)
  dist_self x := by simp
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z := by
    have hs := fun (u v : LInfLoc S) => summable_term (fun n => dist (u.res n) (v.res n))
      fun _ => dist_nonneg
    rw [← Summable.tsum_add (hs x y) (hs y z)]
    refine Summable.tsum_le_tsum (fun n => ?_) (hs x z) ((hs x y).add (hs y z))
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h := dist_triangle (x.res n) (y.res n) (z.res n)
    have ha : 0 ≤ dist (x.res n) (y.res n) := dist_nonneg
    have hb : 0 ≤ dist (y.res n) (z.res n) := dist_nonneg
    have hma := le_min ha zero_le_one
    have hmb := le_min hb zero_le_one
    rcases le_total (dist (x.res n) (y.res n)) 1 with h1 | h1 <;>
      rcases le_total (dist (y.res n) (z.res n)) 1 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans h
    · rw [min_eq_right h2]; linarith [min_le_right (dist (x.res n) (z.res n)) 1]
    · rw [min_eq_right h1]; linarith [min_le_right (dist (x.res n) (z.res n)) 1]
    · rw [min_eq_right h1, min_eq_right h2]
      linarith [min_le_right (dist (x.res n) (z.res n)) 1]
  eq_of_dist_eq_zero {x y} h := by
    refine ext' fun n => dist_eq_zero.1 ?_
    have hle := (summable_term (fun n => dist (x.res n) (y.res n)) fun _ => dist_nonneg).le_tsum n
      (fun m _ => mul_nonneg (le_min dist_nonneg zero_le_one) (by positivity))
    rw [h] at hle
    have hpos : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    have h0 : min (dist (x.res n) (y.res n)) 1 ≤ 0 :=
      le_of_mul_le_mul_right (by rw [zero_mul]; exact hle) hpos
    rcases le_total (dist (x.res n) (y.res n)) 1 with h1 | h1
    · rw [min_eq_left h1] at h0; exact le_antisymm h0 dist_nonneg
    · rw [min_eq_right h1] at h0; exact absurd h0 (by norm_num)

theorem dist_def (x y : LInfLoc S) :
    dist x y = ∑' n, min (dist (x.res n) (y.res n)) 1 * (1 / 2 : ℝ) ^ (n + 1) := rfl

/-- `(‖z − w‖_{Sₙ} ∧ 1) 2^{-(n+1)} ≤ d(z, w)`. -/
theorem min_dist_res_mul_le (x y : LInfLoc S) (n : ℕ) :
    min (dist (x.res n) (y.res n)) 1 * (1 / 2 : ℝ) ^ (n + 1) ≤ dist x y := by
  rw [dist_def]
  have := (summable_term (fun n => dist (x.res n) (y.res n)) fun _ => dist_nonneg).le_tsum n
    (fun m _ => mul_nonneg (le_min dist_nonneg zero_le_one) (by positivity))
  exact this

/-- If `‖z − w‖_{Sₙ} ≤ a` for `n ≤ N`, then `d(z, w) ≤ a + 2^{-(N+1)}`. -/
theorem dist_le_of_res_le {x y : LInfLoc S} {a : ℝ} (ha : 0 ≤ a) (N : ℕ)
    (h : ∀ n ≤ N, dist (x.res n) (y.res n) ≤ a) : dist x y ≤ a + (1 / 2 : ℝ) ^ (N + 1) := by
  set b : ℕ → ℝ := fun n => min (dist (x.res n) (y.res n)) 1 * (1 / 2 : ℝ) ^ (n + 1)
    with hbdef
  have hb : Summable b := summable_term (fun n => dist (x.res n) (y.res n)) fun _ => dist_nonneg
  have hb' : Summable fun k => b (k + (N + 1)) := (summable_nat_add_iff (N + 1)).2 hb
  have hgeo : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (N + 1) / 2 / 2 ^ k := by
    have := (summable_geometric_two).mul_left ((1 / 2 : ℝ) ^ (N + 1) / 2)
    refine this.congr fun k => ?_
    simp only [div_eq_mul_inv, one_mul, mul_assoc, inv_pow]
  change ∑' n, b n ≤ _
  rw [← hb.sum_add_tsum_nat_add (N + 1)]
  refine add_le_add ?_ ?_
  · calc ∑ n ∈ Finset.range (N + 1), b n
        ≤ ∑ n ∈ Finset.range (N + 1), a * (1 / 2 : ℝ) ^ (n + 1) := by
          refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (min_le_left _ _).trans (h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))
      _ = a / 2 * ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ a / 2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
      _ = a := by ring
  · calc ∑' k, b (k + (N + 1)) ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (N + 1) / 2 / 2 ^ k := by
          refine Summable.tsum_le_tsum (fun k => ?_) hb' hgeo
          calc b (k + (N + 1)) ≤ 1 * (1 / 2 : ℝ) ^ (k + (N + 1) + 1) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = (1 / 2 : ℝ) ^ (N + 1) / 2 / 2 ^ k := by
                rw [one_mul, pow_add, pow_add, one_div_pow, one_div_pow]; field_simp
      _ = (1 / 2 : ℝ) ^ (N + 1) := tsum_geometric_two' _

/-- If `‖z − w‖_{Sₙ} ≤ a` for all `n`, then `d(z, w) ≤ a`. -/
theorem dist_le_of_forall_res_le {x y : LInfLoc S} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ n, dist (x.res n) (y.res n) ≤ a) : dist x y ≤ a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine (dist_le_of_res_le ha N fun n _ => h n).trans ?_
  have : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  linarith

theorem dist_res_lt {x y : LInfLoc S} (n : ℕ) {ε : ℝ}
    (h : dist x y < min ε 1 * (1 / 2 : ℝ) ^ (n + 1)) : dist (x.res n) (y.res n) < ε := by
  by_contra hcon
  push Not at hcon
  have h1 := min_dist_res_mul_le x y n
  have h2 : min ε 1 ≤ min (dist (x.res n) (y.res n)) 1 := min_le_min_right _ hcon
  have h3 : min ε 1 * (1 / 2 : ℝ) ^ (n + 1) ≤ min (dist (x.res n) (y.res n)) 1 *
      (1 / 2 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith

/-- The restriction maps `z ↦ z|_{Sₙ}` are uniformly continuous. -/
theorem uniformContinuous_res (n : ℕ) : UniformContinuous fun x : LInfLoc S => x.res n :=
  Metric.uniformContinuous_iff.2 fun ε hε =>
    ⟨min ε 1 * (1 / 2 : ℝ) ^ (n + 1), by positivity, fun {_ _} h => dist_res_lt n h⟩

theorem continuous_res (n : ℕ) : Continuous fun x : LInfLoc S => x.res n :=
  (uniformContinuous_res n).continuous

/-- **Convergence in `ℓ^∞(T₁, T₂, …)` is uniform convergence on every `Tᵢ`** (p. 41). -/
theorem tendsto_iff_forall_tendsto_res {α : Type*} {F : Filter α} {u : α → LInfLoc S}
    {x : LInfLoc S} :
    Tendsto u F (𝓝 x) ↔ ∀ n, Tendsto (fun a => (u a).res n) F (𝓝 (x.res n)) := by
  refine ⟨fun h n => ((continuous_res n).tendsto x).comp h, fun h => ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hall : ∀ᶠ a in F, ∀ n ∈ Finset.range (N + 1), dist ((u a).res n) (x.res n) < ε / 4 :=
    (Finset.range (N + 1)).eventually_all.2 fun n _ =>
      Metric.tendsto_nhds.1 (h n) _ (by positivity)
  filter_upwards [hall] with a ha
  have := dist_le_of_res_le (x := u a) (y := x) (show 0 ≤ ε / 4 by positivity) N
    fun n hn => (ha n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).le
  have h2 : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  linarith

/-- **`ℓ^∞(T₁, T₂, …)` is complete** (p. 41). -/
instance completeSpace : CompleteSpace (LInfLoc S) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : ∀ n, ∃ c : LInf (S n), Tendsto (fun k => (u k).res n) atTop (𝓝 c) := fun n =>
    cauchySeq_tendsto_of_complete ((uniformContinuous_res n).comp_cauchySeq hu)
  choose c hc using hc
  have hev : ∀ n (t : S n), Continuous fun z : LInf (S n) => z t := fun n t =>
    LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z w => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs]
      exact abs_apply_sub_le z w t)
  have hcompat : ∀ m n (t : T) (hm : t ∈ S m) (hn : t ∈ S n), c m ⟨t, hm⟩ = c n ⟨t, hn⟩ := by
    intro m n t hm hn
    refine tendsto_nhds_unique (((hev m ⟨t, hm⟩).tendsto _).comp (hc m)) ?_
    refine (((hev n ⟨t, hn⟩).tendsto _).comp (hc n)).congr fun k => ?_
    exact ((u k).compat m n t hm hn).symm
  refine ⟨⟨c, hcompat⟩, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hall : ∀ᶠ k in atTop, ∀ n ∈ Finset.range (N + 1), dist ((u k).res n) (c n) < ε / 4 :=
    (Finset.range (N + 1)).eventually_all.2 fun n _ =>
      Metric.tendsto_nhds.1 (hc n) _ (by positivity)
  filter_upwards [hall] with k hk
  have := dist_le_of_res_le (x := u k) (y := ⟨c, hcompat⟩) (show 0 ≤ ε / 4 by positivity) N
    fun n hn => (hk n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).le
  have h2 : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  linarith

open Classical in
/-- Extension by zero of an element of `ℓ^∞(Sₙ)`. -/
noncomputable def extend (n : ℕ) (z : LInf (S n)) : LInfLoc S where
  res m := ⟨fun t => if h : (t : T) ∈ S n then z ⟨t, h⟩ else 0, memℓp_infty ⟨‖z‖, by
    rintro _ ⟨t, rfl⟩
    by_cases h : (t : T) ∈ S n
    · simp only [h, dite_true]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _
    · simp [h]⟩⟩
  compat _ _ _ _ _ := rfl

open Classical in
theorem extend_res_apply (n m : ℕ) (z : LInf (S n)) (t : S m) :
    (extend n z).res m t = if h : (t : T) ∈ S n then z ⟨t, h⟩ else 0 := rfl

/-- Extension by zero is `1`-Lipschitz. -/
theorem dist_extend_le (n : ℕ) (z w : LInf (S n)) : dist (extend n z) (extend n w) ≤ dist z w :=
  dist_le_of_forall_res_le dist_nonneg fun m => by
    rw [dist_eq_norm, dist_eq_norm]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, extend_res_apply]
    by_cases h : (t : T) ∈ S n
    · simp only [h, dite_true]
      have := abs_apply_sub_le z w ⟨t, h⟩
      rwa [Real.norm_eq_abs]
    · simp [h]

theorem continuous_extend (n : ℕ) : Continuous (extend (S := S) n) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul]; exact dist_extend_le n z w)

/-- For increasing `Sₙ`, restricting to `Sₙ` and extending by zero moves every point by at most
`2^{-(n+1)}`. -/
theorem dist_extend_res_le (hS : Monotone S) (n : ℕ) (x : LInfLoc S) :
    dist (extend n (x.res n)) x ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have := dist_le_of_res_le (x := extend n (x.res n)) (y := x) le_rfl n fun m hm => by
    have heq : (extend n (x.res n)).res m = x.res m := by
      ext t
      rw [extend_res_apply]
      simp only [hS hm t.2, ↓reduceDIte]
      exact x.compat n m t _ t.2
    rw [heq, dist_self]
  simpa using this

/-- The restriction-and-extension maps approximate the identity (`IsCompactApprox`). -/
theorem isCompactApprox_extend_res (hS : Monotone S) :
    IsCompactApprox fun n (x : LInfLoc S) => extend n (x.res n) := by
  intro K _ ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, 1, one_pos, fun z _ => (dist_extend_res_le hS n z).trans_lt ?_⟩
  have : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  linarith

noncomputable instance : MeasurableSpace (LInfLoc S) := borel _

instance : BorelSpace (LInfLoc S) := ⟨rfl⟩

end LInfLoc

end Space

namespace LInfLoc

variable {T : Type*} {S : ℕ → Set T}

/-- A function on `T` bounded on every `Sₙ`, as an element of `ℓ^∞(T₁, T₂, …)`. -/
noncomputable def ofFun (z : T → ℝ) (hz : ∀ n, BddAbove (range fun t : S n => |z t|)) :
    LInfLoc S where
  res n := ⟨fun t => z t, memℓp_infty (by simpa only [Real.norm_eq_abs] using hz n)⟩
  compat _ _ _ _ _ := rfl

theorem ofFun_res_apply (z : T → ℝ) (hz : ∀ n, BddAbove (range fun t : S n => |z t|)) (n : ℕ)
    (t : S n) : (ofFun z hz).res n t = z t := rfl

open Classical in
/-- The function on `T` represented by a compatible family (zero off `⋃ₙ Sₙ`). -/
noncomputable def toFun (x : LInfLoc S) (t : T) : ℝ :=
  if h : ∃ n, t ∈ S n then x.res (Nat.find h) ⟨t, Nat.find_spec h⟩ else 0

theorem toFun_eq (x : LInfLoc S) {n : ℕ} {t : T} (ht : t ∈ S n) : x.toFun t = x.res n ⟨t, ht⟩ := by
  have h : ∃ n, t ∈ S n := ⟨n, ht⟩
  rw [toFun, dite_eq_left_of_eq_true (eq_true h)]
  exact x.compat _ _ _ _ _

theorem toFun_ofFun (z : T → ℝ) (hz : ∀ n, BddAbove (range fun t : S n => |z t|)) {t : T}
    (ht : ∃ n, t ∈ S n) : (ofFun z hz).toFun t = z t := by
  obtain ⟨n, hn⟩ := ht
  rw [toFun_eq _ hn, ofFun_res_apply]

theorem abs_toFun_le (x : LInfLoc S) (n : ℕ) (t : S n) : |x.toFun t| ≤ ‖x.res n‖ := by
  rw [toFun_eq x t.2]
  exact abs_apply_le_norm (x.res n) t

/-- Every compatible family is the family of restrictions of its function `toFun`. -/
theorem ofFun_toFun (x : LInfLoc S) :
    ofFun x.toFun (fun n => ⟨‖x.res n‖, by rintro _ ⟨t, rfl⟩; exact abs_toFun_le x n t⟩) = x :=
  ext' fun n => by
    ext t
    exact toFun_eq x t.2

end LInfLoc

/-- **The space of locally bounded functions is not `ℓ^∞`** (non-vacuity of §1.6): with
`Sₙ = [−n, n]`, the unbounded identity function of `ℝ` is an element of
`ℓ^∞([−1, 1], [−2, 2], …)`. Convergence in this space is uniform convergence on every
`[−n, n]` (`LInfLoc.tendsto_iff_forall_tendsto_res`), that is, on compacta (p. 41). -/
noncomputable example : LInfLoc fun n : ℕ => Icc (-(n : ℝ)) n :=
  LInfLoc.ofFun id fun n => ⟨n, by
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    exact abs_le.2 ⟨ht.1, ht.2⟩⟩

example : Monotone fun n : ℕ => Icc (-(n : ℝ)) n := fun _ _ h =>
  Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 h)) (Nat.cast_le.2 h)

/-! ### Theorem 1.6.1 -/

section Theorem161

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {T : Type*} {S : ℕ → Set T} {X : ∀ i, Ω i → LInfLoc S}

/-- **Asymptotic tightness in `ℓ^∞(T₁, T₂, …)`** (proof of Theorem 1.6.1, p. 41): for
increasing `Sₙ`, a net is asymptotically tight as soon as each net of restrictions is
asymptotically tight in `ℓ^∞(Sₙ)`. The book glues compacts of all `ℓ^∞(Tᵢ)` into one compact by
a diagonal argument; here, for every `δ`, the extension by zero of one compact of `ℓ^∞(Sₙ)`
with `2^{-n} < δ` is used, and `asymptoticallyTight_of_forall_isCompact` does the rest. -/
theorem asymptoticallyTight_linfLoc (hS : Monotone S)
    (h : ∀ n, AsymptoticallyTight μ (fun i ω => (X i ω).res n) l) :
    AsymptoticallyTight μ X l := by
  refine asymptoticallyTight_of_forall_isCompact fun ε δ hε hδ => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨K, hK, hKl⟩ := h n ε hε
  refine ⟨LInfLoc.extend n '' K, hK.image (LInfLoc.continuous_extend n), ?_⟩
  refine (limsup_mono_ennreal fun i => measure_mono ?_).trans (hKl (δ / 2) (half_pos hδ))
  intro ω hω hmem
  apply hω
  obtain ⟨k, hk, hd⟩ := mem_thickening_iff.1 hmem
  refine mem_thickening_iff.2 ⟨LInfLoc.extend n k, mem_image_of_mem _ hk, ?_⟩
  have h1 := LInfLoc.dist_extend_res_le hS n (X i ω)
  have h2 := LInfLoc.dist_extend_le n ((X i ω).res n) k
  have h3 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  rw [dist_comm] at h1
  calc dist (X i ω) (LInfLoc.extend n k)
      ≤ dist (X i ω) (LInfLoc.extend n ((X i ω).res n)) +
          dist (LInfLoc.extend n ((X i ω).res n)) (LInfLoc.extend n k) := dist_triangle _ _ _
    _ < δ := by linarith

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- **Theorem 1.6.1, sufficiency** (p. 41), with the limit identified: for increasing `Sₙ`, if
every net of restrictions `Xα|_{Sₙ}` converges weakly in `ℓ^∞(Sₙ)` to a tight Borel probability
measure `Lₙ`, then `Xα` converges weakly in `ℓ^∞(T₁, T₂, …)` to a tight Borel probability
measure `ν` whose restrictions are the `Lₙ`. The proof avoids Prohorov's theorem and Lemma
1.3.13 (see `exists_weakConv_of_approx`). -/
theorem exists_weakConv_linfLoc (hS : Monotone S) [l.NeBot] (L : ∀ n, Measure (LInf (S n)))
    [∀ n, IsProbabilityMeasure (L n)]
    (hLt : ∀ n, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (S n)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L n K)
    (hconv : ∀ n, WeakConv μ (fun i ω => (X i ω).res n) l (L n)) :
    ∃ ν : Measure (LInfLoc S), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInfLoc S), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l ν ∧ ∀ n, ν.map (fun x : LInfLoc S => x.res n) = L n := by
  have htight := asymptoticallyTight_linfLoc hS fun n =>
    (hconv n).asymptoticallyTight_of_isTight (hLt n)
  obtain ⟨ν, hν, hνt, hw⟩ := exists_weakConv_of_approx htight
    (LInfLoc.isCompactApprox_extend_res hS) (fun n => (L n).map (LInfLoc.extend n))
    fun n => (hconv n).map (LInfLoc.continuous_extend n)
  refine ⟨ν, hν, hνt, hw, fun n => ?_⟩
  have : IsProbabilityMeasure (ν.map fun x : LInfLoc S => x.res n) :=
    (Measure.isProbabilityMeasure_map_iff
      (LInfLoc.continuous_res n).measurable.aemeasurable).2 inferInstance
  exact WeakConv.unique (hw.map (LInfLoc.continuous_res n)) (hconv n)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Theorem 1.6.1, necessity** (p. 41): restrictions of a weakly convergent net converge
weakly to the restricted limit (continuous mapping), and restrictions of a tight probability
measure are tight probability measures. -/
theorem WeakConv.res_linfLoc {ν : Measure (LInfLoc S)} [IsProbabilityMeasure ν]
    (h : WeakConv μ X l ν)
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInfLoc S), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (n : ℕ) :
    ∃ L : Measure (LInf (S n)), L = ν.map (fun x : LInfLoc S => x.res n) ∧
      IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (S n)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv μ (fun i ω => (X i ω).res n) l L := by
  have hc : Continuous fun x : LInfLoc S => x.res n := LInfLoc.continuous_res n
  -- `WeakConv.map` assumes probability measures `μ i`; the direct proof does not
  have h3 : WeakConv μ (fun i ω => (X i ω).res n) l (ν.map fun x : LInfLoc S => x.res n) :=
    fun f => by
      rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      exact h (f.compContinuous ⟨fun x : LInfLoc S => x.res n, hc⟩)
  exact ⟨ν.map (fun x : LInfLoc S => x.res n), rfl,
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance,
    isTight_map_of_continuous hνt hc, h3⟩

/-- **Theorem 1.6.1** (p. 41): for increasing `Sₙ`, a net in `ℓ^∞(T₁, T₂, …)` converges weakly
to a tight Borel probability measure if and only if every net of restrictions `Xα|_{Sₙ}`
converges weakly to a tight Borel probability measure on `ℓ^∞(Sₙ)`. -/
theorem weakConv_linfLoc_iff (hS : Monotone S) [l.NeBot] :
    (∃ ν : Measure (LInfLoc S), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInfLoc S), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l ν) ↔
    ∀ n, ∃ L : Measure (LInf (S n)), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (S n)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv μ (fun i ω => (X i ω).res n) l L := by
  constructor
  · rintro ⟨ν, hν, hνt, h⟩ n
    obtain ⟨L, -, hL⟩ := h.res_linfLoc hνt n
    exact ⟨L, hL⟩
  · intro h
    choose L hL hLt hconv using h
    obtain ⟨ν, hν, hνt, hw, -⟩ := exists_weakConv_linfLoc hS L hLt hconv
    exact ⟨ν, hν, hνt, hw⟩

/-- **Weak convergence in `ℓ^∞(T₁, T₂, …)` through marginals and tightness** (the remark after
Theorem 1.6.1, p. 42): for increasing `Sₙ`, if every restriction `Xα|_{Sₙ}` is
asymptotically tight in `ℓ^∞(Sₙ)` (for instance asymptotically uniformly equicontinuous for a
totally bounded semimetric, `asymptoticallyTight_of_equicontinuous`) and all finite-dimensional
marginals converge, then `Xα` converges weakly to a tight Borel probability measure. -/
theorem exists_weakConv_linfLoc_of_marginals (hS : Monotone S) [l.NeBot]
    (htight : ∀ n, AsymptoticallyTight μ (fun i ω => (X i ω).res n) l)
    (Lm : ∀ n k, (Fin k → S n) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ n k (c : Fin k → S n),
      WeakConv μ (fun i ω => coordVec c ((X i ω).res n)) l (Lm n k c)) :
    ∃ ν : Measure (LInfLoc S), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInfLoc S), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l ν := by
  refine (weakConv_linfLoc_iff hS).2 fun n => ?_
  rcases (S n).eq_empty_or_nonempty with he | hne
  · -- `ℓ^∞(∅)` is a point: the restrictions converge to the Dirac measure at `0`
    have hz : ∀ z : LInf (S n), z = 0 := fun z => by
      ext t
      exact absurd t.2 (by simp [he])
    refine ⟨Measure.dirac 0, inferInstance, fun ε hε => ⟨{0}, isCompact_singleton, ?_⟩,
      fun f => ?_⟩
    · rw [Measure.dirac_apply_of_mem (mem_singleton _)]
      exact ENNReal.ofReal_le_one.2 (by linarith)
    · have hc : ∀ i, outerExp (μ i) (fun ω => f ((X i ω).res n)) = f 0 := fun i => by
        have : (fun ω => f ((X i ω).res n)) = fun _ => f 0 :=
          funext fun ω => by rw [hz ((X i ω).res n)]
        rw [this, outerExp_const]
      simp_rw [hc, integral_dirac]
      exact tendsto_const_nhds
  have : Nonempty (S n) := hne.to_subtype
  obtain ⟨L, hL, hLt, hw, -⟩ := exists_weakConv_of_asymptoticallyTight (Lm n) (htight n) (hmarg n)
  exact ⟨L, hL, hLt, hw⟩

end Theorem161

/-! ### Tight measures are determined by their images under approximating maps -/

section Uniqueness

variable {D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]

/-- For a tight probability measure, `∫ f dν` and `∫ f ∘ P dν` are close when `f` changes by less
than `ε` under `P` on a compact `K` of mass at least `1 − η`. -/
theorem abs_integral_sub_integral_comp_le {ν : Measure D} [IsProbabilityMeasure ν]
    (f : D →ᵇ ℝ) {P : D → D} (hPm : Measurable P) {K : Set D} (hK : IsCompact K) {ε η : ℝ}
    (hε : 0 ≤ ε) (hKν : ENNReal.ofReal (1 - η) ≤ ν K) (hfK : ∀ z ∈ K, |f z - f (P z)| ≤ ε) :
    |∫ x, f x ∂ν - ∫ x, f (P x) ∂ν| ≤ ε + 2 * ‖f‖ * η := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hfi : Integrable (fun x => f x) ν := f.integrable ν
  have hfPi : Integrable (fun x => f (P x)) ν := by
    refine Integrable.mono' (integrable_const ‖f‖)
      (f.continuous.measurable.comp hPm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact f.norm_coe_le_norm (P x)
  have hgi : Integrable (fun x => ε + Kᶜ.indicator (fun _ => 2 * ‖f‖) x) ν :=
    (integrable_const ε).add ((integrable_const _).indicator hKm.compl)
  have hbd : ∀ x, ‖f x - f (P x)‖ ≤ ε + Kᶜ.indicator (fun _ => 2 * ‖f‖) x := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ K
    · rw [indicator_of_notMem (show x ∉ Kᶜ from not_not.2 hx), add_zero]
      exact hfK x hx
    · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
      have := f.dist_le_two_norm x (P x)
      rw [Real.dist_eq] at this
      linarith
  have hint := norm_integral_le_of_norm_le hgi (ae_of_all _ hbd)
  rw [integral_sub hfi hfPi, Real.norm_eq_abs] at hint
  have hcompl : ν.real Kᶜ ≤ η := by
    rcases le_or_gt η 1 with hη | hη
    · rw [measureReal_compl hKm, probReal_univ, sub_le_comm]
      have := ENNReal.toReal_mono (measure_ne_top ν K) hKν
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    · exact (measureReal_le_one).trans hη.le
  have hval : ∫ x, (ε + Kᶜ.indicator (fun _ => 2 * ‖f‖) x) ∂ν = ε + 2 * ‖f‖ * ν.real Kᶜ := by
    rw [integral_add (integrable_const ε) ((integrable_const _).indicator hKm.compl),
      integral_const, integral_indicator_const _ hKm.compl, probReal_univ, one_smul, smul_eq_mul,
      mul_comm]
  rw [hval] at hint
  have : 2 * ‖f‖ * ν.real Kᶜ ≤ 2 * ‖f‖ * η :=
    mul_le_mul_of_nonneg_left hcompl (by positivity)
  linarith

/-- **Tight measures are determined by their images under approximating maps** (the library's
own general form of Lemma 1.5.3, p. 34, and Lemma 1.8.3, p. 50, of van der Vaart and Wellner
2023). If `P j : D → D` are measurable maps with the approximation property `IsCompactApprox`
and two tight Borel probability measures have the same image under every `P j`, they are
equal. -/
theorem eq_of_map_eq_of_isCompactApprox {ν₁ ν₂ : Measure D} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂]
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₁ K)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₂ K)
    {J : Type*} {P : J → D → D} (hP : IsCompactApprox P) (hPm : ∀ j, Measurable (P j))
    (heq : ∀ j, ν₁.map (P j) = ν₂.map (P j)) : ν₁ = ν₂ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine eq_of_forall_dist_le fun c hc => ?_
  rw [Real.dist_eq]
  set ε := c / (4 * ‖f‖ + 4) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨K₁, hK₁, hK₁ν⟩ := h₁ ε hε
  obtain ⟨K₂, hK₂, hK₂ν⟩ := h₂ ε hε
  have hK : IsCompact (K₁ ∪ K₂) := hK₁.union hK₂
  obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact f.continuous hK hε
  obtain ⟨j, δ, hδ, hj⟩ := hP _ hK θ hθ0
  have hfK : ∀ z ∈ K₁ ∪ K₂, |f z - f (P j z)| ≤ ε := fun z hz =>
    (hθ z hz z (P j z) (by rw [dist_self]; exact hθ0)
      (hj z (self_subset_thickening hδ _ hz))).le
  have e1 := abs_integral_sub_integral_comp_le f (hPm j) hK hε.le
    (hK₁ν.trans (measure_mono subset_union_left)) hfK
  have e2 := abs_integral_sub_integral_comp_le f (hPm j) hK hε.le
    (hK₂ν.trans (measure_mono subset_union_right)) hfK
  have hmap : ∫ x, f (P j x) ∂ν₁ = ∫ x, f (P j x) ∂ν₂ := by
    rw [← integral_map (hPm j).aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_map (hPm j).aemeasurable f.continuous.aestronglyMeasurable, heq j]
  rw [hmap] at e1
  have hεc : ε * (4 * ‖f‖ + 4) = c := by rw [hεdef]; field_simp
  have hfin : 2 * (ε + 2 * ‖f‖ * ε) ≤ c := by rw [← hεc]; nlinarith [norm_nonneg f]
  calc |∫ x, f x ∂ν₁ - ∫ x, f x ∂ν₂|
      ≤ |∫ x, f x ∂ν₁ - ∫ x, f (P j x) ∂ν₂| + |∫ x, f x ∂ν₂ - ∫ x, f (P j x) ∂ν₂| := by
        have := abs_sub_le (∫ x, f x ∂ν₁) (∫ x, f (P j x) ∂ν₂) (∫ x, f x ∂ν₂)
        rwa [abs_sub_comm (∫ x, f (P j x) ∂ν₂)] at this
    _ ≤ c := by linarith

end Uniqueness

end EmpiricalProcess
