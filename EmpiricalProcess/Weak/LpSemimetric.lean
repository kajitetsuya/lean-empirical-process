/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.BoundedFunctions

/-!
# The `L_p` semimetrics of a tight law on `ℓ^∞(T)`: Lemma 1.5.9

van der Vaart and Wellner (2023), Lemma 1.5.9 (p. 38), statements (i)–(iii). The first
statement of the lemma is `exists_pseudoMetric_of_isTight` (`Weak.BoundedFunctions`).

Let `ν` be a tight Borel probability measure on `ℓ^∞(T)` (the law of a tight Borel measurable
map `X`) and `p > 0`. Write `m_p(s, t) = E|X(s) − X(t)|^p = ∫ |z(s) − z(t)|^p dν(z) ∈ [0, ∞]`
(`incMoment`) and `ρ_p = m_p^{1/(p ∨ 1)}` (`lpSemimetric`, the book's semimetric of p. 37).

## Main declarations

* `incMoment_le`: the quasi-triangle inequality `m_p(a, c) ≤ 2^p (m_p(a, b) + m_p(b, c))`.
* `ae_uniformContinuous_incMoment`, `ae_uniformContinuous_lpSemimetric`: **for every tight `ν`
  and every `p > 0`, almost all paths are uniformly `ρ_p`-continuous.** This is not stated in the
  book; it shows that the second half of condition (i) of Lemma 1.5.9 always holds (the
  library's own result, see Deviations).
* `TotallyBoundedLpPaths.meanUCForPathUC`, `MeanUCForPathUC.existsTotallyBoundedMeanUC`,
  `ExistsTotallyBoundedMeanUC.totallyBoundedLpPaths`, `tfae_lpSemimetric`:
  **Lemma 1.5.9, (i) ⇔ (ii) ⇔ (iii)** (p. 38):
  (i) `T` is totally bounded for `ρ_p` and almost all paths are uniformly `ρ_p`-continuous;
  (ii) for every semimetric `ρ` for which almost all paths are uniformly `ρ`-continuous, the map
  `t ↦ X(t)` is uniformly `ρ`-continuous in `p`-th mean;
  (iii) there is a semimetric `ρ` for which `T` is totally bounded, `t ↦ X(t)` is uniformly
  `ρ`-continuous in `p`-th mean and almost all paths are uniformly `ρ`-continuous.
* `totallyBoundedLpPaths_iff_totallyBounded`: given the previous point, (i) holds iff `T` is
  totally bounded for `ρ_p`.
* `TotallyBoundedLpPaths`, `MeanUCForPathUC`, `ExistsTotallyBoundedMeanUC`,
  `UniformContinuousMean`: the three conditions and
  uniform continuity in `p`-th mean, as named propositions.

## Conventions

* `ρ_p` may take the value `∞` (the expectations need not be finite, p. 37), so it is a function
  `T → T → ℝ≥0∞`. Total boundedness of `T` for `ρ_p` is stated as: for every `ε > 0` there is a
  finite `F ⊆ T` with every `t` within `ρ_p`-distance `ε` of some point of `F`. Uniform
  `ρ_p`-continuity of a path `z` is: for every `ε > 0` there is `δ > 0` with `|z(s) − z(t)| < ε`
  whenever `ρ_p(s, t) < δ`.
* Semimetrics `ρ` in (ii) and (iii) are `PseudoMetricSpace T` structures, passed explicitly, as
  in `Weak.BoundedFunctions`. "Uniformly `ρ`-continuous in `p`-th mean" (the book:
  `E|X(s_n) − X(t_n)|^p → 0` whenever `ρ(s_n, t_n) → 0`) is stated in the equivalent `ε`–`δ`
  form: for every `ε > 0` there is `δ > 0` with `m_p(s, t) < ε` whenever `ρ(s, t) < δ`.

## Deviations

* **(iii) ⇒ (i), uniform `ρ_p`-continuity of the paths.** The book extends the paths to the
  compact `ρ`-completion of `T` and takes a countable dense subset of the pairs of the completion
  at `ρ_p`-distance zero. Here the argument is run inside `ℓ^∞(K)` for a compact `K ⊆ ℓ^∞(T)`:
  the evaluations `e_t = (z ↦ z(t))` form a totally bounded subset of `ℓ^∞(K)`, whose closure `E`
  is compact; the pairs `(g, h) ∈ E × E` with `∫_K |g − h|^p dν = 0` have a countable dense
  subset, and off a null set every such pair agrees at `z`. If a path `z ∈ K` were not uniformly
  `ρ_p`-continuous, a subsequence of pairs `(e_{s_n}, e_{t_n})` with `m_p(s_n, t_n) → 0` and
  `|z(s_n) − z(t_n)| ≥ ε` would converge in `E × E` to a pair with `∫_K |g − h|^p dν = 0` (by
  Fatou's lemma) and `g(z) ≠ h(z)`. This argument uses neither (iii) nor total boundedness of `T`
  for `ρ_p`, so it proves `ae_uniformContinuous_incMoment` for every tight `ν`.
* **(i) ⇒ (ii).** The book passes to the `ρ_p`-completion and to `L_p` limits. Here: take a
  finite `ρ_p`-net `F`; for a pair `(a, b)` of points of `F`, if there are `s, t` with `ρ(s, t)`
  arbitrarily small within `η` of `a` and `b`, then `m_p(a, b) ≤ 2^{p+1} η` by Fatou's lemma
  (because `X(s_n) − X(t_n) → 0` almost surely). The finitely many remaining pairs give a
  positive `δ`. Only total boundedness for `ρ_p` is used.

## Related files

Example 1.5.10 is in `Weak.GaussianLimit`. The closing remark of Lemma 1.5.9 ("In particular,
if `T` is compact for a semimetric `ρ` such that `t ↦ E|X(t)|^p` and almost all paths are
`ρ`-continuous, then (i) holds") is `totallyBoundedLpPaths_of_compactSpace` in
`Weak.LpSemimetricCompact`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {T : Type*}

/-! ### The moment of increments and `ρ_p` -/

/-- The `p`-th moment of the increments, `m_p(s, t) = ∫ |z(s) − z(t)|^p dν(z) ∈ [0, ∞]`. -/
noncomputable def incMoment (ν : Measure (LInf T)) (p : ℝ) (s t : T) : ℝ≥0∞ :=
  ∫⁻ z, ‖z s - z t‖ₑ ^ p ∂ν

/-- The semimetric `ρ_p(s, t) = (E|X(s) − X(t)|^p)^{1/(p ∨ 1)}` of p. 37, with values in
`[0, ∞]`. -/
noncomputable def lpSemimetric (ν : Measure (LInf T)) (p : ℝ) (s t : T) : ℝ≥0∞ :=
  incMoment ν p s t ^ (1 / max p 1)

theorem measurable_enorm_sub_rpow (s t : T) (p : ℝ) :
    Measurable fun z : LInf T => ‖z s - z t‖ₑ ^ p :=
  (((continuous_apply_linf s).sub (continuous_apply_linf t)).measurable.eNorm).pow_const p

theorem incMoment_comm (ν : Measure (LInf T)) (p : ℝ) (s t : T) :
    incMoment ν p s t = incMoment ν p t s := by
  simp only [incMoment, enorm_sub_rev]

theorem enorm_add_rpow_le (x y : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ‖x + y‖ₑ ^ p ≤ 2 ^ p * (‖x‖ₑ ^ p + ‖y‖ₑ ^ p) := by
  have h1 : ‖x + y‖ₑ ≤ 2 * max ‖x‖ₑ ‖y‖ₑ := by
    refine (eNorm_add_le x y).trans ?_
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc ‖x + y‖ₑ ^ p ≤ (2 * max ‖x‖ₑ ‖y‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 hp
    _ = 2 ^ p * (max ‖x‖ₑ ‖y‖ₑ) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ 2 ^ p * (‖x‖ₑ ^ p + ‖y‖ₑ ^ p) := by
        gcongr
        rcases le_total ‖x‖ₑ ‖y‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

/-- **Quasi-triangle inequality** for `m_p`: `m_p(a, c) ≤ 2^p (m_p(a, b) + m_p(b, c))`. -/
theorem incMoment_le (ν : Measure (LInf T)) {p : ℝ} (hp : 0 ≤ p) (a b c : T) :
    incMoment ν p a c ≤ 2 ^ p * (incMoment ν p a b + incMoment ν p b c) := by
  unfold incMoment
  calc ∫⁻ z, ‖z a - z c‖ₑ ^ p ∂ν
      ≤ ∫⁻ z, 2 ^ p * (‖z a - z b‖ₑ ^ p + ‖z b - z c‖ₑ ^ p) ∂ν := by
        refine lintegral_mono fun z => ?_
        have := enorm_add_rpow_le (z a - z b) (z b - z c) hp
        rwa [sub_add_sub_cancel] at this
    _ = 2 ^ p * (∫⁻ z, ‖z a - z b‖ₑ ^ p ∂ν + ∫⁻ z, ‖z b - z c‖ₑ ^ p ∂ν) := by
        rw [lintegral_const_mul' _ (fun z : LInf T => ‖z a - z b‖ₑ ^ p + ‖z b - z c‖ₑ ^ p)
          (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofNat_ne_top),
          lintegral_add_left (measurable_enorm_sub_rpow a b p)]

theorem lpSemimetric_lt_iff (ν : Measure (LInf T)) (p : ℝ) (s t : T) (ε : ℝ≥0∞) :
    lpSemimetric ν p s t < ε ↔ incMoment ν p s t < ε ^ max p 1 := by
  have hq : 0 < max p 1 := lt_max_of_lt_right one_pos
  rw [lpSemimetric, one_div, ENNReal.rpow_inv_lt_iff hq]

theorem rpow_max_pos {ε : ℝ≥0∞} (hε : 0 < ε) (p : ℝ) : 0 < ε ^ max p 1 :=
  ENNReal.rpow_pos_of_nonneg hε (le_max_of_le_right zero_le_one)

/-- Conditions stated with `ρ_p` are equivalent to the same conditions with `m_p`: every
positive threshold for `m_p` is `ε^{p ∨ 1}` for a positive `ε`. -/
theorem exists_rpow_max_eq {η : ℝ≥0∞} (hη : 0 < η) (p : ℝ) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ε ^ max p 1 = η := by
  have hq : 0 < max p 1 := lt_max_of_lt_right one_pos
  refine ⟨η ^ (max p 1)⁻¹, ENNReal.rpow_pos_of_nonneg hη (inv_nonneg.2 hq.le), ?_⟩
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

/-! ### Almost all paths are uniformly `ρ_p`-continuous -/

section Paths

private lemma le_linf_diff_of_tendsto {f : ℕ → LInf T × LInf T} {q : LInf T × LInf T}
    (z : T) (hlim : Tendsto f atTop (𝓝 q)) {ε : ℝ}
    (hge : ∀ n, ε ≤ |(f n).1 z - (f n).2 z|) : ε ≤ |q.1 z - q.2 z| := by
  have hc : Continuous fun r : LInf T × LInf T => |r.1 z - r.2 z| :=
    continuous_abs.comp (((continuous_apply_linf z).comp continuous_fst).sub
      ((continuous_apply_linf z).comp continuous_snd))
  exact ge_of_tendsto' ((hc.tendsto q).comp hlim) hge

variable {ν : Measure (LInf T)}

/-- The key step of `ae_uniformContinuous_incMoment`, for the paths in one compact set. -/
theorem ae_mem_imp_uniformContinuous_incMoment [IsFiniteMeasure ν] {K : Set (LInf T)}
    (hK : IsCompact K) (p : ℝ) :
    ∀ᵐ z ∂ν, z ∈ K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, incMoment ν p s t < δ → |z s - z t| < ε := by
  classical
  have hb := hK.isBounded
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  set e : T → LInf K := evalLInf K hb with he
  set E : Set (LInf K) := closure (range e) with hE
  -- `E` is compact
  have htb : TotallyBounded (range e) := by
    refine Metric.totallyBounded_iff.2 fun ε hε => ?_
    obtain ⟨S, hS, hnear⟩ := exists_finite_evalLInf_near hK.totallyBounded hb hε
    refine ⟨e '' S, hS.image e, ?_⟩
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, ht, hst⟩ := hnear s
    exact mem_iUnion₂.2 ⟨e t, mem_image_of_mem e ht, by rw [mem_ball, dist_eq_norm]; exact hst⟩
  have hEc : IsCompact E := htb.closure.isCompact_of_isClosed isClosed_closure
  -- the evaluations are continuous on `K`, and so are the members of `E`
  have hecont : ∀ t, Continuous fun z : K => e t z := fun t =>
    (continuous_apply_linf t).comp continuous_subtypeVal
  have hEcont : ∀ g ∈ E, Continuous fun z : K => g z := by
    intro g hg
    refine Metric.continuous_iff.2 fun z ε hε => ?_
    obtain ⟨_, ⟨t, rfl⟩, hgt⟩ := Metric.mem_closure_iff.1 hg (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδt⟩ := Metric.continuous_iff.1 (hecont t) z (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have h1 := abs_apply_sub_le g (e t) w
    have h2 := abs_apply_sub_le g (e t) z
    rw [← dist_eq_norm] at h1 h2
    have h3 := hδt w hw
    rw [Real.dist_eq] at h3 ⊢
    calc |g w - g z| ≤ |g w - e t w| + |e t w - e t z| + |e t z - g z| := by
          have := abs_sub_le (g w) (e t w) (g z)
          have := abs_sub_le (e t w) (e t z) (g z)
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [abs_sub_comm (e t z)]
          gcongr <;> linarith
      _ = ε := by ring
  -- the law restricted to `K`, on the subtype
  set νK : Measure K := ν.comap Subtype.val with hνK
  set Φ : LInf K → LInf K → ℝ≥0∞ := fun g h => ∫⁻ z, ‖g z - h z‖ₑ ^ p ∂νK with hΦ
  have hΦmeas : ∀ g ∈ E, ∀ h ∈ E, Measurable fun z : K => ‖g z - h z‖ₑ ^ p := fun g hg h hh =>
    (((hEcont g hg).sub (hEcont h hh)).measurable.eNorm).pow_const p
  have hΦe : ∀ s t, Φ (e s) (e t) ≤ incMoment ν p s t := by
    intro s t
    calc Φ (e s) (e t) = ∫⁻ z in K, ‖z s - z t‖ₑ ^ p ∂ν :=
          lintegral_subtype_comap hKm (fun z : LInf T => ‖z s - z t‖ₑ ^ p)
      _ ≤ incMoment ν p s t := setLIntegral_le_lintegral _ _
  -- the pairs with `Φ = 0` and a countable dense subset of them
  set Z : Set (LInf K × LInf K) := {q ∈ E ×ˢ E | Φ q.1 q.2 = 0} with hZ
  have hZsep : TopologicalSpace.IsSeparable Z :=
    (hEc.prod hEc).isSeparable.mono fun q hq => hq.1
  obtain ⟨D, hDZ, hDc, hZD⟩ := hZsep.exists_countable_dense_subset
  have hDae : ∀ q ∈ D, ∀ᵐ z ∂νK, q.1 z = q.2 z := by
    intro q hq
    obtain ⟨⟨hq1, hq2⟩, hq0⟩ := hDZ hq
    have := (lintegral_eq_zero_iff (hΦmeas _ hq1 _ hq2)).1 hq0
    filter_upwards [this] with z hz
    simp only [Pi.zero_apply, ENNReal.rpow_eq_zero_iff, eNorm_eq_zero, sub_eq_zero] at hz
    rcases hz with ⟨hz, -⟩ | ⟨hz, -⟩
    · exact hz
    · exact absurd hz eNorm_ne_top
  have hgood : ∀ᵐ (z : K) ∂νK, ∀ q ∈ Z, q.1 z = q.2 z := by
    filter_upwards [(ae_ball_iff hDc).2 hDae] with z hz q hq
    have hcl : IsClosed {q : LInf K × LInf K | q.1 z = q.2 z} :=
      isClosed_eq ((continuous_apply_linf z).comp continuous_fst)
        ((continuous_apply_linf z).comp continuous_snd)
    exact closure_minimal (fun q hq => hz q hq) hcl (hZD hq)
  -- good points have uniformly `ρ_p`-continuous paths
  have hmain : ∀ z : K, (∀ q ∈ Z, q.1 z = q.2 z) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, incMoment ν p s t < δ → |(z : LInf T) s - (z : LInf T) t| < ε := by
    intro z hz ε hε
    by_contra hcon
    push Not at hcon
    have hseq : ∀ n : ℕ, ∃ s t, incMoment ν p s t < ((n : ℝ≥0∞) + 1)⁻¹ ∧
        ε ≤ |(z : LInf T) s - (z : LInf T) t| := fun n =>
      hcon _ (ENNReal.inv_pos.2 (by simp))
    choose s t hst hge using hseq
    obtain ⟨q, hqE, φ, hφ, hlim⟩ := (hEc.prod hEc).tendsto_subseq (x := fun n => (e (s n), e (t n)))
      fun n => ⟨subset_closure (mem_range_self _), subset_closure (mem_range_self _)⟩
    -- `Φ q = 0`
    have hpt : ∀ w : K, Tendsto (fun n => ‖e (s (φ n)) w - e (t (φ n)) w‖ₑ ^ p) atTop
        (𝓝 (‖q.1 w - q.2 w‖ₑ ^ p)) := by
      intro w
      have h1 : Tendsto (fun n => (e (s (φ n)) w, e (t (φ n)) w)) atTop (𝓝 (q.1 w, q.2 w)) :=
        (((continuous_apply_linf w).prodMap (continuous_apply_linf w)).tendsto q).comp hlim
      exact ((ENNReal.continuous_rpow_const).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp ((continuous_sub.tendsto _).comp h1))
    have hΦq : Φ q.1 q.2 = 0 := by
      refine le_antisymm ?_ zero_le
      calc Φ q.1 q.2 = ∫⁻ w, liminf (fun n => ‖e (s (φ n)) w - e (t (φ n)) w‖ₑ ^ p) atTop ∂νK :=
            lintegral_congr fun w => ((hpt w).liminf_eq).symm
        _ ≤ liminf (fun n => Φ (e (s (φ n))) (e (t (φ n)))) atTop :=
            lintegral_liminf_le fun n => hΦmeas _ (subset_closure (mem_range_self _)) _
              (subset_closure (mem_range_self _))
        _ = 0 := by
            refine Tendsto.liminf_eq ?_
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (g := fun _ => (0 : ℝ≥0∞)) (h := fun n => ((φ n : ℝ≥0∞) + 1)⁻¹) ?_
              (fun _ => zero_le) fun n => ((hΦe _ _).trans (hst (φ n)).le)
            have h0 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
              have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
              simpa [Function.comp_def] using this
            exact h0.comp hφ.tendsto_atTop
    have hqZ : q ∈ Z := ⟨hqE, hΦq⟩
    have heq := hz q hqZ
    -- but `|q.1 z − q.2 z| ≥ ε`
    have hge' := le_linf_diff_of_tendsto (f := fun n => (e (s (φ n)), e (t (φ n))))
      z hlim (ε := ε) (fun n => hge (φ n))
    rw [heq, sub_self, abs_zero] at hge'
    linarith
  -- transfer to `ν`
  have h1 : ∀ᵐ (z : K) ∂νK, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, incMoment ν p s t < δ → |(z : LInf T) s - (z : LInf T) t| < ε := by
    filter_upwards [hgood] with z hz using hmain z hz
  have h2 : ∀ᵐ (z : LInf T) ∂(Measure.map (Subtype.val : K → LInf T) νK), ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, incMoment ν p s t < δ → |z s - z t| < ε :=
    (MeasurableEmbedding.subtypeVal hKm).ae_map_iff.2 h1
  rw [hνK, map_comap_subtypeVal hKm] at h2
  exact (ae_restrict_iff' hKm).1 h2

/-- **Almost all paths of a tight law are uniformly `ρ_p`-continuous** (the library's own
result; compare condition (i) of Lemma 1.5.9, p. 38). For a Borel probability measure `ν` on
`ℓ^∞(T)` that is tight and every real `p` (the statement is meaningful for `p > 0`), for
`ν`-almost every `z`: for every `ε > 0` there is `δ > 0` with `|z(s) − z(t)| < ε` whenever
`E|X(s) − X(t)|^p < δ`. No total boundedness of `T` for `ρ_p` is needed. -/
theorem ae_uniformContinuous_incMoment [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (p : ℝ) :
    ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, incMoment ν p s t < δ → |z s - z t| < ε := by
  obtain ⟨K, hK, hae⟩ := exists_compacts_of_isTight hν
  have hall := ae_all_iff.2 fun m => ae_mem_imp_uniformContinuous_incMoment (ν := ν) (hK m) p
  filter_upwards [hae, hall] with z ⟨m, hm⟩ hz using hz m hm

/-- `ae_uniformContinuous_incMoment` in terms of `ρ_p`. -/
theorem ae_uniformContinuous_lpSemimetric [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (p : ℝ) :
    ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, lpSemimetric ν p s t < δ → |z s - z t| < ε := by
  filter_upwards [ae_uniformContinuous_incMoment hν p] with z hz ε hε
  obtain ⟨δ, hδ, hδz⟩ := hz ε hε
  obtain ⟨δ', hδ', rfl⟩ := exists_rpow_max_eq hδ p
  exact ⟨δ', hδ', fun s t hst => hδz s t ((lpSemimetric_lt_iff ν p s t δ').1 hst)⟩

end Paths

/-! ### Lemma 1.5.9 (i)–(iii) -/

section Equivalences

variable {ν : Measure (LInf T)}

/-- Condition (i) of Lemma 1.5.9: `T` is totally bounded for `ρ_p`, and almost all paths are
uniformly `ρ_p`-continuous. -/
def TotallyBoundedLpPaths (ν : Measure (LInf T)) (p : ℝ) : Prop :=
  (∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Set T, F.Finite ∧ ∀ t, ∃ a ∈ F, lpSemimetric ν p t a < ε) ∧
    ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, lpSemimetric ν p s t < δ → |z s - z t| < ε

/-- `t ↦ X(t)` is uniformly `ρ`-continuous in `p`-th mean (p. 38), in `ε`–`δ` form. -/
def UniformContinuousMean (ν : Measure (LInf T)) (p : ℝ) (m : PseudoMetricSpace T) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, m.dist s t < δ → incMoment ν p s t < ε

/-- Condition (ii) of Lemma 1.5.9: for every semimetric `ρ` for which almost all paths are
uniformly `ρ`-continuous, `t ↦ X(t)` is uniformly `ρ`-continuous in `p`-th mean. -/
def MeanUCForPathUC (ν : Measure (LInf T)) (p : ℝ) : Prop :=
  ∀ m : PseudoMetricSpace T, (∀ᵐ z ∂ν, letI := m; UniformContinuous fun t => z t) →
    UniformContinuousMean ν p m

/-- Condition (iii) of Lemma 1.5.9: there is a semimetric `ρ` for which `T` is totally bounded,
`t ↦ X(t)` is uniformly `ρ`-continuous in `p`-th mean, and almost all paths are uniformly
`ρ`-continuous. -/
def ExistsTotallyBoundedMeanUC (ν : Measure (LInf T)) (p : ℝ) : Prop :=
  ∃ m : PseudoMetricSpace T, (letI := m; TotallyBounded (univ : Set T)) ∧
    UniformContinuousMean ν p m ∧ ∀ᵐ z ∂ν, letI := m; UniformContinuous fun t => z t

/-- The Fatou step of (i) ⇒ (ii): if there are pairs `(s, t)` with `ρ(s, t)` arbitrarily small,
`m_p(s, a) < η` and `m_p(t, b) < η`, and almost all paths are uniformly `ρ`-continuous, then
`m_p(a, b) ≤ 2^p (η + η)`. -/
theorem incMoment_le_of_frequently_near {p : ℝ} (hp : 0 < p) (m : PseudoMetricSpace T)
    (hUC : ∀ᵐ z ∂ν, letI := m; UniformContinuous fun t => z t) {a b : T} {η : ℝ≥0∞}
    (h : ∀ n : ℕ, ∃ s t, m.dist s t < 1 / ((n : ℝ) + 1) ∧ incMoment ν p s a < η ∧
      incMoment ν p t b < η) :
    incMoment ν p a b ≤ 2 ^ p * (η + η) := by
  let _ := m
  choose s t hst hsa htb using h
  have hd : Tendsto (fun n => m.dist (s n) (t n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => dist_nonneg) fun n => (hst n).le
  have hconv : ∀ᵐ z ∂ν, Tendsto (fun n => ‖(z a - z (s n)) + (z (t n) - z b)‖ₑ ^ p) atTop
      (𝓝 (‖z a - z b‖ₑ ^ p)) := by
    filter_upwards [hUC] with z hz
    have h0 : Tendsto (fun n => z (s n) - z (t n)) atTop (𝓝 0) := by
      rw [Metric.uniformContinuous_iff] at hz
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨δ, hδ, hδz⟩ := hz ε hε
      filter_upwards [Metric.tendsto_nhds.1 hd δ hδ] with n hn
      rw [Real.dist_eq, sub_zero, ← Real.dist_eq]
      refine hδz ?_
      have : dist (s n) (t n) = m.dist (s n) (t n) := rfl
      rw [this]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn
      exact hn
    have h1 : Tendsto (fun n => (z a - z (s n)) + (z (t n) - z b)) atTop (𝓝 (z a - z b)) := by
      have := (tendsto_const_nhds (x := z a - z b)).sub h0
      simp only [sub_zero] at this
      refine this.congr fun n => ?_
      ring
    exact ((ENNReal.continuous_rpow_const).tendsto _).comp ((continuous_eNorm.tendsto _).comp h1)
  have hmeas : ∀ n, Measurable fun z : LInf T => ‖(z a - z (s n)) + (z (t n) - z b)‖ₑ ^ p :=
    fun n => ((((continuous_apply_linf a).sub (continuous_apply_linf (s n))).add
      ((continuous_apply_linf (t n)).sub (continuous_apply_linf b))).measurable.eNorm).pow_const p
  calc incMoment ν p a b
      = ∫⁻ z, liminf (fun n => ‖(z a - z (s n)) + (z (t n) - z b)‖ₑ ^ p) atTop ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hconv] with z hz using hz.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ z, ‖(z a - z (s n)) + (z (t n) - z b)‖ₑ ^ p ∂ν) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ 2 ^ p * (η + η) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall
          fun n => ?_))
        calc ∫⁻ z, ‖(z a - z (s n)) + (z (t n) - z b)‖ₑ ^ p ∂ν
            ≤ ∫⁻ z, 2 ^ p * (‖z a - z (s n)‖ₑ ^ p + ‖z (t n) - z b‖ₑ ^ p) ∂ν :=
              lintegral_mono fun z => enorm_add_rpow_le _ _ hp.le
          _ = 2 ^ p * (incMoment ν p a (s n) + incMoment ν p (t n) b) := by
              rw [lintegral_const_mul' _
                (fun z : LInf T => ‖z a - z (s n)‖ₑ ^ p + ‖z (t n) - z b‖ₑ ^ p)
                (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofNat_ne_top),
                lintegral_add_left (measurable_enorm_sub_rpow a (s n) p)]
              rfl
          _ ≤ 2 ^ p * (η + η) := by
              rw [incMoment_comm ν p a (s n)]
              gcongr
              · exact (hsa n).le
              · exact (htb n).le

/-- **Lemma 1.5.9, (i) ⇒ (ii)** (p. 38). Only total boundedness of `T` for `ρ_p` is used. -/
theorem TotallyBoundedLpPaths.meanUCForPathUC {p : ℝ} (hp : 0 < p) (h : TotallyBoundedLpPaths ν p) :
    MeanUCForPathUC ν p := by
  classical
  intro m hUC ε hε
  set C : ℝ≥0∞ := 2 ^ p with hC
  have hCtop : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofNat_ne_top
  set D : ℝ≥0∞ := C * (1 + C * (C * 2 + 1)) with hD
  have hDtop : D ≠ ∞ := by
    simp only [hD]
    exact ENNReal.mul_ne_top hCtop (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top hCtop (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hCtop
        ENNReal.ofNat_ne_top, ENNReal.one_ne_top⟩)⟩)
  obtain ⟨η', hη'0, hη'D⟩ := ENNReal.exists_nnreal_pos_mul_lt hDtop hε.ne'
  set η : ℝ≥0∞ := (η' : ℝ≥0∞) with hηdef
  have hη : 0 < η := ENNReal.coe_pos.2 hη'0
  -- a finite `m_p`-net of radius `η`
  obtain ⟨ε₀, hε₀, hε₀η⟩ := exists_rpow_max_eq hη p
  obtain ⟨F, hF, hnet⟩ := h.1 ε₀ hε₀
  have hnet' : ∀ t, ∃ a ∈ F, incMoment ν p t a < η := fun t => by
    obtain ⟨a, ha, hta⟩ := hnet t
    exact ⟨a, ha, by rw [← hε₀η]; exact (lpSemimetric_lt_iff ν p t a ε₀).1 hta⟩
  choose pr hprF hpr using hnet'
  -- for each pair, either `m_p(a, b)` is small or the pair is never approached
  have hpair : ∀ a b : T, ∃ N : ℕ, incMoment ν p a b ≤ C * (η + η) ∨
      ∀ s t, m.dist s t < 1 / ((N : ℝ) + 1) → ¬(incMoment ν p s a < η ∧ incMoment ν p t b < η) := by
    intro a b
    by_cases hab : incMoment ν p a b ≤ C * (η + η)
    · exact ⟨0, Or.inl hab⟩
    · by_contra hcon
      push Not at hcon
      exact hab (incMoment_le_of_frequently_near hp m hUC fun n => by
        obtain ⟨-, s, t, hst, hs, ht⟩ := hcon n
        exact ⟨s, t, hst, hs, ht⟩)
  choose N hN using hpair
  set Nmax : ℕ := (hF.toFinset ×ˢ hF.toFinset).sup fun q => N q.1 q.2 with hNmax
  refine ⟨1 / ((Nmax : ℝ) + 1), Nat.one_div_pos_of_nat, fun s t hst => ?_⟩
  have ha := hprF s
  have hb := hprF t
  have hle : N (pr s) (pr t) ≤ Nmax :=
    Finset.le_sup (f := fun q : T × T => N q.1 q.2) (b := (pr s, pr t))
      (Finset.mem_product.2 ⟨hF.mem_toFinset.2 ha, hF.mem_toFinset.2 hb⟩)
  have hst' : m.dist s t < 1 / ((N (pr s) (pr t) : ℝ) + 1) :=
    have h1 : ((N (pr s) (pr t) : ℕ) : ℝ) + 1 ≤ (Nmax : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hle 1
    hst.trans_le (one_div_le_one_div_of_le (by positivity) h1)
  have hab : incMoment ν p (pr s) (pr t) ≤ C * (η + η) := by
    rcases hN (pr s) (pr t) with h' | h'
    · exact h'
    · exact absurd ⟨hpr s, hpr t⟩
        (h' s t hst')
  calc incMoment ν p s t ≤ C * (incMoment ν p s (pr s) + incMoment ν p (pr s) t) :=
        incMoment_le ν hp.le _ _ _
    _ ≤ C * (η + C * (incMoment ν p (pr s) (pr t) + incMoment ν p (pr t) t)) := by
        gcongr
        · exact (hpr s).le
        · exact incMoment_le ν hp.le _ _ _
    _ ≤ C * (η + C * (C * (η + η) + η)) := by
        gcongr
        rw [incMoment_comm]; exact (hpr t).le
    _ = η * D := by rw [hD]; ring
    _ < ε := hη'D

/-- **Lemma 1.5.9, (ii) ⇒ (iii)** (p. 38), for a tight Borel probability measure `ν`. -/
theorem MeanUCForPathUC.existsTotallyBoundedMeanUC [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {p : ℝ} (h : MeanUCForPathUC ν p) : ExistsTotallyBoundedMeanUC ν p := by
  obtain ⟨m, htb, hUC⟩ := exists_pseudoMetric_of_isTight hν
  exact ⟨m, htb, h m hUC, hUC⟩

/-- **Lemma 1.5.9, (iii) ⇒ (i)** (p. 38), for a tight Borel probability measure `ν`. -/
theorem ExistsTotallyBoundedMeanUC.totallyBoundedLpPaths [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {p : ℝ} (h : ExistsTotallyBoundedMeanUC ν p) : TotallyBoundedLpPaths ν p := by
  obtain ⟨m, htb, hmean, -⟩ := h
  refine ⟨fun ε hε => ?_, ae_uniformContinuous_lpSemimetric hν p⟩
  obtain ⟨δ, hδ, hδm⟩ := hmean _ (rpow_max_pos hε p)
  let _ := m
  obtain ⟨F, hF, hcov⟩ := Metric.totallyBounded_iff.1 htb δ hδ
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 (hcov (mem_univ t))
  exact ⟨a, ha, (lpSemimetric_lt_iff ν p t a ε).2 (hδm t a (mem_ball.1 hta))⟩

/-- **Lemma 1.5.9, (i) ⇔ (ii) ⇔ (iii)** (p. 38): for a tight Borel probability measure `ν` on
`ℓ^∞(T)` and `p > 0`, the three conditions are equivalent. -/
theorem tfae_lpSemimetric [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {p : ℝ} (hp : 0 < p) :
    List.TFAE
      [TotallyBoundedLpPaths ν p, MeanUCForPathUC ν p, ExistsTotallyBoundedMeanUC ν p] := by
  tfae_have 1 → 2 := TotallyBoundedLpPaths.meanUCForPathUC hp
  tfae_have 2 → 3 := MeanUCForPathUC.existsTotallyBoundedMeanUC hν
  tfae_have 3 → 1 := ExistsTotallyBoundedMeanUC.totallyBoundedLpPaths hν
  tfae_finish

/-- For a tight `ν`, condition (i) of Lemma 1.5.9 reduces to total boundedness of `T` for `ρ_p`
(by `ae_uniformContinuous_lpSemimetric`). -/
theorem totallyBoundedLpPaths_iff_totallyBounded [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (p : ℝ) :
    TotallyBoundedLpPaths ν p ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Set T, F.Finite ∧ ∀ t, ∃ a ∈ F, lpSemimetric ν p t a < ε :=
  ⟨fun h => h.1, fun h => ⟨h, ae_uniformContinuous_lpSemimetric hν p⟩⟩

end Equivalences

end EmpiricalProcess
