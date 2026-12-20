/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomSampleSizeRealTime

/-!
# Random sample size through the continuity of the Kiefer–Müller paths

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.1,
proof of Theorem 3.6.1 (p. 488). With `ℤₙ` the sequential empirical process on `[0, M] × 𝓕`,
the book writes `n^{-1/2} ∑_{i ≤ N_n} (δ_{X_i} − P) = ℤₙ(N_n/n, ·) = g(ℤₙ, N_n/n)` for
`g(z, r) = z(r, ·)`, notes that `g` is continuous at every `(z, r)` such that `s ↦ z(s, ·)` is
continuous for `‖·‖_𝓕`, that the paths of the Kiefer–Müller process have this property with
probability one, and concludes by the continuous mapping theorem that
`𝔾_{N_n} ⇝ ν^{-1/2} ℤ(ν, ·)`, a Brownian bridge because `ν` and `ℤ` are independent. This file
formalizes that route.

## Main results

* `IsTimeUniformContinuous`, `isTimeUniformContinuous_iff_uniformContinuous_timeSectionLInf`:
  `s ↦ z(s, ·)` is uniformly continuous into `ℓ^∞(𝓕)`.
* `IsKieferMullerLaw.ae_isTimeUniformContinuous`: **the paths of the Kiefer–Müller process are
  continuous in time for `‖·‖_𝓕`**, almost surely, for every `M > 0`; and
  `IsKieferMullerLaw.exists_timeContinuous_version`: a version all of whose paths are.
* `randomTimeSliceLInf`: the map `(z, r) ↦ r^{-1/2} z(r, ·)` (with `r` projected to `[0, M]`),
  and `continuousAt_randomTimeSliceLInf`: it is continuous at `(z, r)` whenever `r > 0` and `z`
  is uniformly continuous in time.
* `IsKieferMullerLaw.map_prod_randomTimeSliceLInf`: **`ν^{-1/2} ℤ(ν, ·)` is a Brownian bridge
  for `ν` independent of `ℤ`**: the image of `K ⊗ ρ` under `(z, r) ↦ r^{-1/2} z(r, ·)`, for any
  law `ρ` on `(0, M]`, is the law of `v^{-1/2} ℤ(v, ·)` for any fixed `0 < v ≤ M`.
* `IsDonsker.weakConv_empProcLInfOf_randomIndex_of_le`: **the book's proof of Theorem 3.6.1**
  under its special assumptions `c_n = n`, `N_n ≤ Mn`, through the continuous mapping theorem
  (Theorem 1.3.6) at the random time;
  `IsDonsker.weakConv_empProcLInfOf_randomIndex_natCast`: the book's truncation step,
  removing `N_n ≤ Mn`.
* Non-vacuity, for the half-value steps (a Donsker class that is not pointwise separable when
  the law has no atoms): `weakConv_empProcLInfOf_randomIndex_of_le_halfStepClass` (the
  data-dependent `ν = 1 + 1{X₀ > 0}`, `N_n = ⌊nν⌋ ≤ 2n`) and
  `weakConv_empProcLInfOf_randomIndex_natCast_halfStepClass` (the unbounded `ν = 1 + Z²` with
  `Z ~ N(0, 1)` independent of the data, `N_n = ⌊nν⌋`).

## Relation to the book

* The setting is that of `EmpiricalProcess.Statistics.RandomSampleSizeDonsker`: `𝓕` a nonempty
  `P`-Donsker class of measurable functions (`IsDonsker`, p. 130), observations the first factor
  of `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`; `N_n` need not be measurable or positive; convergence in outer
  probability.
* The book's `g(z, r) = z(r, ·)` and the normalization `√(n/N_n)` are combined in
  `randomTimeSliceLInf`. Continuity is needed only at `r > 0`; the book asks `P(ν > 0) = 1`.
* The general sequence `c_n` of Theorem 3.6.1 is not treated in this file. The book's
  relabelling step (p. 488) sets `N'_k = kν` for `k` outside the range of `c_n`, which is not
  integer valued; with `N'_k = ⌈kν⌉` the relabelling is carried out in
  `IsDonsker.weakConv_empProcLInfOf_randomIndex_relabel_of_iIndep`
  (`EmpiricalProcess.Statistics.RandomSampleSizeBookRoute`). Theorem 3.6.1 for general `c_n` is
  also proved by another route in `IsDonsker.weakConv_empProcLInfOf_randomIndex`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}

/-! ### Continuity of the paths in time -/

section TimeContinuity

/-- `z ∈ ℓ^∞([0, M] × 𝓕)` is **uniformly continuous in time, uniformly in `f`**: for every
`ε > 0` some `δ > 0` has `|z(s, f) − z(t, f)| < ε` for all `f` whenever `|s − t| < δ`. -/
def IsTimeUniformContinuous {M : ℝ} (z : LInf (Set.Icc (0 : ℝ) M × 𝓕)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : Set.Icc (0 : ℝ) M, |(s : ℝ) - t| < δ →
    ∀ f : 𝓕, |z (s, f) - z (t, f)| < ε

/-- The time section `z(s, ·) ∈ ℓ^∞(𝓕)` of `z ∈ ℓ^∞([0, M] × 𝓕)`. -/
noncomputable def timeSectionLInf {M : ℝ} (z : LInf (Set.Icc (0 : ℝ) M × 𝓕))
    (s : Set.Icc (0 : ℝ) M) : LInf 𝓕 :=
  ⟨fun f => z (s, f), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨f, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

omit [MeasurableSpace 𝒳] in
@[simp]
theorem timeSectionLInf_apply {M : ℝ} (z : LInf (Set.Icc (0 : ℝ) M × 𝓕))
    (s : Set.Icc (0 : ℝ) M) (f : 𝓕) : timeSectionLInf z s f = z (s, f) := rfl

omit [MeasurableSpace 𝒳] in
/-- **`IsTimeUniformContinuous` is uniform continuity of `s ↦ z(s, ·)` into `ℓ^∞(𝓕)`** (the
book's "`s ↦ z(s, ·)` is continuous with respect to `‖·‖_𝓕`", p. 488; on the compact `[0, M]`
continuity and uniform continuity agree). -/
theorem isTimeUniformContinuous_iff_uniformContinuous_timeSectionLInf {M : ℝ}
    (z : LInf (Set.Icc (0 : ℝ) M × 𝓕)) :
    IsTimeUniformContinuous z ↔ UniformContinuous (timeSectionLInf z) := by
  rw [Metric.uniformContinuous_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hz⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun {s t} hst => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hst
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le fun f => ?_) (half_lt_self hε)
    simp only [lp.coeFn_sub, Pi.sub_apply, timeSectionLInf_apply, Real.norm_eq_abs]
    exact (hz s t hst f).le
  · intro h ε hε
    obtain ⟨δ, hδ, hz⟩ := h ε hε
    refine ⟨δ, hδ, fun s t hst f => ?_⟩
    have hd := hz (a := s) (b := t) (by rwa [Subtype.dist_eq, Real.dist_eq])
    rw [dist_eq_norm] at hd
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (timeSectionLInf z s - timeSectionLInf z t) f
    simp only [lp.coeFn_sub, Pi.sub_apply, timeSectionLInf_apply, Real.norm_eq_abs] at this
    exact this.trans_lt hd

/-- Uniform continuity for the natural semimetric `|s − t| + ρ_P(f − g)` (p. 317) implies uniform
continuity in time, uniformly in `f` (take `f = g`). -/
theorem IsUniformContinuousFor.isTimeUniformContinuous {M : ℝ}
    {z : LInf (Set.Icc (0 : ℝ) M × 𝓕)} (h : IsUniformContinuousFor (seqNaturalDist P) z) :
    IsTimeUniformContinuous z := by
  intro ε hε
  obtain ⟨δ, hδ, hz⟩ := h ε hε
  refine ⟨δ, hδ, fun s t hst f => hz (s, f) (t, f) ?_⟩
  have hself : centredL2Dist P (f : 𝒳 → ℝ) f = 0 := by simp [centredL2Dist]
  simpa [seqNaturalDist, hself] using hst

variable [IsProbabilityMeasure P] {M : ℝ} {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}

/-- **The paths of the Kiefer–Müller process are continuous in time for `‖·‖_𝓕`** (proof of
Theorem 3.6.1, p. 488: "the paths of the Kiefer–Müller process `ℤ` possess the latter continuity
property with probability 1"): under a Kiefer–Müller law `K` on `ℓ^∞([0, M] × 𝓕)`, `M > 0`,
`𝓕 ⊆ L₂(P)`, almost every path is uniformly continuous in time, uniformly in `f`. -/
theorem IsKieferMullerLaw.ae_isTimeUniformContinuous (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (hM : 0 < M) :
    ∀ᵐ z ∂K, IsTimeUniformContinuous z := by
  filter_upwards [h.ae_isUniformContinuousFor_seqNaturalDist hf2 hM] with z hz
  exact hz.isTimeUniformContinuous

/-- **A version of the Kiefer–Müller process with paths continuous in time for `‖·‖_𝓕`**: for a
Kiefer–Müller law `K` on `ℓ^∞([0, M] × 𝓕)`, `M > 0`, `𝓕 ⊆ L₂(P)`, there is a measurable
`Y : ℓ^∞ → ℓ^∞` with `Y = id` `K`-almost surely and `K ∘ Y⁻¹ = K` such that `s ↦ (Y z)(s, ·)` is
uniformly continuous into `ℓ^∞(𝓕)` for every `z`. -/
theorem IsKieferMullerLaw.exists_timeContinuous_version (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (hM : 0 < M) :
    ∃ Y : LInf (Set.Icc (0 : ℝ) M × 𝓕) → LInf (Set.Icc (0 : ℝ) M × 𝓕), Measurable Y ∧
      (∀ z, UniformContinuous (timeSectionLInf (Y z))) ∧ (∀ᵐ z ∂K, Y z = z) ∧ K.map Y = K := by
  obtain ⟨Y, hYm, hYuc, -, hYae, hYmap, -⟩ := h.exists_uniformContinuous_version hf2 hM
  exact ⟨Y, hYm, fun z => (isTimeUniformContinuous_iff_uniformContinuous_timeSectionLInf _).1
    (hYuc z).isTimeUniformContinuous, hYae, hYmap⟩

end TimeContinuity

/-! ### The time slice at a random time -/

section RandomTime

/-- **The normalized time slice at a variable time**, `(z, r) ↦ r^{-1/2} z(r, ·)` from
`ℓ^∞([0, M] × 𝓕) × ℝ` to `ℓ^∞(𝓕)`, with `r` projected to `[0, M]` (the map `g` of the proof of
Theorem 3.6.1, p. 488, combined with the normalization `ν^{-1/2}`). -/
noncomputable def randomTimeSliceLInf {M : ℝ} (hM : 0 ≤ M)
    (q : LInf (Set.Icc (0 : ℝ) M × 𝓕) × ℝ) : LInf 𝓕 :=
  timeSliceLInf (Set.projIcc 0 M hM q.2) q.1

omit [MeasurableSpace 𝒳] in
theorem randomTimeSliceLInf_of_mem {M : ℝ} (hM : 0 ≤ M) (z : LInf (Set.Icc (0 : ℝ) M × 𝓕))
    {r : ℝ} (hr : r ∈ Set.Icc 0 M) :
    randomTimeSliceLInf hM (z, r) = timeSliceLInf ⟨r, hr⟩ z := by
  rw [randomTimeSliceLInf, Set.projIcc_of_mem _ hr]

omit [MeasurableSpace 𝒳] in
/-- **Continuity of `(z, r) ↦ r^{-1/2} z(r, ·)`** (proof of Theorem 3.6.1, p. 488: "the map `g`
is continuous at every point `(z, r)` such that `s ↦ z(s, ·)` is continuous with respect to
`‖·‖_𝓕`"), at every `(z, r)` with `r > 0` and `z` uniformly continuous in time. -/
theorem continuousAt_randomTimeSliceLInf {M : ℝ} (hM : 0 < M)
    {z : LInf (Set.Icc (0 : ℝ) M × 𝓕)} (hz : IsTimeUniformContinuous z) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (randomTimeSliceLInf hM.le) (z, r) := by
  set v : ℝ → Set.Icc (0 : ℝ) M := Set.projIcc 0 M hM.le with hvdef
  set a : ℝ → ℝ := fun r' => (√(v r' : ℝ))⁻¹ with hadef
  set h : LInf (Set.Icc (0 : ℝ) M × 𝓕) × ℝ → LInf 𝓕 := fun q => timeSectionLInf q.1 (v q.2)
    with hhdef
  have he : randomTimeSliceLInf (𝓕 := 𝓕) hM.le = fun q => a q.2 • h q := by
    funext q
    ext f
    simp [randomTimeSliceLInf, hadef, hhdef, hvdef, timeSliceLInf_apply]
  have hvr : (0 : ℝ) < v r := by
    rw [hvdef, Set.coe_projIcc]
    exact lt_max_of_lt_right (lt_min hM hr)
  have ha : ContinuousAt a r :=
    ((Real.continuous_sqrt.comp (continuous_subtypeVal.comp continuous_projIcc)).continuousAt).inv₀
      (Real.sqrt_pos.2 hvr).ne'
  have hh : ContinuousAt h (z, r) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hzδ⟩ := hz (ε / 2) (half_pos hε)
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun {q} hq => ?_⟩
    rw [Prod.dist_eq] at hq
    have hq1 : dist q.1 z < ε / 2 :=
      (lt_of_le_of_lt (le_max_left _ _) hq).trans_le (min_le_right _ _)
    have hq2 : dist q.2 r < δ :=
      (lt_of_le_of_lt (le_max_right _ _) hq).trans_le (min_le_left _ _)
    have hvq : |(v q.2 : ℝ) - v r| < δ := by
      rw [Real.dist_eq] at hq2
      exact (Set.abs_projIcc_sub_projIcc hM.le).trans_lt hq2
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity : (0 : ℝ) ≤ dist q.1 z + ε / 2)
      fun f => ?_) (by linarith)
    simp only [hhdef, lp.coeFn_sub, Pi.sub_apply, timeSectionLInf_apply, Real.norm_eq_abs]
    have h1 : |q.1 (v q.2, f) - z (v q.2, f)| ≤ dist q.1 z := by
      have := lp.norm_apply_le_norm ENNReal.top_ne_zero (q.1 - z) (v q.2, f)
      rw [dist_eq_norm]
      simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using this
    have h2 := (hzδ (v q.2) (v r) hvq f).le
    calc |q.1 (v q.2, f) - z (v r, f)|
        = |(q.1 (v q.2, f) - z (v q.2, f)) + (z (v q.2, f) - z (v r, f))| := by ring_nf
      _ ≤ |q.1 (v q.2, f) - z (v q.2, f)| + |z (v q.2, f) - z (v r, f)| := abs_add_le _ _
      _ ≤ dist q.1 z + ε / 2 := add_le_add h1 h2
  rw [he]
  exact (ha.comp continuousAt_snd).smul hh

variable [IsProbabilityMeasure P] {M : ℝ} {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}

/-- If a property holds `μ`-almost everywhere and another `ν`-almost everywhere, their
conjunction holds `μ ⊗ ν`-almost everywhere (no measurability needed). -/
theorem ae_prod_and_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : α → Prop} {q : β → Prop}
    (hp : ∀ᵐ x ∂μ, p x) (hq : ∀ᵐ y ∂ν, q y) : ∀ᵐ w ∂μ.prod ν, p w.1 ∧ q w.2 := by
  rw [ae_iff] at hp hq ⊢
  refine measure_mono_null (t := {x | ¬p x} ×ˢ Set.univ ∪ Set.univ ×ˢ {y | ¬q y}) ?_ ?_
  · intro w hw
    by_cases h : p w.1
    · exact Or.inr ⟨Set.mem_univ _, fun h' => hw ⟨h, h'⟩⟩
    · exact Or.inl ⟨h, Set.mem_univ _⟩
  · refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hp, zero_mul]
    · rw [Measure.prod_prod, hq, mul_zero]

/-- Under `K ⊗ ρ` with `K` a Kiefer–Müller law, `M > 0` and `ρ(0, ∞) = 1`, the map
`(z, r) ↦ r^{-1/2} z(r, ·)` is continuous almost everywhere. -/
theorem IsKieferMullerLaw.ae_continuousAt_randomTimeSliceLInf (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (hM : 0 < M) {ρ : Measure ℝ} [SFinite ρ]
    (hρ : ∀ᵐ r ∂ρ, 0 < r) :
    ∀ᵐ q ∂K.prod ρ, ContinuousAt (randomTimeSliceLInf (𝓕 := 𝓕) hM.le) q := by
  filter_upwards [ae_prod_and_of_ae (h.ae_isTimeUniformContinuous hf2 hM) hρ] with q hq
  exact continuousAt_randomTimeSliceLInf hM hq.1 hq.2

/-- **`ν^{-1/2} ℤ(ν, ·)` is a Brownian bridge for `ν` independent of `ℤ`** (proof of
Theorem 3.6.1, p. 488), as an identity of laws: if `K` is the Kiefer–Müller law on
`[0, M] × 𝓕`, `M > 0`, and `ρ` a probability law on `ℝ` with `ρ(0, M] = 1` (the law of `ν`), then
the image of `K ⊗ ρ` under `(z, r) ↦ r^{-1/2} z(r, ·)` is the law of `v^{-1/2} ℤ(v, ·)` under `K`
for any fixed `0 < v ≤ M`; this is the tight law with the Brownian-bridge marginals
(`IsKieferMullerLaw.map_timeSliceLInf`). The map is not continuous on `ℓ^∞ × ℝ`; it is almost
everywhere continuous by the continuity of the paths in time, hence almost everywhere
measurable. -/
theorem IsKieferMullerLaw.map_prod_randomTimeSliceLInf (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (hM : 0 < M) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, r ∈ Set.Ioc 0 M) (v : Set.Icc (0 : ℝ) M) (hv : 0 < (v : ℝ)) :
    (K.prod ρ).map (randomTimeSliceLInf hM.le) = K.map (timeSliceLInf v) := by
  have := h.1
  obtain ⟨hLGp, hLGt, hLGm⟩ := h.map_timeSliceLInf hf2 v hv
  have hae := h.ae_continuousAt_randomTimeSliceLInf hf2 hM (ρ := ρ)
    (hρ.mono fun r hr => hr.1)
  have hgm : AEMeasurable (randomTimeSliceLInf (𝓕 := 𝓕) hM.le) (K.prod ρ) :=
    aemeasurable_of_ae_continuousAt_of_pseudoMetrizable hae
  have : IsProbabilityMeasure ((K.prod ρ).map (randomTimeSliceLInf (𝓕 := 𝓕) hM.le)) :=
    (Measure.isProbabilityMeasure_map_iff hgm).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hfm : AEStronglyMeasurable (fun q => f (randomTimeSliceLInf (𝓕 := 𝓕) hM.le q))
      (K.prod ρ) := (f.continuous.measurable.comp_aemeasurable hgm).aestronglyMeasurable
  have hfi : Integrable (fun q => f (randomTimeSliceLInf (𝓕 := 𝓕) hM.le q)) (K.prod ρ) :=
    Integrable.of_bound hfm ‖f‖ (Eventually.of_forall fun q => f.norm_coe_le_norm _)
  rw [integral_map hgm f.continuous.aestronglyMeasurable, integral_prod_symm _ hfi]
  have hin : ∀ᵐ r ∂ρ, ∫ z, f (randomTimeSliceLInf hM.le (z, r)) ∂K =
      ∫ w, f w ∂(K.map (timeSliceLInf v)) := by
    filter_upwards [hρ] with r hr
    have hr' : r ∈ Set.Icc 0 M := Set.Ioc_subset_Icc_self hr
    simp_rw [randomTimeSliceLInf_of_mem hM.le _ hr']
    rw [← integral_map (continuous_timeSliceLInf _).measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
      h.map_timeSliceLInf_eq hf2 ⟨r, hr'⟩ hr.1 hLGt hLGm]
  rw [integral_congr_ae hin, integral_const, probReal_univ, one_smul]

end RandomTime

/-! ### Theorem 3.6.1 through the continuous mapping theorem -/

section BookRoute

/-- **`g(ℤₙ, N/n) = 𝔾_N`** (proof of Theorem 3.6.1, p. 488): for `N ≤ Mn`,
`(N/n)^{-1/2} ℤₙ(N/n, ·) = 𝔾_N` in `ℓ^∞(𝓕)`. -/
theorem randomTimeSliceLInf_seqEmpProcLInfRealOf
    (hB : IsPointwiseCentredBounded P 𝓕) {M : ℝ} (hM : 0 ≤ M) {n N : ℕ}
    (hN : (N : ℝ) ≤ M * n) (x : ℕ → 𝒳) :
    randomTimeSliceLInf hM (seqEmpProcLInfRealOf P hB M n x, (N : ℝ) / n) =
      empProcLInfOf P hB (fun i : Fin N => x i) := by
  have hmem : (N : ℝ) / n ∈ Set.Icc 0 M := by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hM
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rwa [div_le_iff₀ hn']
  rw [randomTimeSliceLInf_of_mem hM _ hmem]
  ext f
  simp only [timeSliceLInf_apply, seqEmpProcLInfRealOf_apply, empProcLInfOf_apply,
    empProc_eq_centredPartialSum, seqEmpProc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hN0 : N = 0 := by
      have : (N : ℝ) ≤ 0 := by simpa using hN
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    subst hN0
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hfl : ⌊(n : ℝ) * ((N : ℝ) / n)⌋₊ = N := by
      rw [mul_div_cancel₀ _ hn'.ne', Nat.floor_natCast]
    rw [hfl, ← mul_assoc, ← mul_inv, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hn'.le),
      div_mul_cancel₀ _ hn'.ne']

variable [IsProbabilityMeasure P] {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- If `Yₙ ≤ M` everywhere and `Yₙ → ν` in outer probability, then `ν ≤ M` almost surely. -/
theorem ae_le_of_tendstoOuterProb_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {ν : Ω → ℝ} {M : ℝ} (hY : ∀ n ω, Y n ω ≤ M)
    (hYν : TendstoOuterProb μ Y atTop ν) : ∀ᵐ ω ∂μ, ν ω ≤ M := by
  have h0 : ∀ k : ℕ, μ {ω | M + 1 / ((k : ℝ) + 1) < ν ω} = 0 := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    refine le_antisymm (ge_of_tendsto' (hYν _ hk) fun n => measure_mono fun ω hω => ?_)
      bot_le
    show 1 / ((k : ℝ) + 1) < dist (Y n ω) (ν ω)
    have h1 := hY n ω
    have h2 : M + 1 / ((k : ℝ) + 1) < ν ω := hω
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null h0)
  have hlt : M < ν ω := lt_of_not_ge hω
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  exact Set.mem_iUnion.2 ⟨k, show M + 1 / ((k : ℝ) + 1) < ν ω by linarith⟩

/-- The core of the book's proof of Theorem 3.6.1 (p. 488) for `1 ≤ M`: with `K` the
Kiefer–Müller law on `[0, M] × 𝓕`, `N_n ≤ Mn` and `N_n / n → ν > 0` in outer probability,
`𝔾_{N_n} ⇝ K ∘ (z ↦ z(1, ·))⁻¹`. -/
theorem IsDonsker.weakConv_empProcLInfOf_randomIndex_of_le_aux {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {M : ℝ} (hM1 : 1 ≤ M) {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}
    (hK : IsKieferMullerLaw P M K) {N : ℕ → (ℕ → 𝒳) × 𝒵 → ℕ}
    (hNM : ∀ n p, (N n p : ℝ) ≤ M * n) {ν : (ℕ → 𝒳) × 𝒵 → ℝ} (hνm : Measurable ν)
    (hνpos : ∀ᵐ p ∂(canonLaw P).prod Q, 0 < ν p)
    (hN : TendstoOuterProb ((canonLaw P).prod Q) (fun n p => (N n p : ℝ) / n) atTop ν) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
      (fun n p => empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i)) atTop
      (K.map (timeSliceLInf ⟨1, zero_le_one, hM1⟩)) := by
  set μ := (canonLaw P).prod Q with hμdef
  have hM : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hDon.memLp_two hf (hFm f hf)
  have := hK.1
  have : IsProbabilityMeasure (μ.map ν) :=
    (Measure.isProbabilityMeasure_map_iff hνm.aemeasurable).2 inferInstance
  have hJ := hDon.weakConv_seqEmpProcLInfRealOf_prodMk hFm Q M hK hνm hN
  have hpos : ∀ᵐ r ∂μ.map ν, 0 < r :=
    (ae_map_iff hνm.aemeasurable (measurableSet_lt measurable_const measurable_id)).2 hνpos
  have hle : ∀ᵐ r ∂μ.map ν, r ≤ M :=
    (ae_map_iff hνm.aemeasurable (measurableSet_le measurable_id measurable_const)).2
      (ae_le_of_tendstoOuterProb_of_le (fun n p => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simpa using hM.le
        · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [div_le_iff₀ hn']
          exact hNM n p) hN)
  have hmap := hJ.map_of_ae_continuousAt''
    (hK.ae_continuousAt_randomTimeSliceLInf hf2 hM hpos)
  rw [hK.map_prod_randomTimeSliceLInf hf2 hM (hpos.and hle) ⟨1, zero_le_one, hM1⟩ one_pos]
    at hmap
  have e : (fun n p => empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i)) = fun n p =>
      randomTimeSliceLInf hM.le
        (seqEmpProcLInfRealOf P hDon.1 M n (fun i => p.1 i), (N n p : ℝ) / n) := by
    funext n p
    exact (randomTimeSliceLInf_seqEmpProcLInfRealOf hDon.1 hM.le (hNM n p) _).symm
  rw [e]
  exact hmap

/-- **Theorem 3.6.1 by the book's route** (proof of Theorem 3.6.1, p. 488, under the special
assumptions `c_n = n` and `N_n / n ≤ M`). Let `𝓕` be a nonempty `P`-Donsker class of measurable
functions (`IsDonsker`, p. 130) with `𝔾ₙ ⇝ L` on `(𝒳^∞, P^∞)`, and let the observations be the
first factor of `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`. If the `ℕ`-valued maps `N_n` satisfy `N_n ≤ Mn` for a
number `M > 0` and `N_n / n → ν` in outer probability for a random variable `ν` with
`P(ν > 0) = 1`, then `𝔾_{N_n} ⇝ L`.

The proof is the book's: `(ℤₙ, N_n/n) ⇝ K ⊗ (P ∘ ν⁻¹)` in `ℓ^∞([0, M] × 𝓕) × ℝ` (Theorem 3.6.2,
`IsDonsker.weakConv_seqEmpProcLInfRealOf_prodMk`), `𝔾_{N_n} = (N_n/n)^{-1/2} ℤₙ(N_n/n, ·)`, the
continuous mapping theorem (Theorem 1.3.6, `WeakConv.map_of_ae_continuousAt''`) at the points
where the Kiefer–Müller paths are continuous in time
(`IsKieferMullerLaw.ae_isTimeUniformContinuous`), and the identification of the law of
`ν^{-1/2} ℤ(ν, ·)` (`IsKieferMullerLaw.map_prod_randomTimeSliceLInf`). `L` is identified by
the same argument with `N_n = n`. -/
theorem IsDonsker.weakConv_empProcLInfOf_randomIndex_of_le {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {M : ℝ} {N : ℕ → (ℕ → 𝒳) × 𝒵 → ℕ} (hNM : ∀ n p, (N n p : ℝ) ≤ M * n)
    {ν : (ℕ → 𝒳) × 𝒵 → ℝ} (hνm : Measurable ν)
    (hνpos : ∀ᵐ p ∂(canonLaw P).prod Q, 0 < ν p)
    (hN : TendstoOuterProb ((canonLaw P).prod Q) (fun n p => (N n p : ℝ) / n) atTop ν) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
      (fun n p => empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i)) atTop L := by
  set M' : ℝ := max M 1 with hM'def
  have hM1 : (1 : ℝ) ≤ M' := le_max_right _ _
  obtain ⟨K, hK⟩ := hDon.exists_isKieferMullerLaw hFm M'
  have hNM' : ∀ n p, (N n p : ℝ) ≤ M' * n := fun n p =>
    (hNM n p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have h1 := hDon.weakConv_empProcLInfOf_randomIndex_of_le_aux hFm Q hM1 hK hNM' hνm hνpos hN
  have h2 := hDon.weakConv_empProcLInfOf_randomIndex_of_le_aux hFm Q hM1 hK (N := fun n _ => n)
    (fun n _ => le_mul_of_one_le_left (Nat.cast_nonneg _) hM1) (ν := fun _ => 1)
    measurable_const (Eventually.of_forall fun _ => one_pos) (fun ε hε => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [div_self hn', not_lt.2 hε.le])
  have := hK.1
  have : IsProbabilityMeasure (K.map (timeSliceLInf (𝓕 := 𝓕) ⟨1, zero_le_one, hM1⟩)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_timeSliceLInf _).aemeasurable).2
      inferInstance
  rw [h2.unique (hL.comp_fst_prod (ρ := Q))] at h1
  exact h1

/-- **Theorem 3.6.1 by the book's route with `c_n = n`** (proof of Theorem 3.6.1, p. 488,
second paragraph: the truncation `N_{n,M} = N_n ∧ Mn`). Under the hypotheses of
`IsDonsker.weakConv_empProcLInfOf_randomIndex_of_le` without the bound `N_n ≤ Mn`: if
`N_n / n → ν` in outer probability for a random variable `ν` with `P(ν > 0) = 1`, then
`𝔾_{N_n} ⇝ L`. Proof: `𝔾_{N_n ∧ mn} ⇝ L` for every `m ≥ 1` by the bounded case, and
`limsup P*(N_n ∧ mn ≠ N_n) ≤ P(ν > m − 1) → 0` as `m → ∞`. -/
theorem IsDonsker.weakConv_empProcLInfOf_randomIndex_natCast {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (Q : Measure 𝒵)
    [IsProbabilityMeasure Q] {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {N : ℕ → (ℕ → 𝒳) × 𝒵 → ℕ} {ν : (ℕ → 𝒳) × 𝒵 → ℝ} (hνm : Measurable ν)
    (hνpos : ∀ᵐ p ∂(canonLaw P).prod Q, 0 < ν p)
    (hN : TendstoOuterProb ((canonLaw P).prod Q) (fun n p => (N n p : ℝ) / n) atTop ν) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
      (fun n p => empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i)) atTop L := by
  classical
  set μ := (canonLaw P).prod Q with hμdef
  have htr : ∀ m : ℕ, 0 < m → WeakConv (fun _ : ℕ => μ)
      (fun n p => empProcLInfOf P hDon.1 (fun i : Fin (min (N n p) (m * n)) => p.1 i))
      atTop L := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    refine hDon.weakConv_empProcLInfOf_randomIndex_of_le hFm Q hL (M := m) (fun n p => ?_)
      (ν := fun p => min (ν p) m) (hνm.min measurable_const) ?_ ?_
    · push_cast
      exact min_le_right _ _
    · filter_upwards [hνpos] with p hp
      exact lt_min hp hm'
    · intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hN ε hε)
        (fun _ => bot_le) (fun n => measure_mono ?_)
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      show ε < dist ((N n p : ℝ) / n) (ν p)
      have e : ((min (N n p) (m * n) : ℕ) : ℝ) / n = min ((N n p : ℝ) / n) m := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hm'.le]
        · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [Nat.cast_min, Nat.cast_mul, ← min_div_div_right hn'.le,
            mul_div_cancel_right₀ _ hn'.ne']
      beta_reduce at hp
      rw [e, Real.dist_eq] at hp
      rw [Real.dist_eq]
      refine hp.trans_le ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      simp
  have htail : Tendsto (fun m : ℕ => μ {p | (m : ℝ) - 1 < ν p}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun m : ℕ => {p | (m : ℝ) - 1 < ν p})
      (fun m => (measurableSet_lt measurable_const hνm).nullMeasurableSet)
      (fun i j hij p (hp : (j : ℝ) - 1 < ν p) => show (i : ℝ) - 1 < ν p by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ m : ℕ, {p | (m : ℝ) - 1 < ν p}) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (ν p + 1)
      have := Set.mem_iInter.1 hp m
      simp only [Set.mem_ofPred_eq] at this
      linarith
    rwa [hempty, measure_empty] at h
  refine weakConv_of_forall_isClosed fun F hF => ENNReal.le_of_forall_pos_le_add
    fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  set η : ℝ := (ε : ℝ) / 3 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨m, hmt, hm1⟩ := (((ENNReal.tendsto_nhds_zero.1 htail) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη)).and (eventually_gt_atTop 0)).exists
  have hls := (htr m hm1).limsup_measure_le_of_isClosed hF
  have hlt := hls.trans_lt (ENNReal.lt_add_right (measure_ne_top L F)
    (ENNReal.ofReal_pos.2 hη).ne')
  have hE := (ENNReal.tendsto_nhds_zero.1 (hN 1 one_pos)) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη)
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_lt_of_limsup_lt hlt, hE, eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hincl : {p | empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i) ∈ F} ⊆
      {p | empProcLInfOf P hDon.1 (fun i : Fin (min (N n p) (m * n)) => p.1 i) ∈ F} ∪
        {p | (m : ℝ) - 1 < ν p} ∪ {p | 1 < dist ((N n p : ℝ) / n) (ν p)} := by
    intro p (hp : empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i) ∈ F)
    by_cases hNm : N n p ≤ m * n
    · refine Or.inl (Or.inl ?_)
      show empProcLInfOf P hDon.1 (fun i : Fin (min (N n p) (m * n)) => p.1 i) ∈ F
      rw [min_eq_left hNm]
      exact hp
    · by_cases hν : (m : ℝ) - 1 < ν p
      · exact Or.inl (Or.inr hν)
      · refine Or.inr ?_
        show 1 < dist ((N n p : ℝ) / n) (ν p)
        have h3 : (m : ℝ) * n < N n p := by exact_mod_cast not_le.1 hNm
        have h4 : (m : ℝ) < (N n p : ℝ) / n := by rwa [lt_div_iff₀ hn']
        rw [Real.dist_eq]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  calc μ {p | empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i) ∈ F}
      ≤ μ {p | empProcLInfOf P hDon.1 (fun i : Fin (min (N n p) (m * n)) => p.1 i) ∈ F} +
          μ {p | (m : ℝ) - 1 < ν p} + μ {p | 1 < dist ((N n p : ℝ) / n) (ν p)} :=
        (measure_mono hincl).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ (L F + ENNReal.ofReal η) + ENNReal.ofReal η + ENNReal.ofReal η :=
        add_le_add (add_le_add h1.le hmt) h2
    _ = L F + ε := by
        rw [add_assoc, add_assoc, ← ENNReal.ofReal_add hη.le hη.le,
          ← ENNReal.ofReal_add hη.le (by positivity),
          show η + (η + η) = (ε : ℝ) by rw [hηdef]; ring, ENNReal.ofReal_coe_nnreal]

end BookRoute

/-! ### Non-vacuity -/

section Examples

/-- A real `ν ≥ 0` and `N_n = ⌊nν⌋` give `|N_n / n − ν| ≤ 1/n`. -/
theorem abs_natFloor_mul_div_sub_le {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 ≤ v) :
    |(⌊(n : ℝ) * v⌋₊ : ℝ) / n - v| ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) * v := by positivity
  have h1 : (⌊(n : ℝ) * v⌋₊ : ℝ) ≤ n * v := Nat.floor_le h0
  have h2 : (n : ℝ) * v < ⌊(n : ℝ) * v⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [show (⌊(n : ℝ) * v⌋₊ : ℝ) / n - v = ((⌊(n : ℝ) * v⌋₊ : ℝ) - n * v) / n by field_simp,
    abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn', abs_le]
  constructor <;> linarith

/-- `N_n = ⌊nν⌋` for a nonnegative `ν` gives `N_n / n → ν` in outer probability. -/
theorem tendstoOuterProb_natFloor_mul_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) :
    TendstoOuterProb μ (fun (n : ℕ) ω => (⌊(n : ℝ) * ν ω⌋₊ : ℝ) / n) atTop ν := by
  intro ε hε
  have h := tendsto_measure_lt_abs_of_eventually_le (μ := μ) (b := fun n : ℕ => 1 / (n : ℝ))
    (Y := fun (n : ℕ) ω => (⌊(n : ℝ) * ν ω⌋₊ : ℝ) / n - ν ω) tendsto_one_div_atTop_nhds_zero_nat
    (by
      filter_upwards [eventually_gt_atTop 0] with n hn ω
      exact abs_natFloor_mul_div_sub_le hn (hν ω)) hε
  simpa only [Real.dist_eq] using h

/-- **Non-vacuity of the book's route with a data-dependent bounded `ν`**: for the half-value
steps under any law `P` on `ℝ` (a Donsker class that is not pointwise separable when `P` has no
atoms), the data-dependent random limit `ν = 1 + 1{X₀ > 0}` and `N_n = ⌊nν⌋ ≤ 2n`,
`𝔾_{N_n} ⇝ L`, the limit of `𝔾ₙ`. -/
theorem weakConv_empProcLInfOf_randomIndex_of_le_halfStepClass (P : Measure ℝ)
    [IsProbabilityMeasure P] {L : Measure (LInf halfStepClass)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P
      (isDonsker_halfStepClass P).1 (fun i : Fin n => canonSample i ω)) atTop L) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod (Measure.dirac ()))
      (fun n p => empProcLInfOf P (isDonsker_halfStepClass P).1
        (fun i : Fin ⌊(n : ℝ) * (1 + if 0 < p.1 0 then 1 else 0)⌋₊ => p.1 i)) atTop L := by
  have hνm : Measurable fun p : (ℕ → ℝ) × Unit => (1 : ℝ) + if 0 < p.1 0 then 1 else 0 :=
    measurable_const.add (Measurable.ite (measurableSet_lt measurable_const
      ((measurable_pi_apply 0).comp measurable_fst)) measurable_const measurable_const)
  have hν0 : ∀ p : (ℕ → ℝ) × Unit, (0 : ℝ) ≤ 1 + if 0 < p.1 0 then 1 else 0 := fun p => by
    split_ifs <;> norm_num
  refine (isDonsker_halfStepClass P).weakConv_empProcLInfOf_randomIndex_of_le
    measurable_halfStepClass (Measure.dirac ()) hL (M := 2) (fun n p => ?_) hνm
    (Eventually.of_forall fun p => by split_ifs <;> norm_num)
    (tendstoOuterProb_natFloor_mul_div _ hν0)
  have hv : (1 : ℝ) + (if 0 < p.1 0 then 1 else 0) ≤ 2 := by split_ifs <;> norm_num
  calc (⌊(n : ℝ) * (1 + if 0 < p.1 0 then 1 else 0)⌋₊ : ℝ)
      ≤ n * (1 + if 0 < p.1 0 then 1 else 0) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hν0 p))
    _ ≤ 2 * n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **Non-vacuity of the truncation step with an unbounded `ν`**: for the half-value steps under
any law `P` on `ℝ`, the extra factor `(ℝ, N(0, 1))` with coordinate `Z`, the unbounded random
limit `ν = 1 + Z²` (independent of the data) and `N_n = ⌊nν⌋`, `𝔾_{N_n} ⇝ L`. -/
theorem weakConv_empProcLInfOf_randomIndex_natCast_halfStepClass (P : Measure ℝ)
    [IsProbabilityMeasure P] {L : Measure (LInf halfStepClass)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P
      (isDonsker_halfStepClass P).1 (fun i : Fin n => canonSample i ω)) atTop L) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod (gaussianReal 0 1))
      (fun n p => empProcLInfOf P (isDonsker_halfStepClass P).1
        (fun i : Fin ⌊(n : ℝ) * (1 + p.2 ^ 2)⌋₊ => p.1 i)) atTop L :=
  (isDonsker_halfStepClass P).weakConv_empProcLInfOf_randomIndex_natCast
    measurable_halfStepClass (gaussianReal 0 1) hL (ν := fun p => 1 + p.2 ^ 2)
    (measurable_const.add (measurable_snd.pow_const 2))
    (Eventually.of_forall fun p => by positivity)
    (tendstoOuterProb_natFloor_mul_div _ fun p => by positivity)

end Examples

end EmpiricalProcess
