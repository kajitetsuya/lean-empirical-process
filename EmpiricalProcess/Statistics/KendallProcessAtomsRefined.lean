/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KendallProcessAtoms

/-!
# Kendall's process when the conditional laws charge the hyperplanes of atoms

van der Vaart and Wellner (2023), §3.13.4.2, Corollary 3.13.20 (p. 581), on `ℝ^ι` (`ι` finite),
for laws `P` whose coordinate marginals have atoms, in a form that allows the conditional laws
`κ(s)` of `X₁` given `F(X₁) = s` to charge the hyperplanes `{x_j = t}` of atoms.

## Setting

`F(x) = P(−∞, x]`; `k₀` is a density of `F(X₁)` and `κ` a version of the conditional law of `X₁`
given `F(X₁) = s` (`hlaw`). `AtomRefinedPi P` is `ℝ^ι` with the usual topology refined by
declaring the closed half-spaces `{x : t ≤ x_j}` at the atoms `t` of the `j`-th marginal open;
it has the same Borel sets, and the paths `y ↦ 𝔾(1{· ≤ y})` of the limit of `√n(𝔽ₙ − F)` are
continuous for it (they are continuous from above across the hyperplanes of atoms).

## Main results

* `weakConv_kendall_edf_pi_gaussian_of_refined`,
  `tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_refined`:
  **Corollary 3.13.20** (asymptotic linearity `√n(𝕂ₙ − K₀) = 𝔾ₙ f_θ + o_P(1)` uniformly on
  `[a, b]`, and weak convergence to the tight centred Gaussian law with covariance
  `cov_P(f_s, f_t)`) under (i) continuity of `k₀` at the points of `[a, b]` and (ii') weak
  continuity of `κ` at every `s ∈ [a, b]` for the topology of `AtomRefinedPi P`. Condition (ii')
  implies the book's (ii) (`IsWeaklyContinuousAt.of_atomRefinedPi`) and follows from (ii) when
  `κ(s)` does not charge the hyperplanes of atoms (`isWeaklyContinuousAt_atomRefinedPi`), so these
  theorems contain `weakConv_kendall_edf_pi_gaussian_of_atoms`.
* `AtomRefinedPi.continuousAt_ofPi_comp`: a curve is refined-continuous at `s` if it is
  continuous and does not drop below a hyperplane of an atom on which it sits at `s`; with it,
  (ii') is checked for conditional laws that are mixtures of point masses moving along curves.
* `weakConv_kendall_edf_twoLine_gaussian`: non-vacuity with the conditional laws concentrated
  on the hyperplanes of atoms: `X = (B, Z)`, `B` Bernoulli`(1/2)`, `Z` uniform on `[0, 1]`
  independent, on `[1/8, 3/8]`; the limit is non-degenerate, and `κ(s)` charges the hyperplanes
  `{x₀ = 0}`, `{x₀ = 1}` (`twoLineKernel_coordAtomSet_ne_zero`), so the earlier condition
  `κ(s)(D) = 0` fails.

## Relation to the book and what is not formalized

* The book's proof applies Lemmas 3.13.17–3.13.18, which need the conditional law of `h(X₁)`
  given `F(X₁) = s` to be weakly continuous in `s` for the paths `h` of the limit of
  `√n(𝔽ₙ − F)`. When `F` has jumps these paths jump across the hyperplanes of atoms, and the
  book's (ii) requires a further argument to pass to the laws of these paths. Condition (ii')
  supplies one sufficient condition. An alternative is ordinary weak continuity together with
  local pointwise support on the exact conditioning levels, proved in
  `weakConv_kendall_edf_pi_gaussian_of_proper` (module `KendallProcessCdfGraph`). The
  nondegenerate model `weakConv_kendall_edf_bentTwoLine_gaussian` satisfies that theorem, and
  `not_isWeaklyContinuousAt_bentTwoLineKernel_refined` proves that (ii') fails for this model.
* Under the ordinary measurable Markov/a.e. regular-version interpretation, the printed
  corollary fails: `KendallAtomCrossing.unitSquare_counterexample` (module
  `KendallProcessCounterexampleSquare`) gives an explicit law on the unit square with a score
  density continuous on a neighborhood, a weakly continuous conditional version, and no
  uniform weak limit for its actual empirical Kendall process. Its conditional version is
  nonproper at one critical parameter. This does not contradict either the refined theorem
  here or the separately proved locally proper theorem, whose explicit pointwise level-set
  support goes beyond an almost-everywhere disintegration identity.
* Deviations from the book as in `tendsto_measure_sup_kendall_sub_empProc_edf_pi`: `[a, b]` is
  arbitrary, `k₀` is continuous only at the points of `[a, b]`, and the sample is the canonical
  i.i.d. sample.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

variable {ι : Type*} [Fintype ι]

section RefinedCriterion

/-- **A criterion for refined continuity of a curve**: a curve `c` in `ℝ^ι`, continuous at `s`,
is continuous at `s` as a curve in `AtomRefinedPi P` if every coordinate `j` at which `c(s)`
sits on a hyperplane of an atom (`P(x_j = c(s)_j) > 0`) does not drop below that hyperplane
near `s`. -/
theorem AtomRefinedPi.continuousAt_ofPi_comp (P : Measure (ι → ℝ)) {c : ℝ → ι → ℝ} {s : ℝ}
    (hc : ContinuousAt c s)
    (hat : ∀ j, 0 < P {y | y j = c s j} → ∀ᶠ s' in 𝓝 s, c s j ≤ c s' j) :
    ContinuousAt (fun s' => AtomRefinedPi.ofPi P (c s')) s := by
  show Tendsto (fun s' => AtomRefinedPi.ofPi P (c s')) (𝓝 s) (𝓝 (AtomRefinedPi.ofPi P (c s)))
  rw [AtomRefinedPi.nhds_eq]
  refine tendsto_iInf.2 fun S => tendsto_iInf.2 fun hS => tendsto_principal.2 ?_
  obtain ⟨hxS, hS | hS⟩ := hS
  · exact hc ((TopologicalSpace.isOpen_of_mem_countableBasis hS).mem_nhds hxS)
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hS
    have hxS' : t ≤ c s j := hxS
    rcases hxS'.lt_or_eq with hlt | heq
    · exact (hc.eventually ((isOpen_lt continuous_const (continuous_apply j)).mem_nhds hlt)).mono
        fun s' hs' => show t ≤ c s' j from le_of_lt hs'
    · have ht' : 0 < P {y | y j = c s j} := by rw [← heq]; exact ht
      exact (hat j ht').mono fun s' hs' => show t ≤ c s' j by rw [heq]; exact hs'

/-- **Refined weak continuity implies weak continuity**: a bounded continuous function on `ℝ^ι`
is continuous for the finer topology of `AtomRefinedPi P`. -/
theorem IsWeaklyContinuousAt.of_atomRefinedPi {P : Measure (ι → ℝ)} {κ : Kernel ℝ (ι → ℝ)}
    {s : ℝ} (h : IsWeaklyContinuousAt (AtomRefinedPi.kernel P κ) s) :
    IsWeaklyContinuousAt κ s := fun φ =>
  h (φ.compContinuous ⟨AtomRefinedPi.toPi P, AtomRefinedPi.continuous_toPi P⟩)

end RefinedCriterion

section Corollary

/-- **Corollary 3.13.20, asymptotic linearity, under refined weak continuity** (van der Vaart
and Wellner (2023), p. 581): for an i.i.d. sample from any law `P` on `ℝ^ι` (`ι` finite), under
(i) a density `k₀` of `F(X₁)` continuous at the points of `[a, b]` and (ii') a version `κ` of the
conditional law of `X₁` given `F(X₁) = s` (`hlaw`) that is weakly continuous at every
`s ∈ [a, b]` for the topology of `AtomRefinedPi P` (`hκR`),
`√n(𝕂ₙ − K₀) = 𝔾ₙ f_θ + o_P(1)` uniformly in `θ ∈ [a, b]`, `f_θ = kendallInfluence P k₀ κ θ`.

`AtomRefinedPi P` is `ℝ^ι` with the usual topology refined by declaring the closed half-spaces
`{x : t ≤ x_j}` at the atoms `t` of the coordinate marginals open; a function continuous for it
may jump across the hyperplane `{x_j = t}` when it is approached from below. Condition (ii')
implies the book's (ii) (weak continuity for the usual topology), and it follows from (ii) when
`κ(s)` does not charge the hyperplanes of atoms (`isWeaklyContinuousAt_atomRefinedPi`), so this
contains `tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_atoms`. Unlike that theorem, it
allows `κ(s)` to charge the hyperplanes; (ii') holds, for instance, when `κ(s')` is a mixture
of point masses with continuous weights moving along continuous curves that do not drop below
the hyperplanes on which they sit (`AtomRefinedPi.continuousAt_ofPi_comp`). See
`twoLineKernel` for an example with `κ(s)` concentrated on the hyperplanes. -/
theorem tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_refined (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s)
    {a b : ℝ} (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ))
    [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκR : ∀ s ∈ Icc a b, IsWeaklyContinuousAt (AtomRefinedPi.kernel P κ) s)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw P {ω | ∃ θ ∈ Icc a b, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, (Iic θ).indicator (1 : ℝ → ℝ)
        (empDistrib (fun j : Fin n => canonSample j ω) (canonSample i ω)) -
          ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) (P.real (Iic z)) ∂P) -
      empProc P (kendallInfluence P k₀ κ θ) (fun i : Fin n => canonSample i ω)|}) atTop
      (𝓝 0) := by
  set Q := AtomRefinedPi.measure P with hQ
  have hP := map_canonSample Q 0
  have h := tendsto_measure_sup_kendall_sub_empProc_edf (𝒳 := AtomRefinedPi P)
    (μ := canonLaw Q) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample Q) (identDistrib_canonSample Q)
    measurableSet_setOf_fst_le_snd_pi hk₀m hk₀0 hk₀K (AtomRefinedPi.kernel P κ)
    (by rw [hP]; exact hlaw) hκR
    (H := MeasurableOrthantPaths ι) (ev := fun h y => h.eval (AtomRefinedPi.toPi P y))
    (fun h => h.measurable_eval) (fun h h' z => h.abs_eval_sub_le h' _)
    (fun h => ⟨_, fun z => h.abs_eval_le _⟩)
    (𝒦 := {K | IsCompact K ∧
      ∀ h ∈ K, Continuous fun y : AtomRefinedPi P => h.eval (AtomRefinedPi.toPi P y)})
    (fun K hK => hK.1) (fun h hh => by obtain ⟨K, hK, hhK⟩ := hh; exact hK.2 h hhK)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact empProcOrthantPath_eval P _ z)
    (fun ε hε => exists_isCompact_refinedContinuous_empProcOrthantPath P hε) hx
  rw [hP] at h
  exact h

/-- **Corollary 3.13.20 with the limit identified, under refined weak continuity** (van der
Vaart and Wellner (2023), p. 581): under the hypotheses of
`tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_refined`, there is a tight Borel probability
measure `ν` on `ℓ^∞[a, b]` under which the coordinate process is a centred Gaussian process with
covariance `cov_P(f_s, f_t)` (a Gaussian measure, the only tight law with these marginals), such
that `(𝔾ₙ f_θ) ⇝ ν` and Kendall's process `√n(𝕂ₙ − K₀) ⇝ ν` in `ℓ^∞[a, b]`. This contains
`weakConv_kendall_edf_pi_gaussian_of_atoms` (where `κ(s)` does not charge the hyperplanes of
atoms) and covers laws whose conditional laws `κ(s)` live on those hyperplanes. Non-vacuity:
`weakConv_kendall_edf_twoLine_gaussian`. -/
theorem weakConv_kendall_edf_pi_gaussian_of_refined (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s)
    {a b : ℝ} (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ))
    [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκR : ∀ s ∈ Icc a b, IsWeaklyContinuousAt (AtomRefinedPi.kernel P κ) s) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (Icc a b)) => z θ)
        (fun s t => cov[kendallInfluence P k₀ κ s, kendallInfluence P k₀ κ t; P]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => cov[kendallInfluence P k₀ κ (c j),
          kendallInfluence P k₀ κ (c l); P])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ K) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ G : ℕ → (ℕ → ι → ℝ) → LInf (Icc a b),
        (∀ n ω (θ : Icc a b), G n ω θ = empProc P (kendallInfluence P k₀ κ θ)
          (fun i : Fin n => canonSample i ω)) →
        WeakConv (fun _ : ℕ => canonLaw P) G atTop ν) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => kendallProcess P
        (fun z => P.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
        (fun i : Fin n => canonSample i ω)) atTop ν := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuousAt_Icc hk₀K
  obtain ⟨ν, hνP, hνt, hGP, hmarg, hGa, huniq, ⟨G₀, hG₀⟩, hGν⟩ :=
    exists_weakConv_empProc_kendallInfluence_gaussian P hM κ
  refine ⟨ν, hνP, hνt, hGP, hmarg, hGa, huniq, hGν, ?_⟩
  set Q := AtomRefinedPi.measure P with hQ
  have hP := map_canonSample Q 0
  have h := weakConv_kendall_edf (𝒳 := AtomRefinedPi P)
    (μ := canonLaw Q) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample Q) (identDistrib_canonSample Q)
    measurableSet_setOf_fst_le_snd_pi hk₀m hk₀0 hk₀K (AtomRefinedPi.kernel P κ)
    (by rw [hP]; exact hlaw) hκR
    (H := MeasurableOrthantPaths ι) (ev := fun h y => h.eval (AtomRefinedPi.toPi P y))
    (fun h => h.measurable_eval) (fun h h' z => h.abs_eval_sub_le h' _)
    (fun h => ⟨_, fun z => h.abs_eval_le _⟩)
    (𝒦 := {K | IsCompact K ∧
      ∀ h ∈ K, Continuous fun y : AtomRefinedPi P => h.eval (AtomRefinedPi.toPi P y)})
    (fun K hK => hK.1) (fun h hh => by obtain ⟨K, hK, hhK⟩ := hh; exact hK.2 h hhK)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact empProcOrthantPath_eval P _ z)
    (fun ε hε => exists_isCompact_refinedContinuous_empProcOrthantPath P hε)
    (G := G₀) (fun n ω θ => by rw [hP]; exact hG₀ n ω θ) (hGν G₀ hG₀)
  have hK : WeakConv (fun _ : ℕ => canonLaw Q) (fun n ω => kendallProcess Q
      (fun z => Q.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
      (fun i : Fin n => canonSample i ω)) atTop ν := by
    simpa only [hP] using h
  exact hK

end Corollary

section TwoLine

/-- The point `(0, 2s)` of the line `{x₀ = 0}`. -/
noncomputable def twoLineLow (s : ℝ) : Fin 2 → ℝ := ![0, 2 * s]

/-- The point `(1, u)` of the line `{x₀ = 1}`. -/
noncomputable def twoLineHigh (u : ℝ) : Fin 2 → ℝ := ![1, u]

theorem continuous_twoLineLow : Continuous twoLineLow := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_const
  · exact continuous_const.mul continuous_id

theorem continuous_twoLineHigh : Continuous twoLineHigh := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_const
  · exact continuous_id

theorem measurable_twoLineLow : Measurable twoLineLow := continuous_twoLineLow.measurable

theorem measurable_twoLineHigh : Measurable twoLineHigh := continuous_twoLineHigh.measurable

@[simp] theorem twoLineLow_zero (s : ℝ) : twoLineLow s 0 = 0 := rfl
@[simp] theorem twoLineLow_one (s : ℝ) : twoLineLow s 1 = 2 * s := rfl
@[simp] theorem twoLineHigh_zero (u : ℝ) : twoLineHigh u 0 = 1 := rfl
@[simp] theorem twoLineHigh_one (u : ℝ) : twoLineHigh u 1 = u := rfl

private theorem twoLine_le_iff (x y : Fin 2 → ℝ) : x ≤ y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 := by
  simp [Pi.le_def, Fin.forall_fin_two]

/-- **The law of `X = (B, Z)`** with `B` Bernoulli`(1/2)` and `Z` uniform on `[0, 1]`
independent: half of the mass on `{(0, z) : z ∈ [0, 1]}` (parametrized by `z = 2s`,
`s ∈ [0, 1/2]`) and half on `{(1, u) : u ∈ [0, 1]}`. -/
noncomputable def twoLineLaw : Measure (Fin 2 → ℝ) :=
  (volume.restrict (Icc (0 : ℝ) (1 / 2))).map twoLineLow +
    (2⁻¹ : ℝ≥0∞) • (volume.restrict (Icc (0 : ℝ) 1)).map twoLineHigh

private theorem twoLine_ofReal_half : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]

theorem twoLineLaw_apply {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) :
    twoLineLaw S = volume (twoLineLow ⁻¹' S ∩ Icc 0 (1 / 2)) +
      2⁻¹ * volume (twoLineHigh ⁻¹' S ∩ Icc 0 1) := by
  rw [twoLineLaw, Measure.add_apply, Measure.smul_apply, Measure.map_apply measurable_twoLineLow hS,
    Measure.map_apply measurable_twoLineHigh hS, Measure.restrict_apply (measurable_twoLineLow hS),
    Measure.restrict_apply (measurable_twoLineHigh hS), smul_eq_mul]

instance isProbabilityMeasure_twoLineLaw : IsProbabilityMeasure twoLineLaw := by
  refine ⟨?_⟩
  rw [twoLineLaw_apply MeasurableSet.univ, preimage_univ, preimage_univ, univ_inter, univ_inter,
    Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, twoLine_ofReal_half, ENNReal.ofReal_one,
    mul_one, ENNReal.inv_two_add_inv_two]

/-- The second coordinate of `twoLineLaw` has no atoms. -/
theorem twoLineLaw_coord_one (t : ℝ) : twoLineLaw {y | y 1 = t} = 0 := by
  have hm : MeasurableSet {y : Fin 2 → ℝ | y 1 = t} :=
    measurableSet_eq_fun (measurable_pi_apply 1) measurable_const
  rw [twoLineLaw_apply hm]
  have h1 : twoLineLow ⁻¹' {y | y 1 = t} ∩ Icc 0 (1 / 2) ⊆ {t / 2} := fun s hs => by
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, twoLineLow_one] at hs
    simp only [mem_singleton_iff]; linarith [hs.1]
  have h2 : twoLineHigh ⁻¹' {y | y 1 = t} ∩ Icc 0 1 ⊆ {t} := fun s hs => by
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, twoLineHigh_one] at hs
    exact hs.1
  rw [measure_mono_null h1 (measure_singleton _), measure_mono_null h2 (measure_singleton _),
    mul_zero, add_zero]

/-- The distribution function on the line `{x₀ = 0}`: `F(0, 2s) = s` for `s ∈ [0, 1/2]`. -/
theorem twoLineLaw_real_Iic_low {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    twoLineLaw.real (Iic (twoLineLow s)) = s := by
  have e1 : twoLineLow ⁻¹' Iic (twoLineLow s) ∩ Icc 0 (1 / 2) = Icc 0 s := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Iic, twoLine_le_iff, twoLineLow_zero,
      twoLineLow_one, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, h0, -⟩; exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h⟩; exact ⟨⟨le_rfl, by linarith⟩, h0, by linarith [hs.2]⟩
  have e2 : twoLineHigh ⁻¹' Iic (twoLineLow s) ∩ Icc 0 1 = ∅ := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Iic, twoLine_le_iff, twoLineHigh_zero,
      twoLineLow_zero, mem_empty_iff_false, iff_false, not_and]
    intro h; norm_num at h
  rw [measureReal_def, twoLineLaw_apply measurableSet_Iic, e1, e2, measure_empty, mul_zero,
    add_zero, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hs.1]

/-- The distribution function on the line `{x₀ = 1}`: `F(1, u) = u` for `u ∈ [0, 1]`. -/
theorem twoLineLaw_real_Iic_high {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    twoLineLaw.real (Iic (twoLineHigh u)) = u := by
  have e1 : twoLineLow ⁻¹' Iic (twoLineHigh u) ∩ Icc 0 (1 / 2) = Icc 0 (u / 2) := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Iic, twoLine_le_iff, twoLineLow_zero,
      twoLineLow_one, twoLineHigh_zero, twoLineHigh_one, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, h0, -⟩; exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h⟩; exact ⟨⟨zero_le_one, by linarith⟩, h0, by linarith [hu.2]⟩
  have e2 : twoLineHigh ⁻¹' Iic (twoLineHigh u) ∩ Icc 0 1 = Icc 0 u := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Iic, twoLine_le_iff, twoLineHigh_zero,
      twoLineHigh_one, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, h0, -⟩; exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩; exact ⟨⟨le_rfl, h⟩, h0, h.trans hu.2⟩
  rw [measureReal_def, twoLineLaw_apply measurableSet_Iic, e1, e2, Real.volume_Icc,
    Real.volume_Icc, sub_zero, sub_zero, ← twoLine_ofReal_half, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by linarith [hu.1]) (by nlinarith [hu.1]),
    ENNReal.toReal_ofReal (by nlinarith [hu.1])]
  ring

/-- The density of `F(X)`: `3/2` on `[0, 1/2]` and `1/2` on `(1/2, 1]`. -/
noncomputable def twoLineDensity (s : ℝ) : ℝ :=
  (Icc (0 : ℝ) (1 / 2)).indicator (fun _ => 1) s + (Icc (0 : ℝ) 1).indicator (fun _ => 1 / 2) s

theorem measurable_twoLineDensity : Measurable twoLineDensity :=
  (measurable_const.indicator measurableSet_Icc).add (measurable_const.indicator measurableSet_Icc)

theorem twoLineDensity_nonneg (s : ℝ) : 0 ≤ twoLineDensity s :=
  add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) s)
    (indicator_nonneg (fun _ _ => by norm_num) s)

/-- The weight `2/3` of the line `{x₀ = 0}` in the conditional law at levels `s ∈ [0, 1/2]`. -/
noncomputable def twoLineWeight (s : ℝ) : ℝ := (Icc (0 : ℝ) (1 / 2)).indicator (fun _ => 2 / 3) s

theorem measurable_twoLineWeight : Measurable twoLineWeight :=
  measurable_const.indicator measurableSet_Icc

theorem twoLineWeight_nonneg (s : ℝ) : 0 ≤ twoLineWeight s :=
  indicator_nonneg (fun _ _ => by norm_num) s

theorem twoLineWeight_le_one (s : ℝ) : twoLineWeight s ≤ 1 := by
  unfold twoLineWeight
  by_cases hs : s ∈ Icc (0 : ℝ) (1 / 2)
  · rw [indicator_of_mem hs]; norm_num
  · rw [indicator_of_notMem hs]; norm_num

/-- **The conditional law of `X` given `F(X) = s`**: for `s ∈ [0, 1/2]`,
`(2/3) δ_{(0, 2s)} + (1/3) δ_{(1, s)}`; for `s ∉ [0, 1/2]`, `δ_{(1, s)}`. -/
noncomputable def twoLineKernel : Kernel ℝ (Fin 2 → ℝ) where
  toFun s := ENNReal.ofReal (twoLineWeight s) • Measure.dirac (twoLineLow s) +
    ENNReal.ofReal (1 - twoLineWeight s) • Measure.dirac (twoLineHigh s)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp measurable_twoLineWeight).mul
      ((measurable_one.indicator hA).comp measurable_twoLineLow)).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_twoLineWeight)).mul
      ((measurable_one.indicator hA).comp measurable_twoLineHigh))

theorem twoLineKernel_apply (s : ℝ) : twoLineKernel s =
    ENNReal.ofReal (twoLineWeight s) • Measure.dirac (twoLineLow s) +
      ENNReal.ofReal (1 - twoLineWeight s) • Measure.dirac (twoLineHigh s) := rfl

theorem twoLineKernel_apply_measurableSet (s : ℝ) {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A) :
    twoLineKernel s A = ENNReal.ofReal (twoLineWeight s) * A.indicator 1 (twoLineLow s) +
      ENNReal.ofReal (1 - twoLineWeight s) * A.indicator 1 (twoLineHigh s) := by
  rw [twoLineKernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA, smul_eq_mul, smul_eq_mul]

instance : IsMarkovKernel twoLineKernel :=
  ⟨fun s => ⟨by
    rw [twoLineKernel_apply_measurableSet s MeasurableSet.univ, indicator_univ]
    simp only [Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (twoLineWeight_nonneg s) (by linarith [twoLineWeight_le_one s]),
      add_sub_cancel, ENNReal.ofReal_one]⟩⟩

/-- **The joint law of `(F(X), X)`** for `X ∼ twoLineLaw`: `F(X)` has density `twoLineDensity`
and conditional law `twoLineKernel`. -/
theorem twoLineLaw_map_eq_compProd :
    twoLineLaw.map (fun z ↦ (twoLineLaw.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (twoLineDensity s)) ⊗ₘ twoLineKernel := by
  have hF : Measurable fun z : Fin 2 → ℝ => twoLineLaw.real (Iic z) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi twoLineLaw
  have hg : Measurable fun z : Fin 2 → ℝ => (twoLineLaw.real (Iic z), z) :=
    hF.prodMk measurable_id
  have hΦ1 : Measurable fun s : ℝ => (s, twoLineLow s) := measurable_id.prodMk measurable_twoLineLow
  have hΦ2 : Measurable fun s : ℝ => (s, twoLineHigh s) :=
    measurable_id.prodMk measurable_twoLineHigh
  set g : (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun z ↦ (twoLineLaw.real (Iic z), z) with hgdef
  have hL : twoLineLaw.map g =
      (volume.restrict (Icc (0 : ℝ) (1 / 2))).map (fun s => (s, twoLineLow s)) +
        (2⁻¹ : ℝ≥0∞) • (volume.restrict (Icc (0 : ℝ) 1)).map (fun s => (s, twoLineHigh s)) := by
    have e1 : (volume.restrict (Icc (0 : ℝ) (1 / 2))).map (g ∘ twoLineLow) =
        (volume.restrict (Icc (0 : ℝ) (1 / 2))).map (fun s => (s, twoLineLow s)) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [Function.comp_apply, hgdef, twoLineLaw_real_Iic_low hs]
    have e2 : (volume.restrict (Icc (0 : ℝ) 1)).map (g ∘ twoLineHigh) =
        (volume.restrict (Icc (0 : ℝ) 1)).map (fun s => (s, twoLineHigh s)) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [Function.comp_apply, hgdef, twoLineLaw_real_Iic_high hs]
    rw [twoLineLaw, Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
      Measure.map_map hg measurable_twoLineLow, Measure.map_map hg measurable_twoLineHigh, e1, e2]
  rw [hL]
  ext A hA
  set f₁ : ℝ → ℝ≥0∞ := fun s => A.indicator 1 (s, twoLineLow s) with hf₁
  set f₂ : ℝ → ℝ≥0∞ := fun s => A.indicator 1 (s, twoLineHigh s) with hf₂
  have hpm : Measurable fun p : ℝ × (Fin 2 → ℝ) =>
      A.indicator (1 : ℝ × (Fin 2 → ℝ) → ℝ≥0∞) p := measurable_one.indicator hA
  have hf₁m : Measurable f₁ := hpm.comp hΦ1
  have hf₂m : Measurable f₂ := hpm.comp hΦ2
  have hLHS : ((volume.restrict (Icc (0 : ℝ) (1 / 2))).map (fun s => (s, twoLineLow s)) +
      (2⁻¹ : ℝ≥0∞) • (volume.restrict (Icc (0 : ℝ) 1)).map (fun s => (s, twoLineHigh s))) A =
      (∫⁻ s in Icc 0 (1 / 2), f₁ s) + ∫⁻ s in Icc 0 1, 2⁻¹ * f₂ s := by
    rw [Measure.add_apply, Measure.smul_apply, Measure.map_apply hΦ1 hA, Measure.map_apply hΦ2 hA,
      ← lintegral_indicator_one (hΦ1 hA), ← lintegral_indicator_one (hΦ2 hA), smul_eq_mul,
      lintegral_const_mul _ hf₂m]
    rfl
  have hRHS : ((volume.withDensity fun s ↦ ENNReal.ofReal (twoLineDensity s)) ⊗ₘ
      twoLineKernel) A = (∫⁻ s in Icc 0 (1 / 2), f₁ s) + ∫⁻ s in Icc 0 1, 2⁻¹ * f₂ s := by
    have hdm : Measurable fun s ↦ ENNReal.ofReal (twoLineDensity s) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.indicator measurableSet_Icc).add
        (measurable_const.indicator measurableSet_Icc))
    rw [Measure.compProd_apply hA, lintegral_withDensity_eq_lintegral_mul _ hdm
      (Kernel.measurable_kernel_prodMk_left hA)]
    have hpt : ∀ s, ((fun s ↦ ENNReal.ofReal (twoLineDensity s)) *
        fun s => twoLineKernel s (Prod.mk s ⁻¹' A)) s =
        (Icc (0 : ℝ) (1 / 2)).indicator f₁ s +
          (Icc (0 : ℝ) 1).indicator (fun s => 2⁻¹ * f₂ s) s := by
      intro s
      rw [Pi.mul_apply, twoLineKernel_apply_measurableSet s (measurable_prodMk_left hA)]
      have e1 : (Prod.mk s ⁻¹' A).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (twoLineLow s) = f₁ s := rfl
      have e2 : (Prod.mk s ⁻¹' A).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (twoLineHigh s) = f₂ s :=
        rfl
      rw [e1, e2, mul_add, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (twoLineDensity_nonneg s),
        ← ENNReal.ofReal_mul (twoLineDensity_nonneg s)]
      unfold twoLineDensity twoLineWeight
      by_cases h1 : s ∈ Icc (0 : ℝ) (1 / 2)
      · have h2 : s ∈ Icc (0 : ℝ) 1 := ⟨h1.1, by linarith [h1.2]⟩
        simp only [indicator_of_mem h1, indicator_of_mem h2]
        rw [show ((1 : ℝ) + 1 / 2) * (2 / 3) = 1 by norm_num,
          show ((1 : ℝ) + 1 / 2) * (1 - 2 / 3) = 1 / 2 by norm_num, ENNReal.ofReal_one, one_mul,
          twoLine_ofReal_half]
      · simp only [indicator_of_notMem h1]
        by_cases h2 : s ∈ Icc (0 : ℝ) 1
        · simp only [indicator_of_mem h2]
          rw [show ((0 : ℝ) + 1 / 2) * 0 = 0 by norm_num,
            show ((0 : ℝ) + 1 / 2) * (1 - 0) = 1 / 2 by norm_num, ENNReal.ofReal_zero, zero_mul,
            zero_add, zero_add, twoLine_ofReal_half]
        · simp only [indicator_of_notMem h2]
          simp
    simp_rw [hpt]
    rw [lintegral_add_left (hf₁m.indicator measurableSet_Icc),
      lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Icc]
  rw [hLHS, hRHS]

theorem continuousAt_twoLineDensity {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContinuousAt twoLineDensity s := by
  refine (continuousAt_const (y := (1 + 1 / 2 : ℝ))).congr ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  rw [twoLineDensity, indicator_of_mem (Ioo_subset_Icc_self hu),
    indicator_of_mem (show u ∈ Icc (0 : ℝ) 1 from ⟨hu.1.le, by linarith [hu.2]⟩)]

theorem continuousAt_twoLineWeight {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContinuousAt twoLineWeight s := by
  refine (continuousAt_const (y := (2 / 3 : ℝ))).congr ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  rw [twoLineWeight, indicator_of_mem (Ioo_subset_Icc_self hu)]

/-- **Weak continuity of `twoLineKernel` for the refined topology** at every `s ∈ (0, 1/2)`:
both lines lie in hyperplanes of atoms of the first coordinate, and the curves
`s ↦ (0, 2s)` and `s ↦ (1, s)` stay in them. -/
theorem isWeaklyContinuousAt_twoLineKernel_refined {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsWeaklyContinuousAt (AtomRefinedPi.kernel twoLineLaw twoLineKernel) s := by
  intro φ
  have hφm : StronglyMeasurable φ := φ.continuous.stronglyMeasurable
  have heq : (fun s' => ∫ y, φ y ∂(AtomRefinedPi.kernel twoLineLaw twoLineKernel s')) =
      fun s' => twoLineWeight s' * φ (AtomRefinedPi.ofPi twoLineLaw (twoLineLow s')) +
        (1 - twoLineWeight s') * φ (AtomRefinedPi.ofPi twoLineLaw (twoLineHigh s')) := by
    funext s'
    have hk : AtomRefinedPi.kernel twoLineLaw twoLineKernel s' =
        ENNReal.ofReal (twoLineWeight s') •
          Measure.dirac (AtomRefinedPi.ofPi twoLineLaw (twoLineLow s')) +
        ENNReal.ofReal (1 - twoLineWeight s') •
          Measure.dirac (AtomRefinedPi.ofPi twoLineLaw (twoLineHigh s')) := rfl
    rw [hk, integral_add_measure ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, integral_dirac' _ _ hφm, integral_dirac' _ _ hφm,
      ENNReal.toReal_ofReal (twoLineWeight_nonneg s'),
      ENNReal.toReal_ofReal (by linarith [twoLineWeight_le_one s']), smul_eq_mul, smul_eq_mul]
  rw [heq]
  have hw := continuousAt_twoLineWeight hs
  have hlow : ContinuousAt (fun s' => AtomRefinedPi.ofPi twoLineLaw (twoLineLow s')) s := by
    refine AtomRefinedPi.continuousAt_ofPi_comp twoLineLaw continuous_twoLineLow.continuousAt
      fun j hj => ?_
    fin_cases j
    · exact Eventually.of_forall fun s' => by simp
    · exact absurd hj (by simp [twoLineLaw_coord_one])
  have hhigh : ContinuousAt (fun s' => AtomRefinedPi.ofPi twoLineLaw (twoLineHigh s')) s := by
    refine AtomRefinedPi.continuousAt_ofPi_comp twoLineLaw continuous_twoLineHigh.continuousAt
      fun j hj => ?_
    fin_cases j
    · exact Eventually.of_forall fun s' => by simp
    · exact absurd hj (by simp [twoLineLaw_coord_one])
  exact (hw.mul (φ.continuous.continuousAt.comp hlow)).add
    ((continuousAt_const.sub hw).mul (φ.continuous.continuousAt.comp hhigh))

/-- **The conditional laws of `twoLineLaw` live on the hyperplanes of atoms**: the first
coordinate has atoms at `0` and `1`, and `κ(s)` charges `{x₀ = 0} ∪ {x₀ = 1}` for every `s`
(here: positive mass for `s ∈ [0, 1/2]`). Hence the condition `κ(s)(D) = 0` of
`weakConv_kendall_edf_pi_gaussian_of_atoms` fails for this law. -/
theorem twoLineKernel_coordAtomSet_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    twoLineKernel s (coordAtomSet twoLineLaw) ≠ 0 := by
  have hmem : twoLineLow s ∈ coordAtomSet twoLineLaw := by
    refine ⟨0, ?_⟩
    have hm : MeasurableSet {y : Fin 2 → ℝ | y 0 = twoLineLow s 0} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    rw [twoLineLaw_apply hm]
    have : twoLineLow ⁻¹' {y | y 0 = twoLineLow s 0} ∩ Icc 0 (1 / 2) = Icc 0 (1 / 2) := by
      ext v; simp
    rw [this, Real.volume_Icc]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) le_self_add
  have hw : twoLineWeight s = 2 / 3 := by rw [twoLineWeight, indicator_of_mem hs]
  refine (lt_of_lt_of_le ?_ (le_add_right le_rfl :
    (ENNReal.ofReal (twoLineWeight s) • Measure.dirac (twoLineLow s)) (coordAtomSet twoLineLaw) ≤
      _)).ne'
  rw [Measure.smul_apply, Measure.dirac_apply_of_mem hmem, smul_eq_mul, mul_one, hw]
  exact ENNReal.ofReal_pos.2 (by norm_num)

/-- **The influence function on the line `{x₀ = 1}`**: for `θ ∈ [1/8, 3/8]` and `u ∈ [0, 1]`,
`f_θ(1, u) = 1/2 · 1{u ≤ θ}`. -/
theorem kendallInfluence_twoLineHigh {θ : ℝ} (hθ : θ ∈ Icc (1 / 8 : ℝ) (3 / 8)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    kendallInfluence twoLineLaw twoLineDensity twoLineKernel θ (twoLineHigh u) =
      if u ≤ θ then 1 / 2 else 0 := by
  have hθ1 : θ ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hθ2 : θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hd : twoLineDensity θ = 3 / 2 := by
    rw [twoLineDensity, indicator_of_mem hθ1, indicator_of_mem hθ2]; norm_num
  have hw : twoLineWeight θ = 2 / 3 := by rw [twoLineWeight, indicator_of_mem hθ1]
  have hlow : twoLineLow θ ∉ Ici (twoLineHigh u) := by
    simp [twoLine_le_iff]
  have hhigh : twoLineHigh θ ∈ Ici (twoLineHigh u) ↔ u ≤ θ := by
    simp [twoLine_le_iff]
  rw [kendallInfluence, twoLineLaw_real_Iic_high hu, hd, measureReal_def,
    twoLineKernel_apply_measurableSet θ measurableSet_Ici, hw, indicator_of_notMem hlow, mul_zero,
    zero_add]
  by_cases h : u ≤ θ
  · rw [indicator_of_mem (show u ∈ Iic θ from h), indicator_of_mem (hhigh.2 h)]
    simp only [Pi.one_apply, mul_one, h, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · rw [indicator_of_notMem (show u ∉ Iic θ from h), indicator_of_notMem (fun h' => h (hhigh.1 h'))]
    simp [h]

/-- A set containing the points `(1, u)`, `u ∈ (c, d]`, `0 ≤ c < d ≤ 1`, has positive
`twoLineLaw`-probability. -/
theorem twoLineLaw_pos_of_mapsTo {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) {c d : ℝ}
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) (h : ∀ u ∈ Ioc c d, twoLineHigh u ∈ S) :
    0 < twoLineLaw S := by
  rw [twoLineLaw_apply hS]
  refine lt_of_lt_of_le ?_ le_add_self
  refine ENNReal.mul_pos (by norm_num) (ne_of_gt (lt_of_lt_of_le ?_ (measure_mono
    (s := Ioc c d) fun u hu => ⟨h u hu, hc.trans hu.1.le, hu.2.trans hd⟩)))
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_pos.2 (by linarith)

/-- **Non-vacuity of Corollary 3.13.20 with the conditional laws on the hyperplanes of atoms**
(`weakConv_kendall_edf_pi_gaussian_of_refined`): for `X = (B, Z)` on `ℝ²` with `B`
Bernoulli`(1/2)` and `Z` uniform on `[0, 1]` independent (`twoLineLaw`), `F(0, z) = z/2` and
`F(1, z) = z`, so `F(X)` has density `3/2` on `[0, 1/2]` and `1/2` on `(1/2, 1]`, and the
conditional law of `X` given `F(X) = s ∈ [0, 1/2]` is `(2/3) δ_{(0, 2s)} + (1/3) δ_{(1, s)}`.
Kendall's process converges in `ℓ^∞[1/8, 3/8]` to a tight law `ν` under which the coordinate
process is centred Gaussian with covariance `cov_P(f_s, f_t)`; the limit is not degenerate
(`cov_P(f_s, f_t) ≠ 0` for some `s, t`); and `κ(s)` charges the hyperplanes of atoms for every
`s ∈ [1/8, 3/8]`, so `weakConv_kendall_edf_pi_gaussian_of_atoms` does not apply. (On the support,
`f_θ(0, z) = −1{z ≤ θ}/2` and `f_θ(1, z) = 1{z ≤ θ}/2`, so `cov_P(f_s, f_t) = min(s, t)/4`; only
the values on `{x₀ = 1}` are derived here.) -/
theorem weakConv_kendall_edf_twoLine_gaussian :
    ∃ ν : Measure (LInf (Icc (1 / 8 : ℝ) (3 / 8))), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (1 / 8 : ℝ) (3 / 8))), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (Icc (1 / 8 : ℝ) (3 / 8))) => z θ)
        (fun s t => cov[kendallInfluence twoLineLaw twoLineDensity twoLineKernel s,
          kendallInfluence twoLineLaw twoLineDensity twoLineKernel t; twoLineLaw]) ν ∧
      WeakConv (fun _ : ℕ => canonLaw twoLineLaw) (fun n ω => kendallProcess twoLineLaw
        (fun z => twoLineLaw.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω))
        (Icc (1 / 8 : ℝ) (3 / 8)) (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∃ s t : Icc (1 / 8 : ℝ) (3 / 8),
        cov[kendallInfluence twoLineLaw twoLineDensity twoLineKernel s,
          kendallInfluence twoLineLaw twoLineDensity twoLineKernel t; twoLineLaw] ≠ 0) ∧
      ∀ s ∈ Icc (1 / 8 : ℝ) (3 / 8), twoLineKernel s (coordAtomSet twoLineLaw) ≠ 0 := by
  have hk0 : ∀ s, 0 ≤ twoLineDensity s := twoLineDensity_nonneg
  obtain ⟨ν, hν, hνt, hGP, -, -, -, -, hK⟩ := weakConv_kendall_edf_pi_gaussian_of_refined
    twoLineLaw (a := 1 / 8) (b := 3 / 8) measurable_twoLineDensity hk0
    (fun s hs => continuousAt_twoLineDensity ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    twoLineKernel twoLineLaw_map_eq_compProd
    (fun s hs => isWeaklyContinuousAt_twoLineKernel_refined
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  refine ⟨ν, hν, hνt, hGP, hK, ⟨⟨1 / 8, le_rfl, by norm_num⟩, ⟨1 / 8, le_rfl, by norm_num⟩, ?_⟩,
    fun s hs => twoLineKernel_coordAtomSet_ne_zero ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  set f := kendallInfluence twoLineLaw twoLineDensity twoLineKernel (1 / 8) with hf
  have hfm : Measurable f := measurable_kendallInfluence _ _ _ _
  have hθ : (1 / 8 : ℝ) ∈ Icc (1 / 8 : ℝ) (3 / 8) := ⟨le_rfl, by norm_num⟩
  rw [covariance_self hfm.aemeasurable]
  have h2 : MemLp f 2 twoLineLaw := memLp_kendallInfluence _ _ _ _
  have hS1 : MeasurableSet {z | f z = 1 / 2} := measurableSet_eq_fun hfm measurable_const
  have hS0 : MeasurableSet {z | f z = 0} := measurableSet_eq_fun hfm measurable_const
  have h1 : 0 < twoLineLaw {z | f z = 1 / 2} := by
    refine twoLineLaw_pos_of_mapsTo hS1 le_rfl (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
      fun u hu => ?_
    show f (twoLineHigh u) = 1 / 2
    rw [hf, kendallInfluence_twoLineHigh hθ ⟨hu.1.le, by linarith [hu.2]⟩]
    simp only [hu.2, ↓reduceIte]
  have h0 : 0 < twoLineLaw {z | f z = 0} := by
    refine twoLineLaw_pos_of_mapsTo hS0 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1) le_rfl fun u hu => ?_
    show f (twoLineHigh u) = 0
    rw [hf, kendallInfluence_twoLineHigh hθ ⟨by linarith [hu.1], hu.2⟩]
    simp only [not_le.2 hu.1, ↓reduceIte]
  intro hv
  have hev : evariance f twoLineLaw = 0 := by
    rw [← h2.ofReal_variance_eq, hv, ENNReal.ofReal_zero]
  have hnull : twoLineLaw {z | ¬ f z = twoLineLaw[f]} = 0 :=
    ae_iff.1 ((evariance_eq_zero_iff hfm.aemeasurable).1 hev)
  by_cases hc : twoLineLaw[f] = 1 / 2
  · refine h0.ne' (measure_mono_null (fun z hz => ?_) hnull)
    simp only [mem_ofPred_eq] at hz ⊢
    rw [hz, hc]
    norm_num
  · refine h1.ne' (measure_mono_null (fun z hz => ?_) hnull)
    simp only [mem_ofPred_eq] at hz ⊢
    rw [hz]
    exact fun h' => hc h'.symm

end TwoLine

end EmpiricalProcess
