/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Weak.TightnessSemimetric

/-!
# Donsker classes: the sufficiency half of the characterization

van der Vaart and Wellner (2023): the characterization of Donsker classes on p. 139 (through
Theorems 1.5.4 and 1.5.7, pp. 34–36), Problems 2.1.2–2.1.3 (p. 142) and Corollary 2.3.12
(p. 178).

A class `𝓕` of measurable functions in `L₂(P)` with `sup_f |f(x) − Pf| < ∞` for every `x` whose
empirical process `𝔾ₙ` is asymptotically equicontinuous in probability for some `d` with the
relaxed triangle inequality `d(f, h) ≤ C (d(f, g) + d(h, g))` (`C > 0`) for which `𝓕` is
totally bounded is `P`-Donsker (`IsDonsker`, p. 130). The proof is the book's: Theorem
1.5.7 (sufficiency) gives asymptotic tightness of `𝔾ₙ` in `ℓ^∞(𝓕)`, the multivariate central
limit theorem gives the marginals, and Theorem 1.5.4 gives weak convergence to a tight limit.
With the necessity half in `Donsker.Characterization` this gives the equivalences.

## Main results

* `exists_weakConv_empProcLInfOf_of_net`, `isDonsker_of_net_equicontinuous`: the sufficiency
  half for an arbitrary `d` with the relaxed triangle inequality
  `d(f, h) ≤ C (d(f, g) + d(h, g))` on `𝓕` (Theorems 1.5.4 and 1.5.7; Problem 2.1.3,
  sufficiency).
* `isDonsker_of_variance_net_and_equicontinuous`: **the characterization on p. 139, sufficiency,
  in the variance semimetric `ρ_P`**.
* `isDonsker_iff_variance_net_and_equicontinuous`: **the characterization on p. 139** and
  **Corollary 2.3.12, (i) ⇔ (ii)** (p. 178).
* `IsDonskerL2.isDonsker_of_pointwiseCenteredBounded`: **Problem 2.1.2, sufficiency**, without an
  envelope; `isDonsker_iff_isDonskerL2_and_pointwiseCenteredBounded`: **Problem 2.1.2** under
  bounded means only.
* `isDonsker_iff_equicontinuous_of_net`: **Problem 2.1.3** (p. 142).
* `variance_equicontinuous_of_mean`, `isDonsker_of_variance_net_and_mean`: **Corollary 2.3.12,
  (iii) ⇒ (ii) ⇒ (i)** (Markov's inequality for outer expectations).
* `isDonsker_singleton_of_variance_net`, `isDonsker_of_l2BracketingIntegral`: non-vacuity
  (through the variance form, resp. through Problem 2.1.2 for bracketing classes);
  `isDonsker_of_isEmpty`: the empty class.

## Deviations

* The variance semimetric appears through its square, as in `Donsker.Characterization`:
  `Var_P(f − g) < ε` stands for `ρ_P(f, g) < √ε`. Total boundedness is the existence of finite
  nets inside `𝓕` at every radius.
* Members are assumed measurable and in `L₂(P)` (the book obtains `Pf² < ∞` for Donsker classes
  from the marginal central limit theorem, which is not formalized; measurability is used for
  the central limit theorem of the marginals). The book's
  definition of a Donsker class (p. 130) includes the pointwise finiteness
  `sup_f |f(x) − Pf| < ∞`; it is not implied by total boundedness and equicontinuity (the class
  `{k 1_{x₀} : k ∈ ℕ}` with `P{x₀} = 0`, module docstring of `Donsker.Predicates`), so it is a
  hypothesis of every sufficiency statement and a conjunct of every equivalence.
* Problem 2.1.3: the book's `ρ` is a semimetric uniformly stronger than `ρ_P`. Sufficiency uses
  only the relaxed triangle inequality and total boundedness (no comparison with `ρ_P`);
  necessity uses only the comparison (no triangle inequality or total boundedness).
* Problem 2.1.2: the hypothesis `sup_f |Pf| < ∞` is used only for necessity.
* Corollary 2.3.12 (iii): the book's "`E*‖𝔾ₙ‖_{𝓕_{δₙ}} → 0` for every `δₙ ↓ 0`" is written in
  the `ε`-`δ` form: for every `ε > 0` some `δ > 0` has
  `E*‖𝔾ₙ‖_{𝓕_δ} ≤ ε` eventually, with `E*` the outer integral (`outerLIntegral`). (The two forms
  agree because the modulus is monotone in `δ`; that equivalence is not stated here.)

Corollary 2.3.12, (i) ⇒ (iii) (asymptotic equicontinuity in mean), and the three-way
equivalence are in `Donsker.CharacterizationMean`, under pointwise measurability and an
integrable envelope.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

/-! ### A relaxed triangle inequality for the variance -/

section Variance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- `Var(A − B) ≤ 2 (Var A + Var B)` for `A, B ∈ L₂(μ)` (parallelogram law). -/
theorem variance_sub_le_two_mul_add {A B : Ω → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    Var[A - B; μ] ≤ 2 * (Var[A; μ] + Var[B; μ]) := by
  have h1 := variance_sub hA hB
  have h2 := variance_add hA hB
  have h3 : 0 ≤ Var[A + B; μ] := variance_nonneg _ _
  linarith

/-- The relaxed triangle inequality for the squared variance semimetric:
`Var(f − h) ≤ 2 (Var(f − g) + Var(h − g))`. -/
theorem variance_sub_le_two_mul_variance_sub_add {f g h : Ω → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    Var[f - h; μ] ≤ 2 * (Var[f - g; μ] + Var[h - g; μ]) := by
  have := variance_sub_le_two_mul_add (hf.sub hg) (hh.sub hg)
  rwa [sub_sub_sub_cancel_right] at this

end Variance

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### Marginals on the canonical space -/

section Marginals

theorem integral_eq_integral_canonSample {f : 𝒳 → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂P = ∫ ω, f (canonSample 0 ω) ∂canonLaw P := by
  rw [← integral_map (measurable_canonSample 0).aemeasurable hf.aestronglyMeasurable,
    map_canonSample]

theorem memLp_comp_canonSample {f : 𝒳 → ℝ} (hf : Measurable f) (h2 : MemLp f 2 P) :
    MemLp (f ∘ canonSample 0) 2 (canonLaw P) :=
  (memLp_map_measure_iff hf.aestronglyMeasurable (measurable_canonSample 0).aemeasurable).1
    (by rw [map_canonSample]; exact h2)

/-- **The marginals of `𝔾ₙ` converge** (the second hypothesis of Theorem 1.5.4, p. 34) for the
empirical process `empProcLInfOf` under pointwise finiteness only: for measurable members in
`L₂(P)`, `(𝔾ₙ f₁, …, 𝔾ₙ f_k)` converges weakly to the centered normal law with the covariance
matrix of the `fⱼ` (the multivariate central limit theorem). -/
theorem weakConv_coordVec_empProcLInfOf {𝓕 : Set (𝒳 → ℝ)} (hB : IsPointwiseCenteredBounded P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {k : ℕ} (φ : Fin k → 𝓕) :
    WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => coordVec φ (empProcLInfOf P hB (fun i : Fin n => canonSample i ω))) atTop
      (multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : 𝒳 → ℝ))) := by
  have heq : (fun n ω => coordVec φ (empProcLInfOf P hB (fun i : Fin n => canonSample i ω))) =
      empiricalVec (canonLaw P) canonSample fun j => (φ j : 𝒳 → ℝ) := by
    funext n ω
    simp only [coordVec, empProcLInfOf_apply, empiricalVec, empProc]
    congr 1
    funext j
    rw [integral_eq_integral_canonSample (hFm _ (φ j).2), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun i => (φ j : 𝒳 → ℝ) (canonSample i ω))]
    rfl
  rw [heq]
  have h := tendstoInDistribution_empiricalVec (μ := canonLaw P) (X := canonSample)
    (fun j => hFm _ (φ j).2)
    (fun j => memLp_comp_canonSample (hFm _ (φ j).2) (hf2 _ (φ j).2))
    (iIndepFun_canonSample P) (identDistrib_canonSample P)
  have hm : ∀ n, Measurable
      (empiricalVec (canonLaw P) canonSample (fun j => (φ j : 𝒳 → ℝ)) n) := fun n =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      (((Finset.measurable_sum _ fun i _ =>
        (hFm _ (φ j).2).comp (measurable_canonSample i))).sub_const _).const_mul _)
  have hw := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => canonLaw P) hm
    measurable_id).2 h
  rwa [Measure.map_id] at hw

end Marginals

/-! ### Sufficiency for an arbitrary semimetric -/

section Sufficiency

/-- **Weak convergence of `𝔾ₙ` from total boundedness and asymptotic equicontinuity**
(Theorems 1.5.4 and 1.5.7, pp. 34–36, applied as on p. 139), for an arbitrary
`d : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ` with the relaxed triangle inequality
`d(f, h) ≤ C (d(f, g) + d(h, g))` on `𝓕` (`C > 0`). For a nonempty class of measurable
functions in `L₂(P)` with `sup_f |f(x) − Pf| < ∞` for every `x`, finite `d`-nets inside `𝓕` at
every radius, and asymptotic `d`-equicontinuity of `𝔾ₙ` in outer probability, `𝔾ₙ` converges
weakly in `ℓ^∞(𝓕)` to a tight Borel probability measure whose marginals are centered normal
with covariance `cov(f(X₀), g(X₀))`. No envelope is assumed. -/
theorem exists_weakConv_empProcLInfOf_of_net {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (d : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ) {C : ℝ} (hC : 0 < C)
    (htri : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∀ h ∈ 𝓕, d f h ≤ C * (d f g + d h g))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, d f g < ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, d f g < δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν =
          ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : 𝒳 → ℝ))) := by
  classical
  refine exists_weakConv_of_asymptoticallyTight (Ω := fun _ : ℕ => ℕ → 𝒳)
    (μ := fun _ => canonLaw P) (T := 𝓕)
    (X := fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω))
    (fun k φ => multivariateGaussian 0
      (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : 𝒳 → ℝ))) ?_
    fun k φ => weakConv_coordVec_empProcLInfOf hB hFm hf2 φ
  refine asymptoticallyTight_of_net_equicontinuous (fun s t : 𝓕 => d s t) hC
    (fun s t u => htri _ s.2 _ t.2 _ u.2) (fun ε hε => ?_) (fun t => ?_)
    (fun ε η hε hη => ?_)
  · obtain ⟨S, hS𝓕, hS⟩ := hnet ε hε
    refine ⟨S.subtype (· ∈ 𝓕), fun t => ?_⟩
    obtain ⟨g, hgS, hg⟩ := hS t t.2
    exact ⟨⟨g, hS𝓕 hgS⟩, Finset.mem_subtype.2 hgS, hg⟩
  · have := asymptoticallyTight_empProc (μ := canonLaw P) (X := canonSample)
      measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
      (hFm t t.2) (memLp_comp_canonSample (hFm t t.2) (hf2 t t.2))
    rw [map_canonSample] at this
    exact this
  · obtain ⟨δ, hδ, hev⟩ := haec ε hε (ENNReal.ofReal (η / 2))
      (ENNReal.ofReal_pos.2 (half_pos hη))
    refine ⟨δ, hδ, lt_of_le_of_lt (limsup_le_of_le (h := hev.mono fun n hn =>
      (measure_mono fun ω hω => ?_).trans hn)) ((ENNReal.ofReal_lt_ofReal_iff hη).2
        (half_lt_self hη))⟩
    obtain ⟨s, t, hst, hgt⟩ := hω
    refine ⟨s, s.2, t, t.2, hst, ?_⟩
    rw [empProc_sub ((hf2 s s.2).integrable one_le_two) ((hf2 t t.2).integrable one_le_two)]
    simpa using hgt

/-- `ℓ^∞(∅)` has one point. -/
instance subsingleton_linf_of_isEmpty {T : Type*} [IsEmpty T] : Subsingleton (LInf T) :=
  ⟨fun _ _ => lp.ext (funext fun t => isEmptyElim t)⟩

/-- **The empty class is `P`-Donsker** (the limit is the point mass at the only element of
`ℓ^∞(∅)`). -/
theorem isDonsker_of_isEmpty {𝓕 : Set (𝒳 → ℝ)} [IsEmpty 𝓕] : IsDonsker P 𝓕 := by
  have hB : IsPointwiseCenteredBounded P 𝓕 := fun x => by
    rw [range_eq_empty]
    exact bddAbove_empty
  refine ⟨hB, Measure.dirac 0, inferInstance, fun ε _ => ⟨{0}, isCompact_singleton, ?_⟩,
    fun f => ?_⟩
  · rw [Measure.dirac_apply_of_mem (mem_singleton 0)]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · have hf : ∀ z : LInf 𝓕, f z = f 0 := fun z => congrArg f (Subsingleton.elim z 0)
    have hint : ∫ z, f z ∂(Measure.dirac (0 : LInf 𝓕)) = f 0 := by
      rw [integral_congr_ae (g := fun _ => f 0) (Eventually.of_forall hf)]
      simp
    rw [hint]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [show (fun ω => f (empProcLInfOf P hB fun i : Fin n => canonSample i ω)) =
      fun _ => f 0 from funext fun ω => hf _, outerExp_const]

/-- **Sufficiency of total boundedness and asymptotic equicontinuity for an arbitrary
semimetric** (Theorems 1.5.4 and 1.5.7, pp. 34–36; Problem 2.1.3, p. 142, sufficiency): a class
`𝓕` of measurable functions in `L₂(P)` with `sup_f |f(x) − Pf| < ∞` for every `x` is
`P`-Donsker if, for some `d` with the relaxed triangle inequality
`d(f, h) ≤ C (d(f, g) + d(h, g))` on `𝓕` (`C > 0`; a semimetric has `C = 1`), `𝓕` has finite
`d`-nets inside `𝓕` at every radius and `𝔾ₙ` is asymptotically `d`-equicontinuous in outer
probability. The book's Problem 2.1.3 assumes moreover that `d` is a semimetric uniformly
stronger than `ρ_P`; that is not needed for this direction. -/
theorem isDonsker_of_net_equicontinuous {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (d : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ) {C : ℝ} (hC : 0 < C)
    (htri : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∀ h ∈ 𝓕, d f h ≤ C * (d f g + d h g))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, d f g < ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, d f g < δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η) :
    IsDonsker P 𝓕 := by
  rcases isEmpty_or_nonempty 𝓕 with h | h
  · exact isDonsker_of_isEmpty
  · obtain ⟨ν, hν, htight, hw, -⟩ :=
      exists_weakConv_empProcLInfOf_of_net hB hFm hf2 d hC htri hnet haec
    exact ⟨hB, ν, hν, htight, hw⟩

end Sufficiency

/-! ### The variance semimetric: the characterization on p. 139 -/

section VarianceForm

/-- **The characterization on p. 139, sufficiency, in the variance semimetric `ρ_P`** (Theorems
1.5.4 and 1.5.7): a class of measurable functions in `L₂(P)` with
`sup_f |f(x) − Pf| < ∞` for every `x` that is totally bounded for `ρ_P` and whose empirical
process is asymptotically `ρ_P`-equicontinuous in outer probability is `P`-Donsker. The
semimetric appears through its square `Var_P(f − g) = ρ_P(f, g)²`. -/
theorem isDonsker_of_variance_net_and_equicontinuous {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η) :
    IsDonsker P 𝓕 :=
  isDonsker_of_net_equicontinuous hB hFm hf2 (fun f g => Var[f - g; P]) two_pos
    (fun _ hf _ hg _ hh => variance_sub_le_two_mul_variance_sub_add (hf2 _ hf) (hf2 _ hg)
      (hf2 _ hh)) hnet haec

/-- **The characterization of Donsker classes on p. 139, in the variance semimetric `ρ_P`**, and
**Corollary 2.3.12, (i) ⇔ (ii)** (p. 178): a class `𝓕` of measurable functions in `L₂(P)` is
`P`-Donsker (`IsDonsker`, p. 130) if and only if `sup_f |f(x) − Pf| < ∞` for every `x` (part
of the book's definition of a Donsker class), `𝓕` is totally bounded for `ρ_P` and `𝔾ₙ` is
asymptotically `ρ_P`-equicontinuous in outer probability (2.1.8). The semimetric appears
through its square. No condition on the means and no envelope is needed. -/
theorem isDonsker_iff_variance_net_and_equicontinuous {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) :
    IsDonsker P 𝓕 ↔ IsPointwiseCenteredBounded P 𝓕 ∧
      (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε) ∧
      ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
          x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η :=
  ⟨fun h => ⟨h.1, h.variance_net_and_equicontinuous hFm hf2⟩,
    fun ⟨hB, hnet, haec⟩ => isDonsker_of_variance_net_and_equicontinuous hB hFm hf2 hnet haec⟩

end VarianceForm

/-! ### Problem 2.1.2: the `L₂(P)` semimetric -/

section L2Form

/-- **Problem 2.1.2, sufficiency** (p. 142), without an envelope: a class of measurable
functions satisfying the `L₂(P)` form `IsDonskerL2` (members in `L₂(P)`, total boundedness in
`L₂(P)`, asymptotic `L₂(P)`-equicontinuity) with `sup_f |f(x) − Pf| < ∞` for every `x` is
`P`-Donsker. The book's hypothesis `sup_f |Pf| < ∞` is not needed for this direction; the
pointwise finiteness is part of the book's definition of a Donsker class and does not follow
from `IsDonskerL2` (module docstring of `Donsker.Predicates`). Compare
`IsDonskerL2.isDonsker`, which assumes an integrable envelope instead. -/
theorem IsDonskerL2.isDonsker_of_pointwiseCenteredBounded {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hB : IsPointwiseCenteredBounded P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) : IsDonsker P 𝓕 := by
  obtain ⟨hf2, hnet, haec⟩ := hD
  have hne : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) 2 P ≠ ⊤ := fun f hf g hg =>
    ((hf2 f hf).sub (hf2 g hg)).eLpNorm_ne_top
  refine isDonsker_of_net_equicontinuous hB hFm hf2 (fun f g => (eLpNorm (f - g) 2 P).toReal)
    one_pos (fun f hf g hg h hh => ?_) (fun ε hε => ?_) (fun x hx η hη => ?_)
  · rw [one_mul, ← ENNReal.toReal_add (hne f hf g hg) (hne h hh g hg)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne f hf g hg, hne h hh g hg⟩) ?_
    rw [← sub_sub_sub_cancel_right f h g]
    exact eLpNorm_sub_le one_le_two
  · obtain ⟨S, hS𝓕, hS⟩ := hnet ε hε
    refine ⟨S, hS𝓕, fun f hf => ?_⟩
    obtain ⟨g, hgS, hg⟩ := hS f hf
    exact ⟨g, hgS, ENNReal.toReal_lt_of_lt_ofReal hg⟩
  · obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
    rintro ω ⟨f, hf, g, hg, hfg, hgt⟩
    exact ⟨f, hf, g, hg, (ENNReal.lt_ofReal_iff_toReal_lt (hne f hf g hg)).2 hfg, hgt⟩

/-- **Problem 2.1.2** (p. 142), both directions, under the book's hypothesis
`sup_f |Pf| ≤ M < ∞` only (no envelope, no nonemptiness): a class `𝓕` of measurable functions
in `L₂(P)` (membership in `L₂(P)` is the library's hypothesis, used by the necessity half) is
`P`-Donsker if and only if it satisfies the `L₂(P)` form `IsDonskerL2` (total boundedness in
`L₂(P)` and asymptotic `L₂(P)`-equicontinuity) and `sup_f |f(x) − Pf| < ∞` for every `x` (part
of the book's definition of a Donsker class). -/
theorem isDonsker_iff_isDonskerL2_and_pointwiseCenteredBounded {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    IsDonsker P 𝓕 ↔ IsDonskerL2 P 𝓕 ∧ IsPointwiseCenteredBounded P 𝓕 :=
  ⟨fun h => ⟨h.isDonskerL2 hFm hf2 hM, h.1⟩,
    fun ⟨h, hB⟩ => h.isDonsker_of_pointwiseCenteredBounded hB hFm⟩

end L2Form

/-! ### Problem 2.1.3: semimetrics uniformly stronger than `ρ_P` -/

section Stronger

/-- **Problem 2.1.3** (p. 142): let `d` satisfy the relaxed triangle inequality
`d(f, h) ≤ C (d(f, g) + d(h, g))` on `𝓕` (`C > 0`; a semimetric has `C = 1`), let `𝓕` be
totally bounded for `d` (finite nets inside `𝓕`), and let `d` be uniformly stronger than `ρ_P`
(`d(f, g) < τ(ε)` forces `Var_P(f − g) < ε`). Then a class `𝓕` of measurable functions in
`L₂(P)` is `P`-Donsker if and only if `sup_f |f(x) − Pf| < ∞` for every `x` (part of the book's
definition of a Donsker class) and `𝔾ₙ` is asymptotically `d`-equicontinuous in outer
probability. Sufficiency is `isDonsker_of_net_equicontinuous` (it does not use the comparison
with `ρ_P`); necessity is `IsDonsker.equicontinuous_of_variance_lt` (it uses neither the
triangle inequality nor the nets). -/
theorem isDonsker_iff_equicontinuous_of_net {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (d : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ) {C : ℝ} (hC : 0 < C)
    (htri : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∀ h ∈ 𝓕, d f h ≤ C * (d f g + d h g))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, d f g < ε)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, d f g < τ → Var[f - g; P] < ε) :
    IsDonsker P 𝓕 ↔ IsPointwiseCenteredBounded P 𝓕 ∧
      ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, d f g < δ ∧
          x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η :=
  ⟨fun h => ⟨h.1, h.equicontinuous_of_variance_lt hFm hf2 d hd⟩,
    fun ⟨hB, haec⟩ => isDonsker_of_net_equicontinuous hB hFm hf2 d hC htri hnet haec⟩

end Stronger

/-! ### Corollary 2.3.12: equicontinuity in mean -/

section Mean

/-- The modulus `sup_{f, g ∈ 𝓕, Var_P(f − g) < δ} |𝔾ₙ(f − g)|` at the sample `y`, with values in
`[0, ∞]` (the supremum `‖𝔾ₙ‖_{𝓕_δ}` of (2.3.8), p. 177, for `ρ_P(f, g) < √δ`). -/
noncomputable def varianceModulus (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) (δ : ℝ) {n : ℕ}
    (y : Fin n → 𝒳) : ℝ≥0∞ :=
  ⨆ f ∈ 𝓕, ⨆ g ∈ 𝓕, ⨆ (_ : Var[f - g; P] < δ), ENNReal.ofReal |empProc P (f - g) y|

/-- **Corollary 2.3.12, (iii) ⇒ (ii)** (p. 178), Markov's inequality: asymptotic
`ρ_P`-equicontinuity in mean (2.3.8) gives asymptotic `ρ_P`-equicontinuity in outer
probability (2.1.8). -/
theorem variance_equicontinuous_of_mean {𝓕 : Set (𝒳 → ℝ)}
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      outerLIntegral (canonLaw P)
        (fun ω => varianceModulus P 𝓕 δ (fun i : Fin n => canonSample i ω)) ≤
          ENNReal.ofReal ε) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η := by
  intro x hx η hη
  have hη1 : min η 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set a : ℝ := (min η 1).toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos (lt_min hη one_pos).ne' hη1
  have hale : ENNReal.ofReal a ≤ η := by
    rw [ha, ENNReal.ofReal_toReal hη1]; exact min_le_left _ _
  obtain ⟨δ, hδ, hev⟩ := hmean (x * a) (mul_pos hx ha0)
  refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
  have hx0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
  calc canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|}
      ≤ canonLaw P {ω | ENNReal.ofReal x <
          varianceModulus P 𝓕 δ (fun i : Fin n => canonSample i ω)} := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨f, hf, g, hg, hfg, hgt⟩ := hω
        refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hgt)).2 hgt) ?_
        exact le_iSup₂_of_le f hf (le_iSup₂_of_le g hg (le_iSup_of_le hfg le_rfl))
    _ ≤ outerLIntegral (canonLaw P)
          (fun ω => varianceModulus P 𝓕 δ (fun i : Fin n => canonSample i ω)) /
            ENNReal.ofReal x :=
        measure_lt_le_outerLIntegral_div _ _ hx0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (x * a) / ENNReal.ofReal x := by gcongr
    _ = ENNReal.ofReal a := by
        rw [ENNReal.ofReal_mul hx.le, mul_comm, ENNReal.mul_div_cancel_right hx0
          ENNReal.ofReal_ne_top]
    _ ≤ η := hale

/-- **Corollary 2.3.12, (iii) ⇒ (i)** (p. 178): a class of measurable functions in `L₂(P)` with
`sup_f |f(x) − Pf| < ∞` for every `x` that is totally bounded for `ρ_P` and asymptotically
`ρ_P`-equicontinuous in mean (2.3.8) is `P`-Donsker. -/
theorem isDonsker_of_variance_net_and_mean {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε)
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      outerLIntegral (canonLaw P)
        (fun ω => varianceModulus P 𝓕 δ (fun i : Fin n => canonSample i ω)) ≤
          ENNReal.ofReal ε) :
    IsDonsker P 𝓕 :=
  isDonsker_of_variance_net_and_equicontinuous hB hFm hf2 hnet
    (variance_equicontinuous_of_mean hmean)

end Mean

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of the variance-form sufficiency theorem**: a single measurable function in
`L₂(P)` forms a `P`-Donsker class, obtained here from
`isDonsker_of_variance_net_and_equicontinuous` (the net is the class itself and the event in the
equicontinuity condition is empty, since `Var_P(f − f) = 0` and `𝔾ₙ(f − f) = 0`). This is a
second route to the existing `isDonsker_singleton`, kept as a test of the hypotheses. -/
theorem isDonsker_singleton_of_variance_net {f : 𝒳 → ℝ} (hfm : Measurable f)
    (hf2 : MemLp f 2 P) : IsDonsker P {f} := by
  classical
  refine isDonsker_of_variance_net_and_equicontinuous ?_ (fun g hg => hg ▸ hfm)
    (fun g hg => hg ▸ hf2) (fun ε hε => ⟨{f}, by simp, fun g hg => ⟨f, by simp, ?_⟩⟩)
    (fun x hx η hη => ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩)
  · intro x
    refine ⟨|f x - ∫ z, f z ∂P|, ?_⟩
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    obtain rfl := mem_singleton_iff.1 hg
    exact le_rfl
  · rw [mem_singleton_iff.1 hg, sub_self]
    simpa [variance_zero] using hε
  · refine le_of_eq_of_le (measure_mono_null (t := ∅) ?_ measure_empty) zero_le
    rintro ω ⟨g, hg, h, hh, -, hgt⟩
    rw [mem_singleton_iff.1 hg, mem_singleton_iff.1 hh, sub_self] at hgt
    simp [empProc] at hgt
    linarith

/-- **Non-vacuity of `IsDonskerL2.isDonsker_of_pointwiseCenteredBounded`** (Problem 2.1.2,
sufficiency) on a non-trivial family: every class of measurable functions with a finite
`L₂(P)` bracketing integral is `P`-Donsker (Theorem 2.5.6, p. 194). The bracketing condition
gives `IsDonskerL2` (`isDonskerL2_of_l2Bracketing`) and a square-integrable envelope, hence the
pointwise finiteness. Unlike `isDonsker_of_l2Bracketing`, the class need not be nonempty. -/
theorem isDonsker_of_l2BracketingIntegral {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) : IsDonsker P 𝓕 := by
  obtain ⟨G, -, -, hG2, hG⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJ
  exact (isDonskerL2_of_l2Bracketing hFm hJ).isDonsker_of_pointwiseCenteredBounded
    (isPointwiseCenteredBounded_of_envelope (hG2.integrable one_le_two) hG) hFm

end Examples

end EmpiricalProcess
