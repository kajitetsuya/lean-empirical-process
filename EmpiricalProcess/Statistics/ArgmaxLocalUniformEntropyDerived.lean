/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxLocalBracketingDerived
import EmpiricalProcess.Statistics.ArgmaxChangingClassesLocalUniformEntropy
import EmpiricalProcess.Symmetrization.DonskerMoments
import EmpiricalProcess.Donsker.GlivenkoCantelliNecessity
import EmpiricalProcess.Donsker.UniformEntropyDonsker

/-!
# Theorem 3.2.10 (uniform entropy form) with the version of `G` and the rate derived

van der Vaart and Wellner (2023), §3.2.2, Theorem 3.2.10 (pp. 400–401), under the uniform
entropy condition (3.2.8) (p. 400). `weakConv_localCrit_argmax_of_normalizedLocalUniformEntropy`
takes two steps of the book as inputs, and this file derives both:

* the existence of a version of `G` with bounded, uniformly continuous paths on compacta
  (statement of Theorem 3.2.10, p. 401);
* the uniform tightness of `rₙ(θ̂ₙ − θ₀)` (first line of the proof, p. 401), from consistency
  through Theorem 3.2.5 (p. 397), with the modulus of continuity bounded by the uniform entropy
  maximal inequality, Theorem 2.14.1 (p. 330).

It is the uniform entropy sibling of `EmpiricalProcess.Statistics.ArgmaxLocalBracketingDerived`
and follows it step by step. The setting is that of `ArgmaxChangingClassesLocalUniformEntropy`:
`X₁, X₂, …` i.i.d. `P`, measurable criterion functions `m_θ` (`θ ∈ E`, a finite-dimensional real
normed space), a neighbourhood `Θ` of `θ₀`, envelopes `M_δ` of
`𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}` for `0 < δ < δ₀`, `‖M_δ‖_{P,2} ≤ φ(δ)` with `φ(δ)/δ^α`
nonincreasing, and `rₙ → ∞` with `rₙ²φ(1/rₙ) = √n` eventually.

## Main results

* `exists_continuous_version_of_normalizedLocalUniformEntropy`: under (3.2.8), the library's
  measurability conditions on the localized classes, the first two displays of Theorem 3.2.10,
  (3.2.11) and the rate equation, a zero-mean Gaussian process `G` has a version with continuous
  paths on `E`, hence bounded and uniformly continuous on compacta. The localized criterion
  processes converge in every `ℓ^∞(K)` to tight limits with uniformly continuous paths
  (Theorem 2.11.24, p. 312, through `ChangingClassUniformEntropy.exists_weakConv`). Their
  marginals are those of `G − G(0)`, so `G − G(0)` is almost surely locally uniformly continuous
  on a countable dense set, and its extension by continuity is the version.
* `boundedOuterProb_rate_of_normalizedLocalUniformEntropy`: Theorem 3.2.5 in this setting. A
  consistent near-maximizer satisfies `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)` when `α < 2`, the classes `𝓜_δ`
  are pointwise measurable, and `P(m_θ − m_θ₀) ≤ −c‖θ − θ₀‖²` near `θ₀`. The modulus of the
  empirical process over `𝓜_δ` is bounded by Theorem 2.14.1 with envelope `M_δ`:
  `E*‖𝔾ₙ‖_{𝓜_δ} ≤ 2(1 + 2KJ)‖M_δ‖_{P,2}`, with `J` the integral in (3.2.8).
* `tight_smul_sub_of_normalizedLocalUniformEntropy`: the uniform tightness of `rₙ(θ̂ₙ − θ₀)`
  under a two-term expansion `Pm_{θ₀+h} = Pm_θ₀ + ½h'Vh + o(‖h‖²)` with negative definite `V`.
* `exists_weakConv_argmax_of_normalizedLocalUniformEntropy`: **Theorem 3.2.10 (uniform entropy
  form)** with the book's conditions on `G` (zero-mean Gaussian, (3.2.11), `G(g) = G(h)` almost
  surely only if `g = h`) and negative definite `V`. There are a version `G'` of `G` with
  continuous paths and a measurable `ĥ` that maximizes `h ↦ G'(h) + ½h'Vh`, almost surely
  uniquely, with `rₙ(θ̂ₙ − θ₀) ⇝ ĥ`. The tightness, the limit process, the drift and the
  maximizer are derived.
* `exists_weakConv_argmax_of_normalizedLocalUniformEntropy_of_isMaxOn`: the same with the book's
  second-order condition: `θ₀` maximizes `θ ↦ Pm_θ` on `Θ`, and `V` is symmetric and
  nonsingular.
* `isPointwiseMeasurable_critDiffClass_of_continuousOn`: the classes `𝓜_δ` are pointwise
  measurable (Example 2.3.4, p. 174) when `θ ↦ m_θ(x)` is continuous on `Θ` (`E` second
  countable).
* `gaussMean_exists_weakConv_argmax_of_normalizedLocalUniformEntropy`: non-vacuity in the
  Gaussian mean model `m_θ(x) = θx − θ²/2` under `N(0, 1)`, with every hypothesis discharged.

## Hypotheses compared with the book

* As in `ArgmaxLocalBracketingDerived`: `θ` ranges over a finite-dimensional real normed space
  (`ProperSpace E`), `Θ` is any neighbourhood of `θ₀`, `θ̂ₙ ∈ Θ` eventually, `P|m_θ| < ∞` for
  `θ ∈ Θ`; twice continuous differentiability is replaced by the two-term expansion `hexp`; the
  main theorem assumes `V h h < 0` for `h ≠ 0`, and the `_of_isMaxOn` corollary derives this from
  a point of maximum and a symmetric nonsingular `V`; near-maximization and consistency are in
  outer probability; the coordinates `ω ↦ G(h)` are measurable; the limit of the localized
  process is `G − G(0)` and the version in the conclusion is `G' = Z + G(0)`; the weak
  convergence is first proved for the estimator replaced by `θ₀` outside `Θ ∩ B(θ₀, δ₀/2)` and
  transferred by consistency; the uniqueness of the maximizer is Proposition A.2.25 (p. 616).
* (3.2.8) is `NormalizedLocalUniformEntropy`, in the library's convention (packing numbers,
  `ψ₂⁻¹(m) = √log(1 + m)`, the supremum over empirical measures, the integral over `(0, 1]`); see
  `ArgmaxChangingClassesLocalUniformEntropy` for its comparison with the book's form. The
  maximal inequality of the library integrates up to `2`; the bound `J(2) ≤ 2J(1)`
  (`uniformEntropyIntegral_mul_le`) brings it back to `(0, 1]`.
* Measurability. The book's (3.2.8) "includes the condition that the classes `𝓜_δ` satisfy the
  conditions of Theorem 2.14.1" (`P`-measurability). Here three conditions take its place:
  `hpm`, pointwise measurability of `𝓜_δ` for `0 < δ < δ₀` (Example 2.3.4), used in the rate
  theorem, where the maximal inequality is proved for countable classes; and `hsep`, `hmeas`,
  pointwise separability of the localized classes on each compact `K` and measurability of their
  symmetrized suprema for all large `n` (the conditions of the library's Theorem 2.11.24), used
  for the limit process. All three hold when `θ ↦ m_θ(x)` is continuous on `Θ` and
  `B(θ₀, δ₀) ⊆ Θ` (`isPointwiseMeasurable_critDiffClass_of_continuousOn`,
  `eventually_separable_localCritClass_of_continuousOn`,
  `eventually_measurable_signedSup_localCritClass_of_continuousOn`). They can fail for indicator
  criteria: for the closed windows `m_θ = 1[θ - 1, θ + 1]` of Example 3.2.13 (p. 403) no
  countable subclass approximates pointwise, so that example goes through the bracketing branch
  (`exists_weakConv_argmax_of_normalizedLocalBracketing`). `hsep` and `hmeas` are
  stated for `Θ`; the proof transfers them to `Θ ∩ B(θ₀, δ₀/2)`, on which the localized classes
  agree with those on `Θ` for all large `n`.
* The constant in the modulus is the library's `rademacherConst`; the constant of Theorem 3.2.5
  is then `2(1 + 2KJ)`, finite by (3.2.8).

## Not formalized

* `P`-measurability in the book's sense as an alternative to `hpm`, `hsep`, `hmeas`; the
  comparison of the library's form of (3.2.8) with the book's.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

section Version

variable {E : Type*} [NormedAddCommGroup E]

/-- Local uniform continuity of `y` on `C`, along the balls of integer radius `j`. -/
private def ludLUC (C : Set E) (y : E → ℝ) : Prop :=
  ∀ j m : ℕ, ∃ k : ℕ, ∀ c c' : C, ‖(c : E)‖ ≤ j → ‖(c' : E)‖ ≤ j →
    dist (c : E) c' < 1 / ((k : ℝ) + 1) → |y c - y c'| ≤ 1 / ((m : ℝ) + 1)

private theorem lud_one_div_le {p N : ℕ} (h : N ≤ p) : 1 / ((p : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
  gcongr

private theorem lud_one_div_le_one (p : ℕ) : 1 / ((p : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

private theorem lud_norm_le {x h : E} {ρ : ℝ} (hx : dist x h < ρ) : ‖x‖ ≤ ‖h‖ + ρ := by
  have := norm_sub_norm_le x h
  rw [← dist_eq_norm] at this
  linarith

/-- Along points `d k h ∈ D` converging to `h`, a path that is locally uniformly continuous on
`D` gives a Cauchy sequence. -/
private theorem lud_cauchySeq {D : Set E} {d : ℕ → E → E} (hdD : ∀ k h, d k h ∈ D)
    (hd : ∀ k h, dist (d k h) h < 1 / ((k : ℝ) + 1)) {y : E → ℝ} (hy : ludLUC D y) (h : E) :
    CauchySeq fun k => y (d k h) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hy (⌈‖h‖⌉₊ + 1) m
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt
    (show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity)
  have hceil : ‖h‖ ≤ (⌈‖h‖⌉₊ : ℝ) := Nat.le_ceil _
  have hnorm : ∀ p, ‖d p h‖ ≤ ((⌈‖h‖⌉₊ + 1 : ℕ) : ℝ) := fun p => by
    have := lud_norm_le (hd p h)
    have := lud_one_div_le_one p
    push_cast
    linarith
  refine ⟨N, fun p hp q hq => ?_⟩
  have h1 := hd p h
  have h2 := hd q h
  have h3 := lud_one_div_le hp
  have h4 := lud_one_div_le hq
  have hdist : dist (d p h) (d q h) < 1 / ((k : ℝ) + 1) := by
    have := dist_triangle_right (d p h) (d q h) h
    have e : 1 / ((k : ℝ) + 1) = 2 * (1 / (2 * ((k : ℝ) + 1))) := by field_simp
    linarith
  have := hk ⟨d p h, hdD p h⟩ ⟨d q h, hdD q h⟩ (hnorm p) (hnorm q) hdist
  rw [Real.dist_eq]
  exact this.trans_lt hm

/-- The extension by limits of a path that is locally uniformly continuous on `D` is continuous. -/
private theorem lud_continuous_limUnder {D : Set E} {d : ℕ → E → E} (hdD : ∀ k h, d k h ∈ D)
    (hd : ∀ k h, dist (d k h) h < 1 / ((k : ℝ) + 1)) {y : E → ℝ} (hy : ludLUC D y) :
    Continuous fun h => limUnder atTop fun k => y (d k h) := by
  have hlim : ∀ h, Tendsto (fun k => y (d k h)) atTop
      (𝓝 (limUnder atTop fun k => y (d k h))) := fun h =>
    (lud_cauchySeq hdD hd hy h).tendsto_limUnder
  refine Metric.continuous_iff.2 fun h ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hy (⌈‖h‖⌉₊ + 2) m
  set ρ : ℝ := 1 / (2 * ((k : ℝ) + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ρ / 2 by positivity)
  have hceil : ‖h‖ ≤ (⌈‖h‖⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨ρ, hρ0, fun h' hh' => ?_⟩
  have hle : |(limUnder atTop fun k => y (d k h')) - limUnder atTop fun k => y (d k h)| ≤
      1 / ((m : ℝ) + 1) := by
    refine le_of_tendsto (((hlim h').sub (hlim h)).abs) ?_
    filter_upwards [eventually_ge_atTop N] with p hp
    have h1 := hd p h'
    have h2 := hd p h
    have h3 := lud_one_div_le hp
    have h4 := lud_one_div_le_one p
    have hn1 : ‖d p h'‖ ≤ ((⌈‖h‖⌉₊ + 2 : ℕ) : ℝ) := by
      have a1 := lud_norm_le h1
      have a2 := lud_norm_le hh'
      push_cast
      linarith
    have hn2 : ‖d p h‖ ≤ ((⌈‖h‖⌉₊ + 2 : ℕ) : ℝ) := by
      have a1 := lud_norm_le h2
      push_cast
      linarith
    have hdist : dist (d p h') (d p h) < 1 / ((k : ℝ) + 1) := by
      have a1 := dist_triangle4 (d p h') h' h (d p h)
      have a2 : dist h (d p h) = dist (d p h) h := dist_comm _ _
      have e : 1 / ((k : ℝ) + 1) = 2 * ρ := by rw [hρ]; field_simp
      linarith
    exact hk ⟨d p h', hdD p h'⟩ ⟨d p h, hdD p h⟩ hn1 hn2 hdist
  rw [Real.dist_eq]
  exact hle.trans_lt hm

/-- The extension by limits agrees with the path at `h` when the path is locally uniformly
continuous on `D ∪ {h}`. -/
private theorem lud_limUnder_eq {D : Set E} {d : ℕ → E → E} (hdD : ∀ k h, d k h ∈ D)
    (hd : ∀ k h, dist (d k h) h < 1 / ((k : ℝ) + 1)) {y : E → ℝ} (hy : ludLUC D y) {h : E}
    (hyh : ludLUC (insert h D) y) : (limUnder atTop fun k => y (d k h)) = y h := by
  refine tendsto_nhds_unique (lud_cauchySeq hdD hd hy h).tendsto_limUnder ?_
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hyh (⌈‖h‖⌉₊ + 1) m
  have hceil : ‖h‖ ≤ (⌈‖h‖⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨k, fun p hp => ?_⟩
  have h1 := hd p h
  have h3 := lud_one_div_le hp
  have h4 := lud_one_div_le_one p
  have hn1 : ‖d p h‖ ≤ ((⌈‖h‖⌉₊ + 1 : ℕ) : ℝ) := by
    have a1 := lud_norm_le h1
    push_cast
    linarith
  have hn2 : ‖h‖ ≤ ((⌈‖h‖⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have := hk ⟨d p h, mem_insert_of_mem _ (hdD p h)⟩ ⟨h, mem_insert _ _⟩ hn1 hn2
    (h1.trans_le h3)
  rw [Real.dist_eq]
  exact this.trans_lt hm

/-- Local uniform continuity on a countable set is a measurable event. -/
private theorem lud_measurableSet_luc {Ω : Type*} [MeasurableSpace Ω] {C : Set E}
    (hC : C.Countable) {Y : E → Ω → ℝ} (hYm : ∀ h, Measurable (Y h)) :
    MeasurableSet {ω | ludLUC C fun h => Y h ω} := by
  have : Countable C := hC.to_subtype
  refine measurableSet_setOfPred.2 (Measurable.forall fun j => Measurable.forall fun m =>
    Measurable.exists fun k => Measurable.forall fun c => Measurable.forall fun c' =>
      Measurable.imp measurable_const (Measurable.imp measurable_const
        (Measurable.imp measurable_const ?_)))
  exact measurableSet_setOfPred.1 (measurableSet_le
    (continuous_abs.measurable.comp ((hYm c).sub (hYm c'))) measurable_const)

/-- A process that is almost surely locally uniformly continuous on a countable dense set `D`,
and on `D ∪ {h}` for every `h`, has a version with continuous paths. -/
private theorem lud_exists_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set E} (hDc : D.Countable) (hDd : Dense D) {Y : E → Ω → ℝ}
    (hYm : ∀ h, Measurable (Y h)) (hD : ∀ᵐ ω ∂P, ludLUC D fun h => Y h ω)
    (hDh : ∀ h, ∀ᵐ ω ∂P, ludLUC (insert h D) fun h' => Y h' ω) :
    ∃ Z : E → Ω → ℝ, (∀ h, Measurable (Z h)) ∧ (∀ ω, Continuous fun h => Z h ω) ∧
      ∀ h, Z h =ᵐ[P] Y h := by
  classical
  have hex : ∀ (k : ℕ) (h : E), ∃ x ∈ D, dist x h < 1 / ((k : ℝ) + 1) := fun k h => by
    obtain ⟨x, hx, hxh⟩ := hDd.exists_dist_lt h (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    exact ⟨x, hx, by rw [dist_comm]; exact hxh⟩
  choose d hdD hd using hex
  set A : Set Ω := {ω | ludLUC D fun h => Y h ω} with hAdef
  have hA : MeasurableSet A := lud_measurableSet_luc hDc hYm
  refine ⟨fun h ω => if ω ∈ A then limUnder atTop (fun k => Y (d k h) ω) else 0,
    fun h => ?_, fun ω => ?_, fun h => ?_⟩
  · refine measurable_of_tendsto_metrizable
      (f := fun k ω => if ω ∈ A then Y (d k h) ω else 0)
      (fun k => Measurable.ite hA (hYm _) measurable_const) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ A
    · simp only [hω, ite_true]
      exact (lud_cauchySeq hdD hd (show ludLUC D fun h => Y h ω from hω) h).tendsto_limUnder
    · simp only [hω, ite_false]
      exact tendsto_const_nhds
  · by_cases hω : ω ∈ A
    · simp only [hω, ite_true]
      exact lud_continuous_limUnder hdD hd (show ludLUC D fun h => Y h ω from hω)
    · simp only [hω, ite_false]
      exact continuous_const
  · filter_upwards [hD, hDh h] with ω h1 h2
    have hω : ω ∈ A := h1
    simp only [hω, ite_true]
    exact lud_limUnder_eq hdD hd h1 h2

/-- The transfer of local uniform continuity from the laws `νⱼ` to the process. -/
private theorem lud_ae_luc_of_marginals {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : E → Ω → ℝ} {Kc : E → E → ℝ}
    (hY : IsCenteredGaussianProcess Y Kc P) (hYm : ∀ h, Measurable (Y h))
    (ν : ∀ j : ℕ, Measure (LInf (Metric.closedBall (0 : E) j)))
    (hνm : ∀ (j k : ℕ) (c : Fin k → Metric.closedBall (0 : E) j), (ν j).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun i l => Kc (c i) (c l)))
    (hνc : ∀ j, ∀ᵐ z ∂(ν j), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s t, dist s t < δ → |z s - z t| ≤ ε)
    {C : Set E} (hC : C.Countable) : ∀ᵐ ω ∂P, ludLUC C fun h => Y h ω := by
  classical
  have key : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ k : ℕ, ∀ c c' : C, ‖(c : E)‖ ≤ j →
      ‖(c' : E)‖ ≤ j → dist (c : E) c' < 1 / ((k : ℝ) + 1) →
        |Y c ω - Y c' ω| ≤ 1 / ((m : ℝ) + 1) := by
    intro j
    set T := Metric.closedBall (0 : E) j with hT
    set Cs : Set E := {c | c ∈ C ∧ ‖c‖ ≤ j} with hCs
    have : Countable Cs := (hC.mono (show Cs ⊆ C from fun _ hc => hc.1)).to_subtype
    set ι : Cs → T := fun c => ⟨c.1, mem_closedBall_zero_iff.2 c.2.2⟩ with hι
    set Ψ : Ω → (Cs → ℝ) := fun ω c => Y c.1 ω with hΨdef
    set Φ : LInf T → (Cs → ℝ) := fun z c => z (ι c) with hΦdef
    have hΨ : Measurable Ψ := measurable_pi_iff.2 fun c => hYm c.1
    have hΦ : Measurable Φ :=
      measurable_pi_iff.2 fun c => (continuous_lInf_eval (ι c)).measurable
    set S : Set (Cs → ℝ) := {y | ∀ m : ℕ, ∃ k : ℕ, ∀ c c' : Cs,
      dist (c : E) c' < 1 / ((k : ℝ) + 1) → |y c - y c'| ≤ 1 / ((m : ℝ) + 1)} with hSdef
    have hS : MeasurableSet S := by
      refine measurableSet_setOfPred.2 (Measurable.forall fun m => Measurable.exists fun k =>
        Measurable.forall fun c => Measurable.forall fun c' => Measurable.imp measurable_const ?_)
      exact measurableSet_setOfPred.1 (measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply c).sub (measurable_pi_apply c')))
        measurable_const)
    have hfin : ∀ J : Finset Cs, ((ν j).map Φ).map J.restrict = (P.map Ψ).map J.restrict := by
      intro J
      have hR : Measurable (J.restrict : (Cs → ℝ) → (J → ℝ)) := Finset.measurable_restrict J
      rw [Measure.map_map hR hΦ, Measure.map_map hR hΨ]
      set e := J.equivFin with he
      set cE : Fin J.card → E := fun i => ((e.symm i : Cs) : E) with hcE
      set cT : Fin J.card → T := fun i => ι (e.symm i) with hcT
      set ψ : EuclideanSpace ℝ (Fin J.card) → (J → ℝ) := fun x i => x (e i) with hψdef
      have hψ : Measurable ψ := measurable_pi_iff.2 fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) (e i)).continuous.measurable
      have hg : Measurable fun ω => (WithLp.toLp 2 fun l => Y (cE l) ω :
          EuclideanSpace ℝ (Fin J.card)) := by
        have : Measurable fun ω => fun l => Y (cE l) ω := measurable_pi_iff.2 fun l => hYm _
        exact (PiLp.continuous_toLp 2 _).measurable.comp this
      have e1 : (J.restrict ∘ Ψ) = ψ ∘ fun ω => (WithLp.toLp 2 fun l => Y (cE l) ω :
          EuclideanSpace ℝ (Fin J.card)) := by
        funext ω i
        simp [hψdef, hcE, hΨdef, Finset.restrict]
      have e2 : (J.restrict ∘ Φ) = ψ ∘ coordVec cT := by
        funext z i
        simp [hψdef, hcT, hΦdef, coordVec, Finset.restrict]
      rw [e1, e2, ← Measure.map_map hψ hg,
        ← Measure.map_map hψ (continuous_coordVec cT).measurable, hY.map_toLp_eq cE,
        hνm j _ cT]
    have heq : P.map Ψ = (ν j).map Φ :=
      IsProjectiveLimit.unique (P := fun J : Finset Cs => (P.map Ψ).map J.restrict)
        (fun J => rfl) hfin
    have h1 : ∀ᵐ z ∂(ν j), Φ z ∈ S := by
      filter_upwards [hνc j] with z hz m
      obtain ⟨δ, hδ, hzδ⟩ := hz (1 / ((m : ℝ) + 1)) (by positivity)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      exact ⟨k, fun c c' hcc' =>
        hzδ (ι c) (ι c') (by rw [Subtype.dist_eq]; exact hcc'.trans hk)⟩
    have h2 : ∀ᵐ y ∂(P.map Ψ), y ∈ S := by
      rw [heq]
      exact (ae_map_iff hΦ.aemeasurable hS).2 h1
    have h3 : ∀ᵐ ω ∂P, Ψ ω ∈ S := ae_of_ae_map hΨ.aemeasurable h2
    filter_upwards [h3] with ω hω m
    obtain ⟨k, hk⟩ := hω m
    exact ⟨k, fun c c' hc hc' hcc' => hk ⟨c.1, c.2, hc⟩ ⟨c'.1, c'.2, hc'⟩ hcc'⟩
  filter_upwards [ae_all_iff.2 key] with ω hω j m
  exact hω j m

end Version

section Law

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E]

/-- From Theorem 2.11.24 (`ChangingClassUniformEntropy.exists_weakConv`) with covariance limit
`Kc`: a law on `ℓ^∞(K)` with centered Gaussian marginals of covariance `Kc` whose paths are almost
surely uniformly continuous. -/
private theorem lud_exists_law (P : Measure 𝒳) [IsProbabilityMeasure P] {K : Set E}
    (hK : IsCompact K) (hne : K.Nonempty) {f : ℕ → K → 𝒳 → ℝ}
    (hf : ChangingClassUniformEntropy P f) {Kc : K → K → ℝ}
    (hcov : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (Kc s t))) :
    ∃ ν : Measure (LInf K), IsProbabilityMeasure ν ∧
      (∀ k (c : Fin k → K), ν.map (coordVec c) =
        multivariateGaussian 0 (Matrix.of fun i l => Kc (c i) (c l))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have : Nonempty K := hne.to_subtype
  have hT : TotallyBounded (univ : Set K) := (isCompact_iff_isCompact_univ.1 hK).totallyBounded
  obtain ⟨F, -, hfF, ⟨Cb, hFb⟩, -, -⟩ := hf.exists_envelope
  have hF2 : ∀ n, MemLp (F n) 2 P := fun n => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hFb n) ENNReal.coe_lt_top)
  have hmem : ∀ n (x : Fin n → 𝒳), Memℓp (fun t : K => (Real.sqrt n)⁻¹ *
      ∑ i, (f n t (x i) - ∫ z, f n t z ∂P)) ⊤ := by
    intro n x
    refine memℓp_infty_iff.2 ⟨(Real.sqrt n)⁻¹ * ∑ i, (F n (x i) + ∫ z, F n z ∂P), ?_⟩
    rintro _ ⟨t, rfl⟩
    have hI : |∫ z, f n t z ∂P| ≤ ∫ z, F n z ∂P := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le ((hF2 n).integrable one_le_two)
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfF n t z)
    simp only [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add (hfF n t (x i)) hI)))
      (inv_nonneg.2 (Real.sqrt_nonneg _))
  obtain ⟨ν, hν, -, -, hνm, hνc⟩ := hf.exists_weakConv hT hcov
    (X := fun n x => (⟨_, hmem n x⟩ : LInf K)) fun n x t => rfl
  refine ⟨ν, hν, fun k c => ?_, hνc⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map (continuous_coordVec c).measurable.aemeasurable
    g.continuous.aestronglyMeasurable]
  exact hνm k c g

/-- For a zero-mean Gaussian `G`, `G − G(0)` is a centered Gaussian process with covariance
`(v(s, 0) + v(t, 0) − v(s, t))/2`, `v(g, h) = E(G(g) − G(h))²`. -/
private theorem lud_isCenteredGaussianProcess_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → E → ℝ}
    (hG : IsGaussianProcess (fun h ω => G ω h) P) (hGmean : ∀ h, ∫ ω, G ω h ∂P = 0) :
    IsCenteredGaussianProcess (fun h ω => G ω h - G ω 0)
      (fun s t => ((∫ ω, (G ω s - G ω 0) ^ 2 ∂P) + (∫ ω, (G ω t - G ω 0) ^ 2 ∂P) -
        ∫ ω, (G ω s - G ω t) ^ 2 ∂P) / 2) P := by
  have h2 : ∀ h, MemLp (fun ω => G ω h) 2 P := fun h => (hG.hasGaussianLaw_eval h).memLp_two
  have hgp : IsGaussianProcess (fun h ω => G ω h - G ω 0) P := by
    have := hG.shift (0 : E)
    simpa only [zero_add] using this
  have hm : ∀ h, ∫ ω, (G ω h - G ω 0) ∂P = 0 := fun h => by
    rw [integral_sub ((h2 h).integrable one_le_two) ((h2 0).integrable one_le_two), hGmean,
      hGmean, sub_zero]
  refine ⟨hgp, hm, fun s t => ?_⟩
  have i1 : Integrable (fun ω => (G ω s - G ω 0) ^ 2) P := ((h2 s).sub (h2 0)).integrable_sq
  have i2 : Integrable (fun ω => (G ω t - G ω 0) ^ 2) P := ((h2 t).sub (h2 0)).integrable_sq
  have i3 : Integrable (fun ω => (G ω s - G ω t) ^ 2) P := ((h2 s).sub (h2 t)).integrable_sq
  have e : ∀ ω, (G ω s - G ω 0 - 0) * (G ω t - G ω 0 - 0) =
      ((G ω s - G ω 0) ^ 2 + (G ω t - G ω 0) ^ 2 - (G ω s - G ω t) ^ 2) / 2 := fun ω => by ring
  have i12 : Integrable (fun ω => (G ω s - G ω 0) ^ 2 + (G ω t - G ω 0) ^ 2) P := i1.add i2
  rw [covariance, hm, hm]
  simp_rw [e]
  rw [integral_div, integral_sub i12 i3, integral_add i1 i2]

end Law

section Localized

variable {𝒳 : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Eventually all local parameters `θ₀ + h/rₙ`, `h ∈ K`, lie in a neighbourhood `Θ` of `θ₀`. -/
private theorem lud_eventually_forall_mem {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {K : Set E} (hK : Bornology.IsBounded K) :
    ∀ᶠ n in atTop, ∀ h : K, θ0 + (r n)⁻¹ • (h : E) ∈ Θ := by
  obtain ⟨R, hR, hRK⟩ := hK.exists_pos_norm_le
  obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.1 hΘ
  have hRu : Tendsto (fun n => R * (r n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hr).const_mul R
  filter_upwards [hr.eventually_gt_atTop 0, hRu.eventually (gt_mem_nhds hε0)] with n hn hRn h
  refine hball (Metric.mem_ball.2 ?_)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
  calc (r n)⁻¹ * ‖(h : E)‖ ≤ (r n)⁻¹ * R :=
        mul_le_mul_of_nonneg_left (hRK h h.2) (inv_pos.2 hn).le
    _ = R * (r n)⁻¹ := mul_comm _ _
    _ < ε0 := hRn

/-- On a smaller neighbourhood `Θ' ⊆ Θ` of `θ₀` the localized classes on a bounded `K` are the
same for all large `n`. -/
private theorem lud_localCritClass_eventually_eq {Θ Θ' : Set E} {θ0 : E} (hΘ' : Θ' ∈ 𝓝 θ0)
    (hsub : Θ' ⊆ Θ) (a : ℕ → ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (m : E → 𝒳 → ℝ)
    {K : Set E} (hK : Bornology.IsBounded K) :
    ∀ᶠ n in atTop, localCritClass Θ' a r (fun _ => θ0) m K n =
      localCritClass Θ a r (fun _ => θ0) m K n := by
  filter_upwards [lud_eventually_forall_mem hΘ' hr hK] with n hn
  funext h z
  simp only [localCritClass, indicator_of_mem (hn h), indicator_of_mem (hsub (hn h))]

end Localized

section VersionCore

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under the conditions of Theorem 3.2.10 with (3.2.8), `G − G(0)` has a version `Z` with
continuous paths; `Z` is a centered Gaussian process. -/
private theorem lud_exists_continuous_increment [ProperSpace E] (P : Measure 𝒳)
    [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ))
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ} (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    {φ : ℝ → ℝ} (hφ : ∀ δ, 0 < δ → δ < δ0 → 0 < φ δ)
    (hMφ : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (φ δ))
    {α : ℝ} (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ => (∫ x, {u : ℝ | η * φ δ ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) (M δ x) ∂P) / φ δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * φ δ ^ 2)
    (hue : NormalizedLocalUniformEntropy m θ0 M δ0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n)
    (hsep : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K n) ∧ 𝓖.Countable ∧
        ∀ t, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K n t z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
      ∀ e : Fin n → Bool, Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K) n) δ) (x, e))
    {q : E → ℝ} (hdrift : ∀ h, Tendsto (fun n => ArgmaxLimits.localCrit Θ (r n ^ 2) (r n) θ0
      (fun θ => ∫ z, m θ z ∂P) h) atTop (𝓝 (q h)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} (hGm : ∀ h, Measurable fun ω => G ω h)
    (hG : IsGaussianProcess (fun h ω => G ω h) P') (hGmean : ∀ h, ∫ ω, G ω h ∂P' = 0)
    (hvar : ∀ g h : E, Tendsto (fun δ => (∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P) /
      φ δ ^ 2) (𝓝[>] 0) (𝓝 (∫ ω, (G ω g - G ω h) ^ 2 ∂P'))) :
    ∃ Z : E → Ω' → ℝ, (∀ h, Measurable (Z h)) ∧ (∀ ω, Continuous fun h => Z h ω) ∧
      IsCenteredGaussianProcess Z (fun s t => ((∫ ω, (G ω s - G ω 0) ^ 2 ∂P') +
        (∫ ω, (G ω t - G ω 0) ^ 2 ∂P') - ∫ ω, (G ω s - G ω t) ^ 2 ∂P') / 2) P' ∧
      ∀ h, Z h =ᵐ[P'] fun ω => G ω h - G ω 0 := by
  have hY := lud_isCenteredGaussianProcess_sub hG hGmean
  have hYm : ∀ h, Measurable fun ω => G ω h - G ω 0 := fun h => (hGm h).sub (hGm 0)
  have hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P := fun δ h1 h2 =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_of_le_of_lt (hMφ δ h1 h2) ENNReal.ofReal_lt_top)
  have hν : ∀ j : ℕ, ∃ ν : Measure (LInf (Metric.closedBall (0 : E) j)),
      (∀ (k : ℕ) (c : Fin k → Metric.closedBall (0 : E) j), ν.map (coordVec c) =
        multivariateGaussian 0 (Matrix.of fun i l =>
          ((∫ ω, (G ω (c i) - G ω 0) ^ 2 ∂P') + (∫ ω, (G ω (c l) - G ω 0) ^ 2 ∂P') -
            ∫ ω, (G ω (c i) - G ω (c l)) ^ 2 ∂P') / 2)) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
    intro j
    have hKj : IsCompact (Metric.closedBall (0 : E) j) := isCompact_closedBall _ _
    obtain ⟨N, hcb⟩ := exists_changingClassUniformEntropy_localCritClass P hΘ hm hδ0 hMm hmM
      hφ hMφ hφα hLind hdisp hue hr hrφ (a := fun n => r n ^ 2)
      (Eventually.of_forall fun _ => rfl) hKj.isBounded (hsep _ hKj) (hmeas _ hKj)
    have ha' : ∀ᶠ n in atTop, (fun n => if n < N then (0 : ℝ) else r n ^ 2) n = r n ^ 2 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [not_lt.2 hn]
    have hdrift' : ∀ h, Tendsto (fun n => ArgmaxLimits.localCrit Θ
        ((fun n => if n < N then (0 : ℝ) else r n ^ 2) n) (r n) θ0
        (fun θ => ∫ z, m θ z ∂P) h) atTop (𝓝 (q h)) := fun h => by
      refine (hdrift h).congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [not_lt.2 hn]
    obtain ⟨ν, -, hνm, hνc⟩ := lud_exists_law P hKj
      ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg j)⟩ hcb
      (fun s t => tendsto_cov_localCritClass_of_variogram P hΘ hm hmint hδ0 hmM hM2 hφ hvar hr
        hrφ ha' hdrift' _ s t)
    exact ⟨ν, hνm, hνc⟩
  choose ν hνm hνc using hν
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have hD := lud_ae_luc_of_marginals hY hYm ν hνm hνc hDc
  have hDh : ∀ h, ∀ᵐ ω ∂P', ludLUC (insert h D) fun h' => G ω h' - G ω 0 := fun h =>
    lud_ae_luc_of_marginals hY hYm ν hνm hνc (hDc.insert h)
  obtain ⟨Z, hZm, hZc, hZY⟩ := lud_exists_version hDc hDd hYm hD hDh
  exact ⟨Z, hZm, hZc, hY.congr fun h => (hZY h).symm, hZY⟩

end VersionCore

section Modulus

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E]

/-- **Theorem 2.14.1 for the classes `𝓜_δ`** (p. 330, `p = 1`, in the library's form): if `𝓜_δ` is
pointwise measurable with envelope `M_δ ∈ L₂(P)`, then
`E*‖𝔾ₙ‖_{𝓜_δ} ≤ 2(1 + 2KJ)‖M_δ‖_{P,2}`, with `J` the integral in (3.2.8) and `K` the library's
universal constant `rademacherConst`. -/
private theorem lud_outerLIntegral_empProcSup_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {m : E → 𝒳 → ℝ} {θ0 : E} {M : ℝ → 𝒳 → ℝ} {δ0 δ : ℝ} (hδ : δ ∈ Ioo 0 δ0)
    (hMm : Measurable (M δ)) (hmM : ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hM2 : MemLp (M δ) 2 P) (hpm : IsPointwiseMeasurable (MEstimators.critDiffClass m θ0 δ))
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => empProcSup P (MEstimators.critDiffClass m θ0 δ) x) ≤
      2 * (1 + (rademacherConst : ℝ≥0∞) * (ENNReal.ofReal 2 * ∫⁻ ε in Ioc 0 1,
        ⨆ δ' ∈ Ioo 0 δ0, uniformEntropyIntegrand (MEstimators.critDiffClass m θ0 δ') (M δ') ε)) *
        eLpNorm (M δ) 2 P := by
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have henv : ∀ f ∈ MEstimators.critDiffClass m θ0 δ, ∀ z, |f z| ≤ M δ z := by
    rintro _ ⟨θ, hθ, rfl⟩ z
    exact hmM θ hθ z
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => h𝓕m g (h𝓖𝓕 hg)
  have heq : ∀ x : Fin n → 𝒳, empProcSup P (MEstimators.critDiffClass m θ0 δ) x =
      ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓖 n x := fun x => by
    rw [empProcSup_eq_of_pointwise h𝓖𝓕 (fun f hf => (h𝓕m f hf).aestronglyMeasurable) happrox
      (hM2.integrable one_le_two) henv x,
      empProcSup_eq_ofReal_sqrt_mul_empiricalSup_of_pos P 𝓖 hn x]
  refine (outerLIntegral_le_lintegral
    ((measurable_empiricalSup_of_countable P h𝓖c h𝓖m n).const_mul _)
    fun x => (heq x).le).trans ?_
  refine (lintegral_empiricalSup_le_uniformEntropy P h𝓖c h𝓖m hMm
    (fun f hf => henv f (h𝓖𝓕 hf)) hn).trans ?_
  gcongr
  calc uniformEntropyIntegral 𝓖 (M δ) 2
      ≤ uniformEntropyIntegral (MEstimators.critDiffClass m θ0 δ) (M δ) (2 * 1) := by
        rw [mul_one]
        exact uniformEntropyIntegral_mono_set h𝓖𝓕 _ _
    _ ≤ ENNReal.ofReal 2 * uniformEntropyIntegral (MEstimators.critDiffClass m θ0 δ) (M δ) 1 :=
        uniformEntropyIntegral_mul_le _ _ one_le_two 1
    _ ≤ ENNReal.ofReal 2 * ∫⁻ ε in Ioc 0 1, ⨆ δ' ∈ Ioo 0 δ0,
          uniformEntropyIntegrand (MEstimators.critDiffClass m θ0 δ') (M δ') ε := by
        gcongr
        refine (uniformEntropyIntegral_le_lintegral_integrand _ _ _).trans
          (lintegral_mono fun u => ?_)
        exact le_iSup₂_of_le (f := fun δ' (_ : δ' ∈ Ioo 0 δ0) => uniformEntropyIntegrand
          (MEstimators.critDiffClass m θ0 δ') (M δ') u) δ hδ le_rfl

/-- The constant of `lud_outerLIntegral_empProcSup_le` as a real number, for `J < ∞`. -/
private theorem lud_const_mul_eq (K : ℝ≥0) {J : ℝ≥0∞} (hJ : J ≠ ⊤) (x : ℝ) :
    2 * (1 + (K : ℝ≥0∞) * (ENNReal.ofReal 2 * J)) * ENNReal.ofReal x =
      ENNReal.ofReal (2 * (1 + (K : ℝ) * (2 * J.toReal)) * x) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal K := (ENNReal.ofReal_coe_nnreal).symm
  conv_lhs => rw [← ENNReal.ofReal_toReal hJ, hK, ← ENNReal.ofReal_one]
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul K.coe_nonneg,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]

end Modulus

section Sufficient

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E]
  [SecondCountableTopology E]

/-- **Pointwise measurability of `𝓜_δ` for criteria continuous in the parameter** (the condition
of Example 2.3.4, p. 174): if every `m_θ` is measurable, `θ ↦ m_θ(z)` is continuous on `Θ` for
every `z`, and the ball `{‖θ − θ₀‖ < δ}` lies in `Θ`, then `𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}` is
pointwise measurable: the images of a countable dense subset of the ball work. -/
theorem isPointwiseMeasurable_critDiffClass_of_continuousOn {Θ : Set E} {θ0 : E}
    {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ)) (hc : ∀ z, ContinuousOn (fun θ => m θ z) Θ)
    {δ : ℝ} (hδ : Metric.ball θ0 δ ⊆ Θ) :
    IsPointwiseMeasurable (MEstimators.critDiffClass m θ0 δ) := by
  set U : Set E := {θ | ‖θ - θ0‖ < δ} with hUdef
  have hUΘ : U ⊆ Θ := fun θ hθ => hδ (by rw [Metric.mem_ball, dist_eq_norm]; exact hθ)
  obtain ⟨D, hDU, hDc, hUD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  refine ⟨?_, (fun θ z => m θ z - m θ0 z) '' D, image_mono hDU, hDc.image _, ?_⟩
  · rintro _ ⟨θ, -, rfl⟩
    exact (hm θ).sub (hm θ0)
  · rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.1 (hUD hθ)
    refine ⟨fun k z => m (u k) z - m θ0 z, fun k => mem_image_of_mem _ (huD k), fun z => ?_⟩
    have h1 : Tendsto (fun k => m (u k) z) atTop (𝓝 (m θ z)) :=
      ((hc z) θ (hUΘ hθ)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun k => hUΘ (hDU (huD k))⟩)
    exact h1.sub_const _

end Sufficient

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.2.10, uniform entropy form, the version of `G`** (p. 401): under (3.2.8) with the
library's measurability conditions on the localized classes (`hsep`, `hmeas`), the first two
displays of Theorem 3.2.10, (3.2.11) and the rate equation, a zero-mean Gaussian process `G` with
measurable coordinates has a version `G'` with continuous paths, bounded and uniformly continuous
on every compact set. The drift enters only through its pointwise limit `hdrift` (for a two-term
expansion, `q h = ½h'Vh`), which the covariance limit of the localized processes needs. -/
theorem exists_continuous_version_of_normalizedLocalUniformEntropy [ProperSpace E]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ))
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ} (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    {φ : ℝ → ℝ} (hφ : ∀ δ, 0 < δ → δ < δ0 → 0 < φ δ)
    (hMφ : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (φ δ))
    {α : ℝ} (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ => (∫ x, {u : ℝ | η * φ δ ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) (M δ x) ∂P) / φ δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * φ δ ^ 2)
    (hue : NormalizedLocalUniformEntropy m θ0 M δ0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n)
    (hsep : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K n) ∧ 𝓖.Countable ∧
        ∀ t, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K n t z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
      ∀ e : Fin n → Bool, Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K) n) δ) (x, e))
    {q : E → ℝ} (hdrift : ∀ h, Tendsto (fun n => ArgmaxLimits.localCrit Θ (r n ^ 2) (r n) θ0
      (fun θ => ∫ z, m θ z ∂P) h) atTop (𝓝 (q h)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} (hGm : ∀ h, Measurable fun ω => G ω h)
    (hG : IsGaussianProcess (fun h ω => G ω h) P') (hGmean : ∀ h, ∫ ω, G ω h ∂P' = 0)
    (hvar : ∀ g h : E, Tendsto (fun δ => (∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P) /
      φ δ ^ 2) (𝓝[>] 0) (𝓝 (∫ ω, (G ω g - G ω h) ^ 2 ∂P'))) :
    ∃ G' : Ω' → E → ℝ, (∀ h, Measurable fun ω => G' ω h) ∧
      (∀ h, (fun ω => G' ω h) =ᵐ[P'] fun ω => G ω h) ∧ (∀ ω, Continuous (G' ω)) ∧
      ∀ ω K, IsCompact K → BddAbove ((fun h => |G' ω h|) '' K) ∧
        UniformContinuousOn (G' ω) K := by
  obtain ⟨Z, hZm, hZc, -, hZY⟩ := lud_exists_continuous_increment P hΘ hm hmint hδ0 hMm hmM hφ
    hMφ hφα hLind hdisp hue hr hrφ hsep hmeas hdrift hGm hG hGmean hvar
  have hc : ∀ ω, Continuous fun h => Z h ω + G ω 0 := fun ω => (hZc ω).add continuous_const
  refine ⟨fun ω h => Z h ω + G ω 0, fun h => (hZm h).add (hGm 0), fun h => ?_, hc,
    fun ω K hK => ⟨(hK.image (continuous_abs.comp (hc ω))).bddAbove,
      hK.uniformContinuousOn_of_continuous (hc ω).continuousOn⟩⟩
  filter_upwards [hZY h] with ω hω
  have e : Z h ω = G ω h - G ω 0 := hω
  show Z h ω + G ω 0 = G ω h
  rw [e]
  ring

omit [NormedSpace ℝ E] in
/-- **Theorem 3.2.5 in the setting of Theorem 3.2.10, under (3.2.8)** (p. 397; p. 401, first line
of the proof): a consistent near-maximizer `θ̂ₙ` of `θ ↦ Pₙm_θ` over `Θ` satisfies
`rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)` under (3.2.8) with pointwise measurable classes `𝓜_δ` (`hpm`),
`‖M_δ‖_{P,2} ≤ φ(δ)` with `φ(δ)/δ^α` nonincreasing for some `α < 2`, the rate equation
`rₙ²φ(1/rₙ) = √n`, and `P(m_θ − m_θ₀) ≤ −c‖θ − θ₀‖²` for `θ ∈ Θ` near `θ₀`. The modulus of the
empirical process over `𝓜_δ` is bounded by Theorem 2.14.1 (p. 330,
`lintegral_empiricalSup_le_uniformEntropy`) with envelope `M_δ`. -/
theorem boundedOuterProb_rate_of_normalizedLocalUniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ} (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    {φ : ℝ → ℝ}
    (hMφ : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (φ δ))
    {α : ℝ} (hα : α < 2) (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0))
    (hue : NormalizedLocalUniformEntropy m θ0 M δ0)
    (hpm : ∀ δ, 0 < δ → δ < δ0 → IsPointwiseMeasurable (MEstimators.critDiffClass m θ0 δ))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hmax : ∀ θ ∈ Θ, ‖θ - θ0‖ < η →
      ∫ z, m θ z ∂P - ∫ z, m θ0 z ∂P ≤ -c * ‖θ - θ0‖ ^ 2)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hcons : MEstimators.TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n x => ‖θn n x - θ0‖) :
    MEstimators.BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n x => r n * ‖θn n x - θ0‖ := by
  classical
  obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.1 hΘ
  set η' : ℝ := min (δ0 / 2) (min ε0 η) with hη'
  have hη'0 : 0 < η' := lt_min (half_pos hδ0) (lt_min hε0 hη)
  have hη'δ : η' < δ0 := (min_le_left _ _).trans_lt (half_lt_self hδ0)
  have hη'ε : η' ≤ ε0 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'η : η' ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hθ0 : θ0 ∈ Θ := mem_of_mem_nhds hΘ
  have hmemΘ : ∀ θ : E, ‖θ - θ0‖ < η' → θ ∈ Θ := fun θ h =>
    hball (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact h.trans_le hη'ε))
  have hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P := fun δ h1 h2 =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_of_le_of_lt (hMφ δ h1 h2) ENNReal.ofReal_lt_top)
  set m' : E → 𝒳 → ℝ := fun θ => if θ ∈ Θ then m θ else m θ0 with hm'def
  have hm' : ∀ θ ∈ Θ, m' θ = m θ := fun θ h => by simp [hm'def, h]
  have hint' : ∀ θ, Integrable (m' θ) P := fun θ => by
    by_cases h : θ ∈ Θ
    · rw [hm' θ h]; exact hmint θ h
    · simp only [hm'def, h, ite_false]; exact hmint θ0 hθ0
  set J : ℝ≥0∞ := ∫⁻ ε in Ioc 0 1, ⨆ δ' ∈ Ioo 0 δ0,
    uniformEntropyIntegrand (MEstimators.critDiffClass m θ0 δ') (M δ') ε with hJ
  have hJ' : J ≠ ⊤ := hue
  set C : ℝ := 2 * (1 + (rademacherConst : ℝ) * (2 * J.toReal)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hev : ∀ᶠ n in atTop, 1 ≤ n ∧ 0 < r n ∧ δ0⁻¹ < r n :=
    (eventually_ge_atTop 1).and ((hr.eventually_gt_atTop 0).and (hr.eventually_gt_atTop _))
  refine MEstimators.boundedOuterProb_rate_mul_dist_iid_general
    (fun n => Measure.pi fun _ : Fin n => P) P (fun n x => x) (fun _ => m') (fun _ => θ0)
    (fun _ θ => ‖θ - θ0‖) (Eventually.of_forall fun _ θ => norm_nonneg _) θn r
    (fun n δ => (δ * r n) ^ α * φ (r n)⁻¹) (η0 := ENNReal.ofReal η') hα hc hC0
    (Eventually.of_forall fun _ => hint') (hr.eventually_gt_atTop 0)
    (Eventually.of_forall fun _ θ hθ => ?_) ?_ ?_ ?_ ?_ ?_
  · -- the drift
    have h := (ENNReal.ofReal_lt_ofReal_iff hη'0).1 hθ
    have hθΘ := hmemΘ θ h
    rw [hm' θ hθΘ, hm' θ0 hθ0]
    exact hmax θ hθΘ (h.trans_le hη'η)
  · -- the modulus, from the uniform entropy maximal inequality
    filter_upwards [hev] with n ⟨hn1, hrn, hrδ⟩ δ hδ hδη
    have hδη' : δ < η' := (ENNReal.ofReal_lt_ofReal_iff hη'0).1 hδη
    have hu : 0 < (r n)⁻¹ := inv_pos.2 hrn
    have huδ0 : (r n)⁻¹ < δ0 := by
      rw [inv_lt_comm₀ hrn hδ0]
      exact hrδ
    rw [one_div] at hδ
    have hδ0' : 0 < δ := hu.trans hδ
    have hδδ0 : δ < δ0 := hδη'.trans hη'δ
    have hclass : ((fun θ z => m' θ z - m' θ0 z) '' {θ | ‖θ - θ0‖ < δ}) =
        MEstimators.critDiffClass m θ0 δ := by
      unfold MEstimators.critDiffClass
      refine image_congr fun θ hθ => ?_
      have hθΘ := hmemΘ θ (lt_trans hθ hδη')
      simp only [hm' θ hθΘ, hm' θ0 hθ0]
    rw [hclass]
    have hscale : φ δ ≤ (δ * r n) ^ α * φ (r n)⁻¹ := by
      have h1 := hφα ⟨hu, huδ0⟩ ⟨hδ0', hδδ0⟩ hδ.le
      simp only at h1
      have hδa : 0 < δ ^ α := Real.rpow_pos_of_pos hδ0' α
      have hua : 0 < ((r n)⁻¹) ^ α := Real.rpow_pos_of_pos hu α
      rw [div_le_div_iff₀ hδa hua] at h1
      rw [Real.mul_rpow hδ0'.le hrn.le]
      have hra : ((r n)⁻¹) ^ α * r n ^ α = 1 := by
        rw [Real.inv_rpow hrn.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hrn α).ne']
      have hra0 : 0 < r n ^ α := Real.rpow_pos_of_pos hrn α
      have h2 := mul_le_mul_of_nonneg_right h1 hra0.le
      have h3 : φ δ * (r n)⁻¹ ^ α * r n ^ α = φ δ := by rw [mul_assoc, hra, mul_one]
      rw [h3] at h2
      linarith
    refine (lud_outerLIntegral_empProcSup_le P ⟨hδ0', hδδ0⟩ (hMm δ hδ0' hδδ0)
      (hmM δ hδ0' hδδ0) (hM2 δ hδ0' hδδ0) (hpm δ hδ0' hδδ0) (by omega : 0 < n)).trans ?_
    calc 2 * (1 + (rademacherConst : ℝ≥0∞) * (ENNReal.ofReal 2 * J)) * eLpNorm (M δ) 2 P
        ≤ 2 * (1 + (rademacherConst : ℝ≥0∞) * (ENNReal.ofReal 2 * J)) *
            ENNReal.ofReal (φ δ) := by
          gcongr
          exact hMφ δ hδ0' hδδ0
      _ = ENNReal.ofReal (C * φ δ) := lud_const_mul_eq _ hJ' _
      _ ≤ ENNReal.ofReal (C * ((δ * r n) ^ α * φ (r n)⁻¹)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscale hC0)
  · -- the scaling bound
    filter_upwards [hr.eventually_gt_atTop 0] with n hrn t _
    have e1 : t * (1 / r n) * r n = t := by field_simp
    have e2 : 1 / r n * r n = 1 := by field_simp
    rw [e1, e2, Real.one_rpow, one_mul]
  · -- the rate equation
    filter_upwards [hr.eventually_gt_atTop 0, hrφ] with n hrn hn
    have e2 : 1 / r n * r n = 1 := by field_simp
    rw [e2, Real.one_rpow, one_mul, hn]
  · -- near maximization
    intro ε hε
    refine ⟨1, ?_⟩
    filter_upwards [MEstimators.eventually_le_ofReal_of_tendsto (hnear 1 one_pos) hε, hθnΘ,
      hr.eventually_gt_atTop 0] with n hn hΘn hrn
    refine (measure_mono fun x hx => ?_).trans hn
    simp only [mem_ofPred_eq] at hx ⊢
    rw [hm' θ0 hθ0, hm' _ (hΘn x)] at hx
    refine ⟨θ0, hθ0, ?_⟩
    have hr2 : 0 < r n ^ 2 := by positivity
    set A := (n : ℝ)⁻¹ * ∑ i, m θ0 (x i) - (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) with hA
    have h1 : 1 < r n ^ 2 * A := by
      rw [abs_of_nonneg (le_max_left _ _)] at hx
      rcases le_total (r n ^ 2 * A) 0 with h | h
      · rw [max_eq_left h] at hx; linarith
      · rw [max_eq_right h] at hx; exact hx
    have h2 : 1 / r n ^ 2 < A := by
      rw [div_lt_iff₀ hr2]
      linarith
    linarith
  · -- consistency
    intro e he
    refine (MEstimators.eventually_le_ofReal_of_tendsto (hcons (η' / 8) (by positivity)) he).mono
      fun n hn => le_trans (measure_mono ?_) hn
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hx
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith

/-- A negative definite form on a finite-dimensional space satisfies `V k k ≤ −c‖k‖²`. -/
private theorem lud_exists_neg_quad [ProperSpace E] {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hV : ∀ h, h ≠ 0 → V h h < 0) : ∃ c : ℝ, 0 < c ∧ ∀ k, V k k ≤ -c * ‖k‖ ^ 2 := by
  by_cases hE : (Metric.sphere (0 : E) 1).Nonempty
  · have hcont : Continuous fun k : E => V k k := V.continuous.clm_apply continuous_id
    obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hE hcont.continuousOn
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    refine ⟨-V u u, neg_pos.2 (hV u hu0), fun k => ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk
      have hk' : ‖k‖⁻¹ • k ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hkpos.ne']
      have h1 := isMaxOn_iff.1 hmax _ hk'
      have e : V (‖k‖⁻¹ • k) (‖k‖⁻¹ • k) = ‖k‖⁻¹ ^ 2 * V k k := by
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e] at h1
      have hk2 : ‖k‖ ^ 2 * (‖k‖⁻¹ ^ 2 * V k k) = V k k := by field_simp
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖k‖)
      rw [hk2] at h2
      linarith
  · refine ⟨1, one_pos, fun k => ?_⟩
    have hk : k = 0 := by
      by_contra hk
      have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk
      refine hE ⟨‖k‖⁻¹ • k, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hkpos.ne']
    simp [hk]

/-- A two-term expansion with negative definite `V` gives `Mf θ − Mf θ₀ ≤ −c‖θ − θ₀‖²` near
`θ₀`. -/
private theorem lud_quad_drift [ProperSpace E] {θ0 : E} {Mf : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |Mf (θ0 + k) - Mf θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    (hV : ∀ h, h ≠ 0 → V h h < 0) :
    ∃ c > 0, ∃ η > 0, ∀ θ, ‖θ - θ0‖ < η → Mf θ - Mf θ0 ≤ -c * ‖θ - θ0‖ ^ 2 := by
  obtain ⟨c, hc, hVc⟩ := lud_exists_neg_quad hV
  obtain ⟨δ, hδ, hδk⟩ := hexp (c / 4) (by positivity)
  refine ⟨c / 4, by positivity, δ, hδ, fun θ hθ => ?_⟩
  have h1 := hδk (θ - θ0) hθ
  have e : θ0 + (θ - θ0) = θ := by abel
  rw [e] at h1
  have h2 := hVc (θ - θ0)
  have h3 := (abs_le.1 h1).2
  nlinarith [sq_nonneg ‖θ - θ0‖]

/-- **Uniform tightness of `rₙ(θ̂ₙ − θ₀)` under (3.2.8)** (Theorem 3.2.10, p. 401, first line of
the proof): `boundedOuterProb_rate_of_normalizedLocalUniformEntropy`, with the quadratic
separation derived from a two-term expansion of `θ ↦ Pm_θ` at `θ₀` with negative definite `V`. -/
theorem tight_smul_sub_of_normalizedLocalUniformEntropy [ProperSpace E] (P : Measure 𝒳)
    [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ} (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    {φ : ℝ → ℝ}
    (hMφ : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (φ δ))
    {α : ℝ} (hα : α < 2) (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0))
    (hue : NormalizedLocalUniformEntropy m θ0 M δ0)
    (hpm : ∀ δ, 0 < δ → δ < δ0 → IsPointwiseMeasurable (MEstimators.critDiffClass m θ0 δ))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n)
    {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |∫ z, m (θ0 + k) z ∂P - ∫ z, m θ0 z ∂P - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    (hV : ∀ h, h ≠ 0 → V h h < 0)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hcons : MEstimators.TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n x => ‖θn n x - θ0‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ limsup (fun n => Measure.pi (fun _ : Fin n => P)
      {x | r n • (θn n x - θ0) ∉ K}) atTop ≤ ENNReal.ofReal ε := by
  obtain ⟨c, hc, η, hη, hquad⟩ := lud_quad_drift (Mf := fun θ => ∫ z, m θ z ∂P) hexp hV
  exact ArgmaxLimits.tight_smul_sub_of_boundedOuterProb (hr.eventually_ge_atTop 0)
    (boundedOuterProb_rate_of_normalizedLocalUniformEntropy P hΘ hmint hδ0 hMm hmM hMφ hα hφα
      hue hpm hr hrφ hc hη (fun θ _ hθ => hquad θ hθ) hθnΘ hnear hcons) ε hε

/-- **Theorem 3.2.10 (uniform entropy form (3.2.8))** (pp. 400–401), with the version of `G`, the
tightness of `rₙ(θ̂ₙ − θ₀)`, the drift and the maximizer derived. Under the conditions of
`exists_continuous_version_of_normalizedLocalUniformEntropy`, pointwise measurability of the
classes `𝓜_δ` (`hpm`), a two-term expansion `Pm_{θ₀+h} = Pm_θ₀ + ½h'Vh + o(‖h‖²)` with negative
definite `V`, the book's condition that `G(g) = G(h)` almost surely only if `g = h` (`hGid`),
consistency and near-maximization, there are a version `G'` of `G` with continuous paths and a
measurable `ĥ` that maximizes `h ↦ G'(h) + ½h'Vh` almost surely, uniquely almost surely, with
`rₙ(θ̂ₙ − θ₀) ⇝ ĥ`. -/
theorem exists_weakConv_argmax_of_normalizedLocalUniformEntropy [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ))
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ} (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    {φ : ℝ → ℝ} (hφ : ∀ δ, 0 < δ → δ < δ0 → 0 < φ δ)
    (hMφ : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (φ δ))
    {α : ℝ} (hα : α < 2) (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ => (∫ x, {u : ℝ | η * φ δ ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) (M δ x) ∂P) / φ δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * φ δ ^ 2)
    (hue : NormalizedLocalUniformEntropy m θ0 M δ0)
    (hpm : ∀ δ, 0 < δ → δ < δ0 → IsPointwiseMeasurable (MEstimators.critDiffClass m θ0 δ))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n)
    (hsep : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K n) ∧ 𝓖.Countable ∧
        ∀ t, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K n t z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
      ∀ e : Fin n → Bool, Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K) n) δ) (x, e))
    {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |∫ z, m (θ0 + k) z ∂P - ∫ z, m θ0 z ∂P - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    (hV : ∀ h, h ≠ 0 → V h h < 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} (hGm : ∀ h, Measurable fun ω => G ω h)
    (hG : IsGaussianProcess (fun h ω => G ω h) P') (hGmean : ∀ h, ∫ ω, G ω h ∂P' = 0)
    (hvar : ∀ g h : E, Tendsto (fun δ => (∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P) /
      φ δ ^ 2) (𝓝[>] 0) (𝓝 (∫ ω, (G ω g - G ω h) ^ 2 ∂P')))
    (hGid : ∀ g h, (fun ω => G ω g) =ᵐ[P'] (fun ω => G ω h) → g = h)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hcons : MEstimators.TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n x => ‖θn n x - θ0‖) :
    ∃ G' : Ω' → E → ℝ, (∀ h, Measurable fun ω => G' ω h) ∧
      (∀ h, (fun ω => G' ω h) =ᵐ[P'] fun ω => G ω h) ∧ (∀ ω, Continuous (G' ω)) ∧
      ∃ hl : Ω' → E, Measurable hl ∧
        (∀ᵐ ω ∂P', ∀ h, G' ω h + 1 / 2 * V h h ≤ G' ω (hl ω) + 1 / 2 * V (hl ω) (hl ω)) ∧
        (∀ᵐ ω ∂P', ∀ h, (∀ h', G' ω h' + 1 / 2 * V h' h' ≤ G' ω h + 1 / 2 * V h h) →
          h = hl ω) ∧
        WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θ0))
          atTop (P'.map hl) := by
  classical
  have hθ0 : θ0 ∈ Θ := mem_of_mem_nhds hΘ
  have hdriftΘ : ∀ {Θ₁ : Set E}, Θ₁ ∈ 𝓝 θ0 → ∀ h, Tendsto (fun n =>
      ArgmaxLimits.localCrit Θ₁ (r n ^ 2) (r n) θ0 (fun θ => ∫ z, m θ z ∂P) h) atTop
      (𝓝 (1 / 2 * V h h)) := fun hΘ₁ h =>
    Metric.tendsto_nhds.2 fun ε hε =>
      (ArgmaxLimits.tendsto_localCrit_of_quadExpansion hΘ₁ hr
        (M := fun θ => ∫ z, m θ z ∂P) hexp {h} isCompact_singleton (ε / 2)
        (half_pos hε)).mono fun n hn => by
          rw [Real.dist_eq]
          exact (hn h rfl).trans_lt (half_lt_self hε)
  -- the rate (Theorem 3.2.5 with Theorem 2.14.1)
  obtain ⟨c, hc, η, hη, hquad⟩ := lud_quad_drift (Mf := fun θ => ∫ z, m θ z ∂P) hexp hV
  have hrate := boundedOuterProb_rate_of_normalizedLocalUniformEntropy P hΘ hmint hδ0 hMm hmM
    hMφ hα hφα hue hpm hr hrφ hc hη (fun θ _ hθ => hquad θ hθ) hθnΘ hnear hcons
  -- the continuous version of `G − G(0)`
  obtain ⟨Z, hZm, hZc, hZ, hZY⟩ := lud_exists_continuous_increment P hΘ hm hmint hδ0 hMm hmM hφ
    hMφ hφα hLind hdisp hue hr hrφ hsep hmeas (hdriftΘ hΘ) hGm hG hGmean hvar
  have hZ2 : ∀ u, MemLp (Z u) 2 P' := fun u =>
    (hZ.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hGvar : ∀ g h, g ≠ h → Var[fun ω => Z g ω - Z h ω; P'] ≠ 0 := by
    intro g h hgh hvar0
    apply hgh
    apply hGid
    have hae := ae_eq_integral_of_variance_eq_zero ((hZ2 g).sub (hZ2 h)) hvar0
    have hmean : ∫ ω, (Z g ω - Z h ω) ∂P' = 0 := by
      rw [integral_sub ((hZ2 g).integrable one_le_two) ((hZ2 h).integrable one_le_two),
        hZ.integral_eq_zero, hZ.integral_eq_zero, sub_zero]
    filter_upwards [hae, hZY g, hZY h] with ω h1 h2 h3
    have e1 : Z g ω - Z h ω = 0 := by rw [← hmean]; exact h1
    have e2 : Z g ω = G ω g - G ω 0 := h2
    have e3 : Z h ω = G ω h - G ω 0 := h3
    show G ω g = G ω h
    linarith
  -- a smaller neighbourhood, on which the localized processes are bounded
  set Θ' : Set E := Θ ∩ Metric.ball θ0 (δ0 / 2) with hΘ'def
  have hΘ' : Θ' ∈ 𝓝 θ0 := inter_mem hΘ (Metric.ball_mem_nhds _ (half_pos hδ0))
  have hθ0' : θ0 ∈ Θ' := mem_of_mem_nhds hΘ'
  have hΘ'Θ : Θ' ⊆ Θ := inter_subset_left
  have hmint' : ∀ θ ∈ Θ', Integrable (m θ) P := fun θ h => hmint θ h.1
  have hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P := fun δ h1 h2 =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_of_le_of_lt (hMφ δ h1 h2) ENNReal.ofReal_lt_top)
  have hδ2 : 0 < δ0 / 2 := half_pos hδ0
  have hδ2' : δ0 / 2 < δ0 := half_lt_self hδ0
  have hM0 : ∀ z, 0 ≤ M (δ0 / 2) z := fun z => by
    have := hmM (δ0 / 2) hδ2 hδ2' θ0 (by simpa using hδ2) z
    simpa using this
  have hmem : ∀ (K : Set E) (n : ℕ) (x : Fin n → 𝒳), Memℓp (fun h : K =>
      ArgmaxLimits.localCrit Θ' (r n ^ 2) (r n) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h) ⊤ := by
    intro K n x
    refine memℓp_infty_iff.2 ⟨r n ^ 2 * ((n : ℝ)⁻¹ * ∑ i, M (δ0 / 2) (x i) +
      ∫ z, M (δ0 / 2) z ∂P), ?_⟩
    rintro _ ⟨h, rfl⟩
    have hB : 0 ≤ r n ^ 2 * ((n : ℝ)⁻¹ * ∑ i, M (δ0 / 2) (x i) + ∫ z, M (δ0 / 2) z ∂P) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ => hM0 _)) (integral_nonneg hM0))
    simp only [Real.norm_eq_abs]
    unfold ArgmaxLimits.localCrit
    by_cases hθ : θ0 + (r n)⁻¹ • (h : E) ∈ Θ'
    · rw [indicator_of_mem hθ]
      set θ := θ0 + (r n)⁻¹ • (h : E) with hθdef
      have hθd : ‖θ - θ0‖ < δ0 / 2 := by
        have := hθ.2
        rwa [Metric.mem_ball, dist_eq_norm] at this
      have hpt : ∀ z, |m θ z - m θ0 z| ≤ M (δ0 / 2) z := hmM _ hδ2 hδ2' θ hθd
      have hI : |∫ z, m θ z ∂P - ∫ z, m θ0 z ∂P| ≤ ∫ z, M (δ0 / 2) z ∂P := by
        rw [← integral_sub (hmint θ hθ.1) (hmint θ0 hθ0), ← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le ((hM2 _ hδ2 hδ2').integrable one_le_two)
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hpt z)
      have hS : |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - (n : ℝ)⁻¹ * ∑ i, m θ0 (x i)| ≤
          (n : ℝ)⁻¹ * ∑ i, M (δ0 / 2) (x i) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hpt (x i))) (inv_nonneg.2 (Nat.cast_nonneg _))
      simp only [Pi.sub_apply]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P -
            ((n : ℝ)⁻¹ * ∑ i, m θ0 (x i) - ∫ z, m θ0 z ∂P)|
          = |((n : ℝ)⁻¹ * ∑ i, m θ (x i) - (n : ℝ)⁻¹ * ∑ i, m θ0 (x i)) -
            (∫ z, m θ z ∂P - ∫ z, m θ0 z ∂P)| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (add_le_add hS hI)
    · rw [indicator_of_notMem hθ, abs_zero]
      exact hB
  set GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K := fun K n x => ⟨_, hmem K n x⟩ with hGKdef
  -- the measurability conditions on the localized classes transfer from `Θ` to `Θ'`
  have hsep' : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (localCritClass Θ' (fun n => r n ^ 2) r (fun _ => θ0) m K n) ∧ 𝓖.Countable ∧
        ∀ t, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (localCritClass Θ' (fun n => r n ^ 2) r (fun _ => θ0) m K n t z)) :=
    fun K hK => by
      filter_upwards [hsep K hK, lud_localCritClass_eventually_eq hΘ' hΘ'Θ
        (fun n => r n ^ 2) hr m hK.isBounded] with n h1 h2
      rw [h2]
      exact h1
  have hmeas' : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
      ∀ e : Fin n → Bool, Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (localCritClass Θ' (fun n => r n ^ 2) r (fun _ => θ0) m K) n) δ) (x, e) :=
    fun K hK => by
      filter_upwards [hmeas K hK, lud_localCritClass_eventually_eq hΘ' hΘ'Θ
        (fun n => r n ^ 2) hr m hK.isBounded] with n h1 h2 δ hδ e
      have hca : changingClassArray (localCritClass Θ' (fun n => r n ^ 2) r (fun _ => θ0) m K)
          n = changingClassArray (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K) n := by
        unfold changingClassArray
        rw [h2]
      rw [hca]
      exact h1 δ hδ e
  have hconv : ∀ K, IsCompact K → WeakConv (fun n => Measure.pi fun _ : Fin n => P) (GK K)
      atTop (P'.map fun ω => restrictLInf (hZc ω) K) := fun K hK =>
    weakConv_localCrit_of_normalizedLocalUniformEntropy P hΘ' hm hmint' hδ0 hMm hmM hφ hMφ hφα
      hLind hdisp hue hr hrφ (a := fun n => r n ^ 2) (Eventually.of_forall fun _ => rfl) hK
      (hsep' K hK) (hmeas' K hK)
      (fun s t => tendsto_cov_localCritClass_of_variogram P hΘ' hm hmint' hδ0 hmM hM2 hφ hvar hr
        hrφ (Eventually.of_forall fun _ => rfl) (hdriftΘ hΘ') K s t)
      (fun n x h => rfl) (measurable_restrictLInf_path hZm hZc hK).aemeasurable
      (exists_isCompact_le_map_restrictLInf_path hZm hZc hK)
      (fun k c => map_coordVec_map_restrictLInf_path hZ hZm hZc hK c)
  -- the estimator, modified off `Θ'`
  set θn' : ∀ n, (Fin n → 𝒳) → E := fun n x => if θn n x ∈ Θ' then θn n x else θ0
    with hθn'def
  have hθn'Θ : ∀ n x, θn' n x ∈ Θ' := fun n x => by
    by_cases h : θn n x ∈ Θ'
    · simp only [hθn'def, h, ite_true]
    · simpa only [hθn'def, h, ite_false] using hθ0'
  have hbad : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x, θn' n x ≠ θn n x →
      x ∈ {x | δ0 / 4 < |‖θn n x - θ0‖|} := by
    intro e he
    filter_upwards [hθnΘ] with n hn x hx
    have h1 : θn n x ∉ Θ' := fun h => hx (by simp only [hθn'def, h, ite_true])
    have h2 : θn n x ∉ Metric.ball θ0 (δ0 / 2) := fun h => h1 ⟨hn x, h⟩
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at h2
    show δ0 / 4 < |‖θn n x - θ0‖|
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith
  have hcons4 := hcons (δ0 / 4) (by positivity)
  have hnear' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ', (n : ℝ)⁻¹ * ∑ i, m (θn' n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0) := by
    intro ε hε
    have hsum := (hnear ε hε).add hcons4
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hbad 1 one_pos] with n hn
    refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
    obtain ⟨θ, hθ, hlt⟩ := hx
    by_cases he : θn' n x = θn n x
    · rw [he] at hlt
      exact Or.inl ⟨θ, hθ.1, hlt⟩
    · exact Or.inr (hn x he)
  have hrate' : MEstimators.BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n x => r n * ‖θn' n x - θ0‖ := by
    refine MEstimators.BoundedOuterProb.of_abs_le_mul hrate zero_le_one fun n x => ?_
    rw [one_mul]
    by_cases h : θn n x ∈ Θ'
    · simp only [hθn'def, h, ite_true, le_refl]
    · simp only [hθn'def, h, ite_false, sub_self, norm_zero, mul_zero, abs_zero]
      exact abs_nonneg _
  obtain ⟨hl, hlm, hlmax, hw⟩ :=
    ArgmaxMaximizer.exists_weakConv_argmax_of_rate_of_quadExpansion_of_gaussian
      (μ := fun n => Measure.pi fun _ : Fin n => P) (P := P') hΘ' hr
      (Mn := fun n x θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) (M := fun θ => ∫ z, m θ z ∂P) hexp
      (GK := GK) (fun K _ n x h => rfl) (G := fun ω h => Z h ω)
      (GK' := fun K ω => restrictLInf (hZc ω) K)
      (fun K hK ω h => restrictLInf_apply (hZc ω) hK h)
      (fun K hK => (measurable_restrictLInf_path hZm hZc hK).aemeasurable) hconv
      (θn := θn') (Eventually.of_forall hθn'Θ) hnear' hrate' hZ.isGaussianProcess
      (ae_of_all _ hZc) hGvar
  have hw' : WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θ0))
      atTop (P'.map hl) := by
    refine hw.of_distTendstoOuterProb fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcons4
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hbad 1 one_pos] with n hn
    refine measure_mono fun x hx => hn x fun he => ?_
    simp only [mem_ofPred_eq, he, dist_self] at hx
    linarith
  have huniq := GaussianArgmax.ae_eq_of_isMax_add' (X := Z) hZ.isGaussianProcess
    (fun h => 1 / 2 * V h h)
    (ae_of_all _ fun ω => (hZc ω).add (ArgmaxGaussian.continuous_half_quad V))
    (fun s t hst => hGvar s t hst)
  refine ⟨fun ω h => Z h ω + G ω 0, fun h => (hZm h).add (hGm 0), fun h => ?_,
    fun ω => (hZc ω).add continuous_const, hl, hlm, ?_, ?_, hw'⟩
  · filter_upwards [hZY h] with ω hω
    have e : Z h ω = G ω h - G ω 0 := hω
    show Z h ω + G ω 0 = G ω h
    rw [e]
    ring
  · filter_upwards [hlmax] with ω hω h
    have := hω h
    linarith
  · filter_upwards [huniq, hlmax] with ω hu hmx h hh
    exact hu h (hl ω) (fun t => by have := hh t; linarith) hmx

/-- At a point of maximum on a neighbourhood, a symmetric nonsingular `V` of a two-term expansion
is negative definite. -/
private theorem lud_neg_of_isMax {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {Mf : E → ℝ}
    {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |Mf (θ0 + k) - Mf θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    (hmax : ∀ θ ∈ Θ, Mf θ ≤ Mf θ0) (hsymm : ∀ h k, V h k = V k h)
    (hns : ∀ h, (∀ k, V h k = 0) → h = 0) : ∀ h, h ≠ 0 → V h h < 0 := by
  have hquad : ∀ (t : ℝ) (h : E), V (t • h) (t • h) = t ^ 2 * V h h := fun t h => by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hnsd : ∀ h, V h h ≤ 0 := by
    intro h
    by_contra hpos
    push Not at hpos
    obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.1 hΘ
    obtain ⟨δ, hδ, hδk⟩ := hexp (V h h / (4 * (‖h‖ ^ 2 + 1))) (by positivity)
    have hm : 0 < min δ ε0 := lt_min hδ hε0
    set t : ℝ := min δ ε0 / (2 * (‖h‖ + 1)) with htdef
    have ht : 0 < t := by positivity
    have hkn : ‖t • h‖ < min δ ε0 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, htdef, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg h]
    have hmem : θ0 + t • h ∈ Θ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hkn.trans_le (min_le_right _ _))
    have h1 := hδk (t • h) (hkn.trans_le (min_le_left _ _))
    have h2 := hmax _ hmem
    rw [hquad, norm_smul, Real.norm_of_nonneg ht.le] at h1
    have h3 := (abs_le.1 h1).1
    have ht2 : 0 < t ^ 2 := by positivity
    have key : 1 / 2 * V h h ≤ V h h / (4 * (‖h‖ ^ 2 + 1)) * ‖h‖ ^ 2 := by
      have : t ^ 2 * (1 / 2 * V h h) ≤ t ^ 2 * (V h h / (4 * (‖h‖ ^ 2 + 1)) * ‖h‖ ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left this ht2
    have : V h h / (4 * (‖h‖ ^ 2 + 1)) * ‖h‖ ^ 2 ≤ V h h / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ‖h‖]
    linarith
  intro h hh
  rcases (hnsd h).lt_or_eq with hlt | heq
  · exact hlt
  · refine absurd (hns h fun k => ?_) hh
    have key : ∀ t : ℝ, 2 * t * V h k + t ^ 2 * V k k ≤ 0 := fun t => by
      have := hnsd (h + t • k)
      simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul] at this
      rw [hsymm k h, heq] at this
      nlinarith [this]
    set a := V h k
    set b := V k k
    have hs : 0 < |b| + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (key (a / (|b| + 1))) (sq_nonneg (|b| + 1))
    have e : (|b| + 1) ^ 2 * (2 * (a / (|b| + 1)) * a + (a / (|b| + 1)) ^ 2 * b) =
        a ^ 2 * (2 * (|b| + 1) + b) := by
      field_simp
    rw [e, mul_zero] at h1
    have h3 : 0 ≤ 2 * (|b| + 1) + b - 2 := by linarith [neg_abs_le b, abs_nonneg b]
    have h4 : a ^ 2 ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg a) h3]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg a))

/-- **Theorem 3.2.10 (uniform entropy form), the book's second-order condition**: as
`exists_weakConv_argmax_of_normalizedLocalUniformEntropy`, with `θ₀` a point of maximum of
`θ ↦ Pm_θ` on `Θ` and `V` symmetric and nonsingular in place of negative definiteness. -/
theorem exists_weakConv_argmax_of_normalizedLocalUniformEntropy_of_isMaxOn [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {m : E → 𝒳 → ℝ} (hm : ∀ θ, Measurable (m θ))
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {δ0 : ℝ} (hδ0 : 0 < δ0) {M : ℝ → 𝒳 → ℝ} (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    {φ : ℝ → ℝ} (hφ : ∀ δ, 0 < δ → δ < δ0 → 0 < φ δ)
    (hMφ : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (φ δ))
    {α : ℝ} (hα : α < 2) (hφα : AntitoneOn (fun δ => φ δ / δ ^ α) (Ioo 0 δ0))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ => (∫ x, {u : ℝ | η * φ δ ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) (M δ x) ∂P) / φ δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * φ δ ^ 2)
    (hue : NormalizedLocalUniformEntropy m θ0 M δ0)
    (hpm : ∀ δ, 0 < δ → δ < δ0 → IsPointwiseMeasurable (MEstimators.critDiffClass m θ0 δ))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrφ : ∀ᶠ n in atTop, r n ^ 2 * φ (r n)⁻¹ = Real.sqrt n)
    (hsep : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K n) ∧ 𝓖.Countable ∧
        ∀ t, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K n t z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
      ∀ e : Fin n → Bool, Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (localCritClass Θ (fun n => r n ^ 2) r (fun _ => θ0) m K) n) δ) (x, e))
    (hmax : ∀ θ ∈ Θ, ∫ z, m θ z ∂P ≤ ∫ z, m θ0 z ∂P)
    {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |∫ z, m (θ0 + k) z ∂P - ∫ z, m θ0 z ∂P - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    (hsymm : ∀ h k, V h k = V k h) (hns : ∀ h, (∀ k, V h k = 0) → h = 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} (hGm : ∀ h, Measurable fun ω => G ω h)
    (hG : IsGaussianProcess (fun h ω => G ω h) P') (hGmean : ∀ h, ∫ ω, G ω h ∂P' = 0)
    (hvar : ∀ g h : E, Tendsto (fun δ => (∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P) /
      φ δ ^ 2) (𝓝[>] 0) (𝓝 (∫ ω, (G ω g - G ω h) ^ 2 ∂P')))
    (hGid : ∀ g h, (fun ω => G ω g) =ᵐ[P'] (fun ω => G ω h) → g = h)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hcons : MEstimators.TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n x => ‖θn n x - θ0‖) :
    ∃ G' : Ω' → E → ℝ, (∀ h, Measurable fun ω => G' ω h) ∧
      (∀ h, (fun ω => G' ω h) =ᵐ[P'] fun ω => G ω h) ∧ (∀ ω, Continuous (G' ω)) ∧
      ∃ hl : Ω' → E, Measurable hl ∧
        (∀ᵐ ω ∂P', ∀ h, G' ω h + 1 / 2 * V h h ≤ G' ω (hl ω) + 1 / 2 * V (hl ω) (hl ω)) ∧
        (∀ᵐ ω ∂P', ∀ h, (∀ h', G' ω h' + 1 / 2 * V h' h' ≤ G' ω h + 1 / 2 * V h h) →
          h = hl ω) ∧
        WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θ0))
          atTop (P'.map hl) :=
  exists_weakConv_argmax_of_normalizedLocalUniformEntropy P hΘ hm hmint hδ0 hMm hmM hφ hMφ hα
    hφα hLind hdisp hue hpm hr hrφ hsep hmeas hexp
    (lud_neg_of_isMax hΘ (Mf := fun θ => ∫ z, m θ z ∂P) hexp hmax hsymm hns) hGm hG hGmean hvar
    hGid hθnΘ hnear hcons

end Main

section GaussMean

open MEstimators

private theorem lud_one_le_gaussMeanRateConst : 1 ≤ gaussMeanRateConst := by
  unfold gaussMeanRateConst
  linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x : ℝ => |x| + 3) 2 (gaussianReal 0 1))]

private theorem lud_gm_tendsto_integral_sq_div (g h : ℝ) :
    Tendsto (fun δ : ℝ => (∫ x, (gaussMeanCrit (0 + δ • g) x - gaussMeanCrit (0 + δ • h) x) ^ 2
      ∂gaussianReal 0 1) / (gaussMeanRateConst * δ) ^ 2) (𝓝[>] 0)
      (𝓝 ((g - h) ^ 2 / gaussMeanRateConst ^ 2)) := by
  set C := gaussMeanRateConst with hCdef
  have hC : 0 < C := one_pos.trans_le lud_one_le_gaussMeanRateConst
  have hcont : Tendsto (fun δ : ℝ => ((g - h) ^ 2 + (δ * (g ^ 2 - h ^ 2) / 2) ^ 2) / C ^ 2)
      (𝓝[>] 0) (𝓝 ((g - h) ^ 2 / C ^ 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h1 : Continuous fun δ : ℝ => ((g - h) ^ 2 + (δ * (g ^ 2 - h ^ 2) / 2) ^ 2) / C ^ 2 := by
      fun_prop
    simpa using h1.tendsto 0
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := (show (0 : ℝ) < δ from hδ).ne'
  set b := δ ^ 2 * (g ^ 2 - h ^ 2) / 2 with hb
  have hpt : ∀ x : ℝ, (gaussMeanCrit (0 + δ • g) x - gaussMeanCrit (0 + δ • h) x) ^ 2 =
      (δ * (g - h)) ^ 2 * x ^ 2 - 2 * (δ * (g - h)) * b * x + b ^ 2 := fun x => by
    simp only [gaussMeanCrit, zero_add, smul_eq_mul, hb]
    ring
  simp_rw [hpt]
  have hi2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    gaussMean_memLp_two_id.integrable_sq
  have i1 : Integrable (fun x : ℝ => (δ * (g - h)) ^ 2 * x ^ 2 - 2 * (δ * (g - h)) * b * x)
      (gaussianReal 0 1) :=
    (hi2.const_mul _).sub (gaussMean_integrable_id.const_mul _)
  have i2 : Integrable (fun x : ℝ => 2 * (δ * (g - h)) * b * x) (gaussianReal 0 1) :=
    gaussMean_integrable_id.const_mul _
  rw [integral_add i1 (integrable_const _), integral_sub (hi2.const_mul _) i2,
    integral_const_mul, integral_const_mul, gaussMean_integral_sq, integral_id_gaussianReal,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, sub_zero, mul_one, hb]
  field_simp

private theorem lud_gm_antitoneOn_div_rpow :
    AntitoneOn (fun δ => gaussMeanRateConst * δ / δ ^ (1 : ℝ)) (Ioo 0 3) := by
  have e : ∀ δ ∈ Ioo (0 : ℝ) 3, gaussMeanRateConst * δ / δ ^ (1 : ℝ) = gaussMeanRateConst :=
    fun δ hδ => by rw [Real.rpow_one, mul_div_assoc, div_self hδ.1.ne', mul_one]
  intro x hx y hy _
  simp only
  rw [e x hx, e y hy]

private theorem lud_gm_eLpNorm_envelope_le {δ : ℝ} (hδ : 0 < δ) :
    eLpNorm (δ • fun x : ℝ => |x| + 3) 2 (gaussianReal 0 1) ≤
      ENNReal.ofReal (gaussMeanRateConst * δ) := by
  refine (eLpNorm_smul_envelope_le _ gaussMean_memLp_lipEnvelope hδ.le).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hδ.le))
  rw [gaussMeanRateConst]
  linarith

private theorem lud_gm_tendsto_lindeberg (η : ℝ) (hη : 0 < η) :
    Tendsto (fun δ => (∫ x, {u : ℝ | η * (gaussMeanRateConst * δ) ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) ((δ • fun x : ℝ => |x| + 3) x) ∂gaussianReal 0 1) /
        (gaussMeanRateConst * δ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  set C := gaussMeanRateConst with hCdef
  have hC : 0 < C := one_pos.trans_le lud_one_le_gaussMeanRateConst
  have h := (tendsto_lindeberg_smul gaussMean_measurable_lipEnvelope gaussMean_memLp_lipEnvelope
    (η * C ^ 2) (by positivity)).div_const (C ^ 2)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : (δ : ℝ) ≠ 0 := ne_of_gt hδ
  have e : η * (C * δ) ^ 2 / δ ^ 2 = η * C ^ 2 := by field_simp
  simp only [e]
  rw [div_div, mul_pow, mul_comm (δ ^ 2)]

private theorem lud_gm_disp (K γ : ℝ) (hγ : 0 < γ) :
    ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : ℝ, ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
      ∫ x, (gaussMeanCrit (0 + δ • g) x - gaussMeanCrit (0 + δ • h) x) ^ 2 ∂gaussianReal 0 1 ≤
        γ * (gaussMeanRateConst * δ) ^ 2 := by
  have hC1 : 1 ≤ gaussMeanRateConst := lud_one_le_gaussMeanRateConst
  obtain ⟨ε, hε, δ1, hδ1, h⟩ := integral_sq_sub_le_of_lipschitz (E := ℝ) (θ0 := 0)
    (by norm_num : (0 : ℝ) < 3) gaussMean_memLp_lipEnvelope abs_gaussMeanCrit_sub_le_lipschitz
    K γ hγ
  refine ⟨ε, hε, δ1, hδ1, fun δ hδ hδ1' g h' hg hh hgh =>
    (h δ hδ hδ1' g h' hg hh hgh).trans (mul_le_mul_of_nonneg_left ?_ hγ.le)⟩
  rw [mul_pow]
  have : 1 ≤ gaussMeanRateConst ^ 2 := one_le_pow₀ hC1
  nlinarith [sq_nonneg δ]

private theorem lud_gm_continuous_param (z : ℝ) : Continuous fun θ : ℝ => gaussMeanCrit θ z := by
  unfold gaussMeanCrit
  fun_prop

/-- The classes `𝓜_δ = {m_θ − m₀ : |θ| < δ}` of the Gaussian mean model with envelopes
`δ(|x| + 3)` are VC-type with constants `(6, 1)` for `0 < δ < 3`. -/
private theorem lud_gm_isVCType_critDiffClass {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ < 3) :
    SupremumCoupling.IsVCType (critDiffClass gaussMeanCrit 0 δ) (δ • fun x : ℝ => |x| + 3) 6 1 := by
  have h := isVCType_of_lipschitz_param (d := 1) (Θ := {θ : Fin 1 → ℝ | ‖θ‖ < δ}) (θ₀ := 0)
    (R := δ) (fun θ hθ => by rw [sub_zero]; exact le_of_lt hθ)
    (f := fun θ z => gaussMeanCrit (θ 0) z - gaussMeanCrit 0 z)
    (fun θ _ => (gaussMean_measurable _).sub (gaussMean_measurable _))
    (F := fun x : ℝ => |x| + 3) gaussMean_measurable_lipEnvelope
    (fun θ hθ θ' hθ' x => ?_) (G := δ • fun x : ℝ => |x| + 3)
    (gaussMean_measurable_lipEnvelope.const_smul δ) (fun x => ?_)
  · rw [Nat.cast_one] at h
    refine h.mono ?_
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨fun _ => θ, ?_, rfl⟩
    show ‖fun _ : Fin 1 => θ‖ < δ
    rw [pi_norm_const]
    simpa using hθ
  · have h0 : ∀ θ : Fin 1 → ℝ, ‖θ‖ < δ → ‖θ 0 - 0‖ < 3 := fun θ hθ => by
      rw [sub_zero]
      exact ((norm_le_pi_norm θ 0).trans_lt hθ).trans hδ3
    have h1 := abs_gaussMeanCrit_sub_le_lipschitz (θ 0) (θ' 0) (h0 θ hθ) (h0 θ' hθ') x
    have h2 : ‖θ 0 - θ' 0‖ ≤ ‖θ - θ'‖ := norm_le_pi_norm (θ - θ') 0
    have h3 : 0 ≤ |x| + 3 := by positivity
    calc |gaussMeanCrit (θ 0) x - gaussMeanCrit 0 x - (gaussMeanCrit (θ' 0) x -
          gaussMeanCrit 0 x)| = |gaussMeanCrit (θ 0) x - gaussMeanCrit (θ' 0) x| := by ring_nf
      _ ≤ (|x| + 3) * ‖θ 0 - θ' 0‖ := h1
      _ ≤ ‖θ - θ'‖ * (|x| + 3) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right h2 h3
  · show δ * |(|x| + 3)| ≤ |δ * (|x| + 3)|
    rw [abs_mul, abs_of_pos hδ]

/-- (3.2.8) in the Gaussian mean model, with envelopes `M_δ = δ(|x| + 3)`, `δ₀ = 3`. -/
private theorem lud_gm_normalizedLocalUniformEntropy :
    NormalizedLocalUniformEntropy gaussMeanCrit 0 (fun δ => δ • fun x : ℝ => |x| + 3) 3 :=
  normalizedLocalUniformEntropy_of_isVCType (A := 6) (v := 1) (by norm_num) zero_le_one
    fun _ hδ hδ3 => lud_gm_isVCType_critDiffClass hδ hδ3

private theorem lud_gm_tendsto_rate :
    Tendsto (fun n : ℕ => Real.sqrt n / gaussMeanRateConst) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (one_pos.trans_le lud_one_le_gaussMeanRateConst)

private theorem lud_gm_rate_eq : ∀ᶠ n : ℕ in atTop,
    (Real.sqrt n / gaussMeanRateConst) ^ 2 *
      (gaussMeanRateConst * (Real.sqrt n / gaussMeanRateConst)⁻¹) = Real.sqrt n := by
  have hC : 0 < gaussMeanRateConst := one_pos.trans_le lud_one_le_gaussMeanRateConst
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  field_simp

private theorem lud_gm_isGaussianProcess (C : ℝ) :
    IsGaussianProcess (fun (h : ℝ) (ω : ℝ) => h * ω / C) (gaussianReal 0 1) where
  hasGaussianLaw I := by
    have h : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.hasGaussianLaw_id
    convert h.map (ContinuousLinearMap.pi fun (i : I) =>
      ((i : ℝ) / C) • ContinuousLinearMap.id ℝ ℝ) using 1
    ext ω i
    simp only [Finset.restrict, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, Function.comp_apply]
    ring

private theorem lud_gm_integral_sq_line (g h : ℝ) :
    ∫ ω, (g * ω / gaussMeanRateConst - h * ω / gaussMeanRateConst) ^ 2 ∂gaussianReal 0 1 =
      (g - h) ^ 2 / gaussMeanRateConst ^ 2 := by
  have e : ∀ ω : ℝ, (g * ω / gaussMeanRateConst - h * ω / gaussMeanRateConst) ^ 2 =
      ((g - h) ^ 2 / gaussMeanRateConst ^ 2) * ω ^ 2 := fun ω => by ring
  simp_rw [e]
  rw [integral_const_mul, gaussMean_integral_sq, mul_one]

/-- **Non-vacuity of Theorem 3.2.10 (uniform entropy form)**: in the Gaussian mean model
`m_θ(x) = θx − θ²/2` under `N(0, 1)` (`MEstimators.gaussMeanCrit`), with `M_δ = δ(|x| + 3)`,
`φ(δ) = Cδ` (`C = gaussMeanRateConst`), `α = 1`, `rₙ = √n/C`, `V(h, k) = −hk`, `G(h) = hZ/C`
with `Z ~ N(0, 1)` and `θ̂ₙ` the sample mean (`MEstimators.piMean`), every hypothesis of
`exists_weakConv_argmax_of_normalizedLocalUniformEntropy_of_isMaxOn` is discharged: (3.2.8)
because the classes `𝓜_δ` are VC-type with constants independent of `δ`
(`normalizedLocalUniformEntropy_of_isVCType`), and the three measurability conditions because
`θ ↦ m_θ(x)` is continuous (`isPointwiseMeasurable_critDiffClass_of_continuousOn`,
`eventually_separable_localCritClass_of_continuousOn`,
`eventually_measurable_signedSup_localCritClass_of_continuousOn`). -/
theorem gaussMean_exists_weakConv_argmax_of_normalizedLocalUniformEntropy :
    ∃ hl : ℝ → ℝ, Measurable hl ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (fun n y => (Real.sqrt n / gaussMeanRateConst) • (piMean n y - 0)) atTop
        ((gaussianReal 0 1).map hl) := by
  set C := gaussMeanRateConst with hCdef
  have hC : 0 < C := one_pos.trans_le lud_one_le_gaussMeanRateConst
  have hcrit : ∀ z, ContinuousOn (fun θ => gaussMeanCrit θ z) univ := fun z =>
    (lud_gm_continuous_param z).continuousOn
  obtain ⟨-, -, -, -, hl, hlm, -, -, hw⟩ :=
    exists_weakConv_argmax_of_normalizedLocalUniformEntropy_of_isMaxOn (gaussianReal 0 1)
    (Θ := univ) (θ0 := 0) univ_mem gaussMean_measurable (fun θ _ => gaussMean_integrable θ)
    (δ0 := 3) (by norm_num) (M := fun δ => δ • fun x : ℝ => |x| + 3)
    (fun δ _ _ => gaussMean_measurable_lipEnvelope.const_smul δ)
    (fun δ _ hδ θ hθ x => abs_sub_le_smul_of_lipschitz (fun x => by positivity)
      abs_gaussMeanCrit_sub_le_lipschitz hδ.le θ hθ x)
    (φ := fun δ => C * δ) (fun δ hδ _ => mul_pos hC hδ)
    (fun δ hδ _ => lud_gm_eLpNorm_envelope_le hδ) (α := 1) (by norm_num)
    lud_gm_antitoneOn_div_rpow lud_gm_tendsto_lindeberg lud_gm_disp
    lud_gm_normalizedLocalUniformEntropy
    (fun _ _ _ => isPointwiseMeasurable_critDiffClass_of_continuousOn gaussMean_measurable hcrit
      (subset_univ _))
    (r := fun n : ℕ => Real.sqrt n / C) lud_gm_tendsto_rate lud_gm_rate_eq
    (fun K hK => eventually_separable_localCritClass_of_continuousOn univ_mem hcrit _
      lud_gm_tendsto_rate hK)
    (fun K hK => eventually_measurable_signedSup_localCritClass_of_continuousOn univ_mem
      gaussMean_measurable hcrit _ lud_gm_tendsto_rate hK)
    (fun θ _ => by
      rw [integral_gaussMeanCrit, integral_gaussMeanCrit]
      nlinarith [sq_nonneg θ])
    (V := -ContinuousLinearMap.mul ℝ ℝ) (fun η hη => ⟨1, one_pos, fun k _ => by
      simp only [integral_gaussMeanCrit, zero_add, neg_apply,
        ContinuousLinearMap.mul_apply']
      have e : -(k ^ 2 / 2) - -((0 : ℝ) ^ 2 / 2) - 1 / 2 * -(k * k) = 0 := by ring
      rw [e, abs_zero]
      positivity⟩)
    (fun h k => by
      simp only [neg_apply, ContinuousLinearMap.mul_apply']
      ring)
    (fun h hh => by
      have := hh 1
      simp only [neg_apply, ContinuousLinearMap.mul_apply', mul_one,
        neg_eq_zero] at this
      exact this)
    (P' := gaussianReal 0 1) (G := fun ω h => h * ω / C)
    (fun h => (measurable_const.mul measurable_id).div_const C) (lud_gm_isGaussianProcess C)
    (fun h => by
      show ∫ ω, h * ω / C ∂gaussianReal 0 1 = 0
      rw [integral_div, integral_const_mul, integral_id_gaussianReal, mul_zero, zero_div])
    (fun g h => by
      rw [lud_gm_integral_sq_line g h]
      exact lud_gm_tendsto_integral_sq_div g h)
    (fun g h hgh => by
      have h0 : ∫ ω, (g * ω / C - h * ω / C) ^ 2 ∂gaussianReal 0 1 = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
          filter_upwards [hgh] with ω hω
          show (g * ω / C - h * ω / C) ^ 2 = 0
          rw [hω, sub_self]
          ring)]
        simp
      rw [lud_gm_integral_sq_line g h] at h0
      have : (g - h) ^ 2 = 0 := by
        rcases div_eq_zero_iff.1 h0 with h1 | h1
        · exact h1
        · exact absurd h1 (pow_ne_zero 2 hC.ne')
      linarith [pow_eq_zero_iff two_ne_zero |>.1 this])
    (θn := fun n y => piMean n y) (Eventually.of_forall fun _ _ => mem_univ _)
    (fun ε hε => by
      refine (gaussMean_near_pi (ε * C ^ 2) (by positivity)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      have e : ε * C ^ 2 / n = ε / (Real.sqrt n / C) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        field_simp
      simp only [e])
    (tendstoZero_of_boundedOuterProb_mul (r := fun n : ℕ => Real.sqrt n)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      (fun _ _ => norm_nonneg _) boundedOuterProb_sqrt_mul_piMean)
  exact ⟨hl, hlm, hw⟩

end GaussMean

end EmpiricalProcess
