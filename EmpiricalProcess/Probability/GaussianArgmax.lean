/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Unique maximizers of Gaussian processes

van der Vaart and Wellner (2023), §A.2.4, **Proposition A.2.25** (p. 616, proof pp. 616–617): a
Gaussian process with continuous sample paths, indexed by a separable metric space, with
`var(X_s − X_t) ≠ 0` for `s ≠ t`, has almost every sample path achieving its supremum at most at
one point. The book uses it in Theorem 3.2.10 (p. 401, "By Proposition A.2.25, almost all sample
paths of this process attain their supremum at a unique point").

## Main declarations

* `subsingleton_setOf_sSup_eq`: the deterministic core of the book's last step. If
  `β ≤ a` on `U` and `β ≥ b > a` on `V`, then for a fixed `α` the set of `x` at which
  `sup_U (α + βx) = sup_V (α + βx)` (both finite) has at most one point.
* `measure_sSup_eq_eq_zero`: for a Gaussian process `X`, a point `s` with `var X_s ≠ 0`, the
  regression coefficient `β(t) = cov(X_t, X_s) / var X_s`, countably many indices and sets
  `U`, `V` on which `β` is strictly separated, `P(sup_U (X + q) = sup_V (X + q) < ∞) = 0`
  (independence of `X_s` from `X − βX_s` and the absence of atoms of a nondegenerate Gaussian).
* `ae_eq_of_isMax_add`: **Proposition A.2.25, general form**: for any (not necessarily centred)
  Gaussian process `X` on a second-countable space, any deterministic drift `q` with
  `t ↦ X_t + q(t)` almost surely continuous, continuous covariance and nondegenerate increments,
  almost every path of `X + q` has at most one point of maximum.
* `ae_eq_of_isMax`: the book's statement (`q = 0`).
* `ae_upperSemicontinuous_and_lt_of_isMax`: the form of the uniqueness hypothesis `hpath` of
  `Statistics/ArgmaxLimits.lean` from an almost sure maximizer. Its use in Theorem 3.2.10 and the
  other argmax-limit theorems is in `Statistics/ArgmaxGaussian.lean`.
* `ae_eq_of_isMax_add'`, `ae_eq_of_isMax'`, `ae_upperSemicontinuous_and_lt_of_isMax'` (in
  `Probability/GaussianLimits.lean`): the three results above without the covariance hypothesis
  `hcov`, which is derived there from almost sure continuity of the paths.

## Generality and deviations (the library's own conventions)

* The index space is any second-countable topological space (the book: a separable metric
  space, which is second countable; every finite-dimensional normed space is). No Hausdorff or
  metric assumption is used; the nondegeneracy `var(X_s − X_t) ≠ 0` separates points.
* A deterministic drift `q` is allowed (no continuity of `q` alone is required, only almost sure
  continuity of `X + q`); `q = 0` is the book. The process need not be centred (as in the book,
  which does not assume a zero mean).
* The nondegeneracy is the book's `var(X_s − X_t) ≠ 0`. For a zero-mean process it is
  equivalent to "`X_s = X_t` almost surely only if `s = t`" (the form used in Theorem 3.2.10,
  p. 401); for a non-centred process it is stronger than that.
* Sample paths are continuous only almost surely.
* The book's conclusion "almost every sample path achieves its supremum at most at one point" is
  stated as: almost surely, any two points of maximum of the path coincide.
* **Gap in the book's proof.** The book asserts "The function `β` is continuous by assumption"
  (p. 616) without proof. In this file continuity of `t ↦ cov(X_t, X_s)` is kept as the
  hypothesis `hcov`. It follows from almost sure continuity of the sample paths (of `X`, or of
  `X + q` with a deterministic `q`) on any sequential space: this is
  `GaussianLimits.continuous_covariance_of_ae_continuous_add` (`Probability/GaussianLimits.lean`),
  where the primed versions without `hcov` are stated. In Theorem 3.2.10 it also follows from
  the book's `L²`-continuity condition (the second display of (3.2.11), p. 400).
* The book's reduction to a countable base and its conditional-probability step
  `E_Y P(· | Y)` are carried out through suprema over a countable dense set and the product form
  of the joint law of `(X − βX_s, X_s)` (Fubini), as the book's argument requires.

## Not formalized

* Existence and measurability of a maximizer: in `ae_upperSemicontinuous_and_lt_of_isMax` the
  maximizer `hl` is an input, required only to be a maximizer almost surely. For the argmax
  limits of Theorem 3.2.10 a measurable, tight maximizer is constructed in
  `Statistics/ArgmaxMaximizer.lean` from the tightness of the estimators and the almost sure
  uniqueness (`ArgmaxMaximizer.exists_measurable_isMax`,
  `ArgmaxMaximizer.measure_not_exists_isMax_mem_le`).
-/

namespace EmpiricalProcess

namespace GaussianArgmax

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### The deterministic core -/

/-- **Deterministic core of Proposition A.2.25** (p. 617, "The two functions in this equality are
convex with slopes … strictly separated. Therefore they can be equal at most at one point"). If
`β ≤ a` on `U`, `b ≤ β` on `V` with `a < b`, and `U`, `V` are nonempty, then the set of `x` for
which both suprema of `α + βx` over `U` and over `V` are finite and equal has at most one point.
No convexity is used: `x ↦ sup_V (α + βx) − sup_U (α + βx)` is strictly increasing where
finite. -/
theorem subsingleton_setOf_sSup_eq {ι : Type*} (α β : ι → ℝ) {U V : Set ι} (hU : U.Nonempty)
    (hV : V.Nonempty) {a b : ℝ} (hab : a < b) (hβU : ∀ i ∈ U, β i ≤ a)
    (hβV : ∀ i ∈ V, b ≤ β i) :
    {x : ℝ | BddAbove ((fun i => α i + β i * x) '' U) ∧
      BddAbove ((fun i => α i + β i * x) '' V) ∧
      sSup ((fun i => α i + β i * x) '' U) = sSup ((fun i => α i + β i * x) '' V)}.Subsingleton
    := by
  have key : ∀ x x' : ℝ, x < x' →
      (BddAbove ((fun i => α i + β i * x) '' U) ∧ BddAbove ((fun i => α i + β i * x) '' V) ∧
        sSup ((fun i => α i + β i * x) '' U) = sSup ((fun i => α i + β i * x) '' V)) →
      (BddAbove ((fun i => α i + β i * x') '' U) ∧ BddAbove ((fun i => α i + β i * x') '' V) ∧
        sSup ((fun i => α i + β i * x') '' U) = sSup ((fun i => α i + β i * x') '' V)) →
      False := by
    intro x x' hxx' hx hx'
    have hd : 0 < x' - x := sub_pos.2 hxx'
    have h1 : sSup ((fun i => α i + β i * x) '' V) ≤
        sSup ((fun i => α i + β i * x') '' V) - b * (x' - x) := by
      refine csSup_le (hV.image _) ?_
      rintro _ ⟨i, hi, rfl⟩
      have hle := le_csSup hx'.2.1 ⟨i, hi, rfl⟩
      have hb := mul_le_mul_of_nonneg_right (hβV i hi) hd.le
      simp only at hle ⊢
      nlinarith
    have h2 : sSup ((fun i => α i + β i * x') '' U) ≤
        sSup ((fun i => α i + β i * x) '' U) + a * (x' - x) := by
      refine csSup_le (hU.image _) ?_
      rintro _ ⟨i, hi, rfl⟩
      have hle := le_csSup hx.1 ⟨i, hi, rfl⟩
      have ha := mul_le_mul_of_nonneg_right (hβU i hi) hd.le
      simp only at hle ⊢
      nlinarith
    have h3 : 0 < (b - a) * (x' - x) := mul_pos (sub_pos.2 hab) hd
    linarith [hx.2.2, hx'.2.2]
  intro x hx x' hx'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key x x' h hx hx'
  · exact key x' x h hx' hx

/-! ### Measurability of the events -/

/-- Boundedness above of a countable family of measurable functions is a measurable event. -/
theorem measurableSet_setOf_bddAbove_image {D γ : Type*} [Countable D] [MeasurableSpace γ]
    {g : γ → D → ℝ} (hg : ∀ d, Measurable fun p => g p d) (U : Set D) :
    MeasurableSet {p | BddAbove (g p '' U)} := by
  have : {p | BddAbove (g p '' U)} = ⋃ n : ℕ, ⋂ d ∈ U, {p | g p d ≤ n} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨M, hM⟩
      obtain ⟨n, hn⟩ := exists_nat_ge M
      exact ⟨n, fun d hd => (hM ⟨d, hd, rfl⟩).trans hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by rintro _ ⟨d, hd, rfl⟩; exact hn d hd⟩
  rw [this]
  exact MeasurableSet.iUnion fun n => MeasurableSet.biInter U.to_countable
    fun d _ => measurableSet_le (hg d) measurable_const

/-- The supremum (in `ℝ`, with Mathlib's junk value when unbounded) of a countable family of
measurable functions is measurable. -/
theorem measurable_sSup_image {D γ : Type*} [Countable D] [MeasurableSpace γ]
    {g : γ → D → ℝ} (hg : ∀ d, Measurable fun p => g p d) (U : Set D) :
    Measurable fun p => sSup (g p '' U) := by
  have : (fun p => sSup (g p '' U)) = fun p => ⨆ d : U, g p d := by
    funext p
    rw [Set.image_eq_range]
    rfl
  rw [this]
  exact Measurable.iSup fun d => hg d

/-! ### The probabilistic step -/

/-- A real random variable with variance zero is uncorrelated with every square-integrable
one (the step "this variance can then not be zero" of the proof of Proposition A.2.25, p. 616). -/
theorem covariance_eq_zero_of_variance_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : Ω → ℝ} (hZ : MemLp Z 2 P)
    (h : Var[Z; P] = 0) : cov[Z, W; P] = 0 := by
  have hae := ae_eq_integral_of_variance_eq_zero hZ h
  rw [covariance]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  simp [hω]

variable {T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The probabilistic step of Proposition A.2.25** (p. 617). Let `X` be a Gaussian process,
`s` an index with `var X_s ≠ 0` and `β(t) = cov(X_t, X_s) / var X_s`. For countably many indices
`ι : D → T`, a drift `q`, and nonempty `U, V ⊆ D` with `β ∘ ι ≤ a` on `U` and `β ∘ ι ≥ b` on `V`,
`a < b`, the event that `sup_U (X + q)` and `sup_V (X + q)` are finite and equal is null. The
process `Y = X − βX_s` is independent of `X_s` (Mathlib's
`IsGaussianProcess.indepFun_of_covariance_eq_zero`), so the probability is
`∫ P(X_s ∈ S(Y)) dP_Y` with `S(Y)` at most a point (`subsingleton_setOf_sSup_eq`), and the law of
`X_s` has no atoms. -/
theorem measure_sSup_eq_eq_zero {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {D : Type*}
    [Countable D] (ι : D → T) (q : D → ℝ) {s : T} (hs : Var[X s; P] ≠ 0) {U V : Set D}
    (hU : U.Nonempty) (hV : V.Nonempty) {a b : ℝ} (hab : a < b)
    (hβU : ∀ d ∈ U, cov[X (ι d), X s; P] / Var[X s; P] ≤ a)
    (hβV : ∀ d ∈ V, b ≤ cov[X (ι d), X s; P] / Var[X s; P]) :
    P {ω | BddAbove ((fun d => X (ι d) ω + q d) '' U) ∧
      BddAbove ((fun d => X (ι d) ω + q d) '' V) ∧
      sSup ((fun d => X (ι d) ω + q d) '' U) = sSup ((fun d => X (ι d) ω + q d) '' V)} = 0 := by
  classical
  have := hX.isProbabilityMeasure
  set v := Var[X s; P] with hv
  set β : D → ℝ := fun d => cov[X (ι d), X s; P] / v with hβ
  let Y : D → Ω → ℝ := fun d ω => X (ι d) ω - β d * X s ω
  -- joint Gaussianity of `(X_s, Y)`
  have hZ : IsGaussianProcess (Sum.elim (fun _ : Unit => X s) Y) P := by
    refine hX.of_isGaussianProcess fun i => ?_
    rcases i with u | d
    · refine ⟨{s}, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({s} : Finset T) => ℝ)
        ⟨s, by simp⟩, fun ω => ?_⟩
      simp
    · refine ⟨{s, ι d}, ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({s, ι d} : Finset T) => ℝ) ⟨ι d, by simp⟩ -
        β d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({s, ι d} : Finset T) => ℝ)
          ⟨s, by simp⟩, fun ω => ?_⟩
      simp [Y]
  have mXs : AEMeasurable (X s) P := hX.aemeasurable s
  have mY : ∀ d, AEMeasurable (Y d) P := fun d =>
    (hX.aemeasurable _).sub (mXs.const_mul _)
  have hL2 : ∀ t, MemLp (X t) 2 P := fun t => (hX.hasGaussianLaw_eval t).memLp_two
  have hcov0 : ∀ (_ : Unit) d, cov[X s, Y d; P] = 0 := by
    intro _ d
    have h1 : cov[X s, Y d; P] = cov[X s, X (ι d); P] - β d * cov[X s, X s; P] := by
      simp only [Y]
      rw [covariance_fun_sub_right (hL2 s) (hL2 _) ((hL2 s).const_mul _),
        covariance_const_mul_right]
    rw [h1, covariance_self mXs, covariance_comm]
    simp only [β]
    rw [div_mul_cancel₀ _ hs, sub_self]
  have hind := hZ.indepFun_of_covariance_eq_zero (X := fun _ : Unit => X s) (Y := Y)
    (fun _ => mXs) mY hcov0
  have hind' : IndepFun (fun ω d => Y d ω) (X s) P := by
    have := hind.comp (φ := fun f : Unit → ℝ => f ()) (ψ := id)
      (show Measurable fun f : Unit → ℝ => f () from measurable_pi_apply ())
      measurable_id
    exact this.symm
  have mYp : AEMeasurable (fun ω d => Y d ω) P := aemeasurable_pi_iff.2 mY
  -- the set `A` of pairs `(y, x)`
  let g : (D → ℝ) × ℝ → D → ℝ := fun p d => (p.1 d + q d) + β d * p.2
  have hg : ∀ d, Measurable fun p => g p d := fun d =>
    (((measurable_pi_apply d).comp measurable_fst).add_const _).add
      (measurable_const.mul measurable_snd)
  let A : Set ((D → ℝ) × ℝ) := {p | BddAbove (g p '' U) ∧ BddAbove (g p '' V) ∧
    sSup (g p '' U) = sSup (g p '' V)}
  have hA : MeasurableSet A :=
    (measurableSet_setOf_bddAbove_image hg U).inter
      ((measurableSet_setOf_bddAbove_image hg V).inter
        (measurableSet_eq_fun (measurable_sSup_image hg U) (measurable_sSup_image hg V)))
  have hset : {ω | BddAbove ((fun d => X (ι d) ω + q d) '' U) ∧
      BddAbove ((fun d => X (ι d) ω + q d) '' V) ∧
      sSup ((fun d => X (ι d) ω + q d) '' U) = sSup ((fun d => X (ι d) ω + q d) '' V)} =
      (fun ω => ((fun d => Y d ω), X s ω)) ⁻¹' A := by
    have hfun : ∀ ω, (fun d => X (ι d) ω + q d) = g ((fun d => Y d ω), X s ω) := by
      intro ω
      funext d
      simp only [g, Y]
      ring
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, A, hfun ω]
  rw [hset, ← Measure.map_apply_of_aemeasurable (mYp.prodMk mXs) hA,
    (indepFun_iff_map_prod_eq_prod_map_map mYp mXs).1 hind', Measure.measure_prod_null hA]
  refine Eventually.of_forall fun y => ?_
  have hsub : (Prod.mk y ⁻¹' A).Subsingleton := by
    have hUV := subsingleton_setOf_sSup_eq (fun d => y d + q d) β hU hV hab hβU hβV
    intro x hx x' hx'
    exact hUV hx hx'
  have hvpos : 0 < v := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hs)
  rw [(hX.hasGaussianLaw_eval s).map_eq_gaussianReal]
  have hac := gaussianReal_absolutelyContinuous P[X s] (v := Var[X s; P].toNNReal)
    (by simpa [Real.toNNReal_eq_zero, not_le] using hvpos)
  exact hac (hsub.measure_zero _)

/-! ### Choice of the conditioning point -/

/-- The first step of the proof of Proposition A.2.25 (p. 616): for `t₀ ≠ t₁` with
`var(X_{t₀} − X_{t₁}) ≠ 0` one of the two points `s` has `var X_s ≠ 0` and separates `t₀` and
`t₁` through `β_s(t) = cov(X_t, X_s) / var X_s`. -/
theorem exists_variance_ne_zero_and_ne {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    {t₀ t₁ : T} (h : Var[X t₀ - X t₁; P] ≠ 0) :
    ∃ s, Var[X s; P] ≠ 0 ∧
      cov[X t₀, X s; P] / Var[X s; P] ≠ cov[X t₁, X s; P] / Var[X s; P] := by
  have := hX.isProbabilityMeasure
  have hL2 : ∀ t, MemLp (X t) 2 P := fun t => (hX.hasGaussianLaw_eval t).memLp_two
  rw [variance_sub (hL2 t₀) (hL2 t₁)] at h
  set v0 := Var[X t₀; P]
  set v1 := Var[X t₁; P]
  set c := cov[X t₀, X t₁; P] with hc
  have hself0 : cov[X t₀, X t₀; P] = v0 := covariance_self (hX.aemeasurable t₀)
  have hself1 : cov[X t₁, X t₁; P] = v1 := covariance_self (hX.aemeasurable t₁)
  have hc' : cov[X t₁, X t₀; P] = c := covariance_comm _ _
  by_cases h0 : v0 ≠ 0 ∧ c ≠ v0
  · refine ⟨t₀, h0.1, ?_⟩
    rw [hself0, hc', div_self h0.1]
    intro heq
    exact h0.2 ((div_eq_one_iff_eq h0.1).1 heq.symm)
  by_cases h1 : v1 ≠ 0 ∧ c ≠ v1
  · refine ⟨t₁, h1.1, ?_⟩
    rw [hself1, div_self h1.1]
    intro heq
    exact h1.2 ((div_eq_one_iff_eq h1.1).1 heq)
  exfalso
  have e0 : c = v0 := by
    by_contra hne
    have hv0 : v0 = 0 := by
      by_contra hv0
      exact h0 ⟨hv0, hne⟩
    exact hne (by rw [hv0]; exact covariance_eq_zero_of_variance_eq_zero (hL2 t₀) hv0)
  have e1 : c = v1 := by
    by_contra hne
    have hv1 : v1 = 0 := by
      by_contra hv1
      exact h1 ⟨hv1, hne⟩
    exact hne (by rw [hv1, ← hc']; exact covariance_eq_zero_of_variance_eq_zero (hL2 t₁) hv1)
  exact h (by rw [← e0, ← e1]; ring)

/-! ### Proposition A.2.25 -/

/-- The supremum of a continuous function over the trace `U ∩ D` of an open set on a dense set
equals its global maximum when that maximum is attained in `U`. -/
theorem bddAbove_and_sSup_eq_of_isMax {f : T → ℝ} [TopologicalSpace T] (hf : Continuous f)
    {D : Set T} (hD : Dense D) {U : Set T} (hU : IsOpen U) {t₀ : T} (ht₀ : t₀ ∈ U)
    (hmax : ∀ t, f t ≤ f t₀) :
    BddAbove ((fun d : D => f d) '' {d | (d : T) ∈ U}) ∧
      sSup ((fun d : D => f d) '' {d | (d : T) ∈ U}) = f t₀ := by
  set S := (fun d : D => f d) '' {d | (d : T) ∈ U}
  have hub : f t₀ ∈ upperBounds S := by
    rintro _ ⟨d, _, rfl⟩
    exact hmax d
  have hcl : f t₀ ∈ closure S := by
    rw [mem_closure_iff_nhds]
    intro W hW
    have hW' : f ⁻¹' W ∩ U ∈ 𝓝 t₀ :=
      Filter.inter_mem (hf.continuousAt hW) (hU.mem_nhds ht₀)
    obtain ⟨d, hdD, hdW, hdU⟩ := hD.inter_nhds_nonempty hW'
    exact ⟨f d, hdW, ⟨d, hdD⟩, hdU, rfl⟩
  have hlub := isLUB_of_mem_closure hub hcl
  have hne : S.Nonempty := by
    obtain ⟨d, hdU, hdD⟩ := hD.inter_open_nonempty U hU ⟨t₀, ht₀⟩
    exact ⟨f d, ⟨d, hdD⟩, hdU, rfl⟩
  exact ⟨⟨f t₀, hub⟩, hlub.csSup_eq hne⟩

/-- **Proposition A.2.25, general form** (p. 616). Let `X` be a Gaussian process (Mathlib's
`IsGaussianProcess`, not necessarily centred) indexed by a second-countable topological space
`T`, and `q : T → ℝ` a deterministic drift such that `t ↦ X_t(ω) + q(t)` is continuous for almost
every `ω`. If `t ↦ cov(X_t, X_s)` is continuous for every `s` (asserted without proof in the
book, see the module docstring) and `var(X_s − X_t) ≠ 0` for `s ≠ t`, then almost surely any two
points of maximum of `t ↦ X_t + q(t)` coincide. The book's statement is `q = 0` on a separable
metric space (`ae_eq_of_isMax`); restriction to a subset of `T` (e.g. a compact set) is the case
of the restricted process `IsGaussianProcess.restrict`. -/
theorem ae_eq_of_isMax_add [TopologicalSpace T] [SecondCountableTopology T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (q : T → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω + q t)
    (hcov : ∀ s, Continuous fun t => cov[X t, X s; P])
    (hvar : ∀ s t, s ≠ t → Var[X s - X t; P] ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t₀ t₁, (∀ t, X t ω + q t ≤ X t₀ ω + q t₀) →
      (∀ t, X t ω + q t ≤ X t₁ ω + q t₁) → t₀ = t₁ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable D := hDc.to_subtype
  set B := TopologicalSpace.countableBasis T
  have hB : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis T
  have hBc : B.Countable := TopologicalSpace.countable_countableBasis T
  -- the events, indexed by pairs of basic open sets
  let Ev : Set T → Set T → Set Ω := fun U V =>
    {ω | BddAbove ((fun d : D => X d ω + q d) '' {d | (d : T) ∈ U}) ∧
      BddAbove ((fun d : D => X d ω + q d) '' {d | (d : T) ∈ V}) ∧
      sSup ((fun d : D => X d ω + q d) '' {d | (d : T) ∈ U}) =
        sSup ((fun d : D => X d ω + q d) '' {d | (d : T) ∈ V})}
  let Good : Set T → Set T → Prop := fun U V => U.Nonempty ∧ V.Nonempty ∧
    ∃ s, Var[X s; P] ≠ 0 ∧ ∃ a b : ℝ, a < b ∧
      (∀ t ∈ U, cov[X t, X s; P] / Var[X s; P] ≤ a) ∧
      (∀ t ∈ V, b ≤ cov[X t, X s; P] / Var[X s; P])
  have hnull : ∀ U ∈ B, ∀ V ∈ B, Good U V → P (Ev U V) = 0 := by
    rintro U hUB V hVB ⟨hUne, hVne, s, hs, a, b, hab, hβU, hβV⟩
    have hU' : ({d | (d : T) ∈ U} : Set D).Nonempty := by
      obtain ⟨t, htU, htD⟩ := hDd.inter_open_nonempty U (hB.isOpen hUB) hUne
      exact ⟨⟨t, htD⟩, htU⟩
    have hV' : ({d | (d : T) ∈ V} : Set D).Nonempty := by
      obtain ⟨t, htV, htD⟩ := hDd.inter_open_nonempty V (hB.isOpen hVB) hVne
      exact ⟨⟨t, htD⟩, htV⟩
    exact measure_sSup_eq_eq_zero hX (Subtype.val : D → T) (fun d => q d) hs hU' hV' hab
      (fun d hd => hβU d hd) (fun d hd => hβV d hd)
  have hae : ∀ᵐ ω ∂P, ∀ U ∈ B, ∀ V ∈ B, Good U V → ω ∉ Ev U V := by
    refine (ae_ball_iff hBc).2 fun U hU => (ae_ball_iff hBc).2 fun V hV => ?_
    by_cases hg : Good U V
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hnull U hU V hV hg)] with ω hω
      exact fun _ => hω
    · exact Eventually.of_forall fun ω h => absurd h hg
  filter_upwards [hae, hcont] with ω hω hc t₀ t₁ h₀ h₁
  by_contra hne
  obtain ⟨s, hs, hβ⟩ := exists_variance_ne_zero_and_ne hX (hvar t₀ t₁ hne)
  set β : T → ℝ := fun t => cov[X t, X s; P] / Var[X s; P] with hβdef
  have hβc : Continuous β := (hcov s).div_const _
  have heq : X t₀ ω + q t₀ = X t₁ ω + q t₁ := le_antisymm (h₁ t₀) (h₀ t₁)
  -- `ω` lies in the event of any pair of open sets around `t₀` and `t₁`
  have hmem : ∀ U V, IsOpen U → IsOpen V → t₀ ∈ U → t₁ ∈ V → ω ∈ Ev U V := by
    intro U V hU hV h0U h1V
    obtain ⟨hb0, hs0⟩ := bddAbove_and_sSup_eq_of_isMax hc hDd hU h0U h₀
    obtain ⟨hb1, hs1⟩ := bddAbove_and_sSup_eq_of_isMax hc hDd hV h1V h₁
    exact ⟨hb0, hb1, by rw [hs0, hs1, heq]⟩
  -- separate `β(t₀)` and `β(t₁)` by basic open sets
  have sep : ∀ u₀ u₁ : T, β u₀ < β u₁ → ∃ U ∈ B, ∃ V ∈ B, u₀ ∈ U ∧ u₁ ∈ V ∧ Good U V := by
    intro u₀ u₁ hlt
    set a := β u₀ + (β u₁ - β u₀) / 3
    set b := β u₀ + 2 * (β u₁ - β u₀) / 3
    have hab : a < b := by simp only [a, b]; linarith
    obtain ⟨U, hUB, hu₀U, hUsub⟩ := hB.exists_subset_of_mem_open
      (show u₀ ∈ β ⁻¹' Iio a by simp only [mem_preimage, mem_Iio, a]; linarith)
      (isOpen_Iio.preimage hβc)
    obtain ⟨V, hVB, hu₁V, hVsub⟩ := hB.exists_subset_of_mem_open
      (show u₁ ∈ β ⁻¹' Ioi b by simp only [mem_preimage, mem_Ioi, b]; linarith)
      (isOpen_Ioi.preimage hβc)
    exact ⟨U, hUB, V, hVB, hu₀U, hu₁V, ⟨u₀, hu₀U⟩, ⟨u₁, hu₁V⟩, s, hs, a, b, hab,
      fun t ht => (hUsub ht : β t < a).le, fun t ht => (hVsub ht : b < β t).le⟩
  rcases lt_or_gt_of_ne hβ with hlt | hlt
  · obtain ⟨U, hUB, V, hVB, h0U, h1V, hg⟩ := sep t₀ t₁ hlt
    exact hω U hUB V hVB hg (hmem U V (hB.isOpen hUB) (hB.isOpen hVB) h0U h1V)
  · obtain ⟨V, hVB, U, hUB, h1V, h0U, hg⟩ := sep t₁ t₀ hlt
    have hm := hmem U V (hB.isOpen hUB) (hB.isOpen hVB) h0U h1V
    exact hω V hVB U hUB hg ⟨hm.2.1, hm.1, hm.2.2.symm⟩

/-- **Proposition A.2.25** (p. 616), the book's form: a Gaussian process with almost surely
continuous sample paths on a second-countable space (e.g. a separable metric space), with
continuous covariance (see `ae_eq_of_isMax_add`) and `var(X_s − X_t) ≠ 0` for `s ≠ t`, has
almost every sample path achieving its supremum at most at one point. -/
theorem ae_eq_of_isMax [TopologicalSpace T] [SecondCountableTopology T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω)
    (hcov : ∀ s, Continuous fun t => cov[X t, X s; P])
    (hvar : ∀ s t, s ≠ t → Var[X s - X t; P] ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t₀ t₁, (∀ t, X t ω ≤ X t₀ ω) → (∀ t, X t ω ≤ X t₁ ω) → t₀ = t₁ := by
  filter_upwards [ae_eq_of_isMax_add hX (fun _ => 0) (by simpa using hcont) hcov hvar]
    with ω hω t₀ t₁ h₀ h₁
  exact hω t₀ t₁ (by simpa using h₀) (by simpa using h₁)

/-- The uniqueness hypothesis `hpath` of `Statistics/ArgmaxLimits.lean` from Proposition A.2.25:
if `hl` is almost surely a point of maximum of the path `h ↦ G(ω, h) + q(h)` of a Gaussian
process plus drift satisfying the hypotheses of `ae_eq_of_isMax_add`, then almost every path is
upper semicontinuous with a unique (strict) maximum at `hl`. -/
theorem ae_upperSemicontinuous_and_lt_of_isMax [TopologicalSpace T] [SecondCountableTopology T]
    {G : Ω → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) P) (q : T → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => G ω t + q t)
    (hcov : ∀ s, Continuous fun t => cov[fun ω => G ω t, fun ω => G ω s; P])
    (hvar : ∀ s t, s ≠ t → Var[fun ω => G ω s - G ω t; P] ≠ 0) {hl : Ω → T}
    (hmax : ∀ᵐ ω ∂P, ∀ t, G ω t + q t ≤ G ω (hl ω) + q (hl ω)) :
    ∀ᵐ ω ∂P, UpperSemicontinuous (fun t => G ω t + q t) ∧
      ∀ t, t ≠ hl ω → G ω t + q t < G ω (hl ω) + q (hl ω) := by
  filter_upwards [ae_eq_of_isMax_add hG q hcont hcov hvar, hcont, hmax] with ω hω hc hm
  refine ⟨hc.upperSemicontinuous, fun t ht => lt_of_le_of_ne (hm t) fun heq => ht ?_⟩
  exact hω t (hl ω) (fun u => heq ▸ hm u) hm

end GaussianArgmax

end EmpiricalProcess
