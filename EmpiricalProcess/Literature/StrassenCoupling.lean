/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Strassen's theorem and couplings on a given probability space

Sources:

* [Str65] V. Strassen (1965), The existence of probability measures with given marginals,
  *Ann. Math. Statist.* 36(2), 423–439, Theorem 11.
* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597: Lemma 4.1 (p. 1584) and its proof in
  the supplement, Section A.3.
* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Lemma 4.1 (p. 3639).

For a metric space `X`, probability measures `μ`, `ν` on `X`, `δ ≥ 0` and `ε`, write
`StrassenCondition μ ν δ ε` for `μ(A) ≤ ν(A^δ) + ε` for every Borel `A`, where
`A^δ = {x : d(x, A) ≤ δ}` is the closed `δ`-enlargement (`Metric.cthickening`; [CCK14], p. 1567).

## Main results

1. **Strassen's theorem** (`StrassenTheorem`, a hypothesis): under `StrassenCondition μ ν δ ε`
   there is a coupling `π` of `μ` and `ν` with `π(d(x, y) > δ) ≤ ε`. It is true for every
   Polish space with its Borel σ-algebra ([Str65], Theorem 11, stated there for closed sets,
   which is equivalent since `μ(A) ≤ μ(closure A)` and `closure A` has the same enlargement),
   and hence for every separable metric space with standard Borel (Borel) σ-algebra, by passing
   to the completion. It enters this file as an explicit hypothesis; it is proved for every
   Polish metric space in `EmpiricalProcess.Literature.StrassenProof`
   (`StrassenProof.strassenTheorem`, `StrassenProof.strassenTheorem_real`), where the results
   below are restated without it.
2. **The easy converse** (`strassenCondition_of_coupling`), proved.
3. **Randomization** (`exists_measurable_map_prod_eq`): if `π` is a law on `α × Y` (`Y` standard
   Borel) whose first marginal is the law of `V : Ω → α`, and `(Ω, P)` carries a uniform
   variable `U` independent of `V`, then there is a measurable `W : Ω → Y` with
   `(V, W) ∼ π`. This is the argument of [CCK14], supplement A.3 (a measurable version of the
   conditional quantile transform; here through Mathlib's representation of a Markov kernel as
   the image of the uniform law).
4. **[CCK14], Lemma 4.1** (`exists_coupled_iff_strassenCondition`): with `StrassenTheorem X`,
   for `V` with law `μ` and an independent uniform `U`, there is `W` on the same space with law
   `ν` and `P(d(V, W) > δ) ≤ ε` iff `StrassenCondition μ ν δ ε`. More general than [CCK14]:
   any separable metric space with standard Borel σ-algebra (the instances below) in place of
   `ℝ`, `δ ≥ 0` and any `ε` in place of `δ, ε > 0`.
5. **The randomization hypothesis cannot be dropped**
   (`strassen_without_randomization_counterexample`). The statement of [CCK16], Lemma 4.1,
   omits the hypothesis of [CCK14], Lemma 4.1, that the space carries a uniform variable
   independent of `V`. In [CCK16] that hypothesis is supplied by the standing assumption on the
   probability space (p. 3634), which covers every use of the lemma there. Read in isolation,
   the lemma fails without it: on a one-point probability space with `V = 0`, `μ = δ₀`,
   `ν = (δ₀ + δ₁)/2`, `δ = ε = 1/2`, the condition holds but no `W` has law `ν`.
-/

namespace EmpiricalProcess
namespace StrassenCoupling

open MeasureTheory ProbabilityTheory Metric Set unitInterval

/-! ### Strassen's condition and Strassen's theorem -/

section Defs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Strassen's condition** `μ(A) ≤ ν(A^δ) + ε` for every measurable `A`, with
`A^δ = {x : d(x, A) ≤ δ}` the closed `δ`-enlargement ([CCK14], Lemma 4.1, p. 1584; [CCK16],
Lemma 4.1, p. 3639). -/
def StrassenCondition (μ ν : Measure X) (δ ε : ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A → μ.real A ≤ ν.real (cthickening δ A) + ε

variable (X) in
/-- **Strassen's theorem** for the metric space `X`, as a hypothesis: for probability measures
`μ`, `ν` on `X`, `δ ≥ 0` and `ε`, `StrassenCondition μ ν δ ε` implies that there is a
probability measure `π` on `X × X` with marginals `μ` and `ν` and `π(d(x, y) > δ) ≤ ε`.

The statement presumes that the σ-algebra of `X` is the Borel σ-algebra. It is **true for
every Polish space** `X`: [Str65], Theorem 11 (V. Strassen, *Ann. Math. Statist.* 36 (1965),
423–439), stated there for closed sets `F` and closed enlargements; the form for measurable
`A` follows since `μ(A) ≤ μ(closure A)` and `A^δ = (closure A)^δ`. It then holds for every
separable metric space with standard Borel σ-algebra, by passing to the completion. If a
source states the enlargement as a union of closed balls, the `cthickening` form follows by
applying the theorem at `δ' > δ`, taking a weak limit of the couplings and letting `δ' ↓ δ`;
on `ℝ` the two sets agree. It is used in this form in [CCK14], Lemma 4.1 (via the supplement,
Section A.3, which cites Pollard, *A User's Guide to Measure Theoretic Probability*, 2002,
Section 10.3) and [CCK16], Lemma 4.1, for `X = ℝ`. The locators [Str65], Theorem 11, and
Pollard, Section 10.3, are taken from the [CCK14] supplement and were not checked against the
sources. Proved for every Polish metric space `X` as `StrassenProof.strassenTheorem`
(`EmpiricalProcess.Literature.StrassenProof`). -/
def StrassenTheorem : Prop :=
  ∀ (μ ν : Measure X), IsProbabilityMeasure μ → IsProbabilityMeasure ν → ∀ δ ε : ℝ, 0 ≤ δ →
    StrassenCondition μ ν δ ε →
    ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧
      π.map Prod.snd = ν ∧ π.real {z | δ < dist z.1 z.2} ≤ ε

/-- **The easy half of Strassen's theorem.** If `π` is a finite measure on `X × X` with
marginals `μ` and `ν` and `π(d(x, y) > δ) ≤ ε`, then `StrassenCondition μ ν δ ε`. Any `δ`
and `ε`; the event `{d > δ}` need not be measurable (`measureReal` is the outer measure). -/
theorem strassenCondition_of_coupling [OpensMeasurableSpace X] {μ ν : Measure X}
    {π : Measure (X × X)} [IsFiniteMeasure π] (h1 : π.map Prod.fst = μ)
    (h2 : π.map Prod.snd = ν) {δ ε : ℝ} (hπ : π.real {z | δ < dist z.1 z.2} ≤ ε) :
    StrassenCondition μ ν δ ε := by
  intro A hA
  have hC : MeasurableSet (cthickening δ A) := isClosed_cthickening.measurableSet
  rw [← h1, ← h2, map_measureReal_apply measurable_fst hA,
    map_measureReal_apply measurable_snd hC]
  have hsub : Prod.fst ⁻¹' A ⊆ Prod.snd ⁻¹' cthickening δ A ∪ {z : X × X | δ < dist z.1 z.2} := by
    rintro ⟨x, y⟩ hx
    by_cases h : dist x y ≤ δ
    · exact Or.inl (mem_cthickening_of_dist_le y x δ A hx (by rwa [dist_comm]))
    · exact Or.inr (not_le.1 h)
  calc π.real (Prod.fst ⁻¹' A)
      ≤ π.real (Prod.snd ⁻¹' cthickening δ A ∪ {z : X × X | δ < dist z.1 z.2}) :=
        measureReal_mono hsub
    _ ≤ π.real (Prod.snd ⁻¹' cthickening δ A) + π.real {z : X × X | δ < dist z.1 z.2} :=
        measureReal_union_le _ _
    _ ≤ _ := by linarith

end Defs

/-! ### Randomization: realizing a coupling on a given probability space -/

section Randomization

variable {Ω α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Y]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Realizing a coupling with a given first coordinate** ([CCK14], supplement, Section A.3,
proof of Lemma 4.1). Let `V : Ω → α` be measurable and let `U : Ω → [0, 1]` be a uniform
random variable independent of `V`. If `π` is a finite measure on `α × Y`, `Y` a nonempty
standard Borel space, whose first marginal is the law of `V`, then there is a measurable
`W : Ω → Y` with `(V, W) ∼ π`. [CCK14] uses the conditional quantile transform `F⁻¹(U | V)`
for `Y = ℝ`; here the conditional kernel of `π` is represented as the image of the uniform law
by a jointly measurable map (Kallenberg's Lemma 4.22, in Mathlib), so `α` is arbitrary and `Y`
any standard Borel space. -/
theorem exists_measurable_map_prod_eq [StandardBorelSpace Y] [Nonempty Y] {V : Ω → α}
    (hV : Measurable V) {U : Ω → I} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hind : IndepFun V U P) {π : Measure (α × Y)} [IsFiniteMeasure π]
    (hπ : π.map Prod.fst = P.map V) :
    ∃ W : Ω → Y, Measurable W ∧ P.map (fun ω => (V ω, W ω)) = π := by
  obtain ⟨f, hf, hfκ⟩ := (π.condKernel).exists_measurable_map_eq_unitInterval
  refine ⟨fun ω => f (V ω) (U ω), hf.comp (hV.prodMk hU), ?_⟩
  have hVU : P.map (fun ω => (V ω, U ω)) = (P.map V).prod volume := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hU.aemeasurable).1 hind, hUlaw]
  have hg : Measurable (fun q : α × I => (q.1, f q.1 q.2)) := measurable_fst.prodMk hf
  have hcomp : P.map (fun ω => (V ω, f (V ω) (U ω)))
      = (P.map (fun ω => (V ω, U ω))).map (fun q : α × I => (q.1, f q.1 q.2)) := by
    rw [Measure.map_map hg (hV.prodMk hU)]; rfl
  have hfst : π.fst = P.map V := hπ
  rw [hcomp, hVU]
  conv_rhs => rw [← π.disintegrate π.condKernel, hfst]
  ext s hs
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  have hfa : Measurable (f a) := hf.comp measurable_prodMk_left
  rw [← hfκ a, Measure.map_apply hfa (measurable_prodMk_left hs)]
  rfl

end Randomization

/-! ### [CCK14], Lemma 4.1 -/

section Lemma41

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

lemma measurableSet_lt_dist (δ : ℝ) : MeasurableSet {z : X × X | δ < dist z.1 z.2} :=
  measurableSet_lt measurable_const continuous_dist.measurable

/-- **[CCK14], Lemma 4.1, "if" part, from Strassen's theorem** (p. 1584; proof in the
supplement, Section A.3). Let `X` be a separable metric space with standard Borel σ-algebra
(in the form of the instances), `V : Ω → X`
measurable with law `μ`, and `U` a uniform random variable on `(Ω, P)` independent of `V`.
Assuming Strassen's theorem for `X` (`hS`, a true hypothesis, see `StrassenTheorem`), if
`ν` is a probability measure with `StrassenCondition μ ν δ ε`, `δ ≥ 0`, there is a measurable
`W : Ω → X` with law `ν` and `P(d(V, W) > δ) ≤ ε`. [CCK14] states it for `X = ℝ` and
`δ, ε > 0`. -/
theorem exists_coupled_of_strassenCondition [StandardBorelSpace X] [Nonempty X]
    (hS : StrassenTheorem X) {V : Ω → X} (hV : Measurable V) {U : Ω → I} (hU : Measurable U)
    (hUlaw : P.map U = volume) (hind : IndepFun V U P) {ν : Measure X} [IsProbabilityMeasure ν]
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hcond : StrassenCondition (P.map V) ν δ ε) :
    ∃ W : Ω → X, Measurable W ∧ P.map W = ν ∧ P.real {ω | δ < dist (V ω) (W ω)} ≤ ε := by
  obtain ⟨π, hπP, h1, h2, hπ⟩ := hS (P.map V) ν inferInstance inferInstance δ ε hδ hcond
  obtain ⟨W, hW, hVW⟩ := exists_measurable_map_prod_eq hV hU hUlaw hind h1
  refine ⟨W, hW, ?_, ?_⟩
  · rw [← h2, ← hVW, Measure.map_map measurable_snd (hV.prodMk hW)]; rfl
  · rw [← hVW, map_measureReal_apply (hV.prodMk hW) (measurableSet_lt_dist δ)] at hπ
    exact hπ

/-- **[CCK14], Lemma 4.1 (both directions).** Under the hypotheses of
`exists_coupled_of_strassenCondition`, there is a measurable `W` on `(Ω, P)` with law `ν` and
`P(d(V, W) > δ) ≤ ε` if and only if `StrassenCondition μ ν δ ε` (`μ` the law of `V`). The
"only if" part (`strassenCondition_of_coupling`) uses neither `hS` nor `U`. -/
theorem exists_coupled_iff_strassenCondition [StandardBorelSpace X] [Nonempty X]
    (hS : StrassenTheorem X) {V : Ω → X} (hV : Measurable V) {U : Ω → I} (hU : Measurable U)
    (hUlaw : P.map U = volume) (hind : IndepFun V U P) {ν : Measure X} [IsProbabilityMeasure ν]
    {δ ε : ℝ} (hδ : 0 ≤ δ) :
    (∃ W : Ω → X, Measurable W ∧ P.map W = ν ∧ P.real {ω | δ < dist (V ω) (W ω)} ≤ ε) ↔
      StrassenCondition (P.map V) ν δ ε := by
  refine ⟨fun ⟨W, hW, hlaw, hle⟩ => ?_,
    exists_coupled_of_strassenCondition hS hV hU hUlaw hind hδ⟩
  refine strassenCondition_of_coupling (π := P.map fun ω => (V ω, W ω)) ?_ ?_ ?_
  · rw [Measure.map_map measurable_fst (hV.prodMk hW)]; rfl
  · rw [Measure.map_map measurable_snd (hV.prodMk hW), ← hlaw]; rfl
  · rwa [map_measureReal_apply (hV.prodMk hW) (measurableSet_lt_dist δ)]

end Lemma41

/-! ### Non-vacuity and the counterexample -/

section Examples

/-- **Non-vacuity of the randomization hypotheses.** On `(X × [0, 1], μ ⊗ Leb)` the
coordinates `V = fst` and `U = snd` satisfy the hypotheses `hV`, `hU`, `hUlaw`, `hind` of
`exists_measurable_map_prod_eq` and `exists_coupled_iff_strassenCondition`, and `V` has law
`μ`. The hypothesis `StrassenTheorem X` of the latter holds for Polish `X`
(`StrassenProof.strassenTheorem`). -/
theorem randomization_hypotheses {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    Measurable (Prod.fst : X × I → X) ∧ Measurable (Prod.snd : X × I → I) ∧
      (μ.prod (volume : Measure I)).map Prod.snd = volume ∧
      IndepFun Prod.fst Prod.snd (μ.prod (volume : Measure I)) ∧
      (μ.prod (volume : Measure I)).map Prod.fst = μ := by
  refine ⟨measurable_fst, measurable_snd, by simp, ?_, by simp⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  simp

/-- The law `(δ₀ + δ₁)/2` on `ℝ`. -/
noncomputable def halfDiracs : Measure ℝ :=
  (2 : ENNReal)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

lemma halfDiracs_singleton_zero : halfDiracs {0} = (2 : ENNReal)⁻¹ := by
  simp [halfDiracs]

instance : IsProbabilityMeasure halfDiracs := by
  constructor
  simp only [halfDiracs, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- **The randomization hypothesis cannot be dropped.** The statement of [CCK16], Lemma 4.1
(p. 3639), omits the hypothesis of [CCK14], Lemma 4.1, that the space carries a uniform
variable independent of `V`. In [CCK16] that hypothesis is supplied by the standing assumption
on the probability space (p. 3634), which covers every use of the lemma there. Read in
isolation, the lemma fails without it: on the one-point probability space with `V = 0`,
`μ = δ₀` and `ν = (δ₀ + δ₁)/2` satisfy `StrassenCondition μ ν (1/2) (1/2)`, but no random
variable on that space has law `ν` (cf. `exists_coupled_iff_strassenCondition`). -/
theorem strassen_without_randomization_counterexample :
    StrassenCondition ((Measure.dirac ()).map fun _ : Unit => (0 : ℝ)) halfDiracs (1 / 2)
      (1 / 2) ∧ ¬ ∃ W : Unit → ℝ, (Measure.dirac ()).map W = halfDiracs := by
  have hmap : ∀ W : Unit → ℝ, (Measure.dirac ()).map W = Measure.dirac (W ()) := fun W =>
    Measure.map_dirac' measurable_from_top ()
  have h0 : halfDiracs.real {0} = 1 / 2 := by
    rw [measureReal_def, halfDiracs_singleton_zero]; norm_num
  refine ⟨fun A hA => ?_, fun ⟨W, hW⟩ => ?_⟩
  · rw [hmap]
    by_cases h : (0 : ℝ) ∈ A
    · rw [measureReal_def, Measure.dirac_apply_of_mem h, ENNReal.toReal_one]
      have hsub : ({0} : Set ℝ) ⊆ cthickening (1 / 2) A := by
        rintro x rfl
        exact mem_cthickening_of_dist_le 0 0 _ A h (by simp)
      have := measureReal_mono (μ := halfDiracs) hsub
      linarith
    · rw [measureReal_def, Measure.dirac_apply' _ hA, Set.indicator_of_notMem h]
      simp only [ENNReal.toReal_zero]
      linarith [measureReal_nonneg (μ := halfDiracs) (s := cthickening (1 / 2) A)]
  · rw [hmap] at hW
    have h1 : (Measure.dirac (W ())).real {0} = 1 / 2 := by rw [hW, h0]
    by_cases hw : W () = 0
    · rw [hw, measureReal_def, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ))] at h1
      norm_num at h1
    · rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton 0),
        Set.indicator_of_notMem (show W () ∉ ({0} : Set ℝ) from hw)] at h1
      norm_num at h1

end Examples

end StrassenCoupling
end EmpiricalProcess
