/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.StrassenProof
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.Kernel.CondDistrib

/-!
# A conditional version of Strassen's theorem

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Lemma 4.2 (p. 3641), attributed there to
  D. Monrad and W. Philipp (1991), Nearby variables with nearby conditional laws and a strong
  approximation theorem for Hilbert space valued martingales, *Probab. Theory Related Fields*
  88, 381–404, Theorem 4.

Setting. `D : Ω → Δ` is the conditioning variable (the data), with values in a standard Borel
space `Δ`; it plays the role of the countably generated σ-field `𝒞` of [CCK16] (`𝒞 = σ(D)`).
`V : Ω → X` takes values in a Polish metric space `X` (in [CCK16], `X = ℝ`). A regular
conditional law of `V` given `D` is a Markov kernel `κ : Δ → X` with `(D, V) ∼ P_D ⊗ κ`
(`P_D` the law of `D`); Mathlib's `condDistrib V D P` is one. The target conditional law is a
Markov kernel `G : Δ → X`. For a set `A ⊆ X`, `A^δ = {x : d(x, A) ≤ δ}` is the closed
`δ`-enlargement (`Metric.cthickening`).

## Main results

1. **Fibrewise Strassen theorem** (`exists_coupling_of_fiberStrassenCondition`): for
   probability measures `μ`, `ν` on `Δ × X` with the same `Δ`-marginal, if
   `μ(A) ≤ ν(A^{δ,Δ}) + ε` for every measurable `A ⊆ Δ × X`, where `A^{δ,Δ}` enlarges each
   fibre `A_d` to `(A_d)^δ` (`fiberCthickening`), then there is a coupling `π` of `μ` and `ν`
   carried by `{(d, x, d', x') : d = d'}` with `π(d(x, x') > δ) ≤ ε`.
2. **[CCK16], Lemma 4.2** (`exists_conditional_coupling`): if `(Ω, P)` carries a uniform
   variable `U` independent of `(D, V)`, and `StrassenCondition (κ d) (G d) δ (ε' d)` holds for
   `P_D`-almost every `d` with `∫ ε' dP_D ≤ ε`, then there is a measurable `W : Ω → X` whose
   conditional law given `D` is `G` (`(D, W) ∼ P_D ⊗ G`) and `P(d(V, W) > δ) ≤ ε`. The form
   with `κ = condDistrib V D P` is `exists_conditional_coupling_condDistrib`.
3. **Conditional coupling off an exceptional set of data** (`exists_conditional_coupling_off`):
   if Strassen's condition holds with `ε₀ ≥ 0` for all
   `d` outside a set `F ⊆ Δ` (any set; outer measure), then `P(d(V, W) > δ) ≤ ε₀ + P_D(F)`.
   This is how [CCK16] use Lemma 4.2 (proof of Theorem 2.2, (15), p. 3641; proof of Theorem
   2.3, p. 3644): a bound given the data on an event of probability at least `1 − γ − n⁻¹`.
4. **Non-vacuity** (`exists_conditional_coupling_example`): on `(Δ × ℝ) × [0, 1]` with law
   `(m ⊗ δ₀) ⊗ Leb`, `V = 0` and `G` the constant kernel `(δ₀ + δ₁)/2` (so `W` must be
   independent of the data with a law different from that of `V`), with `δ = ε = 1/2`.

## Proof

Item 1: embed `Δ` measurably into `ℝ` by `e` and, for `k ∈ ℕ`, map `μ`, `ν` to `ℝ × X` by
`(d, x) ↦ ((k + 1) e(d), x)`. The fibrewise condition implies Strassen's condition for the
images in the product metric, so Strassen's theorem (`StrassenProof.strassenTheorem`) gives
couplings `πₖ`; rescaled to the common images of `μ`, `ν` under `(d, x) ↦ (e(d), x)`, they
satisfy `πₖ((k + 1)|s − t| > δ or d(x, x') > δ) ≤ ε`. A cluster point `ρ` (Prokhorov) is a
coupling with `ρ(s ≠ t or d(x, x') > δ) ≤ ε` (portmanteau). Its part off the diagonal
`{s = t}` has equal `ℝ`-marginals, so it can be replaced by the conditionally independent
coupling of its two marginals given the common coordinate (`exists_coupling_fst_eq`), which
lives on the diagonal; mapping back by a measurable left inverse of `e` gives `π`.

Item 2: the fibrewise condition for `μ = P_D ⊗ κ`, `ν = P_D ⊗ G` follows from the fibrewise
Strassen conditions by integration (`fiberStrassenCondition_compProd`); item 1 gives `π`, and the
randomization lemma (`StrassenCoupling.exists_measurable_map_prod_eq`) realizes `π` on `Ω` with
first coordinate `(D, V)`.

## Deviations from [CCK16], Lemma 4.2

* **More general.** `X` is any Polish metric space (not only `ℝ`); `δ ≥ 0` (not only `δ > 0`);
  the Strassen defect is bounded through any integrable `ε'` with `∫ ε' ≤ ε` (in [CCK16],
  `ε' = sup_A (P(V ∈ A | 𝒞) − G(A^δ | 𝒞))`, whose measurability is not addressed there); `κ`
  is any version of the conditional law.
* **Different form of the conditioning σ-field.** [CCK16] condition on a countably generated
  sub-σ-field `𝒞`; here `𝒞 = σ(D)` for a random variable `D` with values in a standard Borel
  space. A countably generated `𝒞` is of this form with `D` taking values in `{0, 1}^ℕ`
  (indicators of the generators), which is standard Borel; that reduction is not formalized.
  The uniform variable is assumed independent of `(D, V)`, as in [CCK16] (independent of
  `𝒞 ∨ σ(V)`).
* The proof is not that of Monrad and Philipp; it goes through the unconditional Strassen
  theorem of this library as described above.
-/

namespace EmpiricalProcess
namespace CCKConditionalStrassen

open MeasureTheory ProbabilityTheory Metric Set Filter Topology Function
open scoped ENNReal
open StrassenCoupling StrassenProof

/-! ### Fibrewise enlargements and the fibrewise Strassen condition -/

section Fiber

variable {Δ X : Type*} [MeasurableSpace Δ] [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **fibrewise closed `δ`-enlargement** of `A ⊆ Δ × X`: the set of `(d, x)` with `x` in the
closed `δ`-enlargement of the fibre `A_d = {x' : (d, x') ∈ A}`. -/
def fiberCthickening (δ : ℝ) (A : Set (Δ × X)) : Set (Δ × X) :=
  {p | p.2 ∈ cthickening δ (Prod.mk p.1 ⁻¹' A)}

/-- The **fibrewise Strassen condition** `μ(A) ≤ ν(A^{δ,Δ}) + ε` for every measurable
`A ⊆ Δ × X`, `A^{δ,Δ} = fiberCthickening δ A` (`ν` of a possibly non-measurable set is its
outer measure). It is the integrated form of the hypothesis of [CCK16], Lemma 4.2 (p. 3641);
see `fiberStrassenCondition_compProd`. -/
def FiberStrassenCondition (μ ν : Measure (Δ × X)) (δ ε : ℝ) : Prop :=
  ∀ A : Set (Δ × X), MeasurableSet A → μ A ≤ ν (fiberCthickening δ A) + ENNReal.ofReal ε

omit [MeasurableSpace X] in
/-- A point of the enlargement of a fibre lies in the enlargement of the set. -/
lemma mk_mem_cthickening_of_mem_cthickening_preimage {T : Type*} [PseudoMetricSpace T]
    {δ : ℝ} {B : Set (T × X)} {s : T} {y : X} (hy : y ∈ cthickening δ (Prod.mk s ⁻¹' B)) :
    (s, y) ∈ cthickening δ B := by
  rw [mem_cthickening_iff] at hy ⊢
  refine le_trans (le_infEDist.2 fun x hx => ?_) hy
  calc infEDist (s, y) B ≤ edist (s, y) (s, x) := infEDist_le_edist_of_mem hx
    _ = edist y x := by simp [Prod.edist_eq]

/-- **The hypothesis of [CCK16], Lemma 4.2, implies the fibrewise Strassen condition.** Let
`m` be a probability measure on `Δ` and `κ`, `G` finite kernels from `Δ` to `X`. If
`StrassenCondition (κ d) (G d) δ (ε' d)` holds for `m`-almost every `d`, with `ε'` integrable
and `∫ ε' dm ≤ ε`, then `FiberStrassenCondition (m ⊗ κ) (m ⊗ G) δ ε`. -/
theorem fiberStrassenCondition_compProd {m : Measure Δ} [IsProbabilityMeasure m]
    {κ G : Kernel Δ X} [IsFiniteKernel κ] [IsFiniteKernel G] {δ : ℝ} {ε' : Δ → ℝ}
    (hε' : Integrable ε' m) (hcond : ∀ᵐ d ∂m, StrassenCondition (κ d) (G d) δ (ε' d)) {ε : ℝ}
    (hε : ∫ d, ε' d ∂m ≤ ε) :
    FiberStrassenCondition (m ⊗ₘ κ) (m ⊗ₘ G) δ ε := by
  intro A hA
  have hnn : 0 ≤ᵐ[m] ε' := hcond.mono fun d hd => by
    simpa [cthickening_empty] using hd ∅ MeasurableSet.empty
  have hpt : ∀ᵐ d ∂m, κ d (Prod.mk d ⁻¹' A)
      ≤ G d (cthickening δ (Prod.mk d ⁻¹' A)) + ENNReal.ofReal (ε' d) := by
    filter_upwards [hcond] with d hd
    have h := hd _ (measurable_prodMk_left (x := d) hA)
    rw [measureReal_def, measureReal_def] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top (κ d) _),
      ← ENNReal.ofReal_toReal (measure_ne_top (G d) (cthickening δ (Prod.mk d ⁻¹' A)))]
    exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le
  calc (m ⊗ₘ κ) A = ∫⁻ d, κ d (Prod.mk d ⁻¹' A) ∂m := Measure.compProd_apply hA
    _ ≤ ∫⁻ d, (G d (cthickening δ (Prod.mk d ⁻¹' A)) + ENNReal.ofReal (ε' d)) ∂m :=
        lintegral_mono_ae hpt
    _ = ∫⁻ d, G d (cthickening δ (Prod.mk d ⁻¹' A)) ∂m + ∫⁻ d, ENNReal.ofReal (ε' d) ∂m :=
        lintegral_add_right' _ hε'.aemeasurable.ennreal_ofReal
    _ ≤ (m ⊗ₘ G) (fiberCthickening δ A) + ENNReal.ofReal ε := by
        gcongr ?_ + ?_
        · rw [← measure_toMeasurable (fiberCthickening δ A),
            Measure.compProd_apply (measurableSet_toMeasurable _ _)]
          refine lintegral_mono fun d => measure_mono fun x hx => ?_
          exact subset_toMeasurable _ _ (show (d, x) ∈ fiberCthickening δ A from hx)
        · rw [← ofReal_integral_eq_lintegral_ofReal hε' hnn]
          exact ENNReal.ofReal_le_ofReal hε

end Fiber

/-! ### Recoupling onto the diagonal of the first coordinate -/

section Recouple

variable {T Y : Type*} [MeasurableSpace T] [MeasurableEq T] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]

omit [MeasurableEq T] [StandardBorelSpace Y] [Nonempty Y] in
/-- Mapping `α ⊗ (κ ∘ fst)` by `((t, y), y') ↦ (t, y')` gives `α_T ⊗ κ`, `α_T` the first
marginal of `α`. -/
lemma map_compProd_comap_fst (α : Measure (T × Y)) [IsFiniteMeasure α] (κ : Kernel T Y)
    [IsMarkovKernel κ] :
    (α ⊗ₘ κ.comap Prod.fst measurable_fst).map (fun q => (q.1.1, q.2)) = α.fst ⊗ₘ κ := by
  have hm : Measurable (fun q : (T × Y) × Y => (q.1.1, q.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    Measure.fst, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_fst]
  rfl

/-- **Recoupling onto `{t = t'}`.** Let `π` be a finite measure on `(T × Y) × (T × Y)` whose
two `T`-marginals agree (`T` with measurable diagonal, `Y` standard Borel). Then there is a
finite measure `π'` with the same two marginals, carried by `{t = t'}`, such that for every
measurable `H ⊆ Y × Y`, `π'((y, y') ∈ H) ≤ π(t ≠ t' or (y, y') ∈ H)`. The part of `π` off the
diagonal is replaced by the coupling of its two marginals that is conditionally independent
given the common `T`-coordinate. -/
theorem exists_coupling_fst_eq {π : Measure ((T × Y) × (T × Y))} [IsFiniteMeasure π]
    (hfst : π.map (fun z => z.1.1) = π.map (fun z => z.2.1)) {H : Set (Y × Y)}
    (hH : MeasurableSet H) :
    ∃ π' : Measure ((T × Y) × (T × Y)), IsFiniteMeasure π' ∧ π'.map Prod.fst = π.map Prod.fst ∧
      π'.map Prod.snd = π.map Prod.snd ∧ π' {z | z.1.1 ≠ z.2.1} = 0 ∧
      π' {z | (z.1.2, z.2.2) ∈ H} ≤ π {z | z.1.1 ≠ z.2.1 ∨ (z.1.2, z.2.2) ∈ H} := by
  set D0 : Set ((T × Y) × (T × Y)) := {z | z.1.1 = z.2.1} with hD0
  have hD0m : MeasurableSet D0 := measurableSet_eq_fun measurable_fst.fst measurable_snd.fst
  have hD0c : {z : (T × Y) × (T × Y) | z.1.1 ≠ z.2.1} = D0ᶜ := rfl
  set π₀ := π.restrict D0 with hπ₀
  set π₁ := π.restrict D0ᶜ with hπ₁
  set α := π₁.map Prod.fst with hα
  set β := π₁.map Prod.snd with hβ
  have hf1 : Measurable (fun z : (T × Y) × (T × Y) => z.1.1) := measurable_fst.fst
  have hf2 : Measurable (fun z : (T × Y) × (T × Y) => z.2.1) := measurable_snd.fst
  have h0 : π₀.map (fun z => z.1.1) = π₀.map (fun z => z.2.1) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hD0m] with z hz using hz
  have hsplit : ∀ {f : (T × Y) × (T × Y) → T}, Measurable f →
      π.map f = π₀.map f + π₁.map f := by
    intro f hf
    rw [← Measure.map_add _ _ hf, hπ₀, hπ₁, Measure.restrict_add_restrict_compl hD0m]
  have h1 : π₁.map (fun z => z.1.1) = π₁.map (fun z => z.2.1) := by
    ext s hs
    have := congrArg (fun ρ : Measure T => ρ s) hfst
    simp only [hsplit hf1, hsplit hf2, Measure.add_apply, h0] at this
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 this
  have hαβ : α.fst = β.fst := by
    rw [Measure.fst, Measure.fst, hα, hβ, Measure.map_map measurable_fst measurable_fst,
      Measure.map_map measurable_fst measurable_snd]
    exact h1
  set κ := β.condKernel.comap Prod.fst measurable_fst with hκ
  set γ₀ := α ⊗ₘ κ with hγ₀
  have hg : Measurable (fun q : (T × Y) × Y => (q.1, (q.1.1, q.2))) :=
    measurable_fst.prodMk (measurable_fst.fst.prodMk measurable_snd)
  set γ := γ₀.map (fun q => (q.1, (q.1.1, q.2))) with hγ
  have hγfst : γ.map Prod.fst = α := by
    rw [hγ, Measure.map_map measurable_fst hg]
    exact Measure.fst_compProd α κ
  have hγsnd : γ.map Prod.snd = β := by
    rw [hγ, Measure.map_map measurable_snd hg]
    have : (Prod.snd ∘ fun q : (T × Y) × Y => (q.1, (q.1.1, q.2))) = fun q => (q.1.1, q.2) :=
      rfl
    rw [this, hγ₀, hκ, map_compProd_comap_fst, hαβ, Measure.disintegrate]
  refine ⟨π₀ + γ, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, hγfst, hα, ← Measure.map_add _ _ measurable_fst,
      hπ₀, hπ₁, Measure.restrict_add_restrict_compl hD0m]
  · rw [Measure.map_add _ _ measurable_snd, hγsnd, hβ, ← Measure.map_add _ _ measurable_snd,
      hπ₀, hπ₁, Measure.restrict_add_restrict_compl hD0m]
  · rw [Measure.add_apply, hD0c, hπ₀, Measure.restrict_apply hD0m.compl, compl_inter_self,
      measure_empty, zero_add, hγ, Measure.map_apply hg hD0m.compl]
    convert measure_empty (μ := γ₀)
    ext q
    simp [hD0]
  · have hHz : MeasurableSet {z : (T × Y) × (T × Y) | (z.1.2, z.2.2) ∈ H} :=
      (measurable_fst.snd.prodMk measurable_snd.snd) hH
    have hγuniv : γ univ = π D0ᶜ := by
      rw [hγ, Measure.map_apply hg MeasurableSet.univ, preimage_univ, hγ₀,
        Measure.compProd_apply_univ, hα, Measure.map_apply measurable_fst MeasurableSet.univ,
        preimage_univ, hπ₁, Measure.restrict_apply_univ]
    calc (π₀ + γ) {z | (z.1.2, z.2.2) ∈ H}
        = π₀ {z | (z.1.2, z.2.2) ∈ H} + γ {z | (z.1.2, z.2.2) ∈ H} := Measure.add_apply _ _ _
      _ ≤ π ({z | (z.1.2, z.2.2) ∈ H} ∩ D0) + π D0ᶜ := by
          refine add_le_add (le_of_eq ?_) ?_
          · rw [hπ₀, Measure.restrict_apply hHz]
          · rw [← hγuniv]; exact measure_mono (subset_univ _)
      _ = π (({z | (z.1.2, z.2.2) ∈ H} ∩ D0) ∪ D0ᶜ) :=
          (measure_union (disjoint_compl_right.mono_left inter_subset_right) hD0m.compl).symm
      _ ≤ π {z | z.1.1 ≠ z.2.1 ∨ (z.1.2, z.2.2) ∈ H} := by
          refine measure_mono fun z hz => ?_
          rcases hz with ⟨hz, _⟩ | hz
          · exact Or.inr hz
          · exact Or.inl hz

end Recouple

/-! ### The fibrewise Strassen theorem -/

section Main

variable {Δ X : Type*} [MeasurableSpace Δ] [StandardBorelSpace Δ]
  [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **Fibrewise Strassen theorem** (the measure form of [CCK16], Lemma 4.2, p. 3641). Let `Δ` be
a standard Borel space, `X` a Polish metric space with its Borel σ-algebra, and `μ`, `ν`
probability measures on `Δ × X` with the same `Δ`-marginal. If `δ, ε ≥ 0` and
`μ(A) ≤ ν(A^{δ,Δ}) + ε` for every measurable `A ⊆ Δ × X` (`FiberStrassenCondition`), there is a
coupling `π` of `μ` and `ν` carried by `{(d, x, d', x') : d = d'}` with `π(d(x, x') > δ) ≤ ε`.
For a one-point `Δ` this is Strassen's theorem (`StrassenProof.strassenTheorem`). -/
theorem exists_coupling_of_fiberStrassenCondition {μ ν : Measure (Δ × X)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfst : μ.map Prod.fst = ν.map Prod.fst)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hcond : FiberStrassenCondition μ ν δ ε) :
    ∃ π : Measure ((Δ × X) × (Δ × X)), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧
      π.map Prod.snd = ν ∧ π {z | z.1.1 ≠ z.2.1} = 0 ∧
      π.real {z | δ < dist z.1.2 z.2.2} ≤ ε := by
  have hne : Nonempty (Δ × X) := nonempty_of_isProbabilityMeasure μ
  have : Nonempty X := ⟨hne.some.2⟩
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (α := Δ)
  obtain ⟨g, hg, hge⟩ := he.exists_measurable_extend (g := id) measurable_id
    (fun _ => ⟨hne.some.1⟩)
  have hge' : ∀ a, g (e a) = a := fun a => congrFun hge a
  -- scaled images in `ℝ × X`
  let c : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hc : ∀ k, 0 < c k := fun k => by positivity
  let φ : ℕ → Δ × X → ℝ × X := fun k p => (c k * e p.1, p.2)
  let χ : ℕ → ℝ × X → ℝ × X := fun k q => (q.1 / c k, q.2)
  let φ₀ : Δ × X → ℝ × X := fun p => (e p.1, p.2)
  let ψ : ℝ × X → Δ × X := fun q => (g q.1, q.2)
  have hφ : ∀ k, Measurable (φ k) := fun k =>
    (measurable_const.mul (he.measurable.comp measurable_fst)).prodMk measurable_snd
  have hχ : ∀ k, Measurable (χ k) := fun k => (measurable_fst.div_const _).prodMk measurable_snd
  have hφ₀ : Measurable φ₀ := (he.measurable.comp measurable_fst).prodMk measurable_snd
  have hψ : Measurable ψ := (hg.comp measurable_fst).prodMk measurable_snd
  have hχφ : ∀ k, χ k ∘ φ k = φ₀ := fun k => by
    funext p
    simp only [comp_apply, χ, φ, φ₀, mul_div_cancel_left₀ _ (hc k).ne']
  have hψφ : ψ ∘ φ₀ = id := by
    funext p
    simp [ψ, φ₀, hge']
  -- Strassen's condition for the scaled images
  have hS : ∀ k, StrassenCondition (μ.map (φ k)) (ν.map (φ k)) δ ε := by
    intro k B hB
    have hC : MeasurableSet (cthickening δ B) := isClosed_cthickening.measurableSet
    rw [map_measureReal_apply (hφ k) hB, map_measureReal_apply (hφ k) hC]
    have h2 : fiberCthickening δ (φ k ⁻¹' B) ⊆ φ k ⁻¹' cthickening δ B := by
      rintro ⟨a, y⟩ hy
      exact mk_mem_cthickening_of_mem_cthickening_preimage (s := c k * e a) hy
    have h3 : μ (φ k ⁻¹' B) ≤ ν (φ k ⁻¹' cthickening δ B) + ENNReal.ofReal ε :=
      (hcond _ (hφ k hB)).trans (add_le_add (measure_mono h2) le_rfl)
    rw [measureReal_def, measureReal_def]
    calc (μ (φ k ⁻¹' B)).toReal
        ≤ (ν (φ k ⁻¹' cthickening δ B) + ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
            h3
      _ = _ := by
          rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hε]
  have hμk : ∀ k, IsProbabilityMeasure (μ.map (φ k)) := fun k =>
    inferInstance
  have hνk : ∀ k, IsProbabilityMeasure (ν.map (φ k)) := fun k =>
    inferInstance
  choose π hπP hπ1 hπ2 hπbad using fun k =>
    strassenTheorem (X := ℝ × X) (μ.map (φ k)) (ν.map (φ k)) (hμk k) (hνk k) δ ε hδ (hS k)
  -- rescaled couplings of the common images
  have hΧ : ∀ k, Measurable (Prod.map (χ k) (χ k)) := fun k => (hχ k).prodMap (hχ k)
  let π' : ℕ → Measure ((ℝ × X) × (ℝ × X)) := fun k => (π k).map (Prod.map (χ k) (χ k))
  have hπ'P : ∀ k, IsProbabilityMeasure (π' k) := fun k => by
    have := hπP k
    infer_instance
  have hπ'1 : ∀ k, (π' k).map Prod.fst = μ.map φ₀ := fun k => by
    show ((π k).map (Prod.map (χ k) (χ k))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hΧ k)]
    have : Prod.fst ∘ Prod.map (χ k) (χ k) = χ k ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (hχ k) measurable_fst, hπ1 k, Measure.map_map (hχ k) (hφ k),
      hχφ k]
  have hπ'2 : ∀ k, (π' k).map Prod.snd = ν.map φ₀ := fun k => by
    show ((π k).map (Prod.map (χ k) (χ k))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (hΧ k)]
    have : Prod.snd ∘ Prod.map (χ k) (χ k) = χ k ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (hχ k) measurable_snd, hπ2 k, Measure.map_map (hχ k) (hφ k),
      hχφ k]
  let Bk : ℕ → Set ((ℝ × X) × (ℝ × X)) := fun k =>
    {z | δ < c k * dist z.1.1 z.2.1 ∨ δ < dist z.1.2 z.2.2}
  have hBopen : ∀ k, IsOpen (Bk k) := fun k =>
    (isOpen_lt continuous_const (continuous_const.mul
      (continuous_dist.comp (continuous_fst.fst.prodMk continuous_snd.fst)))).union
      (isOpen_lt continuous_const
        (continuous_dist.comp (continuous_fst.snd.prodMk continuous_snd.snd)))
  have hBmono : Monotone Bk := by
    intro k l hkl z hz
    have hcl : c k ≤ c l := by simp only [c]; exact_mod_cast Nat.add_le_add_right hkl 1
    rcases hz with hz | hz
    · exact Or.inl (lt_of_lt_of_le hz (mul_le_mul_of_nonneg_right hcl dist_nonneg))
    · exact Or.inr hz
  have hπ'bad : ∀ k, π' k (Bk k) ≤ ENNReal.ofReal ε := by
    intro k
    show (π k).map (Prod.map (χ k) (χ k)) (Bk k) ≤ _
    rw [Measure.map_apply (hΧ k) (hBopen k).measurableSet]
    have hpre : Prod.map (χ k) (χ k) ⁻¹' Bk k = {z | δ < dist z.1 z.2} := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, Prod.map, χ, Bk, Prod.dist_eq, lt_max_iff]
      rw [Real.dist_eq (z.1.1 / c k), ← sub_div, abs_div, abs_of_pos (hc k),
        mul_div_cancel₀ _ (hc k).ne', ← Real.dist_eq]
    rw [hpre]
    have := hπbad k
    rw [measureReal_def] at this
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε).2 this
  -- a cluster point
  have hμ0 : IsProbabilityMeasure (μ.map φ₀) := inferInstance
  have hν0 : IsProbabilityMeasure (ν.map φ₀) := inferInstance
  let P : ℕ → ProbabilityMeasure ((ℝ × X) × (ℝ × X)) := fun k => ⟨π' k, hπ'P k⟩
  let μ' : ProbabilityMeasure (ℝ × X) := ⟨μ.map φ₀, hμ0⟩
  let ν' : ProbabilityMeasure (ℝ × X) := ⟨ν.map φ₀, hν0⟩
  let S : Set (ProbabilityMeasure ((ℝ × X) × (ℝ × X))) :=
    {ρ | ρ.map Prod.fst = μ'} ∩ {ρ | ρ.map Prod.snd = ν'}
  have hSclosed : IsClosed S :=
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)).inter
      (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_snd))
  have hPS : ∀ k, P k ∈ S := fun k => ⟨Subtype.ext (hπ'1 k), Subtype.ext (hπ'2 k)⟩
  have htight : IsTightMeasureSet
      {x | ∃ ρ ∈ S, ((ρ : ProbabilityMeasure ((ℝ × X) × (ℝ × X))) :
        Measure ((ℝ × X) × (ℝ × X))) = x} := by
    apply IsTightMeasureSet.prodMk
    · refine (isTightMeasureSet_singleton (μ := μ.map φ₀)).subset ?_
      rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
      exact congrArg (fun r : ProbabilityMeasure (ℝ × X) => (r : Measure (ℝ × X))) hρ.1
    · refine (isTightMeasureSet_singleton (μ := ν.map φ₀)).subset ?_
      rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
      exact congrArg (fun r : ProbabilityMeasure (ℝ × X) => (r : Measure (ℝ × X))) hρ.2
  have hcomp : IsCompact S :=
    (isCompact_closure_of_isTightMeasureSet htight).of_isClosed_subset hSclosed subset_closure
  obtain ⟨ρ, hρS, hρclus⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := P)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hPS)))
  have hρB : ∀ k, (ρ : Measure ((ℝ × X) × (ℝ × X))) (Bk k) ≤ ENNReal.ofReal ε := by
    intro k
    have hcl := isClosed_setOf_measure_open_le (hBopen k) (ENNReal.ofReal ε)
    have hev : ∀ᶠ l in atTop, P l ∈ {ρ : ProbabilityMeasure ((ℝ × X) × (ℝ × X)) |
        (ρ : Measure ((ℝ × X) × (ℝ × X))) (Bk k) ≤ ENNReal.ofReal ε} := by
      filter_upwards [eventually_ge_atTop k] with l hl
      show π' l (Bk k) ≤ _
      exact (measure_mono (hBmono hl)).trans (hπ'bad l)
    have := hρclus.mem_closure_of_mem _ (mem_map.2 hev)
    rwa [hcl.closure_eq] at this
  have hUnion : {z : (ℝ × X) × (ℝ × X) | z.1.1 ≠ z.2.1 ∨ (z.1.2, z.2.2) ∈
      {q : X × X | δ < dist q.1 q.2}} = ⋃ k, Bk k := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, Bk]
    constructor
    · rintro (hz | hz)
      · have hd : 0 < dist z.1.1 z.2.1 := dist_pos.2 hz
        obtain ⟨k, hk⟩ := exists_nat_gt (δ / dist z.1.1 z.2.1)
        refine ⟨k, Or.inl ?_⟩
        rw [div_lt_iff₀ hd] at hk
        exact hk.trans_le (mul_le_mul_of_nonneg_right (by simp [c]) dist_nonneg)
      · exact ⟨0, Or.inr hz⟩
    · rintro ⟨k, hk | hk⟩
      · left
        intro h
        rw [h, dist_self, mul_zero] at hk
        linarith
      · exact Or.inr hk
  have hρbad : (ρ : Measure ((ℝ × X) × (ℝ × X))) {z | z.1.1 ≠ z.2.1 ∨ (z.1.2, z.2.2) ∈
      {q : X × X | δ < dist q.1 q.2}} ≤ ENNReal.ofReal ε := by
    rw [hUnion]
    exact le_of_tendsto' (tendsto_measure_iUnion_atTop hBmono) hρB
  -- recoupling onto `{s = t}`
  have hρ1 : (ρ : Measure ((ℝ × X) × (ℝ × X))).map Prod.fst = μ.map φ₀ :=
    congrArg (fun r : ProbabilityMeasure (ℝ × X) => (r : Measure (ℝ × X))) hρS.1
  have hρ2 : (ρ : Measure ((ℝ × X) × (ℝ × X))).map Prod.snd = ν.map φ₀ :=
    congrArg (fun r : ProbabilityMeasure (ℝ × X) => (r : Measure (ℝ × X))) hρS.2
  have hρfst : (ρ : Measure ((ℝ × X) × (ℝ × X))).map (fun z => z.1.1)
      = (ρ : Measure ((ℝ × X) × (ℝ × X))).map (fun z => z.2.1) := by
    have e1 : (fun z : (ℝ × X) × (ℝ × X) => z.1.1) = Prod.fst ∘ Prod.fst := rfl
    have e2 : (fun z : (ℝ × X) × (ℝ × X) => z.2.1) = Prod.fst ∘ Prod.snd := rfl
    have e3 : Prod.fst ∘ φ₀ = e ∘ Prod.fst := rfl
    rw [e1, e2, ← Measure.map_map measurable_fst measurable_fst,
      ← Measure.map_map measurable_fst measurable_snd, hρ1, hρ2,
      Measure.map_map measurable_fst hφ₀, Measure.map_map measurable_fst hφ₀, e3,
      ← Measure.map_map he.measurable measurable_fst,
      ← Measure.map_map he.measurable measurable_fst, hfst]
  have hHm : MeasurableSet {q : X × X | δ < dist q.1 q.2} := measurableSet_lt_dist δ
  obtain ⟨ρ', hρ'fin, hρ'1, hρ'2, hρ'diag, hρ'bad⟩ := exists_coupling_fst_eq hρfst hHm
  -- back to `Δ × X`
  have hΨ : Measurable (Prod.map ψ ψ) := hψ.prodMap hψ
  have hm1 : (ρ'.map (Prod.map ψ ψ)).map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hΨ]
    have : Prod.fst ∘ Prod.map ψ ψ = ψ ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map hψ measurable_fst, hρ'1, hρ1, Measure.map_map hψ hφ₀, hψφ,
      Measure.map_id]
  have hm2 : (ρ'.map (Prod.map ψ ψ)).map Prod.snd = ν := by
    rw [Measure.map_map measurable_snd hΨ]
    have : Prod.snd ∘ Prod.map ψ ψ = ψ ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map hψ measurable_snd, hρ'2, hρ2, Measure.map_map hψ hφ₀, hψφ,
      Measure.map_id]
  have hP : IsProbabilityMeasure (ρ'.map (Prod.map ψ ψ)) := by
    constructor
    have h := congrArg (fun r : Measure (Δ × X) => r univ) hm1
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      measure_univ] at h
    exact h
  have hdiag_meas : MeasurableSet {z : (Δ × X) × (Δ × X) | z.1.1 ≠ z.2.1} := by
    have : {z : (Δ × X) × (Δ × X) | z.1.1 ≠ z.2.1} = {z | e z.1.1 = e z.2.1}ᶜ := by
      ext z
      simp [he.injective.eq_iff]
    rw [this]
    exact (measurableSet_eq_fun (he.measurable.comp measurable_fst.fst)
      (he.measurable.comp measurable_snd.fst)).compl
  refine ⟨ρ'.map (Prod.map ψ ψ), hP, hm1, hm2, ?_, ?_⟩
  · rw [Measure.map_apply hΨ hdiag_meas]
    refine measure_mono_null (fun z hz => ?_) hρ'diag
    intro h
    exact hz (by simp only [Prod.map, ψ, h])
  · have hbadm : MeasurableSet {z : (Δ × X) × (Δ × X) | δ < dist z.1.2 z.2.2} :=
      measurableSet_lt measurable_const
        (continuous_dist.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))
    rw [map_measureReal_apply hΨ hbadm, measureReal_def]
    have hset : Prod.map ψ ψ ⁻¹' {z : (Δ × X) × (Δ × X) | δ < dist z.1.2 z.2.2}
        = {z | (z.1.2, z.2.2) ∈ {q : X × X | δ < dist q.1 q.2}} := rfl
    rw [hset]
    exact ENNReal.toReal_le_of_le_ofReal hε (hρ'bad.trans hρbad)

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- For `Δ` standard Borel, `{z : z.1.1 ≠ z.2.1}` is measurable in `(Δ × X) × (Δ × X)`. -/
lemma measurableSet_setOf_fst_ne :
    MeasurableSet {z : (Δ × X) × (Δ × X) | z.1.1 ≠ z.2.1} := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (α := Δ)
  have : {z : (Δ × X) × (Δ × X) | z.1.1 ≠ z.2.1} = {z | e z.1.1 = e z.2.1}ᶜ := by
    ext z
    simp [he.injective.eq_iff]
  rw [this]
  exact (measurableSet_eq_fun (he.measurable.comp measurable_fst.fst)
    (he.measurable.comp measurable_snd.fst)).compl

end Main

/-! ### [CCK16], Lemma 4.2 -/

section Conditional

open unitInterval

variable {Ω Δ X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Δ] [StandardBorelSpace Δ]
  [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **Conditional Strassen theorem** ([CCK16], Lemma 4.2, p. 3641, from Monrad and Philipp
(1991), Theorem 4). Let `D : Ω → Δ` (the conditioning variable, `Δ` standard Borel) and
`V : Ω → X` (`X` Polish) be measurable, `κ` a regular conditional law of `V` given `D`
(`(D, V) ∼ P_D ⊗ κ`), `G : Δ → X` a Markov kernel, and `U` a uniform variable on `[0, 1]`
independent of `(D, V)`. Let `δ ≥ 0` and let `ε'` be `P_D`-integrable with
`P(V ∈ A | D = d) ≤ G(A^δ | d) + ε'(d)` for every Borel `A` and `P_D`-almost every `d`, and
`∫ ε' dP_D ≤ ε`. Then there is a measurable `W : Ω → X` whose conditional law given `D` is `G`,
`(D, W) ∼ P_D ⊗ G`, with `P(d(V, W) > δ) ≤ ε`.

[CCK16] state it for `X = ℝ`, `δ, ε > 0` and a countably generated σ-field `𝒞` in place of
`σ(D)`, with the hypothesis `E[sup_A (P(V ∈ A | 𝒞) − G(A^δ | 𝒞))] ≤ ε`; here the supremum is
replaced by any integrable upper bound `ε'` (see the module docstring for the deviations). -/
theorem exists_conditional_coupling {D : Ω → Δ} (hD : Measurable D) {V : Ω → X}
    (hV : Measurable V) {U : Ω → I} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hind : IndepFun (fun ω => (D ω, V ω)) U P) {κ G : Kernel Δ X} [IsMarkovKernel κ]
    [IsMarkovKernel G] (hκ : P.map (fun ω => (D ω, V ω)) = P.map D ⊗ₘ κ) {δ : ℝ} (hδ : 0 ≤ δ)
    {ε' : Δ → ℝ} (hε' : Integrable ε' (P.map D))
    (hcond : ∀ᵐ d ∂(P.map D), StrassenCondition (κ d) (G d) δ (ε' d)) {ε : ℝ}
    (hε : ∫ d, ε' d ∂(P.map D) ≤ ε) :
    ∃ W : Ω → X, Measurable W ∧ P.map (fun ω => (D ω, W ω)) = P.map D ⊗ₘ G ∧
      P.real {ω | δ < dist (V ω) (W ω)} ≤ ε := by
  have hnn : 0 ≤ᵐ[P.map D] ε' := hcond.mono fun d hd => by
    simpa [cthickening_empty] using hd ∅ MeasurableSet.empty
  have hε0 : 0 ≤ ε := (integral_nonneg_of_ae hnn).trans hε
  have hVD : Measurable (fun ω => (D ω, V ω)) := hD.prodMk hV
  have hfc := fiberStrassenCondition_compProd hε' hcond hε
  have hfst : (P.map D ⊗ₘ κ).map Prod.fst = (P.map D ⊗ₘ G).map Prod.fst := by
    rw [← Measure.fst, ← Measure.fst, Measure.fst_compProd, Measure.fst_compProd]
  obtain ⟨π, hπP, hπ1, hπ2, hπdiag, hπbad⟩ :=
    exists_coupling_of_fiberStrassenCondition hfst hδ hε0 hfc
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty (Δ × X) := ⟨(D hΩ.some, V hΩ.some)⟩
  have : Nonempty X := ⟨(D hΩ.some, V hΩ.some).2⟩
  obtain ⟨W', hW', hVW⟩ :=
    StrassenCoupling.exists_measurable_map_prod_eq hVD hU hUlaw hind (π := π)
      (by rw [hπ1, hκ])
  have hjoint : Measurable (fun ω => ((D ω, V ω), W' ω)) := hVD.prodMk hW'
  refine ⟨fun ω => (W' ω).2, hW'.snd, ?_, ?_⟩
  · have hnull : P {ω | ¬ D ω = (W' ω).1} = 0 := by
      rw [← hπdiag, ← hVW, Measure.map_apply hjoint measurableSet_setOf_fst_ne]
      rfl
    have hae : (fun ω => (D ω, (W' ω).2)) =ᵐ[P] W' := by
      filter_upwards [ae_iff.2 hnull] with ω hω
      rw [hω]
    rw [Measure.map_congr hae, ← hπ2, ← hVW, Measure.map_map measurable_snd hjoint]
    rfl
  · have hbadm : MeasurableSet {z : (Δ × X) × (Δ × X) | δ < dist z.1.2 z.2.2} :=
      measurableSet_lt measurable_const
        (continuous_dist.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))
    rw [← hVW, map_measureReal_apply hjoint hbadm] at hπbad
    exact hπbad

/-- **[CCK16], Lemma 4.2, with `condDistrib`.** `exists_conditional_coupling` with `κ` the
regular conditional distribution `condDistrib V D P` of `V` given `D` (`P(V ∈ A | D = d)`). -/
theorem exists_conditional_coupling_condDistrib [Nonempty X] {D : Ω → Δ} (hD : Measurable D)
    {V : Ω → X} (hV : Measurable V) {U : Ω → I} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hind : IndepFun (fun ω => (D ω, V ω)) U P) {G : Kernel Δ X} [IsMarkovKernel G] {δ : ℝ}
    (hδ : 0 ≤ δ) {ε' : Δ → ℝ} (hε' : Integrable ε' (P.map D))
    (hcond : ∀ᵐ d ∂(P.map D), StrassenCondition (condDistrib V D P d) (G d) δ (ε' d)) {ε : ℝ}
    (hε : ∫ d, ε' d ∂(P.map D) ≤ ε) :
    ∃ W : Ω → X, Measurable W ∧ P.map (fun ω => (D ω, W ω)) = P.map D ⊗ₘ G ∧
      P.real {ω | δ < dist (V ω) (W ω)} ≤ ε :=
  exists_conditional_coupling hD hV hU hUlaw hind
    (compProd_map_condDistrib hD.aemeasurable hV.aemeasurable).symm hδ hε' hcond hε

/-- **Conditional coupling off an exceptional set of data** (the use of [CCK16], Lemma 4.2, in
the proofs of Theorems 2.2 and 2.3, pp. 3641 and 3644). Under the hypotheses of
`exists_conditional_coupling` on `D`, `V`, `U`, `κ`, `G`, let `F ⊆ Δ` be any set (not
necessarily measurable) such that `P(V ∈ A | D = d) ≤ G(A^δ | d) + ε₀` for every Borel `A` and
every `d ∉ F`, with `ε₀ ≥ 0`. Then there is a measurable `W` with `(D, W) ∼ P_D ⊗ G` and
`P(d(V, W) > δ) ≤ ε₀ + P_D(F)` (`P_D(F)` the outer probability). -/
theorem exists_conditional_coupling_off {D : Ω → Δ} (hD : Measurable D) {V : Ω → X}
    (hV : Measurable V) {U : Ω → I} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hind : IndepFun (fun ω => (D ω, V ω)) U P) {κ G : Kernel Δ X} [IsMarkovKernel κ]
    [IsMarkovKernel G] (hκ : P.map (fun ω => (D ω, V ω)) = P.map D ⊗ₘ κ) {δ : ℝ} (hδ : 0 ≤ δ)
    (F : Set Δ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hcond : ∀ d ∉ F, StrassenCondition (κ d) (G d) δ ε₀) :
    ∃ W : Ω → X, Measurable W ∧ P.map (fun ω => (D ω, W ω)) = P.map D ⊗ₘ G ∧
      P.real {ω | δ < dist (V ω) (W ω)} ≤ ε₀ + (P.map D).real F := by
  set m := P.map D with hm
  set F' := toMeasurable m F with hF'def
  have hF' : MeasurableSet F' := measurableSet_toMeasurable _ _
  have hint : Integrable (fun d => ε₀ + F'.indicator (1 : Δ → ℝ) d) m :=
    (integrable_const ε₀).add ((integrable_const (1 : ℝ)).indicator hF')
  refine exists_conditional_coupling hD hV hU hUlaw hind hκ hδ hint (ae_of_all _ fun d => ?_) ?_
  · by_cases hd : d ∈ F'
    · intro A _
      rw [indicator_of_mem hd, Pi.one_apply]
      have h1 : (κ d).real A ≤ 1 := measureReal_le_one
      have h2 : 0 ≤ (G d).real (cthickening δ A) := measureReal_nonneg
      linarith
    · have hdF : d ∉ F := fun h => hd (subset_toMeasurable _ _ h)
      simpa [indicator_of_notMem hd] using hcond d hdF
  · have h1 : Integrable (F'.indicator (1 : Δ → ℝ)) m := (integrable_const (1 : ℝ)).indicator hF'
    rw [integral_add (integrable_const _) h1, integral_indicator_one hF', integral_const,
      measureReal_def (s := F'), measure_toMeasurable, ← measureReal_def]
    simp

/-- **Non-vacuity of `exists_conditional_coupling`.** On `Ω = (Δ × ℝ) × [0, 1]` with law
`(m ⊗ δ₀) ⊗ Leb` (`m` any probability measure on a standard Borel `Δ`), let `D`, `V`, `U` be the
coordinates, so that `V = 0` almost surely, independently of `D`. Let `G` be the constant kernel
`(δ₀ + δ₁)/2`. The hypotheses of `exists_conditional_coupling` hold with `δ = ε' = ε = 1/2`, so
there is `W` independent of `D` with law `(δ₀ + δ₁)/2` (in particular not equal in law to `V`)
and `P(|V − W| > 1/2) ≤ 1/2`. -/
theorem exists_conditional_coupling_example (m : Measure Δ) [IsProbabilityMeasure m] :
    ∃ W : (Δ × ℝ) × I → ℝ, Measurable W ∧
      (((m ⊗ₘ Kernel.const Δ (Measure.dirac (0 : ℝ))).prod (volume : Measure I)).map
        fun ω => (ω.1.1, W ω)) = m ⊗ₘ Kernel.const Δ halfDiracs ∧
      ((m ⊗ₘ Kernel.const Δ (Measure.dirac (0 : ℝ))).prod (volume : Measure I)).real
        {ω | 1 / 2 < dist ω.1.2 (W ω)} ≤ 1 / 2 := by
  set μ := m ⊗ₘ Kernel.const Δ (Measure.dirac (0 : ℝ)) with hμ
  set P := μ.prod (volume : Measure I) with hP
  obtain ⟨-, hU, hUlaw, hind, hfst⟩ := randomization_hypotheses μ
  have hDV : (fun ω : (Δ × ℝ) × I => (ω.1.1, ω.1.2)) = Prod.fst := rfl
  have hD : Measurable (fun ω : (Δ × ℝ) × I => ω.1.1) := measurable_fst.fst
  have hlawD : P.map (fun ω : (Δ × ℝ) × I => ω.1.1) = m := by
    have : (fun ω : (Δ × ℝ) × I => ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_fst measurable_fst, hfst, ← Measure.fst,
      Measure.fst_compProd]
  have hκ : P.map (fun ω : (Δ × ℝ) × I => (ω.1.1, ω.1.2))
      = P.map (fun ω : (Δ × ℝ) × I => ω.1.1) ⊗ₘ Kernel.const Δ (Measure.dirac (0 : ℝ)) := by
    rw [hDV, hfst, hlawD]
  have hcond0 : StrassenCondition (Measure.dirac (0 : ℝ)) halfDiracs (1 / 2) (1 / 2) :=
    exists_coupling_dirac_halfDiracs.1
  have : IsProbabilityMeasure halfDiracs := by
    obtain ⟨π, hπP, -, hπ2, -⟩ := exists_coupling_dirac_halfDiracs.2
    rw [← hπ2]; infer_instance
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_conditional_coupling (P := P) hD measurable_fst.snd hU
    hUlaw (by rw [hDV]; exact hind) hκ (G := Kernel.const Δ halfDiracs) (δ := 1 / 2) (by norm_num)
    (ε' := fun _ => 1 / 2) (integrable_const _)
    (ae_of_all _ fun d => by simpa using hcond0) (ε := 1 / 2) (by simp)
  exact ⟨W, hW, by rw [hlaw, hlawD], hbad⟩

end Conditional

end CCKConditionalStrassen
end EmpiricalProcess
