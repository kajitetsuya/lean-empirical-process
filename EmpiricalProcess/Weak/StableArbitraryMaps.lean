/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.StableKernelCompactness
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Weak.Prohorov
import EmpiricalProcess.Weak.MarginalLimit

/-!
# Theorem 1.15.5, (iii) ⇒ (i), for arbitrary maps

van der Vaart and Wellner (2023), Theorem 1.15.5 (p. 117): for arbitrary maps `Xₙ : Ω → D`,
stable convergence to a tight limit (i) is claimed to be equivalent to (iii): `Xₙ` is
asymptotically tight and `E* f(Xₙ) 1_A` converges for every `f ∈ C_b(D)` and every `A` in an
intersection stable generator of `𝒜₀` that contains `Ω`. The book reduces arbitrary maps to
Borel measurable ones: by Prohorov's theorem the sequence may be assumed to converge weakly, and
Proposition 1.10.12 then gives Borel measurable maps `X̃ₙ` with `d(Xₙ, X̃ₙ) → 0` in outer
probability.

## The statement needs asymptotic measurability

As stated, (iii) ⇒ (i) is false for arbitrary maps: Prohorov's theorem needs asymptotic
measurability, which (iii) does not give, while (i) implies it (stable convergence implies weak
convergence, Lemma 1.3.8 (i)). `not_stableConv_of_asymptoticallyTight` is a counterexample: on
`Ω = Bool` with the trivial σ-field and `P = δ_true`, the constant sequence `Xₙ = 1_{true}`
satisfies (iii) for `𝒜₀ = {∅, Ω}` (generator `{Ω}`), but `E* g(Xₙ) = E* (1 − g)(Xₙ) = 1` for
`g(x) = max(0, min(x, 1))`, so no probability measure `L` can satisfy (1.15.1). The same example
shows that (iii) does not imply (ii) for arbitrary maps. With asymptotic measurability added to
(iii), the book's reduction goes through: `exists_stableConv_of_asymptoticallyMeasurable`.

## Main declarations

* `abs_outerExp_sub_le`: `|E* S − E* T| ≤ E* |S − T|` for bounded maps.
* `WeakConv.prodMk_self`, `tendsto_outerExp_abs_sub_of_distTendstoOuterProb`: if `Xα ⇝ L` and
  `d(Xα, Yα) → 0` in outer probability, then `E* |f(Xα) − f(Yα)| → 0` for every `f ∈ C_b(D)`
  (through the weak convergence of `(Xα, Yα)` to the law of `(X, X)`, `X ∼ L`).
* `StableConv.of_tendsto_outerExp_abs_sub`: stable convergence passes between nets with
  `E* |f(Xα) − f(Yα)| → 0` for every `f ∈ C_b(D)`.
* `exists_stableConv_of_asymptoticallyMeasurable`: **Theorem 1.15.5, (iii) ⇒ (i)** for
  arbitrary maps into a complete separable metric space, with asymptotic measurability added.
* `not_stableConv_of_asymptoticallyTight`: the counterexample to the book's form.

## Deviations

* `D` is a complete separable metric space, as in the Borel measurable case
  `exists_stableConv_of_asymptoticallyTight`, to which the proof reduces.
* Asymptotic measurability of `Xₙ` is an added hypothesis; it is necessary (see above).
* The book restricts the test functions to Lipschitz ones (Problem 1.15.2) for the reduction;
  this is not needed here, because `E* |f(Xₙ) − f(X̃ₙ)| → 0` holds for every `f ∈ C_b(D)` once
  `Xₙ` converges weakly.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

/-! ### Outer expectations of nearby maps -/

section OuterExp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
theorem IsBoundedMap.abs_sub {S T : Ω → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T) :
    IsBoundedMap fun ω => |S ω - T ω| := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  refine ⟨a + b, fun ω => ?_⟩
  rw [abs_abs]
  have h1 := abs_le.1 (ha ω)
  have h2 := abs_le.1 (hb ω)
  rw [abs_le]; constructor <;> linarith

omit [MeasurableSpace Ω] in
theorem IsBoundedMap.mul {S T : Ω → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T) :
    IsBoundedMap fun ω => S ω * T ω := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  refine ⟨a * b, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) ((abs_nonneg _).trans (ha ω))

/-- `|E* S − E* T| ≤ E* |S − T|` for bounded maps (subadditivity of the outer expectation). -/
theorem abs_outerExp_sub_le {S T : Ω → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T) :
    |outerExp μ S - outerExp μ T| ≤ outerExp μ fun ω => |S ω - T ω| := by
  have hD := hS.abs_sub hT
  have h1 : outerExp μ S ≤ outerExp μ T + outerExp μ fun ω => |S ω - T ω| :=
    (outerExp_mono hS (hT.add hD) fun ω => by
      linarith [le_abs_self (S ω - T ω)]).trans (outerExp_add_le hT hD)
  have h2 : outerExp μ T ≤ outerExp μ S + outerExp μ fun ω => |S ω - T ω| :=
    (outerExp_mono hT (hS.add hD) fun ω => by
      linarith [neg_abs_le (S ω - T ω)]).trans (outerExp_add_le hS hD)
  rw [abs_le]; constructor <;> linarith

end OuterExp

/-! ### Maps at outer-probability distance zero -/

section Pairs

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [PseudoMetricSpace D]
  [MeasurableSpace D] [OpensMeasurableSpace (D × D)]
  {X Y : ∀ i, Ω i → D} {L : Measure D}

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- If `Xα ⇝ L`, then `(Xα, Xα) ⇝ L ∘ (x ↦ (x, x))⁻¹` (continuous mapping). -/
theorem WeakConv.prodMk_self (h : WeakConv μ X l L) :
    WeakConv μ (fun i ω => (X i ω, X i ω)) l (L.map fun x => (x, x)) := by
  intro F
  have hm : Measurable fun x : D => (x, x) := measurable_id.prodMk measurable_id
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  exact h (F.compContinuous ⟨fun x => (x, x), by fun_prop⟩)

/-- If `Xα ⇝ L` and `d(Xα, Yα) → 0` in outer probability, then `E* |f(Xα) − f(Yα)| → 0` for
every bounded continuous `f`: the pairs `(Xα, Yα)` converge weakly to the law of `(X, X)` with
`X ∼ L` (Lemma 1.10.2 (i)), and `(x, y) ↦ |f(x) − f(y)|` is bounded, continuous and zero on the
diagonal. No tightness or separability of `L` is needed. -/
theorem tendsto_outerExp_abs_sub_of_distTendstoOuterProb [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) (hXY : DistTendstoOuterProb μ X Y l) (f : D →ᵇ ℝ) :
    Tendsto (fun i => outerExp (μ i) fun ω => |f (X i ω) - f (Y i ω)|) l (𝓝 0) := by
  have hm : Measurable fun x : D => (x, x) := measurable_id.prodMk measurable_id
  have hpair : WeakConv μ (fun i ω => (X i ω, Y i ω)) l (L.map fun x => (x, x)) := by
    refine h.prodMk_self.of_distTendstoOuterProb fun ε hε => (hXY ε hε).congr fun i => ?_
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have hb : ∀ p : D × D, ‖|f p.1 - f p.2|‖ ≤ 2 * ‖f‖ := fun p => by
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm p.1))
    have h2 := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm p.2))
    rw [abs_le]; constructor <;> linarith
  set F : D × D →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => |f p.1 - f p.2|) (by fun_prop) (2 * ‖f‖) hb
  have key := hpair F
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable] at key
  simpa [F] using key

end Pairs

section Stable

variable {ι Ω D : Type*} [TopologicalSpace D] [MeasurableSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : Filter ι}

omit [MeasurableSpace D] in
/-- For a bounded `Z`, `|E* f(Xα) Z − E* f(Yα) Z| → 0` whenever `E* |f(Xα) − f(Yα)| → 0`. -/
theorem tendsto_dist_outerExp_mul {X Y : ι → Ω → D} {f : D →ᵇ ℝ}
    (hXY : Tendsto (fun i => outerExp μ fun ω => |f (X i ω) - f (Y i ω)|) l (𝓝 0))
    {Z : Ω → ℝ} (hZb : IsBoundedMap Z) :
    Tendsto (fun i => dist (outerExp μ fun ω => f (Y i ω) * Z ω)
      (outerExp μ fun ω => f (X i ω) * Z ω)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hZb
  set C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbZ : IsBoundedMap Z := ⟨C, hC⟩
  have hlim : Tendsto (fun i => C' * outerExp μ fun ω => |f (X i ω) - f (Y i ω)|) l
      (𝓝 (C' * 0)) := hXY.const_mul C'
  rw [mul_zero] at hlim
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) hlim
  have hX := (isBoundedMap_comp f (X i)).mul hbZ
  have hY := (isBoundedMap_comp f (Y i)).mul hbZ
  have hD := (isBoundedMap_comp f (X i)).abs_sub (isBoundedMap_comp f (Y i))
  rw [Real.dist_eq, abs_sub_comm, ← outerExp_const_mul hD hC']
  refine (abs_outerExp_sub_le hX hY).trans (outerExp_mono (hX.abs_sub hY) ?_ fun ω => ?_)
  · obtain ⟨c, hc⟩ := hD
    exact ⟨C' * c, fun ω => by
      rw [abs_mul, abs_of_pos hC']; exact mul_le_mul_of_nonneg_left (hc ω) hC'.le⟩
  · show |f (X i ω) * Z ω - f (Y i ω) * Z ω| ≤ C' * |f (X i ω) - f (Y i ω)|
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC ω).trans (le_max_left _ _)) (abs_nonneg _)

/-- **Stable convergence passes to nets at outer-expectation distance zero**: if `Yα` converges
`m₀`-stably to `L` and `E* |f(Xα) − f(Yα)| → 0` for every `f ∈ C_b(D)`, then `Xα` converges
`m₀`-stably to `L`. -/
theorem StableConv.of_tendsto_outerExp_abs_sub {X Y : ι → Ω → D}
    {L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)} (h : StableConv μ m₀ Y l L)
    (hXY : ∀ f : D →ᵇ ℝ,
      Tendsto (fun i => outerExp μ fun ω => |f (X i ω) - f (Y i ω)|) l (𝓝 0)) :
    StableConv μ m₀ X l L := fun f Z hZ hZb =>
  (h f Z hZ hZb).congr_dist (tendsto_dist_outerExp_mul (hXY f) hZb)

end Stable

/-! ### Theorem 1.15.5, (iii) ⇒ (i), for arbitrary maps -/

section Theorem

variable {Ω D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 1.15.5, (iii) ⇒ (i)** (p. 117), for **arbitrary maps** into a complete separable
metric space, with asymptotic measurability added to (iii). Let `𝒢` be a π-system with
`Ω ∈ 𝒢` that generates the sub-σ-field `m₀`. If the sequence of maps `Xₙ : Ω → D` (not
necessarily measurable) is asymptotically tight and asymptotically measurable, and `E* f(Xₙ) 1_A`
converges for every `f ∈ C_b(D)` and every `A ∈ 𝒢`, then there is a probability measure `L` on
`(D × Ω, ℬ ⊗ m₀)` with a tight `D`-marginal to which `Xₙ` converges `m₀`-stably.

The proof is the book's reduction: Prohorov's theorem with the convergence of `E* f(Xₙ)` (the
case `A = Ω`) gives `Xₙ ⇝ L₀` for a tight `L₀`; Proposition 1.10.12 gives Borel measurable `X̃ₙ`
with `d(X̃ₙ, Xₙ) → 0` in outer probability; then `E* |f(Xₙ) − f(X̃ₙ)| → 0` for every
`f ∈ C_b(D)`, so (iii) holds for `X̃ₙ`, the Borel measurable case
`exists_stableConv_of_asymptoticallyTight` applies, and the stable limit transfers back.
Asymptotic measurability cannot be dropped (`not_stableConv_of_asymptoticallyTight`). -/
theorem exists_stableConv_of_asymptoticallyMeasurable [CompleteSpace D]
    [SecondCountableTopology D] (hm : m₀ ≤ mΩ) {X : ℕ → Ω → D}
    (htight : AsymptoticallyTight (fun _ : ℕ => μ) X atTop)
    (hmeas : AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop)
    {𝒢 : Set (Set Ω)} (hgen : m₀ = MeasurableSpace.generateFrom 𝒢) (hpi : IsPiSystem 𝒢)
    (huniv : univ ∈ 𝒢)
    (hconv : ∀ (f : D →ᵇ ℝ), ∀ A ∈ 𝒢, ∃ c : ℝ,
      Tendsto (fun n => outerExp μ fun ω => f (X n ω) * A.indicator 1 ω) atTop (𝓝 c)) :
    ∃ L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤
        @Measure.map _ _ (@Prod.instMeasurableSpace D Ω _ m₀) _ Prod.fst L K) ∧
      StableConv μ m₀ X atTop L := by
  have hlim : ∀ f : D →ᵇ ℝ, ∃ a : ℝ,
      Tendsto (fun n => outerExp μ fun ω => f (X n ω)) atTop (𝓝 a) := fun f => by
    obtain ⟨c, hc⟩ := hconv f univ huniv
    exact ⟨c, by simpa using hc⟩
  obtain ⟨L₀, hL₀p, hL₀t, hW⟩ := exists_weakConv_of_tendsto_outerExp htight hmeas hlim
  obtain ⟨Y, hYm, hYX⟩ := exists_measurable_distTendstoOuterProb hW
    ⟨univ, TopologicalSpace.isSeparable_univ_iff.2 inferInstance, by simp⟩
    ⟨fun n => 1 / ((n : ℝ) + 1), fun n => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hXY : DistTendstoOuterProb (fun _ : ℕ => μ) X Y atTop := fun ε hε =>
    (hYX ε hε).congr fun n => by simp_rw [dist_comm]
  have hdiff : ∀ f : D →ᵇ ℝ,
      Tendsto (fun n => outerExp μ fun ω => |f (X n ω) - f (Y n ω)|) atTop (𝓝 0) :=
    tendsto_outerExp_abs_sub_of_distTendstoOuterProb hW hXY
  have hWY : WeakConv (fun _ : ℕ => μ) Y atTop L₀ := hW.of_distTendstoOuterProb hXY
  have htY := hWY.asymptoticallyTight_of_isTight hL₀t
  have hconvY : ∀ (f : D →ᵇ ℝ), ∀ A ∈ 𝒢, ∃ c : ℝ,
      Tendsto (fun n => outerExp μ fun ω => f (Y n ω) * A.indicator 1 ω) atTop (𝓝 c) := by
    intro f A hA
    obtain ⟨c, hc⟩ := hconv f A hA
    refine ⟨c, hc.congr_dist ?_⟩
    have hb : IsBoundedMap (A.indicator (1 : Ω → ℝ)) := ⟨1, fun ω => by
      by_cases hω : ω ∈ A <;> simp [hω]⟩
    have := tendsto_dist_outerExp_mul (hdiff f) hb
    simpa only [dist_comm] using this
  obtain ⟨L, hLp, hLt, hS⟩ :=
    exists_stableConv_of_asymptoticallyTight hm hYm htY hgen hpi huniv hconvY
  exact ⟨L, hLp, hLt, hS.of_tendsto_outerExp_abs_sub hdiff⟩

/-- Non-vacuity of `exists_stableConv_of_asymptoticallyMeasurable` with a nontrivial σ-field:
on `Ω = ℝ` with the standard Gaussian law and `m₀` the Borel σ-field, the constant sequence
`Xₙ(ω) = ω` satisfies all hypotheses (with the generator of all Borel sets). -/
example : ∃ L : Measure (ℝ × ℝ), IsProbabilityMeasure L ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L.map Prod.fst K) ∧
    StableConv (gaussianReal 0 1) inferInstance (fun (_ : ℕ) (ω : ℝ) => ω) atTop L := by
  have hX : Measurable fun ω : ℝ => ω := measurable_id
  have hW : WeakConv (fun _ : ℕ => gaussianReal 0 1) (fun (_ : ℕ) (ω : ℝ) => ω) atTop
      (gaussianReal 0 1) := fun f => by
    refine tendsto_const_nhds.congr fun n => ?_
    rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp hX)]
  exact exists_stableConv_of_asymptoticallyMeasurable le_rfl
    hW.asymptoticallyTight_of_polishSpace hW.asymptoticallyMeasurable
    MeasurableSpace.generateFrom_measurableSet.symm MeasurableSpace.isPiSystem_measurableSet
    (by simp only [mem_ofPred_eq, MeasurableSet.univ])
    fun f A _ => ⟨_, tendsto_const_nhds⟩

end Theorem

/-! ### The counterexample to the book's form -/

section Counterexample

/-- On `Bool` with the trivial σ-field and `P = δ_true`, the outer expectation of any map is its
maximum (every measurable majorant is constant). -/
theorem outerExp_dirac_bot (T : Bool → ℝ) :
    @outerExp Bool ⊥ (@Measure.dirac Bool ⊥ true) T = max (T true) (T false) := by
  let _ : MeasurableSpace Bool := ⊥
  have hT : IsBoundedMap T := ⟨max |T true| |T false|, fun b => by
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _⟩
  refine le_antisymm ?_ ?_
  · refine outerExp_le_of_le_const hT fun b => ?_
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  · refine le_outerExp hT fun U hU _ hTU => ?_
    have hc : ∀ b, U b = U true := fun b => by
      rcases MeasurableSpace.measurableSet_bot_iff.1 (hU (measurableSet_singleton (U true))) with
        h0 | h0
      · exact absurd (show true ∈ U ⁻¹' {U true} from rfl) (h0 ▸ notMem_empty true)
      · exact (show b ∈ U ⁻¹' {U true} from h0 ▸ mem_univ b)
    have hint : ∫ b, U b ∂(Measure.dirac true) = U true := by
      rw [show U = fun _ => U true from funext hc]
      simp
    rw [hint]
    exact max_le (hTU true) ((hTU false).trans (hc false).le)

/-- **Theorem 1.15.5, (iii) ⇒ (i), fails for arbitrary maps** (p. 117). On `Ω = Bool` with the
trivial σ-field `𝒜 = 𝒜₀ = {∅, Ω}` (generated by the π-system `{Ω}`) and `P = δ_true`, the
constant sequence `Xₙ = 1_{true}` of (non-measurable) maps into `ℝ` is asymptotically tight and
`E* f(Xₙ) 1_A` converges for every `f ∈ C_b(ℝ)` and `A ∈ {Ω}` (statement (iii)), but it is not
asymptotically measurable and converges stably to no measure `L` (statement (i) fails). With
`g(x) = max(0, min(x, 1))`, `E* g(Xₙ) = E* (1 − g)(Xₙ) = 1`, while
`∫ g dL + ∫ (1 − g) dL = 1`. -/
theorem not_stableConv_of_asymptoticallyTight :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure[mΩ] Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ),
      (⊥ : MeasurableSpace Ω) = MeasurableSpace.generateFrom {univ} ∧
      AsymptoticallyTight (fun _ : ℕ => μ) X atTop ∧
      (∀ (f : ℝ →ᵇ ℝ), ∀ A ∈ ({univ} : Set (Set Ω)), ∃ c : ℝ,
        Tendsto (fun n => outerExp μ fun ω => f (X n ω) * A.indicator 1 ω) atTop (𝓝 c)) ∧
      ¬ AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop ∧
      ¬ ∃ L : Measure[@Prod.instMeasurableSpace ℝ Ω _ ⊥] (ℝ × Ω), StableConv μ ⊥ X atTop L := by
  let mB : MeasurableSpace Bool := ⊥
  set μ : Measure Bool := Measure.dirac true
  set X : ℕ → Bool → ℝ := fun _ b => if b then 1 else 0 with hXdef
  -- the clamp `g(x) = max(0, min(x, 1))` and `1 − g`
  set g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (min x 1), by fun_prop⟩ 1 fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := le_max_left (0 : ℝ) (min x 1)
      have h2 := le_max_left (0 : ℝ) (min y 1)
      have h3 : max 0 (min x 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      have h4 : max 0 (min y 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      rw [abs_le]; constructor <;> linarith
  have hg1 : g 1 = 1 := by simp [g]
  have hg0 : g 0 = 0 := by simp [g]
  have hEg : ∀ n, outerExp μ (fun ω => g (X n ω)) = 1 := fun n => by
    rw [outerExp_dirac_bot]; simp [X, hg1, hg0]
  have hEg' : ∀ n, outerExp μ (fun ω => (1 - g) (X n ω)) = 1 := fun n => by
    rw [outerExp_dirac_bot]; simp [X, hg1, hg0]
  refine ⟨Bool, ⊥, μ, inferInstance, X, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm bot_le (MeasurableSpace.generateFrom_le fun s hs => ?_)
    rw [mem_singleton_iff.1 hs]
    exact MeasurableSet.univ
  · intro ε hε
    refine ⟨Icc 0 1, isCompact_Icc, fun δ hδ => ?_⟩
    have : ∀ n, μ {ω | X n ω ∉ Metric.thickening δ (Icc 0 1)} = 0 := fun n => by
      have : {ω | X n ω ∉ Metric.thickening δ (Icc (0 : ℝ) 1)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        refine Metric.self_subset_thickening hδ _ ?_
        cases ω <;> simp [X]
      rw [this, measure_empty]
    simp [this]
  · intro f A hA
    exact ⟨outerExp μ fun ω => f (X 0 ω) * A.indicator 1 ω, tendsto_const_nhds.congr fun n => rfl⟩
  · intro hmeas
    have h := hmeas g
    have hinner : ∀ n, innerExp μ (fun ω => g (X n ω)) = 0 := fun n => by
      rw [innerExp, outerExp_dirac_bot]; simp [X, hg1, hg0]
    simp only [hEg, hinner, sub_zero] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · rintro ⟨L, hL⟩
    have hP : IsProbabilityMeasure L := hL.isProbabilityMeasure
    have hZ : Measurable[⊥] fun _ : Bool => (1 : ℝ) := measurable_const
    have hZb : IsBoundedMap fun _ : Bool => (1 : ℝ) := ⟨1, fun _ => by simp⟩
    have h1 := hL g _ hZ hZb
    have h2 := hL (1 - g) _ hZ hZb
    simp only [mul_one] at h1 h2
    simp only [hEg, hEg'] at h1 h2
    have e1 := tendsto_nhds_unique tendsto_const_nhds h1
    have e2 := tendsto_nhds_unique tendsto_const_nhds h2
    have hi : ∀ F : ℝ →ᵇ ℝ, Integrable (fun p : ℝ × Bool => F p.1) L := fun F =>
      Integrable.of_bound (F.continuous.measurable.comp measurable_fst).aestronglyMeasurable
        ‖F‖ (ae_of_all _ fun p => F.norm_coe_le_norm p.1)
    rw [show (fun p : ℝ × Bool => (1 - g) p.1) = fun p => 1 - g p.1 from rfl,
      integral_sub (integrable_const 1) (hi g)] at e2
    simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at e2
    linarith

/-- Non-vacuity of `exists_stableConv_of_asymptoticallyMeasurable` for **non-measurable** maps: on
`Ω = Bool` with the trivial σ-field and `P = δ_true`, the maps `Xₙ = (n + 1)⁻¹ 1_{true}` are not
measurable, but they are asymptotically tight and asymptotically measurable
(`E* f(Xₙ) − E_* f(Xₙ) = |f((n + 1)⁻¹) − f(0)| → 0`), and `E* f(Xₙ) 1_Ω → f(0)`; so they
converge stably relative to `𝒜₀ = {∅, Ω}`. -/
example : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure[mΩ] Ω) (_ : IsProbabilityMeasure μ)
    (X : ℕ → Ω → ℝ), ¬ Measurable (X 0) ∧
      ∃ L : Measure[@Prod.instMeasurableSpace ℝ Ω _ ⊥] (ℝ × Ω), StableConv μ ⊥ X atTop L := by
  let mB : MeasurableSpace Bool := ⊥
  set μ : Measure Bool := Measure.dirac true
  set X : ℕ → Bool → ℝ := fun n b => if b then ((n : ℝ) + 1)⁻¹ else 0 with hXdef
  have hEX : ∀ (f : ℝ → ℝ) n, outerExp μ (fun ω => f (X n ω)) = max (f ((n : ℝ) + 1)⁻¹) (f 0) :=
    fun f n => by rw [outerExp_dirac_bot]; simp [X]
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨Bool, ⊥, μ, inferInstance, X, fun hX => ?_, ?_⟩
  · -- `X 0 = 1_{true}` is not measurable for the trivial σ-field
    rcases MeasurableSpace.measurableSet_bot_iff.1 (hX (measurableSet_singleton (1 : ℝ))) with
      h0 | h0
    · have : true ∈ X 0 ⁻¹' {1} := by simp [X]
      rw [h0] at this
      exact this
    · have : false ∈ X 0 ⁻¹' {1} := h0 ▸ mem_univ false
      simp [X] at this
  have htight : AsymptoticallyTight (fun _ : ℕ => μ) X atTop := by
    intro ε hε
    refine ⟨Icc 0 1, isCompact_Icc, fun δ hδ => ?_⟩
    have : ∀ n, μ {ω | X n ω ∉ Metric.thickening δ (Icc 0 1)} = 0 := fun n => by
      have : {ω | X n ω ∉ Metric.thickening δ (Icc (0 : ℝ) 1)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        refine Metric.self_subset_thickening hδ _ ?_
        cases ω
        · simp [X]
        · simp only [X, ite_true, mem_Icc]
          exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])⟩
      rw [this, measure_empty]
    simp [this]
  have hmeas : AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop := by
    intro f
    have hin : ∀ n, innerExp μ (fun ω => f (X n ω)) = min (f ((n : ℝ) + 1)⁻¹) (f 0) := fun n => by
      rw [innerExp, outerExp_dirac_bot]
      simp only [X, ite_true, Bool.false_eq_true, ite_false]
      rw [max_neg_neg, neg_neg]
    simp only [hEX, hin]
    have ha := (f.continuous.tendsto 0).comp hlim
    have := (ha.max (tendsto_const_nhds (x := f 0))).sub (ha.min (tendsto_const_nhds (x := f 0)))
    simpa [Function.comp_def] using this
  obtain ⟨L, -, -, hS⟩ := exists_stableConv_of_asymptoticallyMeasurable (m₀ := ⊥) le_rfl htight
    hmeas (𝒢 := {univ}) (le_antisymm bot_le (MeasurableSpace.generateFrom_le fun s hs => by
      rw [mem_singleton_iff.1 hs]; exact MeasurableSet.univ)) (fun s hs t ht _ => by
        rw [mem_singleton_iff.1 hs, mem_singleton_iff.1 ht, univ_inter]; exact mem_singleton _)
    (mem_singleton _) fun f A hA => ⟨f 0, by
      rw [mem_singleton_iff.1 hA]
      simp only [indicator_univ, Pi.one_apply, mul_one, hEX]
      have ha := (f.continuous.tendsto 0).comp hlim
      simpa [Function.comp_def] using ha.max (tendsto_const_nhds (x := f 0))⟩
  exact ⟨L, hS⟩

end Counterexample

end EmpiricalProcess
