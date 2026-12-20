/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Lifting
import EmpiricalProcess.Symmetrization.SeparableModification

/-!
# Separable versions through consistent liftings: Theorem 2.3.18

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.3.3,
Theorem 2.3.18 (p. 182) and its use with Theorem 2.3.16 (p. 181).

Let `ρ` be a consistent lifting of `L_∞(P)` (`IsConsistentLifting`, Proposition 2.3.17). For a
class `𝓕` that is separable in `L_r(P)`, the book defines a pointwise separable version by
`f̃ = ρ f` for bounded classes and by `f̃ = ψ⁻¹ ∘ ρ(ψ ∘ f)` in general, for a strictly monotone
bijection `ψ` of the extended real line onto a compact interval. Here `ψ = arctan`.

## Main definitions

* `IsSeparableLp P r 𝓕`: `𝓕` has a countable subset that is dense in `𝓕` for `eLpNorm · r P`.
* `liftingVersion ρ f = tan ∘ ρ(arctan ∘ f)`.

## Main results

* `IsConsistentLifting.exists_countable_ae_mem_open`: the measure-theoretic core of the proof
  of Theorem 2.3.18 (p. 182): for a set `𝓗` of essentially bounded functions and an open
  `O ⊆ ℝⁿ` there are a countable `𝓓 ⊆ 𝓗` and a `Pⁿ`-null set off which
  `(ρ h(x₁), …, ρ h(xₙ)) ∈ O` for some `h ∈ 𝓗` implies the same for some `h ∈ 𝓓`.
* `IsConsistentLifting.exists_countable_forall_mem_open`: the same, uniformly over a countable
  family of subclasses and all open sets.
* `IsConsistentLifting.exists_countable_forall_tendsto`: **Theorem 2.3.18** in its general
  form: for every `L_r(P)`-separable class `𝓕` and every map `T` with `T f` essentially bounded,
  there is a countable `𝓖 ⊆ 𝓕` such that, off `Pⁿ`-null sets, every `f ∈ 𝓕` is the `L_r(P)` limit
  of a sequence `gₘ ∈ 𝓖` with `ρ(T gₘ)(xᵢ) → ρ(T f)(xᵢ)` at the sample points.
* `IsConsistentLifting.isPointwiseSeparableLp_image`: **Theorem 2.3.18** for classes of
  essentially bounded functions, with the book's linear and multiplicative version `f̃ = ρ f`.
* `IsConsistentLifting.exists_countable_tendsto_liftingVersion`: **Theorem 2.3.18** for
  arbitrary classes, with `f̃ = tan ∘ ρ(arctan ∘ f)`; convergence holds in the compactified
  coordinates `ρ(arctan ∘ f)` and, in `ℝ`, wherever `|ρ(arctan ∘ f)(xᵢ)| < π/2`.
* `exists_isPointwiseSeparableLp_version`: Theorem 2.3.18 for essentially bounded members, from
  the cited existence of consistent liftings (`ConsistentLiftingExistence`).
* `IsConsistentLifting.isWeakGlivenkoCantelli_iff`: Theorem 2.3.16 applied to this version: a
  separable class of essentially bounded functions is weak Glivenko–Cantelli iff `ρ '' 𝓕` is and
  `sup_f ℙₙ|f − ρ f| → 0` in outer probability.
* `IsConsistentLifting.isPMeasurableClass_image`: for a complete probability space, `ρ '' 𝓕` is
  `P`-measurable (Definition 2.3.3).

## Deviations from the book

* The countable family of open subsets of `𝓕` in the book's proof is replaced by any countable
  family `U` of subclasses; for `L_r(P)` it is the family of `L_r` balls around a countable dense
  subset, and `r ∈ (0, ∞]` is arbitrary (the quasi-triangle inequality suffices).
* No measurability of the members of `𝓕` is needed for the essentially bounded form beyond
  membership in `L_∞`, and the probability space need not be complete (see the module docstring
  of `EmpiricalProcess.Donsker.Lifting`); completeness is used only for measurability of the
  version (`IsConsistentLifting.isPMeasurableClass_image`).
* **Unbounded classes.** For unbounded classes the book's version `ψ⁻¹ ∘ ρ(ψ ∘ f)` takes values
  in the extended real line wherever `ρ(ψ ∘ f) = ψ(±∞)`, and the theorem as printed (a version
  consisting of real measurable functions) can fail. Example: on `[0, 1]` with Lebesgue measure
  and `r = 1`, let `f_c(t) = |t − c|^{-1/2}` (and `f_c(c) = 0`), `c ∈ [0, 1]`. The map
  `c ↦ f_c` is continuous and injective into `L₁`, so the class is separable. If a real version
  `f̃_c = f_c` a.e. were pointwise separable with countable separant `{f̃_q : q ∈ Q}` and `n = 1`,
  then for almost every `t` (off the separability null set, `Q`, and the null sets where
  `f̃_q ≠ f_q`) the approximation of `f̃_t` would need `q_m → t` in `L₁`, hence `q_m → t`, and
  then `f̃_{q_m}(t) = |t − q_m|^{-1/2} → ∞ ≠ f̃_t(t)`. So the theorem as printed requires the
  version to be allowed extended real values, which the book's construction produces but its
  definition and theorem statement do not mention; otherwise it needs bounded members. This
  file proves both correct forms. The counterexample is not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal

universe u

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- **Separability in `L_r(P)`** (Theorem 2.3.18, p. 182): some countable `𝓓 ⊆ 𝓕` is dense in
`𝓕` for `eLpNorm · r P`. -/
def IsSeparableLp (P : Measure 𝒳) (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∃ 𝓓 ⊆ 𝓕, 𝓓.Countable ∧ ∀ f ∈ 𝓕, ∀ ε : ℝ≥0∞, 0 < ε → ∃ d ∈ 𝓓, eLpNorm (d - f) r P < ε

theorem tendsto_inv_natCast_add_one_ennreal :
    Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
  have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def, Nat.cast_add] using this

/-- Balls around a dense subset form a neighbourhood basis for `L_r(P)` convergence, for any
`r` (through the quasi-triangle inequality `eLpNorm_add_le'`). -/
theorem exists_mem_lpBall_forall_lt {r : ℝ≥0∞} {𝓓 : Set (𝒳 → ℝ)} {f : 𝒳 → ℝ}
    (hD : ∀ ε : ℝ≥0∞, 0 < ε → ∃ d ∈ 𝓓, eLpNorm (d - f) r P < ε) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ d ∈ 𝓓, ∃ m : ℕ, eLpNorm (f - d) r P < ((m : ℝ≥0∞) + 1)⁻¹ ∧
      ∀ g : 𝒳 → ℝ, eLpNorm (g - d) r P < ((m : ℝ≥0∞) + 1)⁻¹ → eLpNorm (g - f) r P < ε := by
  set C := ENNReal.LpAddConst r
  have hC : C ≠ ∞ := (ENNReal.LpAddConst_lt_top r).ne
  have h0 := tendsto_inv_natCast_add_one_ennreal
  have ht : Tendsto (fun m : ℕ => C * (((m : ℝ≥0∞) + 1)⁻¹ + ((m : ℝ≥0∞) + 1)⁻¹)) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (h0.add h0) (Or.inr hC)
    simpa using this
  obtain ⟨m, hm⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  obtain ⟨d, hdD, hd⟩ := hD ((m : ℝ≥0∞) + 1)⁻¹ (ENNReal.inv_pos.2 (by simp))
  refine ⟨d, hdD, m, by rwa [eLpNorm_sub_comm], fun g hg => ?_⟩
  calc eLpNorm (g - f) r P = eLpNorm ((g - d) + (d - f)) r P := by
        congr 1; abel
    _ ≤ C * (eLpNorm (g - d) r P + eLpNorm (d - f) r P) := eLpNorm_add_le' r
    _ ≤ C * (((m : ℝ≥0∞) + 1)⁻¹ + ((m : ℝ≥0∞) + 1)⁻¹) := by gcongr
    _ < ε := hm

section Lifting

variable [IsProbabilityMeasure P] {ρ : (𝒳 → ℝ) → 𝒳 → ℝ}
  {ρn : ∀ n : ℕ, ((Fin n → 𝒳) → ℝ) → (Fin n → 𝒳) → ℝ}

/-- **The core of the proof of Theorem 2.3.18** (p. 182). Let `ρ` be a consistent lifting,
`𝓗` an indexed set of essentially bounded functions `u i` and `O ⊆ ℝⁿ` open. There are a
countable `𝓓 ⊆ 𝓗` and a `Pⁿ`-null set off which, whenever `(ρ (u i)(x₁), …, ρ (u i)(xₙ)) ∈ O`
for some `i ∈ 𝓗`, the same holds for some `j ∈ 𝓓`. Proof as in the book: choose `𝓓` with
`Pⁿ(⋃_{j ∈ 𝓓} A_j)` maximal, where `A_i = {x : (ρ(u i)(xₖ))ₖ ∈ O}`; then `1_{A_i} ≤ 1_{A_𝓓}`
almost everywhere, hence `ρₙ 1_{A_i} ≤ ρₙ 1_{A_𝓓}` everywhere, and `1_{A_i} ≤ ρₙ 1_{A_i}` by
the open-set property of liftings applied to the fixed points `ρₙ(ρ(u i) ∘ πₖ) = ρ(u i) ∘ πₖ`. -/
theorem IsConsistentLifting.exists_countable_ae_mem_open (hρ : IsConsistentLifting P ρ ρn)
    {ι : Type*} {u : ι → 𝒳 → ℝ} {𝓗 : Set ι} (hu : ∀ i ∈ 𝓗, MemLp (u i) ∞ P) (n : ℕ)
    {O : Set (Fin n → ℝ)} (hO : IsOpen O) :
    ∃ 𝓓 ⊆ 𝓗, 𝓓.Countable ∧ ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ i ∈ 𝓗,
      (fun k => ρ (u i) (x k)) ∈ O → ∃ j ∈ 𝓓, (fun k => ρ (u j) (x k)) ∈ O := by
  classical
  set ν : Measure (Fin n → 𝒳) := Measure.pi fun _ : Fin n => P with hν
  have hmp : ∀ k : Fin n, MeasurePreserving (fun x : Fin n → 𝒳 => x k) ν P :=
    fun k => measurePreserving_eval (fun _ => P) k
  set A : ι → Set (Fin n → 𝒳) := fun i => {x | (fun k => ρ (u i) (x k)) ∈ O} with hA
  have hρm : ∀ i ∈ 𝓗, MemLp (ρ (u i)) ∞ P := fun i hi =>
    (hu i hi).ae_eq (hρ.isLifting.ae_eq (hu i hi)).symm
  have hcoord : ∀ i ∈ 𝓗, ∀ k, MemLp (fun x : Fin n → 𝒳 => ρ (u i) (x k)) ∞ ν :=
    fun i hi k => (hρm i hi).comp_measurePreserving (hmp k)
  have hAm : ∀ i ∈ 𝓗, NullMeasurableSet (A i) ν := by
    intro i hi
    have : AEMeasurable (fun x : Fin n → 𝒳 => fun k => ρ (u i) (x k)) ν :=
      AEMeasurable.of_eval fun k => (hcoord i hi k).aestronglyMeasurable.aemeasurable
    exact this.nullMeasurable hO.measurableSet
  -- a countable subclass with maximal measure of the union
  set S : Set ℝ≥0∞ := {m | ∃ 𝓓 ⊆ 𝓗, 𝓓.Countable ∧ ν (⋃ j ∈ 𝓓, A j) = m}
  have hSne : S.Nonempty := ⟨_, ∅, empty_subset _, countable_empty, rfl⟩
  obtain ⟨v, -, hv, hvS⟩ := exists_seq_tendsto_sSup hSne (OrderTop.bddAbove S)
  choose Dk hDkH hDkc hDkv using hvS
  set 𝓓 := ⋃ m, Dk m
  have hDH : 𝓓 ⊆ 𝓗 := iUnion_subset hDkH
  have hDc : 𝓓.Countable := countable_iUnion hDkc
  set B := ⋃ j ∈ 𝓓, A j with hB
  have hBm : NullMeasurableSet B ν :=
    NullMeasurableSet.biUnion hDc fun j hj => hAm j (hDH hj)
  have hDmax : ν B = sSup S := by
    apply le_antisymm (le_sSup (show ν B ∈ S from ⟨𝓓, hDH, hDc, rfl⟩))
    refine le_of_tendsto' hv fun m => ?_
    rw [← hDkv m]
    exact measure_mono (biUnion_subset_biUnion_left (subset_iUnion Dk m))
  have hnull : ∀ i ∈ 𝓗, ν (A i \ B) = 0 := by
    intro i hi
    have hle : ν (⋃ j ∈ insert i 𝓓, A j) ≤ sSup S :=
      le_sSup (show ν (⋃ j ∈ insert i 𝓓, A j) ∈ S from
        ⟨insert i 𝓓, insert_subset hi hDH, hDc.insert i, rfl⟩)
    rw [biUnion_insert, ← hB, ← hDmax, union_comm, ← union_sdiff_self,
      measure_union₀ ((hAm i hi).diff hBm) disjoint_sdiff_right.aedisjoint] at hle
    have : ν (A i \ B) ≤ 0 :=
      ENNReal.le_of_add_le_add_left (measure_ne_top ν B) (by simpa using hle)
    exact nonpos_iff_eq_zero.1 this
  -- the lifting step
  refine ⟨𝓓, hDH, hDc, ?_⟩
  set σ := ρn n
  have hσ : IsLifting ν σ := hρ.isLifting_pi n
  set E : (Fin n → 𝒳) → ℝ := B.indicator 1 with hE_def
  have hE : MemLp E ∞ ν := memLp_top_indicator_one hBm
  have hfix : ∀ i ∈ 𝓗, ∀ k, σ (fun x => ρ (u i) (x k)) = fun x => ρ (u i) (x k) := by
    intro i hi k
    have hae : (fun x : Fin n → 𝒳 => ρ (u i) (x k)) =ᵐ[ν] fun x => u i (x k) :=
      (hmp k).quasiMeasurePreserving.ae_eq_comp (hρ.isLifting.ae_eq (hu i hi))
    exact (hσ.congr (hcoord i hi k) hae).trans (hρ.comp_eval n k (hu i hi))
  filter_upwards [hσ.ae_eq hE] with x hx
  intro i hi hxO
  have hgi : ∀ k, MemLp (fun z : Fin n → 𝒳 => ρ (u i) (z k)) ∞ ν := hcoord i hi
  have hxO' : (fun k => σ (fun z : Fin n → 𝒳 => ρ (u i) (z k)) x) ∈ O := by
    simpa only [hfix i hi] using hxO
  have h1 := hσ.apply_indicator_comp_eq_one hgi hO hxO'
  have hEi : MemLp (fun z : Fin n → 𝒳 => O.indicator 1 (fun k => ρ (u i) (z k))) ∞ ν :=
    memLp_top_indicator_comp (fun k => (hgi k).aestronglyMeasurable.aemeasurable)
      hO.measurableSet
  have hle : (fun z : Fin n → 𝒳 => O.indicator 1 (fun k => ρ (u i) (z k))) ≤ᵐ[ν] E := by
    have : ∀ᵐ z ∂ν, z ∉ A i \ B := measure_eq_zero_iff_ae_notMem.1 (hnull i hi)
    filter_upwards [this] with z hz
    by_cases hzO : (fun k => ρ (u i) (z k)) ∈ O
    · have hzB : z ∈ B := by
        by_contra hzB
        exact hz ⟨hzO, hzB⟩
      simp [E, indicator_of_mem hzO, indicator_of_mem hzB]
    · rw [indicator_of_notMem hzO]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have h2 := hσ.mono hEi hE hle x
  rw [h1, hx] at h2
  have hxB : x ∈ B := by
    by_contra hxB
    rw [hE_def, indicator_of_notMem hxB] at h2
    linarith
  obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 hxB
  exact ⟨j, hj, hjx⟩

/-- **Theorem 2.3.18, uniform form** (p. 182): for a consistent lifting `ρ`, an indexed class
`𝓕` of essentially bounded functions `u i` and a countable family `U` of subclasses, there are a
countable `𝓖 ⊆ 𝓕` and, for each `n`, a `Pⁿ`-null set off which: for every `c`, every `i ∈ 𝓕 ∩ U c`
and every open `O ∋ (ρ(u i)(x₁), …, ρ(u i)(xₙ))`, some `j ∈ 𝓖 ∩ U c` has
`(ρ(u j)(x₁), …, ρ(u j)(xₙ)) ∈ O`. The book takes `U` a countable base of `𝓕` and the open sets
`O` from a countable base of `ℝⁿ`. -/
theorem IsConsistentLifting.exists_countable_forall_mem_open (hρ : IsConsistentLifting P ρ ρn)
    {ι κ : Type*} [Countable κ] {u : ι → 𝒳 → ℝ} {𝓕 : Set ι} (hu : ∀ i ∈ 𝓕, MemLp (u i) ∞ P)
    (U : κ → Set ι) :
    ∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ c,
      ∀ i ∈ 𝓕 ∩ U c, ∀ O : Set (Fin n → ℝ), IsOpen O → (fun k => ρ (u i) (x k)) ∈ O →
        ∃ j ∈ 𝓖 ∩ U c, (fun k => ρ (u j) (x k)) ∈ O := by
  classical
  have key : ∀ (n : ℕ) (c : κ) (b : TopologicalSpace.countableBasis (Fin n → ℝ)),
      ∃ 𝓓 ⊆ 𝓕 ∩ U c, 𝓓.Countable ∧ ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ i ∈ 𝓕 ∩ U c,
        (fun k => ρ (u i) (x k)) ∈ (b : Set (Fin n → ℝ)) →
          ∃ j ∈ 𝓓, (fun k => ρ (u j) (x k)) ∈ (b : Set (Fin n → ℝ)) := fun n c b =>
    hρ.exists_countable_ae_mem_open (𝓗 := 𝓕 ∩ U c) (fun i hi => hu i hi.1) n
      (TopologicalSpace.isOpen_of_mem_countableBasis b.2)
  choose 𝓓 h𝓓sub h𝓓c h𝓓ae using key
  have hbc : ∀ n : ℕ, Countable (TopologicalSpace.countableBasis (Fin n → ℝ)) := fun n =>
    (TopologicalSpace.countable_countableBasis _).to_subtype
  refine ⟨⋃ n, ⋃ c, ⋃ b, 𝓓 n c b, ?_, ?_, fun n => ?_⟩
  · simp only [iUnion_subset_iff]
    exact fun n c b => (h𝓓sub n c b).trans inter_subset_left
  · exact countable_iUnion fun n => countable_iUnion fun c => countable_iUnion fun b =>
      h𝓓c n c b
  · have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ (c : κ)
        (b : TopologicalSpace.countableBasis (Fin n → ℝ)), ∀ i ∈ 𝓕 ∩ U c,
        (fun k => ρ (u i) (x k)) ∈ (b : Set (Fin n → ℝ)) →
          ∃ j ∈ 𝓓 n c b, (fun k => ρ (u j) (x k)) ∈ (b : Set (Fin n → ℝ)) :=
      ae_all_iff.2 fun c => ae_all_iff.2 fun b => h𝓓ae n c b
    filter_upwards [hall] with x hx
    intro c i hi O hO hxO
    obtain ⟨v, hv, hxv, hvO⟩ :=
      (TopologicalSpace.isBasis_countableBasis (Fin n → ℝ)).exists_subset_of_mem_open hxO hO
    obtain ⟨j, hjD, hj⟩ := hx c ⟨v, hv⟩ i hi hxv
    exact ⟨j, ⟨mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨⟨v, hv⟩, hjD⟩⟩⟩,
      (h𝓓sub n c ⟨v, hv⟩ hjD).2⟩, hvO hj⟩

/-- **Theorem 2.3.18, general form** (p. 182). Let `ρ` be a consistent lifting of `L_∞(P)`,
`𝓕` separable in `L_r(P)` (any `r`), and `T` a map with `T f` essentially bounded for `f ∈ 𝓕`.
There is a countable `𝓖 ⊆ 𝓕` such that for each `n`, for `Pⁿ`-almost every sample
`(x₁, …, xₙ)`, every `f ∈ 𝓕` is the `L_r(P)` limit of a sequence `gₘ ∈ 𝓖` with
`ρ(T gₘ)(xₖ) → ρ(T f)(xₖ)` for every `k`. The book's versions are `T = id` for bounded classes
and `T f = ψ ∘ f` in general. -/
theorem IsConsistentLifting.exists_countable_forall_tendsto (hρ : IsConsistentLifting P ρ ρn)
    {r : ℝ≥0∞} {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : IsSeparableLp P r 𝓕) {T : (𝒳 → ℝ) → 𝒳 → ℝ}
    (hT : ∀ f ∈ 𝓕, MemLp (T f) ∞ P) :
    ∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ f ∈ 𝓕,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧ Tendsto (fun m => eLpNorm (g m - f) r P) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun m => ρ (T (g m)) (x k)) atTop (𝓝 (ρ (T f) (x k))) := by
  obtain ⟨𝓓, -, h𝓓c, h𝓓⟩ := h𝓕
  have : Countable (↥𝓓 × ℕ) := by
    have := h𝓓c.to_subtype
    infer_instance
  set U : ↥𝓓 × ℕ → Set (𝒳 → ℝ) := fun c =>
    {g | eLpNorm (g - (c.1 : 𝒳 → ℝ)) r P < ((c.2 : ℝ≥0∞) + 1)⁻¹}
  obtain ⟨𝓖, h𝓖𝓕, h𝓖c, h𝓖⟩ := hρ.exists_countable_forall_mem_open (u := T) hT U
  refine ⟨𝓖, h𝓖𝓕, h𝓖c, fun n => ?_⟩
  filter_upwards [h𝓖 n] with x hx
  intro f hf
  have hstep : ∀ m : ℕ, ∃ g ∈ 𝓖, eLpNorm (g - f) r P < ((m : ℝ≥0∞) + 1)⁻¹ ∧
      dist (fun k => ρ (T g) (x k)) (fun k => ρ (T f) (x k)) < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨d, hdD, m', hfd, hball⟩ := exists_mem_lpBall_forall_lt (h𝓓 f hf)
      (ε := ((m : ℝ≥0∞) + 1)⁻¹) (ENNReal.inv_pos.2 (by simp))
    obtain ⟨j, ⟨hj𝓖, hjU⟩, hjO⟩ := hx ⟨⟨d, hdD⟩, m'⟩ f ⟨hf, hfd⟩
      (Metric.ball (fun k => ρ (T f) (x k)) (1 / ((m : ℝ) + 1))) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity))
    exact ⟨j, hj𝓖, hball j hjU, hjO⟩
  choose g hg𝓖 hgL hgd using hstep
  refine ⟨g, hg𝓖, ?_, fun k => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_inv_natCast_add_one_ennreal (fun _ => zero_le) fun m => (hgL m).le
  · have : Tendsto (fun m => fun k => ρ (T (g m)) (x k)) atTop
        (𝓝 fun k => ρ (T f) (x k)) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun m => (hgd m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    exact tendsto_pi_nhds.1 this k

/-- **Theorem 2.3.18 for classes of essentially bounded functions** (p. 182), with the book's
version `f̃ = ρ f` (positive, linear and multiplicative in `f`): if `𝓕` is separable in `L_r(P)`
and its members are essentially bounded, then `ρ f = f` almost everywhere and `ρ '' 𝓕` is
pointwise separable relative to `L_r(P)`. The book assumes a uniformly bounded class of
measurable functions on a complete space; here each member need only be essentially bounded,
and `r` is arbitrary. The book's pointwise separable version (p. 180) asks for a bijection
`f ↔ f̃`; the correspondence `f ↦ ρ f` identifies members that agree almost everywhere (as the
book's own construction does), so `ρ '' 𝓕` is a version in the library's sense
(`isWeakGlivenkoCantelli_iff_of_isPointwiseSeparableLp`), which needs no bijection. -/
theorem IsConsistentLifting.isPointwiseSeparableLp_image (hρ : IsConsistentLifting P ρ ρn)
    {r : ℝ≥0∞} {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : IsSeparableLp P r 𝓕) (h𝓕b : ∀ f ∈ 𝓕, MemLp f ∞ P) :
    (∀ f ∈ 𝓕, ρ f =ᵐ[P] f) ∧ ∃ 𝓖, IsPointwiseSeparableLp P r (ρ '' 𝓕) 𝓖 := by
  obtain ⟨𝓖, h𝓖𝓕, h𝓖c, h𝓖⟩ := hρ.exists_countable_forall_tendsto h𝓕 (T := id) h𝓕b
  refine ⟨fun f hf => hρ.isLifting.ae_eq (h𝓕b f hf), ρ '' 𝓖, image_mono h𝓖𝓕, h𝓖c.image _,
    fun n => ⟨_, ae_iff.1 (h𝓖 n), fun y hy => ?_⟩⟩
  have hy' := not_not.1 hy
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg𝓖, hgL, hgv⟩ := hy' f hf
  refine ⟨fun m => ρ (g m), fun m => ⟨g m, hg𝓖 m, rfl⟩, ?_, fun k => hgv k⟩
  refine hgL.congr fun m => (eLpNorm_congr_ae ?_).symm
  exact (hρ.isLifting.ae_eq (h𝓕b _ (h𝓖𝓕 (hg𝓖 m)))).sub (hρ.isLifting.ae_eq (h𝓕b f hf))

/-- The book's version for unbounded classes with `ψ = arctan`:
`liftingVersion ρ f = tan ∘ ρ(arctan ∘ f)` (p. 182). -/
noncomputable def liftingVersion (ρ : (𝒳 → ℝ) → 𝒳 → ℝ) (f : 𝒳 → ℝ) : 𝒳 → ℝ :=
  fun x => Real.tan (ρ (fun z => Real.arctan (f z)) x)

omit [IsProbabilityMeasure P] in
theorem memLp_top_arctan_comp {f : 𝒳 → ℝ} (hf : AEStronglyMeasurable f P) :
    MemLp (fun z => Real.arctan (f z)) ∞ P :=
  memLp_top_of_bound (Real.continuous_arctan.comp_aestronglyMeasurable hf) (Real.pi / 2)
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)

/-- **Theorem 2.3.18 for arbitrary classes** (p. 182), with `f̃ = tan ∘ ρ(arctan ∘ f)`. If `𝓕`
is separable in `L_r(P)` and its members are almost everywhere strongly measurable, then
`f̃ = f` almost everywhere, `|ρ(arctan ∘ f)| ≤ π/2`, and there is a countable `𝓖 ⊆ 𝓕` such that,
for `Pⁿ`-almost every sample, every `f ∈ 𝓕` is the `L_r(P)` limit of some `gₘ ∈ 𝓖` with
`ρ(arctan ∘ gₘ)(xₖ) → ρ(arctan ∘ f)(xₖ)` for every `k` (convergence of `g̃ₘ(xₖ)` to `f̃(xₖ)` in
the extended real line), and `g̃ₘ(xₖ) → f̃(xₖ)` in `ℝ` whenever `|ρ(arctan ∘ f)(xₖ)| < π/2`.
The book claims a real pointwise separable version; for unbounded classes this can fail (see the
module docstring), and the extended real form proved here is what the construction gives. -/
theorem IsConsistentLifting.exists_countable_tendsto_liftingVersion
    (hρ : IsConsistentLifting P ρ ρn) {r : ℝ≥0∞} {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : IsSeparableLp P r 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, AEStronglyMeasurable f P) :
    (∀ f ∈ 𝓕, liftingVersion ρ f =ᵐ[P] f) ∧
    (∀ f ∈ 𝓕, ∀ z, |ρ (fun y => Real.arctan (f y)) z| ≤ Real.pi / 2) ∧
    ∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ f ∈ 𝓕,
      ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧ Tendsto (fun m => eLpNorm (g m - f) r P) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun m => ρ (fun y => Real.arctan (g m y)) (x k)) atTop
            (𝓝 (ρ (fun y => Real.arctan (f y)) (x k))) ∧
          (|ρ (fun y => Real.arctan (f y)) (x k)| < Real.pi / 2 →
            Tendsto (fun m => liftingVersion ρ (g m) (x k)) atTop
              (𝓝 (liftingVersion ρ f (x k)))) := by
  have hT : ∀ f ∈ 𝓕, MemLp (fun z => Real.arctan (f z)) ∞ P := fun f hf =>
    memLp_top_arctan_comp (h𝓕m f hf)
  refine ⟨fun f hf => ?_, fun f hf z => ?_, ?_⟩
  · filter_upwards [hρ.isLifting.ae_eq (hT f hf)] with z hz
    simp only [liftingVersion, hz, Real.tan_arctan]
  · refine hρ.isLifting.abs_apply_le (hT f hf) (Eventually.of_forall fun y => ?_) z
    exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  obtain ⟨𝓖, h𝓖𝓕, h𝓖c, h𝓖⟩ := hρ.exists_countable_forall_tendsto h𝓕
    (T := fun f z => Real.arctan (f z)) hT
  refine ⟨𝓖, h𝓖𝓕, h𝓖c, fun n => ?_⟩
  filter_upwards [h𝓖 n] with x hx
  intro f hf
  obtain ⟨g, hg𝓖, hgL, hgv⟩ := hx f hf
  refine ⟨g, hg𝓖, hgL, fun k => ⟨hgv k, fun hk => ?_⟩⟩
  have hcos : Real.cos (ρ (fun y => Real.arctan (f y)) (x k)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hk).1], (abs_lt.1 hk).2⟩).ne'
  exact (Real.continuousAt_tan.2 hcos).tendsto.comp (hgv k)

/-- **Theorem 2.3.16 for the lifting version** (pp. 181–182): if `𝓕` is separable in `L_r(P)`,
`r ≥ 1`, and its members are essentially bounded, then `𝓕` is weak Glivenko–Cantelli iff
`ρ '' 𝓕` is weak Glivenko–Cantelli and `sup_{f ∈ 𝓕} ℙₙ|f − ρ f| → 0` in outer probability. -/
theorem IsConsistentLifting.isWeakGlivenkoCantelli_iff (hρ : IsConsistentLifting P ρ ρn)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : IsSeparableLp P r 𝓕)
    (h𝓕b : ∀ f ∈ 𝓕, MemLp f ∞ P) :
    IsWeakGlivenkoCantelli P 𝓕 ↔ IsWeakGlivenkoCantelli P (ρ '' 𝓕) ∧
      ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
        {ω | ∃ f ∈ 𝓕, x < versionMeanGap ρ n ω f}) atTop (𝓝 0) := by
  obtain ⟨hae, 𝓖, h𝓖⟩ := hρ.isPointwiseSeparableLp_image h𝓕 h𝓕b
  exact isWeakGlivenkoCantelli_iff_of_isPointwiseSeparableLp hae (h𝓖.of_le hr)

/-- On a complete probability space, the lifting version `ρ '' 𝓕` of an `L_r(P)`-separable
class of essentially bounded functions is `P`-measurable (Definition 2.3.3, p. 173). -/
theorem IsConsistentLifting.isPMeasurableClass_image (hρ : IsConsistentLifting P ρ ρn)
    [P.IsComplete] {r : ℝ≥0∞} {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : IsSeparableLp P r 𝓕)
    (h𝓕b : ∀ f ∈ 𝓕, MemLp f ∞ P) : IsPMeasurableClass P (ρ '' 𝓕) := by
  obtain ⟨-, 𝓖, h𝓖⟩ := hρ.isPointwiseSeparableLp_image h𝓕 h𝓕b
  refine h𝓖.isPMeasurableClass ?_
  rintro _ ⟨f, hf, rfl⟩
  exact hρ.isLifting.measurable_apply (h𝓕b f hf)

end Lifting

/-- **Theorem 2.3.18** (p. 182) for classes of essentially bounded functions, from the cited
existence of consistent liftings (`ConsistentLiftingExistence`, Talagrand 1982): every class
`𝓕` that is separable in `L_r(P)` and has essentially bounded members has a version
`f ↦ φ f`, `φ f = f` almost everywhere, whose image is pointwise separable relative to
`L_r(P)`. -/
theorem exists_isPointwiseSeparableLp_version {𝒳 : Type u} [MeasurableSpace 𝒳]
    (hT : ConsistentLiftingExistence.{u}) (P : Measure 𝒳) [IsProbabilityMeasure P]
    {r : ℝ≥0∞} {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : IsSeparableLp P r 𝓕) (h𝓕b : ∀ f ∈ 𝓕, MemLp f ∞ P) :
    ∃ φ : (𝒳 → ℝ) → 𝒳 → ℝ, (∀ f ∈ 𝓕, φ f =ᵐ[P] f) ∧
      ∃ 𝓖, IsPointwiseSeparableLp P r (φ '' 𝓕) 𝓖 := by
  obtain ⟨ρ, ρn, hρ⟩ := hT 𝒳 P
  exact ⟨ρ, hρ.isPointwiseSeparableLp_image h𝓕 h𝓕b⟩

/-! ### Non-vacuity -/

/-- If every point has positive mass, the identity maps form a consistent lifting. -/
theorem isConsistentLifting_id_of_measure_singleton_ne_zero [IsProbabilityMeasure P]
    (h : ∀ x, P {x} ≠ 0) : IsConsistentLifting P id fun _ => id := by
  refine ⟨isLifting_id_of_measure_singleton_ne_zero h, fun n => ?_, fun _ _ _ _ => rfl⟩
  refine isLifting_id_of_measure_singleton_ne_zero fun x => ?_
  rw [Measure.pi_singleton]
  exact Finset.prod_ne_zero_iff.2 fun i _ => h (x i)

/-- Under a probability measure, the class of constant functions is separable in `L₁(P)`: the
rational constants are dense. -/
theorem isSeparableLp_one_range_const (P : Measure 𝒳) [IsProbabilityMeasure P] :
    IsSeparableLp P 1 (Set.range fun t : ℝ => fun _ : 𝒳 => t) := by
  refine ⟨Set.range fun q : ℚ => fun _ : 𝒳 => (q : ℝ), ?_, Set.countable_range _, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  · rintro _ ⟨t, rfl⟩ ε hε
    have hconst : ∀ s : ℝ, eLpNorm (fun _ : 𝒳 => s) 1 P = ‖s‖ₑ := fun s => by
      rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero P)]
      simp
    obtain ⟨δ, -, h0δ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hδ : 0 < δ := ENNReal.ofReal_pos.1 h0δ
    obtain ⟨q, hq⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
    refine ⟨fun _ => (q : ℝ), ⟨q, rfl⟩, ?_⟩
    have : (fun _ : 𝒳 => (q : ℝ)) - (fun _ : 𝒳 => t) = fun _ => (q : ℝ) - t := rfl
    rw [this, hconst, ← ofReal_norm]
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hδε
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hq.1, hq.2]

theorem memLp_top_of_mem_range_const {f : 𝒳 → ℝ}
    (hf : f ∈ Set.range fun t : ℝ => fun _ : 𝒳 => t) : MemLp f ∞ P := by
  obtain ⟨t, rfl⟩ := hf
  exact memLp_top_const t

theorem dirac_unit_singleton_ne_zero (b : Unit) : Measure.dirac () {b} ≠ 0 := by simp

/-- **Non-vacuity of `IsConsistentLifting.isPointwiseSeparableLp_image`** (Theorem 2.3.18):
under a point mass on `Unit` (every point charged, so the identity is a consistent lifting), the
uncountable class of constant functions is separable in `L₁` and its lifting version is
pointwise separable. -/
example : ∃ 𝓖, IsPointwiseSeparableLp (Measure.dirac ()) 1
    (id '' Set.range fun t : ℝ => fun _ : Unit => t) 𝓖 :=
  ((isConsistentLifting_id_of_measure_singleton_ne_zero dirac_unit_singleton_ne_zero)
    |>.isPointwiseSeparableLp_image (isSeparableLp_one_range_const _)
      fun _ hf => memLp_top_of_mem_range_const hf).2

/-- **Non-vacuity of `IsConsistentLifting.exists_countable_forall_tendsto`**, in the setting of
the previous example with `T = id`. -/
example : ∃ 𝓖 ⊆ Set.range (fun t : ℝ => fun _ : Unit => t), 𝓖.Countable ∧ ∀ n : ℕ,
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.dirac ()),
      ∀ f ∈ Set.range (fun t : ℝ => fun _ : Unit => t), ∃ g : ℕ → Unit → ℝ, (∀ m, g m ∈ 𝓖) ∧
        Tendsto (fun m => eLpNorm (g m - f) 1 (Measure.dirac ())) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun m => g m (x k)) atTop (𝓝 (f (x k))) :=
  (isConsistentLifting_id_of_measure_singleton_ne_zero dirac_unit_singleton_ne_zero)
    |>.exists_countable_forall_tendsto (isSeparableLp_one_range_const _) (T := id)
      fun _ hf => memLp_top_of_mem_range_const hf

/-- **Non-vacuity of `IsConsistentLifting.exists_countable_tendsto_liftingVersion`**, in the
setting of the previous examples: the real-valued convergence of the version at the sample
points (the values `ρ(arctan ∘ f) = arctan ∘ f` lie strictly inside `(-π/2, π/2)`). -/
example : ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.dirac ()),
    ∀ f ∈ Set.range (fun t : ℝ => fun _ : Unit => t), ∃ g : ℕ → Unit → ℝ,
      (∀ m, g m ∈ Set.range (fun t : ℝ => fun _ : Unit => t)) ∧ ∀ k,
        Tendsto (fun m => liftingVersion id (g m) (x k)) atTop
          (𝓝 (liftingVersion id f (x k))) := by
  obtain ⟨-, -, 𝓖, h𝓖𝓕, -, h𝓖⟩ :=
    (isConsistentLifting_id_of_measure_singleton_ne_zero dirac_unit_singleton_ne_zero)
      |>.exists_countable_tendsto_liftingVersion (isSeparableLp_one_range_const _)
        fun f hf => (memLp_top_of_mem_range_const hf).aestronglyMeasurable
  intro n
  filter_upwards [h𝓖 n] with x hx
  intro f hf
  obtain ⟨g, hg, -, hconv⟩ := hx f hf
  refine ⟨g, fun m => h𝓖𝓕 (hg m), fun k => (hconv k).2 ?_⟩
  exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- **Non-vacuity of `IsConsistentLifting.isWeakGlivenkoCantelli_iff`**, in the setting of the
previous examples. -/
example : IsWeakGlivenkoCantelli (Measure.dirac ()) (Set.range fun t : ℝ => fun _ : Unit => t) ↔
    IsWeakGlivenkoCantelli (Measure.dirac ()) (id '' Set.range fun t : ℝ => fun _ : Unit => t) ∧
      ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw (Measure.dirac ())
        {ω | ∃ f ∈ Set.range (fun t : ℝ => fun _ : Unit => t),
          x < versionMeanGap id n ω f}) atTop (𝓝 0) :=
  (isConsistentLifting_id_of_measure_singleton_ne_zero dirac_unit_singleton_ne_zero)
    |>.isWeakGlivenkoCantelli_iff le_rfl (isSeparableLp_one_range_const _)
      fun _ hf => memLp_top_of_mem_range_const hf

/-- **Non-vacuity of `IsConsistentLifting.isPMeasurableClass_image`**: the point mass on `Unit`
is complete (every set is measurable). -/
example : IsPMeasurableClass (Measure.dirac ())
    (id '' Set.range fun t : ℝ => fun _ : Unit => t) := by
  have : (Measure.dirac ()).IsComplete := ⟨fun _ _ => MeasurableSet.of_discrete⟩
  exact (isConsistentLifting_id_of_measure_singleton_ne_zero dirac_unit_singleton_ne_zero)
    |>.isPMeasurableClass_image (isSeparableLp_one_range_const _)
      fun _ hf => memLp_top_of_mem_range_const hf

end EmpiricalProcess
