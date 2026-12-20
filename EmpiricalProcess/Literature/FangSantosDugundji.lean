/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DugundjiExtension
import EmpiricalProcess.Statistics.DeltaMethod
import EmpiricalProcess.Literature.FangSantosSupport

/-!
# Fang and Santos (2019): the delta method with the derivative extended by Dugundji's theorem

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Theorem 2.1 (p. 384), Remark 2.1 (p. 384), and the proof of Theorem 2.1 in
the Supplementary Appendix (p. 6), which takes `D₀` to be the support of `G₀` (a closed set) and
extends the derivative `φ'_{θ₀}`, continuous on it, to a continuous map on `D` by Dugundji
(1951), Theorem 4.1. Remark 2.1 reads `φ'_{θ₀}(r_n{θ̂_n − θ₀})` in (10) as the value of that
extension. Also Theorem 3.1 (p. 388), sufficiency, whose proof (Supplementary Appendix, p. 7)
uses that the support `D_L` of `G₀` is a vector space, so `D_L + D_L = D_L`.

`HadamardDirDiff.deltaMethod` (`Literature/FangSantos.lean`) and the bootstrap theorems of
`Statistics/DeltaMethod.lean` take the continuous extension as the hypothesis `Continuous φ'`.
Here it is constructed, so only the paper's hypotheses on `φ'` remain: continuity on the tangent
set, which is part of Definition 2.1 (ii) (`HadamardDirDiff`).

## Main results

* `HadamardDirDiff.congr_of_eqOn`, `UniformHadamardDirDiff.congr_of_eqOn` — the derivative may
  be changed off a smaller tangent set.
* `HadamardDirDiff.exists_continuous_extension` — the extension step of the proof of
  Theorem 2.1 (Supplementary Appendix p. 6; Remark 2.1): for a closed `S ⊆ D₀` there is a
  continuous `ψ : D → E` with `ψ = φ'` on `S`, and `φ` is Hadamard directionally differentiable
  tangentially to `S` with derivative `ψ`.
* `HadamardDirDiff.deltaMethod_dugundji_of_support` — **Theorem 2.1** (p. 384) under the paper's
  Assumptions 1 and 2: `φ'` continuous on `D₀` only, `G₀ ∼ L` tight with support inside `D₀`.
  The continuous extension `ψ` of `φ'` from the support of `L` satisfies (10),
  `r_n(φ(θ̂_n) − φ(θ₀)) − ψ(r_n(θ̂_n − θ₀)) → 0` in outer probability, and
  `r_n(φ(θ̂_n) − φ(θ₀)) ⇝ φ'_{θ₀}(G₀)`, the law `L ∘ φ'⁻¹` (`= L ∘ ψ⁻¹`).
  `HadamardDirDiff.deltaMethod_dugundji` is the form with any closed `S ⊆ D₀` of full
  `L`-measure in place of the support, `HadamardDirDiff.deltaMethod_dugundji_of_isClosed` the
  case of a closed `D₀`, and `HadamardDirDiff.deltaMethod_of_eqOn` states (10) for *every*
  continuous extension of `φ'|_S`.
* `HadamardDirDiff.standardBootstrap_of_additive_weights_dugundji`,
  `HadamardDirDiff.standardBootstrap_of_additive_weights_dugundji_of_isClosed`,
  `HadamardDirDiff.standardBootstrap_of_additive_dugundji`,
  `HadamardDiff.standardBootstrap_weights_dugundji` — **Theorem 3.1, sufficiency** (p. 388),
  without a continuous extension hypothesis: the additive directional derivative need only be
  continuous on a closed set `S ⊆ D₀` with `S + S ⊆ S` and `L(Sᶜ) = 0` (for instance `D₀` itself
  when it is closed, or a closed subspace `D₀` with a linear derivative, as in the paper). These
  are variants of the general form of van der Vaart and Wellner (2023), Theorem 3.10.11
  (p. 524), `HadamardDirDiff.standardBootstrap_of_additive_weights`; they complement rather than
  subsume it (see the deviations).
* `UniformHadamardDirDiff.conditionalDeltaMethod_ae_weights_dugundji`,
  `UniformHadamardDirDiff.conditionalDeltaMethod_ae_dugundji` — variants of the general form of
  van der Vaart and Wellner (2023), Theorem 3.10.13 (p. 524), with `φ'` continuous only on a
  closed `S ⊆ D₀` of full `L`-measure; they complement the `Continuous φ'` versions.
* Tools: `map_eq_map_of_eqOn_of_measure_compl_eq_zero` (push-forwards by maps that agree on a set
  of full measure), `measure_compl_eq_zero_of_forall_exists_isCompact`,
  `exists_isCompact_subset_compl_le_of_isClosed`; for the support of `L` (the complement of the
  union of the `L`-null open sets): `compl_sUnion_null_subset`,
  `exists_isCompact_subset_compl_sUnion_null` and `measure_sUnion_null_eq_zero_of_tight` (the
  support of a tight law carries full mass).

## Literature input

Dugundji (1951), Theorem 4.1, which the paper invokes (Supplementary Appendix p. 6): proved in
`Statistics/DugundjiExtension.lean` (`exists_continuous_extension_of_isClosed`). No result enters
as a hypothesis.

## Deviations

* **Support.** The paper takes `D₀` (WLOG) to be the support of `G₀`. Here any closed `S ⊆ D₀`
  with `L(Sᶜ) = 0` may play that role. The paper's form of Assumption 2 (ii) (`L` tight, every
  `x ∉ D₀` with an `L`-null open neighbourhood, as in `Literature/FangSantosSupport.lean`)
  yields such an `S`, the support of `L`, through
  `exists_isCompact_subset_measure_compl_le_of_support` and
  `measure_compl_eq_zero_of_forall_exists_isCompact`;
  `HadamardDirDiff.deltaMethod_dugundji_of_support` takes that form, the other theorems here take
  `S` directly. For a closed `D₀`, `L(D₀ᶜ) = 0`
  follows from "`L` concentrated on compacts inside `D₀`"
  (`measure_compl_eq_zero_of_forall_exists_isCompact`).
  The extension `ψ` agrees with `φ'` on `S` only: on `D₀ \ S` the map `φ'`, continuous on `D₀`
  only in the relative topology, need not have any continuous extension.
* **The law of `φ'_{θ₀}(G₀)`.** `φ'` is a total map and may be non-measurable off `S`; since it
  agrees `L`-a.e. with the continuous `ψ`, `L ∘ φ'⁻¹ = L ∘ ψ⁻¹`
  (`map_eq_map_of_eqOn_of_measure_compl_eq_zero`), and the weak limit is stated as `L.map φ'`.
  Display (10) is stated with `ψ`, as Remark 2.1 prescribes.
* Tightness is used in the library's forms (`ofReal (1 − ε) ≤ L K`, as in
  `HadamardDirDiff.deltaMethod`, or `L(Kᶜ) ≤ η`, as in `Literature/FangSantosSupport.lean`); the
  remaining deviations of `Literature/FangSantos.lean` and `Statistics/DeltaMethod.lean` (rates,
  outer probabilities, bootstrap model) are unchanged.
* **Bootstrap.** The additivity of the derivative must hold on a closed set `S` closed under
  addition (the paper: the support `D_L`, a vector space, with `D_L + D_L = D_L`); an extension
  of an additive `φ'|_S` need not be additive off `S`, and none is required.
  `UniformHadamardDirDiff` (display (3.10.12) of van der Vaart and Wellner) contains no
  continuity of the derivative, so continuity of `φ'` on `S` is an explicit hypothesis there.
  The closed set `S ⊆ D₀` of full `L`-measure is an extra requirement compared with `hcpt` alone
  (it holds when `D₀` is closed, and in Fang and Santos's setting, where the support lies in
  `D₀`); the `Continuous φ'` versions remain the general form for a non-closed `D₀`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

section Extension

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {φ : D → E} {Dφ : Set D} {θ : D} {D₀ : Set D} {φ' : D → E}

/-- **Changing the derivative off the tangent set**: if `φ` is Hadamard directionally
differentiable at `θ` tangentially to `D₀` with derivative `φ'` (Fang and Santos (2019),
Definition 2.1 (ii), p. 383), `S ⊆ D₀` and `ψ = φ'` on `S`, then `φ` is Hadamard directionally
differentiable at `θ` tangentially to `S` with derivative `ψ`. -/
theorem HadamardDirDiff.congr_of_eqOn {S : Set D} {ψ : D → E}
    (hφ : HadamardDirDiff φ Dφ θ D₀ φ') (hSD : S ⊆ D₀) (hψ : EqOn ψ φ' S) :
    HadamardDirDiff φ Dφ θ S ψ :=
  ⟨(hφ.continuousOn.mono hSD).congr hψ, fun t h h₀ h₀S ht ht0 hh hdom => by
    rw [hψ h₀S]
    exact hφ.tendsto t h h₀ (hSD h₀S) ht ht0 hh hdom⟩

/-- **The continuous extension of the derivative** (Fang and Santos (2019), proof of
Theorem 2.1, Supplementary Appendix p. 6, and Remark 2.1, p. 384; by Dugundji (1951),
Theorem 4.1): if `φ` is Hadamard directionally differentiable at `θ` tangentially to `D₀` and
`S ⊆ D₀` is closed, then `φ'|_S` has a continuous extension `ψ : D → E`, with values in the
convex hull of `φ'(S)` when `S` is nonempty, and `φ` is Hadamard directionally differentiable at
`θ` tangentially to `S` with derivative `ψ`. -/
theorem HadamardDirDiff.exists_continuous_extension (hφ : HadamardDirDiff φ Dφ θ D₀ φ')
    {S : Set D} (hS : IsClosed S) (hSD : S ⊆ D₀) :
    ∃ ψ : D → E, Continuous ψ ∧ EqOn ψ φ' S ∧ HadamardDirDiff φ Dφ θ S ψ ∧
      (S.Nonempty → ∀ x, ψ x ∈ convexHull ℝ (φ' '' S)) := by
  obtain ⟨ψ, hψ, hψS, hψC⟩ :=
    exists_continuous_extension_of_isClosed hS (hφ.continuousOn.mono hSD)
  exact ⟨ψ, hψ, hψS, hφ.congr_of_eqOn hSD hψS, hψC⟩

/-- **Changing the derivative off the tangent set, uniform version**: display (3.10.12) of
van der Vaart and Wellner (2023), p. 524 (`UniformHadamardDirDiff`), tangentially to `D₀` with
derivative `φ'` implies it tangentially to any `S ⊆ D₀` with any derivative `ψ = φ'` on `S`. -/
theorem UniformHadamardDirDiff.congr_of_eqOn {P : D} {S : Set D} {ψ : D → E}
    (hU : UniformHadamardDirDiff φ Dφ P D₀ φ') (hSD : S ⊆ D₀) (hψ : EqOn ψ φ' S) :
    UniformHadamardDirDiff φ Dφ P S ψ := by
  intro t Q h h₀ h₀S ht ht0 hQ hh hQD hD
  rw [hψ h₀S]
  exact hU t Q h h₀ (hSD h₀S) ht ht0 hQ hh hQD hD

end Extension

section MeasureTools

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {L : Measure X}

omit [TopologicalSpace X] in
/-- Push-forwards by maps that agree on a set of full measure coincide: if `f = g` on `S` and
`L(Sᶜ) = 0`, then `L ∘ f⁻¹ = L ∘ g⁻¹` (no measurability of `f`, `g` or `S` is needed). -/
theorem map_eq_map_of_eqOn_of_measure_compl_eq_zero {Y : Type*} [MeasurableSpace Y]
    {S : Set X} {f g : X → Y} (hfg : EqOn f g S) (hLS : L Sᶜ = 0) : L.map f = L.map g :=
  Measure.map_congr (ae_iff.2 (measure_mono_null (by intro x hx hxS; exact hx (hfg hxS)) hLS))

/-- If `L` is concentrated on compacts inside `D₀` (`∀ η > 0, ∃ K ⊆ D₀` compact with
`L(Kᶜ) ≤ η`), then `L(D₀ᶜ) = 0`. -/
theorem measure_compl_eq_zero_of_forall_exists_isCompact {D₀ : Set X}
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    L D₀ᶜ = 0 := by
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  obtain ⟨K, -, hKD, hLK⟩ := hcpt ε (by exact_mod_cast hε)
  rw [zero_add]
  calc L D₀ᶜ ≤ L Kᶜ := measure_mono (compl_subset_compl.2 hKD)
    _ ≤ ENNReal.ofReal ε := hLK
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- If `L` is tight (`∀ η > 0, ∃ K` compact with `L(Kᶜ) ≤ η`) and `S` is a closed set of full
`L`-measure, then `L` is concentrated on compacts inside `S`. -/
theorem exists_isCompact_subset_compl_le_of_isClosed {S : Set X} (hS : IsClosed S)
    (hLS : L Sᶜ = 0) (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ S ∧ L Kᶜ ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨K, hK, hLK⟩ := htight η hη
  refine ⟨K ∩ S, hK.inter_right hS, inter_subset_right, ?_⟩
  calc L (K ∩ S)ᶜ = L (Kᶜ ∪ Sᶜ) := by rw [compl_inter]
    _ ≤ L Kᶜ + L Sᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal η := by rw [hLS, add_zero]; exact hLK

end MeasureTools

section Support

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {L : Measure X}

/-- The support of `L`, the complement of the union of the `L`-null open sets, lies in `D₀` when
every `x ∉ D₀` has an `L`-null open neighbourhood (the form of "the support of `G₀` is included
in `D₀`" of `Literature/FangSantosSupport.lean`). -/
theorem compl_sUnion_null_subset {D₀ : Set X}
    (hsupp : ∀ x ∉ D₀, ∃ U, IsOpen U ∧ x ∈ U ∧ L U = 0) :
    (⋃₀ {U : Set X | IsOpen U ∧ L U = 0})ᶜ ⊆ D₀ := by
  intro x hx
  by_contra hxD
  obtain ⟨U, hU, hxU, hLU⟩ := hsupp x hxD
  exact hx (mem_sUnion.2 ⟨U, ⟨hU, hLU⟩, hxU⟩)

/-- A tight law (`∀ η > 0, ∃ K` compact with `L(Kᶜ) ≤ η`) is concentrated on compacts inside
its support, the complement of the union of the `L`-null open sets
(`exists_isCompact_subset_measure_compl_le_of_support` for that set). -/
theorem exists_isCompact_subset_compl_sUnion_null
    (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (⋃₀ {U : Set X | IsOpen U ∧ L U = 0})ᶜ ∧
      L Kᶜ ≤ ENNReal.ofReal η :=
  exists_isCompact_subset_measure_compl_le_of_support (fun x hx => by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.1 (not_not.1 hx)
    exact ⟨U, hU.1, hxU, hU.2⟩) htight

/-- **The support of a tight law carries full mass**: if `L` is tight, the union of the `L`-null
open sets is `L`-null. -/
theorem measure_sUnion_null_eq_zero_of_tight
    (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    L (⋃₀ {U : Set X | IsOpen U ∧ L U = 0}) = 0 := by
  have h := measure_compl_eq_zero_of_forall_exists_isCompact
    (exists_isCompact_subset_compl_sUnion_null htight)
  rwa [compl_compl] at h

end Support

section DeltaMethod

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : D → E} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Theorem 2.1 for every continuous extension** (Fang and Santos (2019), p. 384, with
Remark 2.1): under the hypotheses of `HadamardDirDiff.deltaMethod_dugundji`, every continuous
`ψ : D → E` with `ψ = φ'` on `S` satisfies (10),
`r_n(φ(θ̂_n) − φ(θ₀)) − ψ(r_n(θ̂_n − θ₀)) → 0` in outer probability, and
`r_n(φ(θ̂_n) − φ(θ₀)) ⇝ L ∘ φ'⁻¹`. -/
theorem HadamardDirDiff.deltaMethod_of_eqOn (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') {S : Set D}
    (hS : IsClosed S) (hSD : S ⊆ D₀) {ψ : D → E} (hψ : Continuous ψ) (hψS : EqOn ψ φ' S)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → D} (hθ : ∀ n ω, θh n ω ∈ Dφ)
    {L : Measure D} (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hLS : L Sᶜ = 0) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (φ (θh n ω) - φ θ₀) -
      ψ (r n • (θh n ω - θ₀))‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (φ (θh n ω) - φ θ₀)) atTop (L.map φ') := by
  obtain ⟨h1, h2⟩ := (hφ.congr_of_eqOn hSD hψS).deltaMethod hψ hr hθ hconv hLt
    ⟨S, hS, subset_rfl, hLS⟩
  exact ⟨h1, map_eq_map_of_eqOn_of_measure_compl_eq_zero hψS hLS ▸ h2⟩

/-- **Theorem 2.1** (Fang and Santos (2019), p. 384; proof in the Supplementary Appendix,
pp. 6–7), with a closed set of full measure in place of the support. Assumption 1:
`φ : D_φ ⊆ D → E` is Hadamard directionally differentiable at `θ₀` tangentially to `D₀`
(Definition 2.1 (ii); `φ'` is continuous on `D₀` only). Assumption 2: `θ̂_n` takes values in
`D_φ`, `r_n → ∞`, `r_n(θ̂_n − θ₀) ⇝ G₀ ∼ L` (Hoffmann-Jørgensen weak convergence), `L` is tight,
and `S ⊆ D₀` is a closed set with `L(Sᶜ) = 0` (the paper's support of `G₀`; see
`HadamardDirDiff.deltaMethod_dugundji_of_support` for the paper's form). Then there is a
continuous `ψ : D → E` with `ψ = φ'` on `S` (Dugundji's extension, Remark 2.1; so
`L ∘ ψ⁻¹ = L ∘ φ'⁻¹`) such that (10) `r_n(φ(θ̂_n) − φ(θ₀)) − ψ(r_n(θ̂_n − θ₀)) → 0` in outer
probability, and `r_n(φ(θ̂_n) − φ(θ₀)) ⇝ φ'_{θ₀}(G₀)`, i.e. to `L ∘ φ'⁻¹`. By
`HadamardDirDiff.deltaMethod_of_eqOn`, (10) holds for every such extension. -/
theorem HadamardDirDiff.deltaMethod_dugundji (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') {S : Set D}
    (hS : IsClosed S) (hSD : S ⊆ D₀) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θh : ∀ n, Ω n → D} (hθ : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hLS : L Sᶜ = 0) :
    ∃ ψ : D → E, Continuous ψ ∧ EqOn ψ φ' S ∧ L.map ψ = L.map φ' ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (φ (θh n ω) - φ θ₀) -
        ψ (r n • (θh n ω - θ₀))‖}) atTop (𝓝 0)) ∧
      WeakConv μ (fun n ω => r n • (φ (θh n ω) - φ θ₀)) atTop (L.map φ') := by
  obtain ⟨ψ, hψ, hψS, -, -⟩ := hφ.exists_continuous_extension hS hSD
  exact ⟨ψ, hψ, hψS, map_eq_map_of_eqOn_of_measure_compl_eq_zero hψS hLS,
    hφ.deltaMethod_of_eqOn hS hSD hψ hψS hr hθ hconv hLt hLS⟩

/-- **Theorem 2.1** (Fang and Santos (2019), p. 384; proof in the Supplementary Appendix,
pp. 6–7) under the paper's Assumptions 1 and 2. Assumption 1: `φ : D_φ ⊆ D → E` is Hadamard
directionally differentiable at `θ₀` tangentially to `D₀` (Definition 2.1 (ii); `φ'` is
continuous on `D₀` only). Assumption 2: `θ̂_n` takes values in `D_φ`, `r_n → ∞`,
`r_n(θ̂_n − θ₀) ⇝ G₀ ∼ L` (Hoffmann-Jørgensen weak convergence), and (ii) `G₀` is tight
(`∀ η > 0, ∃ K` compact with `L(Kᶜ) ≤ η`) with support included in `D₀` (every `x ∉ D₀` has an
`L`-null open neighbourhood). Then, with the support `S` of `L` (the complement of the union of
the `L`-null open sets; closed, inside `D₀`, of full measure), there is a continuous
`ψ : D → E` with `ψ = φ'` on `S` (Dugundji's extension, as in the paper's proof; so
`L ∘ ψ⁻¹ = L ∘ φ'⁻¹`) such that (10) `r_n(φ(θ̂_n) − φ(θ₀)) − ψ(r_n(θ̂_n − θ₀)) → 0` in outer
probability, and `r_n(φ(θ̂_n) − φ(θ₀)) ⇝ φ'_{θ₀}(G₀)`, i.e. to `L ∘ φ'⁻¹`. -/
theorem HadamardDirDiff.deltaMethod_dugundji_of_support (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → D} (hθ : ∀ n ω, θh n ω ∈ Dφ)
    {L : Measure D} (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hsupp : ∀ x ∉ D₀, ∃ U, IsOpen U ∧ x ∈ U ∧ L U = 0) :
    ∃ ψ : D → E, Continuous ψ ∧ EqOn ψ φ' (⋃₀ {U : Set D | IsOpen U ∧ L U = 0})ᶜ ∧
      L.map ψ = L.map φ' ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (φ (θh n ω) - φ θ₀) -
        ψ (r n • (θh n ω - θ₀))‖}) atTop (𝓝 0)) ∧
      WeakConv μ (fun n ω => r n • (φ (θh n ω) - φ θ₀)) atTop (L.map φ') := by
  have := WeakConv.isProbabilityMeasure hconv
  have hcptS := exists_isCompact_subset_compl_sUnion_null htight
  have hS : IsClosed (⋃₀ {U : Set D | IsOpen U ∧ L U = 0})ᶜ :=
    by
      apply IsOpen.isClosed_compl
      apply isOpen_sUnion
      exact fun _ hU => hU.1
  have hLS := measure_compl_eq_zero_of_forall_exists_isCompact hcptS
  obtain ⟨ψ, hψ, hψS, hψd, -⟩ := hφ.exists_continuous_extension hS (compl_sUnion_null_subset hsupp)
  have hmap := map_eq_map_of_eqOn_of_measure_compl_eq_zero hψS hLS
  exact ⟨ψ, hψ, hψS, hmap, fun ε hε => hψd.tendsto_measure_remainder hψ hr hθ hconv hcptS hε,
    hmap ▸ hψd.weakConv_map hψ hr hθ hconv hcptS⟩

/-- **Theorem 2.1** (Fang and Santos (2019), p. 384) for a closed tangent set `D₀` of full
`L`-measure: `HadamardDirDiff.deltaMethod_dugundji` with `S = D₀`, so the continuous extension
`ψ` agrees with `φ'` on all of `D₀`. -/
theorem HadamardDirDiff.deltaMethod_dugundji_of_isClosed (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hD₀ : IsClosed D₀) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → D}
    (hθ : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hLD : L D₀ᶜ = 0) :
    ∃ ψ : D → E, Continuous ψ ∧ EqOn ψ φ' D₀ ∧ L.map ψ = L.map φ' ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (φ (θh n ω) - φ θ₀) -
        ψ (r n • (θh n ω - θ₀))‖}) atTop (𝓝 0)) ∧
      WeakConv μ (fun n ω => r n • (φ (θh n ω) - φ θ₀)) atTop (L.map φ') :=
  hφ.deltaMethod_dugundji hD₀ subset_rfl hr hθ hconv hLt hLD

end DeltaMethod

section Bootstrap

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The conditional delta method for an additive directional derivative, general bootstrap
weights, without a continuous extension hypothesis** (Fang and Santos (2019), Theorem 3.1,
sufficiency, p. 388, whose proof, Supplementary Appendix p. 7, uses that the support `D_L` of
`G₀` satisfies `D_L + D_L = D_L`; a variant of the general form of van der Vaart and Wellner
(2023), Theorem 3.10.11, p. 524, `HadamardDirDiff.standardBootstrap_of_additive_weights`, which it
complements rather than subsumes). As that theorem, with the hypothesis "`φ'` continuous on `D`"
replaced by: `S ⊆ D₀` is closed, `S + S ⊆ S`, `L(Sᶜ) = 0`, and `φ'` is additive on `S`; and
"`L` concentrated on compacts inside `D₀`" by plain tightness. The continuity of `φ'` on `S` is
part of `HadamardDirDiff`; Dugundji's theorem (Dugundji (1951), Theorem 4.1) supplies the
continuous extension, which need not be additive off `S`. -/
theorem HadamardDirDiff.standardBootstrap_of_additive_weights_dugundji {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Set D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ')
    {S : Set D} (hS : IsClosed S) (hSD : S ⊆ D₀) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hlin : ∀ x ∈ S, ∀ y ∈ S, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Ph n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φ (Ph n ω w)) (ξ n)) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hLS : L Sᶜ = 0)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop
      (𝓝 0) := by
  obtain ⟨ψ, hψ, hψS, hψd, -⟩ := hφ.exists_continuous_extension hS hSD
  rw [← map_eq_map_of_eqOn_of_measure_compl_eq_zero hψS hLS]
  exact hψd.standardBootstrap_of_additive_weights hψ hadd
    (fun x hx y hy => by rw [hψS (hadd x hx y hy), hψS hx, hψS hy]; exact hlin x hx y hy)
    hr hPn hPh hPhm hφm hconv (exists_isCompact_subset_compl_le_of_isClosed hS hLS htight)
    hboot

/-- **The conditional delta method for an additive directional derivative on a closed tangent
set, general bootstrap weights** (Fang and Santos (2019), Theorem 3.1, sufficiency, p. 388; a
variant of the general form of van der Vaart and Wellner (2023), Theorem 3.10.11, p. 524):
exactly `HadamardDirDiff.standardBootstrap_of_additive_weights` with the hypothesis "`φ'`
continuous on `D`" replaced by "`D₀` closed". The case `S = D₀` of
`HadamardDirDiff.standardBootstrap_of_additive_weights_dugundji`; `L(D₀ᶜ) = 0` follows from the
concentration of `L` on compacts inside `D₀`. -/
theorem HadamardDirDiff.standardBootstrap_of_additive_weights_dugundji_of_isClosed {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Set D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ')
    (hD₀ : IsClosed D₀) (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀)
    (hlin : ∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Ph n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φ (Ph n ω w)) (ξ n)) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop
      (𝓝 0) :=
  hφ.standardBootstrap_of_additive_weights_dugundji hD₀ subset_rfl hadd hlin hr hPn hPh hPhm
    hφm hconv (fun η hη => (hcpt η hη).imp fun _ hK => ⟨hK.1, hK.2.2⟩)
    (measure_compl_eq_zero_of_forall_exists_isCompact hcpt) hboot

/-- **The conditional delta method for an additive directional derivative, uniform weights,
without a continuous extension hypothesis** (Fang and Santos (2019), Theorem 3.1, sufficiency,
p. 388; a variant of the general form of van der Vaart and Wellner (2023), Theorem 3.10.11,
p. 524, `HadamardDirDiff.standardBootstrap_of_additive`, which it complements rather than
subsumes): as that theorem (bootstrap weights uniform on a finite nonempty `W_n`), with "`φ'`
continuous on `D`" replaced by: `S ⊆ D₀` closed, `S + S ⊆ S`, `L(Sᶜ) = 0`, and `φ'` additive
on `S`; and "`L` concentrated on compacts inside `D₀`" by plain tightness. -/
theorem HadamardDirDiff.standardBootstrap_of_additive_dugundji {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Set D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ') {S : Set D}
    (hS : IsClosed S) (hSD : S ⊆ D₀) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hlin : ∀ x ∈ S, ∀ y ∈ S, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hLS : L Sᶜ = 0)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hψS, hψd, -⟩ := hφ.exists_continuous_extension hS hSD
  rw [← map_eq_map_of_eqOn_of_measure_compl_eq_zero hψS hLS]
  exact hψd.standardBootstrap_of_additive hψ hadd
    (fun x hx y hy => by rw [hψS (hadd x hx y hy), hψS hx, hψS hy]; exact hlin x hx y hy)
    hr hPn hPh hconv (exists_isCompact_subset_compl_le_of_isClosed hS hLS htight) hboot

/-- **Theorem 3.1, sufficiency, in the paper's form** (Fang and Santos (2019), p. 388, for any
bootstrap weights independent of the data, Assumption 3 (i)): if `φ` is (fully) Hadamard
differentiable at `P` tangentially to a closed subspace `D₀` (the paper: the support of the
Gaussian `G₀`, a vector subspace), with the derivative continuous and linear on `D₀` only, then
the standard bootstrap is consistent: `P*(d_BL(ξ_n ∘ (r_n(φ(P̂_n) − φ(P_n)))⁻¹, L ∘ φ'⁻¹) > ε)
→ 0`. As `HadamardDiff.standardBootstrap_weights` with the hypothesis "`φ'` continuous on `D`"
replaced by "`D₀` closed"; the case `S = D₀` of
`HadamardDirDiff.standardBootstrap_of_additive_weights_dugundji`. -/
theorem HadamardDiff.standardBootstrap_weights_dugundji {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Submodule ℝ D} {φ' : D → E} (hφ : HadamardDiff φ Dφ P D₀ φ')
    (hD₀ : IsClosed (D₀ : Set D)) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Pn : ∀ n, Ω n → D}
    {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Ph n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φ (Ph n ω w)) (ξ n)) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.hadamardDirDiff.standardBootstrap_of_additive_weights_dugundji_of_isClosed hD₀
    (fun _ hx _ hy => D₀.add_mem hx hy) hφ.isLinearOn.1 hr hPn hPh hPhm hφm hconv hcpt hboot

/-- **The conditional delta method almost surely, general bootstrap weights, without a
continuous extension hypothesis** (a variant of the general form of van der Vaart and Wellner
(2023), Theorem 3.10.13, p. 524, `UniformHadamardDirDiff.conditionalDeltaMethod_ae_weights`,
which it complements rather than subsumes): as that theorem, with the hypothesis "`φ'`
continuous on `D`" replaced by: `S ⊆ D₀` closed, `L(Sᶜ) = 0`, and `φ'` continuous on `S`
(display (3.10.12) itself does not include continuity of the derivative); and "`L` concentrated
on compacts inside `D₀`" by plain tightness. The continuous extension of `φ'|_S` is Dugundji's
(Dugundji (1951), Theorem 4.1). -/
theorem UniformHadamardDirDiff.conditionalDeltaMethod_ae_weights_dugundji {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Set D} {φ' : D → E} (hU : UniformHadamardDirDiff φ Dφ P D₀ φ')
    {S : Set D} (hS : IsClosed S) (hSD : S ⊆ D₀) (hφ' : ContinuousOn φ' S) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Pn : ℕ → Ω → D} {Ph : ∀ n, Ω → W n → D}
    (hreg : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Pn n ω ∈ Dφ ∧ (∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ) ∧
      AEMeasurable (Ph n ω) (ξ n) ∧ AEMeasurable (fun w => φ (Ph n ω w)) (ξ n))
    {L : Measure D} [IsProbabilityMeasure L]
    (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hLS : L Sᶜ = 0)
    (hPas : ∀ᵐ ω ∂μ, Tendsto (fun n => Pn n ω) atTop (𝓝 P))
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      (L.map φ')) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hψS, -⟩ := exists_continuous_extension_of_isClosed hS hφ'
  rw [← map_eq_map_of_eqOn_of_measure_compl_eq_zero hψS hLS]
  exact (hU.congr_of_eqOn hSD hψS).conditionalDeltaMethod_ae_weights hψ hr hreg
    (exists_isCompact_subset_compl_le_of_isClosed hS hLS htight) hPas hboot

/-- **The conditional delta method almost surely, uniform weights, without a continuous
extension hypothesis** (a variant of the general form of van der Vaart and Wellner (2023),
Theorem 3.10.13, p. 524, `UniformHadamardDirDiff.conditionalDeltaMethod_ae_of_continuous`,
which it complements rather than subsumes): as that theorem, with "`φ'` continuous on `D`"
replaced by: `S ⊆ D₀` closed, `L(Sᶜ) = 0`, and `φ'` continuous on `S`; and "`L` concentrated on
compacts inside `D₀`" by plain tightness. -/
theorem UniformHadamardDirDiff.conditionalDeltaMethod_ae_dugundji {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Set D} {φ' : D → E} (hU : UniformHadamardDirDiff φ Dφ P D₀ φ')
    {S : Set D} (hS : IsClosed S) (hSD : S ⊆ D₀) (hφ' : ContinuousOn φ' S) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ℕ → Ω → D}
    {Ph : ∀ n, Ω → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Dφ) {L : Measure D} [IsProbabilityMeasure L]
    (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hLS : L Sᶜ = 0)
    (hPas : ∀ᵐ ω ∂μ, Tendsto (fun n => Pn n ω) atTop (𝓝 P))
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      (L.map φ')) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hψS, -⟩ := exists_continuous_extension_of_isClosed hS hφ'
  rw [← map_eq_map_of_eqOn_of_measure_compl_eq_zero hψS hLS]
  exact (hU.congr_of_eqOn hSD hψS).conditionalDeltaMethod_ae_of_continuous hψ hr hPn hPh
    (exists_isCompact_subset_compl_le_of_isClosed hS hLS htight) hPas hboot

end Bootstrap

end EmpiricalProcess
