/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimators

/-!
# Lemma 3.3.5 for a parameter in an arbitrary set

van der Vaart and Wellner (2023), §3.3.1, Lemma 3.3.5 (p. 419). The library's form
`tendsto_measure_empProc_sub` has the parameter `θ` in a normed space and measures closeness to
`θ₀` by `‖θ − θ₀‖`. In semiparametric examples (Example 3.3.10, pp. 422–427) the parameter is a
pair `(θ, η)` with `η` a probability measure, and the natural closeness is a distance between
measures that does not come from a norm on the parameter set. This file states the lemma for a
parameter `θ` in an arbitrary type `T`, with closeness to `θ₀` measured by an arbitrary function
`d : T → ℝ` (for instance `d θ = dist θ θ₀` in a pseudometric space).

## Main results

* `tendsto_measure_empProc_sub_of_dev`: if every `ψ_{θ,h}` with `θ ∈ Θ`, `d θ < δ`, and every
  `ψ_{θ₀,h}`, lie in a class `𝓕` on which `𝔾ₙ` is asymptotically `L₂(P)`-equicontinuous,
  `sup_h ‖ψ_{θ,h} − ψ_{θ₀,h}‖_{P,2} → 0` as `d θ → 0` within `Θ`, and `d(θ̂ₙ) → 0` in outer
  probability, then `‖𝔾ₙ(ψ_{θ̂ₙ,h} − ψ_{θ₀,h})‖_𝓗 → 0` in outer probability.
* `tendsto_measure_empProc_sub_of_dist`: the case of a pseudometric parameter space.

The library's normed form `tendsto_measure_empProc_sub` is a special case (the `example` at the
end of the file: `d θ = ‖θ − θ₀‖`, `ψ` replaced by `ψ_{θ,h} − ψ_{θ₀,h}`, `𝓕` the class of
differences).

## Relation to the book

The book assumes the class `{ψ_{θ,h} − ψ_{θ₀,h} : ‖θ − θ₀‖ < δ, h ∈ 𝓗}` is `P`-Donsker. Here the
equicontinuity hypothesis is on a class `𝓕` containing the functions `ψ_{θ,h}` themselves, which
matches condition (3.3.11) of Example 3.3.10 (Donsker property of the scores, not of their
differences): only pairs `(ψ_{θ,h}, ψ_{θ₀,h})` are compared in the proof. The Donsker property
enters through asymptotic `L₂(P)`-equicontinuity, the third clause of the library's
`IsDonskerL2` (on the canonical space), or the consequences proved for bracketing and VC classes.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory Filter Topology Set

open scoped ENNReal

section Deviation

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳} {T : Type*} {H : Type*}

/-- **Lemma 3.3.5 for a parameter in an arbitrary set** (p. 419, generalized): the parameter `θ`
lies in a set `Θ` of an arbitrary type `T`, and `d : T → ℝ` measures the distance from `θ₀`.
Suppose
* every `ψ_{θ,h}` with `θ ∈ Θ`, `d θ < δ`, and every `ψ_{θ₀,h}` belong to a class `𝓕` on which
  `𝔾ₙ` is asymptotically `L₂(P)`-equicontinuous (`haec`);
* `sup_h ‖ψ_{θ,h} − ψ_{θ₀,h}‖_{P,2} → 0` as `d θ → 0` within `Θ` (`hL2`);
* `d(θ̂ₙ) → 0` in outer probability (`hcons`).
Then `‖𝔾ₙ(ψ_{θ̂ₙ,h} − ψ_{θ₀,h})‖_𝓗 → 0` in outer probability, the `o_{P*}(1)` form of (3.3.4).
No algebraic or metric structure on `T` is used, and `θ₀` need not lie in `Θ`. -/
theorem tendsto_measure_empProc_sub_of_dev {P : Measure 𝒳} {ψ : T → H → 𝒳 → ℝ} {Θ : Set T}
    {θ0 : T} (d : T → ℝ) {δ : ℝ} (hδ : 0 < δ) {𝓕 : Set (𝒳 → ℝ)}
    (hmem : ∀ θ ∈ Θ, d θ < δ → ∀ h, ψ θ h ∈ 𝓕) (hmem0 : ∀ h, ψ θ0 h ∈ 𝓕)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, d θ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 P < ENNReal.ofReal ε)
    {θh : ℕ → Ω → T} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < d (θh n ω)}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ h, x <
      |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  intro x hx
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ', hδ', hev⟩ := haec x hx (η / 2) hη2
  obtain ⟨ρ, hρ, hρL2⟩ := hL2 δ' hδ'
  have hmin : 0 < min δ ρ := lt_min hδ hρ
  have hκ : 0 < min δ ρ / 2 := half_pos hmin
  have hc := ENNReal.tendsto_nhds_zero.1 (hcons _ hκ) (η / 2) hη2
  filter_upwards [hev, hc] with n h1 h2
  calc μ {ω | ∃ h, x < |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}
      ≤ μ ({ω | min δ ρ / 2 < d (θh n ω)} ∪ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
          eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
            x < |empProc P (f - g) (fun i : Fin n => X i ω)|}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨h, hh⟩ := hω
        by_cases hk : min δ ρ / 2 < d (θh n ω)
        · exact Or.inl hk
        right
        push Not at hk
        have hlt : d (θh n ω) < min δ ρ := hk.trans_lt (half_lt_self hmin)
        exact ⟨_, hmem _ (hθ n ω) (hlt.trans_le (min_le_left _ _)) h, _, hmem0 h,
          hρL2 _ (hθ n ω) (hlt.trans_le (min_le_right _ _)) h, hh⟩
    _ ≤ μ {ω | min δ ρ / 2 < d (θh n ω)} + μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
          eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
            x < |empProc P (f - g) (fun i : Fin n => X i ω)|} := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add h2 h1
    _ = η := ENNReal.add_halves η

/-- **Lemma 3.3.5 for a parameter in a pseudometric space** (p. 419, generalized): the case
`d θ = dist θ θ₀` of `tendsto_measure_empProc_sub_of_dev`. -/
theorem tendsto_measure_empProc_sub_of_dist [PseudoMetricSpace T] {P : Measure 𝒳}
    {ψ : T → H → 𝒳 → ℝ} {Θ : Set T} {θ0 : T} {δ : ℝ} (hδ : 0 < δ) {𝓕 : Set (𝒳 → ℝ)}
    (hmem : ∀ θ ∈ Θ, dist θ θ0 < δ → ∀ h, ψ θ h ∈ 𝓕) (hmem0 : ∀ h, ψ θ0 h ∈ 𝓕)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, dist θ θ0 < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 P < ENNReal.ofReal ε)
    {θh : ℕ → Ω → T} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < dist (θh n ω) θ0}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ h, x <
      |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) :=
  tendsto_measure_empProc_sub_of_dev (fun θ => dist θ θ0) hδ hmem hmem0 haec hL2 hθ hcons

/-- The library's normed form `tendsto_measure_empProc_sub` is the special case
`d θ = ‖θ − θ₀‖` of `tendsto_measure_empProc_sub_of_dev`, applied to the differences
`ψ_{θ,h} − ψ_{θ₀,h}` and the class `diffClass ψ Θ θ₀ δ` of differences. -/
example {E : Type*} [NormedAddCommGroup E] {P : Measure 𝒳} {ψ : E → H → 𝒳 → ℝ} {Θ : Set E}
    {θ0 : E} (hθ0 : θ0 ∈ Θ) {δ : ℝ} (hδ : 0 < δ)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ diffClass ψ Θ θ0 δ, ∃ g ∈ diffClass ψ Θ θ0 δ,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
          x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 P < ENNReal.ofReal ε)
    {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ h, x <
      |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have hsub : ∀ θ h, (ψ θ h - ψ θ0 h) - (ψ θ0 h - ψ θ0 h) = ψ θ h - ψ θ0 h := fun θ h => by
    rw [sub_self, sub_zero]
  have key := tendsto_measure_empProc_sub_of_dev (ψ := fun θ h => ψ θ h - ψ θ0 h) (θ0 := θ0)
    (fun θ => ‖θ - θ0‖) hδ (𝓕 := diffClass ψ Θ θ0 δ)
    (fun θ hθΘ hθδ h => ⟨θ, hθΘ, hθδ, h, rfl⟩)
    (fun h => ⟨θ0, hθ0, by rw [sub_self, norm_zero]; exact hδ, h, rfl⟩) haec
    (fun ε hε => by
      obtain ⟨ρ, hρ, H⟩ := hL2 ε hε
      exact ⟨ρ, hρ, fun θ hθΘ hθρ h => by rw [hsub]; exact H θ hθΘ hθρ h⟩) hθ hcons
  simpa only [hsub] using key

end Deviation

end ZEstimator

end EmpiricalProcess
