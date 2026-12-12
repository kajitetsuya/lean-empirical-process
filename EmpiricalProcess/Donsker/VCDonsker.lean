/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Equicontinuity

/-!
# Asymptotic equicontinuity of VC-subgraph classes

The `L₂` form of the asymptotic equicontinuity condition (2.1.8) for a pointwise separable
VC-subgraph class with square-integrable envelope, for an i.i.d. sequence on a general
probability space: the asymptotic-equicontinuity part of the proof of Theorem 2.5.2
(van der Vaart and Wellner 2023, p. 192, proof pp. 192–193), for VC-subgraph classes as in
Theorem 2.6.8 (p. 207) under `P F² < ∞`. Total boundedness in `L₂(P)` is
`exists_finite_net_of_vc` (no separability needed); the weak limit is not formalized.

The `L₂(P)` form is the one of the criterion on p. 139 (Theorem 1.5.7 with the `L₂(P)`
semimetric; footnote ‡ there allows `𝓕_δ` to be defined with `L₂(P)` instead of `ρ_P`): `𝓕` is
Donsker iff it is totally bounded in `L₂(P)` and asymptotically equicontinuous. Since
`ρ_P ≤ ‖·‖_{P,2}`, the event here is smaller than that of the `ρ_P` display (2.1.8), so the
statement does not by itself give the `ρ_P` form.

* The class `𝓕` is a VC-subgraph class in the sense of p. 206 (strict subgraphs, `subgraph`).
* `F` is a measurable envelope with `P F² < ∞`, `P` the law of `X₀`; no sign condition is
  needed, since `|F|` is again an envelope.
* Pointwise separability relative to `L₂(P)` is the book's (§2.3.3, p. 180, with the null
  sets `Nₙ`; `IsPointwiseSeparable`). `eventually_measure_empProc_le_of_vc_of_forall` is the
  special case of one approximating sequence per `f`, convergent at every point.
* The probability on the left is the outer measure of the event, as `P*` in the source.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Asymptotic equicontinuity of a pointwise separable VC-subgraph class with
square-integrable envelope** (the asymptotic-equicontinuity part of the proof of Theorem 2.5.2
of van der Vaart and Wellner 2023, cf. (2.1.8), for the classes of Theorem 2.6.8):
for every `x > 0` and `η > 0` there is `δ > 0` such that, for all large `n`,
`μ*(∃ f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ, |𝔾ₙ(f − g)| > x) ≤ η`, where `P = μ ∘ X₀⁻¹`. -/
theorem eventually_measure_empProc_le_of_vc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {𝓕 : Set (𝒳 → ℝ)} (hVC : IsVCClass (subgraph '' 𝓕)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 (μ.map (X 0)))
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable (μ.map (X 0)) 𝓕 𝓖)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η := by
  set P := μ.map (X 0)
  obtain ⟨h𝓖𝓕, h𝓖c, hnull⟩ := hsep
  have : IsProbabilityMeasure P := inferInstance
  obtain ⟨V, hV⟩ := hVC
  -- the envelope `|F|`
  have hF' : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ |F z| := fun f hf z => (hF f hf z).trans (le_abs_self _)
  have hF2' : MemLp (fun z => |F z|) 2 P := hF2.abs
  have hmem : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hF2.of_le (h𝓕m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hF' f hf z)
  have hV𝓖 : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V := fun s hs =>
    hV s (hs.mono_left (image_mono h𝓖𝓕))
  obtain ⟨δ, hδ, hev⟩ := eventually_measure_empModulus_le_of_countable V h𝓖c
    (fun f hf => h𝓕m f (h𝓖𝓕 hf)) (continuous_abs.measurable.comp hFm) (fun z => abs_nonneg _)
    (fun f hf => hF' f (h𝓖𝓕 hf)) hV𝓖 hF2' hx hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨N, hN0, hN⟩ := hnull n
  set A := {y : Fin n → 𝒳 | ENNReal.ofReal x < empModulus P 𝓖 δ y}
  have hAN : (Measure.pi fun _ : Fin n => P) (A ∪ N) ≤ η :=
    (measure_union_le A N).trans (by rw [hN0, add_zero]; exact hn)
  refine le_trans (measure_mono ?_)
    ((measure_sample_preimage_le μ X hX hind hid n (A ∪ N)).trans hAN)
  rintro ω ⟨f, hf, g, hg, hfg, hxfg⟩
  by_cases hyN : (fun i : Fin n => X i ω) ∈ N
  · exact Or.inr hyN
  refine Or.inl ?_
  obtain ⟨f', hf', g', hg', hfg', hx'⟩ :=
    exists_mem_of_pointwiseSeparable h𝓖𝓕 hmem (hN _ hyN) hf hg hfg hxfg
  show ENNReal.ofReal x < empModulus P 𝓖 δ (fun i : Fin n => X i ω)
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le f' hf' (le_iSup₂_of_le g' hg' (le_iSup_of_le hfg'
    le_rfl)))
  rw [Real.enorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff (hx.trans hx')).2 hx'

/-- The special case of `eventually_measure_empProc_le_of_vc` in which each `f ∈ 𝓕` is the
`L₂(P)` limit of one sequence in the countable `𝓖 ⊆ 𝓕` that converges at every point. -/
theorem eventually_measure_empProc_le_of_vc_of_forall {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {𝓕 : Set (𝒳 → ℝ)} (hVC : IsVCClass (subgraph '' 𝓕)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 (μ.map (X 0)))
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 (μ.map (X 0))) atTop (𝓝 0) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η :=
  eventually_measure_empProc_le_of_vc μ X hX hind hid hVC h𝓕m hFm hF hF2
    (isPointwiseSeparable_of_forall h𝓖𝓕 h𝓖c happrox) hx hη

/-- **Total boundedness of a VC-subgraph class in `L₂(P)`** (from the uniform entropy bound of
Theorem 2.6.7 at `Q = P`, in the form of Problem 2.6.4): if `𝓕` is a VC-subgraph class of
measurable functions with a measurable envelope `F`, `P F² < ∞`, then for every `ε > 0` there is
a finite `ε`-net of `𝓕` in `L₂(P)` consisting of members of `𝓕`. No separability is needed.
The book's exponent `rV` is `r(V + δ)` here, which does not matter for finiteness.

With `eventually_measure_empProc_le_of_vc` (which additionally needs pointwise separability and
an i.i.d. sample `Xᵢ` on `Ω` with `P = μ ∘ X₀⁻¹`), this gives both conditions of the criterion on
p. 139 (Theorem 1.5.7 with the `L₂(P)` semimetric). The remaining ingredient of the Donsker
property, the finite-dimensional central limit theorem for `𝓕 ⊆ L₂(P)`, and weak convergence in
`ℓ^∞(𝓕)` are not formalized. -/
theorem exists_finite_net_of_vc {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}
    (hVC : IsVCClass (subgraph '' 𝓕)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε := by
  obtain ⟨V, hV⟩ := hVC
  -- the envelope `|F| + 1`, with `P G² ≥ 1`
  set G : 𝒳 → ℝ := fun z => |F z| + 1 with hGdef
  have hGm : Measurable G := (continuous_abs.measurable.comp hFm).add_const 1
  have hG0 : ∀ z, 0 ≤ G z := fun z => by positivity
  have hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z := fun f hf z =>
    (hF f hf z).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hG2 : MemLp G 2 P := hF2.abs.add (memLp_const 1)
  have hGi : Integrable (fun x => G x ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two] using hG2.integrable_sq
  set I := ∫ x, G x ^ (2 : ℝ) ∂P with hIdef
  have hI1 : 1 ≤ I := by
    have h1 : ∀ x, (1 : ℝ) ≤ G x ^ (2 : ℝ) := fun x => by
      rw [Real.rpow_two]
      have : 1 ≤ G x := le_add_of_nonneg_left (abs_nonneg _)
      nlinarith
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂P := by simp
      _ ≤ I := integral_mono (integrable_const 1) hGi h1
  have hIpos : 0 < I := lt_of_lt_of_le one_pos hI1
  obtain ⟨K, -, hK⟩ := exists_lpPackingNumber_le_of_vcSubgraph V one_pos (r := 2) one_le_two
  set s := I ^ (1 / (2 : ℝ)) with hsdef
  have hs : 0 < s := Real.rpow_pos_of_pos hIpos _
  set ε' := min (1 / 2) (ε / (2 * s)) with hε'def
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε's : ε' * s < ε := by
    have : ε' * s ≤ ε / (2 * s) * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
    have h2 : ε / (2 * s) * s = ε / 2 := by field_simp
    linarith
  have hbound := hK P 𝓕 G hGm hG0 h𝓕m hG hV hGi hIpos ε' hε'0 hε'1
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2] at hbound
  have hne : lpPackingNumber 2 P (ENNReal.ofReal (ε' * s)) 𝓕 ≠ ⊤ := by
    intro htop
    rw [htop] at hbound
    simp at hbound
  obtain ⟨S, hS, hnet⟩ := exists_finite_net_of_lpPackingNumber_ne_top hne
  refine ⟨S, hS, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hnet f hf
  exact ⟨g, hg, hfg.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hε's)⟩

end EmpiricalProcess
