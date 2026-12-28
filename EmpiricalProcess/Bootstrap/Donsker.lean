/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.Bracketing
import EmpiricalProcess.Symmetrization.HoffmannJorgensenApps

/-!
# The empirical bootstrap for Donsker classes

van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494 (first clause), and
Theorem 3.7.2, (i) ⇒ (iii), p. 494 (first clause, in the weaker almost sure form of
`Bootstrap/AlmostSure.lean`), with no class condition beyond the library's form of the Donsker
property (i) — finite `L₂(P)`-nets (`hnet`) and asymptotic `L₂(P)`-equicontinuity of `𝔾ₙ` in
probability (`haec`), the hypotheses of the library's Donsker theorem
`exists_weakConv_empProcLInf` — plus pointwise measurability (Example 2.3.4, p. 174) and an
envelope `G ∈ L₂(P)`. The bootstrap theorems of `Bootstrap/InProbability.lean` and
`Bootstrap/AlmostSure.lean` take in addition the Rademacher asymptotic equicontinuity in mean
`hrad`; it is derived here from `haec`, which removes the VC (`Bootstrap/VC.lean`) or bracketing
(`Bootstrap/Bracketing.lean`) conditions used there to discharge it.

## The route to `hrad`

1. *Asymptotic equicontinuity in mean* (Lemma 2.3.11, (ii) ⇒ (iii), p. 178, and (2.3.8),
   p. 177): `exists_eventually_lintegral_empProcSup_pairDiff_le` for the countable subclass, and
   `exists_eventually_outerLIntegral_empProcSup_closeDiffs_le_of_donsker` for `𝓕` itself on
   `(𝒳ⁿ, Pⁿ)`. The proof is the book's, via Hoffmann-Jørgensen's inequality for mean-zero
   processes (Proposition A.1.5, p. 598) in `EmpiricalProcess.Symmetrization.HoffmannJorgensenApps`.
   The maximal term is dominated by `pairDiffEnv`, whose square is integrable under the envelope.
2. *Desymmetrization and centring* (Lemma 2.3.6, p. 175):
   `lintegral_radSupMean_pairDiff_le_two_mul_outerLIntegral` of `Bootstrap/Bracketing.lean`, as
   in the bracketing case.
3. *Transfer* to the i.i.d. sequence through the countable subclass, as in
   `Bootstrap/Bracketing.lean`: `exists_lintegral_radSupMean_pairDiff_le_of_donsker`.

## Deviations

* In the book (i) is the Donsker property and the envelope need only satisfy
  `P(F > x) = o(x⁻²)` (Corollary 2.3.13, p. 179; Lemma 2.3.9, p. 177). Under the envelope,
  `hnet` and `haec` together are equivalent to `𝓕` being `P`-Donsker (Problems and
  Complements 2.1.2, p. 142; p. 139), with the uncentred `L₂(P)` semimetric in place of `ρ_P`.
  The only hypotheses beyond the book's are `G ∈ L₂(P)` and pointwise measurability. The second
  assertion of Lemma 2.3.9 and a version of Lemma 2.3.11 under an integrable envelope are in
  `EmpiricalProcess.Symmetrization.WeakSecondMoment`
  (`exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakConv`); the bootstrap theorems
  themselves still use the `L₂` envelope in their proofs.
* The book's proofs of Theorems 3.7.1–3.7.2 go through Poissonization and the multiplier
  inequalities of §2.9; the library's bootstrap theorems follow Theorem 3.7.3 (pp. 497–498) with
  `kₙ = n` and need `hrad`, supplied here as described. This file models only the conditional
  law of `Ĝₙ` given the data. For Theorem 3.7.2 (iii) the book's →as* first clause and the
  outer-cover second clause are proved in `Bootstrap/AlmostSureOuter.lean`
  (`prodCondWeakConvOuterAS_bootProcLInf`,
  `exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf`); the second clause of
  Theorem 3.7.1 (iii) (unconditional asymptotic measurability) is not formalized.
* The constants (`ε/4`, `δ ≤ ε/2`, `ε/24`, `48`, `12`) are the library's own.

## Main results

* `exists_eventually_outerLIntegral_empProcSup_closeDiffs_le_of_donsker`: (2.3.8).
* `exists_lintegral_radSupMean_pairDiff_le_of_donsker`: `hrad` from the Donsker-type hypotheses.
* `tendsto_measure_dBL_bootLawLInf_of_donsker`,
  `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker`: Theorem 3.7.1.
* `ae_tendsto_dBL_bootLawLInf_of_donsker`,
  `exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_donsker`: Theorem 3.7.2.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-! ### A square-integrable dominating maximal term -/

omit [MeasurableSpace 𝒳] in
/-- If `f ≤ g + C` with `E g² < ∞` and `C < ∞` on a finite measure space, then `E f² < ∞`. -/
theorem lintegral_sq_ne_top_of_le_add {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f g : α → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hfg : ∀ a, f a ≤ g a + C)
    (hg2 : ∫⁻ a, g a ^ 2 ∂ν ≠ ⊤) : ∫⁻ a, f a ^ 2 ∂ν ≠ ⊤ := by
  have hpt : ∀ ω, f ω ^ 2 ≤ 4 * g ω ^ 2 + 4 * C ^ 2 := fun ω => by
    have h1 : f ω ≤ 2 * max (g ω) C :=
      (hfg ω).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)
    calc f ω ^ 2 ≤ (2 * max (g ω) C) ^ 2 := by gcongr
      _ = 4 * max (g ω) C ^ 2 := by rw [mul_pow]; norm_num
      _ ≤ 4 * g ω ^ 2 + 4 * C ^ 2 := by
          rcases le_total (g ω) C with h | h
          · rw [max_eq_right h]; exact le_add_self
          · rw [max_eq_left h]; exact le_self_add
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
    lintegral_const]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hg2,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC))
      (measure_ne_top _ _)⟩

/-- `W(z) = sup_{f, g ∈ 𝓖} |(f − g)(z) − P(f − g)|`, which dominates `‖Zₖ‖_{𝓖_δ}` for every
`δ`. -/
noncomputable def pairDiffEnv (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) (z : 𝒳) : ℝ≥0∞ :=
  ⨆ f ∈ 𝓖, ⨆ g ∈ 𝓖, ‖(f - g) z - ∫ y, (f - g) y ∂P‖ₑ

omit [MeasurableSpace Ω] in
theorem supNorm_centeredEval_pairDiff_le (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) (δ : ℝ) (k : ℕ)
    (ω : Ω) : supNorm (centeredEval P (pairDiff 𝓖 P δ) X k ω) ≤ pairDiffEnv P 𝓖 (X k ω) := by
  refine iSup_le fun ⟨h, f, hf, g, hg, _, he⟩ => ?_
  subst he
  exact le_iSup₂_of_le (f := fun f _ => ⨆ g ∈ 𝓖, ‖(f - g) (X k ω) - ∫ y, (f - g) y ∂P‖ₑ) f hf
    (le_iSup₂_of_le (f := fun g _ => ‖(f - g) (X k ω) - ∫ y, (f - g) y ∂P‖ₑ) g hg le_rfl)

theorem measurable_pairDiffEnv (P : Measure 𝒳) {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) : Measurable (pairDiffEnv P 𝓖) :=
  Measurable.biSup _ hc fun f hf => Measurable.biSup _ hc fun g hg =>
    (((hm f hf).sub (hm g hg)).sub_const _).eNorm

/-- Under an envelope `G ∈ L₂(P)`, `E W(X₀)² < ∞`. -/
theorem lintegral_pairDiffEnv_sq_ne_top (hX : ∀ i, Measurable (X i)) {𝓖 : Set (𝒳 → ℝ)}
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) :
    ∫⁻ ω, pairDiffEnv (μ.map (X 0)) 𝓖 (X 0 ω) ^ 2 ∂μ ≠ ⊤ := by
  set P := μ.map (X 0)
  set C := ∫⁻ z, ENNReal.ofReal (2 * G z) ∂P
  have hCt : C ≠ ⊤ := ((hG2.integrable one_le_two).const_mul 2).lintegral_lt_top.ne
  have h2G : ∀ f ∈ 𝓖, ∀ g ∈ 𝓖, ∀ z, ‖(f - g) z‖ₑ ≤ ENNReal.ofReal (2 * G z) := by
    intro f hf g hg z
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hG f hf z
    have h2 := hG g hg z
    calc |(f - g) z| ≤ |f z| + |g z| := abs_sub _ _
      _ ≤ 2 * G z := by linarith
  have hpt : ∀ z, pairDiffEnv P 𝓖 z ≤ ENNReal.ofReal (2 * G z) + C := by
    intro z
    refine iSup₂_le fun f hf => iSup₂_le fun g hg => ?_
    calc ‖(f - g) z - ∫ y, (f - g) y ∂P‖ₑ ≤ ‖(f - g) z‖ₑ + ‖∫ y, (f - g) y ∂P‖ₑ :=
          eNorm_sub_le
      _ ≤ ENNReal.ofReal (2 * G z) + C := by
          gcongr
          · exact h2G f hf g hg z
          · exact (eNorm_integral_le_lintegral_eNorm _).trans
              (lintegral_mono fun y => h2G f hf g hg y)
  have hGm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z) ^ 2) P :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hG2.aestronglyMeasurable.aemeasurable.const_mul 2)).pow_const 2
  have hG2' : ∫⁻ z, ‖G z‖ₑ ^ 2 ∂P ≠ ⊤ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hG2.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at this
    exact this.ne
  have hsq : ∫⁻ z, ENNReal.ofReal (2 * G z) ^ 2 ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ z, 4 * ‖G z‖ₑ ^ 2 ∂P) ?_ (lintegral_mono fun z => ?_)
    · rw [lintegral_const_mul' _ _ (by norm_num)]
      exact ENNReal.mul_ne_top (by norm_num) hG2'
    · calc ENNReal.ofReal (2 * G z) ^ 2 ≤ (2 * ‖G z‖ₑ) ^ 2 := by
            gcongr
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_mul zero_le_two]
            exact ENNReal.ofReal_le_ofReal (by
              have := le_abs_self (G z)
              linarith)
        _ = 4 * ‖G z‖ₑ ^ 2 := by rw [mul_pow]; norm_num
  refine lintegral_sq_ne_top_of_le_add (g := fun ω => ENNReal.ofReal (2 * G (X 0 ω))) hCt
    (fun ω => hpt (X 0 ω)) ?_
  rwa [← lintegral_map' hGm (hX 0).aemeasurable]

/-! ### Asymptotic equicontinuity in mean -/

omit [IsProbabilityMeasure μ] in
theorem pairDiff_mono {𝓖 : Set (𝒳 → ℝ)} {P : Measure 𝒳} {δ δ' : ℝ} (h : δ ≤ δ') :
    pairDiff 𝓖 P δ ⊆ pairDiff 𝓖 P δ' := by
  rintro _ ⟨f, hf, g, hg, hfg, rfl⟩
  exact ⟨f, hf, g, hg, hfg.trans_le (ENNReal.ofReal_le_ofReal h), rfl⟩

/-- **Asymptotic equicontinuity in probability implies it in mean** (van der Vaart and Wellner
(2023), Lemma 2.3.11, (ii) ⇒ (iii), p. 178, the step behind (2.3.8), p. 177), for a countable
subclass `𝓖 ⊆ 𝓕` of measurable functions, under an envelope `G ∈ L₂(P)` of `𝓕`: if `𝔾ₙ` is
asymptotically `L₂(P)`-equicontinuous in probability over `𝓕` (the library's hypothesis `haec`
of `exists_weakConv_empProcLInf`), then for every `ε > 0` there is `δ > 0` with
`E ‖𝔾ₙ‖_{𝓖_δ} ≤ ε` for all large `n`, `𝓖_δ = pairDiff 𝓖 P δ`.

The library measures closeness by the uncentred `L₂(P)` distance `‖f − g‖_{P,2}` instead of the
book's `ρ_P(f, g) = σ(f(X) − g(X))`; the square-integrable envelope replaces the weak second
moment of the envelope that the book derives from the Donsker property by Lemma 2.3.9. -/
theorem exists_eventually_lintegral_empProcSup_pairDiff_le (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup (μ.map (X 0)) (pairDiff 𝓖 (μ.map (X 0)) δ) (fun i : Fin n => X i ω) ∂μ ≤
        ENNReal.ofReal ε := by
  set P := μ.map (X 0)
  have hG𝓖 : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z := fun f hf => hG f (h𝓖𝓕 hf)
  have hi𝓖 : ∀ f ∈ 𝓖, Integrable f P := fun f hf =>
    (hG2.integrable one_le_two).mono' (h𝓖m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG𝓖 f hf z)
  refine exists_eventually_lintegral_empProcSup_le hX hind (fun i => (hid i).map_eq)
    (𝓗 := fun δ => pairDiff 𝓖 P δ) (fun δ => countable_pairDiff h𝓖c δ) ?_ ?_
    (W := fun k ω => pairDiffEnv P 𝓖 (X k ω))
    (fun k => (measurable_pairDiffEnv P h𝓖c h𝓖m).comp (hX k))
    (fun k => (hid k).comp (measurable_pairDiffEnv P h𝓖c h𝓖m))
    (lintegral_pairDiffEnv_sq_ne_top hX hG2 hG𝓖)
    (fun δ k ω => supNorm_centeredEval_pairDiff_le P 𝓖 δ k ω) ?_ hε
  · rintro δ _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  · rintro δ _ ⟨f, hf, g, hg, -, rfl⟩
    exact (hi𝓖 f hf).sub (hi𝓖 g hg)
  · intro x hx η hη
    obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
    obtain ⟨h, ⟨f, hf, g, hg, hfg, rfl⟩, hlt⟩ := lt_biSup_iff.1 (show ENNReal.ofReal x <
      empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) from hω)
    exact ⟨f, h𝓖𝓕 hf, g, h𝓖𝓕 hg, hfg, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).1 hlt⟩

omit [IsProbabilityMeasure μ] in
/-- **Reduction to a countable subclass for `‖𝔾ₙ‖_{𝓕_δ}`** (Example 2.3.4, p. 174): in a
pointwise measurable class with a square-integrable envelope, the supremum of `|𝔾ₙ h|` over the
pair differences `𝓕_δ` equals that over `𝓖_δ`. As in `supAbs_pairDiff_eq`, the approximating
pairs stay within `δ` by dominated convergence in `L₂(P)`; the centring `P h` converges by
dominated convergence. -/
theorem empProcSup_pairDiff_eq {P : Measure 𝒳} [IsFiniteMeasure P] {𝓕 𝓖 : Set (𝒳 → ℝ)}
    {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hFm : ∀ f ∈ 𝓕, Measurable f) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (h𝓖 : 𝓖 ⊆ 𝓕) (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (δ : ℝ) {n : ℕ} (y : Fin n → 𝒳) :
    empProcSup P (pairDiff 𝓕 P δ) y = empProcSup P (pairDiff 𝓖 P δ) y := by
  refine le_antisymm ?_ (iSup₂_mono' fun h ⟨f, hf, g, hg, hfg, he⟩ =>
    ⟨h, ⟨f, h𝓖 hf, g, h𝓖 hg, hfg, he⟩, le_rfl⟩)
  refine iSup₂_le fun h ⟨f, hf, g, hg, hfg, he⟩ => ?_
  subst he
  obtain ⟨a, ha𝓖, haf⟩ := happrox f hf
  obtain ⟨b, hb𝓖, hbg⟩ := happrox g hg
  have hdom : ∀ {u : 𝒳 → ℝ}, u ∈ 𝓕 → ∀ {v : ℕ → 𝒳 → ℝ}, (∀ m, v m ∈ 𝓖) →
      (∀ x, Tendsto (fun m => v m x) atTop (𝓝 (u x))) →
      Tendsto (fun m => eLpNorm (v m - u) 2 P) atTop (𝓝 0) := by
    intro u hu v hv hlim
    refine tendsto_eLpNorm_sub_of_dominated (hG2.const_mul 2)
      (fun m => hFm _ (h𝓖 (hv m))) (hFm u hu) (fun m x => ?_) hlim
    have h1 := hG _ (h𝓖 (hv m)) x
    have h2 := hG u hu x
    calc |v m x - u x| ≤ |v m x| + |u x| := abs_sub _ _
      _ ≤ 2 * G x := by linarith
  have hA := hdom hf ha𝓖 haf
  have hB := hdom hg hb𝓖 hbg
  have hev : ∀ᶠ k in atTop, eLpNorm (a k - b k) 2 P < ENNReal.ofReal δ := by
    have hsum : Tendsto (fun k => eLpNorm (f - g) 2 P + eLpNorm (a k - f) 2 P +
        eLpNorm (b k - g) 2 P) atTop (𝓝 (eLpNorm (f - g) 2 P + 0 + 0)) :=
      (tendsto_const_nhds.add hA).add hB
    simp only [add_zero] at hsum
    filter_upwards [hsum.eventually (gt_mem_nhds hfg)] with k hk
    refine lt_of_le_of_lt ?_ hk
    have : a k - b k = (f - g) + (a k - f) - (b k - g) := by abel
    rw [this]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add_left (eLpNorm_add_le one_le_two) _)
  have hint : Tendsto (fun k => ∫ z, (a k - b k) z ∂P) atTop (𝓝 (∫ z, (f - g) z ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => 2 * G z)
      (fun k => ((hFm _ (h𝓖 (ha𝓖 k))).sub (hFm _ (h𝓖 (hb𝓖 k)))).aestronglyMeasurable)
      ((hG2.integrable one_le_two).const_mul 2) (fun k => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => (haf z).sub (hbg z))
    have h1 := hG _ (h𝓖 (ha𝓖 k)) z
    have h2 := hG _ (h𝓖 (hb𝓖 k)) z
    rw [Real.norm_eq_abs, Pi.sub_apply]
    calc |a k z - b k z| ≤ |a k z| + |b k z| := abs_sub _ _
      _ ≤ 2 * G z := by linarith
  have hval : Tendsto (fun k => ENNReal.ofReal |empProc P (a k - b k) y|) atTop
      (𝓝 (ENNReal.ofReal |empProc P (f - g) y|)) := by
    simp only [empProc]
    refine ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp ?_
    exact (tendsto_finsetSum _ fun i _ => ((haf (y i)).sub (hbg (y i))).sub hint).const_mul _
  refine le_of_tendsto hval (hev.mono fun k hk => ?_)
  exact le_iSup₂_of_le (f := fun h _ => ENNReal.ofReal |empProc P h y|) (a k - b k)
    ⟨a k, ha𝓖 k, b k, hb𝓖 k, hk, rfl⟩ le_rfl

/-- **Condition (2.3.8) for Donsker classes** (van der Vaart and Wellner (2023), p. 177, and
Lemma 2.3.11, (ii) ⇒ (iii), p. 178), in the library's `ε`-`δ` form on the product space
`(𝒳ⁿ, Pⁿ)`: for a pointwise measurable class `𝓕` (Example 2.3.4, p. 174) with an envelope
`G ∈ L₂(P)` whose empirical process is asymptotically `L₂(P)`-equicontinuous in probability
(`haec`), for every `ε > 0` there is `δ > 0` with `E*‖𝔾ₙ‖_{𝓕_δ} ≤ ε` for all large `n`, where
`𝓕_δ = closeDiffs P 𝓕 δ = {f − g : f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ}`. (The supremum is measurable,
so `E*` is the ordinary expectation.) This is the analogue for Donsker classes of
`exists_eventually_outerLIntegral_empProcSup_closeDiffs_le` (bracketing). The book's (2.3.8) is
stated for every `δₙ → 0` with `ρ_P`; the form here is equivalent for the uncentred distance. -/
theorem exists_eventually_outerLIntegral_empProcSup_closeDiffs_le_of_donsker
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      outerLIntegral (Measure.pi fun _ : Fin n => μ.map (X 0))
        (empProcSup (μ.map (X 0)) (closeDiffs (μ.map (X 0)) 𝓕 δ)) ≤ ENNReal.ofReal ε := by
  set P := μ.map (X 0)
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ f ∈ 𝓖, Measurable f := fun f hf => h𝓕m f (h𝓖𝓕 hf)
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_lintegral_empProcSup_pairDiff_le hX hind hid h𝓖𝓕
    h𝓖c h𝓖m hG2 hG haec hε
  refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
  have hE : Measurable fun y : Fin n → 𝒳 => empProcSup P (pairDiff 𝓖 P δ) y := by
    refine measurable_empProcSup (countable_pairDiff h𝓖c δ) ?_ n
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  have heq : empProcSup P (closeDiffs P 𝓕 δ) = fun y : Fin n → 𝒳 =>
      empProcSup P (pairDiff 𝓖 P δ) y := by
    funext y
    rw [← pairDiff_eq_closeDiffs]
    exact empProcSup_pairDiff_eq hG2 h𝓕m hG h𝓖𝓕 happrox δ y
  rw [heq, outerLIntegral_of_measurable hE, ← map_sample_eq_pi hX hind (fun i => (hid i).map_eq),
    lintegral_map hE (measurable_pi_iff.2 fun i => hX i)]
  exact hn

/-! ### The Rademacher hypothesis from the Donsker property -/

/-- **The hypothesis `hrad` of the bootstrap theorems for Donsker classes**: for an i.i.d.
sequence with law `P`, a pointwise measurable class `𝓕` (Example 2.3.4, p. 174) with an
envelope `G ∈ L₂(P)` whose empirical process is asymptotically `L₂(P)`-equicontinuous in
probability (`haec`), for every `ε > 0` there are `δ > 0` and `K₀` with
`E E_e sup_{f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ} |k^{-1/2} ∑_{i<k} eᵢ (f − g)(Xᵢ)| ≤ ε` for `k ≥ K₀`.

The proof mirrors `exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing`, with the mean bound
supplied by Lemma 2.3.11 (`exists_eventually_lintegral_empProcSup_pairDiff_le`) instead of the
bracketing maximal inequality; desymmetrization is Lemma 2.3.6 (p. 175), as there. The
constants (`ε/4`, `δ ≤ ε/2`) are the library's own. -/
theorem exists_lintegral_radSupMean_pairDiff_le_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε := by
  intro ε hε
  set P := μ.map (X 0)
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ f ∈ 𝓖, Measurable f := fun f hf => h𝓕m f (h𝓖𝓕 hf)
  have h𝓖2 : ∀ f ∈ 𝓖, MemLp f 2 P := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (h𝓖m f hf) (hG f (h𝓖𝓕 hf))).1
  obtain ⟨δ₀, hδ₀, hev⟩ := exists_eventually_lintegral_empProcSup_pairDiff_le hX hind hid h𝓖𝓕
    h𝓖c h𝓖m hG2 hG haec (ε := ε / 4) (by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev
  set δ := min δ₀ (ε / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨δ, hδ, K₀, fun k hk => ?_⟩
  have hmap : Measurable fun ω (i : Fin k) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hlaw : μ.map (fun ω (i : Fin k) => X i ω) = Measure.pi fun _ : Fin k => P :=
    map_sample_eq_pi hX hind (fun i => (hid i).map_eq) k
  have hΦ := measurable_radSupMean_pairDiff (P := P) h𝓖c h𝓖m δ k
  have hpm𝓖 : ∀ δ', ∀ h ∈ pairDiff 𝓖 P δ', Measurable h := by
    rintro δ' _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  have hE : ∀ δ', Measurable fun y : Fin k → 𝒳 => empProcSup P (pairDiff 𝓖 P δ') y := fun δ' =>
    measurable_empProcSup (countable_pairDiff h𝓖c δ') (hpm𝓖 δ') k
  have heq : ∀ y : Fin k → 𝒳,
      radSupMean (pairDiff 𝓕 P δ) y = radSupMean (pairDiff 𝓖 P δ) y := fun y =>
    radSupMean_pairDiff_eq hG2 h𝓕m hG h𝓖𝓕 happrox δ y
  have hsub : pairDiff 𝓖 P δ ⊆ pairDiff 𝓖 P δ₀ := pairDiff_mono (min_le_left _ _)
  calc ∫⁻ ω, radSupMean (pairDiff 𝓕 P δ) (fun i : Fin k => X i ω) ∂μ
      = ∫⁻ ω, radSupMean (pairDiff 𝓖 P δ) (fun i : Fin k => X i ω) ∂μ :=
        lintegral_congr fun ω => heq _
    _ = ∫⁻ y, radSupMean (pairDiff 𝓖 P δ) y ∂(Measure.pi fun _ : Fin k => P) := by
        rw [← hlaw, lintegral_map hΦ hmap]
    _ ≤ 2 * outerLIntegral (Measure.pi fun _ : Fin k => P)
          (empProcSup P (closeDiffs P 𝓖 δ)) + ENNReal.ofReal δ :=
        lintegral_radSupMean_pairDiff_le_two_mul_outerLIntegral P h𝓖m h𝓖2 δ k
    _ = 2 * ∫⁻ y, empProcSup P (pairDiff 𝓖 P δ) y ∂(Measure.pi fun _ : Fin k => P) +
          ENNReal.ofReal δ := by
        rw [← pairDiff_eq_closeDiffs, outerLIntegral_of_measurable (hE δ)]
    _ ≤ 2 * ∫⁻ y, empProcSup P (pairDiff 𝓖 P δ₀) y ∂(Measure.pi fun _ : Fin k => P) +
          ENNReal.ofReal (ε / 2) := by
        gcongr with y
        · exact iSup₂_mono' fun h hh => ⟨h, hsub hh, le_rfl⟩
        · exact min_le_right _ _
    _ = 2 * ∫⁻ ω, empProcSup P (pairDiff 𝓖 P δ₀) (fun i : Fin k => X i ω) ∂μ +
          ENNReal.ofReal (ε / 2) := by
        rw [← hlaw, lintegral_map (hE δ₀) hmap]
    _ ≤ 2 * ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 2) := by
        gcongr
        exact hK₀ k hk
    _ = ENNReal.ofReal ε := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ### The bootstrap for Donsker classes -/

/-- **Bootstrap in probability for Donsker classes, with the limit given** (van der Vaart and
Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, first clause):
`tendsto_measure_dBL_bootLawLInf` with `hrad` discharged by the Donsker-type hypotheses
(`exists_lintegral_radSupMean_pairDiff_le_of_donsker`). The class hypotheses are the library's
form of (i) — finite `L₂(P)`-nets (`hnet`) and asymptotic `L₂(P)`-equicontinuity in probability
(`haec`) — together with pointwise measurability (Example 2.3.4, p. 174) and an envelope
`G ∈ L₂(P)`; no VC or bracketing condition. The envelope condition is stronger than the book's
finite envelope; a Donsker class need only satisfy `P(‖f − Pf‖*_𝓕 > x) = o(x⁻²)`
(Corollary 2.3.13, p. 179). -/
theorem tendsto_measure_dBL_bootLawLInf_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
      atTop (𝓝 0) :=
  tendsto_measure_dBL_bootLawLInf hX hind hid hpm hG2 hG hnet
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec) hνm hνc

/-- **Donsker theorem and bootstrap in probability for Donsker classes** (van der Vaart and
Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, first clause; the second clause of (iii),
asymptotic measurability of `Ĝₙ` jointly in the data and the weights, is not formalized): for
i.i.d. `X₀, X₁, …` with law `P` and a nonempty pointwise measurable class `𝓕` (Example 2.3.4,
p. 174) with an envelope `G ∈ L₂(P)`, finite `L₂(P)`-nets and asymptotically
`L₂(P)`-equicontinuous empirical process (the library's form of the Donsker property (i), as in
`exists_weakConv_empProcLInf`), the empirical process converges weakly in `ℓ^∞(𝓕)` to a Borel
probability measure `ν`, and the conditional law of the Efron bootstrap process given the data
converges to `ν` in the bounded Lipschitz distance in outer probability. Compared with
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf`, the hypothesis `hrad` is dropped. -/
theorem exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
        atTop (𝓝 0) :=
  exists_weakConv_and_tendsto_measure_dBL_bootLawLInf hX hind hid hpm hG2 hG hnet haec
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec)

/-- **Bootstrap almost surely for Donsker classes, with the limit given** (van der Vaart and
Wellner (2023), Theorem 3.7.2, (i) ⇒ (iii), p. 494, first clause only, in the weaker form of
`ae_tendsto_dBL_bootLawLInf`: the set of sample sequences on which convergence fails is
`μ`-null; the book's →as* form, obtained through a measurable majorant, is
`tendstoOuterAS_dBL_bootLawLInf` in `Bootstrap/AlmostSureOuter.lean`):
`ae_tendsto_dBL_bootLawLInf` with `hrad` discharged by the Donsker-type hypotheses. The book's
moment condition `P*‖f − Pf‖²_𝓕 < ∞` follows from the envelope `G ∈ L₂(P)` and is close to it:
the two coincide up to measurable cover when `‖Pf‖_𝓕 < ∞`. -/
theorem ae_tendsto_dBL_bootLawLInf_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν) atTop
      (𝓝 0) :=
  ae_tendsto_dBL_bootLawLInf hX hind hid hpm hG2 hG hnet
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec) hνm hνc

/-- **Donsker theorem and bootstrap almost surely for Donsker classes** (van der Vaart and
Wellner (2023), Theorem 3.7.2, (i) ⇒ (iii), p. 494, first clause only, in the weaker almost sure
form of `ae_tendsto_dBL_bootLawLInf`; both clauses of (iii) in the book's modes are
`exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf` in `Bootstrap/AlmostSureOuter.lean`):
as
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker`, with almost sure convergence
of the conditional laws. -/
theorem exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_donsker
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν) atTop
        (𝓝 0) :=
  exists_weakConv_and_ae_tendsto_dBL_bootLawLInf hX hind hid hpm hG2 hG hnet haec
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec)

end EmpiricalProcess
