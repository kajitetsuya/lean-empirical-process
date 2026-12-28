/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.CharacterizationSufficiency
import EmpiricalProcess.Symmetrization.DonskerEnvelopeTail

/-!
# Corollary 2.3.12: Donsker classes and equicontinuity in mean

van der Vaart and Wellner (2023), Corollary 2.3.12 (p. 178), with (2.1.8) (p. 139) and (2.3.8)
(p. 177): for a class `𝓕` of measurable functions the following are equivalent:
(i) `𝓕` is `P`-Donsker; (ii) `(𝓕, ρ_P)` is totally bounded and `𝔾ₙ` is asymptotically
`ρ_P`-equicontinuous in outer probability; (iii) `(𝓕, ρ_P)` is totally bounded and `𝔾ₙ` is
asymptotically `ρ_P`-equicontinuous in outer mean.

(i) ⇔ (ii) is `isDonsker_iff_variance_net_and_equicontinuous` and (iii) ⇒ (ii) is
`variance_equicontinuous_of_mean` (Markov), both in `Donsker.CharacterizationMore`. Here
(i) ⇒ (iii) is proved through Lemma 2.3.11 as the library has it
(`IsDonskerL2.exists_eventually_lintegral_empProcSup_pairDiff_le`, for the `L₂(P)` semimetric
over a countable subclass of a pointwise measurable class with an integrable envelope), applied
to the centered class `{f − Pf : f ∈ 𝓕}`, on which the `L₂(P)` semimetric is `ρ_P`, and
transferred back to `𝓕` through the countable subclass.

## Main results

* `centeredFun`, `centeredClass`: `f − Pf` and `{f − Pf : f ∈ 𝓕}`.
* `IsDonsker.isDonskerL2_centeredClass`: the centered class of a Donsker class satisfies the
  `L₂(P)` form `IsDonskerL2` (no condition on the means).
* `IsDonsker.variance_mean_equicontinuous`: **Corollary 2.3.12, (i) ⇒ (iii)**.
* `tfae_isDonsker_variance`: **Corollary 2.3.12**, the three-way equivalence;
  `variance_net_and_mean_singleton`: non-vacuity.

## Deviations

* Pointwise measurability (Example 2.3.4, p. 174) and an integrable envelope are assumed for the
  equivalence; the book needs neither (it works with outer expectations throughout). They enter
  only through the library's Lemma 2.3.11 in (i) ⇒ (iii); the envelope also gives the
  pointwise finiteness `sup_f |f(x) − Pf| < ∞` that is part of the book's definition of a
  Donsker class. Members are assumed in `L₂(P)`. Both the envelope and `L₂(P)` are removed in
  `EmpiricalProcess.Donsker.CharacterizationMeanPointwise` (`tfae_isDonsker_variance_of_pointwise`),
  which keeps only pointwise measurability.
* As in `Donsker.CharacterizationMore`, `ρ_P` enters through its square `Var_P(f − g)`, total
  boundedness is the existence of finite nets inside `𝓕`, and (2.1.8) and (2.3.8) are in the
  `ε`-`δ` form ("for every `ε > 0` some `δ > 0` works eventually") instead of "for every
  `δₙ ↓ 0`" (the forms agree by monotonicity in `δ`, which is not stated here); the outer mean
  is the outer integral `outerLIntegral`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### The centered class -/

section Centred

/-- The centered function `f − Pf`. -/
noncomputable def centeredFun (P : Measure 𝒳) (f : 𝒳 → ℝ) : 𝒳 → ℝ :=
  fun x => f x - ∫ z, f z ∂P

/-- The centered class `{f − Pf : f ∈ 𝓕}`. -/
noncomputable def centeredClass (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  centeredFun P '' 𝓕

theorem integral_centeredFun {f : 𝒳 → ℝ} (hf : Integrable f P) :
    ∫ x, centeredFun P f x ∂P = 0 := by
  simp only [centeredFun]
  rw [integral_sub hf (integrable_const _)]
  simp

theorem integrable_centeredFun {f : 𝒳 → ℝ} (hf : Integrable f P) :
    Integrable (centeredFun P f) P :=
  hf.sub (integrable_const _)

theorem memLp_centeredFun {f : 𝒳 → ℝ} (hf : MemLp f 2 P) : MemLp (centeredFun P f) 2 P :=
  hf.sub (memLp_const _)

/-- `𝔾ₙ` does not see the centring: `𝔾ₙ((f − Pf) − (g − Pg)) = 𝔾ₙ(f − g)`. -/
theorem empProc_centeredFun_sub {f g : 𝒳 → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    {n : ℕ} (y : Fin n → 𝒳) :
    empProc P (centeredFun P f - centeredFun P g) y = empProc P (f - g) y := by
  have h0 : ∫ x, (centeredFun P f - centeredFun P g) x ∂P = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_centeredFun hf) (integrable_centeredFun hg),
      integral_centeredFun hf, integral_centeredFun hg, sub_zero]
  have h1 : ∫ x, (f - g) x ∂P = ∫ x, f x ∂P - ∫ x, g x ∂P := by
    simp only [Pi.sub_apply]
    exact integral_sub hf hg
  simp only [empProc, h0, h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [centeredFun, Pi.sub_apply]
  ring

/-- The variance does not see the centring: `Var((f − Pf) − (g − Pg)) = Var(f − g)`. -/
theorem variance_centeredFun_sub {f g : 𝒳 → ℝ} (hfg : AEStronglyMeasurable (f - g) P) :
    Var[centeredFun P f - centeredFun P g; P] = Var[f - g; P] := by
  have : centeredFun P f - centeredFun P g =
      fun x => (f - g) x - (∫ z, f z ∂P - ∫ z, g z ∂P) := by
    funext x
    simp only [centeredFun, Pi.sub_apply]
    ring
  rw [this, variance_sub_const hfg]

/-- On the centered class the squared `L₂(P)` distance is the variance:
`P((f − Pf) − (g − Pg))² = Var_P(f − g)`. -/
theorem integral_sq_centeredFun_sub {f g : 𝒳 → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ x, (centeredFun P f - centeredFun P g) x ^ 2 ∂P = Var[f - g; P] := by
  have hm := (memLp_centeredFun hf).sub (memLp_centeredFun hg)
  rw [integral_sq_eq_variance_add_sq hm,
    variance_centeredFun_sub (hf.sub hg).aestronglyMeasurable]
  have h0 : ∫ x, (centeredFun P f - centeredFun P g) x ∂P = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_centeredFun (hf.integrable one_le_two))
      (integrable_centeredFun (hg.integrable one_le_two)),
      integral_centeredFun (hf.integrable one_le_two),
      integral_centeredFun (hg.integrable one_le_two), sub_zero]
  rw [h0]
  ring

/-- The centered class of a `P`-Donsker class of measurable functions in `L₂(P)` satisfies the
`L₂(P)` form `IsDonskerL2`: the `L₂(P)` semimetric on the centered class is `ρ_P` on `𝓕`, and
`IsDonsker.variance_net_and_equicontinuous` applies. No condition on the means is needed. -/
theorem IsDonsker.isDonskerL2_centeredClass {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) :
    IsDonskerL2 P (centeredClass P 𝓕) := by
  classical
  obtain ⟨hnet, haec⟩ := hD.variance_net_and_equicontinuous hFm hf2
  refine ⟨?_, fun ε hε => ?_, fun x hx η hη => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact memLp_centeredFun (hf2 f hf)
  · obtain ⟨S, hS𝓕, hS⟩ := hnet (ε ^ 2) (by positivity)
    refine ⟨S.image (centeredFun P), ?_, ?_⟩
    · intro h hh
      rw [Finset.coe_image] at hh
      obtain ⟨g, hg, rfl⟩ := hh
      exact ⟨g, hS𝓕 hg, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨g, hgS, hg⟩ := hS f hf
      refine ⟨centeredFun P g, Finset.mem_image_of_mem _ hgS, ?_⟩
      have hm := (memLp_centeredFun (hf2 f hf)).sub (memLp_centeredFun (hf2 g (hS𝓕 hgS)))
      refine eLpNorm_two_lt_of_integral_sq_lt_sq hm hε ?_
      rw [integral_sq_centeredFun_sub (hf2 f hf) (hf2 g (hS𝓕 hgS))]
      exact hg
  · obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
    refine ⟨√δ, Real.sqrt_pos.2 hδ, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
    rintro ω ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, hfg, hgt⟩
    refine ⟨f, hf, g, hg, ?_, ?_⟩
    · have hm := (memLp_centeredFun (hf2 f hf)).sub (memLp_centeredFun (hf2 g hg))
      have := integral_sq_lt_of_eLpNorm_lt hm (Real.sqrt_pos.2 hδ) hfg
      rwa [integral_sq_centeredFun_sub (hf2 f hf) (hf2 g hg), Real.sq_sqrt hδ.le] at this
    · rwa [empProc_centeredFun_sub ((hf2 f hf).integrable one_le_two)
        ((hf2 g hg).integrable one_le_two)] at hgt

omit [IsProbabilityMeasure P] in
/-- The centered class of a pointwise measurable class with an integrable envelope is pointwise
measurable (Example 2.3.4, p. 174): the means of the approximating sequence converge by
dominated convergence. -/
theorem IsPointwiseMeasurable.centeredClass {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsPointwiseMeasurable (centeredClass P 𝓕) := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  refine ⟨?_, centeredFun P '' 𝓖, image_mono h𝓖𝓕, h𝓖c.image _, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (hFm f hf).sub_const _
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha𝓖, hlim⟩ := happrox f hf
    refine ⟨fun m => centeredFun P (a m), fun m => mem_image_of_mem _ (ha𝓖 m), fun x => ?_⟩
    have hint : Tendsto (fun m => ∫ z, a m z ∂P) atTop (𝓝 (∫ z, f z ∂P)) :=
      tendsto_integral_of_dominated_convergence G
        (fun m => (hFm _ (h𝓖𝓕 (ha𝓖 m))).aestronglyMeasurable) hGi
        (fun m => ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; exact hG _ (h𝓖𝓕 (ha𝓖 m)) z)
        (ae_of_all _ hlim)
    exact (hlim x).sub hint

omit [IsProbabilityMeasure P] in
/-- An integrable envelope of `𝓕` gives the integrable envelope `G + PG` of the centered
class. -/
theorem abs_centeredFun_le {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∀ h ∈ centeredClass P 𝓕, ∀ z, |h z| ≤ G z + ∫ y, G y ∂P := by
  rintro _ ⟨f, hf, rfl⟩ z
  exact (abs_sub _ _).trans
    (add_le_add (hG f hf z) (abs_integral_le_integral_of_envelope hGi hG hf))

end Centred

/-! ### Corollary 2.3.12 -/

section Corollary

omit [IsProbabilityMeasure P] in
/-- On a set of mean-zero functions, the supremum of `|𝔾ₙ h|` is the supremum of the linear
functional `h ↦ n^{-1/2} ∑ᵢ h(yᵢ)`. -/
theorem empProcSup_eq_supAbs_of_integral_eq_zero {S : Set (𝒳 → ℝ)}
    (hS : ∀ h ∈ S, ∫ x, h x ∂P = 0) {n : ℕ} (y : Fin n → 𝒳) :
    empProcSup P S y = supAbs S (fun h => ∑ i, (Real.sqrt n)⁻¹ * h (y i)) := by
  refine biSup_congr fun h hh => ?_
  rw [empProc, hS h hh, Finset.mul_sum]
  simp only [sub_zero]

/-- **Corollary 2.3.12, (i) ⇒ (iii)** (p. 178), with (2.3.8) (p. 177) in the variance form: for
a pointwise measurable (Example 2.3.4, p. 174) `P`-Donsker class `𝓕` of square-integrable
functions with an integrable envelope, for every `ε > 0` there is `δ > 0` with
`E* sup_{f, g ∈ 𝓕, Var_P(f − g) < δ} |𝔾ₙ(f − g)| ≤ ε` for all large `n`.

Proof: the centered class satisfies `IsDonskerL2` (`IsDonsker.isDonskerL2_centeredClass`), is
pointwise measurable and has an integrable envelope, so Lemma 2.3.11 in the library's form
(`IsDonskerL2.exists_eventually_lintegral_empProcSup_pairDiff_le`) bounds the mean over its
countable subclass; the supremum over `𝓕` is dominated by that over the centered class (same
`𝔾ₙ`, and the `L₂(P)` semimetric there is `ρ_P`), which equals the supremum over the countable
subclass (`supAbs_pairDiff_eq_of_net`), a measurable majorant. -/
theorem IsDonsker.variance_mean_equicontinuous {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      outerLIntegral (canonLaw P)
        (fun ω => varianceModulus P 𝓕 δ (fun i : Fin n => canonSample i ω)) ≤
          ENNReal.ofReal ε := by
  intro ε hε
  have hFm := hpm.1
  have hDc := hD.isDonskerL2_centeredClass hFm hf2
  have hpmc := hpm.centeredClass hGi hG
  have hGc := abs_centeredFun_le hGi hG
  have hGci : Integrable (fun z => G z + ∫ y, G y ∂P) P := hGi.add (integrable_const _)
  obtain ⟨hcm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpmc
  obtain ⟨δ, hδ, hev⟩ := hDc.exists_eventually_lintegral_empProcSup_pairDiff_le
    (hpm.centeredClass hGi hG) hGci hGc h𝓖𝓕 h𝓖c hε
  refine ⟨δ ^ 2, by positivity, hev.mono fun n hn => ?_⟩
  -- every member of the centered class has mean zero
  have hmean : ∀ h ∈ centeredClass P 𝓕, Integrable h P ∧ ∫ x, h x ∂P = 0 := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨integrable_centeredFun ((hf2 f hf).integrable one_le_two),
      integral_centeredFun ((hf2 f hf).integrable one_le_two)⟩
  have hpair : ∀ 𝓗 ⊆ centeredClass P 𝓕, ∀ h ∈ pairDiff 𝓗 P δ, ∫ x, h x ∂P = 0 := by
    rintro 𝓗 h𝓗 _ ⟨a, ha, b, hb, -, rfl⟩
    simp only [Pi.sub_apply]
    rw [integral_sub (hmean a (h𝓗 ha)).1 (hmean b (h𝓗 hb)).1, (hmean a (h𝓗 ha)).2,
      (hmean b (h𝓗 hb)).2, sub_zero]
  -- the pointwise bound by the supremum over the countable subclass
  have hbound : ∀ y : Fin n → 𝒳,
      varianceModulus P 𝓕 (δ ^ 2) y ≤ empProcSup P (pairDiff 𝓖 P δ) y := by
    intro y
    rw [empProcSup_eq_supAbs_of_integral_eq_zero (hpair 𝓖 h𝓖𝓕) y,
      ← supAbs_pairDiff_eq_of_net hcm hDc.1 hDc.2.1 h𝓖𝓕 happrox δ
        (fun _ => (Real.sqrt n)⁻¹) y (fun _ => rfl),
      ← empProcSup_eq_supAbs_of_integral_eq_zero (hpair _ subset_rfl) y]
    refine iSup₂_le fun f hf => iSup₂_le fun g hg => iSup_le fun hv => ?_
    have hm := (memLp_centeredFun (hf2 f hf)).sub (memLp_centeredFun (hf2 g hg))
    have hL2 : eLpNorm (centeredFun P f - centeredFun P g) 2 P < ENNReal.ofReal δ := by
      refine eLpNorm_two_lt_of_integral_sq_lt_sq hm hδ ?_
      rw [integral_sq_centeredFun_sub (hf2 f hf) (hf2 g hg)]
      exact hv
    refine le_iSup₂_of_le (f := fun h _ => ENNReal.ofReal |empProc P h y|)
      (centeredFun P f - centeredFun P g)
      ⟨_, mem_image_of_mem _ hf, _, mem_image_of_mem _ hg, hL2, rfl⟩ ?_
    rw [empProc_centeredFun_sub ((hf2 f hf).integrable one_le_two)
      ((hf2 g hg).integrable one_le_two)]
  have hmeas : Measurable fun ω : ℕ → 𝒳 =>
      empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => canonSample i ω) := by
    refine (measurable_empProcSup (P := P) (countable_pairDiff h𝓖c δ) ?_ n).comp
      (measurable_pi_iff.2 fun i => measurable_canonSample i)
    rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact (hcm a (h𝓖𝓕 ha)).sub (hcm b (h𝓖𝓕 hb))
  exact (outerLIntegral_le_lintegral hmeas fun ω => hbound _).trans hn

/-- **Corollary 2.3.12** (p. 178): for a pointwise measurable class `𝓕` (Example 2.3.4,
p. 174) of square-integrable functions with an integrable envelope, the following are
equivalent:
(i) `𝓕` is `P`-Donsker (`IsDonsker`, p. 130);
(ii) `(𝓕, ρ_P)` is totally bounded and `𝔾ₙ` is asymptotically `ρ_P`-equicontinuous in outer
probability (2.1.8);
(iii) `(𝓕, ρ_P)` is totally bounded and `𝔾ₙ` is asymptotically `ρ_P`-equicontinuous in outer
mean (2.3.8).
The semimetric enters through its square `Var_P(f − g)`. Pointwise measurability and the
envelope are the library's hypotheses (see the module docstring); the envelope also supplies the
pointwise finiteness `sup_f |f(x) − Pf| < ∞` used in (ii) ⇒ (i). -/
theorem tfae_isDonsker_variance {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    [IsDonsker P 𝓕,
      (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
          x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η),
      (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        outerLIntegral (canonLaw P)
          (fun ω => varianceModulus P 𝓕 δ (fun i : Fin n => canonSample i ω)) ≤
            ENNReal.ofReal ε)].TFAE := by
  have hB := isPointwiseCenteredBounded_of_envelope hGi hG
  tfae_have 1 → 3 := fun hD =>
    ⟨(hD.variance_net_and_equicontinuous hpm.1 hf2).1,
      hD.variance_mean_equicontinuous hpm hf2 hGi hG⟩
  tfae_have 3 → 2 := fun ⟨hnet, hmean⟩ => ⟨hnet, variance_equicontinuous_of_mean hmean⟩
  tfae_have 2 → 1 := fun ⟨hnet, haec⟩ =>
    isDonsker_of_variance_net_and_equicontinuous hB hpm.1 hf2 hnet haec
  tfae_finish

/-- **Non-vacuity of Corollary 2.3.12**: for a single measurable function `f ∈ L₂(P)` the
hypotheses of `tfae_isDonsker_variance` hold (the class is countable, hence pointwise
measurable, with the integrable envelope `|f|`), and condition (iii), asymptotic
`ρ_P`-equicontinuity in mean, follows from the Donsker property (i)
(`isDonsker_singleton`). -/
theorem variance_net_and_mean_singleton {f : 𝒳 → ℝ} (hfm : Measurable f) (hf2 : MemLp f 2 P) :
    (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ {f} ∧
      ∀ g ∈ ({f} : Set (𝒳 → ℝ)), ∃ h ∈ S, Var[g - h; P] < ε) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      outerLIntegral (canonLaw P)
        (fun ω => varianceModulus P {f} δ (fun i : Fin n => canonSample i ω)) ≤
          ENNReal.ofReal ε := by
  have hpm : IsPointwiseMeasurable ({f} : Set (𝒳 → ℝ)) :=
    ⟨fun g hg => hg ▸ hfm, {f}, subset_rfl, countable_singleton f,
      fun g hg => ⟨fun _ => g, fun _ => hg, fun _ => tendsto_const_nhds⟩⟩
  exact ((tfae_isDonsker_variance hpm (fun g hg => hg ▸ hf2) (G := fun x => |f x|)
    (hf2.integrable one_le_two).abs (fun g hg z => by rw [mem_singleton_iff.1 hg])).out 1 3).1
    (isDonsker_singleton hfm hf2)

end Corollary

end EmpiricalProcess
