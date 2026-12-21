/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.WeakEnvelopeSpike
import EmpiricalProcess.Probability.ConverseCLT

/-!
# Theorem 2.5.8 with `L₂(P)` covering numbers

van der Vaart and Wellner (2023), **Theorem 2.5.8** (p. 195): a class `𝓕` of measurable
functions with
`∫₀^∞ √(log N_[](ε, 𝓕, L_{2,∞}(P))) dε + ∫₀^∞ √(log N(ε, 𝓕, L₂(P))) dε < ∞`
whose envelope has a weak second moment is `P`-Donsker.

`isDonsker_of_weakL2Bracketing` states the theorem with `L₂(P)` *packing* numbers and with the
members of `𝓕` assumed in `L₂(P)`. This file states it with the book's *covering* numbers
(Definition 2.1.5, p. 132: the least number of open balls `{g : ‖g − c‖_{P,2} < ε}` covering
`𝓕`, with centres `c` of finite norm, not necessarily in `𝓕`), and drops the assumption
`𝓕 ⊆ L₂(P)`: a finite covering integral forces it.

## Main definitions

* `l2CoveringNumber P ε 𝓕 = N(ε, 𝓕, L₂(P))`, `⊤` when no finite cover exists.
* `l2CoveringIntegral P δ 𝓕 = ∫₀^δ √(1 + log N(ε, 𝓕, L₂(P))) dε`, in extended values.

## Main results

* `lpPackingNumber_two_mul_le_l2CoveringNumber`: `D(2ε) ≤ N(ε)` (p. 147).
* `l2CoveringNumber_two_mul_le_lpPackingNumber`: `N(2ε) ≤ D(ε)` for `𝓕 ⊆ L₂(P)` (p. 147, with
  the strict inequality of open balls).
* `l2PackingIntegral_le_two_mul_l2CoveringIntegral`,
  `l2CoveringIntegral_le_two_mul_l2PackingIntegral`: the two entropy integrals are finite
  together (for `𝓕 ⊆ L₂(P)`).
* `memLp_two_of_l2CoveringIntegral_ne_top`: a finite covering integral forces `𝓕 ⊆ L₂(P)`
  (no measurability hypothesis is needed, and the conclusion includes a.e. strong
  measurability, since `eLpNorm` is `∞` on functions that are not a.e. strongly measurable).
* `isDonskerL2_of_weakL2Bracketing_covering`, `isDonsker_of_weakL2Bracketing_covering`:
  **Theorem 2.5.8 with covering numbers**, without the hypothesis `𝓕 ⊆ L₂(P)`.
* `isDonsker_spikeClass_of_weakL2Bracketing_covering`: non-vacuity, a class with no
  square-integrable envelope.
* `not_isDonsker_singleton_spikeWeight`: the hypothesis `𝓕 ⊆ L₂(P)` cannot be dropped from the
  packing-number form `isDonsker_of_weakL2Bracketing`. The single function `c(k)`,
  `c(k)² = 2^{k+1}/(k+1)`, under the geometric law `P{k} = 2^{-(k+1)}` has a weak second moment,
  bracketing and packing numbers at most `1`, and is not square integrable, so `{c}` is not
  Donsker. Its `L₂(P)` covering numbers are infinite, so the covering form excludes it.

## Hypotheses compared with the book

* Entropy integrals: `∫₀¹ √(1 + log N) dε` in place of `∫₀^∞ √(log N) dε`; finiteness of the
  book's integrals implies finiteness of these, so the hypotheses are weaker.
* The members of `𝓕` are measurable (the book: "a class of measurable functions").
* `isDonsker_of_weakL2Bracketing_covering` assumes `[Nonempty 𝓕]` in addition (the library's
  weak convergence statement; it is used only to get `G ≥ 0` from `G ≥ |f|`).
  `isDonskerL2_of_weakL2Bracketing_covering` does not.
* The envelope is a measurable function `G ≥ |f|` with `x² P(G > x) → 0`. The book defines an
  envelope as any `F ≥ |f|`; its condition is read here for the minimal envelope
  `F = sup_f |f|`, the weakest choice, which may be non-measurable, so that the condition is
  `P*(F > x) = o(x⁻²)`. A measurable cover `F*` of `F` has `P(F* > x) = P*(F > x)`, so a
  measurable envelope with a weak second moment exists exactly when this condition holds
  (measurable covers, §1.2). That equivalence is not formalized here.
* Weak `L₂` brackets need only measurable endpoints (the book: endpoints of finite norm), which
  only lowers bracketing numbers.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Covering numbers in `L₂(P)` -/

/-- The covering number `N(ε, 𝓕, L₂(P))` (van der Vaart and Wellner (2023), Definition 2.1.5,
p. 132): the least number of open balls `{g : ‖g − c‖_{P,2} < ε}` with centres `c ∈ L₂(P)`
needed to cover `𝓕`; the centres need not belong to `𝓕`. It is `⊤` when no finite cover
exists. -/
noncomputable def l2CoveringNumber (P : Measure 𝒳) (ε : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) : ℕ∞ :=
  ⨅ (S : Finset (𝒳 → ℝ)) (_ : ∀ c ∈ S, MemLp c 2 P)
    (_ : ∀ f ∈ 𝓕, ∃ c ∈ S, eLpNorm (f - c) 2 P < ε), (S.card : ℕ∞)

/-- `∫₀^δ √(1 + log N(ε, 𝓕, L₂(P))) dε` with covering numbers, in extended values. -/
noncomputable def l2CoveringIntegral (P : Measure 𝒳) (δ : ℝ) (𝓕 : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc 0 δ, entropyIntegrand (l2CoveringNumber P (ENNReal.ofReal ε) 𝓕)

variable {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}

theorem l2CoveringNumber_anti {ε ε' : ℝ≥0∞} (h : ε ≤ ε') :
    l2CoveringNumber P ε' 𝓕 ≤ l2CoveringNumber P ε 𝓕 :=
  iInf_mono fun _ => iInf_mono fun _ => iInf_mono' fun hc =>
    ⟨fun f hf => (hc f hf).imp fun _ hx => ⟨hx.1, hx.2.trans_le h⟩, le_rfl⟩

/-- A finite cover gives an upper bound for the covering number. -/
theorem l2CoveringNumber_le_card {ε : ℝ≥0∞} (S : Finset (𝒳 → ℝ)) (hS : ∀ c ∈ S, MemLp c 2 P)
    (hc : ∀ f ∈ 𝓕, ∃ c ∈ S, eLpNorm (f - c) 2 P < ε) :
    l2CoveringNumber P ε 𝓕 ≤ S.card :=
  iInf₂_le_of_le S hS (iInf_le_of_le hc le_rfl)

/-- A finite covering number is attained by a cover. -/
theorem exists_cover_of_l2CoveringNumber_ne_top {ε : ℝ≥0∞} (h : l2CoveringNumber P ε 𝓕 ≠ ⊤) :
    ∃ S : Finset (𝒳 → ℝ), (∀ c ∈ S, MemLp c 2 P) ∧
      ∀ f ∈ 𝓕, ∃ c ∈ S, eLpNorm (f - c) 2 P < ε := by
  by_contra hno
  push Not at hno
  apply h
  refine eq_top_iff.2 (le_iInf fun S => le_iInf fun hS => le_iInf fun hc => ?_)
  obtain ⟨f, hf, hfar⟩ := hno S hS
  obtain ⟨c, hcS, hlt⟩ := hc f hf
  exact absurd hlt (not_lt.2 (hfar c hcS))

/-- **Packing numbers are bounded by covering numbers** (p. 147): `D(2ε, 𝓕, L₂(P)) ≤
N(ε, 𝓕, L₂(P))`. Two members of a `2ε`-separated set cannot lie in one open `ε`-ball. -/
theorem lpPackingNumber_two_mul_le_l2CoveringNumber (ε : ℝ≥0∞) :
    lpPackingNumber 2 P (2 * ε) 𝓕 ≤ l2CoveringNumber P ε 𝓕 := by
  classical
  refine le_iInf fun S => le_iInf fun hS => le_iInf fun hc => ?_
  refine lpPackingNumber_le_of_forall_finset fun T hT hsep => ?_
  let ctr : (𝒳 → ℝ) → (𝒳 → ℝ) := fun t => if ht : t ∈ 𝓕 then (hc t ht).choose else 0
  have hctr : ∀ t ∈ 𝓕, ctr t ∈ S ∧ eLpNorm (t - ctr t) 2 P < ε := fun t ht => by
    simp only [ctr, ht, ↓reduceDIte]
    exact (hc t ht).choose_spec
  refine Finset.card_le_card_of_injOn ctr (fun t ht => (hctr t (hT ht)).1) ?_
  intro t ht t' ht' heq
  by_contra hne
  have h1 := hctr t (hT ht)
  have h2 := hctr t' (hT ht')
  have hsep' := hsep ht ht' hne
  have hdec : t - t' = (t - ctr t) + (ctr t - t') := by abel
  have hle := eLpNorm_add_le (f := t - ctr t) (g := ctr t - t') (μ := P) one_le_two
  rw [← hdec] at hle
  have h2' : eLpNorm (ctr t - t') 2 P < ε := by
    have heq' : ctr t = ctr t' := heq
    rw [heq', eLpNorm_sub_comm]; exact h2.2
  have : eLpNorm (t - t') 2 P < 2 * ε := by
    rw [two_mul]; exact hle.trans_lt (ENNReal.add_lt_add h1.2 h2')
  exact absurd hsep' (not_lt.2 this.le)

/-- **Covering numbers are bounded by packing numbers** (p. 147): for `𝓕 ⊆ L₂(P)` and
`0 < ε < ∞`, `N(2ε, 𝓕, L₂(P)) ≤ D(ε, 𝓕, L₂(P))`. A maximal `ε`-separated subset of `𝓕` is an
`ε`-net, whose closed `ε`-balls lie in the open `2ε`-balls. -/
theorem l2CoveringNumber_two_mul_le_lpPackingNumber (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {ε : ℝ≥0∞}
    (hε0 : ε ≠ 0) (hεt : ε ≠ ⊤) :
    l2CoveringNumber P (2 * ε) 𝓕 ≤ lpPackingNumber 2 P ε 𝓕 := by
  by_cases hD : lpPackingNumber 2 P ε 𝓕 = ⊤
  · rw [hD]; exact le_top
  obtain ⟨S, hSF, hScard, hnet⟩ := exists_finset_net_card_le_lpPackingNumber hD
  have hlt : ε < 2 * ε := by
    rw [two_mul]; exact ENNReal.lt_add_right hεt hε0
  refine (l2CoveringNumber_le_card S (fun c hc => hF2 c (hSF hc)) fun f hf => ?_).trans ?_
  · obtain ⟨c, hc, hfc⟩ := hnet f hf
    exact ⟨c, hc, hfc.trans_lt hlt⟩
  · rw [← ENat.natCast_toNat hD]
    exact_mod_cast hScard

/-! ### Comparison of the entropy integrals -/

/-- The substitution `ε = 2u` in a set integral over `(0, δ]`. -/
theorem setLIntegral_Ioc_comp_half {g : ℝ → ℝ≥0∞} (hg : Measurable g) (δ : ℝ) :
    ∫⁻ ε in Ioc 0 δ, g (ε / 2) = 2 * ∫⁻ u in Ioc 0 (δ / 2), g u := by
  have hind : (fun ε => (Ioc 0 δ).indicator (fun ε => g (ε / 2)) ε) =
      fun ε => (Ioc 0 (δ / 2)).indicator g (ε / 2) := by
    funext ε
    by_cases h : ε ∈ Ioc 0 δ
    · have h' : ε / 2 ∈ Ioc 0 (δ / 2) := ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_mem h, indicator_of_mem h']
    · have h' : ε / 2 ∉ Ioc 0 (δ / 2) := fun h' =>
        h ⟨by linarith [h'.1], by linarith [h'.2]⟩
      rw [indicator_of_notMem h, indicator_of_notMem h']
  have hmap : Measure.map (fun ε : ℝ => ε / 2) volume = (2 : ℝ≥0∞) • volume := by
    have h := Real.map_volume_mul_left (a := (2 : ℝ)⁻¹) (by norm_num)
    have hf : (fun ε : ℝ => ε / 2) = fun ε => (2 : ℝ)⁻¹ * ε := by
      funext ε; ring
    rw [hf, h, inv_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  have hm : ∫⁻ ε, (Ioc 0 (δ / 2)).indicator g (ε / 2) =
      ∫⁻ u, (Ioc 0 (δ / 2)).indicator g u ∂(Measure.map (fun ε : ℝ => ε / 2) volume) :=
    (lintegral_map (hg.indicator measurableSet_Ioc) (by fun_prop)).symm
  rw [← lintegral_indicator measurableSet_Ioc, hind, ← lintegral_indicator measurableSet_Ioc,
    hm, hmap, lintegral_smul_measure, smul_eq_mul]

theorem measurable_entropyIntegrand_comp {N : ℝ≥0∞ → ℕ∞} (hN : Antitone N) :
    Measurable fun ε : ℝ => entropyIntegrand (N (ENNReal.ofReal ε)) :=
  (show Antitone fun ε : ℝ => entropyIntegrand (N (ENNReal.ofReal ε)) from
    fun _ _ h => entropyIntegrand_mono (hN (ENNReal.ofReal_le_ofReal h))).measurable

/-- **The packing integral is bounded by the covering integral**:
`∫₀^δ √(1 + log D(ε)) dε ≤ 2 ∫₀^δ √(1 + log N(ε)) dε` for `δ ≥ 0`. -/
theorem l2PackingIntegral_le_two_mul_l2CoveringIntegral {δ : ℝ} (hδ : 0 ≤ δ) :
    l2PackingIntegral P δ 𝓕 ≤ 2 * l2CoveringIntegral P δ 𝓕 := by
  have hpt : ∀ ε : ℝ, entropyIntegrand (lpPackingNumber 2 P (ENNReal.ofReal ε) 𝓕) ≤
      entropyIntegrand (l2CoveringNumber P (ENNReal.ofReal (ε / 2)) 𝓕) := fun ε => by
    refine entropyIntegrand_mono (le_trans (lpPackingNumber_anti ?_)
      (lpPackingNumber_two_mul_le_l2CoveringNumber _))
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc l2PackingIntegral P δ 𝓕
      ≤ ∫⁻ ε in Ioc 0 δ, entropyIntegrand (l2CoveringNumber P (ENNReal.ofReal (ε / 2)) 𝓕) :=
        lintegral_mono fun ε => hpt ε
    _ = 2 * l2CoveringIntegral P (δ / 2) 𝓕 :=
        setLIntegral_Ioc_comp_half (g := fun ε =>
          entropyIntegrand (l2CoveringNumber P (ENNReal.ofReal ε) 𝓕))
          (measurable_entropyIntegrand_comp fun _ _ h => l2CoveringNumber_anti h) δ
    _ ≤ 2 * l2CoveringIntegral P δ 𝓕 := by
        gcongr
        exact lintegral_mono_set (Ioc_subset_Ioc_right (by linarith))

/-- **The covering integral is bounded by the packing integral** for `𝓕 ⊆ L₂(P)`:
`∫₀^δ √(1 + log N(ε)) dε ≤ 2 ∫₀^δ √(1 + log D(ε)) dε` for `δ ≥ 0`. -/
theorem l2CoveringIntegral_le_two_mul_l2PackingIntegral (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    l2CoveringIntegral P δ 𝓕 ≤ 2 * l2PackingIntegral P δ 𝓕 := by
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) δ, entropyIntegrand (l2CoveringNumber P (ENNReal.ofReal ε) 𝓕) ≤
      entropyIntegrand (lpPackingNumber 2 P (ENNReal.ofReal (ε / 2)) 𝓕) := fun ε hε => by
    have h0 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith [hε.1])).ne'
    refine entropyIntegrand_mono (le_trans (l2CoveringNumber_anti (le_of_eq ?_))
      (l2CoveringNumber_two_mul_le_lpPackingNumber hF2 h0 ENNReal.ofReal_ne_top))
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc l2CoveringIntegral P δ 𝓕
      ≤ ∫⁻ ε in Ioc 0 δ, entropyIntegrand (lpPackingNumber 2 P (ENNReal.ofReal (ε / 2)) 𝓕) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = 2 * l2PackingIntegral P (δ / 2) 𝓕 :=
        setLIntegral_Ioc_comp_half (g := fun ε =>
          entropyIntegrand (lpPackingNumber 2 P (ENNReal.ofReal ε) 𝓕))
          (measurable_entropyIntegrand_comp fun _ _ h => lpPackingNumber_anti h) δ
    _ ≤ 2 * l2PackingIntegral P δ 𝓕 := by
        gcongr
        exact lintegral_mono_set (Ioc_subset_Ioc_right (by linarith))

/-- **A finite covering integral forces `𝓕 ⊆ L₂(P)`** (implicit in the book, since covering
balls have centres of finite norm, Definition 2.1.5). -/
theorem memLp_two_of_l2CoveringIntegral_ne_top {δ : ℝ} (hδ : 0 < δ)
    (hJ : l2CoveringIntegral P δ 𝓕 ≠ ⊤) : ∀ f ∈ 𝓕, MemLp f 2 P := by
  intro f hf
  have hN : l2CoveringNumber P (ENNReal.ofReal δ) 𝓕 ≠ ⊤ :=
    ne_top_of_lintegral_entropyIntegrand_ne_top (N := fun ε => l2CoveringNumber P ε 𝓕)
      (fun _ _ h => l2CoveringNumber_anti h) hδ hJ hδ
  obtain ⟨S, hS, hc⟩ := exists_cover_of_l2CoveringNumber_ne_top hN
  obtain ⟨c, hcS, hfc⟩ := hc f hf
  have hfc2 : MemLp (f - c) 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hfc.trans ENNReal.ofReal_lt_top)
  have := hfc2.add (hS c hcS)
  rwa [sub_add_cancel] at this

/-! ### Theorem 2.5.8 with covering numbers -/

section Main

variable [IsProbabilityMeasure P]

/-- **Theorem 2.5.8** (van der Vaart and Wellner (2023), p. 195) with the book's `L₂(P)`
covering numbers, in the library's `L₂(P)` form `IsDonskerL2`: a class of measurable functions
with finite weak `L₂` bracketing integral, finite `L₂(P)` covering integral and a measurable
envelope with a weak second moment. The members need not be assumed square integrable
(`memLp_two_of_l2CoveringIntegral_ne_top`). Non-vacuity:
`isDonskerL2_spikeClass_of_weakL2Bracketing_covering`. -/
theorem isDonskerL2_of_weakL2Bracketing_covering (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hJb : weakL2BracketingIntegral P 1 𝓕 ≠ ⊤) (hJc : l2CoveringIntegral P 1 𝓕 ≠ ⊤)
    {G : 𝒳 → ℝ} (hGm : Measurable G) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGw : HasWeakSecondMoment P G) : IsDonskerL2 P 𝓕 := by
  have hJs : l2PackingIntegral P 1 𝓕 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hJc)
      (l2PackingIntegral_le_two_mul_l2CoveringIntegral zero_le_one)
  exact isDonskerL2_of_weakL2Bracketing hFm
    (memLp_two_of_l2CoveringIntegral_ne_top one_pos hJc) hJb hJs hGm hG hGw

/-- **Theorem 2.5.8** (van der Vaart and Wellner (2023), p. 195) with the book's `L₂(P)`
covering numbers: a nonempty class of measurable functions with finite weak `L₂` bracketing
integral, finite `L₂(P)` covering integral and a measurable envelope with a weak second moment
is `P`-Donsker. See the module docstring for the comparison with the book. Non-vacuity:
`isDonsker_spikeClass_of_weakL2Bracketing_covering` (no square-integrable envelope). -/
theorem isDonsker_of_weakL2Bracketing_covering [Nonempty 𝓕] (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hJb : weakL2BracketingIntegral P 1 𝓕 ≠ ⊤) (hJc : l2CoveringIntegral P 1 𝓕 ≠ ⊤)
    {G : 𝒳 → ℝ} (hGm : Measurable G) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGw : HasWeakSecondMoment P G) : IsDonsker P 𝓕 := by
  have hJs : l2PackingIntegral P 1 𝓕 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hJc)
      (l2PackingIntegral_le_two_mul_l2CoveringIntegral zero_le_one)
  exact isDonsker_of_weakL2Bracketing hFm
    (memLp_two_of_l2CoveringIntegral_ne_top one_pos hJc) hJb hJs hGm hG hGw

end Main

/-! ### Non-vacuity: the spike class -/

/-- The `L₂(P)` covering integral of the spikes is finite. -/
theorem l2CoveringIntegral_spikeClass_ne_top :
    l2CoveringIntegral geometricHalfLaw 1 spikeClass ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) l2PackingIntegral_spikeClass_ne_top)
    (l2CoveringIntegral_le_two_mul_l2PackingIntegral
      (by rintro _ ⟨k, rfl⟩; exact memLp_spikeIndicator k) zero_le_one)

/-- **The spike class satisfies Theorem 2.5.8 with covering numbers**, `L₂(P)` form. -/
theorem isDonskerL2_spikeClass_of_weakL2Bracketing_covering :
    IsDonskerL2 geometricHalfLaw spikeClass :=
  isDonskerL2_of_weakL2Bracketing_covering (fun f _ => measurable_of_countable f)
    weakL2BracketingIntegral_spikeClass_ne_top l2CoveringIntegral_spikeClass_ne_top
    (measurable_of_countable _) spikeClass_le_spikeWeight hasWeakSecondMoment_spikeWeight

/-- **Non-vacuity of Theorem 2.5.8 with covering numbers**: the spikes `c_k 1_{{k}}` under the
geometric law satisfy every hypothesis of `isDonsker_of_weakL2Bracketing_covering`, and no
envelope of the class is square integrable (`not_memLp_two_of_spikeClass_envelope`), so
Theorem 2.5.6 does not apply. -/
theorem isDonsker_spikeClass_of_weakL2Bracketing_covering :
    IsDonsker geometricHalfLaw spikeClass := by
  have : Nonempty spikeClass := ⟨⟨spikeIndicator 0, 0, rfl⟩⟩
  exact isDonsker_of_weakL2Bracketing_covering (fun f _ => measurable_of_countable f)
    weakL2BracketingIntegral_spikeClass_ne_top l2CoveringIntegral_spikeClass_ne_top
    (measurable_of_countable _) spikeClass_le_spikeWeight hasWeakSecondMoment_spikeWeight

/-! ### Square integrability of the members cannot be dropped in the packing form -/

/-- `spikeWeight`, the envelope of the spike class, is not square integrable. -/
theorem not_memLp_two_spikeWeight : ¬ MemLp spikeWeight 2 geometricHalfLaw :=
  not_memLp_two_of_spikeClass_envelope spikeClass_le_spikeWeight

/-- The weak `L₂` bracketing integral of a singleton `{f}` with `f` measurable is finite (one
degenerate bracket `[f, f]` at every level). -/
theorem weakL2BracketingIntegral_singleton_ne_top {P : Measure 𝒳} {f : 𝒳 → ℝ}
    (hf : Measurable f) : weakL2BracketingIntegral P 1 ({f} : Set (𝒳 → ℝ)) ≠ ⊤ := by
  refine lintegral_entropyIntegrand_ne_top_of_le_div_sq (K := 1)
    (N := fun ε => weakL2BracketingNumber P (ENNReal.ofReal ε) ({f} : Set (𝒳 → ℝ)))
    fun ε hε => ?_
  have hle : weakL2BracketingNumber P (ENNReal.ofReal ε) ({f} : Set (𝒳 → ℝ)) ≤ 1 := by
    have hcover : IsBracketCover (WeakL2Admissible P) (weakL2BracketSize P) (ENNReal.ofReal ε)
        ({f} : Set (𝒳 → ℝ)) (fun _ : Fin 1 => (f, f)) := by
      refine ⟨fun _ => ⟨⟨hf, hf⟩, le_rfl, ?_⟩, fun g hg => ⟨0, ?_⟩⟩
      · simp only [weakL2BracketSize]
        refine weakL2Norm_lt_of_weakL2NormSq_lt hε.1.le ?_
        rw [sub_self, weakL2NormSq_zero]; exact ENNReal.ofReal_pos.2 (pow_pos hε.1 2)
      · rw [mem_singleton_iff.1 hg]; exact ⟨le_rfl, le_rfl⟩
    exact iInf₂_le_of_le 1 ⟨_, hcover⟩ (by simp)
  refine ⟨ne_top_of_le_ne_top ENat.one_ne_top hle, ?_⟩
  have h1 := ENat.toNat_le_toNat hle ENat.one_ne_top
  have h3 : 1 ≤ 1 / ε ^ 2 := by
    rw [le_div_iff₀ (pow_pos hε.1 2)]; nlinarith [hε.1, hε.2]
  calc (((weakL2BracketingNumber P (ENNReal.ofReal ε) ({f} : Set (𝒳 → ℝ))).toNat : ℕ) : ℝ)
      ≤ 1 := by exact_mod_cast h1
    _ ≤ 1 / ε ^ 2 := h3

/-- The `L₂(P)` packing integral of a singleton is finite. -/
theorem l2PackingIntegral_singleton_ne_top {P : Measure 𝒳} (f : 𝒳 → ℝ) :
    l2PackingIntegral P 1 ({f} : Set (𝒳 → ℝ)) ≠ ⊤ := by
  refine lintegral_entropyIntegrand_ne_top_of_le_div_sq (K := 1)
    (N := fun ε => lpPackingNumber 2 P (ENNReal.ofReal ε) ({f} : Set (𝒳 → ℝ)))
    fun ε hε => ?_
  have hle : lpPackingNumber 2 P (ENNReal.ofReal ε) ({f} : Set (𝒳 → ℝ)) ≤ 1 :=
    iSup_le fun _ => iSup_le fun hS => iSup_le fun _ =>
      (Set.encard_le_encard hS).trans (by rw [Set.encard_singleton])
  refine ⟨ne_top_of_le_ne_top ENat.one_ne_top hle, ?_⟩
  have h1 := ENat.toNat_le_toNat hle ENat.one_ne_top
  have h3 : 1 ≤ 1 / ε ^ 2 := by
    rw [le_div_iff₀ (pow_pos hε.1 2)]; nlinarith [hε.1, hε.2]
  calc (((lpPackingNumber 2 P (ENNReal.ofReal ε) ({f} : Set (𝒳 → ℝ))).toNat : ℕ) : ℝ)
      ≤ 1 := by exact_mod_cast h1
    _ ≤ 1 / ε ^ 2 := h3

/-- **The hypothesis `𝓕 ⊆ L₂(P)` cannot be dropped from the packing form of Theorem 2.5.8**
(`isDonsker_of_weakL2Bracketing`). The singleton `{c}`, `c(k) = (2^{k+1}/(k+1))^{1/2}`, under
the geometric law `P{k} = 2^{-(k+1)}` satisfies every other hypothesis (finite weak `L₂`
bracketing and `L₂(P)` packing integrals, the envelope `c` itself with a weak second moment),
but `c ∉ L₂(P)`, so `{c}` is not `P`-Donsker (members of a Donsker class are square integrable,
`IsDonsker.memLp_two`). Its `L₂(P)` covering integral is infinite, so the covering form
`isDonsker_of_weakL2Bracketing_covering`, the book's form, does not apply. -/
theorem not_isDonsker_singleton_spikeWeight :
    weakL2BracketingIntegral geometricHalfLaw 1 ({spikeWeight} : Set (ℕ → ℝ)) ≠ ⊤ ∧
      l2PackingIntegral geometricHalfLaw 1 ({spikeWeight} : Set (ℕ → ℝ)) ≠ ⊤ ∧
      HasWeakSecondMoment geometricHalfLaw spikeWeight ∧
      l2CoveringIntegral geometricHalfLaw 1 ({spikeWeight} : Set (ℕ → ℝ)) = ⊤ ∧
      ¬ IsDonsker geometricHalfLaw ({spikeWeight} : Set (ℕ → ℝ)) := by
  refine ⟨weakL2BracketingIntegral_singleton_ne_top (measurable_of_countable _),
    l2PackingIntegral_singleton_ne_top _, hasWeakSecondMoment_spikeWeight, ?_, fun hD =>
      not_memLp_two_spikeWeight (hD.memLp_two rfl (measurable_of_countable _))⟩
  by_contra hJ
  exact not_memLp_two_spikeWeight
    (memLp_two_of_l2CoveringIntegral_ne_top one_pos hJ spikeWeight rfl)

end EmpiricalProcess
