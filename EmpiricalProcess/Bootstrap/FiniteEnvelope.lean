/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.Donsker
import EmpiricalProcess.Symmetrization.WeakSecondMoment

/-!
# The empirical bootstrap in probability under an integrable envelope

van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, first clause:
`sup_{h∈BL₁} |E_M h(Ĝₙ) − E h(G)| → 0` in outer probability. The bootstrap theorems of
`Bootstrap/InProbability.lean` and `Bootstrap/Donsker.lean` assume an envelope `G ∈ L₂(P)`. This
file removes that assumption: an integrable envelope `G ∈ L₁(P)` suffices, together with
square-integrability of each member of `𝓕` (`hf2`, part of the Donsker property: the marginal
limits have finite variances), which the `L₂` envelope used to supply.

## Where the `L₂` envelope was used, and how it is removed

The proof of `tendsto_measure_dBL_bootLawLInf` uses `hG2 : MemLp G 2 P` in four places.

1. *The envelope term of the finite bootstrap inequality* (`bootSupMean_le_weighted`, in
   `exists_eventually_measure_bootSupMean_le` and `lintegral_envelope_eq`). The term is
   `4 (n₀ − 1) n^{-1/4} · n⁻¹ ∑ᵢ 2 G(Xᵢ)`, whose expectation is `O(n^{-1/4}) · 2 P G`: only
   `P G < ∞` is needed. No truncation of the envelope is required, because the inequality
   already isolates the envelope in an `L₁` term; `hG2` entered only through `hG2.integrable`
   and measurability.
2. *The reduction to a countable subclass* (`supAbs_pairDiff_eq`, `permRadAvg_pairDiff_eq`,
   `radSupMean_pairDiff_eq`, Example 2.3.4, p. 174): approximating pairs must stay at
   `L₂(P)`-distance below `δ`, which was obtained by dominated convergence with the bound
   `(2G)² ∈ L₁`. Here it is obtained instead from Vitali's convergence theorem: a totally
   bounded subset of `L₂(P)` (`hnet`) is uniformly square-integrable
   (`unifIntegrable_of_net`), so pointwise convergence inside `𝓕` implies `L₂(P)` convergence
   (`tendsto_eLpNorm_sub_of_net`).
3. *Square-integrability of the members* (`memLp_comp_of_envelope`): replaced by `hf2`.
4. *The finite-dimensional marginals* (`tendsto_measure_dBL_map_coordVec`): only `hf2` is
   needed.

For Donsker classes (`Bootstrap/Donsker.lean`) the Rademacher hypothesis `hrad` was derived
from `haec` via Lemma 2.3.11 with a maximal term whose square is integrable under the `L₂`
envelope. Under an integrable envelope, Lemma 2.3.11 is
`exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakConv`
(`Symmetrization/WeakSecondMoment.lean`), which uses Lemma 2.3.9 (`t² P(‖Z₁‖_𝓖 > t) → 0`) and
therefore needs the weak convergence of `𝔾ₙ` (available from `exists_weakConv_empProcLInf`) and
`E_ν ‖z‖² < ∞` for the limit `ν`. The latter is the book's Proposition A.2.3 (p. 605) for the
tight Gaussian limit; it is a hypothesis of the Donsker-class theorem
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_integrable` below, `hA23` (for
every weak limit `ν` of `𝔾ₙ`, `∫ ‖z‖² dν < ∞`), discharged by
`lintegral_enorm_sq_ne_top_of_donsker` (`EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`).
Alternatively,
the conclusion of Lemma 2.3.9 itself can be assumed: `hwm : t² P*(‖f(X₀) − Pf‖_𝓕 > t) → 0`
(the weak second moment of `‖f − Pf‖_𝓕`, implied for instance by `t² P(G > t) → 0`). This is
exactly what the library's route to Lemma 2.3.11 consumes (Problem 2.3.3 and
Hoffmann-Jørgensen's inequality need `max_{k ≤ n} ‖Z_k‖ / √n → 0` in mean, which is equivalent
to the weak second moment for i.i.d. terms by Problem 2.3.3 (ii) and the final equivalence
there; only the direction used is formalized). Mathematically, `hwm` follows from the other
hypotheses: the library's Donsker theorem gives the limit; it is a separable centered Gaussian
process, so Proposition A.2.3 gives `hA23`; Lemma 2.3.9 then gives the weak moment for the
countable subclass `𝓖`, and pointwise measurability with the integrable envelope transfers it to
`𝓕`. This derivation is carried out in `EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`
(`lintegral_enorm_sq_ne_top_of_donsker` gives `hA23`,
`tendsto_sq_mul_measure_lt_iSup_centered_of_donsker` gives `hwm`, and
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_pointwise` is the bootstrap
theorem without either hypothesis). Apart from `hA23` or
`hwm`, the hypotheses are the library's framework (integrable envelope, pointwise
measurability, `hf2`, `hnet`, `haec`).

## Deviations

* The library's empirical process in `ℓ^∞(𝓕)` (`empProcLInf`) is built with an integrable
  envelope, which is kept. The book's Theorem 3.7.1 assumes only a finite envelope. Under the
  Donsker property this already yields an integrable envelope: by Lemma 2.3.9,
  `P*‖f − Pf‖_𝓕 < ∞`, and a finite envelope then gives `sup_f |Pf| < ∞`, so the measurable
  cover of `‖f‖_𝓕` is integrable. This implication relies on Proposition A.2.3 and is not
  formalized. The integrable envelope is therefore no stronger than the book's hypotheses,
  apart from measurability.
* `hf2` (each `f ∈ 𝓕` in `L₂(P)`) is also part of the Donsker property: "marginal convergence
  to a Gaussian process implies that … var Zi(f) < ∞" (proof of Lemma 2.3.9, p. 177).
* Pointwise measurability (Example 2.3.4, p. 174) is assumed, as in the rest of the library's
  bootstrap theorems; the book works with outer probabilities and no measurability.
* This file does not treat the second clause of (iii) (asymptotic measurability of `Ĝₙ`
  jointly in the data and the weights); under the hypotheses here it is in
  `Bootstrap/DonskerOnly.lean` (`prodCondWeakConvOuterProb_bootProcLInf_of_integrable`). The
  route is that of Theorem 3.7.3 (pp. 497–498) with `kₙ = n`, not the book's Poissonization.
* The almost sure Theorem 3.7.2 (`Bootstrap/AlmostSure.lean`) keeps its `L₂` envelope, which is
  implied by the book's condition `P*‖f − Pf‖²_𝓕 < ∞` with a finite envelope, up to
  measurability (by the same argument). It is not treated here.
* All constants are those of `Bootstrap/InProbability.lean` and `Bootstrap/Donsker.lean`.

## Main results

* `unifIntegrable_of_net`, `tendsto_eLpNorm_sub_of_net`: total boundedness in `L₂(P)` gives
  uniform square-integrability and Vitali convergence.
* `supAbs_pairDiff_eq_of_net`, `permRadAvg_pairDiff_eq_of_net`,
  `radSupMean_pairDiff_eq_of_net`: the countable-subclass reductions without an `L₂` envelope.
* `exists_eventually_measure_bootSupMean_le_of_integrable`: the oscillation term.
* `tendsto_measure_dBL_bootLawLInf_of_integrable`: Theorem 3.7.1 (first clause) with `hrad`.
* `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_integrable`: with the Donsker
  theorem.
* `exists_lintegral_radSupMean_pairDiff_le_of_weakConv`: `hrad` for Donsker classes (`hA23`).
* `exists_lintegral_radSupMean_pairDiff_le_of_mean`, `_of_weakMoment`: `hrad` from a mean
  bound, resp. from the weak second moment `hwm`.
* `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_integrable` (with `hA23`) and
  `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_weakMoment` (with `hwm`):
  Theorem 3.7.1 (first clause) for Donsker classes under an integrable envelope.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Vitali convergence inside a totally bounded class -/

section Vitali

variable {𝓕 : Set (𝒳 → ℝ)} {P : Measure 𝒳}

/-- **A totally bounded subset of `L₂(P)` is uniformly square-integrable**: if `𝓕 ⊆ L₂(P)` has
finite `L₂(P)`-nets inside `𝓕` at every radius, any family of members of `𝓕` is
uniformly integrable of order `2`. No finiteness of `P` is needed here;
`tendsto_eLpNorm_sub_of_net` adds `IsFiniteMeasure P` for Vitali's theorem. (A standard fact,
not stated in the book.) -/
theorem unifIntegrable_of_net (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {ι : Type*} {a : ι → 𝒳 → ℝ} (ha : ∀ i, a i ∈ 𝓕) : UnifIntegrable a 2 P := by
  rw [unifIntegrable_iff]
  intro ε hε
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ 2 * ENNReal.ofReal r ≤ ε := by
    obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos hε.ne')
    refine ⟨r, ENNReal.ofReal_pos.1 hr0, ?_⟩
    have := (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).1
      hrε.le
    rwa [mul_comm] at this
  obtain ⟨S, hS𝓕, hS⟩ := hnet r hr0
  have hfin := unifIntegrable_finite (ι := S) (μ := P) one_le_two ENNReal.ofNat_ne_top
    (f := fun g : S => (g : 𝒳 → ℝ)) fun g => hf2 g (hS𝓕 g.2)
  obtain ⟨δ, hδ, hδS⟩ := unifIntegrable_iff.1 hfin (ENNReal.ofReal r) (ENNReal.ofReal_pos.2 hr0)
  refine ⟨δ, hδ, fun i s hs => ?_⟩
  obtain ⟨g, hgS, hg⟩ := hS (a i) (ha i)
  have h1 : eLpNorm (a i) 2 (P.restrict s) ≤
      eLpNorm (a i - g) 2 (P.restrict s) + eLpNorm g 2 (P.restrict s) := by
    have := eLpNorm_add_le (μ := P.restrict s) (p := 2) (f := a i - g) (g := g) one_le_two
    rwa [sub_add_cancel] at this
  calc _ ≤ _ := h1
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hg.le) (hδS ⟨g, hgS⟩ s hs)
    _ = 2 * ENNReal.ofReal r := (two_mul _).symm
    _ ≤ ε := hr

/-- **Pointwise convergence inside a totally bounded class gives `L₂(P)` convergence**
(Vitali's convergence theorem with `unifIntegrable_of_net`). This replaces dominated convergence
with a square-integrable envelope in the reduction to a countable subclass. -/
theorem tendsto_eLpNorm_sub_of_net [IsFiniteMeasure P] (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {u : 𝒳 → ℝ} (hu : u ∈ 𝓕) {v : ℕ → 𝒳 → ℝ} (hv : ∀ m, v m ∈ 𝓕)
    (hlim : ∀ x, Tendsto (fun m => v m x) atTop (𝓝 (u x))) :
    Tendsto (fun m => eLpNorm (v m - u) 2 P) atTop (𝓝 0) :=
  tendsto_Lp_finite_of_tendsto_ae one_le_two ENNReal.ofNat_ne_top
    (fun m => (hFm _ (hv m)).aestronglyMeasurable) (hf2 u hu)
    (unifIntegrable_of_net hf2 hnet hv) (ae_of_all _ hlim)

/-- **Reduction to a countable subclass without an `L₂` envelope** (Example 2.3.4, p. 174):
`supAbs_pairDiff_eq` with the square-integrable envelope replaced by `hf2` and the finite nets
`hnet`; the approximating pairs stay at distance below `δ` by `tendsto_eLpNorm_sub_of_net`. -/
theorem supAbs_pairDiff_eq_of_net [IsFiniteMeasure P] {𝓖 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (h𝓖 : 𝓖 ⊆ 𝓕)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (δ : ℝ) {m : ℕ} (c : Fin m → ℝ) (y : Fin m → 𝒳) {F : (𝒳 → ℝ) → ℝ}
    (hF : ∀ h, F h = ∑ i, c i * h (y i)) :
    supAbs (pairDiff 𝓕 P δ) F = supAbs (pairDiff 𝓖 P δ) F := by
  refine le_antisymm ?_ (iSup₂_mono' fun h ⟨f, hf, g, hg, hfg, he⟩ =>
    ⟨h, ⟨f, h𝓖 hf, g, h𝓖 hg, hfg, he⟩, le_rfl⟩)
  refine iSup₂_le fun h ⟨f, hf, g, hg, hfg, he⟩ => ?_
  subst he
  obtain ⟨a, ha𝓖, haf⟩ := happrox f hf
  obtain ⟨b, hb𝓖, hbg⟩ := happrox g hg
  have hA := tendsto_eLpNorm_sub_of_net hFm hf2 hnet hf (fun k => h𝓖 (ha𝓖 k)) haf
  have hB := tendsto_eLpNorm_sub_of_net hFm hf2 hnet hg (fun k => h𝓖 (hb𝓖 k)) hbg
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
  have hval : Tendsto (fun k => ENNReal.ofReal |F (a k - b k)|) atTop
      (𝓝 (ENNReal.ofReal |F (f - g)|)) := by
    simp only [hF, Pi.sub_apply]
    refine ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp ?_
    exact tendsto_finsetSum _ fun i _ => ((haf (y i)).sub (hbg (y i))).const_mul (c i)
  refine le_of_tendsto hval (hev.mono fun k hk => ?_)
  exact le_iSup₂_of_le (f := fun h _ => ENNReal.ofReal |F h|) (a k - b k)
    ⟨a k, ha𝓖 k, b k, hb𝓖 k, hk, rfl⟩ le_rfl

/-- `permRadAvg_pairDiff_eq` without an `L₂` envelope. -/
theorem permRadAvg_pairDiff_eq_of_net [IsFiniteMeasure P] {𝓖 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (h𝓖 : 𝓖 ⊆ 𝓕)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (δ : ℝ) {n : ℕ} (x : Fin n → 𝒳) (K : ℕ) :
    permRadAvg (pairDiff 𝓕 P δ) x K = permRadAvg (pairDiff 𝓖 P δ) x K := by
  simp only [permRadAvg_eq]
  congr 1
  funext σ
  congr 1
  funext e
  exact supAbs_pairDiff_eq_of_net hFm hf2 hnet h𝓖 happrox δ
    (fun i => if i.val < K then (√(K : ℝ))⁻¹ * boolSign (e i) else 0) (fun i => x (σ i))
    fun h => mul_sum_filter_eq _ _ _

/-- `radSupMean_pairDiff_eq` without an `L₂` envelope. -/
theorem radSupMean_pairDiff_eq_of_net [IsFiniteMeasure P] {𝓖 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (h𝓖 : 𝓖 ⊆ 𝓕)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (δ : ℝ) {k : ℕ} (y : Fin k → 𝒳) :
    radSupMean (pairDiff 𝓕 P δ) y = radSupMean (pairDiff 𝓖 P δ) y := by
  simp only [radSupMean_eq]
  congr 1
  funext e
  refine supAbs_pairDiff_eq_of_net hFm hf2 hnet h𝓖 happrox δ
    (fun i => (√(k : ℝ))⁻¹ * boolSign (e i)) y fun h => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Vitali

/-! ### The oscillation term under an integrable envelope -/

section Oscillation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}
  {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- `lintegral_envelope_eq` with the envelope only integrable. -/
theorem lintegral_envelope_eq_of_integrable (hX : ∀ i, Measurable (X i))
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hGi : Integrable G (μ.map (X 0))) {n : ℕ}
    (hn : 0 < n) :
    ∫⁻ ω, (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (2 * G (X i ω)) ∂μ =
      ∫⁻ z, ENNReal.ofReal (2 * G z) ∂(μ.map (X 0)) := by
  have hGm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) (μ.map (X 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hGi.aestronglyMeasurable.aemeasurable.const_mul 2)
  have hi : ∀ i : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (2 * G (X i ω))) μ ∧
      ∫⁻ ω, ENNReal.ofReal (2 * G (X i ω)) ∂μ = ∫⁻ z, ENNReal.ofReal (2 * G z) ∂(μ.map (X 0)) := by
    intro i
    have hm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) (μ.map (X i)) := by
      rw [(hid i).map_eq]; exact hGm
    refine ⟨hm.comp_aemeasurable (hX i).aemeasurable, ?_⟩
    rw [← (hid i).map_eq, lintegral_map' hm (hX i).aemeasurable]
  rw [lintegral_const_mul'' (f := fun ω => ∑ i : Fin n, ENNReal.ofReal (2 * G (X i ω))) _
    (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ => (hi i).1),
    lintegral_finsetSum' (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ => (hi i).1]
  simp only [fun i : Fin n => (hi i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top _), one_mul]

variable [IsProbabilityMeasure μ]

/-- **Asymptotic equicontinuity of the bootstrap in probability under an integrable envelope**:
`exists_eventually_measure_bootSupMean_le` with `G ∈ L₂(P)` replaced by `G ∈ L₁(P)`, the
square-integrability `hf2` of the members and the finite nets `hnet`. The envelope term of the
finite bootstrap inequality `bootSupMean_le_weighted` has expectation `O(n^{-1/4}) · 2 P G`,
so only `P G < ∞` is used; the countable-subclass reduction uses
`permRadAvg_pairDiff_eq_of_net` and `radSupMean_pairDiff_eq_of_net`. -/
theorem exists_eventually_measure_bootSupMean_le_of_integrable (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hpm : IsPointwiseMeasurable 𝓕) (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, μ {ω | ENNReal.ofReal ε <
      bootSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin n => X i ω)} ≤ ENNReal.ofReal η := by
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  obtain ⟨P, hP⟩ : ∃ P, P = μ.map (X 0) := ⟨_, rfl⟩
  rw [← hP] at hGi hf2 hnet hrad ⊢
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  obtain ⟨δ, hδ, K₀, hK₀⟩ := hrad (ε * η / 16) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = K₀ + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∫⁻ z, ENNReal.ofReal (2 * G z) ∂P := ⟨_, rfl⟩
  have hCtop : C ≠ ⊤ := hC ▸ (hGi.const_mul 2).lintegral_lt_top.ne
  have hc𝓖 : (pairDiff 𝓖 P δ).Countable := countable_pairDiff h𝓖c δ
  have hm𝓖 : ∀ h ∈ pairDiff 𝓖 P δ, Measurable h := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  have hlim : Tendsto (fun n : ℕ => 4 * (n₀ - 1 : ℝ≥0∞) * (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) * C)
      atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul
      tendsto_natCast_rpow_neg_quarter (Or.inr (by finiteness : 4 * (n₀ - 1 : ℝ≥0∞) ≠ ⊤)))
      (Or.inr hCtop)
    simpa using h1
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * η / 2) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [eventually_ge_atTop n₀, hlim.eventually (Iic_mem_nhds hpos)] with n hn han
  have hn0 : 0 < n := by omega
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ≥0∞, c = 4 * (n₀ - 1 : ℝ≥0∞) * (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) :=
    ⟨_, rfl⟩
  rw [← hcdef] at han
  obtain ⟨env, henv⟩ : ∃ env : Ω → ℝ≥0∞,
      env = fun ω => (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (2 * G (X i ω)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Ω → ℝ≥0∞, R = fun ω => ∑ K ∈ Finset.Icc n₀ n,
      bootWeight n K * permRadAvg (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) K := ⟨_, rfl⟩
  have hXn : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hRm : ∀ K, Measurable fun ω => permRadAvg (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) K :=
    fun K => Measurable.permRadAvg hc𝓖 hm𝓖 (Y := fun ω (i : Fin n) => X i ω) hXn K
  have hRm' : Measurable R := hR ▸ Finset.measurable_sum _ fun K _ => (hRm K).const_mul _
  have henvm : AEMeasurable env μ := by
    rw [henv]
    have hGm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hGi.aestronglyMeasurable.aemeasurable.const_mul 2)
    refine (Finset.aemeasurable_fun_sum _ fun i _ => ?_).const_mul _
    have hm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) (μ.map (X i)) := by
      rw [(hid i).map_eq, ← hP]; exact hGm
    exact hm.comp_aemeasurable (hX i).aemeasurable
  -- the pointwise bound
  have hbound : ∀ ω, bootSupMean (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω) ≤ c * env ω + R ω := by
    intro ω
    rw [hcdef, henv, hR]
    refine (bootSupMean_le_weighted _ _ (by omega) hn).trans (add_le_add ?_ (le_of_eq ?_))
    · exact mul_le_mul_right (envAvg_pairDiff_le hG δ _) _
    · exact Finset.sum_congr rfl fun K _ => by
        rw [permRadAvg_pairDiff_eq_of_net hFm hf2 hnet h𝓖F happrox δ]
  -- the integral of the bound
  have hint : ∫⁻ ω, (c * env ω + R ω) ∂μ ≤ ENNReal.ofReal ε * ENNReal.ofReal η := by
    rw [lintegral_add_right _ hRm', lintegral_const_mul'' _ henvm, henv]
    simp only
    rw [lintegral_envelope_eq_of_integrable hX hid (by rw [← hP]; exact hGi) hn0, ← hP, ← hC]
    have hRint : ∫⁻ ω, R ω ∂μ ≤ ENNReal.ofReal (ε * η / 2) := by
      rw [hR, lintegral_finsetSum _ fun K _ => (hRm K).const_mul _]
      calc ∑ K ∈ Finset.Icc n₀ n, ∫⁻ ω, bootWeight n K *
            permRadAvg (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) K ∂μ
          ≤ ∑ K ∈ Finset.Icc n₀ n, bootWeight n K * ENNReal.ofReal (ε * η / 16) := by
            refine Finset.sum_le_sum fun K hK => ?_
            rw [lintegral_const_mul _ (hRm K)]
            refine mul_le_mul_right ?_ _
            have hK' := Finset.mem_Icc.1 hK
            rw [lintegral_permRadAvg_eq_of_le hX hind hid hc𝓖 hm𝓖 hK'.2]
            calc ∫⁻ ω, radSupMean (pairDiff 𝓖 P δ) (fun i : Fin K => X i ω) ∂μ
                = ∫⁻ ω, radSupMean (pairDiff 𝓕 P δ) (fun i : Fin K => X i ω) ∂μ := by
                  simp_rw [radSupMean_pairDiff_eq_of_net hFm hf2 hnet h𝓖F happrox δ]
              _ ≤ _ := hK₀ K (by omega)
        _ = (∑ K ∈ Finset.Icc n₀ n, bootWeight n K) * ENNReal.ofReal (ε * η / 16) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 8 * ENNReal.ofReal (ε * η / 16) :=
            mul_le_mul_left (sum_bootWeight_le (by omega) hn) _
        _ = ENNReal.ofReal (ε * η / 2) := by
            rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring
    calc c * C + ∫⁻ ω, R ω ∂μ ≤ ENNReal.ofReal (ε * η / 2) + ENNReal.ofReal (ε * η / 2) :=
          add_le_add han hRint
      _ = ENNReal.ofReal ε * ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hε.le]
          congr 1
          ring
  -- Markov's inequality
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) ((henvm.const_mul c).add hRm'.aemeasurable)
    (ENNReal.ofReal ε)
  have hsub : {ω | ENNReal.ofReal ε <
      bootSupMean (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω)} ⊆
      {ω | ENNReal.ofReal ε ≤ c * env ω + R ω} := fun ω hω =>
    (le_of_lt hω).trans (hbound ω)
  refine (measure_mono hsub).trans ?_
  have h0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 (hmarkov.trans hint)

end Oscillation

/-! ### The finite-dimensional marginals -/

section Marginal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- `tendsto_measure_dBL_map_coordVec` with the `L₂` envelope replaced by square-integrability
of the members (`hf2`); the envelope `hG` is only pointwise. -/
theorem tendsto_measure_dBL_map_coordVec_of_memLp (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ}
    (φ : Fin m → 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map
      (coordVec φ)) (ν.map (coordVec φ))}) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝒳 → EuclideanSpace ℝ (Fin m),
      ψ = fun z => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) z := ⟨_, rfl⟩
  have hψm : Measurable ψ := by
    rw [hψ]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => hFm _ (φ j).2)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → EuclideanSpace ℝ (Fin m), Y = fun i ω => ψ (X i ω) :=
    ⟨_, rfl⟩
  have hYm : ∀ i, Measurable (Y i) := fun i => hY ▸ hψm.comp (hX i)
  have hYind : iIndepFun Y μ := hY ▸ hind.comp (fun _ => ψ) fun _ => hψm
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => hY ▸ (hid i).comp hψm
  have hY2 : MemLp (Y 0) 2 μ := by
    refine MemLp.of_eval_piLp fun j => ?_
    have := (memLp_map_measure_iff (hFm _ (φ j).2).aestronglyMeasurable
      (hX 0).aemeasurable).1 (hf2 _ (φ j).2)
    simpa [hY, hψ, Function.comp_def] using this
  have hcov : covMatrix μ (Y 0) = empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ) := by
    ext j l
    simp [covMatrix, empiricalCovMatrix, hY, hψ, Function.comp_def]
  obtain ⟨N, hN⟩ : ∃ N,
      N = multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (covMatrix μ (Y 0)) := ⟨_, rfl⟩
  have hNp : IsProbabilityMeasure N := by rw [hN]; infer_instance
  have hset : ∀ n, {ω | ε < dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map
      (coordVec φ)) (ν.map (coordVec φ))} =
      {ω | ε < dBL (bootMeanLaw (fun i => Y i ω) n) N} := by
    intro n
    ext ω
    simp only [Set.mem_ofPred_eq, hνm, ← hcov, hN]
    rw [map_coordVec_bootLawLInf hG φ (fun i => X i ω) n, hY, hψ]
  simp_rw [hset]
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootMeanLaw (fun i => Y i ω) n) N)
      atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_bootMeanLaw Y hYind hYid hY2] with ω hω
    have h := tendsto_dBL_of_tendsto hω
    rw [hN]
    exact h
  have hmeas : ∀ n, Measurable fun ω => dBL (bootMeanLaw (fun i => Y i ω) n) N := by
    intro n
    have : Nonempty (Fin n → Fin n) := ⟨id⟩
    have hv : Measurable fun ω (I : Fin n → Fin n) => bootMean (fun i => Y i ω) n I := by
      refine measurable_pi_iff.2 fun I => ?_
      simp only [bootMean, sampleMean]
      exact (Finset.measurable_sum _ fun j _ => (hYm _).sub
        ((Finset.measurable_sum _ fun i _ => hYm i).const_smul ((n : ℝ)⁻¹))).const_smul
          ((√(n : ℝ))⁻¹)
    exact (lipschitzWith_dBL_unifLaw (W := Fin n → Fin n) N).continuous.measurable.comp hv
  have hTIM := tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable) hae
  have h := hTIM (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [edist_dist, Real.dist_eq, sub_zero]
  exact ENNReal.ofReal_le_ofReal (hω.le.trans (le_abs_self _))

end Marginal

/-! ### The bootstrap in probability under an integrable envelope -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- **The bootstrap of the empirical process in probability under an integrable envelope**
(van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494: the first clause of
(iii), `sup_{h∈BL₁} |E_M h(Ĝₙ) − E h(G)| → 0` in outer probability; §3.7.1, pp. 492–493).
This is `tendsto_measure_dBL_bootLawLInf` with the envelope condition `G ∈ L₂(P)` weakened to
`G ∈ L₁(P)`, at the price of the hypothesis `hf2` that each member of `𝓕` is in `L₂(P)` (which
the `L₂` envelope implied, and which is part of the Donsker property). The remaining
hypotheses are those of `tendsto_measure_dBL_bootLawLInf`: pointwise measurability
(Example 2.3.4, p. 174), finite `L₂(P)`-nets `hnet`, the Rademacher asymptotic equicontinuity in
mean `hrad`, and a limit `ν` with the Gaussian marginals `hνm` and uniformly
`L₂(P)`-continuous paths `hνc`. The book's envelope need only be finite; the second clause of
(iii) is `prodCondWeakConvOuterProb_bootProcLInf_of_integrable`
(`Bootstrap/DonskerOnly.lean`), and the proof follows Theorem 3.7.3 (pp. 497–498) with `kₙ = n`. -/
theorem tendsto_measure_dBL_bootLawLInf_of_integrable (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
      atTop (𝓝 0) := by
  intro ε hε
  have hε₃ : 0 < ε / 3 := by positivity
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  -- the oscillation term
  obtain ⟨δ, hδ, hev1⟩ := exists_eventually_measure_bootSupMean_le_of_integrable hX hind hid hpm
    hGi hG hf2 hnet hrad hε₃ (half_pos hr)
  -- the approximation error of the limit along nets of radius below `δ`
  have hνc' : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t < δ →
      |z s - z t| ≤ ε := by
    filter_upwards [hνc] with z hz ε' hε'
    obtain ⟨δ', hδ', hzδ⟩ := hz ε' hε'
    refine ⟨δ', hδ', fun s t hst => hzδ s t ?_⟩
    rw [← ENNReal.ofReal_toReal ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ').2 hst
  have hr0' : ∀ N : ℕ, 0 < min δ (1 / ((N : ℝ) + 1)) := fun N => lt_min hδ (by positivity)
  choose k φ jf hjf using fun N : ℕ => exists_fin_net hnet (hr0' N)
  have hrad0 : Tendsto (fun N : ℕ => min δ (1 / ((N : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun N => (hr0' N).le) (fun N => min_le_right _ _)
  obtain ⟨N, hN⟩ := ((tendsto_integral_min_norm_sub_proj ν hνc' φ jf hrad0 hjf).eventually
    (gt_mem_nhds hε₃)).exists
  have hjfN : ∀ t, l2Dist (μ.map (X 0)) 𝓕 t (φ N (jf N t)) < δ := fun t =>
    (hjf N t).trans_le (min_le_left _ _)
  -- the marginal term
  have hev2 := (tendsto_measure_dBL_map_coordVec_of_memLp hX hind hid hpm.1 hf2 hG (φ N)
    (hνm _ _) hε₃).eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hr)))
  filter_upwards [hev1, hev2] with n h1 h2
  have hsub : {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν} ⊆
      {ω | ENNReal.ofReal (ε / 3) <
        bootSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin n => X i ω)} ∪
      {ω | ε / 3 < dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map (coordVec (φ N)))
        (ν.map (coordVec (φ N)))} := by
    intro ω hω
    have hω' : ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν := hω
    have hd := dBL_le_osc_add_marginal (bootLawLInf hG (fun i : Fin n => X i ω)) ν (φ N) (jf N)
      hjfN
    have hosc := lintegral_osc_bootLawLInf_le hG hf2 δ (fun i : Fin n => X i ω)
    by_cases hA : ε / 3 < (∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist (μ.map (X 0)) 𝓕) δ z))
        ∂(bootLawLInf hG (fun i : Fin n => X i ω))).toReal
    · left
      refine lt_of_lt_of_le ?_ hosc
      have hne : (∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist (μ.map (X 0)) 𝓕) δ z))
          ∂(bootLawLInf hG (fun i : Fin n => X i ω))) ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.toReal_top] at hA
        linarith
      exact (ENNReal.ofReal_lt_iff_lt_toReal hε₃.le hne).2 hA
    · right
      change ε / 3 < dBL ((bootLawLInf hG (fun i : Fin n => X i ω)).map (coordVec (φ N)))
        (ν.map (coordVec (φ N)))
      have hA' := not_lt.1 hA
      linarith
  calc μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν}
      ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]
    _ ≤ η := hrη.le

/-- **Donsker theorem and bootstrap in probability under an integrable envelope**:
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf` with `G ∈ L₂(P)` weakened to
`G ∈ L₁(P)` plus `hf2` (van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494,
first clause; the second clause is `prodCondWeakConvOuterProb_bootProcLInf_of_integrable`
(`Bootstrap/DonskerOnly.lean`)). The hypothesis `hrad` is kept; see
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_integrable` for its removal. -/
theorem exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_integrable
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
        atTop (𝓝 0) := by
  obtain ⟨ν, hνp, -, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1 hGi hG hf2
    hnet haec
  have : IsProbabilityMeasure ν := hνp
  exact ⟨ν, hνp, hw, tendsto_measure_dBL_bootLawLInf_of_integrable hX hind hid hpm hGi hG hf2
    hnet hrad (fun k φ => map_coordVec_eq (hmarg k φ))
    (ae_uniformContinuous_empProcLInf_limit hGi hG hf2 haec hw)⟩

/-! ### Donsker classes -/

/-- **The hypothesis `hrad` from a mean bound for the countable subclasses**: if every countable
subclass `𝓖 ⊆ 𝓕` of measurable functions satisfies Lemma 2.3.11 (iii) in the library's form
(`hmean`: for every `ε > 0` there is `δ > 0` with `E ‖𝔾ₙ‖_{𝓖_δ} ≤ ε` for all large `n`), then
`hrad` holds for `𝓕`. Desymmetrization is Lemma 2.3.6 (p. 175); the reduction to the countable
subclass is `radSupMean_pairDiff_eq_of_net`, which needs no `L₂` envelope. This is the proof of
`exists_lintegral_radSupMean_pairDiff_le_of_donsker` with the mean bound abstracted. The
constants (`ε/4`, `δ ≤ ε/2`) are the library's own. -/
theorem exists_lintegral_radSupMean_pairDiff_le_of_mean (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hmean : ∀ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ 𝓕 → 𝓖.Countable → (∀ f ∈ 𝓖, Measurable f) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        ∫⁻ ω, empProcSup (μ.map (X 0)) (pairDiff 𝓖 (μ.map (X 0)) δ)
          (fun i : Fin n => X i ω) ∂μ ≤ ENNReal.ofReal ε) :
    ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε := by
  intro ε hε
  set P := μ.map (X 0)
  have : IsProbabilityMeasure P := inferInstance
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ f ∈ 𝓖, Measurable f := fun f hf => h𝓕m f (h𝓖𝓕 hf)
  have h𝓖2 : ∀ f ∈ 𝓖, MemLp f 2 P := fun f hf => hf2 f (h𝓖𝓕 hf)
  obtain ⟨δ₀, hδ₀, hev⟩ := hmean 𝓖 h𝓖𝓕 h𝓖c h𝓖m (ε / 4) (by positivity)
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
    radSupMean_pairDiff_eq_of_net h𝓕m hf2 hnet h𝓖𝓕 happrox δ y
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

/-- **The hypothesis `hrad` for Donsker classes under an integrable envelope, via the Gaussian
moment**: `exists_lintegral_radSupMean_pairDiff_le_of_donsker` with `G ∈ L₂(P)` weakened to
`G ∈ L₁(P)` plus `hf2` and `hnet`, at the price of the weak convergence `hw` of `𝔾ₙ` to a law
`ν` with `E_ν ‖z‖² < ∞` (`hν2`, the book's Proposition A.2.3, p. 605, for the tight Gaussian
limit; for a tight limit it is `lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf`). The mean
bound is Lemma 2.3.11 under an integrable envelope
(`exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakConv`, via Lemma 2.3.9, p. 177). -/
theorem exists_lintegral_radSupMean_pairDiff_le_of_weakConv (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν)
    (hν2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε :=
  exists_lintegral_radSupMean_pairDiff_le_of_mean hX hind hid hpm hf2 hnet
    fun _ h𝓖𝓕 h𝓖c h𝓖m _ hε =>
      exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakConv hX hind hid h𝓖𝓕 h𝓖c h𝓖m
        hGi hG hw hν2 haec hε

/-- **Lemma 2.3.11, (ii) ⇒ (iii), from the weak second moment of `‖f − Pf‖_𝓕`** (van der
Vaart and Wellner (2023), p. 178), for a countable subclass `𝓖 ⊆ 𝓕` of measurable functions
under an integrable envelope: if `t² P*(‖f(X₀) − Pf‖_𝓕 > t) → 0` (`hwm`; the measure of a set
that need not be measurable is its outer measure) — the conclusion of Lemma 2.3.9 (p. 177,
second assertion) for a Donsker class — and `haec` holds, then for every `ε > 0` there is
`δ > 0` with `E ‖𝔾ₙ‖_{𝓖_δ} ≤ ε` for all large `n`. This is
`exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakConv` with Lemma 2.3.9 (and the
Gaussian moment it uses) replaced by its conclusion; the proof is otherwise the same
(Hoffmann-Jørgensen's inequality and Problem 2.3.3). -/
theorem exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakMoment
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0))
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup (μ.map (X 0)) (pairDiff 𝓖 (μ.map (X 0)) δ) (fun i : Fin n => X i ω) ∂μ ≤
        ENNReal.ofReal ε := by
  have : Countable 𝓖 := h𝓖c.to_subtype
  set P := μ.map (X 0)
  have hN := isSupNormLike_supNorm (T := 𝓖)
  have hi𝓖 : ∀ f ∈ 𝓖, Integrable f P := fun f hf =>
    hGi.mono' (h𝓖m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f (h𝓖𝓕 hf) z)
  set Z := centeredEval P 𝓖 X
  set φ : 𝒳 → 𝓖 → ℝ := fun z h => (h : 𝒳 → ℝ) z - ∫ y, (h : 𝒳 → ℝ) y ∂P
  have hφ : Measurable φ := measurable_pi_iff.2 fun h => (h𝓖m h h.2).sub_const _
  have hZw : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 *
      μ {ω | (t : ℝ≥0∞) < supNorm (Z 0 ω)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwm (fun _ => bot_le)
      fun t => mul_le_mul_right (measure_mono fun ω hω => ?_) _
    refine lt_of_lt_of_le (show (t : ℝ≥0∞) < supNorm (Z 0 ω) from hω) (iSup_le fun h => ?_)
    exact le_iSup₂_of_le (f := fun f _ => ‖f (X 0 ω) - ∫ y, f y ∂P‖ₑ) (h : 𝒳 → ℝ)
      (h𝓖𝓕 h.2) le_rfl
  have hWw := tendsto_sq_mul_measure_lt_two_mul hZw
  have hWm : ∀ k, Measurable fun ω => 2 * supNorm (Z k ω) := fun k =>
    measurable_const.mul (hN.measurable.comp (hφ.comp (hX k)))
  refine exists_eventually_lintegral_empProcSup_le_of_weak hX hind (fun i => (hid i).map_eq)
    (𝓗 := fun δ => pairDiff 𝓖 P δ) (fun δ => countable_pairDiff h𝓖c δ) ?_ ?_
    (W := fun k ω => 2 * supNorm (Z k ω)) hWm
    (fun k => ((hid k).comp hφ).comp (measurable_const.mul hN.measurable)) hWw ?_ ?_ hε
  · rintro δ _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  · rintro δ _ ⟨f, hf, g, hg, -, rfl⟩
    exact (hi𝓖 f hf).sub (hi𝓖 g hg)
  · intro δ k ω
    refine iSup_le fun ⟨h, f, hf, g, hg, _, he⟩ => ?_
    subst he
    have hle : ∀ u (hu : u ∈ 𝓖), ‖u (X k ω) - ∫ y, u y ∂P‖ₑ ≤ supNorm (Z k ω) := fun u hu =>
      le_iSup (fun h : 𝓖 => ‖Z k ω h‖ₑ) ⟨u, hu⟩
    show ‖(f - g) (X k ω) - ∫ y, (f - g) y ∂P‖ₑ ≤ 2 * supNorm (Z k ω)
    have heq : (f - g) (X k ω) - ∫ y, (f - g) y ∂P =
        (f (X k ω) - ∫ y, f y ∂P) - (g (X k ω) - ∫ y, g y ∂P) := by
      simp only [Pi.sub_apply]
      rw [integral_sub (hi𝓖 f hf) (hi𝓖 g hg)]
      ring
    rw [heq, two_mul]
    exact eNorm_sub_le.trans (add_le_add (hle f hf) (hle g hg))
  · intro x hx η hη
    obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
    obtain ⟨h, ⟨f, hf, g, hg, hfg, rfl⟩, hlt⟩ := lt_biSup_iff.1 (show ENNReal.ofReal x <
      empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) from hω)
    exact ⟨f, h𝓖𝓕 hf, g, h𝓖𝓕 hg, hfg, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).1 hlt⟩

/-- **The hypothesis `hrad` for Donsker classes from the weak second moment of `‖f − Pf‖_𝓕`**
(`hwm`, the conclusion of Lemma 2.3.9, p. 177), under an integrable envelope: no Gaussian
moment and no weak convergence are assumed. -/
theorem exists_lintegral_radSupMean_pairDiff_le_of_weakMoment (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0))
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε :=
  exists_lintegral_radSupMean_pairDiff_le_of_mean hX hind hid hpm hf2 hnet
    fun _ h𝓖𝓕 h𝓖c h𝓖m _ hε =>
      exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakMoment hX hind hid h𝓖𝓕 h𝓖c
        h𝓖m hGi hG hwm haec hε

/-- **Donsker theorem and bootstrap in probability for Donsker classes under an integrable
envelope** (van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, first clause;
the second clause of (iii), asymptotic measurability of `Ĝₙ` jointly in the data and the
weights, is `prodCondWeakConvOuterProb_bootProcLInf_of_integrable`
(`Bootstrap/DonskerOnly.lean`)): for i.i.d. `X₀, X₁, …` with law `P` and a nonempty pointwise
measurable class `𝓕` (Example 2.3.4, p. 174) with an integrable envelope `G`, square-integrable
members (`hf2`), finite `L₂(P)`-nets (`hnet`) and asymptotically `L₂(P)`-equicontinuous
empirical process (`haec`) — the library's form of the Donsker property (i), as in
`exists_weakConv_empProcLInf` — the empirical process converges weakly in `ℓ^∞(𝓕)` to a Borel
probability measure `ν`, and the conditional law of the Efron bootstrap process given the data
converges to `ν` in the bounded Lipschitz distance in outer probability.

Compared with `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker`, the envelope
condition `G ∈ L₂(P)` is weakened to `G ∈ L₁(P)` (with `hf2`). The hypothesis `hA23` states
`E_ν ‖z‖² < ∞` for every weak limit `ν` of `𝔾ₙ`: for the tight Gaussian limit this is the
book's Proposition A.2.3 (p. 605), and `hA23` follows from the other hypotheses by
`lintegral_enorm_sq_ne_top_of_donsker` (`EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`);
it is used, as in the book, only through Lemma 2.3.9 (p. 177) in Lemma 2.3.11 (p. 178). See
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_weakMoment` for the version
with the conclusion of Lemma 2.3.9 assumed instead. The book's envelope need only be finite;
the integrable envelope is the library's framework (`empProcLInf`). -/
theorem exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_integrable
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hA23 : ∀ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν →
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)) atTop ν → ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
        atTop (𝓝 0) := by
  obtain ⟨ν, hνp, -, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1 hGi hG hf2
    hnet haec
  have : IsProbabilityMeasure ν := hνp
  exact ⟨ν, hνp, hw, tendsto_measure_dBL_bootLawLInf_of_integrable hX hind hid hpm hGi hG hf2
    hnet (exists_lintegral_radSupMean_pairDiff_le_of_weakConv hX hind hid hpm hGi hG hf2 hnet hw
      (hA23 ν hνp hw) haec) (fun k φ => map_coordVec_eq (hmarg k φ))
    (ae_uniformContinuous_empProcLInf_limit hGi hG hf2 haec hw)⟩

/-- **Donsker theorem and bootstrap in probability for Donsker classes under an integrable
envelope and the weak second moment of `‖f − Pf‖_𝓕`** (van der Vaart and Wellner (2023),
Theorem 3.7.1, (i) ⇒ (iii), p. 494, first clause; the second clause is
`prodCondWeakConvOuterProb_bootProcLInf_of_integrable` (`Bootstrap/DonskerOnly.lean`)):
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_integrable` with `hA23` replaced
by `hwm : t² P*(‖f(X₀) − Pf‖_𝓕 > t) → 0`, which is what the book derives from the Donsker
property in Lemma 2.3.9 (p. 177, second assertion) and is all that Lemma 2.3.11 uses. It holds,
for instance, when `t² P(G > t) → 0` (the condition of Corollary 2.3.13, p. 179, on the
envelope), since `|f − Pf| ≤ G + P G`: see `tendsto_sq_mul_measure_lt_iSup_centered_of_envelope`
and `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_envelope` in
`EmpiricalProcess.Symmetrization.DonskerMoments`. -/
theorem exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_weakMoment
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
        atTop (𝓝 0) :=
  exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_integrable hX hind hid hpm hGi hG hf2
    hnet haec (exists_lintegral_radSupMean_pairDiff_le_of_weakMoment hX hind hid hpm hGi hG hf2
      hnet hwm haec)

end Main

end EmpiricalProcess
