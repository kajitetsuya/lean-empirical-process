/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzEmpiricalNorm
import EmpiricalProcess.Donsker.LipschitzPointwise
import EmpiricalProcess.Bootstrap.FiniteEnvelope
import EmpiricalProcess.Symmetrization.MultiplierEnvelopeExample

/-!
# Theorem 2.10.8 for Donsker classes without square-integrable envelopes

van der Vaart and Wellner (2023), §2.10.3, Theorem 2.10.8 (p. 284) and its proof
(pp. 287–289): if `𝓖₁, …, 𝓖ₖ` are Donsker classes with `‖P‖_{𝓖ₗ} < ∞` and `φ : ℝᵏ → ℝ`
satisfies (2.10.7), then `φ∘(𝓖₁, …, 𝓖ₖ)` is Donsker provided `φ∘f₀ ∈ L₂(P)` for one `f₀`.

The forms `isDonsker_compClass_of_gaussian` (`EmpiricalProcess.Donsker.LipschitzTheorem`),
`isDonsker_compClass_of_isDonskerL2` (`EmpiricalProcess.Donsker.LipschitzHypotheses`) and
`isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable`
(`EmpiricalProcess.Donsker.LipschitzPointwise`) assume, through the hypothesis `IsSqDevGCMean`
(`E sup_{f,g} |ℙₙ(f − g)² − P(f − g)²| → 0`), square-integrable envelopes. The results here do
not assume that hypothesis. In the Gaussianization bound
at a fixed sample (`exists_lintegral_wSup_compCloseDiffs_le`) only the empirical `L₂` diameters
`sup_{e_P(f, g) < 3δ} ‖fₗ − gₗ‖ₙ` enter, and they are at most `3δ + sup_{𝓖ₗ − 𝓖ₗ} |‖h‖ₙ −
‖h‖_{P,2}|`, whose mean tends to zero for every class with an asymptotically equicontinuous
Gaussian multiplier process and finite `L₂(P)` nets
(`tendsto_lintegral_empNormDev_diff`, `EmpiricalProcess.Donsker.LipschitzEmpiricalNorm`). The
square of the deviation, which forces `P F² < ∞` in mean, is never taken.

## Main results

* `exists_lintegral_wSup_compCloseDiffs_le_normDev`: the bound at a fixed sample with the
  deviations of the empirical norms.
* `isCompEquicontinuous_of_gaussMult`, `isDonsker_compClass_of_gaussMult`: **Theorem 2.10.8**
  for countable classes under two per-class hypotheses, `IsGaussMultEquicontinuous` and
  `HasSmallL2Entropy` (`IsSqDevGCMean` is not assumed).
* `isDonsker_compClass_of_isDonskerL2_of_integrable`: **Theorem 2.10.8** for countable
  `IsDonskerL2` classes with integrable envelopes.
* `isDonsker_compClass_of_isDonsker_of_countable`: **Theorem 2.10.8 in the book's generality
  for countable classes**: each `𝓖ₗ` countable, `P`-Donsker (`IsDonsker`) with measurable
  members and `‖P‖_{𝓖ₗ} < ∞`; no envelope is assumed.
* `isDonsker_compClass_of_isDonskerL2_of_dense_of_integrable`,
  `isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable_of_integrable` and
  `isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable_of_bdd`: the same without
  countability, for classes with a countable `𝓕̄₂`-dense subclass and for pointwise measurable
  classes (Example 2.3.4); the last one has the book's hypotheses up to measurability.
* `IsPointwiseMeasurable.exists_subset_lpPointwiseClosure_of_net`: a pointwise measurable class
  of `L₂(P)` functions with finite `L₂(P)`-nets lies in the closure `𝓕̄₂` of a countable
  subclass (Vitali's theorem; no envelope).
* Non-vacuity beyond square-integrable envelopes: `isDonsker_max_spikeClass` (`φ = max` on two
  copies of the spike class of `EmpiricalProcess.Symmetrization.MultiplierEnvelopeExample`,
  a countably infinite Donsker class none of whose envelopes is in `L₂(P)`), with
  `not_memLp_two_of_compClass_max_spikeClass_envelope`: no envelope of `max(𝓖, 𝓖)` is in
  `L₂(P)`, so none of the square-integrable-envelope forms applies.

## Deviations from the book (the library's own)

* **Route.** As in `EmpiricalProcess.Donsker.LipschitzTheorem`: everything is in mean
  (symmetrization, Lemma 2.9.1 with Gaussian multipliers, (2.10.20) and Slepian at a fixed
  sample, Markov's inequality); the partition criterion Theorem 1.5.6 and the transfer by
  Theorem 2.9.2 are not used. The book's step "`(𝓕ₗ − 𝓕ₗ)²` are Glivenko–Cantelli in
  probability, by Lemma 2.10.16" is replaced by the convergence in mean of the empirical norms
  (not their squares) over `𝓖ₗ − 𝓖ₗ`.
* **Measurability.** The classes are countable, or contain a countable subclass dense for
  simultaneous pointwise and `L₂(P)` convergence (in particular pointwise measurable classes),
  with measurable members; the book's separable versions with sample-dependent null sets and the
  removal of separability by Theorem 2.3.15 are not formalized.
* **Constants.** (2.10.7) holds with a constant `K` (the book: `K = 1`).
* The book's hypothesis `‖P‖_{𝓖ₗ} < ∞` enters through an integrable envelope, which a
  pointwise measurable Donsker class with bounded means has (`IsDonsker.exists_integrable_envelope`,
  through Lemma 2.3.9 and Corollary 2.3.13); the integrable envelope is used for the
  Rademacher bound of Lemma 2.3.11 and for the envelope of `φ∘𝓖`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open LipschitzTheorem LipschitzGaussianization GaussianComparison
open scoped ENNReal NNReal

/-! ### The bound at a fixed sample with the deviations of the empirical norms -/

section SampleBound

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]

/-- `‖f − g‖ₙ ≤ ‖f − g‖_{P,2} + sup_{𝓖 − 𝓖} |‖h‖ₙ − ‖h‖_{P,2}|` for `f, g ∈ 𝓖`. -/
theorem edist_evalVec_le_add_empNormDev {P : Measure 𝒳} {𝓖 : Set (𝒳 → ℝ)} {f g : 𝒳 → ℝ}
    (hf : f ∈ 𝓖) (hg : g ∈ 𝓖) {n : ℕ} (y : Fin n → 𝒳) :
    edist (evalVec y f) (evalVec y g) ≤
      eLpNorm (f - g) 2 P + empNormDev P (image2 (fun f g => f - g) 𝓖 𝓖) y := by
  rw [eDist_eq_eNorm_sub, ← evalVec_sub]
  refine le_add_tsub.trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (le_iSup₂_of_le (f := fun h (_ : h ∈ image2 (fun f g => f - g) 𝓖 𝓖) =>
    normGap P h y) (f - g) (mem_image2_of_mem hf hg) le_rfl)
  exact le_self_add

/-- **The Gaussianization bound at a fixed sample, with the deviations of the empirical norms**
(proof of Theorem 2.10.8, vdV&W (2023), p. 288): the bound of
`exists_lintegral_wSup_compCloseDiffs_le` with `σ` replaced by
`√n (√K ∑ₗ (3δ + Dₗ) + δ)`, `Dₗ = sup_{h ∈ 𝓖ₗ − 𝓖ₗ} |‖h‖ₙ − ‖h‖_{P,2}|` (`empNormDev`), which
bounds `sup_{e_P(f, g) < 3δ} (K ∑ₗ ∑ᵢ (fₗ − gₗ)²(yᵢ))^{1/2}` since
`‖fₗ − gₗ‖ₙ ≤ ‖fₗ − gₗ‖_{P,2} + Dₗ`. Compared with `exists_lintegral_wSup_compCloseDiffs_le_sqDev`
no square root of a squared deviation is taken, and the members need not be in `L₂(P)`.
Here `K > 0` (replace `K` by `K + 1` otherwise). -/
theorem exists_lintegral_wSup_compCloseDiffs_le_normDev :
    ∃ C : ℝ≥0, ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι] (P : Measure 𝒳)
      (φ : (ι → ℝ) → ℝ) (𝓖 : ι → Set (𝒳 → ℝ)) (K : ℝ), 0 < K →
      IsLipschitzComp K φ 𝓖 → (∀ l, (𝓖 l).Countable) →
      ∀ (δ : ℝ) (N : ι → Finset (𝒳 → ℝ)), 0 < δ →
      (∀ l, (N l : Set (𝒳 → ℝ)) ⊆ 𝓖 l) →
      (∀ l, ∀ f ∈ 𝓖 l, ∃ g ∈ N l, eLpNorm (f - g) 2 P < ENNReal.ofReal δ) →
      ∀ {n : ℕ} (y : Fin n → 𝒳), 0 < n →
      ∫⁻ ξ, wSup (compCloseDiffs P φ 𝓖 δ) ξ y ∂gaussPi (Fin n) ≤
        C * (ENNReal.ofReal √K * ∑ l, ∫⁻ ξ, wSup (closeDiffs P (𝓖 l) δ) ξ y ∂gaussPi (Fin n) +
          (1 + ENNReal.ofReal √(Real.log ((∏ l, (N l).card : ℕ) : ℝ))) *
            (ENNReal.ofReal √n * (ENNReal.ofReal √K * ∑ l, (ENNReal.ofReal (3 * δ) +
              empNormDev P (image2 (fun f g => f - g) (𝓖 l) (𝓖 l)) y) +
              ENNReal.ofReal δ))) := by
  obtain ⟨C₀, hC₀⟩ := exists_lintegral_wSup_compCloseDiffs_le
  refine ⟨C₀ + 1, fun {𝒳} _ {ι} _ P φ 𝓖 K hK hφ h𝓖c δ N hδ hN hNnet n y hn => ?_⟩
  set τ : ι → ℝ≥0∞ := fun l =>
    ENNReal.ofReal (3 * δ) + empNormDev P (image2 (fun f g => f - g) (𝓖 l) (𝓖 l)) y
  have hC0 : ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have hsK : ENNReal.ofReal √K ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact Real.sqrt_pos.2 hK
  have hsn : ENNReal.ofReal √n ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  by_cases hfin : ∀ l, τ l ≠ ⊤
  swap
  · simp only [not_forall, not_not] at hfin
    obtain ⟨l, hl⟩ := hfin
    have hsum : ∑ l, τ l = ⊤ := ENNReal.sum_eq_top.2 ⟨l, Finset.mem_univ l, hl⟩
    have : ENNReal.ofReal √K * ∑ l, τ l + ENNReal.ofReal δ = ⊤ := by
      rw [hsum, ENNReal.mul_top hsK, top_add]
    refine le_of_le_of_eq le_top ?_
    rw [this, ENNReal.mul_top hsn, ENNReal.mul_top (by simp), add_top, ENNReal.mul_top hC0]
  set t : ι → ℝ := fun l => (τ l).toReal
  have ht0 : ∀ l, 0 ≤ t l := fun l => ENNReal.toReal_nonneg
  have hτt : ∀ l, τ l = ENNReal.ofReal (t l) := fun l => (ENNReal.ofReal_toReal (hfin l)).symm
  set σ : ℝ := √n * (√K * ∑ l, t l + δ)
  have hσ : 0 < σ := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
    (by have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => ht0 l; positivity)
  have hσy : ∀ f ∈ Set.pi univ 𝓖, ∀ g ∈ Set.pi univ 𝓖,
      (∀ l, eLpNorm (f l - g l) 2 P < ENNReal.ofReal (3 * δ)) →
      K * ∑ l, ∑ i, (f l (y i) - g l (y i)) ^ 2 ≤ σ ^ 2 := by
    intro f hf g hg hfg
    have hl : ∀ l, ∑ i, (f l (y i) - g l (y i)) ^ 2 ≤ n * t l ^ 2 := by
      intro l
      refine sum_sq_le_of_edist_evalVec y _ _ (ht0 l) ?_
      rw [← hτt l]
      exact (edist_evalVec_le_add_empNormDev (hf l (mem_univ l)) (hg l (mem_univ l)) y).trans
        (add_le_add (hfg l).le le_rfl)
    have hS : ∑ l, t l ^ 2 ≤ (∑ l, t l) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun l _ => ht0 l
    have hT0 : 0 ≤ ∑ l, t l := Finset.sum_nonneg fun l _ => ht0 l
    calc K * ∑ l, ∑ i, (f l (y i) - g l (y i)) ^ 2 ≤ K * ∑ l, ((n : ℝ) * t l ^ 2) := by
          gcongr with l; exact hl l
      _ = n * (K * ∑ l, t l ^ 2) := by rw [← Finset.mul_sum]; ring
      _ ≤ n * (K * (∑ l, t l) ^ 2) := by gcongr
      _ ≤ n * (√K * ∑ l, t l + δ) ^ 2 := by
          gcongr
          have e : (√K * ∑ l, t l) ^ 2 = K * (∑ l, t l) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hK.le]
          nlinarith [mul_nonneg (Real.sqrt_nonneg K) hT0, e]
      _ = σ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hσe : ENNReal.ofReal σ = ENNReal.ofReal √n *
      (ENNReal.ofReal √K * ∑ l, τ l + ENNReal.ofReal δ) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_add (by positivity) hδ.le,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_sum_of_nonneg fun l _ => ht0 l]
    simp only [hτt]
  refine (hC₀ P φ 𝓖 K hK.le hφ h𝓖c δ N hδ hN hNnet y σ hσ hσy).trans ?_
  rw [hσe]
  gcongr
  exact le_self_add

end SampleBound

/-! ### Theorem 2.10.8 under two per-class hypotheses -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]
variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284), the asymptotic equicontinuity of `f ↦ 𝔾ₙ(φ∘f)`**,
for countable classes without envelope moments (proof pp. 287–289). Let `𝓖₁, …, 𝓖ₖ` be
countable classes of measurable square-integrable functions, `φ` measurable with (2.10.7) for a
constant `K`, and `φ∘f₀ ∈ L₂(P)` for one `f₀ ∈ 𝓖₁ × ⋯ × 𝓖ₖ`. Suppose that each `𝓖ₗ`
* has an asymptotically equicontinuous Gaussian multiplier process in mean
  (`IsGaussMultEquicontinuous`; the book: Theorem 2.9.2 and Problem 2.1.2), and
* has small `L₂(P)` entropy (`HasSmallL2Entropy`; the book: Lemma 2.10.17).
Then `f ↦ 𝔾ₙ(φ∘f)` is asymptotically equicontinuous for the product `L₂(P)` metric.

Compared with `isCompEquicontinuous_of_gaussian`, the hypothesis `IsSqDevGCMean` (which forces
square-integrable envelopes) is dropped: the empirical `L₂` diameters in the bound at a fixed
sample are controlled by `exists_lintegral_wSup_compCloseDiffs_le_normDev` and
`tendsto_lintegral_empNormDev_diff`, which use only the two hypotheses above. -/
theorem isCompEquicontinuous_of_gaussMult {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)}
    (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) (h2 : ∀ l, ∀ f ∈ 𝓖 l, MemLp f 2 P)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P)
    (hA : ∀ l, IsGaussMultEquicontinuous P (𝓖 l)) (hC : ∀ l, HasSmallL2Entropy P (𝓖 l)) :
    IsCompEquicontinuous P φ 𝓖 := by
  intro x hx η hη
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n => hηt ▸ le_top⟩
  -- a positive Lipschitz constant
  set K' : ℝ := max K 0 + 1
  have hK' : 0 < K' := by positivity
  have hφ' : IsLipschitzComp K' φ 𝓖 := isLipschitzComp_mono hφ (by linarith [le_max_left K 0])
  obtain ⟨C, hC'⟩ := exists_lintegral_wSup_compCloseDiffs_le_normDev
  set Q : ℝ≥0∞ := (ENNReal.ofReal x)⁻¹ * (2 * gaussAbsMean⁻¹ * C)
  have hQ : Q ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx).ne')
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.inv_ne_top.2 gaussAbsMean_ne_zero)) ENNReal.coe_ne_top)
  set k : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  set sK : ℝ≥0∞ := ENNReal.ofReal √K'
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  have hofReal0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  -- the choice of `ε₁` (multiplier term) and `ε₂` (entropy term)
  have h1 : Tendsto (fun ε : ℝ => Q * (sK * (k * ENNReal.ofReal ε))) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := Q) (ENNReal.Tendsto.const_mul (a := sK)
      (ENNReal.Tendsto.const_mul (a := k) hofReal0 (Or.inr (ENNReal.natCast_ne_top _)))
      (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hQ)
    simpa using this
  obtain ⟨ε₁, hε₁η, hε₁⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h1) (η / 3) hη3).and self_mem_nhdsWithin).exists
  have hε₁0 : 0 < ε₁ := hε₁
  have h2' : Tendsto (fun ε : ℝ => Q * ((4 * k * sK + 1) * (2 * ENNReal.ofReal ε))) (𝓝[>] 0)
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := Q) (ENNReal.Tendsto.const_mul
      (a := 4 * k * sK + 1) (ENNReal.Tendsto.const_mul (a := 2) hofReal0
        (Or.inr ENNReal.ofNat_ne_top))
      (Or.inr (by finiteness))) (Or.inr hQ)
    simpa using this
  obtain ⟨ε₂, hε₂η, hε₂⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h2') (η / 3) hη3).and self_mem_nhdsWithin).exists
  have hε₂0 : 0 < ε₂ := hε₂
  -- the choice of `δ` and of the nets
  choose δA hδA hevA using fun l => hA l ε₁ hε₁0
  have hk1 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  choose δC hδC hnetC using fun l => hC l (ε₂ / (Fintype.card ι + 1)) (div_pos hε₂0 hk1)
  obtain ⟨δ, hδ, hδε₂, hδd⟩ := exists_pos_le_forall_lt (fun l => min (δA l) (δC l))
    (fun l => lt_min (hδA l) (hδC l)) hε₂0
  choose N hN hNnet hNent using fun l => hnetC l δ hδ ((hδd l).trans_le (min_le_right _ _))
  refine ⟨δ, hδ, ?_⟩
  -- notation for the bound
  set 𝓓 : ι → Set (𝒳 → ℝ) := fun l => image2 (fun f g => f - g) (𝓖 l) (𝓖 l)
  set L : ℝ≥0∞ := ENNReal.ofReal √(Real.log ((∏ l, (N l).card : ℕ) : ℝ))
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (3 * δ)
  set ED : ι → ℕ → ℝ≥0∞ := fun l n =>
    ∫⁻ y, empNormDev P (𝓓 l) y ∂(Measure.pi fun _ : Fin n => P)
  set EW : ι → ℕ → ℝ≥0∞ := fun l n =>
    ∫⁻ ξ, weightedMean P (closeDiffs P (𝓖 l) δ) ξ ∂gaussPi (Fin n)
  have hLt : L ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the deviations of the empirical norms tend to zero in mean
  have hED : ∀ l, Tendsto (ED l) atTop (𝓝 0) := fun l =>
    tendsto_lintegral_empNormDev_diff (h𝓖c l) (hm l) (h2 l) (fun _ hε => (hC l).exists_net hε)
      (hA l)
  -- the third term tends to zero
  have h3 : Tendsto (fun n => Q * ((1 + L) * (sK * ∑ l, ED l n))) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => ∑ l, ED l n) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset ι) fun l _ => hED l
      simpa using this
    have := ENNReal.Tendsto.const_mul (a := Q) (ENNReal.Tendsto.const_mul (a := 1 + L)
      (ENNReal.Tendsto.const_mul (a := sK) hs (Or.inr ENNReal.ofReal_ne_top))
      (Or.inr (by finiteness))) (Or.inr hQ)
    simpa using this
  filter_upwards [eventually_all.2 hevA, (ENNReal.tendsto_nhds_zero.1 h3) (η / 3) hη3,
    eventually_gt_atTop 0] with n hnA hn3 hn
  -- the classes and the sample space
  set Pn := Measure.pi fun _ : Fin n => P
  set 𝓗 := compCloseDiffs P φ 𝓖 δ
  have hφL2 : ∀ f ∈ Set.pi univ 𝓖, MemLp (fun x => φ fun l => f l x) 2 P := fun f hf =>
    hφ.memLp hφm hm h2 hf₀ h0 _ ⟨f, hf, rfl⟩
  have hφmeas : ∀ f ∈ Set.pi univ 𝓖, Measurable fun x => φ fun l => f l x := fun f hf =>
    hφm.comp (measurable_pi_iff.2 fun l => hm l _ (hf l (mem_univ l)))
  have h𝓗c : 𝓗.Countable := compCloseDiffs_countable P φ h𝓖c δ
  have h𝓗m : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hφmeas _ hp.1).sub (hφmeas _ hp.2.1)
  have h𝓗i : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((hφL2 _ hp.1).sub (hφL2 _ hp.2.1)).integrable one_le_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A : Set (Fin n → 𝒳) := {y | ENNReal.ofReal x < ENNReal.ofReal √n * empiricalSup P 𝓗 n y}
  -- Step 1: reduction to the product space
  have hstep1 : canonLaw P {ω | ∃ f ∈ Set.pi univ 𝓖, ∃ g ∈ Set.pi univ 𝓖,
      (∀ i, eLpNorm (f i - g i) 2 P < ENNReal.ofReal δ) ∧
      x < |empProc P (fun z => φ fun i => f i z) (fun i : Fin n => canonSample i ω) -
        empProc P (fun z => φ fun i => g i z) (fun i : Fin n => canonSample i ω)|} ≤ Pn A := by
    have hle := measure_sample_preimage_le (canonLaw P) canonSample measurable_canonSample
      (iIndepFun_canonSample P) (identDistrib_canonSample P) n A
    rw [map_canonSample P 0] at hle
    refine le_trans (measure_mono ?_) hle
    rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
    set y : Fin n → 𝒳 := fun i => canonSample i ω
    set h : 𝒳 → ℝ := (fun z => φ fun i => f i z) - fun z => φ fun i => g i z
    have hh : h ∈ 𝓗 := ⟨(f, g), ⟨hf, hg, hfg⟩, rfl⟩
    rw [← empProc_sub ((hφL2 f hf).integrable one_le_two)
      ((hφL2 g hg).integrable one_le_two)] at hlt
    show ENNReal.ofReal x < ENNReal.ofReal √n * empiricalSup P 𝓗 n y
    have heq : empProc P h y = √n * ((n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P)) := by
      rw [empProc, ← mul_assoc]
      congr 1
      rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hlt)).2 hlt) ?_
    rw [heq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul_of_nonneg_left (le_iSup₂_of_le h hh le_rfl) zero_le
  -- Step 2: Markov's inequality
  have hEm : Measurable (empiricalSup P 𝓗 n) := by
    refine Measurable.biSup _ h𝓗c fun h hh => ?_
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ((h𝓗m h hh).comp (measurable_pi_apply i)).sub measurable_const)).eNorm
  have hstep2 : Pn A ≤ (ENNReal.ofReal x)⁻¹ *
      (ENNReal.ofReal √n * ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn) := by
    calc Pn A ≤ Pn {y | ENNReal.ofReal x ≤ ENNReal.ofReal √n * empiricalSup P 𝓗 n y} :=
          measure_mono fun y (hy : ENNReal.ofReal x < ENNReal.ofReal √n * empiricalSup P 𝓗 n y) =>
            (le_of_lt hy : ENNReal.ofReal x ≤ _)
      _ ≤ (∫⁻ y, ENNReal.ofReal √n * empiricalSup P 𝓗 n y ∂Pn) / ENNReal.ofReal x :=
          meas_ge_le_lintegral_div (hEm.const_mul _).aemeasurable
            (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
      _ = _ := by
          rw [lintegral_const_mul _ hEm, div_eq_mul_inv, mul_comm]
  -- Step 3: the per-sample Gaussian bound, integrated
  have hWm : ∀ l, Measurable fun y : Fin n → 𝒳 =>
      ∫⁻ ξ, wSup (closeDiffs P (𝓖 l) δ) ξ y ∂gaussPi (Fin n) := by
    intro l
    have hc := closeDiffs_countable P (h𝓖c l) δ
    have hcm : ∀ h ∈ closeDiffs P (𝓖 l) δ, Measurable h := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hm l _ hp.1).sub (hm l _ hp.2.1)
    exact (measurable_wSup (Ω := (Fin n → 𝒳) × (Fin n → ℝ)) hc hcm
      (fun i => (measurable_pi_apply i).comp measurable_snd)
      (fun i => (measurable_pi_apply i).comp measurable_fst)).lintegral_prod_right'
  have hEW : ∀ l, ∫⁻ y, ∫⁻ ξ, wSup (closeDiffs P (𝓖 l) δ) ξ y ∂gaussPi (Fin n) ∂Pn = EW l n := by
    intro l
    have hc := closeDiffs_countable P (h𝓖c l) δ
    have hcm : ∀ h ∈ closeDiffs P (𝓖 l) δ, Measurable h := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hm l _ hp.1).sub (hm l _ hp.2.1)
    have hW : Measurable fun q : (Fin n → ℝ) × (Fin n → 𝒳) =>
        wSup (closeDiffs P (𝓖 l) δ) q.1 q.2 :=
      measurable_wSup hc hcm (fun i => (measurable_pi_apply i).comp measurable_fst)
        (fun i => (measurable_pi_apply i).comp measurable_snd)
    simp only [EW, weightedMean]
    exact (lintegral_lintegral_swap hW.aemeasurable).symm
  have hDm : ∀ l, Measurable fun y : Fin n → 𝒳 => empNormDev P (𝓓 l) y := by
    intro l
    refine measurable_empNormDev P ((h𝓖c l).image2 (h𝓖c l) _) ?_ n
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact (hm l f hf).sub (hm l g hg)
  have hstep3 : ∫⁻ y, ∫⁻ ξ, wSup 𝓗 ξ y ∂gaussPi (Fin n) ∂Pn ≤
      C * (sK * ∑ l, EW l n + (1 + L) * (ENNReal.ofReal √n *
        (sK * ∑ l, (c₀ + ED l n) + ENNReal.ofReal δ))) := by
    have hpt := fun y : Fin n → 𝒳 => hC' P φ 𝓖 K' hK' hφ' h𝓖c δ N hδ hN hNnet y hn
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    congr 1
    rw [lintegral_add_left ((Finset.measurable_sum _ fun l _ => hWm l).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun l _ => hWm l]
    simp only [hEW]
    congr 1
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun l _ => by exact measurable_const.add (hDm l)]
    refine congrArg (fun z => (1 + L) * (ENNReal.ofReal √n * (sK * z + ENNReal.ofReal δ)))
      (Finset.sum_congr rfl fun l _ => ?_)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  -- Step 4: combination
  have hrn : ENNReal.ofReal √n * ENNReal.ofReal ((n : ℝ)⁻¹) = (ENNReal.ofReal √n)⁻¹ := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← div_eq_mul_inv, Real.sqrt_div_self',
      one_div, ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hn')]
  have hrn' : (ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal √n = 1 :=
    ENNReal.inv_mul_cancel (by rw [ENNReal.ofReal_ne_zero_iff]; exact Real.sqrt_pos.2 hn')
      ENNReal.ofReal_ne_top
  set r : ℝ≥0∞ := (ENNReal.ofReal √n)⁻¹
  -- term 1
  have hT1 : Q * (sK * ∑ l, r * EW l n) ≤ η / 3 := by
    refine le_trans ?_ hε₁η
    gcongr
    calc ∑ l, r * EW l n ≤ ∑ _l : ι, ENNReal.ofReal ε₁ := by
          refine Finset.sum_le_sum fun l _ => le_trans ?_ (hnA l)
          gcongr
          exact lintegral_mono fun ξ => weightedMean_mono_class P (closeDiffs_mono P _
            ((hδd l).le.trans (min_le_left _ _))) _
      _ = k * ENNReal.ofReal ε₁ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- term 2
  have hLδ : (1 + L) * ENNReal.ofReal δ ≤ 2 * ENNReal.ofReal ε₂ := by
    have hNc : ∀ l, 1 ≤ (N l).card := fun l => by
      obtain ⟨g, hg, -⟩ := hNnet l _ (hf₀ l (mem_univ l))
      exact Finset.card_pos.2 ⟨g, hg⟩
    have hLog : √(Real.log ((∏ l, (N l).card : ℕ) : ℝ)) * δ ≤ ε₂ := by
      calc √(Real.log ((∏ l, (N l).card : ℕ) : ℝ)) * δ
          ≤ (∑ l, √(Real.log ((N l).card : ℝ))) * δ :=
            mul_le_mul_of_nonneg_right (sqrt_log_prod_le _ _ hNc) hδ.le
        _ = ∑ l, δ * √(Real.log ((N l).card : ℝ)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        _ ≤ ∑ _l : ι, ε₂ / (Fintype.card ι + 1) := Finset.sum_le_sum fun l _ => hNent l
        _ = Fintype.card ι * (ε₂ / (Fintype.card ι + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ε₂ := by
            rw [mul_div_assoc', div_le_iff₀ hk1]
            nlinarith
    rw [add_mul, one_mul, two_mul]
    refine add_le_add (ENNReal.ofReal_le_ofReal hδε₂) ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hLog
  have hc₀ : c₀ ≤ 4 * ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hT2 : Q * ((1 + L) * (sK * ∑ _l : ι, c₀ + ENNReal.ofReal δ)) ≤ η / 3 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) hε₂η
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (1 + L) * (sK * (k * c₀) + ENNReal.ofReal δ)
        ≤ (1 + L) * (sK * (k * (4 * ENNReal.ofReal δ)) + ENNReal.ofReal δ) := by gcongr
      _ = (4 * k * sK + 1) * ((1 + L) * ENNReal.ofReal δ) := by ring
      _ ≤ (4 * k * sK + 1) * (2 * ENNReal.ofReal ε₂) := by gcongr
  -- assembling
  calc canonLaw P _ ≤ Pn A := hstep1
    _ ≤ (ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal √n * ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn) := hstep2
    _ ≤ (ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal √n * (2 * gaussAbsMean⁻¹ *
          (ENNReal.ofReal ((n : ℝ)⁻¹) * (C * (sK * ∑ l, EW l n + (1 + L) *
            (ENNReal.ofReal √n * (sK * ∑ l, (c₀ + ED l n) + ENNReal.ofReal δ))))))) := by
        gcongr
        exact (lintegral_empiricalSup_le_gauss h𝓗c h𝓗m h𝓗i n).trans (by gcongr)
    _ = Q * (sK * ∑ l, r * EW l n) +
          Q * ((1 + L) * (sK * ∑ _l : ι, c₀ + ENNReal.ofReal δ)) +
          Q * ((1 + L) * (sK * ∑ l, ED l n)) := by
        have e1 : ∑ l, (c₀ + ED l n) = ∑ _l : ι, c₀ + ∑ l, ED l n :=
          Finset.sum_add_distrib
        have e2 : ∑ l, r * EW l n = r * ∑ l, EW l n := (Finset.mul_sum _ _ _).symm
        rw [e1, e2]
        calc _ = (ENNReal.ofReal x)⁻¹ * (2 * gaussAbsMean⁻¹ * C) *
              ((ENNReal.ofReal √n * ENNReal.ofReal ((n : ℝ)⁻¹)) * (sK * ∑ l, EW l n) +
                ((ENNReal.ofReal √n * ENNReal.ofReal ((n : ℝ)⁻¹)) * ENNReal.ofReal √n) *
                  ((1 + L) * (sK * (∑ _l : ι, c₀ + ∑ l, ED l n) + ENNReal.ofReal δ))) := by
              ring
          _ = _ := by
              rw [hrn, hrn']
              ring
    _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add hT1 hT2) hn3
    _ = η := ENNReal.add_thirds η

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284)** for countable classes under the two per-class
hypotheses of `isCompEquicontinuous_of_gaussMult` and integrable envelopes `Fₗ` (used only for
the envelope of `φ∘𝓖` in the assembly step `isDonsker_compClass`): `φ∘(𝓖₁, …, 𝓖ₖ)` is
`P`-Donsker. No square-integrable envelope is assumed. -/
theorem isDonsker_compClass_of_gaussMult {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)}
    (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) (h2 : ∀ l, ∀ f ∈ 𝓖 l, MemLp f 2 P)
    {F : ι → 𝒳 → ℝ} (hFi : ∀ l, Integrable (F l) P) (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P)
    (hA : ∀ l, IsGaussMultEquicontinuous P (𝓖 l)) (hC : ∀ l, HasSmallL2Entropy P (𝓖 l)) :
    IsDonsker P (compClass φ 𝓖) :=
  isDonsker_compClass h2 (fun l _ hε => (hC l).exists_net hε) hm hFi hF hφ hφm hf₀ h0
    (isCompEquicontinuous_of_gaussMult hφ hφm h𝓖c hm h2 hf₀ h0 hA hC)

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284), asymptotic equicontinuity form, for countable
`L₂`-Donsker classes with integrable envelopes**: each `𝓖ₗ` countable with measurable members,
`IsDonskerL2 P 𝓖ₗ` and an envelope `Fₗ ∈ L₁(P)`; `φ` measurable with (2.10.7) for a constant
`K`; `φ∘f₀ ∈ L₂(P)` for one `f₀`. The two per-class hypotheses come from
`IsDonskerL2.isGaussMultEquicontinuous_of_integrable` and
`IsDonskerL2.hasSmallL2Entropy_of_integrable`. -/
theorem isCompEquicontinuous_of_isDonskerL2_of_integrable {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonskerL2 P (𝓖 l)) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) {F : ι → 𝒳 → ℝ} (hFi : ∀ l, Integrable (F l) P)
    (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsCompEquicontinuous P φ 𝓖 :=
  isCompEquicontinuous_of_gaussMult hφ hφm h𝓖c hm (fun l => (hD l).1) hf₀ h0
    (fun l => (hD l).isGaussMultEquicontinuous_of_integrable (h𝓖c l) (hm l) (hFi l) (hF l))
    (fun l => (hD l).hasSmallL2Entropy_of_integrable (h𝓖c l) (hm l) (hFi l) (hF l))

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) for countable `L₂`-Donsker classes with integrable
envelopes**: under the hypotheses of `isCompEquicontinuous_of_isDonskerL2_of_integrable`,
`φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker. This replaces the square-integrable envelopes of
`isDonsker_compClass_of_isDonskerL2` by integrable ones. -/
theorem isDonsker_compClass_of_isDonskerL2_of_integrable {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonskerL2 P (𝓖 l)) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) {F : ι → 𝒳 → ℝ} (hFi : ∀ l, Integrable (F l) P)
    (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) :=
  isDonsker_compClass (fun l => (hD l).1) (fun l => (hD l).2.1) hm hFi hF hφ hφm hf₀ h0
    (isCompEquicontinuous_of_isDonskerL2_of_integrable hφ hφm hD h𝓖c hm hFi hF hf₀ h0)

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) in the book's generality, for countable classes**:
if each `𝓖ₗ` is a countable `P`-Donsker class (`IsDonsker`, p. 130) of measurable functions with
`‖P‖_{𝓖ₗ} < ∞` (`|P f| ≤ Mₗ` on `𝓖ₗ`), `φ : ℝᵏ → ℝ` is measurable with (2.10.7)
`|φ∘f(x) − φ∘g(x)|² ≤ K ∑ₗ (fₗ(x) − gₗ(x))²`, and `φ∘f₀ ∈ L₂(P)` for one
`f₀ ∈ 𝓖₁ × ⋯ × 𝓖ₖ`, then `φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker. No envelope is assumed: the
integrable envelopes and the `L₂(P)` form of the Donsker property are derived
(`IsDonsker.isDonskerL2_and_exists_integrable_envelope`). Deviations from the book: countable
classes with measurable members (the book: arbitrary classes, outer probabilities), and a
general constant `K` (the book: `K = 1`). -/
theorem isDonsker_compClass_of_isDonsker_of_countable {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonsker P (𝓖 l)) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) {M : ι → ℝ}
    (hM : ∀ l, ∀ f ∈ 𝓖 l, |∫ x, f x ∂P| ≤ M l)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  have h := fun l => (hD l).isDonskerL2_and_exists_integrable_envelope (h𝓖c l) (hm l) (hM l)
  choose hL2 F hFi hF using h
  exact isDonsker_compClass_of_isDonskerL2_of_integrable hφ hφm hL2 h𝓖c hm hFi hF hf₀ h0

end Main

/-! ### Classes with a dense countable subclass -/

section Dense

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]
variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [Fintype ι] in
/-- **Pointwise measurable classes with finite `L₂(P)`-nets are `𝓕̄₂`-dense closures of a
countable subclass** (Example 2.3.4, p. 174): if `𝓕` is pointwise measurable, its members are in
`L₂(P)`, and it has finite `L₂(P)`-nets inside `𝓕`, then the countable subclass `𝓒` of the
definition satisfies `𝓕 ⊆ 𝓕̄₂(𝓒)`; the pointwise approximations converge in `L₂(P)` by Vitali's
theorem (`tendsto_eLpNorm_sub_of_net`). No envelope is assumed (compare
`IsPointwiseMeasurable.exists_subset_lpPointwiseClosure`, which uses an `L₂(P)` envelope). -/
theorem IsPointwiseMeasurable.exists_subset_lpPointwiseClosure_of_net {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPointwiseMeasurable 𝓕) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε) :
    ∃ 𝓒 ⊆ 𝓕, 𝓒.Countable ∧ 𝓕 ⊆ lpPointwiseClosure 2 P 𝓒 := by
  obtain ⟨hm, 𝓒, h𝓒, hc, ha⟩ := h
  refine ⟨𝓒, h𝓒, hc, fun f hf => ?_⟩
  obtain ⟨g, hg, hlim⟩ := ha f hf
  exact ⟨g, hg, hlim, tendsto_eLpNorm_sub_of_net hm hf2 hnet hf (fun m => h𝓒 (hg m)) hlim⟩

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) for classes with a dense countable subclass and
integrable envelopes**: as `isDonsker_compClass_of_isDonskerL2_of_dense`, with the envelopes
`Fₗ` only integrable. Each `𝓖ₗ` has measurable members, `IsDonskerL2 P 𝓖ₗ`, an envelope
`Fₗ ∈ L₁(P)`, and a countable subclass `𝓒ₗ` with `𝓖ₗ ⊆ 𝓕̄₂(𝓒ₗ)`. -/
theorem isDonsker_compClass_of_isDonskerL2_of_dense_of_integrable {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (𝓒 : ι → Set (𝒳 → ℝ)) (hφ : IsLipschitzComp K φ 𝓖)
    (hφm : Measurable φ) (hD : ∀ l, IsDonskerL2 P (𝓖 l)) (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f)
    {F : ι → 𝒳 → ℝ} (hFi : ∀ l, Integrable (F l) P) (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    (h𝓒 : ∀ l, 𝓒 l ⊆ 𝓖 l) (h𝓒c : ∀ l, (𝓒 l).Countable)
    (hcl : ∀ l, 𝓖 l ⊆ lpPointwiseClosure 2 P (𝓒 l))
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  have h2 : ∀ l, ∀ f ∈ 𝓖 l, MemLp f 2 P := fun l => (hD l).1
  have hbase : ∀ l, ∃ c, c ∈ 𝓒 l := fun l => by
    obtain ⟨u, hu, -, -⟩ := hcl l (hf₀ l (mem_univ l))
    exact ⟨u 0, hu 0⟩
  choose c hc using hbase
  have hcpi : c ∈ Set.pi univ 𝓒 := fun l _ => hc l
  have hcG : c ∈ Set.pi univ 𝓖 := fun l _ => h𝓒 l (hc l)
  have hφ𝓒 := hφ.mono_classes h𝓒
  have hm𝓒 : ∀ l, ∀ f ∈ 𝓒 l, Measurable f := fun l f hf => hm l f (h𝓒 l hf)
  have h2𝓒 : ∀ l, ∀ f ∈ 𝓒 l, MemLp f 2 P := fun l f hf => h2 l f (h𝓒 l hf)
  have hF𝓒 : ∀ l, ∀ f ∈ 𝓒 l, ∀ z, |f z| ≤ F l z := fun l f hf => hF l f (h𝓒 l hf)
  have h0c : MemLp (fun x => φ fun l => c l x) 2 P :=
    hφ.memLp hφm hm h2 hf₀ h0 _ (mem_image_of_mem _ hcG)
  have hD𝓒 : IsDonsker P (compClass φ 𝓒) :=
    isDonsker_compClass_of_isDonskerL2_of_integrable hφ𝓒 hφm (fun l => (hD l).mono (h𝓒 l)) h𝓒c
      hm𝓒 hFi hF𝓒 hcpi h0c
  have : Nonempty (compClass φ 𝓒) := ⟨⟨_, mem_image_of_mem _ hcpi⟩⟩
  have hGi : Integrable (fun z => |φ (fun i => c i z)| + √K * ∑ i, (F i z + |c i z|)) P :=
    (h0c.integrable one_le_two).abs.add ((integrable_finsetSum _ fun i _ =>
      (hFi i).add ((h2𝓒 i _ (hc i)).integrable one_le_two).abs).const_mul _)
  exact (hD𝓒.lpPointwiseClosure (measurable_of_mem_compClass hφm hm𝓒)
    (hφ𝓒.memLp hφm hm𝓒 h2𝓒 hcpi h0c) hGi (hφ𝓒.abs_le_envelope hF𝓒 hcpi)).mono
    (hφ.compClass_subset_lpPointwiseClosure hφm hm h𝓒 hcl)

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) for pointwise measurable `L₂`-Donsker classes with
integrable envelopes**: each `𝓖ₗ` pointwise measurable (Example 2.3.4, p. 174) with
`IsDonskerL2 P 𝓖ₗ` and an envelope `Fₗ ∈ L₁(P)`; `φ` measurable with (2.10.7); `φ∘f₀ ∈ L₂(P)`
for one `f₀`. Then `φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker. -/
theorem isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable_of_integrable {K : ℝ}
    {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖)
    (hφm : Measurable φ) (hD : ∀ l, IsDonskerL2 P (𝓖 l))
    (hpm : ∀ l, IsPointwiseMeasurable (𝓖 l)) {F : ι → 𝒳 → ℝ} (hFi : ∀ l, Integrable (F l) P)
    (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  choose 𝓒 h𝓒 h𝓒c hcl using fun l =>
    (hpm l).exists_subset_lpPointwiseClosure_of_net (hD l).1 (hD l).2.1
  exact isDonsker_compClass_of_isDonskerL2_of_dense_of_integrable 𝓒 hφ hφm hD
    (fun l => (hpm l).1) hFi hF h𝓒 h𝓒c hcl hf₀ h0

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) with the book's hypotheses, for pointwise
measurable classes**: if each `𝓖ₗ` is a pointwise measurable (Example 2.3.4, p. 174)
`P`-Donsker class (`IsDonsker`, p. 130) with `‖P‖_{𝓖ₗ} < ∞` (`|P f| ≤ Mₗ` on `𝓖ₗ`), `φ` is
measurable with (2.10.7) for a constant `K`, and `φ∘f₀ ∈ L₂(P)` for one `f₀`, then
`φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker. No envelope is assumed: an integrable envelope
(`IsDonsker.exists_integrable_envelope`, through Lemma 2.3.9 and Corollary 2.3.13) and the
`L₂(P)` form (`IsDonsker.isDonskerL2'`) are derived. Deviations from the book: pointwise
measurability in place of arbitrary classes with outer probabilities, and a general `K`. -/
theorem isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable_of_bdd {K : ℝ}
    {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖)
    (hφm : Measurable φ) (hD : ∀ l, IsDonsker P (𝓖 l))
    (hpm : ∀ l, IsPointwiseMeasurable (𝓖 l)) {M : ι → ℝ}
    (hM : ∀ l, ∀ f ∈ 𝓖 l, |∫ x, f x ∂P| ≤ M l)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  have hL2 : ∀ l, IsDonskerL2 P (𝓖 l) := fun l => (hD l).isDonskerL2' (hpm l).1 (hM l)
  choose F hFi hF using fun l => (hD l).exists_integrable_envelope (hpm l) (hM l)
  exact isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable_of_integrable hφ hφm hL2 hpm
    hFi hF hf₀ h0

end Dense

/-! ### Non-vacuity beyond square-integrable envelopes -/

section Example

/-- The spikes `f_k = c_k 1_{{k}}` under the geometric law (`spikeClass`, a countably infinite
Donsker class none of whose envelopes is in `L₂(P)`) satisfy the multiplier hypothesis. -/
theorem isGaussMultEquicontinuous_spikeClass :
    IsGaussMultEquicontinuous geometricHalfLaw spikeClass :=
  isDonskerL2_spikeClass.isGaussMultEquicontinuous_of_integrable (countable_range _)
    (fun f _ => measurable_of_countable f) integrable_spikeWeight spikeClass_le_spikeWeight

/-- **Lemma 2.10.17, second assertion, for the spikes**: `δ √(log N(δ, 𝓖, L₂(P))) → 0`, for a
class with no square-integrable envelope. -/
theorem hasSmallL2Entropy_spikeClass : HasSmallL2Entropy geometricHalfLaw spikeClass :=
  isDonskerL2_spikeClass.hasSmallL2Entropy_of_integrable (countable_range _)
    (fun f _ => measurable_of_countable f) integrable_spikeWeight spikeClass_le_spikeWeight

/-- **Lemma 2.10.16, first assertion, for the spikes**: `sup_k |ℙₙ f_k² − P f_k²| → 0` in
probability, for a class with no square-integrable envelope (so that `{f_k²}` has no integrable
envelope). -/
theorem spikeClass_tendsto_measure_sq {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => geometricHalfLaw)
      {y | ∃ f ∈ spikeClass, ε < |(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 -
        ∫ x, f x ^ 2 ∂geometricHalfLaw|}) atTop (𝓝 0) :=
  isDonskerL2_spikeClass.tendsto_measure_exists_abs_mean_sq_sub_of_integrable (countable_range _)
    (fun f _ => measurable_of_countable f) integrable_spikeWeight spikeClass_le_spikeWeight hε

/-- **Theorem 2.10.8 without a square-integrable envelope** (non-vacuity of
`isDonsker_compClass_of_isDonsker_of_countable`): the pairwise maxima `max(f_j, f_k)` of the
spikes form a `P`-Donsker class under the geometric law. -/
theorem isDonsker_max_spikeClass :
    IsDonsker geometricHalfLaw (compClass (fun a : Fin 2 → ℝ => max (a 0) (a 1))
      (fun _ => spikeClass)) := by
  have hf₀ : (fun _ : Fin 2 => spikeIndicator 0) ∈ Set.pi univ fun _ : Fin 2 => spikeClass :=
    fun _ _ => ⟨0, rfl⟩
  refine isDonsker_compClass_of_isDonsker_of_countable (isLipschitzComp_max _)
    (by fun_prop) (fun _ => isDonsker_spikeClass) (fun _ => countable_range _)
    (fun _ f _ => measurable_of_countable f)
    (M := fun _ => ∫ x, spikeWeight x ∂geometricHalfLaw)
    (fun _ f hf => abs_integral_le_integral_of_envelope integrable_spikeWeight
      spikeClass_le_spikeWeight hf) hf₀ ?_
  simpa using memLp_spikeIndicator 0

/-- **The conclusion of `isDonsker_max_spikeClass` is out of reach of the square-integrable
envelope forms**: no envelope of `max(𝓖, 𝓖)` (and none of `𝓖`) is in `L₂(P)`, since the class
contains every spike `f_k = max(f_k, f_k)`. -/
theorem not_memLp_two_of_compClass_max_spikeClass_envelope {H : ℕ → ℝ}
    (hH : ∀ f ∈ compClass (fun a : Fin 2 → ℝ => max (a 0) (a 1)) (fun _ => spikeClass),
      ∀ z, |f z| ≤ H z) :
    ¬ MemLp H 2 geometricHalfLaw := by
  refine not_memLp_two_of_spikeClass_envelope fun f hf z => hH f ?_ z
  refine ⟨fun _ => f, fun _ _ => hf, ?_⟩
  funext x
  simp

end Example

end EmpiricalProcess
