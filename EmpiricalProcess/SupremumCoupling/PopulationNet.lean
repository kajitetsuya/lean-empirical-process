/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.BootstrapRates
import EmpiricalProcess.Donsker.UniformEntropyDiscrete
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.Bracketing.GlivenkoCantelli
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropy

/-!
# Population packing numbers of VC-type classes and the net of [CCK16]

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Definition 2.1 and assumption (B) (p. 3635); the
  complexity `Kₙ` (p. 3636); Step 1 of the proof of Theorem 2.1 (p. 3639).

## Main results

1. **Transfer of separated sets** (`exists_empiricalMeasure_pairwise_lt_of_memLp`): a finite set
   of functions that is `c ‖F‖_{μ,2}`-separated in `L₂(μ)` is `c ‖F‖_{ℙ_y,2}`-separated in
   `L₂(ℙ_y)` for some empirical measure `ℙ_y`, by the strong law of large numbers.
2. **VC-type packing bounds for every probability measure**
   (`IsVCType.lpPackingNumber_le_of_memLp`): the uniform bound over empirical measures of
   `SupremumCoupling.IsVCType` gives `D(ε ‖F‖_{μ,2}, 𝓕, L₂(μ)) ≤ (A/ε)^v`, `0 < ε ≤ 1`, with the
   same constants, for any probability measure `μ` with `F ∈ L₂(μ)`, `‖F‖_{μ,2} ≠ 0`.
3. **The net of Step 1** (`exists_fin_net_of_isVCType`, `exists_supremumNet`): for a VC-type class
   with constants `A ≥ 1`, `v ≥ 0`, `‖F‖_{μ,2} ≤ b`, and a shift `c` with a finite `η`-net of
   size `m`, a net of the class and the shift of size `p ≤ m (3 A √n)^v`, with
   `‖f t − f (τ (pr t))‖_{μ,2} ≤ b/√n` and `|c t − c (τ (pr t))| ≤ 2η`.
4. **The complexity** (`vcComplexity`, `one_le_vcComplexity`, `rateComplexity_le_vcComplexity`):
   with `Kₙ = log m + v (log n ∨ log (A b/σ))` ([CCK16], p. 3636; `m = N_B(η)`), `A ≥ e`, `v ≥ 1`,
   `0 < σ ≤ b`, the library's complexity `SupremumCoupling.rateComplexity p n A v` of a net of
   size `p ≤ m (3 A √n)^v` is at most `34 Kₙ`.

## Relation to [CCK16]

[CCK16] take a net of `𝓕` at radius `σ n^{-1/2}` for `e_P` jointly with an `η`-net of the shift
and bound its size by `N_B(η) (A b √n/σ)^v` up to constants. Here the radius is `b n^{-1/2}` (the
radius used by the library's coupling theorems), the joint net is built from one point per cell
of the product of an `L₂(μ)` net of radius `b n^{-1/2}/2` and the shift net, which doubles both
radii, and the metric is the uncentred `L₂(μ)` distance (which dominates `e_P`).
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Filter Topology SupremumCoupling
open scoped ENNReal NNReal

section Packing

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The strong law of large numbers along the canonical i.i.d. sequence, in the form of
integrals against the empirical measures of the first `k` coordinates. -/
private lemma ae_tendsto_integral_empiricalMeasure_canonLaw (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] {g : 𝒳 → ℝ} (hgm : Measurable g) (hg : Integrable g μ) :
    ∀ᵐ ω ∂canonLaw μ, Tendsto (fun k : ℕ => ∫ x, g x ∂empiricalMeasure (fun i : Fin k => ω i))
      atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hind : Pairwise fun i j => IndepFun (canonSample (𝒳 := 𝒳) i) (canonSample j)
      (canonLaw μ) := fun i j hij => (iIndepFun_canonSample μ).indepFun hij
  have hmap : (canonLaw μ).map (canonSample 0) = μ := map_canonSample μ 0
  have h := ae_tendsto_empDev (μ := canonLaw μ) (X := canonSample) measurable_canonSample
    hind (fun i => identDistrib_canonSample μ i) hgm (by rw [hmap]; exact hg)
  filter_upwards [h] with ω hω
  rw [hmap] at hω
  have := hω.add_const (∫ x, g x ∂μ)
  rw [zero_add] at this
  refine this.congr fun k => ?_
  rw [integral_empiricalMeasure _ hgm, Fin.sum_univ_eq_sum_range (fun i => g (ω i))]
  simp only [empDev, canonSample]
  ring

/-- `‖h‖_{ℙ_y,2} = √(∫ h² dℙ_y)` for a measurable `h`. -/
private lemma eLpNorm_two_empiricalMeasure_eq {k : ℕ} (y : Fin k → 𝒳) {h : 𝒳 → ℝ}
    (hh : Measurable h) :
    eLpNorm h 2 (empiricalMeasure y) = ENNReal.ofReal √(∫ x, h x ^ 2 ∂empiricalMeasure y) :=
  eLpNorm_two_eq_ofReal_sqrt ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).2
    (integrable_empiricalMeasure y (hh.pow_const 2)))

/-- **Finite separated sets transfer from a probability measure to empirical measures.** Let
`μ` be a probability measure, `F` measurable with `F ∈ L₂(μ)` and `‖F‖_{μ,2} ≠ 0`, and `S` a
finite set of measurable functions in `L₂(μ)` that is separated at radius `c ‖F‖_{μ,2}` in
`L₂(μ)`. Then some empirical measure `ℙ_y` has `‖F‖_{ℙ_y,2} ≠ 0` and `S` is separated at radius
`c ‖F‖_{ℙ_y,2}` in `L₂(ℙ_y)`. The sample is a typical path of the strong law of large numbers
for the finitely many functions `F²` and `(f − g)²`, `f, g ∈ S`. -/
theorem exists_empiricalMeasure_pairwise_lt_of_memLp (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 μ) (hF : eLpNorm F 2 μ ≠ 0)
    {c : ℝ≥0∞} {S : Set (𝒳 → ℝ)} (hSfin : S.Finite) (hSm : ∀ f ∈ S, Measurable f)
    (hS2 : ∀ f ∈ S, MemLp f 2 μ)
    (hS : S.Pairwise fun f g => c * eLpNorm F 2 μ < eLpNorm (f - g) 2 μ) :
    ∃ (n : ℕ) (y : Fin n → 𝒳), eLpNorm F 2 (empiricalMeasure y) ≠ 0 ∧
      S.Pairwise fun f g => c * eLpNorm F 2 (empiricalMeasure y) <
        eLpNorm (f - g) 2 (empiricalMeasure y) := by
  set E : (ℕ → 𝒳) → ℕ → (𝒳 → ℝ) → ℝ :=
    fun ω k h => ∫ x, h x ^ 2 ∂empiricalMeasure (fun i : Fin k => ω i) with hEdef
  set c' := c.toReal
  have haF : 0 < ∫ x, F x ^ 2 ∂μ := by
    have h0 : 0 ≤ ∫ x, F x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hF
      rw [eLpNorm_two_eq_ofReal_sqrt hF2, ← h, Real.sqrt_zero, ENNReal.ofReal_zero]
  -- the real form of the separation
  have hreal : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      c ≠ ⊤ ∧ c' ^ 2 * ∫ x, F x ^ 2 ∂μ < ∫ x, (f - g) x ^ 2 ∂μ := by
    intro f hf g hg hfg
    have h := hS hf hg hfg
    have hc : c ≠ ⊤ := by
      rintro rfl
      rw [ENNReal.top_mul hF] at h
      exact not_top_lt h
    refine ⟨hc, ?_⟩
    rw [eLpNorm_two_eq_ofReal_sqrt hF2, eLpNorm_two_eq_ofReal_sqrt ((hS2 f hf).sub (hS2 g hg)),
      ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_lt_ofReal_iff'] at h
    have h1 := h.1
    have hc0 : 0 ≤ c' := ENNReal.toReal_nonneg
    have hs := Real.sqrt_nonneg (∫ x, F x ^ 2 ∂μ)
    have hsq : (c' * √(∫ x, F x ^ 2 ∂μ)) ^ 2 < (√(∫ x, (f - g) x ^ 2 ∂μ)) ^ 2 :=
      pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt haF.le,
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)] at hsq
  -- the strong law for `F²` and the `(f − g)²`
  have hlawF := ae_tendsto_integral_empiricalMeasure_canonLaw μ (hFm.pow_const 2) hF2.integrable_sq
  have hlawS : ∀ᵐ ω ∂canonLaw μ, ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ∀ᶠ k in atTop,
      c' ^ 2 * E ω k F < E ω k (f - g) := by
    refine (eventually_all_finite hSfin).2 fun f hf => (eventually_all_finite hSfin).2
      fun g hg => ?_
    by_cases hfg : f = g
    · exact Eventually.of_forall fun _ h => absurd hfg h
    have hfgm : Measurable (f - g) := (hSm f hf).sub (hSm g hg)
    have hlaw := ae_tendsto_integral_empiricalMeasure_canonLaw μ (hfgm.pow_const 2)
      ((hS2 f hf).sub (hS2 g hg)).integrable_sq
    filter_upwards [hlaw, hlawF] with ω h1 h2 _
    have ht : Tendsto (fun k => E ω k (f - g) - c' ^ 2 * E ω k F) atTop
        (𝓝 (∫ x, (f - g) x ^ 2 ∂μ - c' ^ 2 * ∫ x, F x ^ 2 ∂μ)) :=
      h1.sub (h2.const_mul _)
    have hpos : 0 < ∫ x, (f - g) x ^ 2 ∂μ - c' ^ 2 * ∫ x, F x ^ 2 ∂μ := by
      linarith [(hreal f hf g hg hfg).2]
    filter_upwards [ht.eventually (lt_mem_nhds hpos)] with k hk
    linarith
  obtain ⟨ω, hωS, hωF⟩ := (hlawS.and hlawF).exists
  have hk : ∀ᶠ k in atTop, (0 < E ω k F ∧ ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      c' ^ 2 * E ω k F < E ω k (f - g)) := by
    refine (hωF.eventually (lt_mem_nhds haF)).and ?_
    refine (eventually_all_finite hSfin).2 fun f hf => (eventually_all_finite hSfin).2
      fun g hg => ?_
    by_cases hfg : f = g
    · exact Eventually.of_forall fun _ h => absurd hfg h
    · exact (hωS f hf g hg hfg).mono fun _ h _ => h
  obtain ⟨k, hkF, hkS⟩ := hk.exists
  refine ⟨k, fun i => ω i, ?_, fun f hf g hg hfg => ?_⟩
  · rw [eLpNorm_two_empiricalMeasure_eq _ hFm]
    exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hkF)).ne'
  · have hc := (hreal f hf g hg hfg).1
    have hfgm : Measurable (f - g) := (hSm f hf).sub (hSm g hg)
    have hlt := hkS f hf g hg hfg
    beta_reduce
    rw [eLpNorm_two_empiricalMeasure_eq _ hFm, eLpNorm_two_empiricalMeasure_eq _ hfgm,
      ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have hE0 : 0 ≤ E ω k F := integral_nonneg fun x => sq_nonneg _
    have hc0 : 0 ≤ c' := ENNReal.toReal_nonneg
    refine (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 (lt_of_le_of_lt (by positivity) hlt))).2
      ?_
    calc c' * √(E ω k F) = √(c' ^ 2 * E ω k F) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc0]
      _ < √(E ω k (f - g)) := Real.sqrt_lt_sqrt (by positivity) hlt

/-- A packing number whose cast is at most `x` is at most `⌊x⌋₊`. -/
private lemma le_floor_of_toENNReal_le_ofReal {k : ℕ∞} {x : ℝ} (h : (k : ℝ≥0∞) ≤ ENNReal.ofReal x) :
    k ≤ (⌊x⌋₊ : ℕ∞) := by
  induction k using ENat.recTopCoe with
  | top => simp at h
  | coe m =>
    have h' : ENNReal.ofReal (m : ℝ) ≤ ENNReal.ofReal x := by simpa using h
    rcases (ENNReal.ofReal_le_ofReal_iff').1 h' with hx | hx
    · exact_mod_cast Nat.le_floor hx
    · have : m = 0 := by exact_mod_cast le_antisymm hx (Nat.cast_nonneg m)
      simp [this]

/-- **Packing numbers of a VC-type class for a general probability measure** (the step "by
approximation of `P` by a finitely discrete probability measure and assumption (B)" in the proof
of [CCK16], Theorem 2.1, Step 1, p. 3639). If `𝓕` is VC type with envelope `F` and constants
`(A, v)` (`SupremumCoupling.IsVCType`: packing numbers over empirical measures), `μ` is a
probability measure, `F` is measurable with `F ∈ L₂(μ)` and `‖F‖_{μ,2} ≠ 0`, and the members of `𝓕`
are measurable and in `L₂(μ)`, then for `0 < ε ≤ 1`
`D(ε ‖F‖_{μ,2}, 𝓕, L₂(μ)) ≤ (A/ε)^v`, with the same constants. -/
theorem IsVCType.lpPackingNumber_le_of_memLp {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {A v : ℝ}
    (hVC : IsVCType 𝓕 F A v) (hA : 0 ≤ A) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (hFm : Measurable F) (hF2 : MemLp F 2 μ) (hF : eLpNorm F 2 μ ≠ 0)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕2 : ∀ f ∈ 𝓕, MemLp f 2 μ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    (lpPackingNumber 2 μ ((ε * (eLpNorm F 2 μ).toReal).toNNReal : ℝ≥0∞) 𝓕 : ℝ≥0∞) ≤
      ENNReal.ofReal ((A / ε) ^ v) := by
  rw [coe_toNNReal_mul_toReal_eq hF2.eLpNorm_ne_top]
  have key : lpPackingNumber 2 μ (ENNReal.ofReal ε * eLpNorm F 2 μ) 𝓕
      ≤ (⌊(A / ε) ^ v⌋₊ : ℕ∞) := by
    refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
    refine encard_le_of_forall_finite_subset fun T hT hTfin => ?_
    obtain ⟨n, y, hy, hTy⟩ := exists_empiricalMeasure_pairwise_lt_of_memLp μ hFm hF2 hF hTfin
      (fun f hf => h𝓕m f (hS (hT hf))) (fun f hf => h𝓕2 f (hS (hT hf))) (hsep.mono hT)
    have h1 : T.encard ≤ lpPackingNumber 2 (empiricalMeasure y)
        (ENNReal.ofReal ε * eLpNorm F 2 (empiricalMeasure y)) 𝓕 :=
      le_iSup₂_of_le T (hT.trans hS) (le_iSup_of_le hTy le_rfl)
    have h2 := hVC n y hy ε hε0 hε1
    rw [coe_toNNReal_mul_toReal_eq (eLpNorm_empiricalMeasure_ne_top y hFm)] at h2
    exact le_floor_of_toENNReal_le_ofReal ((ENat.toENNReal_le.2 h1).trans h2)
  calc (lpPackingNumber 2 μ (ENNReal.ofReal ε * eLpNorm F 2 μ) 𝓕 : ℝ≥0∞)
      ≤ ((⌊(A / ε) ^ v⌋₊ : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 key
    _ = ENNReal.ofReal (⌊(A / ε) ^ v⌋₊ : ℝ) := by simp
    _ ≤ ENNReal.ofReal ((A / ε) ^ v) :=
        ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))

end Packing

/-! ### A finite net for the population metric -/

section Net

variable {S : Type*} [MeasurableSpace S] {T : Type*}

private lemma memLp_of_abs_le {μ : Measure S} {g F : S → ℝ} (hgm : Measurable g) (hF2 : MemLp F 2 μ)
    (hgF : ∀ x, |g x| ≤ F x) : MemLp g 2 μ :=
  hF2.of_le hgm.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hgF x).trans (le_abs_self _))

/-- **A finite net of a VC-type class in `L₂(μ)`**, indexed by the parameter set: for
`0 < ε ≤ 1` there are `m ≤ (A/ε)^v` parameters `g j` with every `f t` within
`ε ‖F‖_{μ,2}` of some `f (g j)` in `L₂(μ)`. -/
theorem exists_fin_net_of_isVCType [Nonempty T] (μ : Measure S) [IsProbabilityMeasure μ]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v)
    (hVC : IsVCType (range f) F A v) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (m : ℕ) (g : Fin m → T), 0 < m ∧ (m : ℝ) ≤ (A / ε) ^ v ∧
      ∀ t, ∃ j, eLpNorm (f t - f (g j)) 2 μ ≤ ENNReal.ofReal (ε * (eLpNorm F 2 μ).toReal) := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hAε : 1 ≤ A / ε := by rw [le_div_iff₀ hε0]; linarith
  by_cases hF : eLpNorm F 2 μ = 0
  · refine ⟨1, fun _ => t₀, one_pos, ?_, fun t => ⟨0, ?_⟩⟩
    · rw [Nat.cast_one]; exact Real.one_le_rpow hAε hv
    · have hle : eLpNorm (f t - f t₀) 2 μ ≤ eLpNorm ((2 : ℝ) • F) 2 μ := by
        refine eLpNorm_mono ((hfm t).sub (hfm t₀)).aestronglyMeasurable fun x => ?_
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        have h1 := hfF t x
        have h2 := hfF t₀ x
        have h3 : 0 ≤ F x := (abs_nonneg _).trans h1
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * F x)]
        calc |f t x - f t₀ x| ≤ |f t x| + |f t₀ x| := abs_sub _ _
          _ ≤ 2 * F x := by linarith
      rw [eLpNorm_const_smul, hF, mul_zero] at hle
      exact hle.trans bot_le
  · have hrange2 : ∀ h ∈ range f, MemLp h 2 μ := by
      rintro _ ⟨t, rfl⟩; exact memLp_of_abs_le (hfm t) hF2 (hfF t)
    have hrangem : ∀ h ∈ range f, Measurable h := by rintro _ ⟨t, rfl⟩; exact hfm t
    have hP := IsVCType.lpPackingNumber_le_of_memLp hVC (zero_le_one.trans hA) μ hFm hF2 hF
      hrangem hrange2 hε0 hε1
    obtain ⟨Sf, hSf, hcard, hnet⟩ := exists_finset_net_card_le_of_lpPackingNumber_le
      (le_floor_of_toENNReal_le_ofReal hP)
    choose g hg using fun j : Fin Sf.card => hSf (Sf.equivFin.symm j).2
    refine ⟨Sf.card, g, ?_, ?_, fun t => ?_⟩
    · obtain ⟨h, hh, -⟩ := hnet (f t₀) (mem_range_self t₀)
      exact Finset.card_pos.2 ⟨h, hh⟩
    · exact (Nat.cast_le.2 hcard).trans (Nat.floor_le (by positivity))
    · obtain ⟨h, hh, hdist⟩ := hnet (f t) (mem_range_self t)
      refine ⟨Sf.equivFin ⟨h, hh⟩, ?_⟩
      rw [hg, Equiv.symm_apply_apply]
      exact hdist

/-- **The net of Step 1 of the proof of [CCK16], Theorem 2.1** (p. 3639), for the library's
net radius `b n^{-1/2}`. Let `μ` be a probability measure, `{f_t}` a VC-type class with
measurable envelope `F ∈ L₂(μ)` (constants `A ≥ 1`, `v ≥ 0`), `‖F‖_{μ,2} ≤ b`, `n ≥ 1`, and let
the shift `c : T → ℝ` have a finite `η`-net `σ : Fin m → T` (`|c t − c (σ j)| ≤ η` for some `j`;
`m = N_B(η)` in [CCK16]). Then there is a net `τ : Fin p → T` with projection `pr` and
`0 < p ≤ m (3 A √n)^v` such that, for every `t`,
`‖f t − f (τ (pr t))‖_{μ,2} ≤ b n^{-1/2}` and `|c t − c (τ (pr t))| ≤ 2η`.
The net points are members of the class; each cell of the product of an `L₂(μ)` net (of radius
`b n^{-1/2}/2`) and the shift net contributes one point, which costs the factor `2` in the
radii (in [CCK16] the joint net is asserted with the radii `σ n^{-1/2}` and `η` directly). -/
theorem exists_supremumNet [Nonempty T] (μ : Measure S) [IsProbabilityMeasure μ]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v)
    (hVC : IsVCType (range f) F A v) {b : ℝ} (hb : 0 < b) (hFb : (eLpNorm F 2 μ).toReal ≤ b)
    {n : ℕ} (hn : 0 < n) {c : T → ℝ} {m : ℕ} (σ : Fin m → T) {η : ℝ}
    (hσ : ∀ t, ∃ j, |c t - c (σ j)| ≤ η) :
    ∃ (p : ℕ) (τ : Fin p → T) (pr : T → Fin p), 0 < p ∧
      (p : ℝ) ≤ m * (3 * A * √(n : ℝ)) ^ v ∧
      (∀ t, |c t - c (τ (pr t))| ≤ 2 * η) ∧
      ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹) := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  set r := b * (√(n : ℝ))⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set Fn := (eLpNorm F 2 μ).toReal with hFn
  have hFn0 : 0 ≤ Fn := ENNReal.toReal_nonneg
  set ε := r / (2 * Fn + r) with hεdef
  have hden : 0 < 2 * Fn + r := by positivity
  have hε0 : 0 < ε := div_pos hr0 hden
  have hε1 : ε ≤ 1 := (div_le_one hden).2 (by linarith)
  have hεF : ε * Fn ≤ r / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ hden two_pos]
    nlinarith
  have hAε : A / ε ≤ 3 * A * √(n : ℝ) := by
    rw [hεdef, div_div_eq_mul_div, div_le_iff₀ hr0]
    have hbr : b = r * √(n : ℝ) := by
      rw [hr, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    have h1 : Fn ≤ r * √(n : ℝ) := hbr ▸ hFb
    have hA0 : 0 ≤ A := by linarith
    have h2 : A * r ≤ A * r * √(n : ℝ) := le_mul_of_one_le_right (by positivity) hs1
    nlinarith [mul_le_mul_of_nonneg_left h1 hA0]
  obtain ⟨mf, g, hmf, hmfb, hnet⟩ :=
    exists_fin_net_of_isVCType μ hfm hFm hfF hF2 hA hv hVC hε0 hε1
  choose prf hprf using hnet
  choose prc hprc using hσ
  set rep : Fin mf × Fin m → T := fun ij =>
    if h : ∃ t, prf t = ij.1 ∧ prc t = ij.2 then h.choose else t₀ with hrep
  have hrep_spec : ∀ t, prf (rep (prf t, prc t)) = prf t ∧ prc (rep (prf t, prc t)) = prc t := by
    intro t
    have h : ∃ s, prf s = (prf t, prc t).1 ∧ prc s = (prf t, prc t).2 := ⟨t, rfl, rfl⟩
    simp only [hrep, dite_eq_left h]
    exact h.choose_spec
  refine ⟨mf * m, fun k => rep (finProdFinEquiv.symm k), fun t => finProdFinEquiv (prf t, prc t),
    ?_, ?_, fun t => ?_, fun t => ?_⟩
  · exact Nat.mul_pos hmf (Fin.pos (prc t₀))
  · have h1 : (mf : ℝ) ≤ (3 * A * √(n : ℝ)) ^ v :=
      hmfb.trans (Real.rpow_le_rpow (by positivity) hAε hv)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · simp only [Equiv.symm_apply_apply]
    obtain ⟨-, h2⟩ := hrep_spec t
    have e1 := hprc t
    have e2 := hprc (rep (prf t, prc t))
    rw [h2] at e2
    calc |c t - c (rep (prf t, prc t))|
        ≤ |c t - c (σ (prc t))| + |c (rep (prf t, prc t)) - c (σ (prc t))| := by
          rw [abs_sub_comm (c (rep _)) _]; exact abs_sub_le _ _ _
      _ ≤ 2 * η := by linarith
  · simp only [Equiv.symm_apply_apply]
    obtain ⟨h1, -⟩ := hrep_spec t
    set s := rep (prf t, prc t)
    have e1 := hprf t
    have e2 := hprf s
    rw [h1] at e2
    calc eLpNorm (f t - f s) 2 μ
        = eLpNorm ((f t - f (g (prf t))) + -(f s - f (g (prf t)))) 2 μ := by
          congr 1; abel
      _ ≤ eLpNorm (f t - f (g (prf t))) 2 μ + eLpNorm (-(f s - f (g (prf t)))) 2 μ :=
          eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal (ε * Fn) + ENNReal.ofReal (ε * Fn) := by
          rw [eLpNorm_neg]; exact add_le_add e1 e2
      _ ≤ ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)

end Net

/-! ### The complexity `L` against [CCK16]'s `Kₙ` -/

section Complexity

open SupremumCoupling

/-- The complexity `Kₙ = log N_B(η) + v (log n ∨ log (A b/σ))` of [CCK16] (p. 3636), with
`m = N_B(η)` the size of the net of the shift. Here `A` is the constant of the library's
packing-number form of the VC-type condition (`SupremumCoupling.IsVCType`); [CCK16]'s Definition 2.1
uses covering numbers, and its constants `(A, v)` give the library constants `(2A, v)`, so
`Kₙ` evaluated at the library's `A` can exceed the paper's by `v log 2`. -/
noncomputable def vcComplexity (m n : ℕ) (A b sig v : ℝ) : ℝ :=
  Real.log m + v * max (Real.log n) (Real.log (A * b / sig))

/-- `log (1 + x) ≤ log 2 + log x` for `x ≥ 1`. -/
private lemma log_one_add_le {x : ℝ} (hx : 1 ≤ x) : Real.log (1 + x) ≤ Real.log 2 + Real.log x := by
  rw [← Real.log_mul two_ne_zero (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

lemma one_le_vcComplexity {m n : ℕ} {A b sig v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hsig : 0 < sig) (hsigb : sig ≤ b) : 1 ≤ vcComplexity m n A b sig v := by
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA
  have ha : 1 ≤ Real.log A := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hA
  have hbs : 1 ≤ b / sig := (one_le_div hsig).2 hsigb
  have hlog : Real.log (A * b / sig) = Real.log A + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (by positivity)]
  have hbs0 : 0 ≤ Real.log (b / sig) := Real.log_nonneg hbs
  have hm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hM : Real.log A ≤ max (Real.log n) (Real.log (A * b / sig)) :=
    le_max_of_le_right (by rw [hlog]; linarith)
  unfold vcComplexity
  nlinarith

/-- **`L ≤ 34 Kₙ`**: for a net of size `p ≤ m (3 A √n)^v` (`exists_supremumNet`), the library's
complexity `L = rateComplexity p n A v` is at most `34 Kₙ`, `Kₙ = vcComplexity m n A b σ v` the
complexity of [CCK16] (p. 3636), under the paper's `A ≥ e`, `v ≥ 1` and `0 < σ ≤ b`. The constant
`A` is that of the packing form (`SupremumCoupling.IsVCType`; see `vcComplexity`). -/
theorem rateComplexity_le_vcComplexity {p m n : ℕ} {A b sig v : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hp : (p : ℝ) ≤ m * (3 * A * √(n : ℝ)) ^ v) :
    rateComplexity p n A v ≤ 34 * vcComplexity m n A b sig v := by
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ v := by linarith
  set a := Real.log A with hadef
  set ℓ := Real.log n with hldef
  have ha : 1 ≤ a := by
    rw [hadef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hA
  have hl0 : 0 ≤ ℓ := Real.log_natCast_nonneg n
  have hbs : 1 ≤ b / sig := (one_le_div hsig).2 hsigb
  have hlog : Real.log (A * b / sig) = a + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (by positivity)]
  have hbs0 : 0 ≤ Real.log (b / sig) := Real.log_nonneg hbs
  have hm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  set M := max ℓ (Real.log (A * b / sig)) with hMdef
  have hMa : a ≤ M := le_max_of_le_right (by rw [hlog]; linarith)
  have hMl : ℓ ≤ M := le_max_left _ _
  set k := vcComplexity m n A b sig v with hkdef
  have hk : k = Real.log m + v * M := rfl
  have hva : v * a ≤ v * M := mul_le_mul_of_nonneg_left hMa hv0
  have hvl : v * ℓ ≤ v * M := mul_le_mul_of_nonneg_left hMl hv0
  have hv_va : v ≤ v * a := le_mul_of_one_le_right hv0 ha
  have ha_va : a ≤ v * a := le_mul_of_one_le_left (by linarith) hv
  have hl_vl : ℓ ≤ v * ℓ := le_mul_of_one_le_left hl0 hv
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  -- `log p ≤ 4k`
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hlogp : Real.log p ≤ Real.log m + v * (Real.log 3 + a + ℓ / 2) := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · rw [hp0, Nat.cast_zero, Real.log_zero]
      have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      positivity
    · have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
      refine (Real.log_le_log hp' hp).trans (le_of_eq ?_)
      rw [Real.log_mul hm'.ne' (by positivity), Real.log_rpow (by positivity),
        Real.log_mul (by positivity) (Real.sqrt_pos.2 hn').ne', Real.log_mul (by norm_num)
        hA0.ne', Real.log_sqrt hn'.le]
  have hmax : max 1 (Real.log p) ≤ 4 * k := by
    refine max_le (by nlinarith) ?_
    nlinarith
  -- the remaining terms
  have hAv : 1 ≤ A ^ v := Real.one_le_rpow hA1 hv0
  have h2Av : 1 ≤ (2 * A) ^ (2 * v) := Real.one_le_rpow (by linarith) (by linarith)
  have h4Av : 1 ≤ (4 * A) ^ (2 * v) := Real.one_le_rpow (by linarith) (by linarith)
  have t1 : Real.log (1 + A ^ v) ≤ Real.log 2 + v * a := by
    have := log_one_add_le hAv
    rwa [Real.log_rpow hA0] at this
  have t2 : Real.log (1 + (2 * A) ^ (2 * v)) ≤ Real.log 2 + 2 * v * (Real.log 2 + a) := by
    have := log_one_add_le h2Av
    rwa [Real.log_rpow (by positivity), Real.log_mul two_ne_zero hA0.ne'] at this
  have t3 : Real.log (1 + (4 * A) ^ (2 * v)) ≤ Real.log 2 + 2 * v * (2 * Real.log 2 + a) := by
    have := log_one_add_le h4Av
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rwa [Real.log_rpow (by positivity), Real.log_mul (by norm_num) hA0.ne', h4] at this
  unfold rateComplexity
  nlinarith

end Complexity

end SupremumCoupling
end EmpiricalProcess
