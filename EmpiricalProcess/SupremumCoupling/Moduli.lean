/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.Coupling
import EmpiricalProcess.Maximal.UniformEntropyVariance
import EmpiricalProcess.Maximal.SubGaussian
import EmpiricalProcess.Entropy.VCFunctions
import EmpiricalProcess.VC.Hulls
import EmpiricalProcess.VC.HullEntropy
import EmpiricalProcess.Donsker.EntropyBound

/-!
# Entropy bounds on the discretization moduli of the CCK coupling

Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597.
* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.
* van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
  Theorem 2.14.2 (p. 331) and Corollary 2.2.9 (p. 152), in the library's forms.

Locators: [CCK14] (3) and (4) (p. 1569), Lemma 2.2 (p. 1571), Definition 2.1 and Corollary 2.2
(pp. 1572–1573); [CCK16] Definition 2.1 (p. 3635), Theorem 2.1 (p. 3636), its proof, Steps 1–3
(pp. 3639–3640).

The couplings of `EmpiricalProcess.SupremumCoupling.Coupling` take the discretization moduli
`D ≥ sup_t |𝔾ₙ f_t − 𝔾ₙ f_{τ (pr t)}|` and `D' ≥ sup_t |G t − G (τ (pr t))|` through
hypotheses `P(D > r₁) ≤ ρ₁`, `Q(D' > r₂) ≤ ρ₂`. This file bounds both by entropy and
discharges these hypotheses for VC-type classes.

## Main results

1. **Entropy integrals with polynomial packing numbers**
   (`setLIntegral_youngInv_psiExp_two_le_log`): `D(u) ≤ K (s/u)^c` on `(0, s]` gives
   `∫₀^θ ψ₂⁻¹(D) ≤ θ (√(log (1 + K)) + √(c log (s/θ)) + 2 √c)`, the order `θ √(log (1/θ))`
   (compare `setLIntegral_youngInv_psiExp_two_le`, of order `√θ`).
2. **VC-type classes** (`IsVCType`, [CCK14], Definition 2.1, packing form):
   `uniformEntropyIntegral_le_of_isVCType` (`J(θ) ≲ θ √(v log (A/θ))`);
   `IsVCType.halfDiffClass` (half-differences are VC-type with `(2A, 2v)`);
   `exists_isVCType_of_vcSubgraph` (VC-subgraph classes are VC-type).
3. **Empirical modulus** (`lintegral_netModulus_le_of_uniformEntropy`,
   `lintegral_netModulus_le_of_isVCType`; [CCK14], Lemma 2.2, first display, for the modulus
   class of a net): on `(Sⁿ, μⁿ)`, `E √n ‖ℙₙ − μ‖_𝓜 ≤ 4 Φ (1 + 8 Φ / ((δ/2)² √n ‖F‖)) ‖F‖`,
   `Φ = δ/2 + K J(δ, 𝓜 | F)`, from the library's Theorem 2.14.2; `abs_centeredEmpProc_sub_le`
   bounds the increments of `𝔾ₙ` by `2 √n ‖ℙₙ − μ‖_𝓜`;
   `measureReal_netModulus_gt_le_of_isVCType` is the Markov form.
4. **Gaussian modulus** (`lintegral_netModulus_le_of_isSubGaussianProcess`; Dudley's bound,
   [CCK16], Step 2): `E sup_t |G t − G (τ (pr t))| ≤ K ∫₀^η ψ₂⁻¹(D(ε, T)) dε` for any
   sub-Gaussian process on a countable index set; `measureReal_netModulus_gt_le_...` is the
   Markov form and `coveringIntegral_le_of_packingNumber_le` the VC-type evaluation.
5. **Coupling for VC-type classes** (`measureReal_shiftedSup_mem_le_of_isVCType`,
   `exists_shiftedSup_coupled_of_isVCType`; in the spirit of [CCK14], Corollary 2.2, and
   [CCK16], Theorem 2.1): the coupling of `SupremumCoupling` with both moduli discharged, with an
   explicit error
   `K(β, r)/6 · n^{-3/2} M + 2 B₁ / r₁ + K₂ η (√(log (1 + K')) + √(c' log (σ/η)) + 2 √c') / r₂`.
6. **Non-vacuity**: `exists_isVCType_singleton`, `rademacher_netModulus_le`.

## Deviations from [CCK14] and [CCK16]

* **Markov, not concentration.** Here the moduli, `φₙ(δ)` as defined in [CCK14], (3), enter
  through Markov's inequality (where [CCK14], Theorem 2.1, uses Theorem 5.1), so the probability
  terms are of order `E D / r` rather than `γ + n^{-1}`. The concentration versions (Borell's
  inequality for the Gaussian modulus, [CCK16], Step 2, and Bousquet's inequality for the
  empirical modulus in place of [CCK16], Lemma 6.1, for bounded envelopes) are in
  `EmpiricalProcess.SupremumCoupling.Concentration`; an analogue of the unbounded-envelope
  inequality of [CCK16], Lemma 6.1 ([CCK14], Theorem 5.1), by truncation at the envelope and
  Bousquet's inequality, is in `EmpiricalProcess.SupremumCoupling.UnboundedEnvelope`.
* **Bounded envelope, countable index set.** The empirical bounds use the library's
  Theorem 2.14.2, which needs `|F| ≤ 1` and a countable class; [CCK14] allow `F ∈ L^q`,
  `q ≥ 4`, and pointwise measurable classes (A1). Rescaling to a general bounded envelope
  (homogeneity of `‖ℙₙ − P‖` and of `J`) is not formalized here; bounded envelopes `|F| ≤ b` are
  in `SupremumCoupling`, and envelopes in `L^q` (by truncation) in `SupremumCoupling`.
* **Entropy forms.** Packing numbers and `ψ₂⁻¹(m) = √(log (1 + m))` (the library's `J`, over
  empirical measures) in place of covering numbers and `√(1 + log N)` over all finitely
  discrete `Q`; a VC-type class of [CCK14] with `(A, v)` is VC-type here with `(2A, v)`.
* **The modulus class of a net.** `φₙ(δ)` is bounded for the class
  `{(f_t − f_{τ (pr t)})/2}` attached to a given net, which suffices for the coupling; the net
  and its size `p` are inputs (the construction of a net of size `(A/δ)^v` for `e_P` needs the
  passage from empirical measures to `P`, not formalized), and so is the packing bound for the
  index metric of the Gaussian side.
* **Rates.** The comparison step is the library's third-order Lindeberg bound, so the
  `Kₙ`-optimized rates `(b σ² Kₙ²)^{1/3} / (γ^{1/3} n^{1/6})` of [CCK16], Theorem 2.1, are not
  derived here (see `EmpiricalProcess.SupremumCoupling.Stein`); the bound is explicit in
  `n, p, δ, η, β, r, r₁, r₂`, and `log p`, `log (A/δ)` play
  the role of `Kₙ`.
* **Gaussian process.** `G` is any sub-Gaussian process (for its index metric) with the right
  net marginal and finite increments along the net on every path; no tightness or
  pre-Gaussianity (A3) is used.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  HighDimCLT HighDimCLTRate SupremumGaussianApprox StrassenCoupling SupremumCoupling
open scoped ENNReal NNReal

/-! ### An entropy integral with polynomial packing numbers -/

/-- `log (1 + K x^c) ≤ log (1 + K) + c log x` for `x ≥ 1`. -/
lemma log_one_add_mul_rpow_le {K c x : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hx : 1 ≤ x) :
    Real.log (1 + K * x ^ c) ≤ Real.log (1 + K) + c * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hxc : 1 ≤ x ^ c := Real.one_le_rpow hx hc
  have h1 : 1 + K * x ^ c ≤ (1 + K) * x ^ c := by nlinarith
  calc Real.log (1 + K * x ^ c) ≤ Real.log ((1 + K) * x ^ c) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log (1 + K) + c * Real.log x := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0]

/-- The pointwise bound behind `setLIntegral_youngInv_psiExp_two_le_log`: for `0 < u ≤ θ ≤ s`,
`√(log (1 + K (s/u)^c)) ≤ √(log (1 + K)) + √(c log (s/θ)) + √c √θ u^{-1/2}`. -/
lemma sqrt_log_one_add_mul_div_rpow_le {K c s θ u : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hu : 0 < u)
    (huθ : u ≤ θ) (hθs : θ ≤ s) :
    Real.sqrt (Real.log (1 + K * (s / u) ^ c)) ≤
      Real.sqrt (Real.log (1 + K)) + Real.sqrt (c * Real.log (s / θ)) +
        Real.sqrt c * Real.sqrt θ * u ^ (-(1 / 2 : ℝ)) := by
  have hθ : 0 < θ := lt_of_lt_of_le hu huθ
  have hs : 0 < s := lt_of_lt_of_le hθ hθs
  have hsu : 1 ≤ s / u := by rw [le_div_iff₀ hu]; linarith
  have hsθ : 1 ≤ s / θ := by rw [le_div_iff₀ hθ]; linarith
  have hL0 : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  have hl0 : 0 ≤ Real.log (s / θ) := Real.log_nonneg hsθ
  have hsplit : Real.log (s / u) = Real.log (s / θ) + Real.log (θ / u) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hθu : Real.log (θ / u) ≤ θ / u := by
    have := Real.log_le_sub_one_of_pos (show 0 < θ / u by positivity)
    linarith
  have hmain : Real.log (1 + K * (s / u) ^ c) ≤
      Real.log (1 + K) + c * Real.log (s / θ) + c * (θ / u) := by
    have := log_one_add_mul_rpow_le hK hc hsu
    rw [hsplit] at this
    nlinarith
  have hrw : Real.sqrt c * Real.sqrt θ * u ^ (-(1 / 2 : ℝ)) = Real.sqrt (c * (θ / u)) := by
    rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul hc, Real.sqrt_div' _ hu.le]
    ring
  rw [hrw]
  set a := Real.sqrt (Real.log (1 + K))
  set b := Real.sqrt (c * Real.log (s / θ))
  set d := Real.sqrt (c * (θ / u))
  have ha := Real.sq_sqrt hL0
  have hb := Real.sq_sqrt (mul_nonneg hc hl0)
  have hd := Real.sq_sqrt (show 0 ≤ c * (θ / u) by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg ha0 hb0, mul_nonneg ha0 hd0, mul_nonneg hb0 hd0]

/-- **Entropy integral for polynomial packing numbers.** If `D` satisfies
`D(u) ≤ K (s/u)^c` for `0 < u ≤ s`, then for `0 < θ ≤ s`
`∫₀^θ ψ₂⁻¹(D(u)) du ≤ θ (√(log (1 + K)) + √(c log (s/θ)) + 2 √c)`, with
`ψ₂⁻¹(m) = √(log (1 + m))`. This is the order `θ √(log (1/θ))` of the remark of van der Vaart
and Wellner (2023), §2.14.1, p. 330, for VC classes, used in [CCK14], Corollary 2.2, and [CCK16],
Step 2 of the proof of Theorem 2.1, in the form `J(θ) ≲ θ √(v log (A/θ))`. -/
theorem setLIntegral_youngInv_psiExp_two_le_log {D : ℝ → ℝ≥0∞} {K c s θ : ℝ} (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hθ : 0 < θ) (hθs : θ ≤ s)
    (hD : ∀ u : ℝ, 0 < u → u ≤ s → D u ≤ ENNReal.ofReal (K * (s / u) ^ c)) :
    ∫⁻ u in Ioc (0 : ℝ) θ, youngInv (psiExp 2) (D u) ≤
      ENNReal.ofReal (θ * (Real.sqrt (Real.log (1 + K)) + Real.sqrt (c * Real.log (s / θ)) +
        2 * Real.sqrt c)) := by
  set a := Real.sqrt (Real.log (1 + K)) + Real.sqrt (c * Real.log (s / θ))
  set b := Real.sqrt c * Real.sqrt θ
  have hpt : ∀ u ∈ Ioc (0 : ℝ) θ, youngInv (psiExp 2) (D u) ≤
      ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) := by
    intro u hu
    have hs : 0 < s / u := div_pos (hθ.trans_le hθs) hu.1
    have hb0 : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have ha0 : 0 ≤ a := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine (youngInv_mono _ (hD u hu.1 (hu.2.trans hθs))).trans ?_
    rw [youngInv_psiExp one_le_two ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hK (Real.rpow_nonneg hs.le _)), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul hb0,
      ← ENNReal.ofReal_add ha0 (mul_nonneg hb0 (Real.rpow_nonneg hu.1.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := sqrt_log_one_add_mul_div_rpow_le hK hc hu.1 hu.2 hθs
    linarith
  calc ∫⁻ u in Ioc (0 : ℝ) θ, youngInv (psiExp 2) (D u)
      ≤ ∫⁻ u in Ioc (0 : ℝ) θ,
          ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal a * ENNReal.ofReal θ +
          ENNReal.ofReal b * ENNReal.ofReal (2 * Real.sqrt θ) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow_neg_half hθ.le]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
        simp only [a, b]
        linear_combination (2 * Real.sqrt c) * this

/-! ### VC-type classes -/

section VCType

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **VC-type classes** ([CCK14], Definition 2.1, p. 1572; [CCK16], Definition 2.1, p. 3635),
in the library's packing form: for every empirical measure `Q = ℙ_y` with `‖F‖_{Q,2} > 0` and
every `0 < ε ≤ 1`, `D(ε ‖F‖_{Q,2}, 𝓕, L₂(Q)) ≤ (A/ε)^v`.

[CCK14] bound the covering numbers `N` over all finitely discrete `Q`. A VC-type class in their
sense with constants `(A, v)` is VC-type here with `(2A, v)`: this uses only `D(ε) ≤ N(ε/2)`
(and that empirical measures are finitely discrete). Empirical measures are the finitely
discrete probability measures with rational weights, the family over which the library's
`uniformEntropyIntegral` takes its supremum. Unlike [CCK14], the definition does not require
the class or the envelope to be measurable (nor bounded); theorems that need measurability
assume it separately. -/
def IsVCType (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (A v : ℝ) : Prop :=
  ∀ (n : ℕ) (y : Fin n → 𝒳), eLpNorm F 2 (empiricalMeasure y) ≠ 0 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (lpPackingNumber 2 (empiricalMeasure y)
      ((ε * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) 𝓕 : ℝ≥0∞) ≤
      ENNReal.ofReal ((A / ε) ^ v)

lemma IsVCType.mono {𝓕 𝓖 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {A v : ℝ} (h : IsVCType 𝓖 F A v)
    (hsub : 𝓕 ⊆ 𝓖) : IsVCType 𝓕 F A v :=
  fun n y hy ε h0 h1 => (ENat.toENNReal_le.2 (lpPackingNumber_mono hsub)).trans (h n y hy ε h0 h1)

/-- **Uniform entropy integral of a VC-type class**: for `0 < θ ≤ 1`,
`J(θ, 𝓕 | F) ≤ θ (√(log (1 + A^v)) + √(v log (1/θ)) + 2 √v)`, the order `θ √(v log (A/θ))`
used in [CCK14], Corollary 2.2, and [CCK16], Theorem 2.1 (`J` is the library's
`uniformEntropyIntegral`). -/
theorem uniformEntropyIntegral_le_of_isVCType {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {A v : ℝ}
    (h : IsVCType 𝓕 F A v) (hA : 0 ≤ A) (hv : 0 ≤ v) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    uniformEntropyIntegral 𝓕 F θ ≤ ENNReal.ofReal (θ * (Real.sqrt (Real.log (1 + A ^ v)) +
      Real.sqrt (v * Real.log (1 / θ)) + 2 * Real.sqrt v)) := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  unfold sampleEntropyIntegral
  refine setLIntegral_youngInv_psiExp_two_le_log (Real.rpow_nonneg hA _) hv hθ0 hθ1
    fun u hu0 hu1 => (h n y hy u hu0 hu1).trans (le_of_eq ?_)
  congr 1
  rw [Real.div_rpow hA hu0.le, Real.div_rpow zero_le_one hu0.le, Real.one_rpow]
  ring

/-- The class of half-differences `{(f − g)/2 : f, g ∈ 𝓕}`; it contains the modulus classes
`{(f − g)/2 : e_P(f, g) < δ ‖F‖_{P,2}}` of [CCK14], p. 1569, and has envelope `F` when `𝓕`
has envelope `F`. -/
def halfDiffClass (𝓕 : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  {h | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, h = fun x => (f x - g x) / 2}

/-- Packing numbers of the half-differences: `D(2ρ, {(f − g)/2}, L₂(Q)) ≤ M²` whenever
`D(ρ, 𝓕, L₂(Q)) ≤ M` (a `ρ`-net `S` of `𝓕` gives the `ρ`-net `{(g − g')/2 : g, g' ∈ S}`). -/
theorem lpPackingNumber_halfDiffClass_le {Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {ρ : ℝ≥0∞}
    {M : ℕ} (h : lpPackingNumber 2 Q ρ 𝓕 ≤ M) :
    lpPackingNumber 2 Q (2 * ρ) (halfDiffClass 𝓕) ≤ ((M ^ 2 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨S, hS, hcard, hnet⟩ := exists_finset_net_of_lpPackingNumber_le h
  set N : Finset (𝒳 → ℝ) := (S ×ˢ S).image fun q => fun x => (q.1 x - q.2 x) / 2
  refine (lpPackingNumber_two_mul_le_card one_le_two (N := N) ?_).trans ?_
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨f', hf'S, hff'⟩ := hnet f hf
    obtain ⟨g', hg'S, hgg'⟩ := hnet g hg
    refine ⟨fun x => (f' x - g' x) / 2,
      Finset.mem_image.2 ⟨(f', g'), Finset.mem_product.2 ⟨hf'S, hg'S⟩, rfl⟩, ?_⟩
    have heq : ((fun x => (f x - g x) / 2) - fun x => (f' x - g' x) / 2) =
        (1 / 2 : ℝ) • ((f - f') - (g - g')) := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h1 : eLpNorm ((f - f') - (g - g')) 2 Q ≤ ρ + ρ :=
      (eLpNorm_sub_le one_le_two).trans (add_le_add hff' hgg')
    have h2 : ‖(1 / 2 : ℝ)‖ₑ * 2 = 1 := by
      rw [Real.eNorm_eq_ofReal (by norm_num), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [heq, eLpNorm_const_smul]
    calc ‖(1 / 2 : ℝ)‖ₑ * eLpNorm ((f - f') - (g - g')) 2 Q ≤ ‖(1 / 2 : ℝ)‖ₑ * (ρ + ρ) := by
          gcongr
      _ = ρ := by rw [← two_mul, ← mul_assoc, h2, one_mul]
  · have : N.card ≤ M ^ 2 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, sq]
      exact Nat.mul_le_mul hcard hcard
    exact_mod_cast this

/-- **Half-differences of a VC-type class are VC-type**: if `𝓕` is VC-type with envelope `F`
and constants `(A, v)`, then `{(f − g)/2 : f, g ∈ 𝓕}` is VC-type with envelope `F` and
constants `(2A, 2v)` (cf. the bound `N(𝓕_δ) ≤ N²(𝓕, ·/2)` in [CCK16], Step 2 of the proof of
Theorem 2.1, p. 3640). -/
theorem IsVCType.halfDiffClass {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {A v : ℝ}
    (h : IsVCType 𝓕 F A v) (hA : 0 ≤ A) : IsVCType (halfDiffClass 𝓕) F (2 * A) (2 * v) := by
  intro n y hy ε hε0 hε1
  set Q := empiricalMeasure y
  set a := (eLpNorm F 2 Q).toReal
  have h1 := h n y hy (ε / 2) (by positivity) (by linarith)
  set D := lpPackingNumber 2 Q ((ε / 2 * a).toNNReal : ℝ≥0∞) 𝓕 with hDdef
  have hDtop : D ≠ ⊤ := by
    intro hD
    rw [hD, ENat.toENNReal_top] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
  have hM : D ≤ (D.toNat : ℕ∞) := (ENat.natCast_toNat hDtop).ge
  have key := lpPackingNumber_halfDiffClass_le hM
  have hrad : 2 * ((ε / 2 * a).toNNReal : ℝ≥0∞) = ((ε * a).toNNReal : ℝ≥0∞) := by
    change 2 * ENNReal.ofReal (ε / 2 * a) = ENNReal.ofReal (ε * a)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
  rw [hrad] at key
  have hD' : ((D.toNat : ℕ∞) : ℝ≥0∞) = (D : ℝ≥0∞) := by rw [ENat.natCast_toNat hDtop]
  have hx0 : 0 ≤ (A / (ε / 2)) ^ v := Real.rpow_nonneg (by positivity) _
  calc (lpPackingNumber 2 Q ((ε * a).toNNReal : ℝ≥0∞) (SupremumCoupling.halfDiffClass 𝓕) : ℝ≥0∞)
      ≤ ((((D.toNat ^ 2 : ℕ) : ℕ∞)) : ℝ≥0∞) := ENat.toENNReal_le.2 key
    _ = ((D.toNat : ℕ∞) : ℝ≥0∞) ^ 2 := by push_cast; rfl
    _ = (D : ℝ≥0∞) ^ 2 := by rw [hD']
    _ ≤ ENNReal.ofReal ((A / (ε / 2)) ^ v) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((2 * A / ε) ^ (2 * v)) := by
        rw [← ENNReal.ofReal_pow hx0, mul_comm 2 v, Real.rpow_mul (by positivity),
          Real.rpow_two]
        congr 3
        field_simp

/-- **VC-subgraph classes are VC-type** (the remark after [CCK14], Definition 2.1, p. 1572):
for every `V` there are constants `A, v > 0` such that every class of measurable functions
whose subgraphs shatter no set of more than `V` points, with a measurable envelope `F ≥ 0`, is
VC-type with constants `(A, v)` (from the library's Theorem 2.6.7,
`exists_lpPackingNumber_le_of_vcSubgraph`, exponent `v = 2(V + 1)`). -/
theorem exists_isVCType_of_vcSubgraph (V : ℕ) :
    ∃ A v : ℝ, 0 < A ∧ 0 < v ∧ ∀ {α : Type*} [MeasurableSpace α] (𝓕 : Set (α → ℝ))
      (F : α → ℝ), Measurable F → (∀ x, 0 ≤ F x) → (∀ f ∈ 𝓕, Measurable f) →
      (∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) →
      (∀ s : Finset (α × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) → IsVCType 𝓕 F A v := by
  obtain ⟨K, hK0, hK⟩ := exists_lpPackingNumber_le_of_vcSubgraph V one_pos (r := 2) one_le_two
  set c : ℝ := 2 * (V + 1) with hcdef
  have hc : 0 < c := by positivity
  refine ⟨2 * K ^ c⁻¹, c, by positivity, hc, fun {α} _ 𝓕 F hF hF0 h𝓕m h𝓕F hV => ?_⟩
  intro n y hy ε hε0 hε1
  set Q := empiricalMeasure y
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q, empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hint : Integrable (fun x => F x ^ (2 : ℝ)) Q :=
    integrable_empiricalMeasure y (hF.pow_const _)
  have hmem : MemLp F 2 Q := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
    (by simpa [Real.rpow_two] using hint)
  have hceq : eLpNorm F 2 Q = ENNReal.ofReal ((∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) := by
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hF0 _), one_div]
  have hI0 : 0 ≤ ∫ x, F x ^ (2 : ℝ) ∂Q :=
    integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  have hIpos : 0 < ∫ x, F x ^ (2 : ℝ) ∂Q := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hy
      rw [hceq, ← h, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
  have hctr : (eLpNorm F 2 Q).toReal = (∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := by
    rw [hceq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  have h := hK Q 𝓕 F hF hF0 h𝓕m h𝓕F hV hint hIpos (ε / 2) (by positivity) (by linarith)
  simp only [ENNReal.ofReal_ofNat] at h
  have hanti : lpPackingNumber 2 Q ((ε * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕 ≤
      lpPackingNumber 2 Q (ENNReal.ofReal (ε / 2 * (∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ))) 𝓕 := by
    refine lpPackingNumber_anti (ENNReal.ofReal_le_ofReal ?_)
    rw [hctr]
    have : 0 ≤ (∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hI0 _
    nlinarith
  refine (ENat.toENNReal_le.2 hanti).trans (h.trans (le_of_eq ?_))
  congr 1
  rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ 2 * K ^ c⁻¹) hε0.le,
    Real.mul_rpow (by norm_num) (by positivity), Real.rpow_inv_rpow hK0.le hc.ne', one_div,
    Real.inv_rpow (by positivity), Real.div_rpow hε0.le (by norm_num)]
  field_simp

end VCType

/-! ### The modulus of a sub-Gaussian process (Dudley) -/

section GaussianModulus

universe u v

/-- The universal constant of the library's Dudley bound for separable sub-Gaussian processes
(Corollary 2.2.9 of van der Vaart and Wellner 2023, p. 152,
`exists_lintegral_iSup_le_of_isSubGaussianProcess`); its value is not computed. -/
noncomputable def subGaussianConst : ℝ≥0 :=
  Classical.choose exists_lintegral_iSup_le_of_isSubGaussianProcess.{u, v}

/-- **Dudley bound for the discretization modulus of a sub-Gaussian process** (the bound on
`E ‖G_P‖_{𝓕_δ}` in [CCK16], Step 2 of the proof of Theorem 2.1, p. 3640, by Dudley's
inequality, [CCK14] (3) for the Gaussian part of `φₙ(δ)`): let `G` be a process indexed by a
countable pseudo-extended-metric space `T`, sub-Gaussian for its metric (as a centered Gaussian
process is for its standard-deviation metric), and `τ : Fin p → T` with projection `pr` an
`η`-net, `d(t, τ (pr t)) ≤ η`. Then
`E sup_t |G t − G (τ (pr t))| ≤ K ∫₀^η ψ₂⁻¹(D(ε, T)) dε`, `K = subGaussianConst`.

Deviations: any sub-Gaussian process (not only Gaussian); `T` countable (the separability
hypothesis of Theorem 2.2.4 is then automatic; [CCK14] work with pointwise measurable classes,
(A1), which reduce to a countable subclass); packing numbers `D` and `ψ₂⁻¹(m) = √(log (1 + m))`
in place of covering numbers and `√(log N)`; the expectation is a lower integral. -/
theorem lintegral_netModulus_le_of_isSubGaussianProcess {Ω' : Type u} [MeasurableSpace Ω']
    (Q : Measure Ω') [IsProbabilityMeasure Q] {T : Type v} [PseudoEMetricSpace T] [Countable T]
    {G : Ω' → T → ℝ} (hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q)
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q) {p : ℕ} {τ : Fin p → T}
    {pr : T → Fin p} {η : ℝ≥0} (hη : 0 < η) (hnet : ∀ t, edist t (τ (pr t)) ≤ η) :
    ∫⁻ ω', ⨆ t, ‖G ω' t - G ω' (τ (pr t))‖ₑ ∂Q ≤
      subGaussianConst.{u, v} * coveringIntegral (psiExp 2) (univ : Set T) η := by
  have hK := @Classical.choose_spec _ _ exists_lintegral_iSup_le_of_isSubGaussianProcess.{u, v}
  have hsep : ∀ δ : ℝ≥0∞, (fun ω' => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ),
      ‖G ω' s - G ω' t‖ₑ) ≤ᵐ[Q] fun ω' => ⨆ s ∈ (univ : Set T), ⨆ t ∈ (univ : Set T),
        ⨆ (_ : edist s t < δ), ‖G ω' s - G ω' t‖ₑ := fun δ =>
    Filter.Eventually.of_forall fun ω' => iSup_le fun s => le_iSup₂_of_le s (mem_univ s)
      (iSup_le fun t => le_iSup₂_of_le t (mem_univ t) le_rfl)
  have h := hK Q (fun t ω' => G ω' t) hGm hsg univ countable_univ hsep η hη
  refine le_trans (lintegral_mono fun ω' => ?_) h
  exact iSup_le fun t => le_iSup_of_le t (le_iSup_of_le (τ (pr t))
    (le_iSup_of_le (hnet t) le_rfl))

/-- **Markov form of the Gaussian discretization bound** (the Gaussian part of `φₙ(δ)` as
defined in [CCK14], (3), p. 1569, entering through Markov's inequality, where [CCK14],
Theorem 2.1, uses Theorem 5.1): with the hypotheses of
`lintegral_netModulus_le_of_isSubGaussianProcess`,
sample paths with bounded increments along the net (`D' < ∞` everywhere), and
`∫₀^η ψ₂⁻¹(D(ε, T)) dε ≤ I`, the modulus `D' = sup_t |G t − G (τ (pr t))|` satisfies
`Q(D' > r) ≤ K I / r` for every `r > 0`.

[CCK16], Step 2, p. 3640, uses the Borell–Sudakov–Tsirel'son inequality instead of Markov's
inequality: for Gaussian `G` it gives a Gaussian tail beyond `E D'` (probability at most
`2/n` at a deviation of order `σ √(log n)`, `σ² = sup Var`), where the Markov bound here is
only of order `E D'/r`. The Borell form is
`SupremumCoupling.measureReal_netModulus_gt_le_of_isGaussianProcess`.

Non-vacuity: `rademacher_netModulus_gt_le` (the Rademacher process on a finite set, whose
increments are bounded, so `hfin` holds) satisfies every hypothesis. -/
theorem measureReal_netModulus_gt_le_of_isSubGaussianProcess {Ω' : Type u} [MeasurableSpace Ω']
    (Q : Measure Ω') [IsProbabilityMeasure Q] {T : Type v} [PseudoEMetricSpace T] [Countable T]
    {G : Ω' → T → ℝ} (hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q)
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q) {p : ℕ} {τ : Fin p → T}
    {pr : T → Fin p} {η : ℝ≥0} (hη : 0 < η) (hnet : ∀ t, edist t (τ (pr t)) ≤ η)
    (hfin : ∀ ω', (⨆ t, ‖G ω' t - G ω' (τ (pr t))‖ₑ) ≠ ⊤) {I : ℝ} (hI0 : 0 ≤ I)
    (hI : coveringIntegral (psiExp 2) (univ : Set T) η ≤ ENNReal.ofReal I) {r : ℝ}
    (hr : 0 < r) :
    Q.real {ω' | r < (⨆ t, ‖G ω' t - G ω' (τ (pr t))‖ₑ).toReal} ≤
      subGaussianConst.{u, v} * I / r := by
  set X : Ω' → ℝ≥0∞ := fun ω' => ⨆ t, ‖G ω' t - G ω' (τ (pr t))‖ₑ with hX
  have hXm : AEMeasurable X Q :=
    AEMeasurable.iSup fun t => ((hGm t).sub (hGm (τ (pr t)))).eNorm
  have hsub : {ω' | r < (X ω').toReal} ⊆ {ω' | ENNReal.ofReal r ≤ X ω'} := by
    intro ω' (h : r < (X ω').toReal)
    show ENNReal.ofReal r ≤ X ω'
    rw [← ENNReal.ofReal_toReal (show X ω' ≠ ⊤ from hfin ω')]
    exact ENNReal.ofReal_le_ofReal h.le
  have hE := lintegral_netModulus_le_of_isSubGaussianProcess Q hGm hsg hη hnet
  have hmk := meas_ge_le_lintegral_div hXm (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
  have hbound : Q {ω' | r < (X ω').toReal} ≤ ENNReal.ofReal (subGaussianConst.{u, v} * I / r) := by
    calc Q {ω' | r < (X ω').toReal} ≤ Q {ω' | ENNReal.ofReal r ≤ X ω'} := measure_mono hsub
      _ ≤ (∫⁻ ω', X ω' ∂Q) / ENNReal.ofReal r := hmk
      _ ≤ (subGaussianConst.{u, v} * ENNReal.ofReal I) / ENNReal.ofReal r := by
          gcongr
          exact hE.trans (by gcongr)
      _ = ENNReal.ofReal (subGaussianConst.{u, v} * I / r) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_div_of_pos hr]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound

/-- **Entropy integral under polynomial packing numbers of the index set**: if
`D(u, T) ≤ K (σ/u)^c` for `0 < u ≤ σ` (the VC-type bound `N(𝓕, e_P, ε b) ≤ (4A/ε)^v` of
[CCK16], p. 3639, in packing form, with `σ = b`), then for `0 < η ≤ σ`
`∫₀^η ψ₂⁻¹(D(ε, T)) dε ≤ η (√(log (1 + K)) + √(c log (σ/η)) + 2 √c)`. -/
theorem coveringIntegral_le_of_packingNumber_le {T : Type*} [PseudoEMetricSpace T]
    {K c σ : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) {η : ℝ≥0} (hη : 0 < η) (hησ : (η : ℝ) ≤ σ)
    (hD : ∀ u : ℝ, 0 < u → u ≤ σ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K * (σ / u) ^ c)) :
    coveringIntegral (psiExp 2) (univ : Set T) η ≤
      ENNReal.ofReal (η * (Real.sqrt (Real.log (1 + K)) + Real.sqrt (c * Real.log (σ / η)) +
        2 * Real.sqrt c)) :=
  setLIntegral_youngInv_psiExp_two_le_log hK hc (by exact_mod_cast hη) hησ hD

end GaussianModulus

/-! ### The modulus of the empirical process (uniform entropy) -/

section EmpiricalModulus

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

/-- The **modulus class** of a net `τ : Fin p → T` with projection `pr`:
`{(f t − f (τ (pr t)))/2 : t ∈ T}`. Under `‖f t − f (τ (pr t))‖_{P,2} ≤ δ ‖F‖_{P,2}` it is a
subclass of (one half of) the class `𝓕_δ = {f − g : e_P(f, g) < δ ‖F‖_{P,2}}` of [CCK14],
p. 1569, and the discretization modulus `sup_t |𝔾ₙ f_t − 𝔾ₙ f_{τ (pr t)}|` is twice the
supremum of `|𝔾ₙ|` over it. -/
noncomputable def netModulusClass (f : T → S → ℝ) (τ : Fin p → T) (pr : T → Fin p) : Set (S → ℝ) :=
  range fun t x => (f t x - f (τ (pr t)) x) / 2

omit [MeasurableSpace S] in
lemma netModulusClass_subset_halfDiffClass (f : T → S → ℝ) (τ : Fin p → T) (pr : T → Fin p) :
    netModulusClass f τ pr ⊆ halfDiffClass (range f) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨f t, mem_range_self t, f (τ (pr t)), mem_range_self _, rfl⟩

omit [MeasurableSpace S] in
lemma abs_half_sub_le {f : T → S → ℝ} {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) (t s : T)
    (x : S) : |(f t x - f s x) / 2| ≤ F x := by
  rw [abs_div, abs_two]
  have := abs_sub (f t x) (f s x)
  linarith [hfF t x, hfF s x]

lemma netModulusClass_measurable {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {τ : Fin p → T} {pr : T → Fin p} : ∀ g ∈ netModulusClass f τ pr, Measurable g := by
  rintro _ ⟨t, rfl⟩
  exact ((hfm t).sub (hfm (τ (pr t)))).div_const 2

omit [MeasurableSpace S] in
lemma netModulusClass_envelope {f : T → S → ℝ} {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x)
    {τ : Fin p → T} {pr : T → Fin p} : ∀ g ∈ netModulusClass f τ pr, ∀ x, |g x| ≤ F x := by
  rintro _ ⟨t, rfl⟩ x
  exact abs_half_sub_le hfF t _ x

/-- `‖ℙₙ − P‖_𝓗 ≤ 2` for a class of measurable functions bounded by `1`. -/
lemma empiricalSup_le_two [IsProbabilityMeasure μ] {𝓗 : Set (S → ℝ)}
    (hb : ∀ h ∈ 𝓗, ∀ x, |h x| ≤ 1) (hn : 0 < n) (y : Fin n → S) :
    empiricalSup μ 𝓗 n y ≤ 2 := by
  refine iSup₂_le fun h hh => ?_
  have hint : |∫ x, h x ∂μ| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := h) (C := 1)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb h hh x)
    simpa using this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : |(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ x, h x ∂μ)| ≤ 2 := by
    rw [abs_mul, abs_inv, Nat.abs_cast]
    have h2 : |∑ i, (h (y i) - ∫ x, h x ∂μ)| ≤ ∑ _i : Fin n, (2 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (abs_sub _ _).trans (by linarith [hb h hh (y i)]))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    calc (n : ℝ)⁻¹ * |∑ i, (h (y i) - ∫ x, h x ∂μ)| ≤ (n : ℝ)⁻¹ * (n * 2) := by gcongr
      _ = 2 := by field_simp
  rw [Real.eNorm_eq_ofReal_abs]
  calc ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ x, h x ∂μ)| ≤ ENNReal.ofReal 2 :=
        ENNReal.ofReal_le_ofReal hsum
    _ = 2 := by norm_num

/-- **The discretization modulus of the empirical process.** On the canonical product space
`(Sⁿ, μⁿ)` with coordinates `ξᵢ(y) = yᵢ`, for a class with envelope `|f t| ≤ F ≤ 1`, the
increments of `𝔾ₙ = centeredEmpProc` along a net are bounded by twice `√n ‖ℙₙ − P‖` over the
modulus class: `|𝔾ₙ f_t − 𝔾ₙ f_{τ (pr t)}| ≤ 2 √n ‖ℙₙ − P‖_{netModulusClass}` (finite). -/
lemma abs_centeredEmpProc_sub_le [IsProbabilityMeasure μ] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x)
    (hF1 : ∀ x, |F x| ≤ 1) {τ : Fin p → T} {pr : T → Fin p} (hn : 0 < n) (y : Fin n → S)
    (t : T) :
    |centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y -
        centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f (τ (pr t)) y| ≤
      2 * √(n : ℝ) * (empiricalSup μ (netModulusClass f τ pr) n y).toReal := by
  set s := τ (pr t)
  set h : S → ℝ := fun x => (f t x - f s x) / 2 with hdef
  have hb1 : ∀ g ∈ netModulusClass f τ pr, ∀ x, |g x| ≤ 1 := fun g hg x =>
    (netModulusClass_envelope hfF g hg x).trans ((le_abs_self _).trans (hF1 x))
  have hfb : ∀ t' x, ‖f t' x‖ ≤ 1 := fun t' x => by
    rw [Real.norm_eq_abs]; exact (hfF t' x).trans ((le_abs_self _).trans (hF1 x))
  have hint : ∀ t', Integrable (f t') μ := fun t' =>
    Integrable.of_bound (hfm t').aestronglyMeasurable 1 (ae_of_all _ (hfb t'))
  have hinth : ∫ x, h x ∂μ = ((∫ x, f t x ∂μ) - ∫ x, f s x ∂μ) / 2 := by
    rw [hdef, integral_div, integral_sub (hint t) (hint s)]
  have hG : ∀ t', centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t' y =
      (√(n : ℝ))⁻¹ * ∑ i, (f t' (y i) - ∫ x, f t' x ∂μ) := by
    intro t'
    unfold centeredEmpProc
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_comp_eval (hfm t').aestronglyMeasurable]
  set m := (n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ x, h x ∂μ) with hm
  have hsqrt : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hninv : (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hsum : ∑ i, (h (y i) - ∫ x, h x ∂μ) = (∑ i, (f t (y i) - ∫ x, f t x ∂μ) -
      ∑ i, (f s (y i) - ∫ x, f s x ∂μ)) / 2 := by
    rw [hinth, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hdef]
    ring
  have hid : centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y -
      centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f s y =
      2 * √(n : ℝ) * m := by
    rw [hG, hG, hm, hsum, hninv]
    field_simp
  have hmem : h ∈ netModulusClass f τ pr := ⟨t, rfl⟩
  have hle : ‖m‖ₑ ≤ empiricalSup μ (netModulusClass f τ pr) n y :=
    le_iSup₂_of_le (f := fun g (_ : g ∈ netModulusClass f τ pr) =>
      ‖(n : ℝ)⁻¹ * ∑ i, (g (y i) - ∫ x, g x ∂μ)‖ₑ) h hmem le_rfl
  have hne : empiricalSup μ (netModulusClass f τ pr) n y ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) (empiricalSup_le_two hb1 hn y)
  have habs : |m| ≤ (empiricalSup μ (netModulusClass f τ pr) n y).toReal := by
    have := ENNReal.toReal_mono hne hle
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at this
  rw [hid, abs_mul, abs_of_nonneg (by positivity)]
  gcongr

/-- **[CCK14], Lemma 2.2, first display (bound on the empirical part of `φₙ(δ)`), for a net**,
from the library's Theorem 2.14.2 (`lintegral_empiricalSup_le_of_uniformEntropy_variance`):
let `(S, μ)` be a probability space, `T` countable, `f : T → S → ℝ` measurable with a
measurable envelope `|f t| ≤ F ≤ 1`, `‖F‖_{μ,2} > 0`, and `τ : Fin p → T` with projection `pr`
satisfying `‖f t − f (τ (pr t))‖_{μ,2} ≤ δ ‖F‖_{μ,2}`, `δ > 0`. Then on `(Sⁿ, μⁿ)`, `n ≥ 1`,
`E √n ‖ℙₙ − μ‖_𝓜 ≤ 4 Φ (1 + 8 Φ / ((δ/2)² √n ‖F‖_{μ,2})) ‖F‖_{μ,2}`,
`Φ = δ/2 + K J(δ, 𝓜 | F)`, for the modulus class `𝓜 = netModulusClass f τ pr`
(so `E sup_t |𝔾ₙ f_t − 𝔾ₙ f_{τ (pr t)}|` is at most twice this, by
`abs_centeredEmpProc_sub_le`). `K = rademacherConst`.

[CCK14], Lemma 2.2, states `φₙ(δ) ≲ J(δ) ‖F‖_{P,2} + J²(δ) ‖M‖₂ / (δ² √n)` for the whole
class `𝓕_δ`, with `J = J(·, 𝓕, F)` and an unbounded envelope `F ∈ L²`; here the envelope is
bounded by `1` (so `M ≤ 1`), the class is the modulus class of a fixed net (enough for the
coupling of `SupremumCoupling.measureReal_shiftedSup_mem_le`), `T` is countable in place of (A1),
and `J` is that of the modulus class (bounded through `𝓕` for VC-type classes in
`lintegral_netModulus_le_of_isVCType`).

Non-vacuity: `netModulus_const_example` (a one-function class) satisfies every hypothesis; its
left side is `0`, so the example only shows the hypotheses are consistent. No example with a
nontrivial left side is given. -/
theorem lintegral_netModulus_le_of_uniformEntropy [IsProbabilityMeasure μ] [Countable T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) (hF0 : eLpNorm F 2 μ ≠ 0)
    {τ : Fin p → T} {pr : T → Fin p} {δ : ℝ} (hδ : 0 < δ)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup μ (netModulusClass f τ pr) n y
        ∂(Measure.pi fun _ : Fin n => μ) ≤
      4 * (ENNReal.ofReal (δ / 2) + rademacherConst *
          uniformEntropyIntegral (netModulusClass f τ pr) F δ) *
        (1 + 8 * (ENNReal.ofReal (δ / 2) + rademacherConst *
            uniformEntropyIntegral (netModulusClass f τ pr) F δ) /
          (ENNReal.ofReal ((δ / 2) ^ 2 * √(n : ℝ)) * eLpNorm F 2 μ)) * eLpNorm F 2 μ := by
  have hvar : ∀ g ∈ netModulusClass f τ pr,
      eLpNorm g 2 μ ≤ ENNReal.ofReal (δ / 2) * eLpNorm F 2 μ := by
    rintro _ ⟨t, rfl⟩
    show eLpNorm (fun x => (f t x - f (τ (pr t)) x) / 2) 2 μ ≤ _
    have heq : (fun x => (f t x - f (τ (pr t)) x) / 2) =
        (1 / 2 : ℝ) • (f t - f (τ (pr t))) := by
      funext x
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [heq, eLpNorm_const_smul]
    calc ‖(1 / 2 : ℝ)‖ₑ * eLpNorm (f t - f (τ (pr t))) 2 μ ≤
          ‖(1 / 2 : ℝ)‖ₑ * (ENNReal.ofReal δ * eLpNorm F 2 μ) := by gcongr; exact hnet t
      _ = ENNReal.ofReal (δ / 2) * eLpNorm F 2 μ := by
          rw [Real.eNorm_eq_ofReal (by norm_num), ← mul_assoc,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 2
          ring
  have h := lintegral_empiricalSup_le_of_uniformEntropy_variance μ (countable_range _)
    (netModulusClass_measurable hfm) hFm (netModulusClass_envelope hfF) hF1 hF0 (half_pos hδ)
    hvar hn
  rwa [show 2 * (δ / 2) = δ by ring] at h

/-- The VC entropy bound `θ (√(log (1 + A^v)) + √(v log (1/θ)) + 2 √v)` on `J(θ, 𝓕 | F)`
(`uniformEntropyIntegral_le_of_isVCType`). -/
noncomputable def vcEntropyBound (A v θ : ℝ) : ℝ :=
  θ * (Real.sqrt (Real.log (1 + A ^ v)) + Real.sqrt (v * Real.log (1 / θ)) + 2 * Real.sqrt v)

lemma vcEntropyBound_nonneg (A v : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ vcEntropyBound A v θ := by
  unfold vcEntropyBound
  positivity

/-- `Φ(δ) = δ/2 + K J(δ)` with `J` replaced by the VC entropy bound of the half-difference
class (constants `(2A, 2v)`). -/
noncomputable def vcModulusPhi (A v δ : ℝ) : ℝ :=
  δ / 2 + rademacherConst * vcEntropyBound (2 * A) (2 * v) δ

/-- The explicit bound `4 Φ (1 + 8 Φ / ((δ/2)² √n a)) a` on `E √n ‖ℙₙ − P‖` over the modulus
class of a VC-type class, `a = ‖F‖_{P,2}`. -/
noncomputable def vcModulusBound (A v δ a : ℝ) (n : ℕ) : ℝ :=
  4 * vcModulusPhi A v δ * (1 + 8 * vcModulusPhi A v δ / ((δ / 2) ^ 2 * √(n : ℝ) * a)) * a

lemma vcModulusPhi_nonneg (A v : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ vcModulusPhi A v δ := by
  unfold vcModulusPhi
  have := vcEntropyBound_nonneg (2 * A) (2 * v) hδ
  positivity

lemma vcModulusBound_nonneg (A v : ℝ) {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ vcModulusBound A v δ a n := by
  unfold vcModulusBound
  have := vcModulusPhi_nonneg A v hδ
  positivity

/-- Conversion of the bound of Theorem 2.14.2 to real numbers. -/
lemma four_mul_one_add_div_mul_le_ofReal {Φ : ℝ≥0∞} {φ d a : ℝ} (hφ : 0 ≤ φ) (hd : 0 < d)
    (ha : 0 < a)
    (hΦ : Φ ≤ ENNReal.ofReal φ) :
    4 * Φ * (1 + 8 * Φ / (ENNReal.ofReal d * ENNReal.ofReal a)) * ENNReal.ofReal a ≤
      ENNReal.ofReal (4 * φ * (1 + 8 * φ / (d * a)) * a) := by
  calc 4 * Φ * (1 + 8 * Φ / (ENNReal.ofReal d * ENNReal.ofReal a)) * ENNReal.ofReal a
      ≤ 4 * ENNReal.ofReal φ * (1 + 8 * ENNReal.ofReal φ /
          (ENNReal.ofReal d * ENNReal.ofReal a)) * ENNReal.ofReal a := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_ofNat 8,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

lemma eLpNorm_ne_top_of_abs_le_one [IsProbabilityMeasure μ] {F : S → ℝ} (hFm : Measurable F)
    (hF1 : ∀ x, |F x| ≤ 1) : eLpNorm F 2 μ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((eLpNorm_le_of_ae_bound
    hFm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hF1 z)).trans ?_)
  simp

/-- **[CCK14], Lemma 2.2 (first display), for VC-type classes** (as used in [CCK14],
Corollary 2.2, and [CCK16], Theorem 2.1): under the hypotheses of
`lintegral_netModulus_le_of_uniformEntropy`, if `{f t}` is VC-type with envelope `F` and
constants `A, v ≥ 0` (`IsVCType`) and `δ ≤ 1`, then
`E √n ‖ℙₙ − μ‖_𝓜 ≤ 4 φ (1 + 8 φ / ((δ/2)² √n a)) a`, `a = ‖F‖_{μ,2}`,
`φ = δ/2 + K δ (√(log (1 + (2A)^{2v})) + √(2v log (1/δ)) + 2 √(2v))`
(`vcModulusBound`). Expanded, the bound is `4 φ a + 128 φ² / (δ² √n)`, and
`φ ≲ δ √(v log (A/δ))`, so it is of order `δ √(v log (A/δ)) a + v log (A/δ) / √n`, the order of
[CCK14], Lemma 2.2, `J(δ) ‖F‖_{P,2} + J²(δ) ‖M‖₂ / (δ² √n)` with `M ≤ 1` (compare [CCK16],
Lemma 6.2, and [CCK14], Corollary 5.1, for the whole class with an unbounded envelope).

Non-vacuity: `netModulus_const_example` satisfies every hypothesis (with a trivial left side,
`0`); no example with a nontrivial left side is given. -/
theorem lintegral_netModulus_le_of_isVCType [IsProbabilityMeasure μ] [Countable T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) (hF0 : eLpNorm F 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {τ : Fin p → T} {pr : T → Fin p} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup μ (netModulusClass f τ pr) n y
        ∂(Measure.pi fun _ : Fin n => μ) ≤
      ENNReal.ofReal (vcModulusBound A v δ (eLpNorm F 2 μ).toReal n) := by
  have h := lintegral_netModulus_le_of_uniformEntropy hfm hFm hfF hF1 hF0 hδ hnet hn
  have hJ := uniformEntropyIntegral_le_of_isVCType
    ((hVC.halfDiffClass hA).mono (netModulusClass_subset_halfDiffClass f τ pr))
    (by positivity) (by positivity) hδ hδ1
  have hAt := eLpNorm_ne_top_of_abs_le_one (μ := μ) hFm hF1
  set a := (eLpNorm F 2 μ).toReal with hadef
  have ha : 0 < a := ENNReal.toReal_pos hF0 hAt
  have hAa : eLpNorm F 2 μ = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAt).symm
  have hΦ : ENNReal.ofReal (δ / 2) + rademacherConst *
      uniformEntropyIntegral (netModulusClass f τ pr) F δ ≤
      ENNReal.ofReal (vcModulusPhi A v δ) := by
    unfold vcModulusPhi
    rw [ENNReal.ofReal_add (by positivity)
      (mul_nonneg (NNReal.coe_nonneg _) (vcEntropyBound_nonneg _ _ hδ.le)),
      ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    gcongr
    exact hJ
  rw [hAa] at h
  refine h.trans ?_
  exact four_mul_one_add_div_mul_le_ofReal (vcModulusPhi_nonneg A v hδ.le)
    (by have : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn); positivity) ha hΦ

/-- **Markov form of the empirical discretization bound** (`φₙ(δ)` as defined in [CCK14], (3),
p. 1569, entering through Markov's inequality, where [CCK14], Theorem 2.1, uses Theorem 5.1;
with the entropy bound of [CCK14], Lemma 2.2, for VC-type classes): under the hypotheses of
`lintegral_netModulus_le_of_isVCType`, the modulus `D = 2 √n ‖ℙₙ − μ‖_𝓜`, which dominates
`sup_t |𝔾ₙ f_t − 𝔾ₙ f_{τ (pr t)}|` (`abs_centeredEmpProc_sub_le`), satisfies
`Pⁿ(D > r) ≤ 2 B / r` for every `r > 0`, `B = vcModulusBound A v δ ‖F‖_{μ,2} n`.

[CCK16], Step 3 of the proof of Theorem 2.1 (p. 3640), uses the deviation inequality of
[CCK16], Lemma 6.1 ([CCK14], Theorem 5.1), with a polynomial tail `t^{-q/2}` beyond
`(1 + α) E D`; Markov's inequality gives only the order `E D / r`. For bounded envelopes,
Bousquet's inequality gives an exponential tail
(`SupremumCoupling.measureReal_empNetModulus_gt_le_of_isVCType`); for envelopes in `L^q`, an
analogue of Lemma 6.1 is
`SupremumCoupling.measureReal_empNetModulus_gt_le_of_isVCType_of_moment`.

Non-vacuity: `netModulus_const_example` satisfies every hypothesis (with a trivial left side,
`0`); no example with a nontrivial left side is given. -/
theorem measureReal_netModulus_gt_le_of_isVCType [IsProbabilityMeasure μ] [Countable T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) (hF0 : eLpNorm F 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {τ : Fin p → T} {pr : T → Fin p} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n => μ).real
        {y | r < 2 * √(n : ℝ) * (empiricalSup μ (netModulusClass f τ pr) n y).toReal} ≤
      2 * vcModulusBound A v δ (eLpNorm F 2 μ).toReal n / r := by
  set Pn := Measure.pi fun _ : Fin n => μ
  set B := vcModulusBound A v δ (eLpNorm F 2 μ).toReal n
  have hB0 : 0 ≤ B := vcModulusBound_nonneg A v hδ.le ENNReal.toReal_nonneg n
  set X : (Fin n → S) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (√(n : ℝ)) * empiricalSup μ (netModulusClass f τ pr) n y with hX
  have hb1 : ∀ g ∈ netModulusClass f τ pr, ∀ x, |g x| ≤ 1 := fun g hg x =>
    (netModulusClass_envelope hfF g hg x).trans ((le_abs_self _).trans (hF1 x))
  have hXm : AEMeasurable X Pn :=
    (measurable_const.mul (Measurable.biSup _ (countable_range _) fun g hg =>
      (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        ((netModulusClass_measurable hfm g hg).comp (measurable_pi_apply i)).sub
          measurable_const)).eNorm)).aemeasurable
  have hsub : {y | r < 2 * √(n : ℝ) * (empiricalSup μ (netModulusClass f τ pr) n y).toReal} ⊆
      {y | ENNReal.ofReal (r / 2) ≤ X y} := by
    intro y (h : r < 2 * √(n : ℝ) * (empiricalSup μ (netModulusClass f τ pr) n y).toReal)
    show ENNReal.ofReal (r / 2) ≤ X y
    have hne : empiricalSup μ (netModulusClass f τ pr) n y ≠ ⊤ :=
      ne_top_of_le_ne_top (by norm_num) (empiricalSup_le_two hb1 hn y)
    show ENNReal.ofReal (r / 2) ≤
      ENNReal.ofReal (√(n : ℝ)) * empiricalSup μ (netModulusClass f τ pr) n y
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hE := lintegral_netModulus_le_of_isVCType hfm hFm hfF hF1 hF0 hA hv hVC hδ hδ1 hnet hn
  have hr2 : 0 < r / 2 := half_pos hr
  have hmk := meas_ge_le_lintegral_div hXm (ENNReal.ofReal_pos.2 hr2).ne' ENNReal.ofReal_ne_top
  have hbound : Pn {y | r < 2 * √(n : ℝ) *
      (empiricalSup μ (netModulusClass f τ pr) n y).toReal} ≤ ENNReal.ofReal (2 * B / r) := by
    calc _ ≤ Pn {y | ENNReal.ofReal (r / 2) ≤ X y} := measure_mono hsub
      _ ≤ (∫⁻ y, X y ∂Pn) / ENNReal.ofReal (r / 2) := hmk
      _ ≤ ENNReal.ofReal B / ENNReal.ofReal (r / 2) := by gcongr
      _ = ENNReal.ofReal (2 * B / r) := by
          rw [← ENNReal.ofReal_div_of_pos hr2]
          congr 1
          field_simp
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound

end EmpiricalModulus

/-! ### The coupling for VC-type classes -/

section Coupling

universe u v w

variable {S : Type w} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

lemma norm_netEvalVec_le_two [IsProbabilityMeasure μ] {T : Type*} {f : T → S → ℝ}
    (hb : ∀ t x, |f t x| ≤ 1) (τ : Fin p → T) (i : Fin n) (y : Fin n → S) :
    ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
  have hint : ‖∫ y' : Fin n → S, f (τ j) (y' i) ∂(Measure.pi fun _ : Fin n => μ)‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => μ)
      (f := fun y' : Fin n → S => f (τ j) (y' i)) (C := 1)
      (ae_of_all _ fun y' => by rw [Real.norm_eq_abs]; exact hb _ _)
    simpa using this
  unfold netEvalVec
  rw [Real.norm_eq_abs] at hint ⊢
  have := abs_sub (f (τ j) (y i)) (∫ y' : Fin n → S, f (τ j) (y' i)
    ∂(Measure.pi fun _ : Fin n => μ))
  linarith [hb (τ j) (y i)]

/-- For a class bounded by `1`, the third moments of the centered net evaluations of [CCK14],
Remark 4.1, are at most `8`, so the moment term `n^{-3/2} ∑ᵢ E ‖Xᵢ‖³_∞` of the coupling is at
most `8 / √n`. -/
lemma integral_norm_netEvalVec_pow_three_le [IsProbabilityMeasure μ] {T : Type*}
    {f : T → S → ℝ} (hb : ∀ t x, |f t x| ≤ 1) (τ : Fin p → T) (i : Fin n) :
    ∫ y, ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ^ 3
        ∂(Measure.pi fun _ : Fin n => μ) ≤ 8 := by
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => μ)
    (f := fun y => ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ^ 3)
    (C := 8) (ae_of_all _ fun y => by
      rw [norm_pow, norm_norm]
      have h := norm_netEvalVec_le_two (μ := μ) hb τ i y
      have h0 := norm_nonneg (netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y)
      calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h 3
        _ = 8 := by norm_num)
  rw [probReal_univ, mul_one] at this
  exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)

/-- **Gaussian approximation of the supremum of an empirical process indexed by a VC-type
class, Strassen form, with the discretization moduli bounded by entropy** (the library's
analogue of [CCK14], Corollary 2.2, p. 1573, and of [CCK16], Theorem 2.1, p. 3636, in the
inequality form (10), p. 3639, which by Strassen's theorem is equivalent to the coupling).

Setting. `(S, μ)` a probability space, the sample `y ∈ Sⁿ` with law `μⁿ` (`n ≥ 1`),
`ξᵢ(y) = yᵢ`, `𝔾ₙ = centeredEmpProc`; a countable index set `T` carrying a pseudo-extended
metric `d`; measurable `f : T → S → ℝ` with measurable envelope `|f t| ≤ F ≤ 1`,
`‖F‖_{μ,2} > 0`, VC-type with constants `A, v ≥ 0`; a shift `c : T → ℝ`; a net `τ : Fin p → T`
with projection `pr`, `|c t − c (τ (pr t))| ≤ ε`, `‖f t − f (τ (pr t))‖_{μ,2} ≤ δ ‖F‖_{μ,2}`
(`0 < δ ≤ 1`) and `d(t, τ (pr t)) ≤ η`; comparison vectors `Yᵢ` matching the first two
moments of the centered net evaluations `Xᵢ` (Gaussian `Yᵢ` with the covariance of `Xᵢ` for the
Gaussian coupling), with `(Xᵢ, Yᵢ)` independent; a process `G` on `(Ω', Q)` whose net
marginal has the law of `n^{-1/2} ∑ Yᵢ`, sub-Gaussian for `d` (a centered Gaussian process is,
for its standard-deviation metric), with increments along the net bounded on every path, and
`D(u, T, d) ≤ K' (σ/u)^{c'}` for `0 < u ≤ σ`, `η ≤ σ`. Then for every `B ⊆ ℝ`, `β, r > 0` and
`r₁, r₂ > 0`, with `Z = sup_t (c t + 𝔾ₙ t)` and `Z̃ = sup_t (c t + G t)`,
`P(Z ∈ B) ≤ Q(Z̃ ∈ B^{2ε + r₁ + r₂ + 2r + 2β⁻¹ log p}) + K(β, r)/6 · n^{-3/2} M`
`  + 2 B₁ / r₁ + K₂ η (√(log (1 + K')) + √(c' log (σ/η)) + 2 √c') / r₂`,
`B₁ = vcModulusBound A v δ ‖F‖_{μ,2} n` (of order `δ √(v log (A/δ)) + v log (A/δ) / √n`),
`K₂ = subGaussianConst`, `M = ∑ᵢ (E ‖Xᵢ‖³ + E ‖Yᵢ‖³)` (`E ‖Xᵢ‖³ ≤ 8`,
`integral_norm_netEvalVec_pow_three_le`).

Relation to [CCK14], Corollary 2.2, and [CCK16], Theorem 2.1:
* The discretization terms (`φₙ(δ)` as defined in [CCK14], (3)) enter through Markov's
  inequality, not through the Borell–Sudakov–Tsirel'son inequality and the deviation
  inequality of [CCK16],
  Lemma 6.1 (Steps 2–3); so the error is of order `E D / r` rather than `γ + n^{-1}`. The
  version with concentration on both sides (Borell; Bousquet for bounded envelopes) is
  `SupremumCoupling.measureReal_shiftedSup_mem_le_of_isVCType_of_isGaussianProcess`.
* The comparison step is the library's third-order Lindeberg bound
  (`SupremumCoupling.measureReal_shiftedSup_mem_le`), not [CCK16], Theorem 3.1, so the moment
  term is `n^{-1/2}` times an untruncated third moment, and no `Kₙ`-optimized rate
  `(b σ² Kₙ²)^{1/3} / (γ^{1/3} n^{1/6})` is derived here (see
  `SupremumCoupling.exists_shiftedSup_coupled_of_isVCType_stein`). The quantities `log p` and
  `log (A/δ)` play the role of `Kₙ = v (log n ∨ log (A b/σ))`; the user chooses `δ, η, r, β,
  r₁, r₂`.
* The net is given, not constructed: [CCK16], Step 1, bounds its size through
  `N(𝓕, e_P, ε b) ≤ (4A/ε)^v`, which needs the passage from empirical to general `P`; here
  `p` appears explicitly, and the packing bound for `(T, d)` is a hypothesis.
* The envelope is bounded by `1` ([CCK14]: `F ∈ L^q`, `q ≥ 4`); `T` is countable in place of
  (A1); the process `G` is any sub-Gaussian process with the right net marginal (no
  pre-Gaussianity or tightness), and its paths need only have finite increments along the net.

No full example is formalized; the ingredients are illustrated by
`exists_isVCType_singleton` and `rademacher_netModulus_le`. -/
theorem measureReal_shiftedSup_mem_le_of_isVCType {T : Type v} [PseudoEMetricSpace T]
    [Countable T] {Ω' : Type u} [MeasurableSpace Ω'] [IsProbabilityMeasure μ]
    {Q : Measure Ω'} [IsProbabilityMeasure Q] [NeZero p] (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) (hF0 : eLpNorm F 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    {Y : Fin n → (Fin n → S) → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i y => (netEvalVec (Measure.pi fun _ : Fin n => μ)
      (fun i y => y i) f τ i y, Y i y)) (Measure.pi fun _ : Fin n => μ))
    (hY3 : ∀ i, Integrable (fun y => ‖Y i y‖ ^ 3) (Measure.pi fun _ : Fin n => μ))
    (h1 : ∀ i j, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j
        ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ))
    (h2 : ∀ i j k, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
        netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
          ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ))
    {G : Ω' → T → ℝ} (hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (Measure.pi fun _ : Fin n => μ).map (normSum Y))
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q)
    (hGfin : ∀ ω', (⨆ t, ‖G ω' t - G ω' (τ (pr t))‖ₑ) ≠ ⊤)
    {η : ℝ≥0} (hη : 0 < η) (hnet' : ∀ t, edist t (τ (pr t)) ≤ η) {K' c' σ : ℝ}
    (hK' : 0 ≤ K') (hc' : 0 ≤ c') (hησ : (η : ℝ) ≤ σ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ σ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K' * (σ / u) ^ c'))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (B : Set ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {y | shiftedSup c (fun t =>
        centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y) ∈ B} ≤
      Q.real {ω' | shiftedSup c (G ω')
          ∈ cthickening (2 * ε + r₁ + r₂ + (2 * r + 2 * (Real.log p / β))) B}
        + smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ y, ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ^ 3
              ∂(Measure.pi fun _ : Fin n => μ)
            + ∫ y, ‖Y i y‖ ^ 3 ∂(Measure.pi fun _ : Fin n => μ)))
        + 2 * vcModulusBound A v δ (eLpNorm F 2 μ).toReal n / r₁
        + subGaussianConst.{u, v} * (η * (Real.sqrt (Real.log (1 + K')) +
            Real.sqrt (c' * Real.log (σ / η)) + 2 * Real.sqrt c')) / r₂ := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hb : ∀ t x, |f t x| ≤ 1 := fun t x => (hfF t x).trans ((le_abs_self _).trans (hF1 x))
  have hX : ∀ i, Measurable (netEvalVec Pn (fun i y => y i) f τ i) :=
    measurable_netEvalVec (fun i => measurable_pi_apply i) (fun j => hfm _)
  have hX3 : ∀ i, Integrable (fun y => ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ 3) Pn :=
    fun i => Integrable.of_bound ((hX i).norm.pow_const 3).aestronglyMeasurable 8
      (ae_of_all _ fun y => by
        rw [norm_pow, norm_norm]
        have h := norm_netEvalVec_le_two (μ := μ) hb τ i y
        calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h 3
          _ = 8 := by norm_num)
  have hGm' : AEMeasurable (fun ω' j => G ω' (τ j)) Q :=
    AEMeasurable.of_eval fun j => hGm (τ j)
  have hD : ∀ y t, |centeredEmpProc Pn (fun i y => y i) f t y -
      centeredEmpProc Pn (fun i y => y i) f (τ (pr t)) y| ≤
      2 * √(n : ℝ) * (empiricalSup μ (netModulusClass f τ pr) n y).toReal :=
    fun y t => abs_centeredEmpProc_sub_le hfm hfF hF1 hn y t
  have hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤
      (⨆ t, ‖G ω' t - G ω' (τ (pr t))‖ₑ).toReal := by
    intro ω' t
    have := ENNReal.toReal_mono (hGfin ω')
      (le_iSup (fun t => ‖G ω' t - G ω' (τ (pr t))‖ₑ) t)
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at this
  have hρ₁ := measureReal_netModulus_gt_le_of_isVCType hfm hFm hfF hF1 hF0 hA hv hVC hδ hδ1
    hnet hn hr₁
  have hI0 : 0 ≤ (η : ℝ) * (Real.sqrt (Real.log (1 + K')) +
      Real.sqrt (c' * Real.log (σ / η)) + 2 * Real.sqrt c') := by positivity
  have hρ₂ := measureReal_netModulus_gt_le_of_isSubGaussianProcess Q hGm hsg hη hnet' hGfin hI0
    (coveringIntegral_le_of_packingNumber_le hK' hc' hη hησ hpack) hr₂
  exact measureReal_shiftedSup_mem_le hc hX hY hind hX3 hY3 h1 h2 hGm' hGlaw hD hD' hr₁.le
    hr₂.le hρ₁ hρ₂ hβ hr B

/-- **Gaussian coupling of the supremum for VC-type classes** (the coupling form of
`measureReal_shiftedSup_mem_le_of_isVCType`; cf. [CCK14], Corollary 2.2, and [CCK16],
Theorem 2.1). Assume, in addition to the hypotheses there, Strassen's theorem on `ℝ`
(`hS`, true by Strassen 1965, Theorem 11; see `StrassenCoupling.StrassenTheorem`),
a.e. measurability of `Z̃ = sup_t (c t + G t)`, and a uniform random variable `U` on `(Sⁿ, μⁿ)`
independent of `Z = sup_t (c t + 𝔾ₙ t)` (the richness assumption of [CCK14], Lemma 4.1; on a
bare product space it fails, so in practice `S` carries an extra uniform coordinate). Then there
is a measurable `W` with the law of `Z̃` and
`P(|Z − W| > 2ε + r₁ + r₂ + 2r + 2β⁻¹ log p)` bounded by the error of
`measureReal_shiftedSup_mem_le_of_isVCType`. `Z` is measurable because `T` is countable. -/
theorem exists_shiftedSup_coupled_of_isVCType (hS : StrassenTheorem ℝ) {T : Type v}
    [PseudoEMetricSpace T] [Countable T] {Ω' : Type u} [MeasurableSpace Ω']
    [IsProbabilityMeasure μ] {Q : Measure Ω'} [IsProbabilityMeasure Q] [NeZero p] (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) (hF0 : eLpNorm F 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    {Y : Fin n → (Fin n → S) → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i y => (netEvalVec (Measure.pi fun _ : Fin n => μ)
      (fun i y => y i) f τ i y, Y i y)) (Measure.pi fun _ : Fin n => μ))
    (hY3 : ∀ i, Integrable (fun y => ‖Y i y‖ ^ 3) (Measure.pi fun _ : Fin n => μ))
    (h1 : ∀ i j, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j
        ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ))
    (h2 : ∀ i j k, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
        netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
          ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ))
    {G : Ω' → T → ℝ} (hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (Measure.pi fun _ : Fin n => μ).map (normSum Y))
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q)
    (hGfin : ∀ ω', (⨆ t, ‖G ω' t - G ω' (τ (pr t))‖ₑ) ≠ ⊤)
    {η : ℝ≥0} (hη : 0 < η) (hnet' : ∀ t, edist t (τ (pr t)) ≤ η) {K' c' σ : ℝ}
    (hK' : 0 ≤ K') (hc' : 0 ≤ c') (hησ : (η : ℝ) ≤ σ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ σ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K' * (σ / u) ^ c'))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {U : (Fin n → S) → unitInterval} (hU : Measurable U)
    (hUlaw : (Measure.pi fun _ : Fin n => μ).map U = volume)
    (hZU : IndepFun (fun y => shiftedSup c (fun t =>
      centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y)) U
        (Measure.pi fun _ : Fin n => μ)) :
    ∃ W : (Fin n → S) → ℝ, Measurable W ∧
      (Measure.pi fun _ : Fin n => μ).map W = Q.map (fun ω' => shiftedSup c (G ω')) ∧
      (Measure.pi fun _ : Fin n => μ).real {y | 2 * ε + r₁ + r₂ + (2 * r + 2 * (Real.log p / β))
          < |shiftedSup c (fun t => centeredEmpProc (Measure.pi fun _ : Fin n => μ)
              (fun i y => y i) f t y) - W y|}
        ≤ smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ y, ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ^ 3
              ∂(Measure.pi fun _ : Fin n => μ)
            + ∫ y, ‖Y i y‖ ^ 3 ∂(Measure.pi fun _ : Fin n => μ)))
        + 2 * vcModulusBound A v δ (eLpNorm F 2 μ).toReal n / r₁
        + subGaussianConst.{u, v} * (η * (Real.sqrt (Real.log (1 + K')) +
            Real.sqrt (c' * Real.log (σ / η)) + 2 * Real.sqrt c')) / r₂ := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hb : ∀ t x, |f t x| ≤ 1 := fun t x => (hfF t x).trans ((le_abs_self _).trans (hF1 x))
  have hX : ∀ i, Measurable (netEvalVec Pn (fun i y => y i) f τ i) :=
    measurable_netEvalVec (fun i => measurable_pi_apply i) (fun j => hfm _)
  have hX3 : ∀ i, Integrable (fun y => ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ 3) Pn :=
    fun i => Integrable.of_bound ((hX i).norm.pow_const 3).aestronglyMeasurable 8
      (ae_of_all _ fun y => by
        rw [norm_pow, norm_norm]
        have h := norm_netEvalVec_le_two (μ := μ) hb τ i y
        calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h 3
          _ = 8 := by norm_num)
  have hGm' : AEMeasurable (fun ω' j => G ω' (τ j)) Q :=
    AEMeasurable.of_eval fun j => hGm (τ j)
  have hD : ∀ y t, |centeredEmpProc Pn (fun i y => y i) f t y -
      centeredEmpProc Pn (fun i y => y i) f (τ (pr t)) y| ≤
      2 * √(n : ℝ) * (empiricalSup μ (netModulusClass f τ pr) n y).toReal :=
    fun y t => abs_centeredEmpProc_sub_le hfm hfF hF1 hn y t
  have hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤
      (⨆ t, ‖G ω' t - G ω' (τ (pr t))‖ₑ).toReal := by
    intro ω' t
    have := ENNReal.toReal_mono (hGfin ω')
      (le_iSup (fun t => ‖G ω' t - G ω' (τ (pr t))‖ₑ) t)
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at this
  have hρ₁ := measureReal_netModulus_gt_le_of_isVCType hfm hFm hfF hF1 hF0 hA hv hVC hδ hδ1
    hnet hn hr₁
  have hI0 : 0 ≤ (η : ℝ) * (Real.sqrt (Real.log (1 + K')) +
      Real.sqrt (c' * Real.log (σ / η)) + 2 * Real.sqrt c') := by positivity
  have hρ₂ := measureReal_netModulus_gt_le_of_isSubGaussianProcess Q hGm hsg hη hnet' hGfin hI0
    (coveringIntegral_le_of_packingNumber_le hK' hc' hη hησ hpack) hr₂
  have hZ : Measurable (fun y => shiftedSup c (fun t =>
      centeredEmpProc Pn (fun i y => y i) f t y)) := by
    unfold shiftedSup centeredEmpProc
    refine Measurable.iSup fun t => measurable_const.add (measurable_const.mul ?_)
    exact Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      ((hfm t).comp (measurable_pi_apply i)).sub
        (measurable_const (a := ∫ y, f t (y i) ∂Pn))
  exact exists_shiftedSup_coupled_of_uniform hS hc hX hY hind hX3 hY3 h1 h2 hGm' hGlaw hD hD'
    hr₁.le hr₂.le hρ₁ hρ₂ hβ hr hZ hZ' hU hUlaw hZU

end Coupling

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `IsVCType`**: the class consisting of one measurable function `g ≥ 0`
is VC-type with envelope `g`, for some constants `A, v > 0` (through
`exists_isVCType_of_vcSubgraph` with `V = 0`). -/
theorem exists_isVCType_singleton :
    ∃ A v : ℝ, 0 < A ∧ 0 < v ∧ ∀ {α : Type} [MeasurableSpace α] (g : α → ℝ), Measurable g →
      (∀ x, 0 ≤ g x) → IsVCType {g} g A v := by
  obtain ⟨A, v, hA, hv, h⟩ := exists_isVCType_of_vcSubgraph 0
  refine ⟨A, v, hA, hv, fun {α} _ g hg hg0 => h {g} g hg hg0 ?_ ?_ ?_⟩
  · rintro _ rfl; exact hg
  · rintro _ rfl x; rw [abs_of_nonneg (hg0 x)]
  · exact fun s hs => card_le_zero_of_shatters_subgraph_singleton g s hs

/-- **Non-vacuity of the Dudley bound for the modulus**
(`lintegral_netModulus_le_of_isSubGaussianProcess`): the Rademacher process
`X_a = ∑ εᵢ aᵢ` indexed by a countable set `A ⊆ ℝⁿ` (Euclidean metric) and a one-point net
`{a₀}` with `‖a − a₀‖ ≤ η` on `A` satisfy every hypothesis, so
`E sup_{a ∈ A} |X_a − X_{a₀}| ≤ K ∫₀^η ψ₂⁻¹(D(ε, A)) dε`. -/
theorem rademacher_netModulus_le (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) [Countable A]
    (a₀ : A) {η : ℝ≥0} (hη : 0 < η) (h : ∀ a : A, edist a a₀ ≤ η) :
    ∫⁻ e, ⨆ a : A, ‖∑ i, boolSign (e i) * a.1 i - ∑ i, boolSign (e i) * a₀.1 i‖ₑ
        ∂rademacherMeasure n ≤
      subGaussianConst.{0, 0} * coveringIntegral (psiExp 2) (univ : Set A) η :=
  lintegral_netModulus_le_of_isSubGaussianProcess (rademacherMeasure n)
    (G := fun e (a : A) => ∑ i, boolSign (e i) * a.1 i)
    (fun _ => (measurable_of_countable _).aemeasurable) (isSubGaussianProcess_rademacher A)
    (τ := fun _ : Fin 1 => a₀) (pr := fun _ => 0) hη h

/-- **Non-vacuity of the empirical modulus bounds** (`lintegral_netModulus_le_of_uniformEntropy`,
`lintegral_netModulus_le_of_isVCType`, `measureReal_netModulus_gt_le_of_isVCType`): on any
probability space `(S, μ)`, the class `{1}` indexed by `T = Unit`, with envelope `F = 1`, the
one-point net and `δ = 1`, satisfies every hypothesis, for VC constants from
`exists_isVCType_singleton`. The left sides are trivial (the modulus class is `{0}`), so this
only shows that the hypotheses are consistent. -/
theorem netModulus_const_example {S : Type} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∃ A v : ℝ, 0 < A ∧ 0 < v ∧
      ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup μ
          (netModulusClass (fun (_ : Unit) (_ : S) => (1 : ℝ)) (fun _ : Fin 1 => ())
            (fun _ => 0)) n y ∂(Measure.pi fun _ : Fin n => μ) ≤
        ENNReal.ofReal (vcModulusBound A v 1 (eLpNorm (fun _ : S => (1 : ℝ)) 2 μ).toReal n) ∧
      (Measure.pi fun _ : Fin n => μ).real {y | r < 2 * √(n : ℝ) * (empiricalSup μ
          (netModulusClass (fun (_ : Unit) (_ : S) => (1 : ℝ)) (fun _ : Fin 1 => ())
            (fun _ => 0)) n y).toReal} ≤
        2 * vcModulusBound A v 1 (eLpNorm (fun _ : S => (1 : ℝ)) 2 μ).toReal n / r := by
  obtain ⟨A, v, hA, hv, h⟩ := exists_isVCType_singleton
  have hVC : IsVCType (range fun (_ : Unit) (_ : S) => (1 : ℝ)) (fun _ : S => (1 : ℝ)) A v := by
    rw [range_const]
    exact h (fun _ : S => (1 : ℝ)) measurable_const fun _ => zero_le_one
  have hP : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hF0 : eLpNorm (fun _ : S => (1 : ℝ)) 2 μ ≠ 0 := by
    rw [eLpNorm_const _ two_ne_zero hP]
    simp
  have hfF : ∀ (t : Unit) (x : S), |(fun (_ : Unit) (_ : S) => (1 : ℝ)) t x| ≤
      (fun _ : S => (1 : ℝ)) x := by simp
  have hF1 : ∀ x : S, |(fun _ : S => (1 : ℝ)) x| ≤ 1 := by simp
  have hnet : ∀ t : Unit, eLpNorm ((fun (_ : Unit) (_ : S) => (1 : ℝ)) t -
      (fun (_ : Unit) (_ : S) => (1 : ℝ)) ((fun _ : Fin 1 => ()) ((fun _ => 0) t))) 2 μ ≤
      ENNReal.ofReal 1 * eLpNorm (fun _ : S => (1 : ℝ)) 2 μ := by
    intro t
    simp
  exact ⟨A, v, hA, hv,
    lintegral_netModulus_le_of_isVCType (fun _ => measurable_const) measurable_const hfF hF1
      hF0 hA.le hv.le hVC one_pos le_rfl hnet hn,
    measureReal_netModulus_gt_le_of_isVCType (fun _ => measurable_const) measurable_const hfF
      hF1 hF0 hA.le hv.le hVC one_pos le_rfl hnet hn hr⟩

/-- **Non-vacuity of the Markov form of the Gaussian modulus bound**
(`measureReal_netModulus_gt_le_of_isSubGaussianProcess`): the Rademacher process
`X_a = ∑ εᵢ aᵢ` on a finite set `A ⊆ ℝⁿ` with a one-point net `{a₀}`, `‖a − a₀‖ ≤ η` on `A`,
satisfies every hypothesis (its increments are bounded, so the modulus is finite everywhere,
and `D(ε, A) ≤ |A|`), giving
`P(sup_{a ∈ A} |X_a − X_{a₀}| > r) ≤ K η √(log (1 + |A|)) / r`. -/
theorem rademacher_netModulus_gt_le (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) [Fintype A]
    (a₀ : A) {η : ℝ≥0} (hη : 0 < η) (h : ∀ a : A, edist a a₀ ≤ η) {r : ℝ} (hr : 0 < r) :
    (rademacherMeasure n).real {e | r <
        (⨆ a : A, ‖∑ i, boolSign (e i) * a.1 i - ∑ i, boolSign (e i) * a₀.1 i‖ₑ).toReal} ≤
      subGaussianConst.{0, 0} * ((η : ℝ) * Real.sqrt (Real.log (1 + Fintype.card A))) / r := by
  have hfin : ∀ e : Fin n → Bool,
      (⨆ a : A, ‖∑ i, boolSign (e i) * a.1 i - ∑ i, boolSign (e i) * a₀.1 i‖ₑ) ≠ ⊤ := by
    intro e
    refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun a _ => eNorm_ne_top) (iSup_le fun a =>
      Finset.single_le_sum (f := fun a : A =>
        ‖∑ i, boolSign (e i) * a.1 i - ∑ i, boolSign (e i) * a₀.1 i‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ a))
  have hpack : ∀ u : ℝ, 0 < u → u ≤ η →
      (packingNumber u.toNNReal (univ : Set A) : ℝ≥0∞) ≤
        ENNReal.ofReal ((Fintype.card A : ℝ) * ((η : ℝ) / u) ^ (0 : ℝ)) := by
    intro u _ _
    rw [Real.rpow_zero, mul_one, ENNReal.ofReal_natCast]
    have h1 := packingNumber_le_encard_self (ε := u.toNNReal) (univ : Set A)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at h1
    exact_mod_cast h1
  have hI := coveringIntegral_le_of_packingNumber_le (T := A) (Nat.cast_nonneg _) le_rfl hη
    le_rfl hpack
  have hI0 : 0 ≤ (η : ℝ) * (Real.sqrt (Real.log (1 + (Fintype.card A : ℝ))) +
      Real.sqrt (0 * Real.log ((η : ℝ) / η)) + 2 * Real.sqrt 0) := by positivity
  have key := measureReal_netModulus_gt_le_of_isSubGaussianProcess (rademacherMeasure n)
    (G := fun e (a : A) => ∑ i, boolSign (e i) * a.1 i)
    (fun _ => (measurable_of_countable _).aemeasurable) (isSubGaussianProcess_rademacher A)
    (τ := fun _ : Fin 1 => a₀) (pr := fun _ => 0) hη h hfin hI0 hI hr
  simpa using key

end Examples

end SupremumCoupling
end EmpiricalProcess
