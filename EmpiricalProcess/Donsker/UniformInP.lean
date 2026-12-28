/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.ChangingClasses
import EmpiricalProcess.VC.PermanenceClosure
import EmpiricalProcess.Donsker.BracketingArrays
import EmpiricalProcess.Bracketing.MaximalEnvelope
import EmpiricalProcess.Bootstrap.InProbability

/-!
# The central limit theorem under sequences of laws (§2.8.3)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.8.3
"Central Limit Theorem Under Sequences" (pp. 263–265): for each `n` let `X_{n1}, …, X_{nn}` be
i.i.d. with law `Pₙ` and `𝔾_{n,Pₙ} = √n(ℙₙ − Pₙ)`. If `Pₙ` converges to `P₀` in the sense of the
semimetrics (2.8.5) and the Lindeberg condition (2.8.6) holds, then `𝔾_{n,Pₙ} ⇝ 𝔾_{P₀}` in
`ℓ^∞(𝓕)` under a uniform entropy condition (Theorem 2.8.9).

## Main results

* `asymptoticallyEquicontinuous_of_tendsto_semimetric`: **the transfer step of Lemmas 2.8.7 and
  2.8.8** (p. 264): asymptotic equicontinuity "for the sequence of semimetrics `ρₙ`" becomes
  asymptotic equicontinuity for `ρ₀` when `sup_{s,t} |ρₙ(s, t) − ρ₀(s, t)| → 0`.
  `exists_weakConv_of_tendsto_semimetric` combines it with total boundedness and marginal
  convergence (Theorems 1.5.4 and 1.5.7): the library's **Lemma 2.8.7** (for any sequence of
  maps, in particular `𝔾_{n,Pₙ}`) and, applied to the identity maps of a sequence of laws on
  `ℓ^∞(T)`, **Lemma 2.8.8** (`exists_weakConv_measure_of_tendsto_semimetric`).
* `tendsto_lintegral_sqDev_of_changingLaws`: the uniform law of large numbers in mean for the
  squared differences of a class, with laws and classes both changing with `n`.
* `asymptoticallyEquicontinuous_changingLaws_of_uniformEntropy` and
  `exists_weakConv_changingLaws_of_uniformEntropy`: the CLT for the i.i.d. rows
  `X_{n1}, …, X_{nn} ∼ Pₙ` and classes `𝓕ₙ = {f_{n,t} : t ∈ T}`, under a uniform entropy
  condition and the Lindeberg condition. This contains Theorem 2.11.24 (`Pₙ = P`) and
  Theorem 2.8.9 (`𝓕ₙ = 𝓕`), and is proved as the library's Theorem 2.11.24, through
  Theorem 2.11.1.
* `exists_weakConv_seqLaws_of_uniformEntropy`: **Theorem 2.8.9** (p. 265) in the library's
  conventions, with (2.8.5) in its `L₂` form, on a totally bounded `(T, ρ)`;
  `exists_weakConv_seqLaws_of_uniformEntropy_L2` for `ρ` the `L₂(P₀)` distance, with total
  boundedness derived (`totallyBounded_of_uniformEntropy_of_dist_le`) under `P₀F² < ∞`.
* `exists_weakConv_changingLaws_of_bracketing` (laws and classes changing, through the
  library's Theorem 2.11.9) and `exists_weakConv_seqLaws_of_bracketing`: **Theorem 2.8.10**
  (p. 265), the bracketing version.
* Non-vacuity: `exists_weakConv_seqLaws_indicator_example`,
  `exists_weakConv_seqLaws_L2_indicator_example` (Theorem 2.8.9) and
  `exists_weakConv_seqLaws_bracketing_example` (Theorem 2.8.10, for any laws `Pₙ` along which
  the variance of `1_{(−∞, 0]}` converges), each with a one-point index set (a
  finite-dimensional instance) and the half-line indicator on `ℝ`; the Gaussian limit is
  nondegenerate when `0 < P₀(−∞, 0] < 1` (not formalized).

## Conventions and deviations (the library's own)

* As elsewhere in the library (`IsDonskerL2`, `EmpiricalProcess.Donsker.Uniform`), the `L₂(P)`
  distance replaces the book's standard-deviation semimetric `ρ_P(f, g) = σ_P(f − g)`. The book's
  (2.8.5), `sup_{f,g} |ρ_{Pₙ}(f, g) − ρ_{P₀}(f, g)| → 0`, is used in the form
  `sup_{s,t} |Pₙ(f_s − f_t)² − P₀(f_s − f_t)²| → 0`. The index set `T` carries an arbitrary
  pseudometric with `P₀(f_s − f_t)² ≤ ρ(s, t)²` (for instance the `L₂(P₀)` distance itself).
* The limit is identified through its marginals: a tight Borel law on `ℓ^∞(T)` with centered
  Gaussian marginals of covariance `P₀ f_s f_t − P₀ f_s P₀ f_t` and almost surely uniformly
  `ρ`-continuous paths; this module identifies the limit by its finite-dimensional marginals.
  Convergence of the covariance functions is a hypothesis: the book's remark (p. 264) that it
  follows from the pointwise convergence of `ρ_{Pₙ}` needs `0 ∈ 𝓕` or a similar condition, and
  under the `L₂` form of (2.8.5) used here even `0 ∈ 𝓕` recovers only `Pₙf² → P₀f²`, not
  `Var_{Pₙ} f → Var_{P₀} f`, so the hypothesis is needed in any case. Without it the book's
  Lemmas 2.8.7–2.8.8 and Theorems 2.8.9–2.8.10 are false as stated: `𝓕 = {id}`,
  `Pₙ = N(0, 1)`, `P₀ = δ₀` satisfy all their hypotheses with (2.8.5) in the
  standard-deviation form, but `𝔾_{n,Pₙ}(id) ∼ N(0, 1)` while `𝔾_{P₀}(id) = 0`
  (`EmpiricalProcess.Donsker.UniformInPSemimetric`, book error). The results here assume the
  covariance convergence and are unaffected.
* Total boundedness of `(T, ρ)` is a hypothesis of the general forms. For `ρ` the `L₂(P₀)`
  distance it is derived from the uniform entropy condition when `P₀F² < ∞` (an assumption the
  book leaves implicit); the book's route through Problem 2.8.1 is not used.
* Uniform entropy, measurability and envelopes as in Theorem 2.11.24 of the library
  (`EmpiricalProcess.Donsker.ChangingClasses`): `uniformEntropyIntegral` (packing numbers, the
  supremum over empirical measures outside the integral), and pointwise separability with measurable
  symmetrized suprema in place of the book's `Pₙ`-measurability of `𝓕_{δ,Pₙ}` and `𝓕²_∞`.
  The envelope is measurable with `‖F‖_{Pₙ,2} ≤ C` for all `n` (slightly stronger than the
  book's `Pₙ* F² = O(1)`).
* Lemma 2.8.7 assumes the book's conclusion of the uniform Donsker property only in the form it
  is used (asymptotic equicontinuity for the sequence `ρₙ`, total boundedness and marginal
  convergence); Lemma 2.8.8 assumes the uniform pre-Gaussianity in its probability form.
* Theorem 2.8.10 uses the library's bracketing integral `l2BracketingIntegral` (integrand
  `√(1 + log N_[])` in place of the book's `√(log N_[])`; the conditions are equivalent along
  `δₙ ↓ 0`), and assumes `F ∈ L₂(Pₙ)` for each `n` (implicit in the book).

## Not formalized

* The derivation of the uniform Donsker hypothesis of Lemma 2.8.7 from Theorem 2.8.2.
* Theorem 2.8.9 with (2.8.5) in the book's standard-deviation form without a condition on the
  means remains separate. Corrected forms under covariance convergence and mean equicontinuity
  are in `EmpiricalProcess.Donsker.UniformInPStdDev`. For the bracketing Theorem 2.8.10,
  `EmpiricalProcess.Statistics.UniformDonskerCenteredBracketing` removes mean equicontinuity and
  imposes no uniform envelope-moment bound, using proper all-row L2 envelopes, strict Lindeberg
  tails and the library bracketing integral. Covariance convergence remains explicit.
  `EmpiricalProcess.Statistics.MFreeShiftedPairCLT` instantiates that theorem with divergent
  first and second envelope moments and identifies a nonzero Gaussian limit.
  Problem 2.8.1, already formalized, the equivalence of the standard-deviation and variance
  forms of (2.8.5), and
  the convergence of the covariances (when `𝓕` contains a constant; the remark on p. 264 fails
  otherwise) are in `EmpiricalProcess.Donsker.UniformInPSemimetric`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Lemmas 2.8.7 and 2.8.8: equicontinuity under converging semimetrics -/

section Semimetric

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {T : Type*} [PseudoMetricSpace T] {X : ∀ i, Ω i → LInf T}

/-- **Equicontinuity for a sequence of semimetrics gives equicontinuity for the limit**
(van der Vaart and Wellner (2023), §2.8.3, p. 264, and the proof of Lemma 2.8.8: "By the
uniform convergence of `ρ_{Pₙ}` to `ρ_{P₀}`, this is then also true with `ρ_{Pₙ}` replaced by
`ρ_{P₀}`"). Let `ρ_i` be functions on `T × T` with `ρ_i → ρ` uniformly (`ρ` the distance of
`T`), and suppose that for all `ε, η > 0` there is `δ > 0` with
`limsup P*(sup_{ρ_i(s,t) < δ} |X_i(s) − X_i(t)| > ε) < η`. Then `X_i` is asymptotically
uniformly `ρ`-equicontinuous in probability. The `ρ_i` need not be semimetrics. -/
theorem asymptoticallyEquicontinuous_of_tendsto_semimetric {ρ : ι → T → T → ℝ}
    (hρ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ s t, |ρ i s t - dist s t| ≤ ε)
    (heq : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun i => μ i {ω | ∃ s t, ρ i s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
        ENNReal.ofReal η) :
    AsymptoticallyEquicontinuous μ X l := by
  intro ε η hε hη
  obtain ⟨δ, hδ, hlim⟩ := heq ε η hε hη
  refine ⟨δ / 2, half_pos hδ, lt_of_le_of_lt (limsup_le_limsup ?_) hlim⟩
  filter_upwards [hρ (δ / 2) (half_pos hδ)] with i hi
  refine measure_mono ?_
  rintro ω ⟨s, t, hst, hlt⟩
  refine ⟨s, t, ?_, hlt⟩
  have := hi s t
  rw [abs_le] at this
  linarith

/-- **Lemma 2.8.7** (van der Vaart and Wellner (2023), p. 264), in the library's form. Let
`(T, ρ)` be totally bounded, `ρ_i → ρ` uniformly on `T × T`, let `X_i` be asymptotically
equicontinuous for the sequence `ρ_i` (the consequence of "Donsker and pre-Gaussian uniformly in
the sequence `{Pₘ}`" that the book uses, p. 264), and let the finite-dimensional marginals of
`X_i` converge weakly to laws `Lm k c` (for the empirical process `𝔾_{n,Pₙ}`, by the Lindeberg
condition (2.8.6) and convergence of the covariances). Then `X_i` converges weakly in `ℓ^∞(T)` to
a tight Borel law with these marginals, and almost all of its paths are uniformly
`ρ`-continuous (Theorems 1.5.4 and 1.5.7). -/
theorem exists_weakConv_of_tendsto_semimetric [Nonempty T] [l.NeBot]
    [∀ i, IsProbabilityMeasure (μ i)]
    (hT : TotallyBounded (univ : Set T)) {ρ : ι → T → T → ℝ}
    (hρ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ s t, |ρ i s t - dist s t| ≤ ε)
    (heq : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun i => μ i {ω | ∃ s t, ρ i s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
        ENNReal.ofReal η)
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T), WeakConv μ (fun i ω => coordVec c (X i ω)) l (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c)) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_equicontinuous hT (asymptoticallyEquicontinuous_of_tendsto_semimetric hρ heq)
    Lm hmarg

/-- **Lemma 2.8.8** (van der Vaart and Wellner (2023), p. 264), in the library's form: a
sequence of Borel laws `νₙ` on `ℓ^∞(T)` (the book's `𝔾_{Pₙ}`) that is uniformly equicontinuous
in probability for semimetrics `ρₙ → ρ` uniformly (the probability form of uniform
pre-Gaussianity in the sequence), on a `ρ`-totally bounded `T`, and whose marginals converge
weakly, converges weakly to a tight law with uniformly `ρ`-continuous paths. For Gaussian
`νₙ`, the marginal convergence is the convergence of the covariance functions
(`tendsto_multivariateGaussian_zero`). -/
theorem exists_weakConv_measure_of_tendsto_semimetric [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {ν : ℕ → Measure (LInf T)}
    [∀ n, IsProbabilityMeasure (ν n)] {ρ : ℕ → T → T → ℝ}
    (hρ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t, |ρ n s t - dist s t| ≤ ε)
    (heq : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun n => ν n {z | ∃ s t, ρ n s t < δ ∧ ε < |z s - z t|}) atTop <
        ENNReal.ofReal η)
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T), WeakConv ν (fun _ z => coordVec c z) atTop (Lm k c)) :
    ∃ ν₀ : Measure (LInf T), IsProbabilityMeasure ν₀ ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₀ K) ∧
      WeakConv ν (fun _ z => z) atTop ν₀ ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν₀ = ∫ v, g v ∂(Lm k c)) ∧
      ∀ᵐ z ∂ν₀, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_tendsto_semimetric (Ω := fun _ => LInf T) (X := fun _ z => z) hT hρ heq
    Lm hmarg

end Semimetric

/-! ### The uniform law of large numbers for changing laws -/

section ChangingLaws

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (P n)]

/-- **The uniform law of large numbers for squared differences, laws and classes changing with
`n`** (the step "`θₙ → 0`" of the proof of Theorem 2.11.1, p. 298, for the i.i.d. rows
`X_{n1}, …, X_{nn} ∼ Pₙ` of §2.8.3, p. 263): let `𝓖ₙ` be countable classes of measurable
functions with envelopes `Fₙ ≥ 0`, `‖Fₙ‖_{Pₙ,2} ≤ C`, the Lindeberg condition
`Pₙ Fₙ² 1{Fₙ > η√n} → 0` for every `η > 0` ((2.8.6), p. 264), and `J(1, 𝓖ₙ | Fₙ) ≤ B < ∞`
eventually. Then `E_{Pₙ} sup_{f, g ∈ 𝓖ₙ} |ℙₙ(f − g)² − Pₙ(f − g)²| → 0`. The proof is that of
`tendsto_lintegral_sqDev_of_changingClasses` (the case `Pₙ = P`): every bound is for a fixed
`n`. -/
theorem tendsto_lintegral_sqDev_of_changingLaws
    {𝓖 : ℕ → Set (𝒳 → ℝ)} (h𝓖c : ∀ n, (𝓖 n).Countable)
    (h𝓖m : ∀ n, ∀ f ∈ 𝓖 n, Measurable f) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hF0 : ∀ n z, 0 ≤ F n z) (h𝓖F : ∀ n, ∀ f ∈ 𝓖 n, ∀ z, |f z| ≤ F n z) {C : ℝ≥0}
    (hFb : ∀ n, eLpNorm (F n) 2 (P n) ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P n) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hJ : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖 n) (F n) 1 ≤ B) :
    Tendsto (fun n => ∫⁻ y, sqDev (P n) (𝓖 n) y ∂(Measure.pi fun _ : Fin n => P n)) atTop
      (𝓝 0) := by
  have hF2 : ∀ n, MemLp (F n) 2 (P n) := fun n =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hFb n) ENNReal.coe_lt_top)
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set D : ℝ≥0∞ := 2 * (C : ℝ≥0∞) ^ 2 + 2
  have hD : D ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.coe_ne_top), by norm_num⟩
  set Cst : ℝ≥0∞ := 2 * (K * (2 * B) * (1 + D))
  have hCst : Cst ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (by norm_num) hB))
    (ENNReal.add_ne_top.2 ⟨by norm_num, hD⟩))
  have hg : Tendsto (fun η : ℝ => ENNReal.ofReal (16 * η) * Cst) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal (16 * η)) (𝓝 0) (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((continuous_const_mul (16 : ℝ)).tendsto 0)
      simpa using this
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hCst)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hηε, hη0⟩ := (((hg.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
    (gt_mem_nhds hε2)).and self_mem_nhdsWithin).exists
  have hη : (0 : ℝ) < η := hη0
  have htail : Tendsto (fun n : ℕ => 2 * ∫⁻ z, ENNReal.ofReal (sqTail (F n) (η * Real.sqrt n) z)
      ∂P n) atTop (𝓝 0) := by
    simp_rw [lintegral_sqTail_eq (P _) (hF2 _)]
    have h1 := ENNReal.tendsto_ofReal (((hLind η hη).const_mul 4))
    rw [mul_zero, ENNReal.ofReal_zero] at h1
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 htail) (ε / 2) hε2, hJ, eventually_gt_atTop 0]
    with n hn1 hnJ hn
  set M : ℝ := η * Real.sqrt n with hM
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hM0 : 0 < M := mul_pos hη hsqrt
  set J := uniformEntropyIntegral (𝓖 n) (F n) 1
  set C' : ℝ≥0∞ := K * (2 * ENNReal.ofReal (16 * M) * J) with hC'
  have hCy : ∀ y : Fin n → 𝒳,
      ∫⁻ e, symmetrizedSup (sqTruncClass (𝓖 n) (F n) M) n (y, e) ∂(rademacherMeasure n) ≤
        ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C' + C' * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F n (y i) + 1) ^ 2))) := by
    intro y
    calc _ ≤ _ := lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy (hFm n) (h𝓖m n)
          (h𝓖F n) hM0 hn y
      _ = ENNReal.ofReal (Real.sqrt n)⁻¹ * (C' * eLpNorm (F n) 2 (empiricalMeasure y)) := by
          rw [hC']; ring
      _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (C' * (1 + (n : ℝ≥0∞)⁻¹ *
            ∑ i, ENNReal.ofReal ((F n (y i) + 1) ^ 2))) := by
          gcongr
          exact eLpNorm_empiricalMeasure_le_one_add y (hFm n) (hF0 n)
      _ = _ := by ring
  have hs : ENNReal.ofReal (Real.sqrt n)⁻¹ * ENNReal.ofReal (Real.sqrt n) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hsqrt.le), inv_mul_cancel₀ hsqrt.ne',
      ENNReal.ofReal_one]
  have hscale : ENNReal.ofReal (Real.sqrt n)⁻¹ * C' = K * (2 * ENNReal.ofReal (16 * η) * J) := by
    rw [hC', hM, show 16 * (η * Real.sqrt n) = 16 * η * Real.sqrt n by ring,
      ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (K * (2 * (ENNReal.ofReal (16 * η) * ENNReal.ofReal (Real.sqrt n)) * J))
        = K * (2 * ENNReal.ofReal (16 * η) * J) *
          (ENNReal.ofReal (Real.sqrt n)⁻¹ * ENNReal.ofReal (Real.sqrt n)) := by ring
      _ = _ := by rw [hs, mul_one]
  have hDn : ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P n ≤ D :=
    lintegral_ofReal_add_one_sq_le (P n) (hFm n) (hFb n)
  calc ∫⁻ y, sqDev (P n) (𝓖 n) y ∂(Measure.pi fun _ : Fin n => P n)
      ≤ 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C' + C' * ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P n)) +
        2 * ∫⁻ z, ENNReal.ofReal (sqTail (F n) M z) ∂P n :=
        lintegral_sup_sq_sub_le (P n) (h𝓖c n) (h𝓖m n) (hFm n) (hF2 n) (h𝓖F n) hn hCy
    _ ≤ ENNReal.ofReal (16 * η) * Cst + ε / 2 := by
        refine add_le_add ?_ hn1
        calc 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
              (C' + C' * ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P n))
            = 2 * ((ENNReal.ofReal (Real.sqrt n)⁻¹ * C') *
              (1 + ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P n)) := by ring
          _ = 2 * (K * (2 * ENNReal.ofReal (16 * η) * J) *
              (1 + ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P n)) := by rw [hscale]
          _ ≤ 2 * (K * (2 * ENNReal.ofReal (16 * η) * B) * (1 + D)) := by gcongr
          _ = ENNReal.ofReal (16 * η) * Cst := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hηε.le le_rfl
    _ = ε := ENNReal.add_halves ε

variable {T : Type*}

/-- **The entropy condition (2.11.2) from the uniform entropy condition, changing laws** (proof
of Theorem 2.11.24, p. 312, for the rows `X_{n1}, …, X_{nn} ∼ Pₙ`): if `‖Fₙ‖_{Pₙ,2} ≤ C` and
`J(δₙ, 𝓕ₙ | Fₙ) → 0` for every `δₙ ↓ 0`, then `∫₀^{δₙ} ψ₂⁻¹(D(ε, T, dₙ)) dε → 0` in outer
probability for every `δₙ ↓ 0`. The proof is that of
`tendsto_measure_coveringIntegral_of_uniformEntropy` with `P` replaced by `Pₙ`. -/
theorem tendsto_measure_coveringIntegral_of_uniformEntropy_changingLaws
    {f : ℕ → T → 𝒳 → ℝ} (hfm : ∀ n t, Measurable (f n t))
    {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n)) (hfF : ∀ n t z, |f n t z| ≤ F n z)
    {C : ℝ≥0} (hFb : ∀ n, eLpNorm (F n) 2 (P n) ≤ C)
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P n) {x | ENNReal.ofReal η <
      coveringIntegral (psiExp 2) (range (pathVec (changingClassArray f n) x)) (δ n)})
      atTop (𝓝 0) := by
  set ψ1 := youngInv (psiExp 2) 1
  have hψ1 : ψ1 ≠ ⊤ := by
    simp only [ψ1]
    rw [youngInv_psiExp one_le_two ENNReal.one_ne_top]
    exact ENNReal.ofReal_ne_top
  have hη2 : ENNReal.ofReal (η / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hη)).ne'
  set Jn := fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)
  have hJn : Tendsto Jn atTop (𝓝 0) := hJ δ hδa hδp hδ0
  have hg : Tendsto (fun n => Jn n * ((C : ℝ≥0∞) + 1) / ENNReal.ofReal (η / 2)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (ENNReal.Tendsto.mul_const hJn
      (b := (C : ℝ≥0∞) + 1)
      (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩))) (Or.inr hη2)
    simpa using this
  have hψδ : Tendsto (fun n => ψ1 * ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (NNReal.tendsto_coe.2 hδ0)
      simpa using this
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hψ1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hψδ) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (half_pos hη)), eventually_gt_atTop 0] with n hn hn0
  set Pn := Measure.pi fun _ : Fin n => P n
  set c : (Fin n → 𝒳) → ℝ≥0∞ := fun x => eLpNorm (F n) 2 (empiricalMeasure x)
  have hcm : Measurable c := measurable_eLpNorm_empiricalMeasure (hFm n) n
  have hsub : {x | ENNReal.ofReal η <
      coveringIntegral (psiExp 2) (range (pathVec (changingClassArray f n) x)) (δ n)} ⊆
      {x | ENNReal.ofReal (η / 2) ≤ (c x + 1) * Jn n} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [range_pathVec_changingClassArray] at hx
    have hb := coveringIntegral_image_evalVec_le (𝓕 := range (f n)) (hFm n)
      (by rintro _ ⟨t, rfl⟩; exact hfm n t) (by rintro _ ⟨t, rfl⟩; exact hfF n t) x (δ n)
    by_contra hcon
    push Not at hcon
    have hψt : ψ1 * ENNReal.ofReal (δ n : ℝ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
    have : ENNReal.ofReal η < ENNReal.ofReal η := by
      calc ENNReal.ofReal η < _ := hx
        _ ≤ (c x + 1) * Jn n + ψ1 * ENNReal.ofReal (δ n : ℝ) := hb
        _ < ENNReal.ofReal (η / 2) + ψ1 * ENNReal.ofReal (δ n : ℝ) :=
            ENNReal.add_lt_add_right hψt hcon
        _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add le_rfl hn
        _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
    exact lt_irrefl _ this
  have hgm : Measurable fun x => (c x + 1) * Jn n := (hcm.add_const 1).mul_const _
  calc Pn _ ≤ Pn {x | ENNReal.ofReal (η / 2) ≤ (c x + 1) * Jn n} := measure_mono hsub
    _ ≤ (∫⁻ x, (c x + 1) * Jn n ∂Pn) / ENNReal.ofReal (η / 2) :=
        meas_ge_le_lintegral_div hgm.aemeasurable hη2 ENNReal.ofReal_ne_top
    _ ≤ Jn n * ((C : ℝ≥0∞) + 1) / ENNReal.ofReal (η / 2) := by
        gcongr
        rw [lintegral_mul_const _ (hcm.add_const 1), lintegral_add_right _ measurable_const,
          lintegral_const, measure_univ, mul_one, mul_comm]
        gcongr
        exact (lintegral_eLpNorm_empiricalMeasure_le (P n) (hFm n) hn0).trans (hFb n)

variable [PseudoMetricSpace T]

/-- **`θₙ → 0` in outer probability, changing laws** (the step of the proof of Theorem 2.11.1,
p. 298, for the rows `X_{n1}, …, X_{nn} ∼ Pₙ`): if `sup_{ρ(s,t)<δₙ} Pₙ(f_{n,s} − f_{n,t})² → 0`
for every `δₙ ↓ 0`, every `f_{n,t}` is a pointwise limit of a sequence in a countable
`𝓖ₙ ⊆ 𝓕ₙ`, and `E_{Pₙ} sup_{f, g ∈ 𝓖ₙ} |(ℙₙ − Pₙ)(f − g)²| → 0`, then
`θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in outer probability for every `δₙ ↓ 0`. The proof is that
of `tendsto_measure_dist_pathVec_changingClassArray` with `P` replaced by `Pₙ`. -/
theorem tendsto_measure_dist_pathVec_changingLaws
    {f : ℕ → T → 𝒳 → ℝ} (hfm : ∀ n t, Measurable (f n t))
    {F : ℕ → 𝒳 → ℝ} (hF2 : ∀ n, MemLp (F n) 2 (P n)) (hfF : ∀ n t z, |f n t z| ≤ F n z)
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P n)) atTop (𝓝 0))
    {𝓖 : ℕ → Set (𝒳 → ℝ)} (h𝓖 : ∀ n, 𝓖 n ⊆ range (f n)) (h𝓖c : ∀ n, (𝓖 n).Countable)
    (happrox : ∀ n t, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖 n) ∧
      ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z)))
    (hdev : Tendsto (fun n => ∫⁻ y, sqDev (P n) (𝓖 n) y ∂(Measure.pi fun _ : Fin n => P n))
      atTop (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P n) {x | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (changingClassArray f n) x s) (pathVec (changingClassArray f n) x t)})
      atTop (𝓝 0) := by
  have hη2 : (0 : ℝ) < η ^ 2 / 2 := by positivity
  have hη2' : ENNReal.ofReal (η ^ 2 / 2) ≠ 0 := (ENNReal.ofReal_pos.2 hη2).ne'
  have hg : Tendsto (fun n => (∫⁻ y, sqDev (P n) (𝓖 n) y ∂(Measure.pi fun _ : Fin n => P n)) /
      ENNReal.ofReal (η ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const hdev (Or.inr hη2')
  have h𝓖m : ∀ n, ∀ g ∈ 𝓖 n, Measurable g := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hfm n t
  have h𝓖F : ∀ n, ∀ g ∈ 𝓖 n, ∀ z, |g z| ≤ F n z := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hfF n t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hL2 δ hδa hδp hδ0)) (ENNReal.ofReal (η ^ 2 / 2))
    (ENNReal.ofReal_pos.2 hη2)] with n hn
  have hsub : {x : Fin n → 𝒳 | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (changingClassArray f n) x s) (pathVec (changingClassArray f n) x t)} ⊆
      {x | ENNReal.ofReal (η ^ 2 / 2) ≤ sqDev (P n) (𝓖 n) x} := by
    rintro x ⟨s, t, hst, hlt⟩
    have h1 : η ^ 2 < (n : ℝ)⁻¹ * ∑ i, (f n s (x i) - f n t (x i)) ^ 2 := by
      rw [← dist_evalVec_sq]
      exact pow_lt_pow_left₀ hlt hη.le two_ne_zero
    have h2 : ∫ z, (f n s z - f n t z) ^ 2 ∂P n ≤ η ^ 2 / 2 := by
      have := (le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl))).trans hn
      exact (ENNReal.ofReal_le_ofReal_iff hη2.le).1 this
    obtain ⟨a, ha𝓖, ha⟩ := happrox n s
    obtain ⟨b, hb𝓖, hb⟩ := happrox n t
    have h3 := enorm_sqDev_le_of_tendsto (P n) (hF2 n) ha𝓖 hb𝓖 (fun k => h𝓖m n _ (ha𝓖 k))
      (fun k => h𝓖m n _ (hb𝓖 k)) (fun k => h𝓖F n _ (ha𝓖 k)) (fun k => h𝓖F n _ (hb𝓖 k)) ha hb x
    show ENNReal.ofReal (η ^ 2 / 2) ≤ sqDev (P n) (𝓖 n) x
    refine le_trans ?_ h3
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by
      refine le_trans ?_ (le_abs_self _)
      linarith)
  calc _ ≤ Measure.pi (fun _ : Fin n => P n)
        {x | ENNReal.ofReal (η ^ 2 / 2) ≤ sqDev (P n) (𝓖 n) x} := measure_mono hsub
    _ ≤ _ := meas_ge_le_lintegral_div (measurable_sqDev (P n) (h𝓖c n) (h𝓖m n) n).aemeasurable
        hη2' ENNReal.ofReal_ne_top

/-- **The CLT for i.i.d. rows with changing laws and classes, asymptotic equicontinuity**
(van der Vaart and Wellner (2023), §2.8.3, p. 263, and §2.11.3, pp. 311–312). For each `n` let
`X_{n1}, …, X_{nn}` be i.i.d. with law `Pₙ` on `𝒳` and let `𝓕ₙ = {f_{n,t} : t ∈ T}` be a class
of measurable functions indexed by a semimetric space `(T, ρ)`, with measurable envelopes
`Fₙ ≥ |f_{n,t}|`. Assume:
* `‖Fₙ‖_{Pₙ,2} ≤ C` for all `n`, and the Lindeberg condition `Pₙ Fₙ² 1{Fₙ > η√n} → 0` for every
  `η > 0` ((2.8.6), p. 264; (2.11.23), p. 311);
* `sup_{ρ(s,t)<δₙ} Pₙ(f_{n,s} − f_{n,t})² → 0` for every `δₙ ↓ 0`;
* the uniform entropy condition `J(δₙ, 𝓕ₙ | Fₙ) → 0` for every `δₙ ↓ 0`;
* the library's measurability conditions (as in
  `exists_weakConv_changingClasses_of_uniformEntropy`).
Then `𝔾_{n,Pₙ} f_{n,t} = n^{-1/2} ∑ᵢ (f_{n,t}(X_{ni}) − Pₙ f_{n,t})` is asymptotically uniformly
`ρ`-equicontinuous in probability. With `Pₙ = P` this is the library's Theorem 2.11.24
(`asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy`); with `𝓕ₙ = 𝓕` it is the
equicontinuity part of Theorem 2.8.9. The proof is the same (Theorem 2.11.1 with `θₙ → 0`
derived from the uniform law of large numbers `tendsto_lintegral_sqDev_of_changingLaws`). -/
theorem asymptoticallyEquicontinuous_changingLaws_of_uniformEntropy
    {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm (F n) 2 (P n) ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P n) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P n)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0))
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (f n) ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray f n) δ) (x, e))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P n)) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P n) X atTop := by
  rcases isEmpty_or_nonempty T with hTe | hTne
  · intro ε η _ hη
    refine ⟨1, one_pos, ?_⟩
    simp only [IsEmpty.exists_iff, ofPred_false, measure_empty, limsup_const]
    exact ENNReal.ofReal_pos.2 hη
  obtain ⟨C, hFb⟩ := hFb
  have hF2 : ∀ n, MemLp (F n) 2 (P n) := fun n => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hFb n) ENNReal.coe_lt_top)
  have hF0 : ∀ n z, 0 ≤ F n z := fun n z =>
    (abs_nonneg _).trans (hfF n (Classical.arbitrary T) z)
  choose 𝓖 h𝓖 h𝓖c happrox using hsep
  have h𝓖m : ∀ n, ∀ g ∈ 𝓖 n, Measurable g := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hfm n t
  have h𝓖F : ∀ n, ∀ g ∈ 𝓖 n, ∀ z, |g z| ≤ F n z := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hfF n t
  obtain ⟨δ₀, hδ₀, hev₀⟩ := exists_pos_eventually_le_of_forall_antitone
    (u := fun n δ => uniformEntropyIntegral (range (f n)) (F n) δ) hJ one_pos
  set δ₁ : ℝ := min (δ₀ : ℝ) 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by exact_mod_cast hδ₀) one_pos
  have hJ1 : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖 n) (F n) 1 ≤ ENNReal.ofReal δ₁⁻¹ := by
    filter_upwards [hev₀] with n hn
    have ha : 1 ≤ δ₁⁻¹ := by rw [le_inv_comm₀ one_pos hδ₁0, inv_one]; exact min_le_right _ _
    have h1 := uniformEntropyIntegral_mul_le (range (f n)) (F n) ha δ₁
    rw [inv_mul_cancel₀ hδ₁0.ne'] at h1
    calc uniformEntropyIntegral (𝓖 n) (F n) 1
        ≤ uniformEntropyIntegral (range (f n)) (F n) 1 :=
          uniformEntropyIntegral_mono_set (h𝓖 n) (F n) 1
      _ ≤ ENNReal.ofReal δ₁⁻¹ * uniformEntropyIntegral (range (f n)) (F n) δ₁ := h1
      _ ≤ ENNReal.ofReal δ₁⁻¹ * 1 := by
          gcongr
          exact (uniformEntropyIntegral_mono _ _ (min_le_left _ _)).trans hn
      _ = ENNReal.ofReal δ₁⁻¹ := mul_one _
  have hdev := tendsto_lintegral_sqDev_of_changingLaws h𝓖c h𝓖m hFm hF0 h𝓖F hFb hLind
    ENNReal.ofReal_ne_top hJ1
  refine asymptoticallyEquicontinuous_of_randomEntropy (𝒳 := fun _ => 𝒳) (m := fun n => n)
    (P := fun n _ => P n) (Z := changingClassArray f) (fun n i t => ?_) (fun n x t => ?_) hmeas
    (fun δ hδa hδp hδ0 => ?_)
    (tendsto_measure_coveringIntegral_of_uniformEntropy_changingLaws hfm hFm hfF hFb hJ)
    (tendsto_measure_dist_pathVec_changingLaws hfm hF2 hfF hL2 h𝓖 h𝓖c happrox hdev)
  · exact (memLp_two_of_abs_le_envelope (fun t => hfm n t) (hF2 n)
      (fun y t => hfF n t y) t).const_mul _
  · rw [hX, sum_changingClassArray_sub]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL2 δ hδa hδp hδ0)
      (fun _ => zero_le) fun n => ?_
    exact iSup_mono fun s => iSup_mono fun t => iSup_mono fun _ =>
      ENNReal.ofReal_le_ofReal (sum_integral_sq_changingClassArray_le (P n) f n s t)

/-- **The CLT for i.i.d. rows with changing laws and classes** (van der Vaart and Wellner (2023),
§2.8.3, pp. 263–265, and §2.11.3, pp. 311–312). Under the hypotheses of
`asymptoticallyEquicontinuous_changingLaws_of_uniformEntropy`, if `(T, ρ)` is totally bounded and
the covariance functions `Pₙ f_{n,s} f_{n,t} − Pₙ f_{n,s} Pₙ f_{n,t}` converge pointwise to `K`,
then `𝔾_{n,Pₙ} f_{n,t}` converges weakly in `ℓ^∞(T)` to a tight Borel law whose marginals are the
centered Gaussian laws `N(0, (K(tⱼ, tₗ))ⱼₗ)`, and almost all of its paths are uniformly
`ρ`-continuous. The marginals come from the Lindeberg–Feller theorem with envelope `Fₙ/√n`
(the book's "For marginal convergence, we can apply the Lindeberg central limit theorem",
p. 264). -/
theorem exists_weakConv_changingLaws_of_uniformEntropy [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm (F n) 2 (P n) ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P n) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P n)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0))
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (f n) ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray f n) δ) (x, e))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P n) *
      (f n t z - ∫ z', f n t z' ∂P n) ∂P n) atTop (𝓝 (K s t)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P n)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P n) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have heq := asymptoticallyEquicontinuous_changingLaws_of_uniformEntropy hfm hFm hfF hFb
    hLind hL2 hJ hsep hmeas hX
  obtain ⟨C, hFbC⟩ := hFb
  have hF2 : ∀ n, MemLp (F n) 2 (P n) := fun n => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hFbC n) ENNReal.coe_lt_top)
  have hX' : ∀ n x t, X n x t = ∑ i, (changingClassArray f n i (x i) t -
      ∫ y, changingClassArray f n i y t ∂P n) := fun n x t => by
    rw [hX, sum_changingClassArray_sub]
  refine exists_weakConv_of_equicontinuous hT heq _ fun k c =>
    weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope (𝒳 := fun _ => 𝒳)
      (m := fun n => n) (P := fun n _ => P n) (Z := changingClassArray f)
      (fun n i t => (hfm n t).const_mul _) hX' (fun n _ y => (Real.sqrt n)⁻¹ * F n y)
      (fun n _ => (hF2 n).const_mul _) (fun n i y t => ?_) (fun η hη => ?_) (fun s t => ?_) k c
  · simp only [changingClassArray]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hfF n t y) (inv_nonneg.2 (Real.sqrt_nonneg _))
  · refine (hLind η hη).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_indicator_changingClassArray (P n) F hn η).symm
  · refine (hK s t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_cov_changingClassArray (P n) f hn s t).symm

end ChangingLaws

/-! ### Theorem 2.8.9 -/

section SeqLawsUniformEntropy

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (P n)]
  {T : Type*} [PseudoMetricSpace T]

/-- `ENNReal` form of a real `ε`-criterion for convergence to `0`. -/
theorem tendsto_zero_of_forall_eventually_le_ofReal {u : ℕ → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal ε) :
    Tendsto u atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  filter_upwards [h r (ENNReal.ofReal_pos.1 hr0)] with n hn
  exact hn.trans hrε.le

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- **The `L₂` condition of Theorem 2.11.1 from (2.8.5)** (van der Vaart and Wellner (2023),
p. 264): if `P₀(f_s − f_t)² ≤ ρ(s, t)²` and `sup_{s,t} |Pₙ(f_s − f_t)² − P₀(f_s − f_t)²| → 0`,
then `sup_{ρ(s,t)<δₙ} Pₙ(f_s − f_t)² → 0` for every `δₙ → 0`. -/
theorem tendsto_iSup_integral_sq_of_tendsto_semimetric (P₀ : Measure 𝒳) {f : T → 𝒳 → ℝ}
    (hρ : ∀ s t, ∫ z, (f s z - f t z) ^ 2 ∂P₀ ≤ dist s t ^ 2)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |∫ z, (f s z - f t z) ^ 2 ∂P n - ∫ z, (f s z - f t z) ^ 2 ∂P₀| ≤ ε)
    (δ : ℕ → ℝ≥0) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
      ENNReal.ofReal (∫ z, (f s z - f t z) ^ 2 ∂P n)) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le_ofReal fun ε hε => ?_
  have hδsq : Tendsto (fun n => ((δ n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 hδ0).pow 2
  filter_upwards [hconv (ε / 2) (half_pos hε),
    hδsq.eventually (ge_mem_nhds (half_pos hε))] with n hn hδn
  refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ENNReal.ofReal_le_ofReal ?_
  have h1 := (abs_le.1 (hn s t)).2
  have h2 : dist s t ^ 2 ≤ (δ n : ℝ) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hst.le 2
  linarith [hρ s t]

/-- **Theorem 2.8.9** (van der Vaart and Wellner (2023), §2.8.3, p. 265), in the library's
conventions. For each `n` let `X_{n1}, …, X_{nn}` be i.i.d. with law `Pₙ` and let
`𝓕 = {f_t : t ∈ T}` be a class of measurable functions with a measurable envelope `F`, indexed
by a totally bounded semimetric space `(T, ρ)` with `P₀(f_s − f_t)² ≤ ρ(s, t)²` (for instance
the `L₂(P₀)` distance). Assume
* `Pₙ F² = O(1)` (as `‖F‖_{Pₙ,2} ≤ C` for all `n`) and the Lindeberg condition (2.8.6):
  `Pₙ F² 1{F ≥ η√n} → 0` for every `η > 0`;
* (2.8.5) in the `L₂` form `sup_{s,t} |Pₙ(f_s − f_t)² − P₀(f_s − f_t)²| → 0`;
* the uniform entropy condition `J(τ, 𝓕 | F) → 0` as `τ ↓ 0` (`uniformEntropyIntegral`);
* the covariances `Pₙ f_s f_t − Pₙ f_s Pₙ f_t` converge to `P₀ f_s f_t − P₀ f_s P₀ f_t`;
* (measurability) `𝓕` is pointwise separable and the symmetrized suprema of p. 296 are
  measurable.
Then `𝔾_{n,Pₙ} = √n(ℙₙ − Pₙ) ⇝ 𝔾_{P₀}` in `ℓ^∞(T)`: the limit is a tight Borel law with the
centered Gaussian marginals of covariance `P₀ f_s f_t − P₀ f_s P₀ f_t` (the `P₀`-Brownian bridge
covariance), and almost all of its paths are uniformly `ρ`-continuous.

**Deviations from the book.** The `L₂` distance replaces `ρ_P` in (2.8.5) (see the module
docstring); total boundedness of `T` and the convergence of covariances are hypotheses (the
book derives them from its other hypotheses, informally); the book's `F ≥ η√n` in (2.8.6) is
`F > η√n` here (equivalent as a condition for all `η`); measurability and the form of the
uniform entropy condition are the library's (see
`exists_weakConv_changingClasses_of_uniformEntropy`).
**Proof**: `exists_weakConv_changingLaws_of_uniformEntropy` with `𝓕ₙ = 𝓕`, and the `L₂`
condition from `tendsto_iSup_integral_sq_of_tendsto_semimetric`. -/
theorem exists_weakConv_seqLaws_of_uniformEntropy [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) (P₀ : Measure 𝒳) {f : T → 𝒳 → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hfF : ∀ t z, |f t z| ≤ F z) (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm F 2 (P n) ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F z) ∂P n) atTop (𝓝 0))
    (hρ : ∀ s t, ∫ z, (f s z - f t z) ^ 2 ∂P₀ ≤ dist s t ^ 2)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |∫ z, (f s z - f t z) ^ 2 ∂P n - ∫ z, (f s z - f t z) ^ 2 ∂P₀| ≤ ε)
    (hJ : Tendsto (uniformEntropyIntegral (range f) F) (𝓝[>] 0) (𝓝 0))
    (hsep : ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range f ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray (fun _ => f) n) δ)
        (x, e))
    (hcov : ∀ s t, Tendsto (fun n => ∫ z, (f s z - ∫ z', f s z' ∂P n) *
      (f t z - ∫ z', f t z' ∂P n) ∂P n) atTop
      (𝓝 (∫ z, (f s z - ∫ z', f s z' ∂P₀) * (f t z - ∫ z', f t z' ∂P₀) ∂P₀)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f t (x i) - ∫ z, f t z ∂P n)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P n) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => ∫ z, (f (c j) z - ∫ z', f (c j) z' ∂P₀) *
              (f (c l) z - ∫ z', f (c l) z' ∂P₀) ∂P₀))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  refine exists_weakConv_changingLaws_of_uniformEntropy (f := fun _ => f) (F := fun _ => F) hT
    (fun _ => hfm) (fun _ => hFm) (fun _ => hfF) hFb hLind
    (fun δ _ _ hδ0 => tendsto_iSup_integral_sq_of_tendsto_semimetric P₀ hρ hconv δ hδ0)
    (fun δ _ hδp hδ0 => hJ.comp (tendsto_nhdsWithin_iff.2
      ⟨NNReal.tendsto_coe.2 hδ0, Eventually.of_forall fun n => (hδp n : (0 : ℝ) < δ n)⟩))
    (fun _ => hsep) hmeas hcov hX

/-- **Non-vacuity of Theorem 2.8.9**: the one-point index set `T = Unit` with the half-line
indicator `f = 1_{(−∞, 0]}`, envelope `F = 1` and `Pₙ = P₀ = P` for an arbitrary law `P` on `ℝ`
satisfies all the hypotheses of `exists_weakConv_seqLaws_of_uniformEntropy`, so `𝔾ₙ f`
converges weakly to a law with marginals `N(0, P(f − Pf)²)`, a nondegenerate normal law whenever
`0 < P(−∞, 0] < 1`. -/
theorem exists_weakConv_seqLaws_indicator_example (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {X : ∀ n, (Fin n → ℝ) → LInf Unit}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i,
      ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (x i) -
        ∫ z, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z ∂P₀)) :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P₀) X atTop ν ∧
      ∀ k (c : Fin k → Unit) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun _ _ => ∫ z, ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z -
              ∫ z', (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z' ∂P₀) *
              ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z -
              ∫ z', (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z' ∂P₀) ∂P₀)) := by
  set f : Unit → ℝ → ℝ := fun _ => (Iic (0 : ℝ)).indicator fun _ => 1 with hf
  have hfm : ∀ t, Measurable (f t) := fun _ => measurable_const.indicator measurableSet_Iic
  have hfF : ∀ t z, |f t z| ≤ (fun _ : ℝ => (1 : ℝ)) z := fun _ z => by
    simp only [hf, indicator]; split_ifs <;> simp
  have hrange : range f = {(Iic (0 : ℝ)).indicator fun _ => 1} := range_const
  obtain ⟨ν, hν, -, hw, hm, -⟩ := exists_weakConv_seqLaws_of_uniformEntropy (P := fun _ => P₀)
    (T := Unit) (Set.finite_univ.totallyBounded) P₀ hfm measurable_const hfF
    ⟨1, fun n => by
      rw [eLpNorm_const _ two_ne_zero (NeZero.ne P₀)]
      simp⟩
    (fun η hη => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hη).eventually (eventually_ge_atTop 1))] with n hn
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      simp only [Function.comp_apply] at hn
      simp [indicator, not_lt.2 hn])
    (fun s t => by simp)
    (fun ε hε => Eventually.of_forall fun s t => by simp [hε.le])
    (by
      rw [hrange]
      refine tendsto_uniformEntropyIntegral_of_isVCClass ?_ (by
        rintro _ rfl; exact measurable_const.indicator measurableSet_Iic) measurable_const
        (by rintro _ rfl; exact hfF ())
      rw [image_singleton]
      exact isVCClass_singleton _)
    ⟨range f, subset_rfl, countable_range f, fun t =>
      ⟨fun _ => f t, fun _ => mem_range_self t, fun _ => tendsto_const_nhds⟩⟩
    (fun n δ _ e => by
      simp only [indepSignedSup, closePairIncr]
      exact Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
        ((((hfm p.1.1).const_mul _).sub ((hfm p.1.2).const_mul _)).comp
          (measurable_pi_apply i)).const_mul _).eNorm)
    (fun s t => tendsto_const_nhds) hX
  exact ⟨ν, hν, hw, hm⟩

end SeqLawsUniformEntropy

/-! ### Theorem 2.8.9 with the `L₂(P₀)` semimetric: total boundedness derived -/

section SeqLawsL2

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*} [PseudoMetricSpace T]

/-- **Total boundedness under the uniform entropy condition**, for an index set carrying (at
most) the `L₂(P₀)` distance: if `ρ(s, t) ≤ ‖f_s − f_t‖_{P₀,2}`, the envelope `F` is in
`L₂(P₀)`, `J(1, 𝓕 | F) < ∞` and `𝓕` is pointwise separable, then `(T, ρ)` is totally bounded
(the last paragraph of the proof of Theorem 2.5.2, p. 194, through
`exists_finite_net_of_uniformEntropy`). This supplies the total boundedness for `P₀` that the
book's Theorem 2.8.9 takes from its other hypotheses. -/
theorem totallyBounded_of_uniformEntropy_of_dist_le (P₀ : Measure 𝒳) [IsProbabilityMeasure P₀]
    {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hfF : ∀ t z, |f t z| ≤ F z) (hF2 : MemLp F 2 P₀)
    (hJ : uniformEntropyIntegral (range f) F 1 ≠ ⊤)
    (hsep : ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range f ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f t z)))
    (hdist : ∀ s t, dist s t ≤ (eLpNorm (f s - f t) 2 P₀).toReal) :
    TotallyBounded (univ : Set T) := by
  obtain ⟨𝓖, h𝓖, h𝓖c, happrox⟩ := hsep
  have h2F : MemLp (fun z => 2 * F z) 2 P₀ := hF2.const_mul 2
  have hps : IsPointwiseSeparable P₀ (range f) 𝓖 := by
    refine isPointwiseSeparable_of_forall h𝓖 h𝓖c ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨g, hg𝓖, hg⟩ := happrox t
    have hgm : ∀ k, Measurable (g k) := fun k => by
      obtain ⟨u, hu⟩ := h𝓖 (hg𝓖 k); rw [← hu]; exact hfm u
    have hgF : ∀ k z, |g k z| ≤ F z := fun k z => by
      obtain ⟨u, hu⟩ := h𝓖 (hg𝓖 k); rw [← hu]; exact hfF u z
    refine ⟨g, hg𝓖, tendsto_eLpNorm_sub_of_dominated h2F hgm (hfm t) (fun k z => ?_) hg, hg⟩
    calc |g k z - f t z| ≤ |g k z| + |f t z| := abs_sub _ _
      _ ≤ F z + F z := add_le_add (hgF k z) (hfF t z)
      _ = 2 * F z := by ring
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨S, hS, hnet⟩ := exists_finite_net_of_uniformEntropy hps
    (by rintro _ ⟨t, rfl⟩; exact hfm t) hFm (by rintro _ ⟨t, rfl⟩; exact hfF t) hF2 hJ hε
  have hidx : ∀ g : S, ∃ t, f t = g := fun g => hS g.2
  choose idx hidx using hidx
  refine ⟨range idx, finite_range idx, fun s _ => ?_⟩
  obtain ⟨g, hgS, hlt⟩ := hnet (f s) (mem_range_self s)
  refine mem_iUnion₂.2 ⟨idx ⟨g, hgS⟩, mem_range_self _, ?_⟩
  rw [Metric.mem_ball]
  refine (hdist s _).trans_lt ?_
  rw [hidx ⟨g, hgS⟩]
  exact ENNReal.toReal_lt_of_lt_ofReal hlt

/-- **Theorem 2.8.9** (van der Vaart and Wellner (2023), §2.8.3, p. 265) with `T` carrying the
`L₂(P₀)` distance `ρ(s, t) = ‖f_s − f_t‖_{P₀,2}`: the hypotheses of
`exists_weakConv_seqLaws_of_uniformEntropy` without total boundedness, which is derived from the
uniform entropy condition (`totallyBounded_of_uniformEntropy_of_dist_le`) under `P₀F² < ∞`.
The book does not state `P₀F² < ∞` (it is implicit in its use of `ρ_{P₀}` and `𝔾_{P₀}`). -/
theorem exists_weakConv_seqLaws_of_uniformEntropy_L2 [Nonempty T]
    {P : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (P n)]
    (P₀ : Measure 𝒳) [IsProbabilityMeasure P₀] {f : T → 𝒳 → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hfF : ∀ t z, |f t z| ≤ F z) (hF₀ : MemLp F 2 P₀)
    (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm F 2 (P n) ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F z) ∂P n) atTop (𝓝 0))
    (hdist : ∀ s t, dist s t = (eLpNorm (f s - f t) 2 P₀).toReal)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |∫ z, (f s z - f t z) ^ 2 ∂P n - ∫ z, (f s z - f t z) ^ 2 ∂P₀| ≤ ε)
    (hJ : Tendsto (uniformEntropyIntegral (range f) F) (𝓝[>] 0) (𝓝 0))
    (hsep : ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range f ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray (fun _ => f) n) δ)
        (x, e))
    (hcov : ∀ s t, Tendsto (fun n => ∫ z, (f s z - ∫ z', f s z' ∂P n) *
      (f t z - ∫ z', f t z' ∂P n) ∂P n) atTop
      (𝓝 (∫ z, (f s z - ∫ z', f s z' ∂P₀) * (f t z - ∫ z', f t z' ∂P₀) ∂P₀)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f t (x i) - ∫ z, f t z ∂P n)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P n) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => ∫ z, (f (c j) z - ∫ z', f (c j) z' ∂P₀) *
              (f (c l) z - ∫ z', f (c l) z' ∂P₀) ∂P₀))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hf2 : ∀ t, MemLp (f t) 2 P₀ := fun t =>
    memLp_two_of_abs_le_envelope (W := fun z t => f t z) hfm hF₀ (fun z t => hfF t z) t
  have hT := totallyBounded_of_uniformEntropy_of_dist_le P₀ hfm hFm hfF hF₀
    (uniformEntropyIntegral_ne_top_of_tendsto hJ 1) hsep (fun s t => (hdist s t).le)
  refine exists_weakConv_seqLaws_of_uniformEntropy hT P₀ hfm hFm hfF hFb hLind (fun s t => ?_)
    hconv hJ hsep hmeas hcov hX
  have hL : MemLp (f s - f t) 2 P₀ := (hf2 s).sub (hf2 t)
  rw [hdist, hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  have hI : ∫ z, ‖(f s - f t) z‖ ^ (2 : ℝ≥0∞).toReal ∂P₀ = ∫ z, (f s z - f t z) ^ 2 ∂P₀ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [sq_abs]
  rw [hI, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun z => sq_nonneg _)]
  norm_num

/-- **Non-vacuity of `exists_weakConv_seqLaws_of_uniformEntropy_L2`**: the one-point index set
with `f = 1_{(−∞, 0]}`, `F = 1` and `Pₙ = P₀` arbitrary on `ℝ`, as in
`exists_weakConv_seqLaws_indicator_example`; total boundedness is here derived. -/
theorem exists_weakConv_seqLaws_L2_indicator_example (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {X : ∀ n, (Fin n → ℝ) → LInf Unit}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i,
      ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (x i) -
        ∫ z, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z ∂P₀)) :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P₀) X atTop ν := by
  set f : Unit → ℝ → ℝ := fun _ => (Iic (0 : ℝ)).indicator fun _ => 1 with hf
  have hfm : ∀ t, Measurable (f t) := fun _ => measurable_const.indicator measurableSet_Iic
  have hfF : ∀ t z, |f t z| ≤ (fun _ : ℝ => (1 : ℝ)) z := fun _ z => by
    simp only [hf, indicator]; split_ifs <;> simp
  have hrange : range f = {(Iic (0 : ℝ)).indicator fun _ => 1} := range_const
  obtain ⟨ν, hν, -, hw, -, -⟩ := exists_weakConv_seqLaws_of_uniformEntropy_L2
    (P := fun _ => P₀) (T := Unit) P₀ hfm measurable_const hfF (memLp_const 1)
    ⟨1, fun n => by
      rw [eLpNorm_const _ two_ne_zero (NeZero.ne P₀)]
      simp⟩
    (fun η hη => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hη).eventually (eventually_ge_atTop 1))] with n hn
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      simp only [Function.comp_apply] at hn
      simp [indicator, not_lt.2 hn])
    (fun s t => by simp)
    (fun ε hε => Eventually.of_forall fun s t => by simp [hε.le])
    (by
      rw [hrange]
      refine tendsto_uniformEntropyIntegral_of_isVCClass ?_ (by
        rintro _ rfl; exact measurable_const.indicator measurableSet_Iic) measurable_const
        (by rintro _ rfl; exact hfF ())
      rw [image_singleton]
      exact isVCClass_singleton _)
    ⟨range f, subset_rfl, countable_range f, fun t =>
      ⟨fun _ => f t, fun _ => mem_range_self t, fun _ => tendsto_const_nhds⟩⟩
    (fun n δ _ e => by
      simp only [indepSignedSup, closePairIncr]
      exact Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
        ((((hfm p.1.1).const_mul _).sub ((hfm p.1.2).const_mul _)).comp
          (measurable_pi_apply i)).const_mul _).eNorm)
    (fun s t => tendsto_const_nhds) hX
  exact ⟨ν, hν, hw⟩

end SeqLawsL2

/-! ### Theorem 2.8.10: bracketing -/

section SeqLawsBracketing

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (P n)]
  {T : Type*} [PseudoMetricSpace T]

/-- **The bracketing CLT for i.i.d. rows with changing laws and classes** (van der Vaart and
Wellner (2023), §2.8.3, p. 265, and §2.11.3, p. 312). For each `n` let `X_{n1}, …, X_{nn}` be
i.i.d. with law `Pₙ`, and let `𝓕ₙ = {f_{n,t} : t ∈ T}` have measurable envelopes `Fₙ ∈ L₂(Pₙ)`
with the Lindeberg condition `Pₙ Fₙ² 1{Fₙ > η√n} → 0`, on a totally bounded semimetric space
`(T, ρ)`. If `sup_{ρ(s,t)<δₙ} Pₙ(f_{n,s} − f_{n,t})² → 0` and `J_[](δₙ, 𝓕ₙ, L₂(Pₙ)) → 0` for
every `δₙ ↓ 0`, and the covariances `Pₙ f_{n,s} f_{n,t} − Pₙ f_{n,s} Pₙ f_{n,t}` converge to `K`,
then `𝔾_{n,Pₙ} f_{n,t}` converges weakly in `ℓ^∞(T)` to a tight law with marginals
`N(0, (K(tⱼ, tₗ))ⱼₗ)` and almost surely uniformly `ρ`-continuous paths. With `Pₙ = P` this is
the library's Theorem 2.11.25 (`exists_weakConv_changingClasses_of_bracketing`), with the same
proof (Theorem 2.11.9 for the array `Z_{ni} = f_{n,t}(X_{ni})/√n`). -/
theorem exists_weakConv_changingLaws_of_bracketing [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hF2 : ∀ n, MemLp (F n) 2 (P n))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P n) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P n)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral (P n) (δ n) (range (f n))) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P n) *
      (f n t z - ∫ z', f n t z' ∂P n) ∂P n) atTop (𝓝 (K s t)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P n)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P n) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hX' : ∀ n x t, X n x t = ∑ i, (changingClassArray f n i (x i) t -
      ∫ y, changingClassArray f n i y t ∂P n) := fun n x t => by
    rw [hX, sum_changingClassArray_sub]
  have hf2 : ∀ n t, MemLp (f n t) 2 (P n) := fun n t =>
    memLp_two_of_abs_le_envelope (W := fun y t => f n t y) (fun t => hfm n t) (hF2 n)
      (fun y t => hfF n t y) t
  refine exists_weakConv_of_bracketing_of_lindeberg (𝒳 := fun _ => 𝒳) (m := fun n => n)
    (P := fun n _ => P n) (Z := changingClassArray f) hT (fun n i t => (hfm n t).const_mul _)
    hX' (fun n _ y => (Real.sqrt n)⁻¹ * F n y) (fun n _ => (hFm n).const_mul _)
    (fun n _ => (hF2 n).const_mul _) (fun n i y t => ?_) (fun η hη => ?_)
    (fun δ hδa hδp hδ0 => ?_) (fun δ hδa hδp hδ0 => ?_) (fun s t => ?_)
  · simp only [changingClassArray]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hfF n t y) (inv_nonneg.2 (Real.sqrt_nonneg _))
  · refine (hLind η hη).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_indicator_changingClassArray (P n) F hn η).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL2 δ hδa hδp hδ0)
      (fun _ => zero_le) fun n => ?_
    refine iSup_mono fun s => iSup_mono fun t => iSup_mono fun _ => ?_
    exact sum_lintegral_sq_changingClassArray_le (P n) f n s t
      ((hf2 n s).sub (hf2 n t)).integrable_sq
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hJ δ hδa hδp hδ0)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact l2BracketingIntegral_arrayClass_changingClassArray_le hn (P n) f _
  · refine (hK s t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_cov_changingClassArray (P n) f hn s t).symm

/-- **Theorem 2.8.10** (van der Vaart and Wellner (2023), §2.8.3, p. 265), in the library's
conventions. Let `𝓕 = {f_t : t ∈ T}` be a class of measurable functions with a measurable
envelope `F`, indexed by a totally bounded semimetric space `(T, ρ)` with
`P₀(f_s − f_t)² ≤ ρ(s, t)²`, and let `X_{n1}, …, X_{nn}` be i.i.d. with law `Pₙ`. Assume
`F ∈ L₂(Pₙ)` for every `n`, the Lindeberg condition (2.8.6), (2.8.5) in its `L₂` form, the
bracketing condition `J_[](δₙ, 𝓕, L₂(Pₙ)) → 0` for every `δₙ ↓ 0`, and the convergence of the
covariances to those of `P₀`. Then `𝔾_{n,Pₙ} ⇝ 𝔾_{P₀}` in `ℓ^∞(T)`, the limit identified as in
`exists_weakConv_seqLaws_of_uniformEntropy`.

**Deviations from the book.** The book's entropy integral is `∫₀^{δₙ} √log N_[](ε, 𝓕, L₂(Pₙ))`;
the library's `l2BracketingIntegral` uses `√(1 + log N_[])`. Since
`√(log N) ≤ √(1 + log N) ≤ 1 + √(log N)` and `δₙ → 0`, the two conditions "`→ 0` for every
`δₙ ↓ 0`" are equivalent (this comparison is not formalized). The `L₂` form of (2.8.5), total
boundedness for `ρ` (the book: for `ρ_{P₀}`) and convergence of covariances are as in Theorem
2.8.9 of the library. No measurability of the class is needed (as in the book). -/
theorem exists_weakConv_seqLaws_of_bracketing [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) (P₀ : Measure 𝒳) {f : T → 𝒳 → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hfF : ∀ t z, |f t z| ≤ F z) (hF2 : ∀ n, MemLp F 2 (P n))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F z) ∂P n) atTop (𝓝 0))
    (hρ : ∀ s t, ∫ z, (f s z - f t z) ^ 2 ∂P₀ ≤ dist s t ^ 2)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |∫ z, (f s z - f t z) ^ 2 ∂P n - ∫ z, (f s z - f t z) ^ 2 ∂P₀| ≤ ε)
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral (P n) (δ n) (range f)) atTop (𝓝 0))
    (hcov : ∀ s t, Tendsto (fun n => ∫ z, (f s z - ∫ z', f s z' ∂P n) *
      (f t z - ∫ z', f t z' ∂P n) ∂P n) atTop
      (𝓝 (∫ z, (f s z - ∫ z', f s z' ∂P₀) * (f t z - ∫ z', f t z' ∂P₀) ∂P₀)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f t (x i) - ∫ z, f t z ∂P n)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P n) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => ∫ z, (f (c j) z - ∫ z', f (c j) z' ∂P₀) *
              (f (c l) z - ∫ z', f (c l) z' ∂P₀) ∂P₀))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_changingLaws_of_bracketing (f := fun _ => f) (F := fun _ => F) hT
    (fun _ => hfm) (fun _ => hFm) (fun _ => hfF) hF2 hLind
    (fun δ _ _ hδ0 => tendsto_iSup_integral_sq_of_tendsto_semimetric P₀ hρ hconv δ hδ0) hJ hcov hX

/-- **Non-vacuity of Theorem 2.8.10**: the one-point index set `T = Unit` with
`f = 1_{(−∞, 0]}` and envelope `F = 1`, for an arbitrary sequence of laws `Pₙ` on `ℝ` whose
variances `Var_{Pₙ} f` converge to `Var_{P₀} f` (for instance `Pₙ = P₀`, or any `Pₙ` with
`Pₙ(−∞, 0] → P₀(−∞, 0]`), satisfies all the hypotheses of `exists_weakConv_seqLaws_of_bracketing`:
`𝔾_{n,Pₙ} f` converges to a law with marginals `N(0, Var_{P₀} f)`. -/
theorem exists_weakConv_seqLaws_bracketing_example (P : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (P n)] (P₀ : Measure ℝ)
    (hvar : Tendsto (fun n => ∫ z, ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z -
        ∫ z', (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z' ∂P n) *
        ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z -
        ∫ z', (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z' ∂P n) ∂P n) atTop
      (𝓝 (∫ z, ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z -
        ∫ z', (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z' ∂P₀) *
        ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z -
        ∫ z', (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z' ∂P₀) ∂P₀)))
    {X : ∀ n, (Fin n → ℝ) → LInf Unit}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i,
      ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (x i) -
        ∫ z, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z ∂P n)) :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P n) X atTop ν ∧
      ∀ k (c : Fin k → Unit) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun _ _ => ∫ z, ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z -
              ∫ z', (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z' ∂P₀) *
              ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z -
              ∫ z', (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z' ∂P₀) ∂P₀)) := by
  set f : Unit → ℝ → ℝ := fun _ => (Iic (0 : ℝ)).indicator fun _ => 1 with hf
  have hfm : ∀ t, Measurable (f t) := fun _ => measurable_const.indicator measurableSet_Iic
  have hfF : ∀ t z, |f t z| ≤ (fun _ : ℝ => (1 : ℝ)) z := fun _ z => by
    simp only [hf, indicator]; split_ifs <;> simp
  have hrange : range f = {(Iic (0 : ℝ)).indicator fun _ => 1} := range_const
  obtain ⟨ν, hν, -, hw, hm, -⟩ := exists_weakConv_seqLaws_of_bracketing (P := P)
    (T := Unit) (Set.finite_univ.totallyBounded) P₀ hfm measurable_const hfF
    (fun n => memLp_const 1)
    (fun η hη => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hη).eventually (eventually_ge_atTop 1))] with n hn
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      simp only [Function.comp_apply] at hn
      simp [indicator, not_lt.2 hn])
    (fun s t => by simp)
    (fun ε hε => Eventually.of_forall fun s t => by simp [hε.le])
    (fun δ _ _ hδ0 => by
      rw [hrange]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n => ENNReal.ofReal (δ n)) ?_ (fun _ => zero_le) fun n =>
          l2BracketingIntegral_singleton_le (P n) (hfm ()) ((memLp_const (1 : ℝ)).of_le
            (hfm ()).aestronglyMeasurable (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hfF () z).trans (by simp))) _
      have := ENNReal.tendsto_ofReal (NNReal.tendsto_coe.2 hδ0)
      simpa using this)
    (fun s t => hvar) hX
  exact ⟨ν, hν, hw, hm⟩

end SeqLawsBracketing

end EmpiricalProcess
