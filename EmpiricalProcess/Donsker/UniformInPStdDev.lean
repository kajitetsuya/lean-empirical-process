/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformInP
import EmpiricalProcess.Donsker.UniformInPSemimetric

/-!
# Theorems 2.8.9 and 2.8.10 with the standard-deviation semimetric

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.8.3
"Central Limit Theorem Under Sequences" (pp. 263–265). For each `n` let `X_{n1}, …, X_{nn}` be
i.i.d. with law `Pₙ`, let `𝔾_{n,Pₙ} = √n(ℙₙ − Pₙ)`, and let `𝓕 = {f_t : t ∈ T}`. The
standard-deviation semimetric of §2.8 (p. 259) is `ρ_P(f, g) = σ_P(f − g) = (Var_P(f − g))^{1/2}`
and display (2.8.5) reads `sup_{f,g ∈ 𝓕} |ρ_{Pₙ}(f, g) − ρ_{P₀}(f, g)| → 0`.

## The correct form of Theorems 2.8.9 and 2.8.10 for the standard-deviation semimetric

With (2.8.5) in this form, Theorems 2.8.9 and 2.8.10 (p. 265) are false as stated: `𝓕 = {id}`,
`Pₙ = N(0, 1)`, `P₀ = δ₀` satisfy every hypothesis while `𝔾_{n,Pₙ}(id) ∼ N(0, 1)` and
`𝔾_{P₀}(id) = 0` (`EmpiricalProcess.Donsker.UniformInPSemimetric`). The theorems here hold under
two additional conditions:

* **(C) convergence of the covariance functions**
  `cov_{Pₙ}(f_s, f_t) → cov_{P₀}(f_s, f_t)` for all `s, t`. The counterexample violates (C)
  and nothing else. By polarization, (C) follows from (2.8.5) when `𝓕` contains a constant
  function (`exists_weakConv_seqLaws_of_uniformEntropy_sd_of_const`).
* **(M) control of the means**: the mean functions `t ↦ Pₙ f_t` are asymptotically uniformly
  equicontinuous: for every `ε > 0` there is `δ > 0` such that eventually
  `|Pₙ f_s − Pₙ f_t| ≤ ε` whenever `ρ(s, t) < δ`. (M) holds when `sup_t |Pₙ f_t − P₀ f_t| → 0`
  and `t ↦ P₀ f_t` is uniformly `ρ`-continuous
  (`eventually_abs_integral_sub_le_of_tendsto_uniformly`), and it holds trivially when `T` is
  uniformly discrete.

(M) enters as follows. The equicontinuity step (Theorem 2.11.1) symmetrizes the uncentred class
and needs `sup_{ρ(s,t) < δₙ} Pₙ(f_s − f_t)² → 0`. Since
`Pₙ(f_s − f_t)² = Var_{Pₙ}(f_s − f_t) + (Pₙ f_s − Pₙ f_t)²`, the standard-deviation form of
(2.8.5) controls the first term and (M) the second (`tendsto_iSup_integral_sq_of_tendsto_sd`).

(M) is not necessary in the bracketing branch. The corrected Theorem 2.8.10 without (M) is in
`EmpiricalProcess.Statistics.UniformDonskerCenteredBracketing`, with proper all-row L2 envelopes,
strict Lindeberg tails, the library bracketing integral and explicit covariance convergence.
It also imposes no uniform bound on envelope means or second moments. Lindeberg gives
`PₙF = o(√n)`, so `F + PₙF` retains Lindeberg; the bracket map `[l,u] ↦ [l-Pₙu,u-Pₙl]` doubles
widths. The common original empirical process is retained through rowwise centering.
`EmpiricalProcess.Statistics.MFreeShiftedPairCLT` applies this theorem to an infinite class with
nonzero Gaussian limit, failure of (M), and divergent first and second envelope moments.
The corrected uniform-entropy Theorem 2.8.9 without (M) is in
`EmpiricalProcess.Statistics.UniformDonskerCenteredEntropy`. It retains an all-row original
envelope bound and covariance convergence, derives centered entropy and separants, and assumes
measurability of the ACTUAL centered local signed suprema.
`EmpiricalProcess.Statistics.MFreeUniformEntropyBounded` gives a nonzero infinite-class example
that violates (M). These statements do not remove (M) from the unchanged hypotheses below.

## Main results

* `tendsto_iSup_integral_sq_of_tendsto_sd`: the `L₂` condition of Theorem 2.11.1 from (2.8.5) in
  the standard-deviation form and (M).
* `exists_weakConv_seqLaws_of_uniformEntropy_sd`: **Theorem 2.8.9** (p. 265) with (2.8.5) in the
  book's standard-deviation form, under (C) and (M).
  `exists_weakConv_seqLaws_of_uniformEntropy_sd_of_const`: (C) derived when `𝓕` contains a
  constant. `exists_weakConv_seqLaws_of_uniformEntropy_sdDist`: `T` carries `ρ_{P₀}` itself, and
  total boundedness is derived from the uniform entropy condition.
* `exists_weakConv_seqLaws_of_bracketing_sd`: **Theorem 2.8.10** (p. 265) in the same form.
* Non-vacuity: `uniformPairLaw a b = (δ_a + δ_b)/2`, `Pₙ = uniformPairLaw (1 + mₙ) (3 + mₙ)`
  for any sequence `|mₙ| ≤ 1`, `P₀ = uniformPairLaw 1 3`, and the class `{0, c}` with
  `c(x) = max(0, min(x, 4))`, indexed by `{0, 1} ⊂ ℝ`. The limit has the nondegenerate covariance
  `(s, t) ↦ s t` (`exists_weakConv_seqLaws_sd_uniformPair_example`, `..._sdDist_...`,
  `..._bracketing_sd_...`). When `mₙ ↛ 0` (for instance `mₙ = (−1)ⁿ`), the `L₂` form of (2.8.5)
  fails (`not_tendsto_sq_semimetric_uniformPair`), so the wrappers of
  `EmpiricalProcess.Donsker.UniformInP` that assume that form
  (`exists_weakConv_seqLaws_of_uniformEntropy`, `exists_weakConv_seqLaws_of_uniformEntropy_L2`,
  `exists_weakConv_seqLaws_of_bracketing`) do not apply. The general changing-laws theorems
  there (`exists_weakConv_changingLaws_of_uniformEntropy`,
  `exists_weakConv_changingLaws_of_bracketing`) and Lemma 2.8.7 do apply; the theorems here
  are proved through them.

## Conventions

As in `EmpiricalProcess.Donsker.UniformInP`: `T` carries a pseudometric `ρ` dominating the
semimetric of the limit (here `σ_{P₀}(f_s − f_t) ≤ ρ(s, t)`), total boundedness of `(T, ρ)` is a
hypothesis of the general forms, the limit is identified through its Gaussian marginals, and the
uniform entropy, measurability and envelope conditions are those of the library.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Second moments, variances and means -/

section Moments

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `P(g − h)² = Var_P(g − h) + (Pg − Ph)²` for `g, h ∈ L₂(P)`. -/
theorem integral_sq_sub_eq_variance_add (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    {g h : 𝒳 → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ∫ z, (g z - h z) ^ 2 ∂μ = Var[g - h; μ] + (∫ z, g z ∂μ - ∫ z, h z ∂μ) ^ 2 := by
  rw [variance_eq_sub (hg.sub hh)]
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [integral_sub (hg.integrable one_le_two) (hh.integrable one_le_two)]
  ring

/-- `σ_P(g) ≤ ‖g‖_{P,2}`. -/
theorem sqrt_variance_le_eLpNorm_toReal (μ : Measure 𝒳) [IsProbabilityMeasure μ] {g : 𝒳 → ℝ}
    (hg : MemLp g 2 μ) : √Var[g; μ] ≤ (eLpNorm g 2 μ).toReal := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  have hI : ∫ z, ‖g z‖ ^ (2 : ℝ≥0∞).toReal ∂μ = ∫ z, g z ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [sq_abs]
  have h2 : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [hI, h2, ← Real.sqrt_eq_rpow]
  have hv := variance_le_expectation_sq (μ := μ) hg.aestronglyMeasurable
  exact Real.sqrt_le_sqrt (by simpa using hv)

end Moments

/-! ### The `L₂` condition from the standard-deviation form of (2.8.5) -/

section SdForm

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : ℕ → Measure 𝒳}
  {T : Type*} [PseudoMetricSpace T]

/-- **Control of the means from uniform convergence of the means** (condition (M) of the module
docstring): if `sup_t |Pₙ f_t − P₀ f_t| → 0` and `t ↦ P₀ f_t` is uniformly continuous on
`(T, ρ)`, then the means `t ↦ Pₙ f_t` are asymptotically uniformly equicontinuous. -/
theorem eventually_abs_integral_sub_le_of_tendsto_uniformly
    (P₀ : Measure 𝒳) {f : T → 𝒳 → ℝ}
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
      |∫ z, f t z ∂P n - ∫ z, f t z ∂P₀| ≤ ε)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ →
      |∫ z, f s z ∂P₀ - ∫ z, f t z ∂P₀| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s t, dist s t < δ →
      |∫ z, f s z ∂P n - ∫ z, f t z ∂P n| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hcont (ε / 3) (by positivity)
  refine ⟨δ, hδ, (hunif (ε / 3) (by positivity)).mono fun n hn s t hst => ?_⟩
  have h1 := abs_le.1 (hn s)
  have h2 := abs_le.1 (hn t)
  have h3 := abs_le.1 (h s t hst)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

variable [∀ n, IsProbabilityMeasure (P n)]

/-- **The `L₂` condition of Theorem 2.11.1 from the standard-deviation form of (2.8.5) and
control of the means** (van der Vaart and Wellner (2023), §2.8.3, p. 264). Let `f_t ∈ L₂(Pₙ)`
for all `n, t`, let `σ_{P₀}(f_s − f_t) ≤ ρ(s, t)`, and assume
* (2.8.5): `sup_{s,t} |σ_{Pₙ}(f_s − f_t) − σ_{P₀}(f_s − f_t)| → 0`;
* (M): for every `ε > 0` there is `δ > 0` with, eventually, `|Pₙ f_s − Pₙ f_t| ≤ ε` whenever
  `ρ(s, t) < δ`.
Then `sup_{ρ(s,t) < δₙ} Pₙ(f_s − f_t)² → 0` for every `δₙ → 0`. The proof uses
`Pₙ(f_s − f_t)² = Var_{Pₙ}(f_s − f_t) + (Pₙ f_s − Pₙ f_t)²`. -/
theorem tendsto_iSup_integral_sq_of_tendsto_sd (P₀ : Measure 𝒳) {f : T → 𝒳 → ℝ}
    (hf2 : ∀ n t, MemLp (f t) 2 (P n))
    (hρ : ∀ s t, √Var[f s - f t; P₀] ≤ dist s t)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |√Var[f s - f t; P n] - √Var[f s - f t; P₀]| < ε)
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s t, dist s t < δ →
      |∫ z, f s z ∂P n - ∫ z, f t z ∂P n| ≤ ε)
    (δ : ℕ → ℝ≥0) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
      ENNReal.ofReal (∫ z, (f s z - f t z) ^ 2 ∂P n)) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le_ofReal fun ε hε => ?_
  set a : ℝ := √(ε / 5) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = ε / 5 := Real.sq_sqrt (by positivity)
  obtain ⟨δm, hδm, hm⟩ := hmean a ha0
  have hδ' : ∀ᶠ n in atTop, (δ n : ℝ) < min a δm :=
    (NNReal.tendsto_coe.2 hδ0).eventually (gt_mem_nhds (lt_min ha0 hδm))
  filter_upwards [hconv a ha0, hm, hδ'] with n hn hmn hδn
  refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ENNReal.ofReal_le_ofReal ?_
  have hd : dist s t < min a δm := hst.trans hδn
  rw [integral_sq_sub_eq_variance_add (P n) (hf2 n s) (hf2 n t)]
  have h1 : √Var[f s - f t; P n] < 2 * a := by
    have := (abs_lt.1 (hn s t)).2
    linarith [hρ s t, min_le_left a δm]
  have h2 : Var[f s - f t; P n] ≤ 4 * a ^ 2 := by
    have h0 := Real.sqrt_nonneg (Var[f s - f t; P n])
    have := Real.sq_sqrt (variance_nonneg (f s - f t) (P n))
    nlinarith
  have h3 : |∫ z, f s z ∂P n - ∫ z, f t z ∂P n| ≤ a :=
    hmn s t (hd.trans_le (min_le_right _ _))
  have h4 : (∫ z, f s z ∂P n - ∫ z, f t z ∂P n) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  linarith

end SdForm

/-! ### Theorem 2.8.9 -/

section UniformEntropySd

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (P n)]
  {T : Type*} [PseudoMetricSpace T]

/-- **Theorem 2.8.9** (van der Vaart and Wellner (2023), §2.8.3, p. 265) with (2.8.5) in the
book's standard-deviation form. For each `n` let `X_{n1}, …, X_{nn}` be i.i.d. with law `Pₙ`
and let `𝓕 = {f_t : t ∈ T}` be a class of measurable functions with a measurable envelope `F`,
indexed by a totally bounded semimetric space `(T, ρ)` with `σ_{P₀}(f_s − f_t) ≤ ρ(s, t)`
(for instance `ρ = ρ_{P₀}`). Assume
* `Pₙ F² = O(1)` (as `‖F‖_{Pₙ,2} ≤ C` for all `n`) and the Lindeberg condition (2.8.6);
* (2.8.5): `sup_{s,t} |σ_{Pₙ}(f_s − f_t) − σ_{P₀}(f_s − f_t)| → 0`;
* (M), **control of the means**: for every `ε > 0` there is `δ > 0` with, eventually,
  `|Pₙ f_s − Pₙ f_t| ≤ ε` whenever `ρ(s, t) < δ`;
* (C), the covariances `Pₙ f_s f_t − Pₙ f_s Pₙ f_t` converge to `P₀ f_s f_t − P₀ f_s P₀ f_t`;
* the uniform entropy condition `J(τ, 𝓕 | F) → 0` as `τ ↓ 0`, and the library's measurability
  conditions (pointwise separability, measurable symmetrized suprema).
Then `𝔾_{n,Pₙ} ⇝ 𝔾_{P₀}` in `ℓ^∞(T)`: the limit is a tight Borel law with the centred Gaussian
marginals of covariance `P₀ f_s f_t − P₀ f_s P₀ f_t`, and almost all of its paths are uniformly
`ρ`-continuous.

**Deviations from the book.** (C) and (M) are added. Without (C) the theorem is false (see the
module docstring). (M) is used by this proof. A separate corrected M-free theorem is in
`EmpiricalProcess.Statistics.UniformDonskerCenteredEntropy`, with explicit ACTUAL centered
local signed-sup measurability and an all-row envelope bound; its nonzero infinite-class
example is in `EmpiricalProcess.Statistics.MFreeUniformEntropyBounded`.
The present theorem retains its original (M) and measurability premises.
Total boundedness of `T` is a hypothesis
(`exists_weakConv_seqLaws_of_uniformEntropy_sdDist` derives it for `ρ = ρ_{P₀}`). The other
conventions are those of `exists_weakConv_seqLaws_of_uniformEntropy`. The recorded counterexample
`𝓕 = {id}`, `Pₙ = N(0, 1)`, `P₀ = δ₀` satisfies (M) and violates (C).
**Proof**: `exists_weakConv_changingLaws_of_uniformEntropy` with `𝓕ₙ = 𝓕`, and the `L₂`
condition from `tendsto_iSup_integral_sq_of_tendsto_sd`. -/
theorem exists_weakConv_seqLaws_of_uniformEntropy_sd [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) (P₀ : Measure 𝒳) {f : T → 𝒳 → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hfF : ∀ t z, |f t z| ≤ F z) (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm F 2 (P n) ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F z) ∂P n) atTop (𝓝 0))
    (hρ : ∀ s t, √Var[f s - f t; P₀] ≤ dist s t)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |√Var[f s - f t; P n] - √Var[f s - f t; P₀]| < ε)
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s t, dist s t < δ →
      |∫ z, f s z ∂P n - ∫ z, f t z ∂P n| ≤ ε)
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
  obtain ⟨C, hC⟩ := hFb
  have hf2 : ∀ n t, MemLp (f t) 2 (P n) := fun n t =>
    memLp_two_of_abs_le_envelope (W := fun z t => f t z) hfm
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hC n) ENNReal.coe_lt_top)) (fun z t => hfF t z) t
  exact exists_weakConv_changingLaws_of_uniformEntropy (f := fun _ => f) (F := fun _ => F) hT
    (fun _ => hfm) (fun _ => hFm) (fun _ => hfF) ⟨C, hC⟩ hLind
    (fun δ _ _ hδ0 => tendsto_iSup_integral_sq_of_tendsto_sd P₀ hf2 hρ hconv hmean δ hδ0)
    (fun δ _ hδp hδ0 => hJ.comp (tendsto_nhdsWithin_iff.2
      ⟨NNReal.tendsto_coe.2 hδ0, Eventually.of_forall fun n => (hδp n : (0 : ℝ) < δ n)⟩))
    (fun _ => hsep) hmeas hcov hX

/-- **Theorem 2.8.9 with the standard-deviation form of (2.8.5), `𝓕` containing a constant**
(van der Vaart and Wellner (2023), §2.8.3, pp. 264–265). This has the hypotheses of
`exists_weakConv_seqLaws_of_uniformEntropy_sd`, with (C) replaced by `f_{t₀} = c` for some
`t₀ ∈ T` and `c ∈ ℝ`, and with `F ∈ L₂(P₀)`. The convergence of the covariances is then derived
from (2.8.5) by polarization (`tendsto_covariance_of_tendsto_sd`; this is the case in which the
book's remark on p. 264 is correct). Compared with the book, the added conditions are the
constant in `𝓕`, (M) and `P₀F² < ∞`, besides the conventions of
`exists_weakConv_seqLaws_of_uniformEntropy_sd` (total boundedness of `(T, ρ)` and
`σ_{P₀}(f_s − f_t) ≤ ρ(s, t)`, the library's uniform entropy, measurability and envelope
conditions). -/
theorem exists_weakConv_seqLaws_of_uniformEntropy_sd_of_const [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) (P₀ : Measure 𝒳) [IsProbabilityMeasure P₀]
    {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hfF : ∀ t z, |f t z| ≤ F z) (hF₀ : MemLp F 2 P₀)
    (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm F 2 (P n) ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F z) ∂P n) atTop (𝓝 0))
    (hρ : ∀ s t, √Var[f s - f t; P₀] ≤ dist s t)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |√Var[f s - f t; P n] - √Var[f s - f t; P₀]| < ε)
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s t, dist s t < δ →
      |∫ z, f s z ∂P n - ∫ z, f t z ∂P n| ≤ ε)
    {t₀ : T} {c : ℝ} (hc : f t₀ = fun _ => c)
    (hJ : Tendsto (uniformEntropyIntegral (range f) F) (𝓝[>] 0) (𝓝 0))
    (hsep : ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range f ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray (fun _ => f) n) δ)
        (x, e))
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
  obtain ⟨C, hC⟩ := hFb
  have hmem : ∀ g ∈ range f, (∀ n, MemLp g 2 (P n)) ∧ MemLp g 2 P₀ := by
    rintro _ ⟨t, rfl⟩
    exact ⟨fun n => memLp_two_of_abs_le_envelope (W := fun z t => f t z) hfm
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hC n) ENNReal.coe_lt_top)) (fun z t => hfF t z) t,
      memLp_two_of_abs_le_envelope (W := fun z t => f t z) hfm hF₀ (fun z t => hfF t z) t⟩
  have hd : ∀ g ∈ range f, ∀ h ∈ range f,
      Tendsto (fun n => √Var[g - h; P n]) atTop (𝓝 √Var[g - h; P₀]) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact Metric.tendsto_nhds.2 fun ε hε => (hconv ε hε).mono fun n hn => by
      rw [Real.dist_eq]; exact hn s t
  have hcov : ∀ s t, Tendsto (fun n => ∫ z, (f s z - ∫ z', f s z' ∂P n) *
      (f t z - ∫ z', f t z' ∂P n) ∂P n) atTop
      (𝓝 (∫ z, (f s z - ∫ z', f s z' ∂P₀) * (f t z - ∫ z', f t z' ∂P₀) ∂P₀)) := fun s t =>
    tendsto_covariance_of_tendsto_sd (𝓕 := range f) ⟨t₀, hc⟩ hmem hd _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  exact exists_weakConv_seqLaws_of_uniformEntropy_sd hT P₀ hfm hFm hfF ⟨C, hC⟩ hLind hρ hconv
    hmean hJ hsep hmeas hcov hX

/-- **Theorem 2.8.9 with `T` carrying the standard-deviation semimetric `ρ_{P₀}`**
(van der Vaart and Wellner (2023), §2.8.3, p. 265): `ρ(s, t) = σ_{P₀}(f_s − f_t)`. This has the
hypotheses of `exists_weakConv_seqLaws_of_uniformEntropy_sd` without total boundedness, which is
derived from the uniform entropy condition under `P₀F² < ∞`
(`totallyBounded_of_uniformEntropy_of_dist_le`, since `σ_{P₀} ≤ ‖·‖_{P₀,2}`). The book leaves
`P₀F² < ∞` implicit. -/
theorem exists_weakConv_seqLaws_of_uniformEntropy_sdDist [Nonempty T]
    (P₀ : Measure 𝒳) [IsProbabilityMeasure P₀] {f : T → 𝒳 → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hfF : ∀ t z, |f t z| ≤ F z) (hF₀ : MemLp F 2 P₀)
    (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm F 2 (P n) ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F z) ∂P n) atTop (𝓝 0))
    (hdist : ∀ s t, dist s t = √Var[f s - f t; P₀])
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |√Var[f s - f t; P n] - √Var[f s - f t; P₀]| < ε)
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s t, dist s t < δ →
      |∫ z, f s z ∂P n - ∫ z, f t z ∂P n| ≤ ε)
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
    (uniformEntropyIntegral_ne_top_of_tendsto hJ 1) hsep fun s t =>
      (hdist s t).trans_le (sqrt_variance_le_eLpNorm_toReal P₀ ((hf2 s).sub (hf2 t)))
  exact exists_weakConv_seqLaws_of_uniformEntropy_sd hT P₀ hfm hFm hfF hFb hLind
    (fun s t => (hdist s t).ge) hconv hmean hJ hsep hmeas hcov hX

end UniformEntropySd

/-! ### Theorem 2.8.10 -/

section BracketingSd

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (P n)]
  {T : Type*} [PseudoMetricSpace T]

/-- **Theorem 2.8.10** (van der Vaart and Wellner (2023), §2.8.3, p. 265) with (2.8.5) in the
book's standard-deviation form. Let `𝓕 = {f_t : t ∈ T}` be a class of measurable functions with
a measurable envelope `F ∈ L₂(Pₙ)` for every `n`, indexed by a totally bounded semimetric space
`(T, ρ)` with `σ_{P₀}(f_s − f_t) ≤ ρ(s, t)`. Assume the Lindeberg condition (2.8.6), (2.8.5),
the bracketing condition `J_[](δₙ, 𝓕, L₂(Pₙ)) → 0` for every `δₙ ↓ 0`, (M) and (C) (module
docstring). Then `𝔾_{n,Pₙ} ⇝ 𝔾_{P₀}` in `ℓ^∞(T)`, the limit identified as in
`exists_weakConv_seqLaws_of_uniformEntropy_sd`.

**Deviations from the book.** (C) and (M) are added as in Theorem 2.8.9; the book's theorem is
false without (C) (the counterexample of the module docstring has one-point brackets). The
bracketing integral is the library's `l2BracketingIntegral`, as in
`exists_weakConv_seqLaws_of_bracketing`. -/
theorem exists_weakConv_seqLaws_of_bracketing_sd [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) (P₀ : Measure 𝒳) {f : T → 𝒳 → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hfF : ∀ t z, |f t z| ≤ F z) (hF2 : ∀ n, MemLp F 2 (P n))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F z) ∂P n) atTop (𝓝 0))
    (hρ : ∀ s t, √Var[f s - f t; P₀] ≤ dist s t)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |√Var[f s - f t; P n] - √Var[f s - f t; P₀]| < ε)
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s t, dist s t < δ →
      |∫ z, f s z ∂P n - ∫ z, f t z ∂P n| ≤ ε)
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
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hf2 : ∀ n t, MemLp (f t) 2 (P n) := fun n t =>
    memLp_two_of_abs_le_envelope (W := fun z t => f t z) hfm (hF2 n) (fun z t => hfF t z) t
  exact exists_weakConv_changingLaws_of_bracketing (f := fun _ => f) (F := fun _ => F) hT
    (fun _ => hfm) (fun _ => hFm) (fun _ => hfF) hF2 hLind
    (fun δ _ _ hδ0 => tendsto_iSup_integral_sq_of_tendsto_sd P₀ hf2 hρ hconv hmean δ hδ0)
    hJ hcov hX

/-- A finitely indexed class has `J̃_[](δ, {g_i}, L₂(P)) ≤ δ √(1 + log #ι)` for measurable
`g_i ∈ L₂(P)`: the brackets `[g_i, g_i]` have size `0`. -/
theorem l2BracketingIntegral_range_le_of_finite {ι : Type*} [Finite ι] (Q : Measure 𝒳)
    {g : ι → 𝒳 → ℝ} (hgm : ∀ i, Measurable (g i)) (hg2 : ∀ i, MemLp (g i) 2 Q) (δ : ℝ) :
    l2BracketingIntegral Q δ (range g) ≤
      ENNReal.ofReal δ * entropyIntegrand (Nat.card ι : ℕ∞) := by
  have hN : ∀ ε : ℝ, 0 < ε →
      l2BracketingNumber Q (ENNReal.ofReal ε) (range g) ≤ (Nat.card ι : ℕ∞) := by
    intro ε hε
    unfold l2BracketingNumber bracketingNumber
    set e := (Finite.equivFin ι).symm
    refine iInf₂_le (Nat.card ι) ⟨fun k => (g (e k), g (e k)), fun k =>
      ⟨⟨hgm _, hgm _, hg2 _, hg2 _⟩, le_rfl, ?_⟩, ?_⟩
    · simp [l2BracketSize, ENNReal.ofReal_pos.2 hε]
    · rintro _ ⟨i, rfl⟩
      exact ⟨(Finite.equivFin ι) i, by simp [e], by simp [e]⟩
  calc l2BracketingIntegral Q δ (range g)
      ≤ ∫⁻ _ in Ioc (0 : ℝ) δ, entropyIntegrand (Nat.card ι : ℕ∞) := by
        unfold l2BracketingIntegral bracketingIntegral
        exact setLIntegral_mono' measurableSet_Ioc fun ε hε =>
          entropyIntegrand_mono (hN ε hε.1)
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

end BracketingSd

/-! ### Non-vacuity: a shifted two-point law -/

section Example

/-- The uniform law on two points, `(δ_a + δ_b)/2`. -/
noncomputable def uniformPairLaw (a b : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)

instance (a b : ℝ) : IsProbabilityMeasure (uniformPairLaw a b) :=
  ⟨by
    rw [uniformPairLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
      smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem integral_uniformPairLaw (a b : ℝ) (g : ℝ → ℝ) :
    ∫ z, g z ∂uniformPairLaw a b = (g a + g b) / 2 := by
  rw [uniformPairLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem variance_uniformPairLaw (a b : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Var[g; uniformPairLaw a b] = ((g a - g b) / 2) ^ 2 := by
  rw [variance_eq_integral hg.aemeasurable]
  simp only [integral_uniformPairLaw]
  ring

/-- The clamp `x ↦ max(0, min(x, 4))` of `ℝ` onto `[0, 4]`. -/
noncomputable def clampZeroFour (x : ℝ) : ℝ := max 0 (min x 4)

theorem clampZeroFour_of_mem {a : ℝ} (h0 : 0 ≤ a) (h4 : a ≤ 4) : clampZeroFour a = a := by
  rw [clampZeroFour, min_eq_left h4, max_eq_right h0]

/-- The class `{t · clampZeroFour : t ∈ {0, 1}}`, indexed by `{0, 1} ⊂ ℝ` with the distance of
`ℝ`. -/
noncomputable def scaledClamp (t : ({0, 1} : Set ℝ)) (x : ℝ) : ℝ := (t : ℝ) * clampZeroFour x

theorem measurable_scaledClamp (t : ({0, 1} : Set ℝ)) : Measurable (scaledClamp t) :=
  by unfold scaledClamp clampZeroFour; fun_prop

theorem coe_mem_zero_one_eq (t : ({0, 1} : Set ℝ)) : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  obtain ⟨x, hx⟩ := t
  simpa using hx

theorem abs_scaledClamp_le (t : ({0, 1} : Set ℝ)) (x : ℝ) : |scaledClamp t x| ≤ 4 := by
  have hc0 : 0 ≤ clampZeroFour x := le_max_left _ _
  have hc4 : clampZeroFour x ≤ 4 := max_le (by norm_num) (min_le_right _ _)
  rcases coe_mem_zero_one_eq t with h | h <;>
    simp only [scaledClamp, h, zero_mul, one_mul, abs_zero]
  · norm_num
  · rw [abs_of_nonneg hc0]; exact hc4

section Moments

variable {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hab : b = a + 2)
include ha0 ha2 hab

omit hab in
theorem clampZeroFour_of_nonneg_of_le_two : clampZeroFour a = a := by
  exact clampZeroFour_of_mem ha0 (by linarith)

theorem clampZeroFour_of_eq_add_two : clampZeroFour b = b :=
  clampZeroFour_of_mem (by linarith) (by linarith)

theorem integral_scaledClamp (t : ({0, 1} : Set ℝ)) :
    ∫ z, scaledClamp t z ∂uniformPairLaw a b = (t : ℝ) * ((a + b) / 2) := by
  rw [integral_uniformPairLaw]
  simp only [scaledClamp, clampZeroFour_of_nonneg_of_le_two ha0 ha2,
    clampZeroFour_of_eq_add_two ha0 ha2 hab]
  ring

theorem variance_scaledClamp_sub (s t : ({0, 1} : Set ℝ)) :
    Var[scaledClamp s - scaledClamp t; uniformPairLaw a b] = ((s : ℝ) - t) ^ 2 := by
  rw [variance_uniformPairLaw a b ((measurable_scaledClamp s).sub (measurable_scaledClamp t))]
  simp only [Pi.sub_apply, scaledClamp, clampZeroFour_of_nonneg_of_le_two ha0 ha2,
    clampZeroFour_of_eq_add_two ha0 ha2 hab]
  subst hab
  ring

theorem covariance_scaledClamp (s t : ({0, 1} : Set ℝ)) :
    ∫ z, (scaledClamp s z - ∫ z', scaledClamp s z' ∂uniformPairLaw a b) *
      (scaledClamp t z - ∫ z', scaledClamp t z' ∂uniformPairLaw a b) ∂uniformPairLaw a b =
      (s : ℝ) * t := by
  rw [integral_scaledClamp ha0 ha2 hab, integral_scaledClamp ha0 ha2 hab,
    integral_uniformPairLaw]
  simp only [scaledClamp, clampZeroFour_of_nonneg_of_le_two ha0 ha2,
    clampZeroFour_of_eq_add_two ha0 ha2 hab]
  subst hab
  ring

end Moments

theorem sqrt_variance_scaledClamp_sub {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hab : b = a + 2)
    (s t : ({0, 1} : Set ℝ)) :
    √Var[scaledClamp s - scaledClamp t; uniformPairLaw a b] = dist s t := by
  rw [variance_scaledClamp_sub ha0 ha2 hab, Real.sqrt_sq_eq_abs, Subtype.dist_eq, Real.dist_eq]

/-- Under `Pₙ = uniformPairLaw (1 + mₙ) (3 + mₙ)`, `|mₙ| ≤ 1`, the atoms lie in `[0, 4]`. -/
theorem uniformPair_shift_atoms {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ 1 + m ∧ 1 + m ≤ 2 ∧ 3 + m = 1 + m + 2 := by
  have := abs_le.1 hm
  exact ⟨by linarith, by linarith, by ring⟩

/-- The hypotheses (2.8.5), (M), `σ_{P₀}(f_s − f_t) = ρ(s, t)` and the library's regularity
conditions for the shifted two-point example, collected for the three examples below. -/
theorem scaledClamp_hypotheses {m : ℕ → ℝ} (hm : ∀ n, |m n| ≤ 1) :
    (∀ s t : ({0, 1} : Set ℝ), dist s t = √Var[scaledClamp s - scaledClamp t; uniformPairLaw 1 3])
    ∧ (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ({0, 1} : Set ℝ),
      |√Var[scaledClamp s - scaledClamp t; uniformPairLaw (1 + m n) (3 + m n)] -
        √Var[scaledClamp s - scaledClamp t; uniformPairLaw 1 3]| < ε)
    ∧ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s t : ({0, 1} : Set ℝ),
      dist s t < δ → |∫ z, scaledClamp s z ∂uniformPairLaw (1 + m n) (3 + m n) -
        ∫ z, scaledClamp t z ∂uniformPairLaw (1 + m n) (3 + m n)| ≤ ε)
    ∧ (∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) ((fun _ => (4 : ℝ)) z)
        ∂uniformPairLaw (1 + m n) (3 + m n)) atTop (𝓝 0))
    ∧ Tendsto (uniformEntropyIntegral (range scaledClamp) (fun _ => (4 : ℝ))) (𝓝[>] 0) (𝓝 0)
    ∧ (∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup
        (closePairIncr (changingClassArray (fun _ => scaledClamp) n) δ) (x, e)) := by
  have h13 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 ∧ (3 : ℝ) = 1 + 2 := by norm_num
  refine ⟨fun s t => (sqrt_variance_scaledClamp_sub h13.1 h13.2.1 h13.2.2 s t).symm,
    fun ε hε => Eventually.of_forall fun n s t => ?_, fun ε hε => ⟨1 / 2, by norm_num,
      Eventually.of_forall fun n s t hst => ?_⟩, fun η hη => ?_, ?_, fun n δ _ e => ?_⟩
  · obtain ⟨h0, h2, h3⟩ := uniformPair_shift_atoms (hm n)
    rw [sqrt_variance_scaledClamp_sub h0 h2 h3, sqrt_variance_scaledClamp_sub h13.1 h13.2.1
      h13.2.2, sub_self, abs_zero]
    exact hε
  · obtain ⟨h0, h2, h3⟩ := uniformPair_shift_atoms (hm n)
    have hst' : (s : ℝ) = t := by
      rw [Subtype.dist_eq, Real.dist_eq] at hst
      rcases coe_mem_zero_one_eq s with hs | hs <;> rcases coe_mem_zero_one_eq t with ht | ht <;>
        simp only [hs, ht] at hst ⊢ <;> norm_num at hst
    rw [integral_scaledClamp h0 h2 h3, integral_scaledClamp h0 h2 h3, hst', sub_self, abs_zero]
    exact hε.le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hη).eventually (eventually_ge_atTop 4))] with n hn
    symm
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply] at hn
    simp [indicator, not_lt.2 hn]
  · refine tendsto_uniformEntropyIntegral_of_isVCClass (isVCClass_of_isChain ?_)
      (by rintro _ ⟨t, rfl⟩; exact measurable_scaledClamp t) measurable_const
      (by rintro _ ⟨t, rfl⟩ z; exact abs_scaledClamp_le t z)
    have hmono : ∀ s t : ({0, 1} : Set ℝ), (s : ℝ) ≤ t →
        subgraph (scaledClamp s) ⊆ subgraph (scaledClamp t) := fun s t h p hp => by
      change p.2 < (s : ℝ) * clampZeroFour p.1 at hp
      change p.2 < (t : ℝ) * clampZeroFour p.1
      exact hp.trans_le (mul_le_mul_of_nonneg_right h (le_max_left _ _))
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ _ ⟨_, ⟨t, rfl⟩, rfl⟩ -
    rcases le_total (s : ℝ) t with h | h
    · exact Or.inl (hmono s t h)
    · exact Or.inr (hmono t s h)
  · simp only [indepSignedSup, closePairIncr]
    exact Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
      ((((measurable_scaledClamp p.1.1).const_mul _).sub
        ((measurable_scaledClamp p.1.2).const_mul _)).comp
          (measurable_pi_apply i)).const_mul _).eNorm

theorem eLpNorm_const_four_le (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    eLpNorm (fun _ : ℝ => (4 : ℝ)) 2 μ ≤ ((4 : ℝ≥0) : ℝ≥0∞) := by
  refine (eLpNorm_le_of_ae_bound (C := 4) aestronglyMeasurable_const
    (Eventually.of_forall fun _ => by norm_num)).trans ?_
  simp

/-- **Non-vacuity of Theorem 2.8.9 with the standard-deviation form of (2.8.5)**
(`exists_weakConv_seqLaws_of_uniformEntropy_sd_of_const`, hence
`exists_weakConv_seqLaws_of_uniformEntropy_sd`). Let `|mₙ| ≤ 1`, `Pₙ = (δ_{1+mₙ} + δ_{3+mₙ})/2`,
`P₀ = (δ₁ + δ₃)/2`, and `f_t = t · max(0, min(·, 4))` for `t ∈ T = {0, 1} ⊂ ℝ`, with envelope
`4`. All hypotheses hold, including (2.8.5), the constant `f_0 = 0` and (M), which holds
because `T` is discrete (`ρ(s, t) < 1/2` forces `s = t`), and
`𝔾_{n,Pₙ} ⇝` a law with centred Gaussian marginals of covariance `(s, t) ↦ s t`, which is
nondegenerate at `t = 1`. When `mₙ ↛ 0` the `L₂` form of (2.8.5) fails
(`not_tendsto_sq_semimetric_uniformPair`). -/
theorem exists_weakConv_seqLaws_sd_uniformPair_example {m : ℕ → ℝ} (hm : ∀ n, |m n| ≤ 1)
    {X : ∀ n, (Fin n → ℝ) → LInf ({0, 1} : Set ℝ)}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (scaledClamp t (x i) -
      ∫ z, scaledClamp t z ∂uniformPairLaw (1 + m n) (3 + m n))) :
    ∃ ν : Measure (LInf ({0, 1} : Set ℝ)), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => uniformPairLaw (1 + m n) (3 + m n)) X
        atTop ν ∧
      ∀ k (c : Fin k → ({0, 1} : Set ℝ)) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => (c j : ℝ) * (c l : ℝ))) := by
  have : Nonempty ({0, 1} : Set ℝ) := ⟨⟨0, by simp⟩⟩
  obtain ⟨hdist, hconv, hmean, hLind, hJ, hmeas⟩ := scaledClamp_hypotheses hm
  have h13 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 ∧ (3 : ℝ) = 1 + 2 := by norm_num
  obtain ⟨ν, hν, -, hw, hmarg, -⟩ := exists_weakConv_seqLaws_of_uniformEntropy_sd_of_const
    (P := fun n => uniformPairLaw (1 + m n) (3 + m n)) Set.finite_univ.totallyBounded
    (uniformPairLaw 1 3) measurable_scaledClamp measurable_const abs_scaledClamp_le
    (memLp_const 4) ⟨4, fun n => eLpNorm_const_four_le _⟩ hLind (fun s t => (hdist s t).ge) hconv
    hmean (t₀ := ⟨0, by simp⟩) (c := 0) (funext fun z => by simp [scaledClamp]) hJ
    ⟨range scaledClamp, subset_rfl, countable_range _, fun t =>
      ⟨fun _ => scaledClamp t, fun _ => mem_range_self t, fun _ => tendsto_const_nhds⟩⟩
    hmeas hX
  refine ⟨ν, hν, hw, fun k c g => ?_⟩
  rw [hmarg]
  simp only [covariance_scaledClamp h13.1 h13.2.1 h13.2.2]

/-- **Non-vacuity of `exists_weakConv_seqLaws_of_uniformEntropy_sdDist`**: the example of
`exists_weakConv_seqLaws_sd_uniformPair_example`, where the distance of `{0, 1} ⊂ ℝ` is
`ρ_{P₀}` and total boundedness is derived. -/
theorem exists_weakConv_seqLaws_sdDist_uniformPair_example {m : ℕ → ℝ} (hm : ∀ n, |m n| ≤ 1)
    {X : ∀ n, (Fin n → ℝ) → LInf ({0, 1} : Set ℝ)}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (scaledClamp t (x i) -
      ∫ z, scaledClamp t z ∂uniformPairLaw (1 + m n) (3 + m n))) :
    ∃ ν : Measure (LInf ({0, 1} : Set ℝ)), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => uniformPairLaw (1 + m n) (3 + m n)) X
        atTop ν := by
  have : Nonempty ({0, 1} : Set ℝ) := ⟨⟨0, by simp⟩⟩
  obtain ⟨hdist, hconv, hmean, hLind, hJ, hmeas⟩ := scaledClamp_hypotheses hm
  have h13 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 ∧ (3 : ℝ) = 1 + 2 := by norm_num
  obtain ⟨ν, hν, -, hw, -, -⟩ := exists_weakConv_seqLaws_of_uniformEntropy_sdDist
    (P := fun n => uniformPairLaw (1 + m n) (3 + m n)) (uniformPairLaw 1 3) measurable_scaledClamp
    measurable_const abs_scaledClamp_le (memLp_const 4) ⟨4, fun n => eLpNorm_const_four_le _⟩ hLind
    hdist hconv hmean hJ
    ⟨range scaledClamp, subset_rfl, countable_range _, fun t =>
      ⟨fun _ => scaledClamp t, fun _ => mem_range_self t, fun _ => tendsto_const_nhds⟩⟩
    hmeas (fun s t => by
      rw [covariance_scaledClamp h13.1 h13.2.1 h13.2.2]
      exact tendsto_const_nhds.congr fun n => by
        obtain ⟨h0, h2, h3⟩ := uniformPair_shift_atoms (hm n)
        exact (covariance_scaledClamp h0 h2 h3 s t).symm) hX
  exact ⟨ν, hν, hw⟩

/-- **Non-vacuity of Theorem 2.8.10 with the standard-deviation form of (2.8.5)**
(`exists_weakConv_seqLaws_of_bracketing_sd`): the example of
`exists_weakConv_seqLaws_sd_uniformPair_example`, with the bracketing condition from the two
one-point brackets (`l2BracketingIntegral_range_le_of_finite`). -/
theorem exists_weakConv_seqLaws_bracketing_sd_uniformPair_example {m : ℕ → ℝ}
    (hm : ∀ n, |m n| ≤ 1) {X : ∀ n, (Fin n → ℝ) → LInf ({0, 1} : Set ℝ)}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (scaledClamp t (x i) -
      ∫ z, scaledClamp t z ∂uniformPairLaw (1 + m n) (3 + m n))) :
    ∃ ν : Measure (LInf ({0, 1} : Set ℝ)), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => uniformPairLaw (1 + m n) (3 + m n)) X
        atTop ν := by
  have : Nonempty ({0, 1} : Set ℝ) := ⟨⟨0, by simp⟩⟩
  obtain ⟨hdist, hconv, hmean, hLind, -, -⟩ := scaledClamp_hypotheses hm
  have h13 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 ∧ (3 : ℝ) = 1 + 2 := by norm_num
  have hc2 : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ({0, 1} : Set ℝ)),
      MemLp (scaledClamp t) 2 μ := fun μ _ t =>
    (memLp_const (4 : ℝ)).of_le (measurable_scaledClamp t).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (abs_scaledClamp_le t z).trans (le_abs_self _))
  have hE : entropyIntegrand (Nat.card ({0, 1} : Set ℝ) : ℕ∞) ≠ ⊤ := by
    simp [entropyIntegrand]
  obtain ⟨ν, hν, -, hw, -, -⟩ := exists_weakConv_seqLaws_of_bracketing_sd
    (P := fun n => uniformPairLaw (1 + m n) (3 + m n)) Set.finite_univ.totallyBounded
    (uniformPairLaw 1 3) measurable_scaledClamp measurable_const abs_scaledClamp_le
    (fun n => memLp_const 4) hLind (fun s t => (hdist s t).ge) hconv hmean
    (fun δ _ _ hδ0 => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n => ENNReal.ofReal (δ n) * entropyIntegrand (Nat.card ({0, 1} : Set ℝ) : ℕ∞))
        ?_ (fun _ => zero_le) fun n =>
          l2BracketingIntegral_range_le_of_finite _ measurable_scaledClamp (hc2 _) _
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (NNReal.tendsto_coe.2 hδ0))
        (Or.inr hE)
      simpa using this)
    (fun s t => by
      rw [covariance_scaledClamp h13.1 h13.2.1 h13.2.2]
      exact tendsto_const_nhds.congr fun n => by
        obtain ⟨h0, h2, h3⟩ := uniformPair_shift_atoms (hm n)
        exact (covariance_scaledClamp h0 h2 h3 s t).symm) hX
  exact ⟨ν, hν, hw⟩

/-- **The `L₂` form of (2.8.5) fails in the example** when `mₙ ↛ 0` (for instance
`mₙ = (−1)ⁿ`): `Pₙ c² − P₀ c² = mₙ(mₙ + 4)` for `c = max(0, min(·, 4))`. So the wrappers
`exists_weakConv_seqLaws_of_uniformEntropy`, `exists_weakConv_seqLaws_of_uniformEntropy_L2` and
`exists_weakConv_seqLaws_of_bracketing`, which assume that form, do not apply, while the
standard-deviation form of (2.8.5) holds exactly (`ρ_{Pₙ} = ρ_{P₀}`). -/
theorem not_tendsto_sq_semimetric_uniformPair {m : ℕ → ℝ} (hm : ∀ n, |m n| ≤ 1)
    (hm0 : ¬ Tendsto m atTop (𝓝 0)) :
    ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ({0, 1} : Set ℝ),
      |∫ z, (scaledClamp s z - scaledClamp t z) ^ 2 ∂uniformPairLaw (1 + m n) (3 + m n) -
        ∫ z, (scaledClamp s z - scaledClamp t z) ^ 2 ∂uniformPairLaw 1 3| ≤ ε := by
  intro h
  apply hm0
  refine Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun n hn => ?_
  have h1 := hn ⟨1, by simp⟩ ⟨0, by simp⟩
  obtain ⟨h0, h2, h3⟩ := uniformPair_shift_atoms (hm n)
  have e1 : clampZeroFour (1 + m n) = 1 + m n := clampZeroFour_of_mem h0 (by linarith)
  have e2 : clampZeroFour (3 + m n) = 3 + m n := clampZeroFour_of_mem (by linarith) (by linarith)
  have e3 : clampZeroFour 1 = 1 := clampZeroFour_of_mem (by norm_num) (by norm_num)
  have e4 : clampZeroFour 3 = 3 := clampZeroFour_of_mem (by norm_num) (by norm_num)
  rw [integral_uniformPairLaw, integral_uniformPairLaw] at h1
  simp only [scaledClamp, e1, e2, e3, e4] at h1
  have key : (((1 : ℝ) * (1 + m n) - 0 * (1 + m n)) ^ 2 + (1 * (3 + m n) - 0 * (3 + m n)) ^ 2)
      / 2 - ((1 * 1 - 0 * 1) ^ 2 + (1 * 3 - 0 * 3) ^ 2) / 2 = m n * (m n + 4) := by
    ring
  rw [key] at h1
  have hm1 := abs_le.1 (hm n)
  have h4 : 3 * |m n| ≤ |m n * (m n + 4)| := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < m n + 4)]
    nlinarith [abs_nonneg (m n)]
  rw [Real.dist_eq, sub_zero]
  linarith [abs_nonneg (m n)]

end Example

end EmpiricalProcess
