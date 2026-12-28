/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.IndependenceBootstrap
import EmpiricalProcess.Donsker.UniformInP
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropy

/-!
# The bootstrap of the independence process (Theorem 3.9.3)

van der Vaart and Wellner (2023), §3.9, Theorem 3.9.3 (pp. 515–516). Let `(X₁, Y₁), (X₂, Y₂), …`
be i.i.d. with law `H` on `𝒳 × 𝒴`, with marginals `P` and `Q`, and let `ℙₙ`, `ℚₙ` be the
empirical measures of the `Xᵢ` and of the `Yᵢ`. Given the data, let `(X̂₁, Ŷ₁), …, (X̂ₙ, Ŷₙ)` be
i.i.d. from `ℙₙ × ℚₙ` with empirical measure `Ĥₙ`. Theorem 3.9.3 asserts that
`Ĝₙ = √n(Ĥₙ − ℙₙ × ℚₙ) ⇝ 𝔾_{P×Q}` in `ℓ^∞(𝓕 × 𝓖)` given almost every sequence of data.

## Main results

* `indepBootLaw z n = ℙₙ × ℚₙ`, the law from which the bootstrap sample is drawn, for a data
  sequence `z = ((x₁, y₁), (x₂, y₂), …)` (for `n = 0`, the product of the point masses at
  `x₁` and `y₁`, an arbitrary choice that does not affect the limit).
* `integral_prod_empiricalMeasure`: `∫ φ d(ℙₙ × ℚₘ) = n⁻¹ m⁻¹ ∑ᵢ ∑ⱼ φ(xᵢ, yⱼ)`.
* `integral_prod_sq_sub_mul`: the identity
  `(μ × ν)(f₁ × g₁ − f₂ × g₂)² = μf₁² νg₁² − 2 μ(f₁f₂) ν(g₁g₂) + μf₂² νg₂²` that reduces the
  semimetric on `𝓕 × 𝓖` to the classes of products `𝓕 · 𝓕` and `𝓖 · 𝓖`;
  `IsGlivenkoCantelli.ae_eventually_forall_abs_sub_le` puts a Glivenko–Cantelli class in the
  form used along a data sequence.
* `eventually_abs_integral_sq_indepBootLaw_sub_le`: **the uniform convergence of the semimetric**
  (the third condition in the proof, p. 516): almost surely
  `sup_{s,t} |(ℙₙ × ℚₙ)(h_s − h_t)² − (P × Q)(h_s − h_t)²| → 0`, when `{f_s f_t}` and
  `{g_s g_t}` are Glivenko–Cantelli and `PF², QG² < ∞`.
* `ae_weakConv_indepBoot`: **Theorem 3.9.3** for `Ĝₙ`: there is a tight Borel law `ν` on `ℓ^∞(T)`
  with centered Gaussian marginals of covariance `cov_{P×Q}(h_s, h_t)` (the `P × Q`-Brownian
  bridge covariance) and uniformly continuous paths such that, for `H^∞`-almost every data
  sequence, `Ĝₙ ⇝ ν` conditionally on the data. The law of the bootstrap sample given the data
  is the product `(ℙₙ × ℚₙ)ⁿ`, so conditional weak convergence is the library's `WeakConv` for
  these laws.
* `ae_weakConv_indepBoot_indicator_example`: non-vacuity (one product of half-line indicators
  under an arbitrary law `H` on `ℝ²`; a one-point, finite-dimensional instance).

## Setting and deviations from the book

* The class `𝓕 × 𝓖` is written `{h_t = f_t × g_t : t ∈ T}` with `h_t(x, y) = f_t(x) g_t(y)`,
  indexed by a semimetric space `(T, ρ)`; the book's `𝓕 × 𝓖` is `T = 𝓕 × 𝓖`. The semimetric
  is any one with `(P × Q)(h_s − h_t)² ≤ ρ(s, t)²` (for instance the `L₂(P × Q)` distance) for
  which `T` is totally bounded; the `L₂` distance replaces `ρ_{P×Q}` as in Theorem 2.8.9 of the
  library (`exists_weakConv_seqLaws_of_uniformEntropy`).
* Total boundedness of `(T, ρ)` is a hypothesis; the book derives it from the uniform entropy
  condition. (For `ρ` the `L₂(P × Q)` distance it could be obtained through
  `totallyBounded_of_uniformEntropy_of_dist_le`; that variant is not stated.)
* **The Glivenko–Cantelli step.** The book asserts the almost sure uniform convergence of
  `ρ_{ℙₙ×ℚₙ}` to `ρ_{P×Q}` on `𝓕 × 𝓖` without proof ("can be handled by the strong law of large
  numbers"). Here it is proved (`eventually_abs_integral_sq_indepBootLaw_sub_le`) from the
  Glivenko–Cantelli property, under `H`, of the classes `{f_s(x) f_t(x)}` and `{g_s(y) g_t(y)}`
  (for the convergence of the covariances also of `{f_t(x)}` and `{g_t(y)}`), which are
  hypotheses. These hold, for instance, for finite classes, and by Theorem 2.10.5
  (`isGlivenkoCantelli_compClass`, with `φ(u, v) = uv`) whenever `{f_t(x)}` and `{g_t(y)}` are
  pointwise separable and Glivenko–Cantelli with square-integrable envelopes. They follow from
  the book's hypotheses (separable `𝓕`, `𝓖`, the uniform entropy condition for `𝓕 × 𝓖`,
  square-integrable envelopes): `isGlivenkoCantelli_indepBoot_of_uniformEntropy`, and the
  theorem with them discharged is `ae_weakConv_indepBoot_of_uniformEntropy`, in
  `EmpiricalProcess.Statistics.IndependenceBootstrapEntropy`.
* Envelopes: `F`, `G` measurable with `HF², HG² < ∞` (`F × G` is then `P × Q`-square
  integrable); `F × G` is the envelope of the products. The book's further
  `H(F × G)² < ∞` is not used.
* Uniform entropy and measurability are the library's (see Theorem 2.8.9 there): the uniform
  entropy integral of `{h_t}` with envelope `F × G` tends to `0` at `0`, the class is pointwise
  separable, and the symmetrized suprema of p. 296 are measurable. The book's "separable
  classes" is replaced by these.
* The data are the canonical i.i.d. sequence (`canonLaw H`).

The derivation of the Glivenko–Cantelli hypotheses from the book's conditions is in
`EmpiricalProcess.Statistics.IndependenceBootstrapEntropy`. The second assertion of
Theorem 3.9.3, `Ẑₙ = √n(Ĥₙ − P̂ₙ × Q̂ₙ) ⇝ Z_{P×Q}`, and its consequences for the
critical values `ĉₙ` and the bootstrap test (p. 516) are in
`EmpiricalProcess.Statistics.IndependenceBootstrapZ`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-! ### Products of empirical measures -/

section Products

/-- The product of two empirical measures is the normalized sum of the point masses at the
pairs: `ℙₙ × ℚₘ = (nm)⁻¹ ∑ᵢ ∑ⱼ δ_{(xᵢ, yⱼ)}`. -/
theorem prod_empiricalMeasure {n m : ℕ} (x : Fin n → 𝒳) (y : Fin m → 𝒴) :
    (empiricalMeasure x).prod (empiricalMeasure y) =
      ((n : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹) • ∑ i, ∑ j, Measure.dirac (x i, y j) := by
  simp only [empiricalMeasure]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, ← Measure.sum_fintype,
    ← Measure.sum_fintype, Measure.prod_sum]
  simp_rw [Measure.dirac_prod_dirac]
  rw [Measure.sum_fintype, Fintype.sum_prod_type, smul_smul, mul_comm]

/-- `∫ φ d(ℙₙ × ℚₘ) = n⁻¹ m⁻¹ ∑ᵢ ∑ⱼ φ(xᵢ, yⱼ)` for measurable `φ`: the two-sample
`V`-statistic form used in the proof of Theorem 3.9.3 (p. 516). -/
theorem integral_prod_empiricalMeasure {n m : ℕ} (x : Fin n → 𝒳) (y : Fin m → 𝒴)
    {φ : 𝒳 × 𝒴 → ℝ} (hφ : Measurable φ) :
    ∫ z, φ z ∂(empiricalMeasure x).prod (empiricalMeasure y) =
      (n : ℝ)⁻¹ * (m : ℝ)⁻¹ * ∑ i, ∑ j, φ (x i, y j) := by
  rw [prod_empiricalMeasure, integral_smul_measure, integral_finsetSum_measure
    (fun i _ => integrable_finsetSum_measure.2 fun j _ =>
      integrable_dirac' hφ.stronglyMeasurable eNorm_lt_top)]
  simp_rw [integral_finsetSum_measure (fun j _ =>
      integrable_dirac' hφ.stronglyMeasurable eNorm_lt_top),
    integral_dirac' _ _ hφ.stronglyMeasurable]
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- **The squared distance on a product class** (proof of Theorem 3.9.3, p. 516): for product
functions,
`(μ × ν)(a × b − c × d)² = μa² νb² − 2 μ(ac) ν(bd) + μc² νd²`. -/
theorem integral_prod_sq_sub_mul {μ : Measure 𝒳} {ν : Measure 𝒴} [SFinite μ] [SFinite ν]
    {a c : 𝒳 → ℝ} {b d : 𝒴 → ℝ}
    (ha : Integrable (fun x => a x ^ 2) μ) (hac : Integrable (fun x => a x * c x) μ)
    (hc : Integrable (fun x => c x ^ 2) μ) (hb : Integrable (fun y => b y ^ 2) ν)
    (hbd : Integrable (fun y => b y * d y) ν) (hd : Integrable (fun y => d y ^ 2) ν) :
    ∫ p, (a p.1 * b p.2 - c p.1 * d p.2) ^ 2 ∂μ.prod ν =
      (∫ x, a x ^ 2 ∂μ) * (∫ y, b y ^ 2 ∂ν) -
        2 * ((∫ x, a x * c x ∂μ) * ∫ y, b y * d y ∂ν) +
        (∫ x, c x ^ 2 ∂μ) * ∫ y, d y ^ 2 ∂ν := by
  have hpt : ∀ p : 𝒳 × 𝒴, (a p.1 * b p.2 - c p.1 * d p.2) ^ 2 =
      a p.1 ^ 2 * b p.2 ^ 2 - 2 * ((a p.1 * c p.1) * (b p.2 * d p.2)) +
        c p.1 ^ 2 * d p.2 ^ 2 := fun p => by ring
  simp_rw [hpt]
  have h1 : Integrable (fun p : 𝒳 × 𝒴 => a p.1 ^ 2 * b p.2 ^ 2) (μ.prod ν) := ha.mul_prod hb
  have h2 : Integrable (fun p : 𝒳 × 𝒴 => 2 * ((a p.1 * c p.1) * (b p.2 * d p.2))) (μ.prod ν) :=
    (hac.mul_prod hbd).const_mul 2
  have h3 : Integrable (fun p : 𝒳 × 𝒴 => c p.1 ^ 2 * d p.2 ^ 2) (μ.prod ν) := hc.mul_prod hd
  have h12 : Integrable (fun p : 𝒳 × 𝒴 => a p.1 ^ 2 * b p.2 ^ 2 -
      2 * ((a p.1 * c p.1) * (b p.2 * d p.2))) (μ.prod ν) := h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    integral_prod_mul (fun x => a x ^ 2) (fun y => b y ^ 2),
    integral_prod_mul (fun x => a x * c x) (fun y => b y * d y),
    integral_prod_mul (fun x => c x ^ 2) (fun y => d y ^ 2)]

end Products

/-! ### The bootstrap law `ℙₙ × ℚₙ` -/

section BootLaw

/-- The first marginal `ℙₙ` of the bootstrap law, the empirical measure of `x₁, …, xₙ` for a data
sequence `z = ((x₁, y₁), (x₂, y₂), …)` (the point mass at `x₁` for `n = 0`). -/
noncomputable def indepBootMarginalFst (z : ℕ → 𝒳 × 𝒴) (n : ℕ) : Measure 𝒳 :=
  if n = 0 then Measure.dirac (z 0).1 else empiricalMeasure fun i : Fin n => (z i).1

/-- The second marginal `ℚₙ` of the bootstrap law (the point mass at `y₁` for `n = 0`). -/
noncomputable def indepBootMarginalSnd (z : ℕ → 𝒳 × 𝒴) (n : ℕ) : Measure 𝒴 :=
  if n = 0 then Measure.dirac (z 0).2 else empiricalMeasure fun i : Fin n => (z i).2

/-- **The law of the independence bootstrap sample** `ℙₙ × ℚₙ` (§3.9, p. 515) for a data
sequence `z`; for `n = 0` it is the point mass at `z₁`. -/
noncomputable def indepBootLaw (z : ℕ → 𝒳 × 𝒴) (n : ℕ) : Measure (𝒳 × 𝒴) :=
  (indepBootMarginalFst z n).prod (indepBootMarginalSnd z n)

instance isProbabilityMeasure_indepBootMarginalFst (z : ℕ → 𝒳 × 𝒴) (n : ℕ) :
    IsProbabilityMeasure (indepBootMarginalFst z n) := by
  unfold indepBootMarginalFst
  split_ifs with h
  · infer_instance
  · exact isProbabilityMeasure_empiricalMeasure _ (Nat.pos_of_ne_zero h)

instance isProbabilityMeasure_indepBootMarginalSnd (z : ℕ → 𝒳 × 𝒴) (n : ℕ) :
    IsProbabilityMeasure (indepBootMarginalSnd z n) := by
  unfold indepBootMarginalSnd
  split_ifs with h
  · infer_instance
  · exact isProbabilityMeasure_empiricalMeasure _ (Nat.pos_of_ne_zero h)

instance isProbabilityMeasure_indepBootLaw (z : ℕ → 𝒳 × 𝒴) (n : ℕ) :
    IsProbabilityMeasure (indepBootLaw z n) := by
  unfold indepBootLaw
  infer_instance

omit [MeasurableSpace 𝒴] in
theorem integrable_indepBootMarginalFst (z : ℕ → 𝒳 × 𝒴) (n : ℕ) {φ : 𝒳 → ℝ}
    (hφ : Measurable φ) : Integrable φ (indepBootMarginalFst z n) := by
  unfold indepBootMarginalFst
  split_ifs
  · exact integrable_dirac' hφ.stronglyMeasurable eNorm_lt_top
  · exact integrable_empiricalMeasure _ hφ

omit [MeasurableSpace 𝒳] in
theorem integrable_indepBootMarginalSnd (z : ℕ → 𝒳 × 𝒴) (n : ℕ) {φ : 𝒴 → ℝ}
    (hφ : Measurable φ) : Integrable φ (indepBootMarginalSnd z n) := by
  unfold indepBootMarginalSnd
  split_ifs
  · exact integrable_dirac' hφ.stronglyMeasurable eNorm_lt_top
  · exact integrable_empiricalMeasure _ hφ

omit [MeasurableSpace 𝒴] in
theorem integral_indepBootMarginalFst (z : ℕ → 𝒳 × 𝒴) {n : ℕ} (hn : 0 < n) {φ : 𝒳 → ℝ}
    (hφ : Measurable φ) :
    ∫ x, φ x ∂indepBootMarginalFst z n = (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i).1 := by
  have hn' : n ≠ 0 := hn.ne'
  simp only [indepBootMarginalFst, hn', ↓reduceIte]
  exact integral_empiricalMeasure _ hφ

omit [MeasurableSpace 𝒳] in
theorem integral_indepBootMarginalSnd (z : ℕ → 𝒳 × 𝒴) {n : ℕ} (hn : 0 < n) {φ : 𝒴 → ℝ}
    (hφ : Measurable φ) :
    ∫ y, φ y ∂indepBootMarginalSnd z n = (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i).2 := by
  have hn' : n ≠ 0 := hn.ne'
  simp only [indepBootMarginalSnd, hn', ↓reduceIte]
  exact integral_empiricalMeasure _ hφ

end BootLaw

/-! ### The Glivenko–Cantelli step -/

section GlivenkoCantelli

/-- **A Glivenko–Cantelli class along the canonical sequence**: if `𝓒` is `H`-Glivenko–Cantelli,
then for `H^∞`-almost every sequence `z`, for every `ε > 0`, eventually
`|n⁻¹ ∑_{i<n} c(zᵢ) − Hc| ≤ ε` for all `c ∈ 𝓒` simultaneously. -/
theorem IsGlivenkoCantelli.ae_eventually_forall_abs_sub_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {H : Measure 𝒵} [IsProbabilityMeasure H] {𝓒 : Set (𝒵 → ℝ)}
    (hGC : IsGlivenkoCantelli H 𝓒) :
    ∀ᵐ z ∂canonLaw H, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ c ∈ 𝓒,
      |(n : ℝ)⁻¹ * ∑ i : Fin n, c (z i) - ∫ w, c w ∂H| ≤ ε := by
  obtain ⟨-, Δ, -, hle, hlim⟩ := hGC
  filter_upwards [hlim] with z hz ε hε
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hz) (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.2 hε)] with n hn c hc
  have h1 : ENNReal.ofReal |empDev H canonSample n c z| ≤ ENNReal.ofReal ε :=
    ((le_iSup₂ (f := fun c (_ : c ∈ 𝓒) => ENNReal.ofReal |empDev H canonSample n c z|) c hc).trans
      (hle n z)).trans hn
  have h2 := (ENNReal.ofReal_le_ofReal_iff hε.le).1 h1
  rwa [empDev, ← Fin.sum_univ_eq_sum_range (fun i => c (canonSample i z)) n] at h2

/-- `|ab − AB| ≤ |a − A| |b| + |A| |b − B|`. -/
theorem abs_mul_sub_mul_le (a b A B : ℝ) : |a * b - A * B| ≤ |a - A| * |b| + |A| * |b - B| := by
  calc |a * b - A * B| = |(a - A) * b + A * (b - B)| := by ring_nf
    _ ≤ |(a - A) * b| + |A * (b - B)| := abs_add_le _ _
    _ = |a - A| * |b| + |A| * |b - B| := by rw [abs_mul, abs_mul]

variable {T : Type*}

/-- **The uniform convergence of the semimetric of `ℙₙ × ℚₙ`** (the third condition of the proof
of Theorem 3.9.3, p. 516), for a fixed data sequence `z`. Let `|f_t| ≤ F`, `|g_t| ≤ G` with
`PF², QG² < ∞`, and suppose that along `z`
* `sup_{s,t} |ℙₙ(f_s f_t) − P(f_s f_t)| → 0` and `sup_{s,t} |ℚₙ(g_s g_t) − Q(g_s g_t)| → 0`;
* `ℚₙ G² → QG²`.
Then `sup_{s,t} |(ℙₙ × ℚₙ)(h_s − h_t)² − (P × Q)(h_s − h_t)²| → 0` for
`h_t(x, y) = f_t(x) g_t(y)`. The proof expands both sides with `integral_prod_sq_sub_mul`. -/
theorem eventually_abs_integral_sq_indepBootLaw_sub_le (P : Measure 𝒳) (Q : Measure 𝒴)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (z : ℕ → 𝒳 × 𝒴)
    {f : T → 𝒳 → ℝ} {g : T → 𝒴 → ℝ} (hfm : ∀ t, Measurable (f t)) (hgm : ∀ t, Measurable (g t))
    {F : 𝒳 → ℝ} {G : 𝒴 → ℝ} (hGm : Measurable G)
    (hfF : ∀ t x, |f t x| ≤ F x) (hgG : ∀ t y, |g t y| ≤ G y)
    (hF2 : Integrable (fun x => F x ^ 2) P) (hG2 : Integrable (fun y => G y ^ 2) Q)
    (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ s t,
      |(n : ℝ)⁻¹ * ∑ i : Fin n, f s (z i).1 * f t (z i).1 - ∫ x, f s x * f t x ∂P| ≤ ε)
    (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ s t,
      |(n : ℝ)⁻¹ * ∑ i : Fin n, g s (z i).2 * g t (z i).2 - ∫ y, g s y * g t y ∂Q| ≤ ε)
    (hQG : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, G (z i).2 ^ 2) atTop
      (𝓝 (∫ y, G y ^ 2 ∂Q))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |∫ p, (f s p.1 * g s p.2 - f t p.1 * g t p.2) ^ 2 ∂indepBootLaw z n -
        ∫ p, (f s p.1 * g s p.2 - f t p.1 * g t p.2) ^ 2 ∂P.prod Q| ≤ ε := by
  intro ε hε
  set α := ∫ x, F x ^ 2 ∂P
  set β := ∫ y, G y ^ 2 ∂Q
  have hα : 0 ≤ α := integral_nonneg fun x => sq_nonneg _
  have hβ : 0 ≤ β := integral_nonneg fun y => sq_nonneg _
  set e := ε / (4 * (α + β + 1)) with he
  have hpos : 0 < 4 * (α + β + 1) := by positivity
  have he0 : 0 < e := div_pos hε hpos
  -- integrability of the products of members
  have hFG : ∀ s t x, |f s x * f t x| ≤ F x ^ 2 := fun s t x => by
    rw [abs_mul, sq]
    exact mul_le_mul (hfF s x) (hfF t x) (abs_nonneg _) ((abs_nonneg _).trans (hfF s x))
  have hGG : ∀ s t y, |g s y * g t y| ≤ G y ^ 2 := fun s t y => by
    rw [abs_mul, sq]
    exact mul_le_mul (hgG s y) (hgG t y) (abs_nonneg _) ((abs_nonneg _).trans (hgG s y))
  have hPint : ∀ s t, Integrable (fun x => f s x * f t x) P := fun s t =>
    hF2.mono' ((hfm s).mul (hfm t)).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hFG s t x)
  have hQint : ∀ s t, Integrable (fun y => g s y * g t y) Q := fun s t =>
    hG2.mono' ((hgm s).mul (hgm t)).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hGG s t y)
  have hsq : ∀ (φ : 𝒳 → ℝ), (fun x => φ x ^ 2) = fun x => φ x * φ x := fun φ => by
    funext x; ring
  have hsq' : ∀ (φ : 𝒴 → ℝ), (fun y => φ y ^ 2) = fun y => φ y * φ y := fun φ => by
    funext y; ring
  have hAb : ∀ s t, |∫ x, f s x * f t x ∂P| ≤ α := fun s t => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hF2
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hFG s t x)
  filter_upwards [hA e he0, hB e he0, hQG.eventually (ge_mem_nhds (lt_add_one β)),
    eventually_gt_atTop 0] with n hAn hBn hQn hn s t
  -- the bootstrap marginals
  set m₁ := indepBootMarginalFst z n
  set m₂ := indepBootMarginalSnd z n
  have hm₁ : ∀ s t, ∫ x, f s x * f t x ∂m₁ = (n : ℝ)⁻¹ * ∑ i : Fin n, f s (z i).1 * f t (z i).1 :=
    fun s t => integral_indepBootMarginalFst z hn ((hfm s).mul (hfm t))
  have hm₂ : ∀ s t, ∫ y, g s y * g t y ∂m₂ = (n : ℝ)⁻¹ * ∑ i : Fin n, g s (z i).2 * g t (z i).2 :=
    fun s t => integral_indepBootMarginalSnd z hn ((hgm s).mul (hgm t))
  have hbB : ∀ s t, |∫ y, g s y * g t y ∂m₂| ≤ β + 1 := fun s t => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_indepBootMarginalSnd z n (hGm.pow_const 2))
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hGG s t y)).trans ?_
    rw [integral_indepBootMarginalSnd z hn (hGm.pow_const 2)]
    exact hQn
  have hterm : ∀ s t, |(∫ x, f s x * f t x ∂m₁) * (∫ y, g s y * g t y ∂m₂) -
      (∫ x, f s x * f t x ∂P) * (∫ y, g s y * g t y ∂Q)| ≤ e * (α + β + 1) := fun s t => by
    refine (abs_mul_sub_mul_le _ _ _ _).trans ?_
    rw [hm₁, hm₂]
    have h1 := hAn s t
    have h2 := hBn s t
    have h3 := hbB s t
    rw [hm₂] at h3
    have h4 := hAb s t
    calc _ ≤ e * (β + 1) + α * e :=
          add_le_add (mul_le_mul h1 h3 (abs_nonneg _) he0.le)
            (mul_le_mul h4 h2 (abs_nonneg _) hα)
      _ = e * (α + β + 1) := by ring
  have hL : ∫ p, (f s p.1 * g s p.2 - f t p.1 * g t p.2) ^ 2 ∂indepBootLaw z n =
      (∫ x, f s x * f s x ∂m₁) * (∫ y, g s y * g s y ∂m₂) -
        2 * ((∫ x, f s x * f t x ∂m₁) * ∫ y, g s y * g t y ∂m₂) +
        (∫ x, f t x * f t x ∂m₁) * ∫ y, g t y * g t y ∂m₂ := by
    rw [indepBootLaw, integral_prod_sq_sub_mul
      (integrable_indepBootMarginalFst z n ((hfm s).pow_const 2))
      (integrable_indepBootMarginalFst z n ((hfm s).mul (hfm t)))
      (integrable_indepBootMarginalFst z n ((hfm t).pow_const 2))
      (integrable_indepBootMarginalSnd z n ((hgm s).pow_const 2))
      (integrable_indepBootMarginalSnd z n ((hgm s).mul (hgm t)))
      (integrable_indepBootMarginalSnd z n ((hgm t).pow_const 2)),
      hsq (f s), hsq (f t), hsq' (g s), hsq' (g t)]
  have hR : ∫ p, (f s p.1 * g s p.2 - f t p.1 * g t p.2) ^ 2 ∂P.prod Q =
      (∫ x, f s x * f s x ∂P) * (∫ y, g s y * g s y ∂Q) -
        2 * ((∫ x, f s x * f t x ∂P) * ∫ y, g s y * g t y ∂Q) +
        (∫ x, f t x * f t x ∂P) * ∫ y, g t y * g t y ∂Q := by
    rw [integral_prod_sq_sub_mul (by rw [hsq]; exact hPint s s) (hPint s t)
      (by rw [hsq]; exact hPint t t) (by rw [hsq']; exact hQint s s) (hQint s t)
      (by rw [hsq']; exact hQint t t), hsq (f s), hsq (f t), hsq' (g s), hsq' (g t)]
  rw [hL, hR]
  have k1 := hterm s s
  have k2 := hterm s t
  have k3 := hterm t t
  set u₁ := (∫ x, f s x * f s x ∂m₁) * (∫ y, g s y * g s y ∂m₂)
  set u₂ := (∫ x, f s x * f t x ∂m₁) * (∫ y, g s y * g t y ∂m₂)
  set u₃ := (∫ x, f t x * f t x ∂m₁) * (∫ y, g t y * g t y ∂m₂)
  set v₁ := (∫ x, f s x * f s x ∂P) * (∫ y, g s y * g s y ∂Q)
  set v₂ := (∫ x, f s x * f t x ∂P) * (∫ y, g s y * g t y ∂Q)
  set v₃ := (∫ x, f t x * f t x ∂P) * (∫ y, g t y * g t y ∂Q)
  have hε' : e * (α + β + 1) * 4 = ε := by
    rw [he]; field_simp
  calc |u₁ - 2 * u₂ + u₃ - (v₁ - 2 * v₂ + v₃)|
      = |(u₁ - v₁) - 2 * (u₂ - v₂) + (u₃ - v₃)| := by ring_nf
    _ ≤ |u₁ - v₁| + 2 * |u₂ - v₂| + |u₃ - v₃| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
        rw [abs_mul, abs_two]
    _ ≤ e * (α + β + 1) + 2 * (e * (α + β + 1)) + e * (α + β + 1) := by gcongr
    _ = ε := by rw [← hε']; ring

end GlivenkoCantelli

/-! ### Moments of product functions under product laws -/

section ProductMoments

variable {T : Type*}

/-- `‖F × G‖_{μ×ν,2} = (μF² νG²)^{1/2}` for probability measures and square-integrable `F`,
`G`. -/
theorem eLpNorm_prod_mul_two_eq {μ : Measure 𝒳} {ν : Measure 𝒴} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : 𝒳 → ℝ} {G : 𝒴 → ℝ} (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : Integrable (fun x => F x ^ 2) μ) (hG2 : Integrable (fun y => G y ^ 2) ν) :
    eLpNorm (fun p : 𝒳 × 𝒴 => F p.1 * G p.2) 2 (μ.prod ν) =
      ENNReal.ofReal (((∫ x, F x ^ 2 ∂μ) * ∫ y, G y ^ 2 ∂ν) ^ (2 : ℝ)⁻¹) := by
  have hm : Measurable fun p : 𝒳 × 𝒴 => F p.1 * G p.2 :=
    (hFm.comp measurable_fst).mul (hGm.comp measurable_snd)
  have hsq : Integrable (fun p : 𝒳 × 𝒴 => (F p.1 * G p.2) ^ 2) (μ.prod ν) := by
    simp_rw [mul_pow]
    exact hF2.mul_prod hG2
  have hL : MemLp (fun p : 𝒳 × 𝒴 => F p.1 * G p.2) 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq
  rw [hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 2
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, mul_pow]
  exact integral_prod_mul (fun x => F x ^ 2) (fun y => G y ^ 2)

/-- **The covariance of product functions under a product law**:
`cov_{μ×ν}(a × b, c × d) = μ(ac) ν(bd) − μa νb μc νd`. -/
theorem integral_prod_centered_mul_eq {μ : Measure 𝒳} {ν : Measure 𝒴} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a c : 𝒳 → ℝ} {b d : 𝒴 → ℝ} (ham : Measurable a)
    (hcm : Measurable c) (hbm : Measurable b) (hdm : Measurable d)
    (ha : Integrable (fun x => a x ^ 2) μ) (hc : Integrable (fun x => c x ^ 2) μ)
    (hb : Integrable (fun y => b y ^ 2) ν) (hd : Integrable (fun y => d y ^ 2) ν) :
    ∫ p, (a p.1 * b p.2 - ∫ q, a q.1 * b q.2 ∂μ.prod ν) *
        (c p.1 * d p.2 - ∫ q, c q.1 * d q.2 ∂μ.prod ν) ∂μ.prod ν =
      (∫ x, a x * c x ∂μ) * (∫ y, b y * d y ∂ν) -
        ((∫ x, a x ∂μ) * (∫ y, b y ∂ν)) * ((∫ x, c x ∂μ) * ∫ y, d y ∂ν) := by
  have hL : ∀ {u : 𝒳 → ℝ} {v : 𝒴 → ℝ}, Measurable u → Measurable v →
      Integrable (fun x => u x ^ 2) μ → Integrable (fun y => v y ^ 2) ν →
      MemLp (fun p : 𝒳 × 𝒴 => u p.1 * v p.2) 2 (μ.prod ν) := fun {u v} hu hv hu2 hv2 => by
    refine (memLp_two_iff_integrable_sq
      ((hu.comp measurable_fst).mul (hv.comp measurable_snd)).aestronglyMeasurable).2 ?_
    show Integrable (fun p : 𝒳 × 𝒴 => (u p.1 * v p.2) ^ 2) (μ.prod ν)
    simp_rw [mul_pow]
    exact hu2.mul_prod hv2
  refine (covariance_eq_sub (hL ham hbm ha hb) (hL hcm hdm hc hd)).trans ?_
  have e1 : (fun p : 𝒳 × 𝒴 => a p.1 * b p.2) * (fun p : 𝒳 × 𝒴 => c p.1 * d p.2) =
      fun p => (a p.1 * c p.1) * (b p.2 * d p.2) := by
    funext p; simp only [Pi.mul_apply]; ring
  rw [e1, integral_prod_mul (fun x => a x * c x) (fun y => b y * d y),
    integral_prod_mul a b, integral_prod_mul c d]

end ProductMoments

/-! ### Theorem 3.9.3 -/

section IndepBootCLT

variable {T : Type*}

/-- `ε`-criterion for convergence of a real sequence. -/
theorem tendsto_of_forall_eventually_abs_sub_le {u : ℕ → ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |u n - a| ≤ ε) : Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq]
  linarith

/-- Tight Borel laws on `ℓ^∞(T)` with the same integrals of `g ∘ coordVec c` for bounded
continuous `g` (the same finite-dimensional marginals) are equal (Lemma 1.5.3). -/
theorem measure_eq_of_integral_coordVec_eq {ν₁ ν₂ : Measure (LInf T)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₁ K)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₂ K)
    (hmarg : ∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, g (coordVec c z) ∂ν₁ = ∫ z, g (coordVec c z) ∂ν₂) : ν₁ = ν₂ := by
  refine measure_eq_of_map_coordVec_eq_of_isTight h₁ h₂ fun k c => ?_
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map (continuous_coordVec c).aemeasurable g.continuous.aestronglyMeasurable,
    integral_map (continuous_coordVec c).aemeasurable g.continuous.aestronglyMeasurable]
  exact hmarg k c g

variable [PseudoMetricSpace T]

/-- **Theorem 3.9.3** (van der Vaart and Wellner (2023), §3.9, pp. 515–516), for the bootstrap
process `Ĝₙ = √n(Ĥₙ − ℙₙ × ℚₙ)`. Let `H` be a law on `𝒳 × 𝒴` with marginals `P`, `Q`, and let
`h_t(x, y) = f_t(x) g_t(y)`, `t ∈ T`, with measurable `|f_t| ≤ F`, `|g_t| ≤ G`,
`HF², HG² < ∞`. Assume:
* `(T, ρ)` is totally bounded and `(P × Q)(h_s − h_t)² ≤ ρ(s, t)²`;
* the uniform entropy condition for `{h_t}` with envelope `F × G` (`J(τ) → 0` as `τ ↓ 0`), and
  the library's measurability conditions (pointwise separability of `{h_t}` and measurable
  symmetrized suprema);
* the classes `{f_s(x) f_t(x)}`, `{f_t(x)}`, `{g_s(y) g_t(y)}`, `{g_t(y)}` (as functions on
  `𝒳 × 𝒴`) are `H`-Glivenko–Cantelli.
Then there is a tight Borel law `ν` on `ℓ^∞(T)` whose marginals are centered Gaussian with the
covariance `cov_{P×Q}(h_s, h_t)` of the `P × Q`-Brownian bridge, almost all of whose paths are
uniformly `ρ`-continuous, such that for `H^∞`-almost every data sequence `z`,
`Ĝₙ ⇝ ν` under the bootstrap laws `(ℙₙ × ℚₙ)ⁿ` (given the data).

**Proof** (the book's): Theorem 2.8.9 (`exists_weakConv_seqLaws_of_uniformEntropy`) with
`Pₙ = ℙₙ × ℚₙ` for each data sequence, whose conditions hold almost surely:
`(ℙₙ × ℚₙ)(F × G)² = ℙₙF² ℚₙG² = O(1)` (strong law), the Lindeberg condition
(`ae_tendsto_lindeberg_prodEmp`), the uniform convergence of the semimetrics
(`eventually_abs_integral_sq_indepBootLaw_sub_le` and the Glivenko–Cantelli hypotheses) and of the
covariances. The limit does not depend on the data sequence (Lemma 1.5.3). Deviations: see the
module docstring. -/
theorem ae_weakConv_indepBoot [Nonempty T] (hT : TotallyBounded (univ : Set T))
    (H : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure H] {f : T → 𝒳 → ℝ} {g : T → 𝒴 → ℝ}
    (hfm : ∀ t, Measurable (f t)) (hgm : ∀ t, Measurable (g t)) {F : 𝒳 → ℝ} {G : 𝒴 → ℝ}
    (hFm : Measurable F) (hGm : Measurable G)
    (hfF : ∀ t x, |f t x| ≤ F x) (hgG : ∀ t y, |g t y| ≤ G y)
    (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) H)
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) H)
    (hρ : ∀ s t, ∫ p, (f s p.1 * g s p.2 - f t p.1 * g t p.2) ^ 2
      ∂(H.map Prod.fst).prod (H.map Prod.snd) ≤ dist s t ^ 2)
    (hJ : Tendsto (uniformEntropyIntegral (range fun t (p : 𝒳 × 𝒴) => f t p.1 * g t p.2)
      (fun p => F p.1 * G p.2)) (𝓝[>] 0) (𝓝 0))
    (hsep : ∃ 𝓖 : Set (𝒳 × 𝒴 → ℝ), 𝓖 ⊆ range (fun t (p : 𝒳 × 𝒴) => f t p.1 * g t p.2) ∧
      𝓖.Countable ∧ ∀ t, ∃ φ : ℕ → 𝒳 × 𝒴 → ℝ, (∀ k, φ k ∈ 𝓖) ∧
        ∀ p, Tendsto (fun k => φ k p) atTop (𝓝 (f t p.1 * g t p.2)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (fun _ t (p : 𝒳 × 𝒴) => f t p.1 * g t p.2) n) δ) (x, e))
    (hGCff : IsGlivenkoCantelli H (range fun q : T × T => fun z : 𝒳 × 𝒴 => f q.1 z.1 * f q.2 z.1))
    (hGCgg : IsGlivenkoCantelli H (range fun q : T × T => fun z : 𝒳 × 𝒴 => g q.1 z.2 * g q.2 z.2))
    (hGCf : IsGlivenkoCantelli H (range fun t => fun z : 𝒳 × 𝒴 => f t z.1))
    (hGCg : IsGlivenkoCantelli H (range fun t => fun z : 𝒳 × 𝒴 => g t z.2))
    {X : (ℕ → 𝒳 × 𝒴) → ∀ n, (Fin n → 𝒳 × 𝒴) → LInf T}
    (hX : ∀ z n x t, X z n x t = (Real.sqrt n)⁻¹ * ∑ i,
      (f t (x i).1 * g t (x i).2 - ∫ p, f t p.1 * g t p.2 ∂indepBootLaw z n)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → T) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, φ (coordVec c z) ∂ν =
          ∫ v, φ v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => ∫ p, (f (c j) p.1 * g (c j) p.2 -
              ∫ q, f (c j) q.1 * g (c j) q.2 ∂(H.map Prod.fst).prod (H.map Prod.snd)) *
              (f (c l) p.1 * g (c l) p.2 -
              ∫ q, f (c l) q.1 * g (c l) q.2 ∂(H.map Prod.fst).prod (H.map Prod.snd))
              ∂(H.map Prod.fst).prod (H.map Prod.snd)))) ∧
      (∀ᵐ w ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |w s - w t| ≤ ε) ∧
      ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        (X z) atTop ν := by
  set P := H.map Prod.fst
  set Q := H.map Prod.snd
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF (Classical.arbitrary T) x)
  have hG0 : ∀ y, 0 ≤ G y := fun y => (abs_nonneg _).trans (hgG (Classical.arbitrary T) y)
  have hFP : Integrable (fun x => F x ^ 2) P :=
    (integrable_map_measure (hFm.pow_const 2).aestronglyMeasurable
      measurable_fst.aemeasurable).2 hF2
  have hGQ : Integrable (fun y => G y ^ 2) Q :=
    (integrable_map_measure (hGm.pow_const 2).aestronglyMeasurable
      measurable_snd.aemeasurable).2 hG2
  have hmapP : ∀ {φ : 𝒳 → ℝ}, Measurable φ → ∫ x, φ x ∂P = ∫ z, φ z.1 ∂H := fun hφ =>
    integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable
  have hmapQ : ∀ {φ : 𝒴 → ℝ}, Measurable φ → ∫ y, φ y ∂Q = ∫ z, φ z.2 ∂H := fun hφ =>
    integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable
  have hsqP : ∀ t, Integrable (fun x => f t x ^ 2) P := fun t =>
    hFP.mono' ((hfm t).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f t x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfF t x) 2)
  have hsqQ : ∀ t, Integrable (fun y => g t y ^ 2) Q := fun t =>
    hGQ.mono' ((hgm t).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (g t y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgG t y) 2)
  -- the almost sure events
  have hmap0 : (canonLaw H).map (canonSample 0) = H := map_canonSample H 0
  have hSLLN : ∀ {φ : 𝒳 × 𝒴 → ℝ}, Measurable φ → Integrable φ H → ∀ᵐ z ∂canonLaw H,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i)) atTop (𝓝 (∫ w, φ w ∂H)) := by
    intro φ hφ hφi
    have := ae_tendsto_mean_comp (μ := canonLaw H) measurable_canonSample
      (fun i j hij => (iIndepFun_canonSample H).indepFun hij) (identDistrib_canonSample H) hφ
      (by rw [hmap0]; exact hφi)
    rw [hmap0] at this
    exact this
  have hgood : ∀ᵐ z ∂canonLaw H,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ c ∈ range fun q : T × T => fun z : 𝒳 × 𝒴 =>
        f q.1 z.1 * f q.2 z.1, |(n : ℝ)⁻¹ * ∑ i : Fin n, c (z i) - ∫ w, c w ∂H| ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ c ∈ range fun q : T × T => fun z : 𝒳 × 𝒴 =>
        g q.1 z.2 * g q.2 z.2, |(n : ℝ)⁻¹ * ∑ i : Fin n, c (z i) - ∫ w, c w ∂H| ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ c ∈ range fun t => fun z : 𝒳 × 𝒴 => f t z.1,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, c (z i) - ∫ w, c w ∂H| ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ c ∈ range fun t => fun z : 𝒳 × 𝒴 => g t z.2,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, c (z i) - ∫ w, c w ∂H| ≤ ε) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, F (z i).1 ^ 2) atTop
        (𝓝 (∫ w, F w.1 ^ 2 ∂H)) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, G (z i).2 ^ 2) atTop
        (𝓝 (∫ w, G w.2 ^ 2 ∂H)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, (if ε * √(n : ℝ) < |F (z i).1 * G (z j).2| then
          F (z i).1 ^ 2 * G (z j).2 ^ 2 else 0)) atTop (𝓝 0)) := by
    filter_upwards [hGCff.ae_eventually_forall_abs_sub_le, hGCgg.ae_eventually_forall_abs_sub_le,
      hGCf.ae_eventually_forall_abs_sub_le, hGCg.ae_eventually_forall_abs_sub_le,
      hSLLN ((hFm.comp measurable_fst).pow_const 2) hF2,
      hSLLN ((hGm.comp measurable_snd).pow_const 2) hG2,
      ae_tendsto_lindeberg_prodEmp_canon H hFm hGm hF2 hG2] with z h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  -- the conclusion of `exists_weakConv_seqLaws_of_uniformEntropy` at a good data sequence
  set K : T → T → ℝ := fun s t => ∫ p, (f s p.1 * g s p.2 -
      ∫ q, f s q.1 * g s q.2 ∂P.prod Q) * (f t p.1 * g t p.2 -
      ∫ q, f t q.1 * g t q.2 ∂P.prod Q) ∂P.prod Q with hK
  have hlim : ∀ z, ((∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ c ∈ range fun q : T × T =>
        fun z : 𝒳 × 𝒴 => f q.1 z.1 * f q.2 z.1,
          |(n : ℝ)⁻¹ * ∑ i : Fin n, c (z i) - ∫ w, c w ∂H| ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ c ∈ range fun q : T × T => fun z : 𝒳 × 𝒴 =>
        g q.1 z.2 * g q.2 z.2, |(n : ℝ)⁻¹ * ∑ i : Fin n, c (z i) - ∫ w, c w ∂H| ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ c ∈ range fun t => fun z : 𝒳 × 𝒴 => f t z.1,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, c (z i) - ∫ w, c w ∂H| ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ c ∈ range fun t => fun z : 𝒳 × 𝒴 => g t z.2,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, c (z i) - ∫ w, c w ∂H| ≤ ε) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, F (z i).1 ^ 2) atTop
        (𝓝 (∫ w, F w.1 ^ 2 ∂H)) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, G (z i).2 ^ 2) atTop
        (𝓝 (∫ w, G w.2 ^ 2 ∂H)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, (if ε * √(n : ℝ) < |F (z i).1 * G (z j).2| then
          F (z i).1 ^ 2 * G (z j).2 ^ 2 else 0)) atTop (𝓝 0))) →
      ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n) (X z) atTop ν ∧
        (∀ k (c : Fin k → T) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ w, φ (coordVec c w) ∂ν =
            ∫ v, φ v ∂(ProbabilityTheory.multivariateGaussian 0
              (Matrix.of fun j l => K (c j) (c l)))) ∧
        ∀ᵐ w ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |w s - w t| ≤ ε := by
    rintro z ⟨hAz, hBz, hA1z, hB1z, hFz, hGz, hLz⟩
    -- sequence forms of the Glivenko–Cantelli statements
    have hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ s t,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, f s (z i).1 * f t (z i).1 - ∫ x, f s x * f t x ∂P| ≤ ε :=
      fun ε hε => (hAz ε hε).mono fun n hn s t => by
        rw [hmapP (φ := fun x => f s x * f t x) ((hfm s).mul (hfm t))]
        exact hn _ ⟨(s, t), rfl⟩
    have hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ s t,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, g s (z i).2 * g t (z i).2 - ∫ y, g s y * g t y ∂Q| ≤ ε :=
      fun ε hε => (hBz ε hε).mono fun n hn s t => by
        rw [hmapQ (φ := fun y => g s y * g t y) ((hgm s).mul (hgm t))]
        exact hn _ ⟨(s, t), rfl⟩
    have hA1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, f t (z i).1 - ∫ x, f t x ∂P| ≤ ε :=
      fun ε hε => (hA1z ε hε).mono fun n hn t => by
        rw [hmapP (hfm t)]
        exact hn _ ⟨t, rfl⟩
    have hB1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, g t (z i).2 - ∫ y, g t y ∂Q| ≤ ε :=
      fun ε hε => (hB1z ε hε).mono fun n hn t => by
        rw [hmapQ (hgm t)]
        exact hn _ ⟨t, rfl⟩
    have hQG : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, G (z i).2 ^ 2) atTop
        (𝓝 (∫ y, G y ^ 2 ∂Q)) := by
      rw [hmapQ (hGm.pow_const 2)]; exact hGz
    have hPF : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, F (z i).1 ^ 2) atTop
        (𝓝 (∫ x, F x ^ 2 ∂P)) := by
      rw [hmapP (hFm.pow_const 2)]; exact hFz
    -- marginal integrals along the sequence
    have hm₁ : ∀ {φ : 𝒳 → ℝ}, Measurable φ → ∀ᶠ n : ℕ in atTop,
        ∫ x, φ x ∂indepBootMarginalFst z n = (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i).1 :=
      fun hφ => (eventually_gt_atTop 0).mono fun n hn => integral_indepBootMarginalFst z hn hφ
    have hm₂ : ∀ {φ : 𝒴 → ℝ}, Measurable φ → ∀ᶠ n : ℕ in atTop,
        ∫ y, φ y ∂indepBootMarginalSnd z n = (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i).2 :=
      fun hφ => (eventually_gt_atTop 0).mono fun n hn => integral_indepBootMarginalSnd z hn hφ
    -- the envelope bound
    have hc : Tendsto (fun n => (∫ x, F x ^ 2 ∂indepBootMarginalFst z n) *
        ∫ y, G y ^ 2 ∂indepBootMarginalSnd z n) atTop
        (𝓝 ((∫ x, F x ^ 2 ∂P) * ∫ y, G y ^ 2 ∂Q)) := by
      refine (hPF.mul hQG).congr' ?_
      filter_upwards [hm₁ (hFm.pow_const 2), hm₂ (hGm.pow_const 2)] with n h1 h2
      rw [h1, h2]
    obtain ⟨B, hB'⟩ := hc.bddAbove_range
    have hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm (fun p : 𝒳 × 𝒴 => F p.1 * G p.2) 2
        (indepBootLaw z n) ≤ C := by
      refine ⟨Real.toNNReal (B ^ (2 : ℝ)⁻¹), fun n => ?_⟩
      rw [indepBootLaw, eLpNorm_prod_mul_two_eq hFm hGm
        (integrable_indepBootMarginalFst z n (hFm.pow_const 2))
        (integrable_indepBootMarginalSnd z n (hGm.pow_const 2))]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
        (hB' ⟨n, rfl⟩) (by norm_num))
    -- the Lindeberg condition
    have hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => ∫ p, {x : ℝ | η * Real.sqrt n < x}.indicator
        (fun x => x ^ 2) (F p.1 * G p.2) ∂indepBootLaw z n) atTop (𝓝 0) := by
      intro η hη
      refine (hLz η hη).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : n ≠ 0 := hn.ne'
      have hmeasφ : Measurable fun p : 𝒳 × 𝒴 => {x : ℝ | η * Real.sqrt n < x}.indicator
          (fun x => x ^ 2) (F p.1 * G p.2) :=
        ((measurable_id.pow_const 2).indicator (measurableSet_Ioi (a := η * Real.sqrt n))).comp
          ((hFm.comp measurable_fst).mul (hGm.comp measurable_snd))
      simp only [indepBootLaw, indepBootMarginalFst, indepBootMarginalSnd, hn', ↓reduceIte]
      rw [integral_prod_empiricalMeasure _ _ hmeasφ, ← mul_inv, ← sq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hFG0 : 0 ≤ F (z i).1 * G (z j).2 := mul_nonneg (hF0 _) (hG0 _)
      rw [abs_of_nonneg hFG0]
      by_cases hc : η * Real.sqrt n < F (z i).1 * G (z j).2
      · simp only [hc, ↓reduceIte]
        rw [indicator_of_mem (show F (z i).1 * G (z j).2 ∈
          {x : ℝ | η * Real.sqrt n < x} from hc), mul_pow]
      · simp only [hc, ↓reduceIte]
        rw [indicator_of_notMem (show F (z i).1 * G (z j).2 ∉
          {x : ℝ | η * Real.sqrt n < x} from hc)]
    -- the uniform convergence of the semimetrics
    have hconv := eventually_abs_integral_sq_indepBootLaw_sub_le P Q z hfm hgm hGm hfF hgG
      hFP hGQ hA hB hQG
    -- the convergence of the covariances
    have hcov : ∀ s t, Tendsto (fun n => ∫ p, (f s p.1 * g s p.2 -
        ∫ q, f s q.1 * g s q.2 ∂indepBootLaw z n) * (f t p.1 * g t p.2 -
        ∫ q, f t q.1 * g t q.2 ∂indepBootLaw z n) ∂indepBootLaw z n) atTop (𝓝 (K s t)) := by
      intro s t
      have hKst : K s t = (∫ x, f s x * f t x ∂P) * (∫ y, g s y * g t y ∂Q) -
          ((∫ x, f s x ∂P) * (∫ y, g s y ∂Q)) * ((∫ x, f t x ∂P) * ∫ y, g t y ∂Q) :=
        integral_prod_centered_mul_eq (hfm s) (hfm t) (hgm s) (hgm t) (hsqP s) (hsqP t)
          (hsqQ s) (hsqQ t)
      rw [hKst]
      have e : ∀ n, ∫ p, (f s p.1 * g s p.2 - ∫ q, f s q.1 * g s q.2 ∂indepBootLaw z n) *
          (f t p.1 * g t p.2 - ∫ q, f t q.1 * g t q.2 ∂indepBootLaw z n) ∂indepBootLaw z n =
          (∫ x, f s x * f t x ∂indepBootMarginalFst z n) *
            (∫ y, g s y * g t y ∂indepBootMarginalSnd z n) -
          ((∫ x, f s x ∂indepBootMarginalFst z n) * (∫ y, g s y ∂indepBootMarginalSnd z n)) *
          ((∫ x, f t x ∂indepBootMarginalFst z n) * ∫ y, g t y ∂indepBootMarginalSnd z n) :=
        fun n => integral_prod_centered_mul_eq (hfm s) (hfm t) (hgm s) (hgm t)
          (integrable_indepBootMarginalFst z n ((hfm s).pow_const 2))
          (integrable_indepBootMarginalFst z n ((hfm t).pow_const 2))
          (integrable_indepBootMarginalSnd z n ((hgm s).pow_const 2))
          (integrable_indepBootMarginalSnd z n ((hgm t).pow_const 2))
      simp_rw [e]
      have tA : ∀ s t, Tendsto (fun n => ∫ x, f s x * f t x ∂indepBootMarginalFst z n) atTop
          (𝓝 (∫ x, f s x * f t x ∂P)) := fun s t =>
        (tendsto_of_forall_eventually_abs_sub_le fun ε hε => (hA ε hε).mono
          fun n hn => hn s t).congr' ((hm₁ ((hfm s).mul (hfm t))).mono fun n hn => hn.symm)
      have tB : ∀ s t, Tendsto (fun n => ∫ y, g s y * g t y ∂indepBootMarginalSnd z n) atTop
          (𝓝 (∫ y, g s y * g t y ∂Q)) := fun s t =>
        (tendsto_of_forall_eventually_abs_sub_le fun ε hε => (hB ε hε).mono
          fun n hn => hn s t).congr' ((hm₂ ((hgm s).mul (hgm t))).mono fun n hn => hn.symm)
      have tA1 : ∀ t, Tendsto (fun n => ∫ x, f t x ∂indepBootMarginalFst z n) atTop
          (𝓝 (∫ x, f t x ∂P)) := fun t =>
        (tendsto_of_forall_eventually_abs_sub_le fun ε hε => (hA1 ε hε).mono
          fun n hn => hn t).congr' ((hm₁ (hfm t)).mono fun n hn => hn.symm)
      have tB1 : ∀ t, Tendsto (fun n => ∫ y, g t y ∂indepBootMarginalSnd z n) atTop
          (𝓝 (∫ y, g t y ∂Q)) := fun t =>
        (tendsto_of_forall_eventually_abs_sub_le fun ε hε => (hB1 ε hε).mono
          fun n hn => hn t).congr' ((hm₂ (hgm t)).mono fun n hn => hn.symm)
      exact ((tA s t).mul (tB s t)).sub (((tA1 s).mul (tB1 s)).mul ((tA1 t).mul (tB1 t)))
    exact exists_weakConv_seqLaws_of_uniformEntropy (P := indepBootLaw z) hT (P.prod Q)
      (f := fun t (p : 𝒳 × 𝒴) => f t p.1 * g t p.2)
      (fun t => ((hfm t).comp measurable_fst).mul ((hgm t).comp measurable_snd))
      ((hFm.comp measurable_fst).mul (hGm.comp measurable_snd))
      (fun t p => by
        rw [abs_mul]
        exact mul_le_mul (hfF t p.1) (hgG t p.2) (abs_nonneg _) (hF0 _))
      hFb hLind hρ hconv hJ hsep hmeas hcov (hX z)
  -- one limit for almost every data sequence
  obtain ⟨z₀, hz₀⟩ := hgood.exists
  obtain ⟨ν, hν, htν, -, hmν, hpν⟩ := hlim z₀ hz₀
  refine ⟨ν, hν, htν, hmν, hpν, ?_⟩
  filter_upwards [hgood] with z hz
  obtain ⟨ν', hν', htν', hw', hmν', -⟩ := hlim z hz
  have : ν' = ν := measure_eq_of_integral_coordVec_eq htν' htν fun k c φ => by
    rw [hmν', hmν]
  rwa [this] at hw'

end IndepBootCLT

/-! ### Non-vacuity -/

section Example

/-- `|1_{(−∞, 0]}| ≤ 1`. -/
theorem abs_indicator_Iic_zero_le_one (x : ℝ) :
    |(Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  simp only [indicator]; split_ifs <;> simp

/-- **Non-vacuity of Theorem 3.9.3** (`ae_weakConv_indepBoot`): for an arbitrary law `H` on
`ℝ²` (dependence allowed), the one-point index set `T = Unit` with
`h(x, y) = 1{x ≤ 0} 1{y ≤ 0}` and envelopes `F = G = 1` satisfies all the hypotheses, so the
bootstrap process `√n(Ĥₙ − ℙₙ × ℚₙ)h` converges, given almost every data sequence, to a law with
marginals `N(0, Var_{P×Q} h)`; this variance is `p q (1 − p q)` with `p = P(−∞, 0]`,
`q = Q(−∞, 0]`, positive when `0 < pq < 1` (this computation is not formalized). The index
set has one point, so this is a finite-dimensional instance. -/
theorem ae_weakConv_indepBoot_indicator_example (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    {X : (ℕ → ℝ × ℝ) → ∀ n, (Fin n → ℝ × ℝ) → LInf Unit}
    (hX : ∀ z n x t, X z n x t = (Real.sqrt n)⁻¹ * ∑ i,
      ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (x i).1 *
        (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (x i).2 -
        ∫ p, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) p.1 *
          (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) p.2 ∂indepBootLaw z n)) :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      (∀ k (c : Fin k → Unit) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ w, φ (coordVec c w) ∂ν =
          ∫ v, φ v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun _ _ => ∫ p, ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) p.1 *
              (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) p.2 -
              ∫ q, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) q.1 *
                (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) q.2
                ∂(H.map Prod.fst).prod (H.map Prod.snd)) *
              ((Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) p.1 *
              (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) p.2 -
              ∫ q, (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) q.1 *
                (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) q.2
                ∂(H.map Prod.fst).prod (H.map Prod.snd))
              ∂(H.map Prod.fst).prod (H.map Prod.snd)))) ∧
      ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        (X z) atTop ν := by
  set ι : ℝ → ℝ := (Iic (0 : ℝ)).indicator fun _ => 1 with hι
  have hιm : Measurable ι := measurable_const.indicator measurableSet_Iic
  have hfm : ∀ _ : Unit, Measurable ι := fun _ => hιm
  have hhm : Measurable fun p : ℝ × ℝ => ι p.1 * ι p.2 :=
    (hιm.comp measurable_fst).mul (hιm.comp measurable_snd)
  have hrange : (range fun (_ : Unit) (p : ℝ × ℝ) => ι p.1 * ι p.2) =
      {fun p : ℝ × ℝ => ι p.1 * ι p.2} := range_const
  have hb : ∀ p : ℝ × ℝ, |ι p.1 * ι p.2| ≤ 1 * 1 := fun p => by
    rw [abs_mul]
    exact mul_le_mul (abs_indicator_Iic_zero_le_one _) (abs_indicator_Iic_zero_le_one _)
      (abs_nonneg _) zero_le_one
  have hGC : ∀ {𝓒 : Set (ℝ × ℝ → ℝ)}, 𝓒.Finite → (∀ c ∈ 𝓒, Measurable c) →
      (∀ c ∈ 𝓒, ∀ p, |c p| ≤ 1) → IsGlivenkoCantelli H 𝓒 := fun h𝓒 hm hc =>
    isGlivenkoCantelli_of_finite H h𝓒 hm measurable_const (integrable_const 1) hc
  have hm1 : Measurable fun p : ℝ × ℝ => ι p.1 * ι p.1 :=
    (hιm.comp measurable_fst).mul (hιm.comp measurable_fst)
  have hm2 : Measurable fun p : ℝ × ℝ => ι p.2 * ι p.2 :=
    (hιm.comp measurable_snd).mul (hιm.comp measurable_snd)
  have hb1 : ∀ p : ℝ × ℝ, |ι p.1 * ι p.1| ≤ 1 := fun p => by simpa using hb (p.1, p.1)
  have hb2 : ∀ p : ℝ × ℝ, |ι p.2 * ι p.2| ≤ 1 := fun p => by simpa using hb (p.2, p.2)
  obtain ⟨ν, hν, -, hm, -, hw⟩ := ae_weakConv_indepBoot (T := Unit) Set.finite_univ.totallyBounded
    H (f := fun _ => ι) (g := fun _ => ι) hfm hfm measurable_const measurable_const
    (fun _ => abs_indicator_Iic_zero_le_one) (fun _ => abs_indicator_Iic_zero_le_one)
    (integrable_const _) (integrable_const _) (fun s t => by simp)
    (by
      rw [hrange]
      refine tendsto_uniformEntropyIntegral_of_isVCClass ?_ (by rintro _ rfl; exact hhm)
        (measurable_const.mul measurable_const) (by rintro _ rfl; exact hb)
      rw [image_singleton]
      exact isVCClass_singleton _)
    ⟨range fun (_ : Unit) (p : ℝ × ℝ) => ι p.1 * ι p.2, subset_rfl, countable_range _,
      fun t => ⟨fun _ p => ι p.1 * ι p.2, fun _ => mem_range_self t,
        fun _ => tendsto_const_nhds⟩⟩
    (fun n δ _ e => by
      simp only [indepSignedSup, closePairIncr]
      exact Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
        (((hhm.const_mul _).sub (hhm.const_mul _)).comp (measurable_pi_apply i)).const_mul _).eNorm)
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact hm1) (by rintro _ ⟨q, rfl⟩ p; exact hb1 p))
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact hm2) (by rintro _ ⟨q, rfl⟩ p; exact hb2 p))
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact hιm.comp measurable_fst)
      (by rintro _ ⟨q, rfl⟩ p; exact abs_indicator_Iic_zero_le_one _))
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact hιm.comp measurable_snd)
      (by rintro _ ⟨q, rfl⟩ p; exact abs_indicator_Iic_zero_le_one _))
    hX
  exact ⟨ν, hν, hm, hw⟩

end Example

end EmpiricalProcess
