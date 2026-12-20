/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LeastAbsoluteDeviationEntropy

/-!
# Fixed-design least squares with sub-Gaussian errors: the entropy modulus

van der Vaart and Wellner (2023), §3.4.6 "Least-Squares Regression with Fixed Design"
(pp. 445–449), the paragraph on p. 446 beginning "In particular, if the error variables are
Gaussian": for fixed design points `x₁, …, xₙ` and sub-Gaussian errors the multiplier process
`θ ↦ n^{-1/2} ∑ᵢ (θ − θ₀)(xᵢ) eᵢ` is sub-Gaussian for the `L₂(ℙₙ)` semimetric (Proposition A.1.6),
so Corollary 2.2.9 (p. 152) gives the modulus `φₙ(δ) = ∫₀^δ √(log N(ε, Θₙ, L₂(ℙₙ))) dε` in
Theorem 3.4.1. The fixed-design rate theorem `boundedOuterProb_leastSquares_fixedDesign`
(`SievedMEstimators.lean`) takes the modulus as a hypothesis; this file discharges it.

## Main declarations

* `isSubGaussianProcess_sum_mul`: for independent errors with a common sub-Gaussian moment
  generating function bound `E e^{λ eᵢ} ≤ e^{σ² λ²/2}`, the process `t ↦ σ⁻¹ ∑ᵢ aₜ,ᵢ eᵢ` is
  sub-Gaussian (`IsSubGaussianProcess`, p. 151) for the Euclidean distance of the coefficient
  vectors.
* `isSubGaussianProcess_multProc`: **the multiplier process is sub-Gaussian** (p. 446):
  `θ ↦ σ⁻¹ n^{-1/2} ∑ᵢ (θ − θ₀)(xᵢ) eᵢ` for the semimetric `‖θ − θ'‖_{ℙₙ,2}`.
* `multVecProc`: the same process indexed by the vectors `((θ − θ₀)(xᵢ)/√n)ᵢ ∈ ℝⁿ` (`ladVec`).
* `exists_outerLIntegral_multSup_le`: **the modulus bound** (p. 446, Corollary 2.2.9): a universal
  constant `K` with
  `E* sup_{θ ∈ Θ, ‖θ − θ₀‖ₙ < δ} |n^{-1/2} ∑ᵢ (θ − θ₀)(xᵢ) eᵢ| ≤ K σ ∫₀^δ √(log(1 + D(ε, Θ_δ))) dε`.
* `boundedOuterProb_leastSquares_subGaussian`: **the fixed-design least-squares rate under
  sub-Gaussian errors**: `boundedOuterProb_leastSquares_fixedDesign` with its modulus hypothesis
  replaced by a bound `φₙ` on the covering integral of the localized classes, and the rate
  condition `φₙ(δₙ) ≤ C √n δₙ²`.
* `leastSquares_subGaussian_nonvacuous`: an instance with i.i.d. standard Gaussian errors.

## Deviations from the book

* Sub-Gaussianity of the errors is the moment generating function bound
  `E e^{λ eᵢ} ≤ e^{σ² λ²/2}` (Mathlib's `HasSubgaussianMGF`, with a common `σ > 0`), which implies
  mean zero; the book's "sub-Gaussian" (via Proposition A.1.6, an Orlicz-norm condition with mean
  zero) agrees with it up to constants. The errors are independent and measurable, not
  necessarily identically distributed (the book: i.i.d.).
* The integrand is `ψ₂⁻¹(D(ε)) = √(log(1 + D(ε)))` with packing numbers, the form Corollary 2.2.9
  gives (`exists_lintegral_iSup_le_of_isSubGaussianProcess`); the `√(log N)` of the display on
  p. 446 is the book's shorthand, and the two agree up to constants in the form
  `√(1 + log N(ε/2))`, as in `LeastAbsoluteDeviationEntropy.lean`.
* The book's integral is over the whole class `Θₙ`; here over the localized class
  `{θ ∈ Θₙ ∪ {θ₀} : ‖θ − θ₀‖ₙ < δ}` (packing numbers are monotone, so the book's form follows; the
  point `θ₀` is added because the process vanishes there, which anchors the supremum; adding one
  point raises packing numbers by at most one). The book's `≲` is the universal constant `K`
  times `σ`.
* No measurability or separability of `Θ` is assumed: the process depends on `θ` only through the
  vector `((θ − θ₀)(xᵢ))ᵢ ∈ ℝⁿ`, linearly.

## Not formalized

* Example 3.4.18 (p. 448), sub-Gaussian half (the rate `n^{−α/(2α+d)}` over `C^α_1(K)`): the
  conversion of the uniform-norm nets of Theorem 2.7.1 (`Bracketing/SmoothFunctions.lean`) into
  `L₂(ℙₙ)` packing numbers of the localized classes and the integral of `√(log(1 + D(ε)))` are not
  carried out.
* The sub-exponential and uniform-entropy approaches of pp. 446–447.
-/

namespace EmpiricalProcess.SievedMEstimators

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)
open ConvexRegression
open LeastAbsoluteDeviation (ladVec ladVec_apply dist_ladVec)

variable {𝒳 : Type*} {n : ℕ}

/-! ### Sub-Gaussianity of the multiplier process (p. 446) -/

section SubGaussian

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two-sided tail of a variable with sub-Gaussian moment generating function. -/
private theorem measure_lt_abs_le_subGaussianTail_of_mgf {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF Z c μ) {d : ℝ} (hd : 0 ≤ d)
    (hc : (c : ℝ) = d ^ 2) {x : ℝ} (hx : 0 < x) :
    μ {ω | x < |Z ω|} ≤ subGaussianTail (ENNReal.ofReal d) x := by
  rcases hd.eq_or_lt with rfl | hdpos
  · have hc0 : c = 0 := by ext; simpa using hc
    rw [hc0] at h
    have hae := h.ae_eq_zero_of_hasSubgaussianMGF_zero
    have h1 : μ {ω | x < |Z ω|} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
      simp only [mem_ofPred_eq, Pi.zero_apply] at hω ⊢
      intro h0; rw [h0, abs_zero] at hω; linarith
    rw [h1]; exact zero_le
  · have hd0 : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.2 hdpos).ne'
    simp only [subGaussianTail, hd0, ↓reduceIte, ENNReal.toReal_ofReal hd]
    have e1 := h.measure_ge_le hx.le
    have e2 := h.neg.measure_ge_le hx.le
    rw [hc] at e1 e2
    have hset : {ω | x < |Z ω|} ⊆ {ω | x ≤ Z ω} ∪ {ω | x ≤ (-Z) ω} := by
      intro ω hω
      simp only [mem_ofPred_eq, mem_union, Pi.neg_apply] at hω ⊢
      rcases abs_cases (Z ω) with ⟨h, _⟩ | ⟨h, _⟩
      · left; linarith
      · right; linarith
    calc μ {ω | x < |Z ω|} ≤ μ {ω | x ≤ Z ω} + μ {ω | x ≤ (-Z) ω} :=
          (measure_mono hset).trans (measure_union_le _ _)
      _ = ENNReal.ofReal (μ.real {ω | x ≤ Z ω}) + ENNReal.ofReal (μ.real {ω | x ≤ (-Z) ω}) := by
          rw [ofReal_measureReal, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * d ^ 2))) +
            ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * d ^ 2))) := by gcongr
      _ = ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * d ^ 2))) := by
          rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]; ring_nf

/-- **Linear combinations of independent sub-Gaussian errors form a sub-Gaussian process**
(the conclusion the book draws from Proposition A.1.6; proved here by MGF additivity): if
`e₁, …, eₙ` are independent with `E e^{λ eᵢ} ≤ e^{σ² λ²/2}`, `σ > 0`, then
`t ↦ σ⁻¹ ∑ᵢ aₜ,ᵢ eᵢ` is sub-Gaussian (p. 151) for any index set
whose distance is the Euclidean distance of the coefficient vectors `aₜ`. -/
theorem isSubGaussianProcess_sum_mul {μ : Measure Ω} [IsFiniteMeasure μ] {e : Fin n → Ω → ℝ}
    (hind : iIndepFun e μ) {σ : ℝ≥0} (hσ : 0 < σ) (hsub : ∀ i, HasSubgaussianMGF (e i) (σ ^ 2) μ)
    {T : Type*} [PseudoEMetricSpace T] (a : T → Fin n → ℝ)
    (hedist : ∀ s t, edist s t = ENNReal.ofReal (Real.sqrt (∑ i, (a s i - a t i) ^ 2))) :
    IsSubGaussianProcess (fun t ω => (σ : ℝ)⁻¹ * ∑ i, a t i * e i ω) μ := by
  intro s t x hx
  set c : Fin n → ℝ := fun i => (σ : ℝ)⁻¹ * (a s i - a t i) with hc
  have hind' : iIndepFun (fun i ω => c i * e i ω) μ :=
    hind.comp (fun i y => c i * y) fun i => measurable_const_mul (c i)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind' (s := Finset.univ)
    fun i _ => (hsub i).const_mul (c i)
  have hinc : ∀ ω, (σ : ℝ)⁻¹ * ∑ i, a s i * e i ω - (σ : ℝ)⁻¹ * ∑ i, a t i * e i ω =
      ∑ i ∈ Finset.univ, c i * e i ω := by
    intro ω
    simp only [hc, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hinc]
  rw [hedist]
  refine measure_lt_abs_le_subGaussianTail_of_mgf hsum (Real.sqrt_nonneg _) ?_ hx
  have hσ0 : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change c i ^ 2 * (σ : ℝ) ^ 2 = _
  simp only [hc]
  field_simp

/-- `√n ⟨e, θ − θ₀⟩ₙ = n^{-1/2} ∑ᵢ (θ − θ₀)(xᵢ) eᵢ = ∑ᵢ uᵢ eᵢ` with `u = ladVec x θ₀ θ`. -/
theorem sqrt_mul_empInner_eq (x : Fin n → 𝒳) (e : Fin n → ℝ) (θ0 θ : 𝒳 → ℝ) :
    Real.sqrt n * empInner x e (fun z => θ z - θ0 z) = ∑ i, ladVec x θ0 θ i * e i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empInner]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have hc : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    calc Real.sqrt n * (n : ℝ)⁻¹ = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by
          rw [Real.mul_self_sqrt hn'.le]
      _ = (Real.sqrt n)⁻¹ := by field_simp
  simp only [empInner, ← mul_assoc, hc, Finset.mul_sum, ladVec_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The multiplier process is sub-Gaussian** (§3.4.6, p. 446): for independent errors with
`E e^{λ eᵢ} ≤ e^{σ² λ²/2}`, `σ > 0`, any design and any index set `T` carrying the semimetric
`‖θ_s − θ_t‖_{ℙₙ,2}`, the process `t ↦ σ⁻¹ n^{-1/2} ∑ᵢ (θ_t − θ₀)(xᵢ) eᵢ` is sub-Gaussian
(`IsSubGaussianProcess`, p. 151). -/
theorem isSubGaussianProcess_multProc {μ : Measure Ω} [IsFiniteMeasure μ] (x : Fin n → 𝒳)
    {e : Fin n → Ω → ℝ} (hind : iIndepFun e μ) {σ : ℝ≥0} (hσ : 0 < σ)
    (hsub : ∀ i, HasSubgaussianMGF (e i) (σ ^ 2) μ) (θ0 : 𝒳 → ℝ) {T : Type*}
    [PseudoEMetricSpace T] (θ : T → 𝒳 → ℝ)
    (hedist : ∀ s t, edist s t = ENNReal.ofReal (empNorm x (θ s) (θ t))) :
    IsSubGaussianProcess (fun t ω => (σ : ℝ)⁻¹ *
      (Real.sqrt n * empInner x (fun i => e i ω) (fun z => θ t z - θ0 z))) μ := by
  simp only [sqrt_mul_empInner_eq]
  refine isSubGaussianProcess_sum_mul hind hσ hsub (fun t i => ladVec x θ0 (θ t) i)
    fun s t => ?_
  rw [hedist, ← dist_ladVec x θ0, EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]

/-- The multiplier process indexed by vectors `u ∈ ℝⁿ`: `σ⁻¹ ∑ᵢ uᵢ eᵢ`; at `u = ladVec x θ₀ θ` it
is `σ⁻¹ n^{-1/2} ∑ᵢ (θ − θ₀)(xᵢ) eᵢ` (`sqrt_mul_empInner_eq`). -/
noncomputable def multVecProc (σ : ℝ≥0) (e : Fin n → Ω → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (ω : Ω) : ℝ :=
  (σ : ℝ)⁻¹ * ∑ i, u i * e i ω

theorem isSubGaussianProcess_multVecProc {μ : Measure Ω} [IsFiniteMeasure μ]
    {e : Fin n → Ω → ℝ} (hind : iIndepFun e μ) {σ : ℝ≥0} (hσ : 0 < σ)
    (hsub : ∀ i, HasSubgaussianMGF (e i) (σ ^ 2) μ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsSubGaussianProcess (fun (u : A) ω => multVecProc σ e u.1 ω) μ :=
  isSubGaussianProcess_sum_mul hind hσ hsub (fun (u : A) i => u.1 i) fun s t => by
    change edist (s : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin n)) = _
    rw [edist_dist, EuclideanSpace.dist_eq]
    simp only [Real.dist_eq, sq_abs]

theorem measurable_multVecProc (σ : ℝ≥0) {e : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (e i))
    (u : EuclideanSpace ℝ (Fin n)) : Measurable (multVecProc σ e u) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (hm i).const_mul (u i))

omit [MeasurableSpace Ω] in
theorem continuous_multVecProc (σ : ℝ≥0) (e : Fin n → Ω → ℝ) (ω : Ω) :
    Continuous fun u : EuclideanSpace ℝ (Fin n) => multVecProc σ e u ω := by
  unfold multVecProc
  fun_prop

end SubGaussian

/-! ### The modulus bound (p. 446) -/

/-- The supremum of a continuous function over a dense set is its supremum. -/
private theorem iSup_le_biSup_of_dense_ls {T : Type*} [TopologicalSpace T] {D : Set T}
    (hD : Dense D) {f : T → ℝ≥0∞} (hf : Continuous f) : ⨆ t, f t ≤ ⨆ t ∈ D, f t := by
  refine iSup_le fun t => ?_
  have hcl : closure D ⊆ {t | f t ≤ ⨆ t ∈ D, f t} :=
    closure_minimal (fun t ht => le_iSup₂ (f := fun t (_ : t ∈ D) => f t) t ht)
      (isClosed_le hf continuous_const)
  exact hcl (hD.closure_eq ▸ mem_univ t)

/-- **The entropy modulus of fixed-design least squares under sub-Gaussian errors** (§3.4.6,
p. 446; Proposition A.1.6 and Corollary 2.2.9): there is a universal constant `K` such that for
every probability space, every design `x₁, …, xₙ`, all independent measurable errors with
`E e^{λ eᵢ} ≤ e^{σ² λ²/2}` (`σ > 0`), every set `Θ` of regression functions, every `θ₀` and
every `δ > 0`,
`E* sup_{θ ∈ Θ, ‖θ − θ₀‖ₙ < δ} √n |⟨e, θ − θ₀⟩ₙ| ≤ K σ ∫₀^δ √(log(1 + D(ε, Θ_δ))) dε`,
where `√n ⟨e, θ − θ₀⟩ₙ = n^{-1/2} ∑ᵢ (θ − θ₀)(xᵢ) eᵢ` and `D(ε, Θ_δ)` are the packing numbers of
`Θ_δ = {θ ∈ Θ ∪ {θ₀} : ‖θ − θ₀‖ₙ < δ}` in `L₂(ℙₙ)` (by `dist_ladVec`, those of its image under
`ladVec` for the Euclidean distance). The left side is `multSup` with `sₙ = √n`, the modulus of
`boundedOuterProb_leastSquares_fixedDesign`. -/
theorem exists_outerLIntegral_multSup_le :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {𝒳 : Type*} {n : ℕ} (x : Fin n → 𝒳) (e : Fin n → Ω → ℝ), iIndepFun e μ →
      (∀ i, Measurable (e i)) → ∀ σ : ℝ≥0, 0 < σ → (∀ i, HasSubgaussianMGF (e i) (σ ^ 2) μ) →
      ∀ (Θ : Set (𝒳 → ℝ)) (θ0 : 𝒳 → ℝ) (δ : ℝ≥0), 0 < δ →
      outerLIntegral μ (fun ω => multSup Θ (fun θ => empNorm x θ θ0) (Real.sqrt n) x
        (fun i => e i ω) θ0 δ) ≤
        K * σ * coveringIntegral (psiExp 2)
          (ladVec x θ0 '' {θ | θ ∈ insert θ0 Θ ∧ empNorm x θ θ0 < δ}) δ := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_le_of_isSubGaussianProcess
  refine ⟨K, fun {Ω} _ μ _ {𝒳} {n} x e hind hm σ hσ hsub Θ θ0 δ hδ => ?_⟩
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    ladVec x θ0 '' {θ | θ ∈ insert θ0 Θ ∧ empNorm x θ θ0 < δ} with hA
  set Y : A → Ω → ℝ := fun u ω => multVecProc σ e u.1 ω with hY
  have hsg : IsSubGaussianProcess Y μ := isSubGaussianProcess_multVecProc hind hσ hsub A
  have hYm : ∀ u : A, Measurable (Y u) := fun u => measurable_multVecProc σ hm u.1
  have hYc : ∀ ω, Continuous fun u : A => Y u ω := fun ω =>
    (continuous_multVecProc σ e ω).comp continuous_subtypeVal
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  have h := hK μ Y (fun u => (hYm u).aemeasurable) hsg D hDc
    (fun δ' => Eventually.of_forall fun ω => iSup_edist_lt_le_of_dense hDd (hYc ω) δ') δ hδ
  rw [coveringIntegral_univ_subtype] at h
  -- the base point
  have h0A : ladVec x θ0 θ0 ∈ A :=
    ⟨θ0, ⟨mem_insert _ _, by simp [empNorm, empSq, hδ]⟩, rfl⟩
  set a0 : A := ⟨ladVec x θ0 θ0, h0A⟩
  have hva0 : ladVec x θ0 θ0 = 0 := by ext i; simp
  have hY0 : ∀ ω, Y a0 ω = 0 := fun ω => by
    simp only [hY, a0, hva0, multVecProc]
    simp
  -- a measurable majorant
  set H : Ω → ℝ≥0∞ := fun ω => ⨆ u ∈ D, ‖Y u ω‖ₑ with hH
  have hHm : Measurable H := Measurable.biSup D hDc fun u _ => (hYm u).enorm
  have hσr : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hle : ∀ ω, multSup Θ (fun θ => empNorm x θ θ0) (Real.sqrt n) x (fun i => e i ω) θ0 δ ≤
      σ * H ω := by
    intro ω
    refine iSup₂_le fun θ hθ => ?_
    set u : A := ⟨ladVec x θ0 θ, θ, ⟨mem_insert_of_mem _ hθ.1, hθ.2⟩, rfl⟩
    have heq : ENNReal.ofReal (Real.sqrt n *
        |empInner x (fun i => e i ω) (fun z => θ z - θ0 z)|) = σ * ‖Y u ω‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, hY]
      simp only [multVecProc, u]
      rw [← sqrt_mul_empInner_eq, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos (inv_pos.2 hσr), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul σ.coe_nonneg, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hσr.ne', one_mul]
    rw [heq]
    gcongr
    exact (le_iSup (fun u : A => ‖Y u ω‖ₑ) u).trans
      (iSup_le_biSup_of_dense_ls hDd (continuous_eNorm.comp (hYc ω)))
  have hHG : ∀ ω, H ω ≤ ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ (δ : ℝ≥0∞)), ‖Y s ω - Y t ω‖ₑ := by
    intro ω
    refine iSup₂_le fun u _ => ?_
    obtain ⟨θ, hθ, hθu⟩ := u.2
    have hd : edist u a0 ≤ δ := by
      rw [edist_dist, Subtype.dist_eq]
      simp only [a0]
      rw [← hθu, dist_ladVec, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hθ.2.le
    refine le_trans ?_ (le_iSup_of_le u (le_iSup_of_le a0 (le_iSup_of_le hd le_rfl)))
    rw [hY0, sub_zero]
  calc outerLIntegral μ (fun ω => multSup Θ (fun θ => empNorm x θ θ0) (Real.sqrt n) x
        (fun i => e i ω) θ0 δ)
      ≤ ∫⁻ ω, σ * H ω ∂μ := outerLIntegral_le_lintegral (hHm.const_mul _) hle
    _ = σ * ∫⁻ ω, H ω ∂μ := lintegral_const_mul _ hHm
    _ ≤ σ * ∫⁻ ω, ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ (δ : ℝ≥0∞)), ‖Y s ω - Y t ω‖ₑ ∂μ := by
        gcongr with ω; exact hHG ω
    _ ≤ σ * (K * coveringIntegral (psiExp 2) A δ) := by gcongr
    _ = K * σ * coveringIntegral (psiExp 2) A δ := by ring

/-! ### The rate theorem with the entropy modulus (p. 446) -/

/-- **Fixed-design least squares under sub-Gaussian errors: rate of convergence** (§3.4.6,
p. 446, via Theorem 3.4.1 and Corollary 2.2.9): `boundedOuterProb_leastSquares_fixedDesign` with
`sₙ = √n` and its modulus hypothesis discharged by `exists_outerLIntegral_multSup_le`. Fixed
design `xₙ`; errors `eₙ,₁, …, eₙ,ₙ` independent and measurable for each `n` with a common
sub-Gaussian bound `E e^{λ eₙ,ᵢ} ≤ e^{σ² λ²/2}`, `σ > 0`; `θ̂ₙ ∈ Sₙ` nearly minimizes the sum of
squares relative to `θₙ ∈ Sₙ` with `‖θₙ − θ₀‖ₙ ≤ δₙ`. If
`∫₀^δ √(log(1 + D(ε, Sₙ,δ, L₂(ℙₙ)))) dε ≤ φₙ(δ)` for `δ > δₙ`, with
`Sₙ,δ = {θ ∈ Sₙ ∪ {θ₀} : ‖θ − θ₀‖ₙ < δ}`, `φₙ(tδₙ) ≤ t^α φₙ(δₙ)` (`t > 1`, `α < 2`) and
`φₙ(δₙ) ≤ C √n δₙ²` (the rate condition of Theorem 3.4.1), then `‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(δₙ)`. -/
theorem boundedOuterProb_leastSquares_subGaussian {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (x : ∀ n, Fin n → 𝒳)
    (e : ∀ n, Ω n → Fin n → ℝ) (hind : ∀ n, iIndepFun (fun i ω => e n ω i) (μ n))
    (hm : ∀ n i, Measurable fun ω => e n ω i) {σ : ℝ≥0} (hσ : 0 < σ)
    (hsub : ∀ n i, HasSubgaussianMGF (fun ω => e n ω i) (σ ^ 2) (μ n)) (θ0 : 𝒳 → ℝ)
    (S : ℕ → Set (𝒳 → ℝ)) (θ1 : ℕ → 𝒳 → ℝ) (θh : ∀ n, Ω n → 𝒳 → ℝ)
    (hθh : ∀ n ω, θh n ω ∈ S n) (δ : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) {α C : ℝ} (hα : α < 2)
    (hC : 0 ≤ C) (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hdisc : ∀ᶠ n in atTop, empNorm (x n) (θ1 n) θ0 ≤ δ n)
    (hent : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → coveringIntegral (psiExp 2)
      (ladVec (x n) θ0 '' {θ | θ ∈ insert θ0 (S n) ∧ empNorm (x n) θ θ0 < δ'}) δ'.toNNReal ≤
        ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * Real.sqrt n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((n : ℝ)⁻¹ *
      (sumSq (x n) (response (x n) θ0 (e n ω)) (θh n ω) -
        sumSq (x n) (response (x n) θ0 (e n ω)) (θ1 n)) / δ n ^ 2)) :
    BoundedOuterProb μ fun n ω => empNorm (x n) (θh n ω) θ0 / δ n := by
  obtain ⟨K, hK⟩ := exists_outerLIntegral_multSup_le
  refine boundedOuterProb_leastSquares_fixedDesign μ x e θ0 S θ1 θh hθh δ
    (fun n => Real.sqrt n) (fun n δ' => (K : ℝ) * σ * max (φ n δ') 0)
    (fun n δ' => by positivity) hα (C := (K : ℝ) * σ * C) (by positivity) h1 hδ ?_ hdisc ?_ ?_
    ?_ hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [hent, hδ] with n hn hδn δ' hδ'
    have hδ'0 : 0 < δ' := hδn.trans hδ'
    have h := hK (μ n) (x n) (fun i ω => e n ω i) (hind n) (hm n) σ hσ (hsub n) (S n) θ0
      δ'.toNNReal (Real.toNNReal_pos.2 hδ'0)
    rw [Real.coe_toNNReal _ hδ'0.le] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg K),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    gcongr
    exact (hn δ' hδ').trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · filter_upwards [hφ] with n hn t ht
    have htα : 0 ≤ t ^ α := Real.rpow_nonneg (by linarith) _
    have hmax : max (φ n (t * δ n)) 0 ≤ t ^ α * max (φ n (δ n)) 0 :=
      max_le ((hn t ht).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) htα)) (by positivity)
    calc (K : ℝ) * σ * max (φ n (t * δ n)) 0 ≤ (K : ℝ) * σ * (t ^ α * max (φ n (δ n)) 0) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = t ^ α * ((K : ℝ) * σ * max (φ n (δ n)) 0) := by ring
  · filter_upwards [hrate, hδ] with n hn hδn
    have hmax : max (φ n (δ n)) 0 ≤ C * Real.sqrt n * δ n ^ 2 := max_le hn (by positivity)
    calc (K : ℝ) * σ * max (φ n (δ n)) 0 ≤ (K : ℝ) * σ * (C * Real.sqrt n * δ n ^ 2) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = (K : ℝ) * σ * C * Real.sqrt n * δ n ^ 2 := by ring

/-! ### Non-vacuity -/

section NonVacuity

/-- The coordinates of the standard Gaussian product law are sub-Gaussian with proxy `1 = 1²`. -/
private theorem hasSubgaussianMGF_pi_gaussianReal (i : Fin n) :
    HasSubgaussianMGF (fun ω : Fin n → ℝ => ω i) ((1 : ℝ≥0) ^ 2)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hid : HasSubgaussianMGF id ((1 : ℝ≥0) ^ 2) (gaussianReal 0 1) :=
    ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by simp [mgf_id_gaussianReal]⟩
  have hmap : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun ω => ω i) =
      gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
  rw [← hmap] at hid
  exact HasSubgaussianMGF.of_map (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (Y := fun ω : Fin n → ℝ => ω i) (measurable_pi_apply i).aemeasurable hid

/-- The two-point least-squares estimator of the example: `1` if it has the smaller sum of
squares. -/
noncomputable def twoPointLS (n : ℕ) (ω : Fin n → ℝ) : Unit → ℝ :=
  if sumSq (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) 1 <
      sumSq (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) 0 then 1 else 0

/-- **Non-vacuity of `boundedOuterProb_leastSquares_subGaussian`** (and so of
`exists_outerLIntegral_multSup_le`): the location model on the one-point design space with
i.i.d. standard Gaussian errors (the coordinates of the product law, `σ = 1`), `θ₀ = 0`, the
parameter sets `Sₙ = {0, 1}`, `θₙ = θ₀`, and the least-squares estimator over `Sₙ`
(`twoPointLS`, a genuinely random estimator), with `δₙ = n^{−1/2}`, `φₙ(δ) = √(log 3) δ` (an
upper bound on the covering integral of a set with at most two points), `α = 1` and
`C = √(log 3)`. Every hypothesis is discharged; the conclusion is
`√n ‖θ̂ₙ − θ₀‖ₙ = O*_P(1)`, that is, `√n 1{θ̂ₙ = 1} = O*_P(1)`. -/
theorem leastSquares_subGaussian_nonvacuous :
    BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) fun n ω =>
      empNorm (fun _ : Fin n => ()) (twoPointLS n ω) 0 / (Real.sqrt n)⁻¹ := by
  set c3 : ℝ := Real.log 3 ^ (1 / 2 : ℝ) with hc3
  have hc30 : 0 ≤ c3 := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  have hmem : ∀ n ω, twoPointLS n ω ∈ {θ : Unit → ℝ | θ = 0 ∨ θ = 1} := fun n ω => by
    unfold twoPointLS; split_ifs <;> simp
  refine boundedOuterProb_leastSquares_subGaussian
    (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) (fun _ _ => ()) (fun _ ω => ω)
    (fun n => iIndepFun_pi (X := fun _ (y : ℝ) => y) fun _ => aemeasurable_id)
    (fun n i => measurable_pi_apply i) one_pos (fun n i => hasSubgaussianMGF_pi_gaussianReal i)
    0 (fun _ => {θ | θ = 0 ∨ θ = 1}) (fun _ => 0) twoPointLS hmem
    (fun n => (Real.sqrt n)⁻¹) (fun _ δ' => c3 * δ') (α := 1) (C := c3) (by norm_num) hc30
    (Eventually.of_forall fun _ => Or.inl rfl) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · refine Eventually.of_forall fun n => ?_
    simp only [empNorm, empSq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, Real.sqrt_zero]
    positivity
  · refine Eventually.of_forall fun n δ' hlt => ?_
    have hδ'0 : 0 ≤ δ' := (inv_nonneg.2 (Real.sqrt_nonneg _)).trans hlt.le
    set B := ladVec (fun _ : Fin n => ()) 0 '' {θ | θ ∈ insert (0 : Unit → ℝ)
      {θ : Unit → ℝ | θ = 0 ∨ θ = 1} ∧ empNorm (fun _ : Fin n => ()) θ 0 < δ'} with hB
    have hsub : B ⊆
        {ladVec (fun _ : Fin n => ()) 0 0, ladVec (fun _ : Fin n => ()) 0 1} := by
      rintro _ ⟨θ, ⟨h | h | h, _⟩, rfl⟩ <;> simp [h]
    have hcard : ∀ ε : ℝ≥0, Metric.packingNumber ε B ≤ 2 := by
      intro ε
      refine (Metric.packingNumber_le_encard_self _).trans ((encard_le_encard hsub).trans ?_)
      refine (encard_insert_le _ _).trans ?_
      rw [encard_singleton]; norm_num
    have hY : youngInv (psiExp 2) 2 = ENNReal.ofReal c3 := by
      rw [youngInv_psiExp one_le_two ENNReal.ofNat_ne_top, hc3]
      norm_num
    unfold coveringIntegral
    calc ∫⁻ ε in Ioc (0 : ℝ) δ'.toNNReal, youngInv (psiExp 2) (Metric.packingNumber ε.toNNReal B)
        ≤ ∫⁻ _ in Ioc (0 : ℝ) δ'.toNNReal, ENNReal.ofReal c3 := by
          refine lintegral_mono fun ε => ?_
          rw [← hY]
          refine youngInv_mono _ ?_
          have := hcard ε.toNNReal
          exact_mod_cast this
      _ ≤ ENNReal.ofReal (c3 * δ') := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hc30,
            Real.coe_toNNReal _ hδ'0]
  · refine Eventually.of_forall fun n t _ => ?_
    rw [Real.rpow_one]
    exact le_of_eq (by ring)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    apply le_of_eq
    field_simp
  · refine boundedOuterProb_of_abs_le 0 fun n ω => ?_
    have hle : sumSq (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) (twoPointLS n ω) ≤
        sumSq (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) 0 := by
      unfold twoPointLS
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have : (n : ℝ)⁻¹ * (sumSq (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω)
        (twoPointLS n ω) - sumSq (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) 0) /
          ((Real.sqrt n)⁻¹) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.2 (Nat.cast_nonneg n)) (by linarith)) (sq_nonneg _)
    rw [max_eq_left this, abs_zero]

end NonVacuity

end EmpiricalProcess.SievedMEstimators
