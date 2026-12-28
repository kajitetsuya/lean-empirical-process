/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LeastAbsoluteDeviation
import EmpiricalProcess.Donsker.Rademacher

/-!
# The entropy modulus of least-absolute-deviation regression

van der Vaart and Wellner (2023), §3.4.8 "Least-Absolute-Deviation Regression" (pp. 450–451).
For fixed design points `x₁, …, xₙ`, independent errors `eᵢ`, a set `Θ` of regression functions
containing `θ₀`, and the centered LAD criterion
`ladCentered(θ) = n⁻¹ ∑ᵢ ((|eᵢ − tᵢ| − |eᵢ|) − E(|eᵢ − tᵢ| − |eᵢ|))`, `tᵢ = (θ − θ₀)(xᵢ)`, the book
concludes from the sub-Gaussianity of the increments (Proposition A.1.6) and Corollary 2.2.9 that
Theorem 3.4.1 applies with the modulus `φₙ(δ) = ∫₀^δ √log N(ε, Θ, L₂(ℙₙ)) dε`, "without any tail
conditions on the error distribution". This file proves that step, which the rate theorem
`boundedOuterProb_lad` takes as a hypothesis.

## Main results

* `dist_ladVec`: the map `θ ↦ ((θ − θ₀)(xᵢ)/√n)ᵢ ∈ ℝⁿ` (`ladVec`) is an isometry from the
  empirical `L₂(ℙₙ)` semimetric to the Euclidean distance, so packing numbers of its image are
  the `L₂(ℙₙ)` packing numbers of the class.
* `exists_outerLIntegral_ladSup_le`: **the modulus bound** (p. 451): a universal constant `K`
  with `E* sup_{θ ∈ Θ, ‖θ − θ₀‖ₙ < δ} √n |ladCentered(θ)| ≤ K ∫₀^δ √(log(1 + D(ε, Θ_δ))) dε`,
  `Θ_δ = {θ ∈ Θ : ‖θ − θ₀‖ₙ < δ}` with packing numbers in `L₂(ℙₙ)`, for every set `Θ ∋ θ₀`, every
  design and all independent measurable errors (no moment or tail condition).
* `boundedOuterProb_lad_entropy`: **the LAD rate theorem with the entropy modulus**: the rate
  theorem `boundedOuterProb_lad` with the modulus hypothesis replaced by a bound `φₙ` on the
  covering integral of the localized classes.

## Generality relative to the book

* The book's covering integral is over the whole class `Θ`; here only the localized class
  `Θ_δ` enters (packing numbers are monotone, so the book's bound follows). The integrand is
  `ψ₂⁻¹(D(ε)) = √(log(1 + D(ε)))` with packing numbers, which is what Corollary 2.2.9 gives
  (`exists_lintegral_iSup_le_of_isSubGaussianProcess`); the `√(log N)` of the display on p. 451
  is the book's shorthand. The two agree up to constants in the form `√(1 + log N(ε/2))`
  (not with `√(log N)` itself, which vanishes at `N = 1`).
* No separability or measurability of `Θ` is assumed: the process depends on `θ` only through
  the vector `((θ − θ₀)(xᵢ))ᵢ ∈ ℝⁿ`, continuously, so it is separable for any `Θ`.
* The errors are independent and measurable, not necessarily identically distributed.
-/

namespace EmpiricalProcess.LeastAbsoluteDeviation

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)
open SievedMEstimators ConvexRegression

variable {𝒳 : Type*} {n : ℕ}

/-! ### The vectors of a class -/

/-- The vector `((θ − θ₀)(xᵢ)/√n)ᵢ ∈ ℝⁿ`; its Euclidean distances are the `L₂(ℙₙ)` distances. -/
noncomputable def ladVec (x : Fin n → 𝒳) (θ0 θ : 𝒳 → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (Real.sqrt n)⁻¹ * (θ (x i) - θ0 (x i))

@[simp]
theorem ladVec_apply (x : Fin n → 𝒳) (θ0 θ : 𝒳 → ℝ) (i : Fin n) :
    ladVec x θ0 θ i = (Real.sqrt n)⁻¹ * (θ (x i) - θ0 (x i)) := rfl

/-- `θ ↦ ladVec x θ₀ θ` is an isometry for the empirical `L₂(ℙₙ)` semimetric. -/
theorem dist_ladVec (x : Fin n → 𝒳) (θ0 θ θ' : 𝒳 → ℝ) :
    dist (ladVec x θ0 θ) (ladVec x θ0 θ') = empNorm x θ θ' := by
  rw [EuclideanSpace.dist_eq, empNorm, empSq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ladVec_apply, ladVec_apply, Real.dist_eq, sq_abs, ← mul_sub, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-! ### The LAD process indexed by vectors -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The scaled centered LAD criterion as a process indexed by `u ∈ ℝⁿ` (the vector
`((θ − θ₀)(xᵢ)/√n)ᵢ`): `√n ladCentered` evaluated at `tᵢ = √n uᵢ`. -/
noncomputable def ladVecProc (μ : Measure Ω) (e : Fin n → Ω → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (ω : Ω) : ℝ :=
  Real.sqrt n * ladCentered (fun i : Fin n => i) (fun i => e i ω) (ladMean μ e) 0
    (fun i => Real.sqrt n * u i)

/-- The centered criterion at `θ` is the vector process at `ladVec x θ₀ θ`. -/
theorem ladCentered_eq_ladVec (x : Fin n → 𝒳) (e : Fin n → ℝ) (g : Fin n → ℝ → ℝ)
    (θ0 θ : 𝒳 → ℝ) :
    ladCentered x e g θ0 θ =
      ladCentered (fun i : Fin n => i) e g 0 (fun i => Real.sqrt n * ladVec x θ0 θ i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ladCentered]
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  simp only [ladCentered, ladVec_apply, Pi.zero_apply, sub_zero, mul_inv_cancel_left₀ hs]

/-- The expected LAD increment `t ↦ E(|eᵢ − t| − |eᵢ|)` is `1`-Lipschitz. -/
theorem abs_ladMean_sub_le (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Fin n → Ω → ℝ)
    (hm : ∀ i, Measurable (e i)) (i : Fin n) (s t : ℝ) :
    |ladMean μ e i s - ladMean μ e i t| ≤ |s - t| := by
  have hint : ∀ c : ℝ, Integrable (fun ω => |e i ω - c| - |e i ω|) μ := fun c =>
    (integrable_const |c|).mono' ((((continuous_abs.comp (continuous_id.sub
      continuous_const)).sub continuous_abs).measurable.comp (hm i)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using abs_abs_sub_sub_abs_le (e i ω) c)
  unfold ladMean
  rw [← integral_sub (hint s) (hint t)]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => (|e i ω - s| - |e i ω|) - (|e i ω - t| - |e i ω|)) (C := |s - t|)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, show (|e i ω - s| - |e i ω|) - (|e i ω - t| - |e i ω|) =
        |e i ω - s| - |e i ω - t| by ring]
      have := abs_abs_sub_abs_le_abs_sub (e i ω - s) (e i ω - t)
      rwa [show e i ω - s - (e i ω - t) = t - s by ring, abs_sub_comm t s] at this)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

theorem continuous_ladMean (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Fin n → Ω → ℝ)
    (hm : ∀ i, Measurable (e i)) (i : Fin n) : Continuous (ladMean μ e i) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    simpa [Real.dist_eq] using abs_ladMean_sub_le μ e hm i s t).continuous

theorem ladMean_zero (μ : Measure Ω) (e : Fin n → Ω → ℝ) (i : Fin n) : ladMean μ e i 0 = 0 := by
  simp [ladMean]

/-- For fixed `ω`, `u ↦ ladVecProc u ω` is continuous. -/
theorem continuous_ladVecProc (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Fin n → Ω → ℝ)
    (hm : ∀ i, Measurable (e i)) (ω : Ω) :
    Continuous fun u : EuclideanSpace ℝ (Fin n) => ladVecProc μ e u ω := by
  have hg := continuous_ladMean μ e hm
  unfold ladVecProc ladCentered
  simp only [Pi.zero_apply, sub_zero]
  refine continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ
    (f := fun i (u : EuclideanSpace ℝ (Fin n)) =>
      (|e i ω - Real.sqrt n * u i| - |e i ω|) - ladMean μ e i (Real.sqrt n * u i))
    fun i _ => ?_))
  have hu : Continuous fun u : EuclideanSpace ℝ (Fin n) => Real.sqrt n * u i := by fun_prop
  exact ((continuous_abs.comp (continuous_const.sub hu)).sub continuous_const).sub
    ((hg i).comp hu)

/-- For fixed `u`, `ω ↦ ladVecProc u ω` is measurable. -/
theorem measurable_ladVecProc (μ : Measure Ω) (e : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (e i))
    (u : EuclideanSpace ℝ (Fin n)) : Measurable (ladVecProc μ e u) := by
  unfold ladVecProc ladCentered
  simp only [Pi.zero_apply, sub_zero]
  refine measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ
    (f := fun i ω => (|e i ω - Real.sqrt n * u i| - |e i ω|) - ladMean μ e i (Real.sqrt n * u i))
    fun i _ => ?_))
  have := hm i
  fun_prop

theorem ladVecProc_zero (μ : Measure Ω) (e : Fin n → Ω → ℝ) (ω : Ω) :
    ladVecProc μ e 0 ω = 0 := by
  simp [ladVecProc, ladCentered, ladMean_zero]

/-- The supremum of a continuous function over a dense set is its supremum. -/
private theorem iSup_le_biSup_of_dense {T : Type*} [TopologicalSpace T] {D : Set T} (hD : Dense D)
    {f : T → ℝ≥0∞} (hf : Continuous f) : ⨆ t, f t ≤ ⨆ t ∈ D, f t := by
  refine iSup_le fun t => ?_
  have hcl : closure D ⊆ {t | f t ≤ ⨆ t ∈ D, f t} :=
    closure_minimal (fun t ht => le_iSup₂ (f := fun t (_ : t ∈ D) => f t) t ht)
      (isClosed_le hf continuous_const)
  exact hcl (hD.closure_eq ▸ mem_univ t)

/-! ### The modulus bound (p. 451) -/

/-- **The entropy modulus of the LAD criterion** (§3.4.8, p. 451; Proposition A.1.6 and
Corollary 2.2.9): there is a universal constant `K` such that for every probability space, every
design `x₁, …, xₙ`, all independent measurable errors `e₁, …, eₙ`, every set `Θ ∋ θ₀` of
regression functions and every `δ > 0`,
`E* sup_{θ ∈ Θ, ‖θ − θ₀‖ₙ < δ} √n |ladCentered(θ)| ≤ K ∫₀^δ √(log(1 + D(ε, Θ_δ))) dε`,
where `ladCentered` is centered by the true means (`ladMean`), and `D(ε, Θ_δ)` are the packing
numbers of `Θ_δ = {θ ∈ Θ : ‖θ − θ₀‖ₙ < δ}` in `L₂(ℙₙ)` (by `dist_ladVec`, those of its image
under `ladVec` for the Euclidean distance). No moment or tail condition on the errors is used.

The book states this with `√(log N(ε, Θ, L₂(ℙₙ)))` and the whole class. Packing numbers of
`Θ_δ ⊆ Θ` are at most those of `Θ`; the integrand `√(log(1 + D))` is the one Corollary 2.2.9
gives, the book's `√(log N)` being shorthand, and the two agree up to constants in the form
`√(1 + log N(ε/2))`. -/
theorem exists_outerLIntegral_ladSup_le :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {𝒳 : Type*} {n : ℕ} (x : Fin n → 𝒳) (e : Fin n → Ω → ℝ), iIndepFun e μ →
      (∀ i, Measurable (e i)) → ∀ (Θ : Set (𝒳 → ℝ)) (θ0 : 𝒳 → ℝ), θ0 ∈ Θ →
      ∀ δ : ℝ≥0, 0 < δ →
      outerLIntegral μ (fun ω => ladSup Θ x (fun i => e i ω) (ladMean μ e) θ0 (Real.sqrt n) δ) ≤
        K * coveringIntegral (psiExp 2) (ladVec x θ0 '' {θ | θ ∈ Θ ∧ empNorm x θ θ0 < δ}) δ := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_le_of_isSubGaussianProcess
  refine ⟨K, fun {Ω} _ μ _ {𝒳} {n} x e hind hm Θ θ0 hθ0 δ hδ => ?_⟩
  set A : Set (EuclideanSpace ℝ (Fin n)) := ladVec x θ0 '' {θ | θ ∈ Θ ∧ empNorm x θ θ0 < δ}
    with hA
  set Y : A → Ω → ℝ := fun u ω => ladVecProc μ e u.1 ω with hY
  -- sub-Gaussianity
  have hedist : ∀ s t : A, edist s t = ENNReal.ofReal (empNorm (fun i : Fin n => i)
      (fun i => Real.sqrt n * s.1 i) (fun i => Real.sqrt n * t.1 i)) := by
    intro s t
    rw [edist_dist, Subtype.dist_eq, EuclideanSpace.dist_eq, empNorm, empSq]
    congr 2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Real.dist_eq, sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc,
      inv_mul_cancel₀ hn', one_mul]
  have hsg : IsSubGaussianProcess Y μ :=
    isSubGaussianProcess_ladProc μ (fun i : Fin n => i) hind hm 0
      (fun (u : A) i => Real.sqrt n * u.1 i) hedist
  have hYm : ∀ u : A, Measurable (Y u) := fun u => measurable_ladVecProc μ e hm u.1
  have hYc : ∀ ω, Continuous fun u : A => Y u ω := fun ω =>
    (continuous_ladVecProc μ e hm ω).comp continuous_subtypeVal
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  have h := hK μ Y (fun u => (hYm u).aemeasurable) hsg D hDc
    (fun δ' => Eventually.of_forall fun ω => iSup_edist_lt_le_of_dense hDd (hYc ω) δ') δ hδ
  rw [coveringIntegral_univ_subtype] at h
  -- the base point
  have h0A : ladVec x θ0 θ0 ∈ A := ⟨θ0, ⟨hθ0, by simp [empNorm, empSq, hδ]⟩, rfl⟩
  set a0 : A := ⟨ladVec x θ0 θ0, h0A⟩
  have hva0 : ladVec x θ0 θ0 = 0 := by ext i; simp
  have hY0 : ∀ ω, Y a0 ω = 0 := fun ω => by
    simp only [hY, a0, hva0]
    exact ladVecProc_zero μ e ω
  -- a measurable majorant
  set H : Ω → ℝ≥0∞ := fun ω => ⨆ u ∈ D, ‖Y u ω‖ₑ with hH
  have hHm : Measurable H := Measurable.biSup D hDc fun u _ => (hYm u).eNorm
  have hle : ∀ ω, ladSup Θ x (fun i => e i ω) (ladMean μ e) θ0 (Real.sqrt n) δ ≤ H ω := by
    intro ω
    refine iSup₂_le fun θ hθ => ?_
    set u : A := ⟨ladVec x θ0 θ, θ, hθ, rfl⟩
    have heq : ENNReal.ofReal (Real.sqrt n *
        |ladCentered x (fun i => e i ω) (ladMean μ e) θ0 θ|) = ‖Y u ω‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, hY]
      simp only [ladVecProc, u]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ladCentered_eq_ladVec]
    rw [heq]
    exact (le_iSup (fun u : A => ‖Y u ω‖ₑ) u).trans
      (iSup_le_biSup_of_dense hDd (continuous_eNorm.comp (hYc ω)))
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
  calc outerLIntegral μ (fun ω => ladSup Θ x (fun i => e i ω) (ladMean μ e) θ0 (Real.sqrt n) δ)
      ≤ ∫⁻ ω, H ω ∂μ := outerLIntegral_le_lintegral hHm hle
    _ ≤ ∫⁻ ω, ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ (δ : ℝ≥0∞)), ‖Y s ω - Y t ω‖ₑ ∂μ :=
        lintegral_mono hHG
    _ ≤ _ := h

/-! ### The rate theorem with the entropy modulus (p. 451) -/

/-- **Rate of convergence of the LAD estimator with the entropy modulus** (§3.4.8, p. 451):
`boundedOuterProb_lad` with the true centring `ladMean` and `sₙ = √n`, its modulus hypothesis
discharged by `exists_outerLIntegral_ladSup_le`. Fixed design `xₙ`, errors `eₙ,₁, …, eₙ,ₙ`
independent and measurable for each `n` (no moment or tail condition), `θ₀ ∈ Θₙ`, and `θ̂ₙ ∈ Θₙ`
with `n⁻¹ (∑ |Yᵢ − θ̂ₙ(xᵢ)| − ∑ |Yᵢ − θ₀(xᵢ)|) = O*_P(δₙ²)`. Assume

* (local quadratic drift) for every `M` some `c_M > 0` has `c_M t² ≤ E(|eₙ,ᵢ − t| − |eₙ,ᵢ|)` for
  `|t| ≤ M` and large `n` (`ladDrift_ge_sq` with `ladMean_eq_ladDrift` gives this from a median
  and small-ball condition);
* (boundedness) `max_i |θ̂ₙ − θ₀|(xᵢ) = O*_P(1)`;
* (entropy) `∫₀^δ √(log(1 + D(ε, Θₙ,δ, L₂(ℙₙ)))) dε ≤ φₙ(δ)` for `δ > δₙ`, with
  `Θₙ,δ = {θ ∈ Θₙ : ‖θ − θ₀‖ₙ < δ}`, `φₙ(tδₙ) ≤ t^α φₙ(δₙ)` (`t > 1`, `α < 2`) and
  `φₙ(δₙ) ≤ C √n δₙ²`.

Then `‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(δₙ)`. This is the book's conclusion that Theorem 3.4.1 applies with
`φₙ(δ) = ∫₀^δ √log N(ε, Θ, L₂(ℙₙ)) dε`, with the localized class in place of `Θ`. -/
theorem boundedOuterProb_lad_entropy {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (x : ∀ n, Fin n → 𝒳)
    (e : ∀ n, Ω n → Fin n → ℝ) (hind : ∀ n, iIndepFun (fun i ω => e n ω i) (μ n))
    (hm : ∀ n i, Measurable fun ω => e n ω i) (θ0 : 𝒳 → ℝ) (Θ : ℕ → Set (𝒳 → ℝ))
    (hθ0 : ∀ n, θ0 ∈ Θ n) (θh : ∀ n, Ω n → 𝒳 → ℝ) (hθh : ∀ n ω, θh n ω ∈ Θ n) (δ : ℕ → ℝ)
    (φ : ℕ → ℝ → ℝ) {α C : ℝ} (hα : α < 2) (hC : 0 ≤ C) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hquad : ∀ M : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ i t, |t| ≤ M →
      c * t ^ 2 ≤ ladMean (μ n) (fun i ω => e n ω i) i t)
    (hbdd : ∀ ε, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | ∃ i, M < |θh n ω (x n i) - θ0 (x n i)|} ≤ ENNReal.ofReal ε)
    (hent : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → coveringIntegral (psiExp 2)
      (ladVec (x n) θ0 '' {θ | θ ∈ Θ n ∧ empNorm (x n) θ θ0 < δ'}) δ'.toNNReal ≤
        ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * Real.sqrt n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((n : ℝ)⁻¹ *
      (ladSum (x n) (response (x n) θ0 (e n ω)) (θh n ω) -
        ladSum (x n) (response (x n) θ0 (e n ω)) θ0) / δ n ^ 2)) :
    BoundedOuterProb μ fun n ω => empNorm (x n) (θh n ω) θ0 / δ n := by
  obtain ⟨K, hK⟩ := exists_outerLIntegral_ladSup_le
  refine boundedOuterProb_lad μ x e (fun n => ladMean (μ n) (fun i ω => e n ω i))
    (fun n i => ladMean_zero _ _ i) θ0 Θ hθ0 θh hθh δ (fun n => Real.sqrt n)
    (fun n δ' => K * φ n δ') hα (C := K * C) (by positivity) hδ ?_ hquad hbdd ?_ ?_ ?_ hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [hent, hδ] with n hn hδn δ' hδ'
    have hδ'0 : 0 < δ' := hδn.trans hδ'
    have h := hK (μ n) (x n) (fun i ω => e n ω i) (hind n) (hm n) (Θ n) θ0 (hθ0 n) δ'.toNNReal
      (Real.toNNReal_pos.2 hδ'0)
    rw [Real.coe_toNNReal _ hδ'0.le] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right (hn δ' hδ') _
  · filter_upwards [hφ] with n hn t ht
    exact (mul_le_mul_of_nonneg_left (hn t ht) (NNReal.coe_nonneg K)).trans_eq (by ring)
  · filter_upwards [hrate] with n hn
    exact (mul_le_mul_of_nonneg_left hn (NNReal.coe_nonneg K)).trans_eq (by ring)

/-! ### Non-vacuity -/

section NonVacuity

/-- `1/(2M) u ≤ min(u, 1)/2` for `0 < u ≤ M` and `M ≥ 1`. -/
private theorem div_mul_le_min_div_two {u M : ℝ} (hu : 0 < u) (huM : u ≤ M) (hM : 1 ≤ M) :
    1 / (2 * M) * u ≤ min u 1 / 2 := by
  have hM0 : 0 < M := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
  rcases le_total u 1 with hu1 | hu1
  · rw [min_eq_left hu1]; nlinarith
  · rw [min_eq_right hu1]; nlinarith

/-- The uniform law on `[−1, 1]` has a local quadratic LAD drift at every scale:
for every `M` there is `c > 0` with `c t² ≤ P|e − t| − P|e|` for `|t| ≤ M`. -/
theorem exists_ladDrift_unifPM_ge (M : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, |t| ≤ M → c * t ^ 2 ≤ ladDrift unifPM t := by
  set M0 := max M 1 with hM0
  have hM01 : 1 ≤ M0 := le_max_right _ _
  have hM0p : 0 < M0 := by linarith
  refine ⟨1 / (2 * M0) / 2, by positivity, fun t ht => ?_⟩
  refine ladDrift_ge_sq unifPM (c := 1 / (2 * M0)) (M := M0) ?_ ?_ ?_ ?_ ?_
  · have hI : Icc (-1 : ℝ) 1 ∩ Iic 0 = Icc (-1) 0 := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by linarith⟩, h3⟩⟩
    rw [unifPM_real (a := 1) (by rw [hI, Real.volume_Icc]; norm_num) zero_le_one]
  · have hI : Icc (-1 : ℝ) 1 ∩ Ici 0 = Icc 0 1 := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨by linarith, h2⟩, h3⟩⟩
    rw [unifPM_real (a := 1) (by rw [hI, Real.volume_Icc]; norm_num) zero_le_one]
  · intro u hu huM
    have hm0 : 0 < min u 1 := lt_min hu one_pos
    have hI : Icc (-1 : ℝ) 1 ∩ Ioc 0 (min u 1) = Ioc 0 (min u 1) := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1], h.2.trans (min_le_right _ _)⟩, h⟩⟩
    have h1 : unifPM.real (Ioc 0 (min u 1)) = min u 1 / 2 :=
      unifPM_real (a := min u 1) (by rw [hI, Real.volume_Ioc, sub_zero]) hm0.le
    have h2 : unifPM.real (Ioc 0 (min u 1)) ≤ unifPM.real (Ioc 0 u) :=
      measureReal_mono (Ioc_subset_Ioc_right (min_le_left _ _))
    have h3 := div_mul_le_min_div_two hu huM hM01
    linarith
  · intro u hu huM
    have hm0 : 0 < min u 1 := lt_min hu one_pos
    have hI : Icc (-1 : ℝ) 1 ∩ Ico (-min u 1) 0 = Ico (-min u 1) 0 := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ico]
      refine ⟨fun h => h.2, fun h => ⟨⟨?_, by linarith [h.2]⟩, h⟩⟩
      have := min_le_right u 1
      linarith [h.1]
    have h1 : unifPM.real (Ico (-min u 1) 0) = min u 1 / 2 :=
      unifPM_real (a := min u 1) (by rw [hI, Real.volume_Ico, zero_sub, neg_neg]) hm0.le
    have h2 : unifPM.real (Ico (-min u 1) 0) ≤ unifPM.real (Ico (-u) 0) :=
      measureReal_mono (Ico_subset_Ico_left (neg_le_neg (min_le_left _ _)))
    have h3 := div_mul_le_min_div_two hu huM hM01
    linarith
  · have : M ≤ M0 := le_max_left _ _
    linarith

/-- The two-point LAD estimator of the example: `1` if it has the smaller LAD criterion. -/
noncomputable def twoPointLAD (n : ℕ) (ω : Fin n → ℝ) : Unit → ℝ :=
  if ladSum (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) 1 <
      ladSum (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) 0 then 1 else 0

/-- **Non-vacuity of `boundedOuterProb_lad_entropy`** (and so of
`exists_outerLIntegral_ladSup_le`): the location model on the one-point design space, i.i.d.
errors uniform on `[−1, 1]` (the coordinates of the product law), the true centring `ladMean`,
`θ₀ = 0`, the parameter sets `Θₙ = {0, 1}`, and the LAD estimator over `Θₙ` (`twoPointLAD`),
with `δₙ = n^{−1/2}`, `φₙ(δ) = √(log 3) δ` (the covering integral of a set with at most two
points), `α = 1` and `C = √(log 3)`. Every hypothesis is discharged; the conclusion is
`√n ‖θ̂ₙ − θ₀‖ₙ = O*_P(1)`, that is, `√n 1{θ̂ₙ = 1} = O*_P(1)`. -/
theorem lad_entropy_nonvacuous :
    BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => unifPM) fun n ω =>
      empNorm (fun _ : Fin n => ()) (twoPointLAD n ω) 0 / (Real.sqrt n)⁻¹ := by
  set c3 : ℝ := Real.log 3 ^ (1 / 2 : ℝ) with hc3
  have hc30 : 0 ≤ c3 := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  have hmem : ∀ n ω, twoPointLAD n ω ∈ {θ : Unit → ℝ | θ = 0 ∨ θ = 1} := fun n ω => by
    unfold twoPointLAD; split_ifs <;> simp
  refine boundedOuterProb_lad_entropy (fun n => Measure.pi fun _ : Fin n => unifPM)
    (fun _ _ => ()) (fun _ ω => ω) (fun n => iIndepFun_pi (X := fun _ (y : ℝ) => y)
      fun _ => aemeasurable_id) (fun n i => measurable_pi_apply i) 0
    (fun _ => {θ | θ = 0 ∨ θ = 1}) (fun _ => Or.inl rfl) twoPointLAD hmem
    (fun n => (Real.sqrt n)⁻¹) (fun _ δ' => c3 * δ') (α := 1) (C := c3) (by norm_num) hc30
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · intro M
    obtain ⟨c, hc, hcM⟩ := exists_ladDrift_unifPM_ge M
    refine ⟨c, hc, Eventually.of_forall fun n i t ht => ?_⟩
    rw [ladMean_eq_ladDrift _ _ (fun i => measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin n => unifPM) i).map_eq]
    exact hcM t ht
  · intro ε hε
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    have : {ω : Fin n → ℝ | ∃ i : Fin n, 1 < |twoPointLAD n ω () - (0 : Unit → ℝ) ()|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro _
      rcases hmem n ω with h | h <;> simp [h]
    rw [this, measure_empty]; exact zero_le
  · refine Eventually.of_forall fun n δ' hlt => ?_
    have hδ'0 : 0 ≤ δ' := (inv_nonneg.2 (Real.sqrt_nonneg _)).trans hlt.le
    have hsub : ladVec (fun _ : Fin n => ()) 0 ''
        {θ | θ ∈ {θ : Unit → ℝ | θ = 0 ∨ θ = 1} ∧ empNorm (fun _ : Fin n => ()) θ 0 < δ'} ⊆
          {ladVec (fun _ : Fin n => ()) 0 0, ladVec (fun _ : Fin n => ()) 0 1} := by
      rintro _ ⟨θ, ⟨h | h, _⟩, rfl⟩ <;> simp [h]
    have hcard : ∀ ε : ℝ≥0, Metric.packingNumber ε (ladVec (fun _ : Fin n => ()) 0 ''
        {θ | θ ∈ {θ : Unit → ℝ | θ = 0 ∨ θ = 1} ∧ empNorm (fun _ : Fin n => ()) θ 0 < δ'}) ≤ 2 := by
      intro ε
      refine (Metric.packingNumber_le_encard_self _).trans ((encard_le_encard hsub).trans ?_)
      refine (encard_insert_le _ _).trans ?_
      rw [encard_singleton]; norm_num
    have hY : youngInv (psiExp 2) 2 = ENNReal.ofReal c3 := by
      rw [youngInv_psiExp one_le_two ENNReal.ofNat_ne_top, hc3]
      norm_num
    unfold coveringIntegral
    calc ∫⁻ ε in Ioc (0 : ℝ) δ'.toNNReal, youngInv (psiExp 2) (Metric.packingNumber ε.toNNReal
          (ladVec (fun _ : Fin n => ()) 0 ''
            {θ | θ ∈ {θ : Unit → ℝ | θ = 0 ∨ θ = 1} ∧ empNorm (fun _ : Fin n => ()) θ 0 < δ'}))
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
  · refine SievedMEstimators.boundedOuterProb_of_abs_le 0 fun n ω => ?_
    have hle : ladSum (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) (twoPointLAD n ω) ≤
        ladSum (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) 0 := by
      unfold twoPointLAD
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have : (n : ℝ)⁻¹ * (ladSum (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω)
        (twoPointLAD n ω) - ladSum (fun _ : Fin n => ()) (response (fun _ => ()) 0 ω) 0) /
          ((Real.sqrt n)⁻¹) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.2 (Nat.cast_nonneg n)) (by linarith)) (sq_nonneg _)
    rw [max_eq_left this, abs_zero]

end NonVacuity

end EmpiricalProcess.LeastAbsoluteDeviation
