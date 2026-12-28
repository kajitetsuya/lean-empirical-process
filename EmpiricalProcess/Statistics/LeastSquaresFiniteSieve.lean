/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LeastSquaresSubGaussian

/-!
# Fixed-design least squares over finite-dimensional sieves

van der Vaart and Wellner (2023), §3.4.6 "Least-Squares Regression with Fixed Design", p. 448,
the paragraph beginning "A third approach to least-squares uses finite-dimensional sieves",
together with Example 3.4.19 (piecewise constant functions, p. 448) and Example 3.4.20
(finite-dimensional linear models, p. 449). For the sieves `Θₙ = lin(ψ₁,ₙ, …, ψ_{Nₙ},ₙ)` the
multiplier process `θ ↦ n^{-1/2} ∑ᵢ (θ − θₙ)(xᵢ) eᵢ` is controlled by Cauchy–Schwarz on the
coefficients in an orthonormal basis and the second moments of the errors alone:
`E sup_{θ ∈ Θₙ − θₙ, ℙₙθ² < δ²} |n^{-1/2} ∑ᵢ θ(xᵢ) eᵢ|² ≤ δ² Nₙ Ee²`; here only
`E eᵢ eⱼ = 0` (`i ≠ j`) and `E eᵢ² ≤ σ²` are used (for mean-zero errors: uncorrelated, finite
variance). With the fixed-design rate theorem
`boundedOuterProb_leastSquares_fixedDesign` (`SievedMEstimators.lean`) this gives the rate
`‖θ̂ₙ − θ₀‖ₙ = O*_P((Nₙ/n)^{1/2} + ‖θₙ − θ₀‖ₙ)` and, for approximation errors `≲ Nₙ^{−α}` and
`Nₙ ≍ n^{1/(2α+1)}`, the rate `n^{−α/(2α+1)}` of Examples 3.4.19 and 3.4.20.

## Main declarations

* `subspaceNoise`, `abs_sum_mul_le_norm_mul_subspaceNoise`: for a subspace `U ⊆ ℝⁿ` with
  orthonormal basis `(bₖ)`, `|∑ᵢ uᵢ eᵢ| ≤ ‖u‖ (∑ₖ ⟨bₖ, e⟩²)^{1/2}` for `u ∈ U` (the
  Cauchy–Schwarz step of p. 448).
* `integral_subspaceNoise_sq_le`, `lintegral_subspaceNoise_le`: `E ∑ₖ ⟨bₖ, e⟩² ≤ σ² dim U` for
  uncorrelated errors with `E eᵢ² ≤ σ²`, and the first moment `≤ σ (dim U)^{1/2}`.
* `outerLIntegral_multSup_sq_finiteSieve_le`: **the maximal inequality of p. 448** in the book's
  squared form, `E* sup_{θ ∈ Θₙ, ‖θ − θₙ‖ₙ < δ} |n^{-1/2} ∑ᵢ (θ − θₙ)(xᵢ) eᵢ|² ≤ δ² N σ²`.
* `outerLIntegral_multSup_finiteSieve_le_of_mem`: its first-moment form `≤ δ √N σ`.
* `outerLIntegral_multSup_finiteSieve_le`: the modulus centered at `θ₀`, not necessarily in `Θₙ` (as
  the rate theorem needs it), via `θ − θ₀ = (θ − θₙ) + (θₙ − θ₀)`:
  `≤ σ √N (δ + ‖θₙ − θ₀‖ₙ) + σ ‖θₙ − θ₀‖ₙ`.
* `exists_isLSE_span`, `sieveLSE`: the least-squares estimator over `lin(ψ₁, …, ψ_N)` exists.
* `boundedOuterProb_leastSquares_finiteSieve` (near-minimizers) and
  `boundedOuterProb_leastSquares_finiteSieve_of_isLSE` (least-squares estimators): **the rate**,
  `‖θ̂ₙ − θ₀‖ₙ = O*_P(δₙ)` whenever `Nₙ ≤ n δₙ²` and `‖θₙ − θ₀‖ₙ ≤ δₙ`.
* `boundedOuterProb_leastSquares_finiteSieve_rpow`: the rate arithmetic of Examples
  3.4.19–3.4.20: `‖θₙ − θ₀‖ₙ ≤ K Nₙ^{−α}` and `n^{1/(2α+1)} ≤ Nₙ ≤ c n^{1/(2α+1)}` give
  `‖θ̂ₙ − θ₀‖ₙ = O*_P(n^{−α/(2α+1)})`.
* `empNorm_cellApprox_le`, `boundedOuterProb_leastSquares_piecewiseConstant`: **Example 3.4.19**,
  the discretization bound `‖θ₀ − θ_N‖ₙ ≤ L N^{−α}` and the rate `n^{−α/(2α+1)}` with
  `Nₙ = ⌈n^{1/(2α+1)}⌉` (`sieveDim`).
* `boundedOuterProb_leastSquares_linearModel`: **Example 3.4.20**, for a fixed sequence of basis
  functions under the book's approximation assumption.
* `leastSquares_piecewiseConstant_nonvacuous`: Example 3.4.19 with i.i.d. standard Gaussian
  errors, `θ₀(z) = z` and the least-squares estimator `sieveLSE`.

## Deviations from the book

* No orthonormality is assumed: the book takes `ψ₁,ₙ, …, ψ_{Nₙ},ₙ` orthonormal in `L₂(ℙₙ)`
  (obtained by Gram–Schmidt in Example 3.4.20); here `Θₙ` is the span of arbitrary functions and
  the orthonormal basis is taken in the design image `{(θ(xᵢ))ᵢ : θ ∈ Θₙ} ⊆ ℝⁿ`, of dimension at
  most `Nₙ` (the same computation, modulo functions vanishing at the design points). In Example
  3.4.19 the base functions are therefore the cell indicators themselves (the book: "multiples
  of the indicators"), and empty cells are allowed.
* The errors are measurable, with finite second moments, uncorrelated (`E eᵢ eⱼ = 0`, `i ≠ j`;
  this is how "mean zero" enters) and `E eᵢ² ≤ σ²`; they need not be independent or identically
  distributed. The book's `Ee²` is the bound `σ²`.
* The book's display is the squared form; the rate theorem uses the first moment, obtained by
  Jensen (`E X ≤ (E X²)^{1/2}`). Both are stated, with outer expectations (no measurability of
  the supremum is assumed).
* Centring: the book's supremum is over `Θₙ − θₙ`; the library's rate theorem centres the
  modulus at `θ₀`, so `outerLIntegral_multSup_finiteSieve_le` adds the term `‖θₙ − θ₀‖ₙ`, which
  is absorbed in the rate equation because `‖θₙ − θ₀‖ₙ ≤ δₙ`.
* The book's rate equations (p. 448: `δₙ √Nₙ ≤ √n δₙ²` and `δₙ ≥ 1/Nₙ^α`, the latter an
  approximation error) are encoded by the hypotheses `Nₙ ≤ n δₙ²` and `‖θₙ − θ₀‖ₙ ≤ δₙ`, with
  `Nₙ ≥ 1`; rates are in outer probability (`BoundedOuterProb` of `‖θ̂ₙ − θ₀‖ₙ / δₙ`).
* Example 3.4.19: Hölder continuity of order `α > 0` with constant `L` on `[0, 1]` (the book:
  `0 < α ≤ 1`; for `α > 1` the condition forces `θ₀` constant, so nothing beyond the book's
  range is gained); design points `i/n`; cells `(j/N, (j+1)/N]`, `j = 0, …, N − 1`, and `θ₀`
  discretized at the right endpoints `(j+1)/N`; `Nₙ = ⌈n^{1/(2α+1)}⌉`.
* Example 3.4.20: the basis is indexed from `φ₀`; the book's approximation assumption
  `‖θ − lin(φ₁, …, φ_N)‖ ≲ (1/N)^α |θ|` is taken in the form the book uses it ("the error in
  `L₂(ℙₙ)` … is bounded above by `(1/Nₙ)^α`"): an approximant of `θ₀` in `L₂(ℙₙ)` with error
  `≤ K Nₙ^{−α}`, for all large `n`.

## Not formalized

* The optimality of the rate in Example 3.4.19 ("This rate is known to be optimal").
* The approximation-theoretic claims of Example 3.4.20 (wavelet, spline and polynomial bases
  with Besov or Hölder norms).
-/

namespace EmpiricalProcess.SievedMEstimators

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
open MEstimators (BoundedOuterProb)
open ConvexRegression
open LeastAbsoluteDeviation (ladVec ladVec_apply dist_ladVec)

variable {𝒳 : Type*} {n : ℕ}

/-! ### The design vectors of a linear sieve -/

section Deterministic

/-- The evaluation map `θ ↦ (θ(xᵢ))ᵢ ∈ ℝⁿ` at the design points, a linear map. -/
noncomputable def designMap (x : Fin n → 𝒳) : (𝒳 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun θ := WithLp.toLp 2 fun i => θ (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem designMap_apply (x : Fin n → 𝒳) (θ : 𝒳 → ℝ) (i : Fin n) :
    designMap x θ i = θ (x i) := rfl

/-- `ladVec x θ₀ θ = n^{-1/2} (θ − θ₀)(xᵢ)ᵢ` is linear in `θ − θ₀`. -/
theorem ladVec_eq_smul_designMap (x : Fin n → 𝒳) (θ0 θ : 𝒳 → ℝ) :
    ladVec x θ0 θ = (Real.sqrt n)⁻¹ • designMap x (θ - θ0) := by
  ext i
  simp [ladVec_apply]

/-- `‖ladVec x θ₀ θ‖ = ‖θ − θ₀‖_{ℙₙ,2}`. -/
theorem norm_ladVec (x : Fin n → 𝒳) (θ0 θ : 𝒳 → ℝ) : ‖ladVec x θ0 θ‖ = empNorm x θ θ0 := by
  have h0 : ladVec x θ0 θ0 = 0 := by ext i; simp [ladVec_apply]
  rw [← dist_ladVec x θ0 θ θ0, h0, dist_zero_right]

private theorem inner_toLp_eq_sum (u : EuclideanSpace ℝ (Fin n)) (e : Fin n → ℝ) :
    ⟪u, WithLp.toLp 2 e⟫ = ∑ i, u i * e i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The noise level of a subspace `U ⊆ ℝⁿ` at the error vector `e`:
`(∑ₖ ⟨bₖ, e⟩²)^{1/2}` for the orthonormal basis `(bₖ)` of `U` (`stdOrthonormalBasis`), that is,
the length of the orthogonal projection of `e` onto `U`. -/
noncomputable def subspaceNoise (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (e : Fin n → ℝ) :
    ℝ :=
  Real.sqrt (∑ k, (∑ i, ((stdOrthonormalBasis ℝ U k : EuclideanSpace ℝ (Fin n)) i) * e i) ^ 2)

/-- The noise level is nonnegative. -/
theorem subspaceNoise_nonneg (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (e : Fin n → ℝ) :
    0 ≤ subspaceNoise U e :=
  Real.sqrt_nonneg _

/-- **Cauchy–Schwarz on the coefficients** (§3.4.6, p. 448): for `u` in a subspace `U`,
`|∑ᵢ uᵢ eᵢ| ≤ ‖u‖ (∑ₖ ⟨bₖ, e⟩²)^{1/2}`. -/
theorem abs_sum_mul_le_norm_mul_subspaceNoise (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) (e : Fin n → ℝ) :
    |∑ i, u i * e i| ≤ ‖u‖ * subspaceNoise U e := by
  set b := stdOrthonormalBasis ℝ U
  obtain ⟨w, rfl⟩ : ∃ w : U, (w : EuclideanSpace ℝ (Fin n)) = u := ⟨⟨u, hu⟩, rfl⟩
  have hrep : (w : EuclideanSpace ℝ (Fin n)) =
      ∑ k, b.repr w k • (b k : EuclideanSpace ℝ (Fin n)) := by
    have := congrArg Subtype.val (b.sum_repr w)
    simpa [Submodule.coe_sum, Submodule.coe_smul] using this.symm
  have hsum : ∑ i, (w : EuclideanSpace ℝ (Fin n)) i * e i =
      ∑ k, b.repr w k * ∑ i, (b k : EuclideanSpace ℝ (Fin n)) i * e i := by
    rw [← inner_toLp_eq_sum, hrep, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, inner_toLp_eq_sum]
  have hnorm : ∑ k, b.repr w k ^ 2 = ‖(w : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map]
    rfl
  rw [hsum]
  refine (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans_eq ?_
  rw [hnorm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- `ℓ_{ℙₙ}` is symmetric and satisfies the triangle inequality (via `dist_ladVec`). -/
private theorem empNorm_le_add_comm (x : Fin n → 𝒳) (a b c : 𝒳 → ℝ) :
    empNorm x a c ≤ empNorm x a b + empNorm x c b := by
  rw [← dist_ladVec x 0 a c, ← dist_ladVec x 0 a b, ← dist_ladVec x 0 c b]
  exact (dist_triangle _ _ _).trans_eq (by rw [dist_comm (ladVec x 0 b)])

/-- The image of the sieve `lin(ψ₁, …, ψ_N)` under the design map: a subspace of `ℝⁿ` of
dimension at most `N`. -/
theorem finrank_map_designMap_span_le (x : Fin n → 𝒳) {N : ℕ} (ψ : Fin N → 𝒳 → ℝ) :
    Module.finrank ℝ ((Submodule.span ℝ (Set.range ψ)).map (designMap x)) ≤ N := by
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  exact (Submodule.finrank_map_le _ _).trans
    ((finrank_range_le_card ψ).trans_eq (Fintype.card_fin N))

/-- The pointwise bound behind the maximal inequality: for `θ, θₙ ∈ lin(ψ₁, …, ψ_N)`, with
`θ − θ₀ = (θ − θₙ) + (θₙ − θ₀)`,
`√n |⟨e, θ − θ₀⟩ₙ| ≤ ‖θ − θₙ‖ₙ R_U(e) + ‖θₙ − θ₀‖ₙ R_V(e)`, where `U` is the design image of the
sieve and `V` the line through the design vector of `θₙ − θ₀`. -/
theorem sqrt_mul_abs_empInner_le (x : Fin n → 𝒳) {N : ℕ} (ψ : Fin N → 𝒳 → ℝ) (e : Fin n → ℝ)
    {θ0 θ1 θ : 𝒳 → ℝ} (h1 : θ1 ∈ Submodule.span ℝ (Set.range ψ))
    (hθ : θ ∈ Submodule.span ℝ (Set.range ψ)) :
    Real.sqrt n * |empInner x e (fun z => θ z - θ0 z)| ≤
      empNorm x θ θ1 * subspaceNoise ((Submodule.span ℝ (Set.range ψ)).map (designMap x)) e +
      empNorm x θ1 θ0 *
        subspaceNoise (Submodule.span ℝ (Set.range fun _ : Fin 1 => ladVec x θ0 θ1)) e := by
  have habs : Real.sqrt n * |empInner x e (fun z => θ z - θ0 z)| =
      |Real.sqrt n * empInner x e (fun z => θ z - θ0 z)| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsplit : ∀ i, ladVec x θ0 θ i * e i = ladVec x θ1 θ i * e i + ladVec x θ0 θ1 i * e i := by
    intro i
    simp only [ladVec_apply]
    ring
  rw [habs, sqrt_mul_empInner_eq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hmem : ladVec x θ1 θ ∈ (Submodule.span ℝ (Set.range ψ)).map (designMap x) := by
      rw [ladVec_eq_smul_designMap]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.sub_mem _ hθ h1))
    have := abs_sum_mul_le_norm_mul_subspaceNoise _ hmem e
    rwa [norm_ladVec] at this
  · have hmem : ladVec x θ0 θ1 ∈
        Submodule.span ℝ (Set.range fun _ : Fin 1 => ladVec x θ0 θ1) :=
      Submodule.subset_span ⟨0, rfl⟩
    have := abs_sum_mul_le_norm_mul_subspaceNoise _ hmem e
    rwa [norm_ladVec] at this

end Deterministic

/-! ### Second moments of the noise level -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `E(∑ᵢ wᵢ eᵢ)² ≤ σ² ∑ᵢ wᵢ²` for uncorrelated errors (`E eᵢ eⱼ = 0`, `i ≠ j`) with
`E eᵢ² ≤ σ²`. -/
theorem integral_sq_sum_mul_le_of_uncorrelated {e : Ω → Fin n → ℝ}
    (hL2 : ∀ i, MemLp (fun ω => e ω i) 2 μ)
    (hunc : ∀ i j, i ≠ j → ∫ ω, e ω i * e ω j ∂μ = 0) {σ : ℝ}
    (hvar : ∀ i, ∫ ω, e ω i ^ 2 ∂μ ≤ σ ^ 2) (w : Fin n → ℝ) :
    ∫ ω, (∑ i, w i * e ω i) ^ 2 ∂μ ≤ σ ^ 2 * ∑ i, w i ^ 2 := by
  have hint : ∀ i j, Integrable (fun ω => e ω i * e ω j) μ := fun i j =>
    (hL2 i).integrable_mul (hL2 j)
  have hexp : ∀ ω, (∑ i, w i * e ω i) ^ 2 = ∑ i, ∑ j, (w i * w j) * (e ω i * e ω j) := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc ∫ ω, (∑ i, w i * e ω i) ^ 2 ∂μ
      = ∑ i, ∑ j, (w i * w j) * ∫ ω, e ω i * e ω j ∂μ := by
        simp_rw [hexp]
        rw [integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ = ∑ i, w i ^ 2 * ∫ ω, e ω i ^ 2 ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hunc i j (Ne.symm hji), mul_zero])
          (by simp)]
        simp only [sq]
    _ ≤ ∑ i, w i ^ 2 * σ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)
    _ = σ ^ 2 * ∑ i, w i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Jensen's inequality `E √Q ≤ √(E Q)` for `Q ≥ 0` integrable, in `ℝ≥0∞` (via
`√Q ≤ (Q/t + t)/2`, `t > 0`). -/
private theorem lintegral_ofReal_sqrt_le [IsProbabilityMeasure μ] {Q : Ω → ℝ} (hQ0 : ∀ ω, 0 ≤ Q ω)
    (hQ : Integrable Q μ) :
    ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Q ω)) ∂μ ≤ ENNReal.ofReal (Real.sqrt (∫ ω, Q ω ∂μ)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hB : 0 ≤ ∫ ω, Q ω ∂μ := integral_nonneg hQ0
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  set t := Real.sqrt (∫ ω, Q ω ∂μ) + ε with ht_def
  have ht : 0 < t := by positivity
  have hint : Integrable (fun ω => (Q ω / t + t) / 2) μ :=
    ((hQ.div_const t).add (integrable_const t)).div_const 2
  calc ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Q ω)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal ((Q ω / t + t) / 2) ∂μ := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        have hQt : Q ω / t * t = Q ω := div_mul_cancel₀ _ ht.ne'
        nlinarith [sq_nonneg (Real.sqrt (Q ω) - t), Real.sq_sqrt (hQ0 ω),
          Real.sqrt_nonneg (Q ω)]
    _ = ENNReal.ofReal (∫ ω, (Q ω / t + t) / 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun ω => by have := hQ0 ω; positivity)).symm
    _ = ENNReal.ofReal (((∫ ω, Q ω ∂μ) / t + t) / 2) := by
        rw [integral_div, integral_add (hQ.div_const t) (integrable_const t), integral_div,
          integral_const]
        simp
    _ ≤ ENNReal.ofReal (Real.sqrt (∫ ω, Q ω ∂μ) + ε) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hBt : (∫ ω, Q ω ∂μ) / t ≤ t := by
          rw [div_le_iff₀ ht]
          nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg (∫ ω, Q ω ∂μ)]
        linarith
    _ = ENNReal.ofReal (Real.sqrt (∫ ω, Q ω ∂μ)) + ε := by
        rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]

/-- The noise level is measurable in the errors. -/
theorem measurable_subspaceNoise (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {e : Ω → Fin n → ℝ} (hem : Measurable e) : Measurable fun ω => subspaceNoise U (e ω) := by
  unfold subspaceNoise
  exact (Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hem).const_mul _).pow_const 2).sqrt

/-- **The second moment of the noise level** (§3.4.6, p. 448, the last two steps of the display):
`E R_U(e)² = ∑ₖ E⟨bₖ, e⟩² ≤ σ² dim U`. -/
theorem integral_subspaceNoise_sq_le (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {e : Ω → Fin n → ℝ} (hL2 : ∀ i, MemLp (fun ω => e ω i) 2 μ)
    (hunc : ∀ i j, i ≠ j → ∫ ω, e ω i * e ω j ∂μ = 0) {σ : ℝ}
    (hvar : ∀ i, ∫ ω, e ω i ^ 2 ∂μ ≤ σ ^ 2) :
    Integrable (fun ω => subspaceNoise U (e ω) ^ 2) μ ∧
      ∫ ω, subspaceNoise U (e ω) ^ 2 ∂μ ≤ σ ^ 2 * Module.finrank ℝ U := by
  set b := stdOrthonormalBasis ℝ U
  have hsq : (fun ω => subspaceNoise U (e ω) ^ 2) =
      fun ω => ∑ k, (∑ i, (b k : EuclideanSpace ℝ (Fin n)) i * e ω i) ^ 2 := funext fun ω =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hint : ∀ k, Integrable
      (fun ω => (∑ i, (b k : EuclideanSpace ℝ (Fin n)) i * e ω i) ^ 2) μ := fun k =>
    (memLp_finsetSum _ fun i _ => (hL2 i).const_mul _).integrable_sq
  rw [hsq]
  refine ⟨integrable_finsetSum _ fun k _ => hint k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hint k]
  calc ∑ k, ∫ ω, (∑ i, (b k : EuclideanSpace ℝ (Fin n)) i * e ω i) ^ 2 ∂μ
      ≤ ∑ k, σ ^ 2 * ∑ i, ((b k : EuclideanSpace ℝ (Fin n)) i) ^ 2 :=
        Finset.sum_le_sum fun k _ => integral_sq_sum_mul_le_of_uncorrelated hL2 hunc hvar _
    _ = ∑ _k : Fin (Module.finrank ℝ U), σ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ‖(b k : EuclideanSpace ℝ (Fin n))‖ = 1 := b.orthonormal.1 k
        rw [← EuclideanSpace.real_norm_sq_eq, h1, one_pow, mul_one]
    _ = σ ^ 2 * Module.finrank ℝ U := by
        simp [Finset.sum_const, Finset.card_univ, mul_comm]

/-- **The first moment of the noise level**: `E R_U(e) ≤ σ (dim U)^{1/2}` (Jensen). -/
theorem lintegral_subspaceNoise_le [IsProbabilityMeasure μ]
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {e : Ω → Fin n → ℝ}
    (hL2 : ∀ i, MemLp (fun ω => e ω i) 2 μ) (hunc : ∀ i j, i ≠ j → ∫ ω, e ω i * e ω j ∂μ = 0)
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ i, ∫ ω, e ω i ^ 2 ∂μ ≤ σ ^ 2) :
    ∫⁻ ω, ENNReal.ofReal (subspaceNoise U (e ω)) ∂μ ≤
      ENNReal.ofReal (σ * Real.sqrt (Module.finrank ℝ U)) := by
  obtain ⟨hi, hle⟩ := integral_subspaceNoise_sq_le U hL2 hunc hvar
  have h := lintegral_ofReal_sqrt_le (μ := μ) (fun ω => sq_nonneg (subspaceNoise U (e ω))) hi
  simp only [Real.sqrt_sq (subspaceNoise_nonneg _ _)] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc Real.sqrt (∫ ω, subspaceNoise U (e ω) ^ 2 ∂μ)
      ≤ Real.sqrt (σ ^ 2 * Module.finrank ℝ U) := Real.sqrt_le_sqrt hle
    _ = σ * Real.sqrt (Module.finrank ℝ U) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ]

end Moments

/-! ### The maximal inequality (p. 448) -/

section Maximal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **The maximal inequality for finite-dimensional sieves, centered at `θ₀`** (§3.4.6, p. 448,
with the decomposition `θ − θ₀ = (θ − θₙ) + (θₙ − θ₀)`): for the sieve
`Θₙ = lin(ψ₁, …, ψ_N)`, `θₙ ∈ Θₙ`, and errors with `E eᵢ eⱼ = 0` (`i ≠ j`) and `E eᵢ² ≤ σ²`,
`E* sup_{θ ∈ Θₙ, ‖θ − θ₀‖ₙ < δ} |n^{-1/2} ∑ᵢ (θ − θ₀)(xᵢ) eᵢ|
  ≤ σ √N (δ + ‖θₙ − θ₀‖ₙ) + σ ‖θₙ − θ₀‖ₙ`. -/
theorem outerLIntegral_multSup_finiteSieve_le (x : Fin n → 𝒳) {N : ℕ} (ψ : Fin N → 𝒳 → ℝ)
    {e : Ω → Fin n → ℝ} (hem : Measurable e) (hL2 : ∀ i, MemLp (fun ω => e ω i) 2 μ)
    (hunc : ∀ i j, i ≠ j → ∫ ω, e ω i * e ω j ∂μ = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ i, ∫ ω, e ω i ^ 2 ∂μ ≤ σ ^ 2) (θ0 : 𝒳 → ℝ) {θ1 : 𝒳 → ℝ}
    (h1 : θ1 ∈ Submodule.span ℝ (Set.range ψ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    outerLIntegral μ (fun ω => multSup (Submodule.span ℝ (Set.range ψ) : Set (𝒳 → ℝ))
      (fun θ => empNorm x θ θ0) (Real.sqrt n) x (e ω) θ0 δ) ≤
      ENNReal.ofReal (σ * Real.sqrt N * (δ + empNorm x θ1 θ0) + σ * empNorm x θ1 θ0) := by
  set U := (Submodule.span ℝ (Set.range ψ)).map (designMap x) with hU
  set V := Submodule.span ℝ (Set.range fun _ : Fin 1 => ladVec x θ0 θ1) with hV
  set Δ := empNorm x θ1 θ0 with hΔ_def
  have hΔ : 0 ≤ Δ := Real.sqrt_nonneg _
  have hmU := (measurable_subspaceNoise U hem).ennreal_ofReal
  have hmV := (measurable_subspaceNoise V hem).ennreal_ofReal
  have hfinV : Module.finrank ℝ V ≤ 1 :=
    (finrank_range_le_card _).trans_eq (Fintype.card_fin 1)
  have hfinU : Module.finrank ℝ U ≤ N := finrank_map_designMap_span_le x ψ
  refine (outerLIntegral_le_lintegral (U := fun ω =>
    ENNReal.ofReal (δ + Δ) * ENNReal.ofReal (subspaceNoise U (e ω)) +
      ENNReal.ofReal Δ * ENNReal.ofReal (subspaceNoise V (e ω)))
    ((hmU.const_mul _).add (hmV.const_mul _)) fun ω => ?_).trans ?_
  · unfold multSup
    refine iSup₂_le fun θ hθ => ?_
    have h2 : empNorm x θ θ0 < δ := hθ.2
    have hR := subspaceNoise_nonneg U (e ω)
    have hR' := subspaceNoise_nonneg V (e ω)
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hΔ,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) hR) (mul_nonneg hΔ hR')]
    refine ENNReal.ofReal_le_ofReal ((sqrt_mul_abs_empInner_le x ψ (e ω) h1 hθ.1).trans ?_)
    have hle : empNorm x θ θ1 ≤ δ + Δ :=
      (empNorm_le_add_comm x θ θ0 θ1).trans (by linarith)
    exact add_le_add_left (mul_le_mul_of_nonneg_right hle hR) _
  · rw [lintegral_add_left (hmU.const_mul _), lintegral_const_mul _ hmU,
      lintegral_const_mul _ hmV]
    calc ENNReal.ofReal (δ + Δ) * ∫⁻ ω, ENNReal.ofReal (subspaceNoise U (e ω)) ∂μ +
          ENNReal.ofReal Δ * ∫⁻ ω, ENNReal.ofReal (subspaceNoise V (e ω)) ∂μ
        ≤ ENNReal.ofReal (δ + Δ) * ENNReal.ofReal (σ * Real.sqrt N) +
          ENNReal.ofReal Δ * ENNReal.ofReal (σ * 1) := by
          gcongr
          · refine (lintegral_subspaceNoise_le U hL2 hunc hσ hvar).trans
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hσ))
            exact Real.sqrt_le_sqrt (by exact_mod_cast hfinU)
          · refine (lintegral_subspaceNoise_le V hL2 hunc hσ hvar).trans
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hσ))
            exact (Real.sqrt_le_sqrt (by exact_mod_cast hfinV)).trans_eq Real.sqrt_one
      _ = ENNReal.ofReal (σ * Real.sqrt N * (δ + Δ) + σ * Δ) := by
          have h3 : 0 ≤ σ * Real.sqrt N := mul_nonneg hσ (Real.sqrt_nonneg _)
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hΔ,
            ← ENNReal.ofReal_add (mul_nonneg (by linarith) h3) (mul_nonneg hΔ (by linarith))]
          congr 1
          ring

private theorem empNorm_self_eq_zero (x : Fin n → 𝒳) (θ : 𝒳 → ℝ) : empNorm x θ θ = 0 := by
  simp [empNorm, empSq]

/-- **The maximal inequality of p. 448**, in the book's centring at a sieve point
`θₙ ∈ Θₙ = lin(ψ₁, …, ψ_N)` (the supremum over `θ ∈ Θₙ − θₙ`):
`E* sup_{θ ∈ Θₙ, ‖θ − θₙ‖ₙ < δ} |n^{-1/2} ∑ᵢ (θ − θₙ)(xᵢ) eᵢ| ≤ δ √N σ`. -/
theorem outerLIntegral_multSup_finiteSieve_le_of_mem (x : Fin n → 𝒳) {N : ℕ}
    (ψ : Fin N → 𝒳 → ℝ) {e : Ω → Fin n → ℝ} (hem : Measurable e)
    (hL2 : ∀ i, MemLp (fun ω => e ω i) 2 μ) (hunc : ∀ i j, i ≠ j → ∫ ω, e ω i * e ω j ∂μ = 0)
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ i, ∫ ω, e ω i ^ 2 ∂μ ≤ σ ^ 2) {θ1 : 𝒳 → ℝ}
    (h1 : θ1 ∈ Submodule.span ℝ (Set.range ψ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    outerLIntegral μ (fun ω => multSup (Submodule.span ℝ (Set.range ψ) : Set (𝒳 → ℝ))
      (fun θ => empNorm x θ θ1) (Real.sqrt n) x (e ω) θ1 δ) ≤
      ENNReal.ofReal (δ * Real.sqrt N * σ) := by
  have h := outerLIntegral_multSup_finiteSieve_le μ x ψ hem hL2 hunc hσ hvar θ1 h1 hδ
  rw [empNorm_self_eq_zero, add_zero, mul_zero, add_zero] at h
  exact h.trans_eq (by ring_nf)

omit [IsProbabilityMeasure μ] in
/-- **The squared maximal inequality of p. 448**, exactly the book's display (with `Ee² ≤ σ²`):
`E* sup_{θ ∈ Θₙ, ‖θ − θₙ‖ₙ < δ} |n^{-1/2} ∑ᵢ (θ − θₙ)(xᵢ) eᵢ|² ≤ δ² N σ²`. -/
theorem outerLIntegral_multSup_sq_finiteSieve_le (x : Fin n → 𝒳) {N : ℕ}
    (ψ : Fin N → 𝒳 → ℝ) {e : Ω → Fin n → ℝ} (hem : Measurable e)
    (hL2 : ∀ i, MemLp (fun ω => e ω i) 2 μ) (hunc : ∀ i j, i ≠ j → ∫ ω, e ω i * e ω j ∂μ = 0)
    {σ : ℝ} (hvar : ∀ i, ∫ ω, e ω i ^ 2 ∂μ ≤ σ ^ 2) {θ1 : 𝒳 → ℝ}
    (h1 : θ1 ∈ Submodule.span ℝ (Set.range ψ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    outerLIntegral μ (fun ω => multSup (Submodule.span ℝ (Set.range ψ) : Set (𝒳 → ℝ))
      (fun θ => empNorm x θ θ1) (Real.sqrt n) x (e ω) θ1 δ ^ 2) ≤
      ENNReal.ofReal (δ ^ 2 * N * σ ^ 2) := by
  set U := (Submodule.span ℝ (Set.range ψ)).map (designMap x) with hU
  obtain ⟨hi, hle⟩ := integral_subspaceNoise_sq_le U hL2 hunc hvar
  have hm := (measurable_subspaceNoise U hem).pow_const 2
  refine (outerLIntegral_le_lintegral (U := fun ω =>
    ENNReal.ofReal (δ ^ 2 * subspaceNoise U (e ω) ^ 2))
    (hm.const_mul _).ennreal_ofReal fun ω => ?_).trans ?_
  · have hR := subspaceNoise_nonneg U (e ω)
    have hsup : multSup (Submodule.span ℝ (Set.range ψ) : Set (𝒳 → ℝ))
        (fun θ => empNorm x θ θ1) (Real.sqrt n) x (e ω) θ1 δ ≤
        ENNReal.ofReal (δ * subspaceNoise U (e ω)) := by
      unfold multSup
      refine iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      have h2 : empNorm x θ θ1 < δ := hθ.2
      refine (sqrt_mul_abs_empInner_le x ψ (e ω) h1 hθ.1).trans ?_
      rw [empNorm_self_eq_zero, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right h2.le hR
    calc multSup (Submodule.span ℝ (Set.range ψ) : Set (𝒳 → ℝ))
          (fun θ => empNorm x θ θ1) (Real.sqrt n) x (e ω) θ1 δ ^ 2
        ≤ ENNReal.ofReal (δ * subspaceNoise U (e ω)) ^ 2 := by gcongr
      _ = ENNReal.ofReal (δ ^ 2 * subspaceNoise U (e ω) ^ 2) := by
          rw [← ENNReal.ofReal_pow (mul_nonneg hδ hR), mul_pow]
  · rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (ae_of_all _ fun ω => by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfinU : (Module.finrank ℝ U : ℝ) ≤ N := by
      exact_mod_cast finrank_map_designMap_span_le x ψ
    calc δ ^ 2 * ∫ ω, subspaceNoise U (e ω) ^ 2 ∂μ ≤ δ ^ 2 * (σ ^ 2 * Module.finrank ℝ U) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ ≤ δ ^ 2 * (σ ^ 2 * N) := by gcongr
      _ = δ ^ 2 * N * σ ^ 2 := by ring

end Maximal

/-! ### Existence of the least-squares estimator over a linear sieve -/

section Existence

/-- **The least-squares estimator over `lin(ψ₁, …, ψ_N)` exists**: the orthogonal projection of
the response vector onto the (complete, finite-dimensional) design image of the sieve. -/
theorem exists_isLSE_span (x : Fin n → 𝒳) {N : ℕ} (ψ : Fin N → 𝒳 → ℝ) (Y : Fin n → ℝ) :
    ∃ θ, IsLSE (Submodule.span ℝ (Set.range ψ) : Set (𝒳 → ℝ)) x Y θ := by
  set K := (Submodule.span ℝ (Set.range ψ)).map (designMap x)
  obtain ⟨v, hv, hmin⟩ := (Submodule.isClosed_of_finiteDimensional K).exists_infDist_eq_dist
    ⟨0, K.zero_mem⟩ (WithLp.toLp 2 Y)
  obtain ⟨θ, hθ, rfl⟩ := Submodule.mem_map.1 hv
  have hss : ∀ g, sumSq x Y g = dist (WithLp.toLp 2 Y) (designMap x g) ^ 2 := by
    intro g
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp [sumSq]
  refine ⟨θ, hθ, fun g hg => ?_⟩
  rw [hss, hss]
  have hle : dist (WithLp.toLp 2 Y) (designMap x θ) ≤ dist (WithLp.toLp 2 Y) (designMap x g) :=
    hmin ▸ Metric.infDist_le_dist_of_mem (Submodule.mem_map_of_mem hg)
  exact pow_le_pow_left₀ dist_nonneg hle 2

/-- A least-squares estimator over `lin(ψ₁, …, ψ_N)` for the responses `Y` (a choice). -/
noncomputable def sieveLSE (x : Fin n → 𝒳) {N : ℕ} (ψ : Fin N → 𝒳 → ℝ) (Y : Fin n → ℝ) :
    𝒳 → ℝ :=
  (exists_isLSE_span x ψ Y).choose

/-- `sieveLSE` is a least-squares estimator over the sieve. -/
theorem isLSE_sieveLSE (x : Fin n → 𝒳) {N : ℕ} (ψ : Fin N → 𝒳 → ℝ) (Y : Fin n → ℝ) :
    IsLSE (Submodule.span ℝ (Set.range ψ) : Set (𝒳 → ℝ)) x Y (sieveLSE x ψ Y) :=
  (exists_isLSE_span x ψ Y).choose_spec

end Existence

/-! ### The rate of convergence (p. 448) -/

section Rate

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A sequence eventually bounded by a constant is `O*_P(1)`. -/
private theorem boundedOuterProb_of_eventually_abs_le {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ}
    (K : ℝ) (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ K) : BoundedOuterProb μ X := fun _ _ =>
  ⟨K, h.mono fun n hn => by
    have : {ω | K < |X n ω|} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω => (not_lt.2 (hn ω)) hω
    rw [this, measure_empty]
    exact bot_le⟩

/-- **Fixed-design least squares over finite-dimensional sieves: the rate** (§3.4.6, p. 448).
Design points `xₙ`, sieves `Θₙ = lin(ψₙ,₁, …, ψₙ,N_n)`, `N_n ≥ 1`, responses
`Yᵢ = θ₀(xᵢ) + eᵢ` with uncorrelated errors (`E eᵢ eⱼ = 0`, `i ≠ j`) of variance at most `σ²`
(finite second moments; no tail condition), and `θ̂ₙ ∈ Θₙ` nearly minimizing the sum of squares
relative to `θₙ ∈ Θₙ` up to `O*_P(δₙ²)`. If `N_n ≤ n δₙ²` (the rate equation
`δₙ √N_n σ ≲ √n δₙ²` for the modulus of p. 448) and `‖θₙ − θ₀‖ₙ ≤ δₙ` (the approximation
error), then `‖θ̂ₙ − θ₀‖ₙ = O*_P(δₙ)`. With `δₙ = (N_n/n)^{1/2} + ‖θₙ − θ₀‖ₙ` this is
`‖θ̂ₙ − θ₀‖ₙ = O*_P((N_n/n)^{1/2} + ‖θₙ − θ₀‖ₙ)`. -/
theorem boundedOuterProb_leastSquares_finiteSieve (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (x : ∀ n, Fin n → 𝒳) (N : ℕ → ℕ)
    (ψ : ∀ n, Fin (N n) → 𝒳 → ℝ) (e : ∀ n, Ω n → Fin n → ℝ) (hem : ∀ n, Measurable (e n))
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i) 2 (μ n))
    (hunc : ∀ n i j, i ≠ j → ∫ ω, e n ω i * e n ω j ∂μ n = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ n i, ∫ ω, e n ω i ^ 2 ∂μ n ≤ σ ^ 2) (θ0 : 𝒳 → ℝ) (θ1 : ℕ → 𝒳 → ℝ)
    (θh : ∀ n, Ω n → 𝒳 → ℝ) (hθh : ∀ n ω, θh n ω ∈ Submodule.span ℝ (Set.range (ψ n)))
    (δ : ℕ → ℝ) (h1 : ∀ᶠ n in atTop, θ1 n ∈ Submodule.span ℝ (Set.range (ψ n)))
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hN : ∀ᶠ n in atTop, 1 ≤ N n)
    (hNδ : ∀ᶠ n in atTop, (N n : ℝ) ≤ n * δ n ^ 2)
    (hdisc : ∀ᶠ n in atTop, empNorm (x n) (θ1 n) θ0 ≤ δ n)
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((n : ℝ)⁻¹ *
      (sumSq (x n) (response (x n) θ0 (e n ω)) (θh n ω) -
        sumSq (x n) (response (x n) θ0 (e n ω)) (θ1 n)) / δ n ^ 2)) :
    BoundedOuterProb μ fun n ω => empNorm (x n) (θh n ω) θ0 / δ n := by
  have hΔ0 : ∀ n, 0 ≤ empNorm (x n) (θ1 n) θ0 := fun n => Real.sqrt_nonneg _
  refine boundedOuterProb_leastSquares_fixedDesign μ x e θ0
    (fun n => (Submodule.span ℝ (Set.range (ψ n)) : Set (𝒳 → ℝ))) θ1 θh hθh δ
    (fun n => Real.sqrt n)
    (fun n δ' => σ * Real.sqrt (N n) * (|δ'| + empNorm (x n) (θ1 n) θ0) +
      σ * empNorm (x n) (θ1 n) θ0)
    (fun n δ' => by have := hΔ0 n; positivity) (α := 1) (C := 3 * σ) (by norm_num)
    (by positivity) h1 hδ ?_ hdisc ?_ ?_ ?_ hnear
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [h1, hδ] with n h1n hδn δ' hδ'
    have hδ'0 : 0 ≤ δ' := by linarith
    rw [abs_of_nonneg hδ'0]
    exact outerLIntegral_multSup_finiteSieve_le (μ n) (x n) (ψ n) (hem n) (hL2 n) (hunc n) hσ
      (hvar n) θ0 h1n hδ'0
  · filter_upwards [hδ] with n hδn t ht
    rw [Real.rpow_one, abs_of_pos (by positivity : 0 < t * δ n), abs_of_pos hδn]
    have hsN := Real.sqrt_nonneg (N n)
    have h0 := hΔ0 n
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hσ hsN) h0) (sub_nonneg.2 ht.le),
      mul_nonneg (mul_nonneg hσ h0) (sub_nonneg.2 ht.le)]
  · filter_upwards [hδ, hN, hNδ, hdisc] with n hδn hNn hNδn hdn
    rw [abs_of_pos hδn]
    have hsN : 1 ≤ Real.sqrt (N n) := Real.one_le_sqrt.2 (by exact_mod_cast hNn)
    have hsNn : Real.sqrt (N n) ≤ Real.sqrt n * δ n := by
      rw [← Real.sqrt_sq hδn.le, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hNδn
    have h0 := hΔ0 n
    have ha : σ * Real.sqrt (N n) * (δ n + empNorm (x n) (θ1 n) θ0) ≤
        σ * Real.sqrt (N n) * (2 * δ n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hb : σ * empNorm (x n) (θ1 n) θ0 ≤ σ * Real.sqrt (N n) * δ n := by
      calc σ * empNorm (x n) (θ1 n) θ0 ≤ σ * δ n := mul_le_mul_of_nonneg_left hdn hσ
        _ ≤ σ * Real.sqrt (N n) * δ n := by
          nlinarith [mul_nonneg (mul_nonneg hσ (sub_nonneg.2 hsN)) hδn.le]
    have hc : σ * Real.sqrt (N n) * δ n ≤ σ * (Real.sqrt n * δ n) * δ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsNn hσ) hδn.le
    nlinarith

/-- `boundedOuterProb_leastSquares_finiteSieve` for least-squares estimators
`θ̂ₙ ∈ argmin_{θ ∈ Θₙ} ∑ᵢ (Yᵢ − θ(xᵢ))²` (which exist: `exists_isLSE_span`). -/
theorem boundedOuterProb_leastSquares_finiteSieve_of_isLSE (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (x : ∀ n, Fin n → 𝒳) (N : ℕ → ℕ)
    (ψ : ∀ n, Fin (N n) → 𝒳 → ℝ) (e : ∀ n, Ω n → Fin n → ℝ) (hem : ∀ n, Measurable (e n))
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i) 2 (μ n))
    (hunc : ∀ n i j, i ≠ j → ∫ ω, e n ω i * e n ω j ∂μ n = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ n i, ∫ ω, e n ω i ^ 2 ∂μ n ≤ σ ^ 2) (θ0 : 𝒳 → ℝ) (θ1 : ℕ → 𝒳 → ℝ)
    (θh : ∀ n, Ω n → 𝒳 → ℝ)
    (hθh : ∀ n ω, IsLSE (Submodule.span ℝ (Set.range (ψ n)) : Set (𝒳 → ℝ)) (x n)
      (response (x n) θ0 (e n ω)) (θh n ω))
    (δ : ℕ → ℝ) (h1 : ∀ᶠ n in atTop, θ1 n ∈ Submodule.span ℝ (Set.range (ψ n)))
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hN : ∀ᶠ n in atTop, 1 ≤ N n)
    (hNδ : ∀ᶠ n in atTop, (N n : ℝ) ≤ n * δ n ^ 2)
    (hdisc : ∀ᶠ n in atTop, empNorm (x n) (θ1 n) θ0 ≤ δ n) :
    BoundedOuterProb μ fun n ω => empNorm (x n) (θh n ω) θ0 / δ n := by
  refine boundedOuterProb_leastSquares_finiteSieve μ x N ψ e hem hL2 hunc hσ hvar θ0 θ1 θh
    (fun n ω => (hθh n ω).1) δ h1 hδ hN hNδ hdisc
    (boundedOuterProb_of_eventually_abs_le 0 ?_)
  filter_upwards [h1] with n h1n ω
  have hle := (hθh n ω).2 _ h1n
  have : (n : ℝ)⁻¹ * (sumSq (x n) (response (x n) θ0 (e n ω)) (θh n ω) -
      sumSq (x n) (response (x n) θ0 (e n ω)) (θ1 n)) / δ n ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.2 (Nat.cast_nonneg n)) (by linarith)) (sq_nonneg _)
  rw [max_eq_left this, abs_zero]

end Rate

/-! ### Polynomial approximation rates (Examples 3.4.19 and 3.4.20, pp. 448–449) -/

section Examples

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `n · (n^{−α/(2α+1)})² = n^{1/(2α+1)}`. -/
private theorem natCast_mul_rpow_sq {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((n : ℝ) ^ (-(α / (2 * α + 1)))) ^ 2 = (n : ℝ) ^ (1 / (2 * α + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set b := -(α / (2 * α + 1)) with hb
  have e1 : (n : ℝ) ^ (b * 2) = ((n : ℝ) ^ b) ^ 2 := by
    rw [Real.rpow_mul hn0.le, Real.rpow_two]
  have e2 : (n : ℝ) * (n : ℝ) ^ (b * 2) = (n : ℝ) ^ (1 + b * 2) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  rw [← e1, e2]
  congr 1
  have : (2 * α + 1) ≠ 0 := by positivity
  rw [hb]
  field_simp
  ring

/-- **The rate arithmetic of Examples 3.4.19–3.4.20** (p. 448): if the sieve dimension satisfies
`n^{1/(2α+1)} ≤ N_n ≤ c n^{1/(2α+1)}` (the choice `N_n ≍ n^{1/(2α+1)}`) and the approximation
error is `‖θₙ − θ₀‖ₙ ≤ K N_n^{−α}` with `θₙ ∈ Θₙ = lin(ψₙ,₁, …, ψₙ,N_n)`, then the least-squares
estimator over `Θₙ` (errors as in `boundedOuterProb_leastSquares_finiteSieve`) satisfies
`‖θ̂ₙ − θ₀‖ₙ = O*_P(n^{−α/(2α+1)})`. -/
theorem boundedOuterProb_leastSquares_finiteSieve_rpow (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (x : ∀ n, Fin n → 𝒳) (N : ℕ → ℕ)
    (ψ : ∀ n, Fin (N n) → 𝒳 → ℝ) (e : ∀ n, Ω n → Fin n → ℝ) (hem : ∀ n, Measurable (e n))
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i) 2 (μ n))
    (hunc : ∀ n i j, i ≠ j → ∫ ω, e n ω i * e n ω j ∂μ n = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ n i, ∫ ω, e n ω i ^ 2 ∂μ n ≤ σ ^ 2) (θ0 : 𝒳 → ℝ) (θ1 : ℕ → 𝒳 → ℝ)
    (θh : ∀ n, Ω n → 𝒳 → ℝ)
    (hθh : ∀ n ω, IsLSE (Submodule.span ℝ (Set.range (ψ n)) : Set (𝒳 → ℝ)) (x n)
      (response (x n) θ0 (e n ω)) (θh n ω))
    {α K c : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hN : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / (2 * α + 1)) ≤ N n ∧
      (N n : ℝ) ≤ c * (n : ℝ) ^ (1 / (2 * α + 1)))
    (h1 : ∀ᶠ n in atTop, θ1 n ∈ Submodule.span ℝ (Set.range (ψ n)))
    (happrox : ∀ᶠ n in atTop, empNorm (x n) (θ1 n) θ0 ≤ K * (N n : ℝ) ^ (-α)) :
    BoundedOuterProb μ fun n ω =>
      empNorm (x n) (θh n ω) θ0 / (n : ℝ) ^ (-(α / (2 * α + 1))) := by
  set A := Real.sqrt c + K + 1 with hA_def
  have hA : 0 < A := by have := Real.sqrt_nonneg c; positivity
  have ha : 0 < 1 / (2 * α + 1) := by positivity
  have key := boundedOuterProb_leastSquares_finiteSieve_of_isLSE μ x N ψ e hem hL2 hunc hσ hvar
    θ0 θ1 θh hθh (fun n => A * (n : ℝ) ^ (-(α / (2 * α + 1)))) h1 ?_ ?_ ?_ ?_
  · refine key.of_abs_le_mul hA.le fun n ω => le_of_eq ?_
    rcases eq_or_ne ((n : ℝ) ^ (-(α / (2 * α + 1)))) 0 with h | h
    · simp [h]
    · rw [abs_div, abs_div, abs_mul, abs_of_pos hA]
      field_simp
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos hA (Real.rpow_pos_of_pos hn0 _)
  · filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with n hNn hn
    have h1y : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * α + 1)) :=
      Real.one_le_rpow (by exact_mod_cast hn) ha.le
    exact_mod_cast h1y.trans hNn.1
  · filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with n hNn hn
    have hy : 0 ≤ (n : ℝ) ^ (1 / (2 * α + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hcA : c ≤ A ^ 2 := by
      have h0 := Real.sqrt_nonneg c
      have := Real.sq_sqrt hc
      nlinarith
    calc (N n : ℝ) ≤ c * (n : ℝ) ^ (1 / (2 * α + 1)) := hNn.2
      _ ≤ A ^ 2 * (n : ℝ) ^ (1 / (2 * α + 1)) := mul_le_mul_of_nonneg_right hcA hy
      _ = n * (A * (n : ℝ) ^ (-(α / (2 * α + 1)))) ^ 2 := by
          rw [← natCast_mul_rpow_sq hα hn]
          ring
  · filter_upwards [hN, happrox, eventually_ge_atTop (1 : ℕ)] with n hNn hdn hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hy : 0 < (n : ℝ) ^ (1 / (2 * α + 1)) := Real.rpow_pos_of_pos hn0 _
    have hpow : (N n : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-(α / (2 * α + 1))) := by
      refine (Real.rpow_le_rpow_of_nonpos hy hNn.1 (by linarith)).trans_eq ?_
      rw [← Real.rpow_mul hn0.le]
      congr 1
      ring
    have hKA : K ≤ A := by have := Real.sqrt_nonneg c; linarith
    calc empNorm (x n) (θ1 n) θ0 ≤ K * (N n : ℝ) ^ (-α) := hdn
      _ ≤ K * (n : ℝ) ^ (-(α / (2 * α + 1))) := mul_le_mul_of_nonneg_left hpow hK
      _ ≤ A * (n : ℝ) ^ (-(α / (2 * α + 1))) :=
          mul_le_mul_of_nonneg_right hKA (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The sieve dimension `N_n = ⌈n^{1/(2α+1)}⌉` of Examples 3.4.19–3.4.20. -/
noncomputable def sieveDim (α : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / (2 * α + 1))⌉₊

/-- `n^{1/(2α+1)} ≤ ⌈n^{1/(2α+1)}⌉ ≤ 2 n^{1/(2α+1)}` for `n ≥ 1`. -/
theorem sieveDim_bounds {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / (2 * α + 1)) ≤ sieveDim α n ∧
      (sieveDim α n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / (2 * α + 1)) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * α + 1)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  refine ⟨Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one (R := ℝ) (by linarith : (0 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * α + 1)))
  unfold sieveDim
  linarith

/-- **Example 3.4.20 (finite-dimensional linear models)** (p. 449): a fixed sequence of basis
functions `φ₀, φ₁, …` with `θ₀` approximable in `L₂(ℙₙ)` from `lin(φ₀, …, φ_{N−1})` at the rate
`K N^{−α}` for `N = N_n = ⌈n^{1/(2α+1)}⌉` (the book's assumption
`‖θ − lin(φ₁, …, φ_N)‖ ≲ (1/N)^α |θ|`, transferred to `L₂(ℙₙ)`); then the least-squares
estimator over `lin(φ₀, …, φ_{N_n−1})` satisfies `‖θ̂ₙ − θ₀‖ₙ = O*_P(n^{−α/(2α+1)})`. -/
theorem boundedOuterProb_leastSquares_linearModel (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (x : ∀ n, Fin n → 𝒳) (φ : ℕ → 𝒳 → ℝ)
    (e : ∀ n, Ω n → Fin n → ℝ) (hem : ∀ n, Measurable (e n))
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i) 2 (μ n))
    (hunc : ∀ n i j, i ≠ j → ∫ ω, e n ω i * e n ω j ∂μ n = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ n i, ∫ ω, e n ω i ^ 2 ∂μ n ≤ σ ^ 2) (θ0 : 𝒳 → ℝ) {α K : ℝ} (hα : 0 < α)
    (hK : 0 ≤ K)
    (happrox : ∀ᶠ n in atTop, ∃ θ ∈ Submodule.span ℝ
      (Set.range fun j : Fin (sieveDim α n) => φ j),
        empNorm (x n) θ θ0 ≤ K * (sieveDim α n : ℝ) ^ (-α))
    (θh : ∀ n, Ω n → 𝒳 → ℝ)
    (hθh : ∀ n ω, IsLSE (Submodule.span ℝ (Set.range fun j : Fin (sieveDim α n) => φ j) :
      Set (𝒳 → ℝ)) (x n) (response (x n) θ0 (e n ω)) (θh n ω)) :
    BoundedOuterProb μ fun n ω =>
      empNorm (x n) (θh n ω) θ0 / (n : ℝ) ^ (-(α / (2 * α + 1))) := by
  set P : ℕ → (𝒳 → ℝ) → Prop := fun n θ =>
    θ ∈ Submodule.span ℝ (Set.range fun j : Fin (sieveDim α n) => φ j) ∧
      empNorm (x n) θ θ0 ≤ K * (sieveDim α n : ℝ) ^ (-α) with hP
  set θ1 : ℕ → 𝒳 → ℝ := fun n => Classical.epsilon (P n) with hθ1
  have hθ1P : ∀ᶠ n in atTop, P n (θ1 n) := by
    filter_upwards [happrox] with n hn
    obtain ⟨θ, h1, h2⟩ := hn
    exact Classical.epsilon_spec (p := P n) ⟨θ, h1, h2⟩
  exact boundedOuterProb_leastSquares_finiteSieve_rpow μ x (sieveDim α)
    (fun n (j : Fin (sieveDim α n)) => φ j) e hem hL2 hunc hσ hvar θ0 θ1 θh hθh hα hK
    zero_le_two ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => sieveDim_bounds hα hn)
    (hθ1P.mono fun n h => h.1) (hθ1P.mono fun n h => h.2)

/-- The design points `xᵢ = i/n`, `i = 1, …, n` (indexed by `Fin n`, `xᵢ = (i + 1)/n`). -/
noncomputable def gridDesign (n : ℕ) : Fin n → ℝ := fun i => ((i : ℕ) + 1 : ℝ) / n

/-- The indicator of the cell `(j/N, (j+1)/N]`, `j = 0, …, N − 1`: `z` lies in it iff
`⌈N z⌉ = j + 1` (for `z > 0`). -/
noncomputable def cellInd (N : ℕ) (j : Fin N) (z : ℝ) : ℝ :=
  if ⌈(N : ℝ) * z⌉₊ = (j : ℕ) + 1 then 1 else 0

/-- The discretization of `θ₀` on the points `j/N`: `θ₀((j+1)/N)` on the cell `(j/N, (j+1)/N]`. -/
noncomputable def cellApprox (θ0 : ℝ → ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ j : Fin N, θ0 (((j : ℕ) + 1 : ℝ) / N) * cellInd N j z

/-- The discretization lies in the piecewise constant sieve. -/
theorem cellApprox_mem_span (θ0 : ℝ → ℝ) (N : ℕ) :
    cellApprox θ0 N ∈ Submodule.span ℝ (Set.range (cellInd N)) := by
  have h : cellApprox θ0 N = ∑ j : Fin N, θ0 (((j : ℕ) + 1 : ℝ) / N) • cellInd N j := by
    funext z
    simp [cellApprox, Finset.sum_apply, smul_eq_mul]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- On `(0, 1]`, the discretization is `θ₀(⌈N z⌉/N)`, the value of `θ₀` at the right endpoint
of the cell containing `z`. -/
theorem cellApprox_eq {θ0 : ℝ → ℝ} {N : ℕ} {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (hN : 1 ≤ N) :
    cellApprox θ0 N z = θ0 (⌈(N : ℝ) * z⌉₊ / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨k, hk⟩ : ∃ k, ⌈(N : ℝ) * z⌉₊ = k := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.ceil_pos.2 (by positivity)
  have hkN : k ≤ N := hk ▸ Nat.ceil_le.2 (by nlinarith)
  unfold cellApprox cellInd
  rw [hk, Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin N)]
  · have hc : k = k - 1 + 1 := by omega
    simp only [← hc, ite_true, mul_one]
    congr 2
    rw [Nat.cast_sub hk1]
    push_cast
    ring
  · intro j _ hj
    have hne : k ≠ (j : ℕ) + 1 := by
      intro h
      apply hj
      ext
      simp only
      omega
    simp [hne]
  · simp

/-- **The discretization bound of Example 3.4.19** (p. 448): for `θ₀` Hölder of order `α` on
`[0, 1]` with constant `L` (`|θ₀(s) − θ₀(t)| ≤ L |s − t|^α`),
`‖θ₀ − θ_N‖_{ℙₙ,2} ≤ L N^{−α}` at the design points `i/n`. -/
theorem empNorm_cellApprox_le {θ0 : ℝ → ℝ} {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hθ0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |θ0 s - θ0 t| ≤ L * |s - t| ^ α)
    {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    empNorm (gridDesign n) (cellApprox θ0 N) θ0 ≤ L * (N : ℝ) ^ (-α) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set B := L * (N : ℝ) ^ (-α) with hB
  have hB0 : 0 ≤ B := mul_nonneg hL (Real.rpow_nonneg hN0.le _)
  have hpt : ∀ i : Fin n, (cellApprox θ0 N (gridDesign n i) - θ0 (gridDesign n i)) ^ 2 ≤
      B ^ 2 := by
    intro i
    have hn0 : (0 : ℝ) < n := by
      have := i.2
      exact_mod_cast (Nat.zero_lt_of_lt this)
    set z := gridDesign n i with hz
    have hz0 : 0 < z := by rw [hz, gridDesign]; positivity
    have hz1 : z ≤ 1 := by
      rw [hz, gridDesign, div_le_one hn0]
      exact_mod_cast i.2
    rw [cellApprox_eq hz0 hz1 hN]
    set k := ⌈(N : ℝ) * z⌉₊ with hk
    have hkN : k ≤ N := Nat.ceil_le.2 (by nlinarith)
    have hk_ge : (N : ℝ) * z ≤ k := Nat.le_ceil _
    have hk_lt : (k : ℝ) < N * z + 1 := Nat.ceil_lt_add_one (by positivity)
    have hd0 : 0 ≤ (k : ℝ) / N - z := by
      rw [sub_nonneg, le_div_iff₀ hN0]
      linarith
    have hd1 : (k : ℝ) / N - z ≤ 1 / N := by
      rw [div_sub' hN0.ne', div_le_div_iff_of_pos_right hN0]
      linarith
    have hkI : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hkN)⟩
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz0.le, hz1⟩
    have habs : |θ0 ((k : ℝ) / N) - θ0 z| ≤ B := by
      refine (hθ0 _ hkI _ hzI).trans ?_
      rw [hB, abs_of_nonneg hd0]
      refine mul_le_mul_of_nonneg_left ?_ hL
      calc ((k : ℝ) / N - z) ^ α ≤ (1 / (N : ℝ)) ^ α :=
            Real.rpow_le_rpow hd0 hd1 hα.le
        _ = (N : ℝ) ^ (-α) := by
            rw [one_div, Real.inv_rpow hN0.le, Real.rpow_neg hN0.le]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [empNorm, ← Real.sqrt_sq hB0]
  refine Real.sqrt_le_sqrt ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empSq]
    positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc empSq (gridDesign n) (cellApprox θ0 N) θ0
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, B ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (by positivity)
      _ = B ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

/-- **Example 3.4.19 (piecewise constant functions)** (p. 448): design points `xᵢ = i/n`,
`θ₀ : [0, 1] → ℝ` Hölder of order `α > 0` with constant `L` (not assumed uniformly bounded over
a model; the book: `0 < α ≤ 1`, and `α > 1` forces `θ₀` constant), the sieve of functions constant
on the cells `(j/N_n, (j+1)/N_n]` with `N_n = ⌈n^{1/(2α+1)}⌉`, and uncorrelated errors of variance
at most `σ²`. The least-squares estimator over the sieve satisfies
`‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(n^{−α/(2α+1)})`. -/
theorem boundedOuterProb_leastSquares_piecewiseConstant (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (e : ∀ n, Ω n → Fin n → ℝ) (hem : ∀ n, Measurable (e n))
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i) 2 (μ n))
    (hunc : ∀ n i j, i ≠ j → ∫ ω, e n ω i * e n ω j ∂μ n = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ n i, ∫ ω, e n ω i ^ 2 ∂μ n ≤ σ ^ 2) {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (θ0 : ℝ → ℝ)
    (hθ0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |θ0 s - θ0 t| ≤ L * |s - t| ^ α)
    (θh : ∀ n, Ω n → ℝ → ℝ)
    (hθh : ∀ n ω, IsLSE (Submodule.span ℝ (Set.range (cellInd (sieveDim α n))) : Set (ℝ → ℝ))
      (gridDesign n) (response (gridDesign n) θ0 (e n ω)) (θh n ω)) :
    BoundedOuterProb μ fun n ω =>
      empNorm (gridDesign n) (θh n ω) θ0 / (n : ℝ) ^ (-(α / (2 * α + 1))) := by
  have hdim : ∀ᶠ n in atTop, 1 ≤ sieveDim α n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * α + 1)) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    exact_mod_cast h1.trans (sieveDim_bounds hα hn).1
  exact boundedOuterProb_leastSquares_finiteSieve_rpow μ gridDesign (sieveDim α)
    (fun n => cellInd (sieveDim α n)) e hem hL2 hunc hσ hvar θ0
    (fun n => cellApprox θ0 (sieveDim α n)) θh hθh hα hL zero_le_two
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => sieveDim_bounds hα hn)
    (Eventually.of_forall fun n => cellApprox_mem_span θ0 _)
    (hdim.mono fun n hn => empNorm_cellApprox_le hα hL hθ0 hn n)

end Examples

/-! ### Non-vacuity -/

section NonVacuity

private theorem memLp_pi_gaussianReal_apply (i : Fin n) :
    MemLp (fun ω : Fin n → ℝ => ω i) 2 (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (measurePreserving_eval _ i)

private theorem integral_pi_gaussianReal_apply (i : Fin n) :
    ∫ ω : Fin n → ℝ, ω i ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = 0 :=
  (integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i) (f := id)
    aestronglyMeasurable_id).trans integral_id_gaussianReal

private theorem integral_pi_gaussianReal_apply_sq (i : Fin n) :
    ∫ ω : Fin n → ℝ, ω i ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = 1 := by
  have h1 : ∫ ω : Fin n → ℝ, ω i ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      ∫ y, y ^ 2 ∂gaussianReal 0 1 :=
    integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i) (f := fun y => y ^ 2)
      (continuous_pow 2).aestronglyMeasurable
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hv
  simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
  rw [h1, hv]

private theorem integral_pi_gaussianReal_apply_mul {i j : Fin n} (hij : i ≠ j) :
    ∫ ω : Fin n → ℝ, ω i * ω j ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = 0 := by
  have hind : iIndepFun (fun i (ω : Fin n → ℝ) => ω i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ (y : ℝ) => y) fun _ => aemeasurable_id
  calc ∫ ω : Fin n → ℝ, ω i * ω j ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      = (∫ ω : Fin n → ℝ, ω i ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) *
          ∫ ω : Fin n → ℝ, ω j ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
        (hind.indepFun hij).integral_fun_mul_eq_mul_integral
          (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
    _ = 0 := by rw [integral_pi_gaussianReal_apply, zero_mul]

/-- **Non-vacuity of Example 3.4.19** (and so of `boundedOuterProb_leastSquares_finiteSieve`,
`boundedOuterProb_leastSquares_finiteSieve_rpow` and the maximal inequality): i.i.d. standard
Gaussian errors (the coordinates of the product law; `σ = 1`, finite variance), design points
`i/n`, the regression function `θ₀(z) = z` (Lipschitz, `α = L = 1`), the piecewise constant
sieve on `N_n = ⌈n^{1/3}⌉` cells, and a genuine least-squares estimator over it (`sieveLSE`, a
function of the data). Every hypothesis is discharged; the conclusion is
`‖θ̂ₙ − θ₀‖ₙ = O*_P(n^{−1/3})`. -/
theorem leastSquares_piecewiseConstant_nonvacuous :
    BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) fun n ω =>
      empNorm (gridDesign n) (sieveLSE (gridDesign n) (cellInd (sieveDim 1 n))
        (response (gridDesign n) (fun z => z) ω)) (fun z => z) /
          (n : ℝ) ^ (-((1 : ℝ) / (2 * 1 + 1))) :=
  boundedOuterProb_leastSquares_piecewiseConstant
    (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) (fun _ ω => ω)
    (fun _ => measurable_id) (fun _ i => memLp_pi_gaussianReal_apply i)
    (fun _ _ _ hij => integral_pi_gaussianReal_apply_mul hij) zero_le_one
    (fun _ i => by rw [integral_pi_gaussianReal_apply_sq, one_pow]) one_pos zero_le_one
    (fun z => z) (fun s _ t _ => by rw [Real.rpow_one, one_mul])
    (fun n ω => sieveLSE (gridDesign n) (cellInd (sieveDim 1 n))
      (response (gridDesign n) (fun z => z) ω))
    (fun n ω => isLSE_sieveLSE _ _ _)

end NonVacuity

end EmpiricalProcess.SievedMEstimators
