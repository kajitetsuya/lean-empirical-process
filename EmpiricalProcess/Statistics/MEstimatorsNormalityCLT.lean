/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimatorsNormalityLocal
import EmpiricalProcess.Probability.LindebergFeller
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Statistics.IndependenceBootstrapZ

/-!
# The limit law of i.i.d. M-estimators (Theorem 3.2.22, last assertion; Corollary 3.2.24)

van der Vaart and Wellner (2023), §3.2.4.1 (pp. 412–413).

## Setting

As in `Statistics/MEstimatorsNormalityLocal.lean`: observations on `(𝒳ⁿ, Pⁿ)`, a
finite-dimensional parameter space `E` with an orthonormal basis `b = (b₀, …, b_{d−1})`, the
localized functions `(ṁ_{n,θ₀})ᵢ = √n(m_{θ₀+bᵢ/√n} − m_θ₀)` (`localDiff`), and the covariance
operator `Σ` of the linear Gaussian process `G` (`E(G(g) − G(h))² = ⟪Σ(g − h), g − h⟫`), so that
`E G(bⱼ)G(bₗ) = (⟪Σbⱼ, bₗ⟫ + ⟪Σbₗ, bⱼ⟫)/2`.

## Main results

* `tendsto_integral_localDiff`: `P(ṁ_{n,θ₀})ᵢ → 0` under the two-term expansion of `P m_θ` at
  `θ₀` (the means of the localized functions vanish asymptotically).
* `weakConv_localScoreCoords`: **Theorem 3.2.22, last assertion** (p. 412): the vector
  `(𝔾ₙ(ṁ_{n,θ₀})ᵢ)ᵢ` converges weakly to `N(0, (E G(bⱼ)G(bₗ))ⱼₗ)`, by the Lindeberg–Feller
  theorem with the bound `|(ṁ_{n,θ₀})ᵢ| ≤ √n M_{2/√n}` and the Lindeberg condition on the
  envelopes `M_δ`.
* `weakConv_sqrt_mul_sub`: **Corollary 3.2.24** (p. 413), with the √n-rate and the asymptotic
  equicontinuity as hypotheses: `√n(θ̂ₙ − θ₀)` converges weakly to the image of
  `N(0, (E G(bⱼ)G(bₗ))ⱼₗ)` under `v ↦ −W(∑ⱼ vⱼ bⱼ)`, `W = V⁻¹`.
* `weakConv_repr_sqrt_mul_sub`: the same in the coordinates of `b`, with the limit identified as
  the book's `N(0, W Σ_G Wᵀ)`, i.e. covariance `(∑ₖ ∑ₗ W_{ik} W_{jl} E G(b_k)G(b_l))`, where
  `W_{ij} = ⟪bᵢ, W bⱼ⟫` (`posSemidef_symmForm_matrix`, `map_multivariateGaussian_mulVec`).

## Hypotheses compared with the book

* The book (p. 412) prints the bound `|(ṁ_{n,θ₀})ᵢ| ≤ δ⁻¹ M_δ` "for `δ = n^{-1}`". Two points
  need correction. With `δ = n^{-1}`, the envelope `M_δ` does not cover `θ₀ + eᵢ n^{-1/2}`, which
  is at distance `n^{-1/2} > n^{-1}` from `θ₀` (a typo for `n^{-1/2}`). Even with
  `δ = n^{-1/2}`, `M_δ` covers only `‖θ − θ₀‖ < δ`, which leaves out the boundary point
  `θ₀ + eᵢ n^{-1/2}`. Here `δ = 2n^{-1/2}` is used, which handles both and changes nothing in
  the argument.
* The envelopes `M_δ` are required only for `0 < δ ≤ 2` (the proof uses `δ = 1` and
  `δ = 2n^{-1/2}`), not on arbitrarily large balls.
* The Lindeberg condition `P*M_δ²{M_δ > η} = o(δ²)` is used with measurable `M_δ ∈ L₂(P)`
  (outer expectations replaced by integrals). The bound `P*M_δ² ≤ δ²` and the entropy condition
  enter only through the asymptotic equicontinuity hypothesis of `tendstoZero_localRem` (see
  `Statistics/MEstimatorsNormalityLocal.lean`) and are not assumed separately. With them in
  place of the equicontinuity and rate hypotheses (bracketing form (3.2.9)), Corollary 3.2.24 is
  `weakConv_sqrt_mul_sub_of_bracketing` in `Statistics/MEstimatorsNormalityBracketing.lean`.
* As in `tendstoZero_sqrt_mul_sub_add_localScore`, the `√n`-rate of `θ̂ₙ` is a hypothesis; the
  book obtains it from Theorem 3.2.5 (p. 412, "the rate of convergence of `θ̂ₙ` is `√n` by
  Theorem 3.2.5").
* `hTaylor` (the two-term expansion of `P m_θ`) is genuinely needed for the means
  `P(ṁ_{n,θ₀})ᵢ → 0`: for `m_θ = cθ` with `c ≠ 0` (no maximum), `P(ṁ_{n,θ₀})ᵢ = c √n`.
-/

namespace EmpiricalProcess.MEstimators

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real function on a finite index type, as an element of `ℓ^∞`. -/
noncomputable def finLInf {T : Type*} [Finite T] (v : T → ℝ) : LInf T :=
  ⟨v, memℓp_infty_iff.2 (Set.finite_range fun t => ‖v t‖).bddAbove⟩

@[simp]
theorem finLInf_apply {T : Type*} [Finite T] (v : T → ℝ) (t : T) : finLInf v t = v t := rfl

/-- The centered product: `P(f − Pf)(g − Pg) = P fg − Pf Pg` for `f, g ∈ L₂(P)`. -/
theorem integral_centered_mul_centered {f g : 𝒳 → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ x, (f x - ∫ z, f z ∂P) * (g x - ∫ z, g z ∂P) ∂P =
      ∫ x, f x * g x ∂P - (∫ x, f x ∂P) * ∫ x, g x ∂P := by
  set a := ∫ z, f z ∂P
  set c := ∫ z, g z ∂P
  have hfi := hf.integrable one_le_two
  have hgi := hg.integrable one_le_two
  have hfg : Integrable (fun x => f x * g x) P := hf.integrable_mul hg
  have e : ∀ x, (f x - a) * (g x - c) = (f x * g x - a * g x) - (c * f x - a * c) := by
    intro x; ring
  simp_rw [e]
  have i1 : Integrable (fun x => f x * g x - a * g x) P := hfg.sub (hgi.const_mul a)
  have i2 : Integrable (fun x => c * f x - a * c) P := (hfi.const_mul c).sub (integrable_const _)
  rw [integral_sub i1 i2, integral_sub hfg (hgi.const_mul a),
    integral_sub (hfi.const_mul c) (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const]
  simp only [probReal_univ, smul_eq_mul]
  ring

omit [IsProbabilityMeasure P] in
/-- **The localized means vanish** (used in the proof of Theorem 3.2.22, p. 412, for the
Lindeberg–Feller step): under the two-term expansion
`P m_{θ₀+h} = P m_θ₀ + ½ h'Vh + o(‖h‖²)`, `P √n(m_{θ₀+h/√n} − m_θ₀) = O(n^{-1/2}) → 0`. -/
theorem tendsto_integral_localDiff (m : E → 𝒳 → ℝ) (θ0 : E) (hint : ∀ θ, Integrable (m θ) P)
    (V : E →L[ℝ] E)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (h : E) : Tendsto (fun n : ℕ => ∫ x, localDiff m θ0 n h x ∂P) atTop (𝓝 0) := by
  obtain ⟨δ1, hδ1, hT⟩ := hTaylor 1 one_pos
  set C : ℝ := (1 / 2 * ‖V‖ + 1) * ‖h‖ ^ 2 with hC
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hs)
  filter_upwards [hs.eventually_gt_atTop (‖h‖ / δ1), eventually_ge_atTop 1] with n hn hn1
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  set u : E := (Real.sqrt n)⁻¹ • h with hu
  have hun : ‖u‖ = (Real.sqrt n)⁻¹ * ‖h‖ := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn]
  have hul : ‖u‖ < δ1 := by
    rw [hun, inv_mul_lt_iff₀ hsn]
    rw [div_lt_iff₀ hδ1] at hn
    linarith
  have heq : ∫ x, localDiff m θ0 n h x ∂P =
      Real.sqrt n * (∫ x, m (θ0 + u) x ∂P - ∫ x, m θ0 x ∂P) := by
    simp only [localDiff]
    rw [integral_const_mul, integral_sub (hint _) (hint _)]
  have hb : |∫ x, m (θ0 + u) x ∂P - ∫ x, m θ0 x ∂P| ≤ (1 / 2 * ‖V‖ + 1) * ‖u‖ ^ 2 := by
    have h1 := hT u hul
    have h2 : |⟪V u, u⟫| ≤ ‖V‖ * ‖u‖ ^ 2 := by
      calc |⟪V u, u⟫| ≤ ‖V u‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖V‖ * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right (V.le_opNorm u) (norm_nonneg _)
        _ = ‖V‖ * ‖u‖ ^ 2 := by ring
    have := abs_sub_abs_le_abs_sub (∫ x, m (θ0 + u) x ∂P - ∫ x, m θ0 x ∂P) (1 / 2 * ⟪V u, u⟫)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    nlinarith
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos hsn]
  calc Real.sqrt n * |∫ x, m (θ0 + u) x ∂P - ∫ x, m θ0 x ∂P|
      ≤ Real.sqrt n * ((1 / 2 * ‖V‖ + 1) * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hb hsn.le
    _ = C / Real.sqrt n := by
        rw [hun, hC]
        field_simp

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ E] in
/-- An `L₂(P)` envelope `|m_θ − m_θ₀| ≤ M_δ` (`‖θ − θ₀‖ < δ`) puts `m_θ − m_θ₀` in `L₂(P)`. -/
theorem memLp_sub_of_envelope (m : E → 𝒳 → ℝ) (θ0 : E) (hm : ∀ θ, Measurable (m θ))
    (M : ℝ → 𝒳 → ℝ) (hM2 : ∀ δ, 0 < δ → δ ≤ 2 → MemLp (M δ) 2 P)
    (hmM : ∀ δ, δ ≤ 2 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) (θ : E) (hθ : ‖θ - θ0‖ < δ) : MemLp (fun x => m θ x - m θ0 x) 2 P :=
  (hM2 δ hδ hδ2).of_le ((hm θ).sub (hm θ0)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hmM δ hδ2 θ hθ x).trans (le_abs_self _))

/-- **Theorem 3.2.22, last assertion** (p. 412): `𝔾ₙṁ_{n,θ₀} ⇝ (G(bᵢ))ᵢ`, that is, the vector
`(𝔾ₙ(√n(m_{θ₀+bᵢ/√n} − m_θ₀)))ᵢ` converges weakly to the centered normal law with covariance
`E G(bⱼ)G(bₗ) = (⟪Σbⱼ, bₗ⟫ + ⟪Σbₗ, bⱼ⟫)/2`. Hypotheses: measurable `m_θ ∈ L₁(P)`, envelopes
`M_δ ∈ L₂(P)` (`0 < δ ≤ 2`) of `{m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}` with the Lindeberg condition
`P M_δ²{M_δ > η} = o(δ²)`, the covariance condition (3.2.23) along `δ = n^{-1/2}`, and the
two-term expansion of `P m_θ` at `θ₀` (for the means). Proof: the Lindeberg–Feller theorem
(`weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope`) with the envelope
`M_{2/√n}` (see the module docstring for the factor `2`). -/
theorem weakConv_localScoreCoords {d : ℕ} [NeZero d] (m : E → 𝒳 → ℝ) (θ0 : E)
    (b : OrthonormalBasis (Fin d) ℝ E) (hint : ∀ θ, Integrable (m θ) P)
    (hm : ∀ θ, Measurable (m θ)) (M : ℝ → 𝒳 → ℝ)
    (hM2 : ∀ δ, 0 < δ → δ ≤ 2 → MemLp (M δ) 2 P)
    (hmM : ∀ δ, δ ≤ 2 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hMLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ =>
      (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (M δ x) ∂P) / δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (V : E →L[ℝ] E)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => (WithLp.toLp 2 fun j => empProc P (localDiff m θ0 n (b j)) y :
        EuclideanSpace ℝ (Fin d))) atTop
      (multivariateGaussian 0 (Matrix.of fun j l => (⟪S (b j), b l⟫ + ⟪S (b l), b j⟫) / 2)) := by
  have h2 := memLp_sub_of_envelope m θ0 hm M hM2 hmM one_pos one_le_two
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : ∀ n : ℕ, ∀ _i : Fin n, 0 < Real.sqrt n := fun n i =>
    Real.sqrt_pos.2 (by exact_mod_cast i.pos)
  have hle2 : ∀ n : ℕ, ∀ _i : Fin n, 2 / Real.sqrt n ≤ 2 := fun n i =>
    div_le_self two_pos.le (Real.one_le_sqrt.2 (by exact_mod_cast i.pos))
  have hw := weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope (T := Fin d)
    (𝒳 := fun _ => 𝒳) (m := fun n => n) (P := fun _ _ => P)
    (Z := fun n _ y t => (Real.sqrt n)⁻¹ * localDiff m θ0 n (b t) y)
    (X := fun n y => finLInf fun t => empProc P (localDiff m θ0 n (b t)) y)
    (fun n i t => ((((hm _).sub (hm θ0)).const_mul _)).const_mul _) ?_
    (fun n _ y => M (2 / Real.sqrt n) y)
    (fun n i => hM2 _ (div_pos two_pos (hpos n i)) (hle2 n i)) ?_ ?_
    (K := fun s t => (⟪S (b s), b t⟫ + ⟪S (b t), b s⟫) / 2) ?_ d id
  · exact hw
  · intro n x t
    simp only [finLInf_apply, empProc, integral_const_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro n i y t
    have hsn := hpos n i
    have hlt : ‖(θ0 + (Real.sqrt n)⁻¹ • b t) - θ0‖ < 2 / Real.sqrt n := by
      rw [add_sub_cancel_left, norm_smul, b.orthonormal.1 t, mul_one, Real.norm_eq_abs,
        abs_inv, abs_of_pos hsn, inv_eq_one_div]
      exact div_lt_div_of_pos_right one_lt_two hsn
    simp only [localDiff]
    rw [← mul_assoc, inv_mul_cancel₀ hsn.ne', one_mul]
    exact hmM _ (hle2 n i) _ hlt y
  · intro η hη
    have hδ : Tendsto (fun n : ℕ => 2 / Real.sqrt n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop hs,
        (eventually_ge_atTop 1).mono fun n hn =>
          div_pos two_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))⟩
    have hl := ((hMLind η hη).comp hδ).const_mul 4
    rw [mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
    norm_num
  · intro s t
    have hc := tendsto_integral_localDiff_mul m θ0 one_pos h2 S hcov (b s) (b t)
    have hms := tendsto_integral_localDiff m θ0 hint V hTaylor (b s)
    have hmt := tendsto_integral_localDiff m θ0 hint V hTaylor (b t)
    have hl := hc.sub (hms.mul hmt)
    rw [mul_zero, sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_memLp_localDiff m θ0 one_pos h2 1]
      with n hn hmn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hbs := hmn (b s) (by rw [b.orthonormal.1 s])
    have hbt := hmn (b t) (by rw [b.orthonormal.1 t])
    have hterm : ∀ _i : Fin n, ∫ y, ((Real.sqrt n)⁻¹ * localDiff m θ0 n (b s) y -
        ∫ y', (Real.sqrt n)⁻¹ * localDiff m θ0 n (b s) y' ∂P) *
        ((Real.sqrt n)⁻¹ * localDiff m θ0 n (b t) y -
          ∫ y', (Real.sqrt n)⁻¹ * localDiff m θ0 n (b t) y' ∂P) ∂P =
        (Real.sqrt n)⁻¹ ^ 2 * (∫ y, localDiff m θ0 n (b s) y * localDiff m θ0 n (b t) y ∂P -
          (∫ y, localDiff m θ0 n (b s) y ∂P) * ∫ y, localDiff m θ0 n (b t) y ∂P) := by
      intro _
      rw [integral_centered_mul_centered (hbs.const_mul _) (hbt.const_mul _),
        integral_const_mul, integral_const_mul]
      rw [show (fun y => (Real.sqrt n)⁻¹ * localDiff m θ0 n (b s) y *
          ((Real.sqrt n)⁻¹ * localDiff m θ0 n (b t) y)) = fun y => (Real.sqrt n)⁻¹ ^ 2 *
          (localDiff m θ0 n (b s) y * localDiff m θ0 n (b t) y) from funext fun y => by ring,
        integral_const_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_mul]

omit [IsProbabilityMeasure P] in
/-- **The limit covariance is positive semidefinite**: the matrix
`((⟪Σbⱼ, bₗ⟫ + ⟪Σbₗ, bⱼ⟫)/2)ⱼₗ` of `E G(bⱼ)G(bₗ)` is positive semidefinite, because
`xᵀ C x = ⟪Σh, h⟫` for `h = ∑ⱼ xⱼ bⱼ`, a limit of the nonnegative numbers
`P(√n(m_{θ₀+h/√n} − m_θ₀))²` by the covariance condition. -/
theorem posSemidef_symmForm_matrix {d : ℕ} (m : E → 𝒳 → ℝ) (θ0 : E)
    (b : OrthonormalBasis (Fin d) ℝ E) (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫)) :
    (Matrix.of fun j l => (⟪S (b j), b l⟫ + ⟪S (b l), b j⟫) / 2).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext j l
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    ring
  set h : E := b.repr.symm (WithLp.toLp 2 x) with hh
  have hc : ∀ i, ⟪b i, h⟫ = x i := fun i => by
    rw [← b.repr_apply_apply, hh, LinearIsometryEquiv.apply_symm_apply]
  have hnn : 0 ≤ ⟪S h, h⟫ := by
    have := hcov h 0
    simp only [sub_zero] at this
    exact ge_of_tendsto' this fun n => integral_nonneg fun y => sq_nonneg _
  have hinner : ∀ j, ∑ l, (⟪S (b j), b l⟫ + ⟪S (b l), b j⟫) / 2 * x l =
      (⟪S h, b j⟫ + ⟪S (b j), h⟫) / 2 := fun j => by
    rw [← sum_inner_mul_symmForm S b h (b j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hc]
    ring
  have hval : star x ⬝ᵥ (Matrix.of fun j l => (⟪S (b j), b l⟫ + ⟪S (b l), b j⟫) / 2) *ᵥ x =
      ⟪S h, h⟫ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
    simp_rw [hinner]
    have := sum_inner_mul_symmForm S b h h
    simp_rw [hc] at this
    calc ∑ j, x j * ((⟪S h, b j⟫ + ⟪S (b j), h⟫) / 2)
        = ∑ j, x j * ((⟪S (b j), h⟫ + ⟪S h, b j⟫) / 2) :=
          Finset.sum_congr rfl fun j _ => by rw [add_comm (⟪S h, b j⟫)]
      _ = ⟪S h, h⟫ := by rw [this]; ring
  rw [hval]
  exact hnn

/-- **Corollary 3.2.24** (p. 413). Let `X₁, …, Xₙ` be i.i.d. `P`, `E` finite-dimensional with
orthonormal basis `b`, `Θ` a neighbourhood of `θ₀`, `m_θ` measurable and `P`-integrable, with
the two-term expansion `P m_{θ₀+h} = P m_θ₀ + ½ h'Vh + o(‖h‖²)` (`V` symmetric,
`h'Vh ≤ −c‖h‖²`, `W` a right inverse of `V`), the covariance condition (3.2.23) along
`δ = n^{-1/2}` for a linear zero-mean Gaussian `G` with covariance operator `Σ`, envelopes
`M_δ ∈ L₂(P)` (`0 < δ ≤ 2`) with `P M_δ²{M_δ > η} = o(δ²)`, and asymptotic equicontinuity of
`h ↦ 𝔾ₙ(√n(m_{θ₀+h/√n} − m_θ₀))` on every ball (which the book derives from (3.2.8) or (3.2.9)
and `P*M_δ² ≤ δ²`). If `θ̂ₙ ∈ Θ`, `√n(θ̂ₙ − θ₀) = O*_P(1)` (the book: from Theorem 3.2.5) and
`ℙₙ m_θ̂ₙ ≥ sup_Θ ℙₙ m_θ − o_P(n⁻¹)`, then `√n(θ̂ₙ − θ₀)` converges weakly to the image of
`N(0, (E G(bⱼ)G(bₗ))ⱼₗ)` under `v ↦ −W(∑ⱼ vⱼ bⱼ)` (in the coordinates of `b` this is the
book's `N(0, W Σ_G Wᵀ)`: `weakConv_repr_sqrt_mul_sub`). Proof: Theorem 3.2.22
(`tendstoZero_sqrt_mul_sub_add_localScore`, `weakConv_localScoreCoords`), the continuous mapping
theorem and Slutsky's lemma (Lemma 1.10.2 (i), `WeakConv.of_distTendstoOuterProb`). -/
theorem weakConv_sqrt_mul_sub {d : ℕ} [NeZero d] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0) (m : E → 𝒳 → ℝ)
    (hint : ∀ θ, Integrable (m θ) P) (hm : ∀ θ, Measurable (m θ))
    (b : OrthonormalBasis (Fin d) ℝ E) (M : ℝ → 𝒳 → ℝ)
    (hM2 : ∀ δ, 0 < δ → δ ≤ 2 → MemLp (M δ) 2 P)
    (hmM : ∀ δ, δ ≤ 2 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hMLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ =>
      (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (M δ x) ∂P) / δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (haec : ∀ K, AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P) (X K)
      atTop)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (W : E →L[ℝ] E) (hW : ∀ z, V (W z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ∀ n, (Fin n → 𝒳) → E) (hθhΘ : ∀ n y, θh n y ∈ Θ)
    (hrate : BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => Real.sqrt n * ‖θh n y - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {y | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i) + η / n < (n : ℝ)⁻¹ * ∑ i, m θ (y i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n y => Real.sqrt n • (θh n y - θ0))
      atTop ((multivariateGaussian 0
        (Matrix.of fun j l => (⟪S (b j), b l⟫ + ⟪S (b l), b j⟫) / 2)).map
          fun v => -W (b.repr.symm v)) := by
  have h2 := memLp_sub_of_envelope m θ0 hm M hM2 hmM one_pos one_le_two
  set g : EuclideanSpace ℝ (Fin d) → E := fun v => -W (b.repr.symm v) with hg
  have hgc : Continuous g := (W.continuous.comp b.repr.symm.continuous).neg
  have hclt := (weakConv_localScoreCoords m θ0 b hint hm M hM2 hmM hMLind S hcov V
    hTaylor).map hgc
  have hrem := tendstoZero_sqrt_mul_sub_add_localScore Θ θ0 hΘ m hint b one_pos h2 S hcov X hX
    haec V hV hc hVneg W hW hTaylor θh hθhΘ hrate hnear
  refine hclt.of_distTendstoOuterProb fun ε hε => ?_
  refine (hrem ε hε).congr fun n => ?_
  congr 1
  ext y
  simp only [mem_ofPred_eq, abs_norm]
  have hrepr : b.repr.symm (WithLp.toLp 2 fun j => empProc P (localDiff m θ0 n (b j)) y) =
      localScore P m θ0 b y := by
    rw [← b.sum_repr_symm]
    rfl
  show _ ↔ ε < dist (-W (b.repr.symm
    (WithLp.toLp 2 fun j => empProc P (localDiff m θ0 n (b j)) y))) _
  rw [hrepr, dist_eq_norm, norm_sub_rev, sub_neg_eq_add]

/-- **Corollary 3.2.24 in the coordinates of `b`** (p. 413), with the book's limit: under the
hypotheses of `weakConv_sqrt_mul_sub`, the coordinate vector of `√n(θ̂ₙ − θ₀)` in the basis `b`
converges weakly to `N(0, W_b C W_bᵀ)`, where `W_b = (⟪bᵢ, W bⱼ⟫)ᵢⱼ` is the matrix of `W = V⁻¹`
and `C = (E G(bⱼ)G(bₗ))ⱼₗ`; that is, to the centered normal law with covariance
`(∑ₖ ∑ₗ W_{ik} W_{jl} E G(b_k)G(b_l))ᵢⱼ`. Proof: `weakConv_sqrt_mul_sub`, the continuous
mapping theorem for `b.repr`, the linear-image property `map_multivariateGaussian_mulVec`, and
positive semidefiniteness of `C` (`posSemidef_symmForm_matrix`). -/
theorem weakConv_repr_sqrt_mul_sub {d : ℕ} [NeZero d] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0) (m : E → 𝒳 → ℝ)
    (hint : ∀ θ, Integrable (m θ) P) (hm : ∀ θ, Measurable (m θ))
    (b : OrthonormalBasis (Fin d) ℝ E) (M : ℝ → 𝒳 → ℝ)
    (hM2 : ∀ δ, 0 < δ → δ ≤ 2 → MemLp (M δ) 2 P)
    (hmM : ∀ δ, δ ≤ 2 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hMLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ =>
      (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (M δ x) ∂P) / δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (haec : ∀ K, AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P) (X K)
      atTop)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (W : E →L[ℝ] E) (hW : ∀ z, V (W z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ∀ n, (Fin n → 𝒳) → E) (hθhΘ : ∀ n y, θh n y ∈ Θ)
    (hrate : BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => Real.sqrt n * ‖θh n y - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {y | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i) + η / n < (n : ℝ)⁻¹ * ∑ i, m θ (y i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => (b.repr (Real.sqrt n • (θh n y - θ0)) : EuclideanSpace ℝ (Fin d))) atTop
      (multivariateGaussian 0 ((Matrix.of fun i j => ⟪b i, W (b j)⟫) *
        (Matrix.of fun j l => (⟪S (b j), b l⟫ + ⟪S (b l), b j⟫) / 2) *
          (Matrix.of fun i j => ⟪b i, W (b j)⟫)ᵀ)) := by
  set Wm : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => ⟪b i, W (b j)⟫ with hWm
  set C : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun j l => (⟪S (b j), b l⟫ + ⟪S (b l), b j⟫) / 2 with hCdef
  have hw := (weakConv_sqrt_mul_sub Θ θ0 hΘ m hint hm b M hM2 hmM hMLind S hcov X hX haec V hV
    hc hVneg W hW hTaylor θh hθhΘ hrate hnear).map b.repr.continuous
  have hgc : Continuous fun v : EuclideanSpace ℝ (Fin d) => -W (b.repr.symm v) :=
    (W.continuous.comp b.repr.symm.continuous).neg
  have hfun : (b.repr ∘ fun v : EuclideanSpace ℝ (Fin d) => -W (b.repr.symm v)) =
      fun v => (WithLp.toLp 2 ((-Wm) *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin d)) := by
    funext v
    ext i
    rw [Function.comp_apply, b.repr_apply_apply, ← b.sum_repr_symm, inner_neg_right, map_sum,
      inner_sum]
    simp only [map_smul, real_inner_smul_right, Matrix.mulVec, dotProduct,
      Matrix.neg_apply, hWm, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
    ring
  rw [Measure.map_map b.repr.continuous.measurable hgc.measurable, hfun,
    map_multivariateGaussian_mulVec (posSemidef_symmForm_matrix m θ0 b S hcov)] at hw
  simp only [Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at hw
  exact hw

end EmpiricalProcess.MEstimators
