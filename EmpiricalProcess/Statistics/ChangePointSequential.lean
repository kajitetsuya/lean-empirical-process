/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ChangePointAlternatives
import EmpiricalProcess.Weak.UniformCLT

/-!
# The sequential empirical process under change-point alternatives

van der Vaart and Wellner (2023), §3.11.2, pp. 556–558: the display before Theorem 3.11.17
(p. 556), Theorem 3.11.17 (first assertion, p. 557) and Example 3.11.18 (p. 558). Under the
null the observations `Xₙ₁, …, Xₙₙ` are i.i.d. `P` on `(𝒳ⁿ, Pⁿ)`; under the alternative they
are independent with laws `Pₙᵢ`. The sequential empirical process on `𝒳ⁿ` is
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xₙᵢ) − Pf)` (`seqEmpProcPi`, an element of
`ℓ^∞([0, 1] × 𝓕)`; the library's `i` is the book's `i + 1`).

## Main results

* `weakConv_coordVec_seqEmpProcPi_score`: **the joint marginal convergence under the null**
  (the display before Theorem 3.11.17): every finite-dimensional marginal of
  `(ℤₙ, ∑ᵢ gₙᵢ(Xₙᵢ))` converges to a centered Gaussian law with covariance `seqScoreCov`
  (Kiefer–Müller covariance, cross covariance `c(s, f)`, variance `σ²`), by the multivariate
  Lindeberg–Feller theorem; the limit kernel is positive semidefinite.
* `tendsto_cov_arrayScore`: the covariance limit
  `n⁻¹ ∑_{i < ⌊ns⌋} P f h(·, (i+1)/n) → (P × λ) f h 1_{[0, s]}` under (3.11.15).
* `exists_weakConv_sumLInf_seqEmpProcPi_score`: **joint convergence in
  `ℓ^∞([0, 1] × 𝓕) × ℝ`** under the null (identified with `ℓ^∞(([0, 1] × 𝓕) ⊔ {∗})`), from the
  asymptotic tightness of `ℤₙ` and the marginal convergence.
* `TriangularDQM.weakConv_lInf_alt_of_weakConv_sumLInf`: **Le Cam's third lemma in `ℓ^∞(T)`**
  for triangular arrays with a tight Gaussian joint limit; the limit under the alternatives is
  identified through its marginals, so `ℓ^∞(T)` need not be separable.
* `weakConv_seqEmpProcPi_alt`: **Theorem 3.11.17, first assertion, for general triangular
  scores** (`TriangularDQM` with i.i.d. null laws and a covariance limit `c`).
* `weakConv_seqEmpProcPi_changePoint`: **Theorem 3.11.17, first assertion**, under (3.11.14)
  and (3.11.15) with the drift `(P × λ) f h 1_{[0, s]}`;
  `IsDonskerL2.weakConv_seqEmpProcPi_changePoint` is the form for `IsDonskerL2` classes, with
  the Kiefer–Müller limit under the null (Theorem 2.12.1,
  `IsDonskerL2.exists_weakConv_seqEmpProcPi`) and the drift constructed by
  `exists_lInf_changePointDrift`.
* `weakConv_seqEmpProcPi_changePointArray`: Theorem 3.11.17 for the change-point alternatives of
  Example 3.11.18, with drift `(s − t₀)⁺ P(fg)` (`integral_mul_changePointScore_eq`).
* `exists_weakConv_seqEmpProcPi_changePointArray_ratHalfLine`: non-vacuity, with rational
  half-line indicators under `P = ½(δ₀ + δ₁)` and a nonzero drift.

## Deviations from the book

* The book's proof shows joint asymptotic tightness of `(ℤₙ, ∑ᵢ gₙᵢ(Xₙᵢ))` in
  `ℓ^∞([0, 1] × 𝓕) × ℝ` and uses Prohorov's theorem; here the joint limit comes from
  Problem 1.5.3 (`exists_weakConv_sumLInf`), and the limit under the alternatives is identified
  through finite-dimensional marginals and tightness (`leCamLaw_map_coordVec_eq`), as for
  Theorem 3.11.12.
* The book assumes `𝓕` is `P`-Donsker; the main theorems assume instead that `ℤₙ` converges
  under `Pⁿ` to a tight limit (`𝓕` functionally Donsker), which Theorem 2.12.1 gives for
  `IsDonskerL2` classes. `ℤₙ` is defined for classes with an integrable envelope (the library's
  convention for the `ℓ^∞`-valued sequential process); the members of `𝓕` are measurable and
  in `L₂(P)`, as the multivariate central limit theorem of the book requires.
* `weakConv_seqEmpProcPi_alt` allows general scores `gₙᵢ` (the conclusion of Lemma 3.11.16 in
  the form `TriangularDQM`) with the covariance limit `c(s, f)` as a hypothesis.

## Related files

* The second assertion of Theorem 3.11.17 (under `‖P̄ₙf²‖_𝓕 = O(1)`,
  `n^{-1/2} ∑_{i ≤ ns} (δ_{Xₙᵢ} − Pₙᵢ)f ⇝ ℤ` under the alternatives, with the uniform
  convergence of the drift `n^{-1/2} ∑_{i ≤ ns} (Pₙᵢ − P)f` to `(P × λ) f h 1_{[0, s]}`) is in
  `EmpiricalProcess.Statistics.ChangePointCentered`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Real numbers as bounded functions on a point -/

section RealLInf

/-- A real number as an element of `ℓ^∞(Unit)`. -/
noncomputable def realLInf (v : ℝ) : LInf Unit :=
  ⟨fun _ => v, memℓp_infty_iff.2 ⟨|v|, by rintro _ ⟨_, rfl⟩; simp⟩⟩

@[simp] theorem realLInf_apply (v : ℝ) (u : Unit) : realLInf v u = v := rfl

theorem isometry_realLInf : Isometry realLInf := by
  refine Isometry.of_dist_eq fun v w => ?_
  rw [dist_eq_norm, Real.dist_eq]
  refine le_antisymm (lp.norm_le_of_forall_le (abs_nonneg _) fun u => ?_) ?_
  · simp
  · have := lp.norm_apply_le_norm ENNReal.top_ne_zero (realLInf v - realLInf w) ()
    simpa using this

theorem continuous_realLInf : Continuous realLInf := isometry_realLInf.continuous

end RealLInf

/-! ### Two matrix and Lindeberg tools -/

section Tools

open Matrix

/-- An entrywise limit of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_of_tendsto {ι : Type*} [Fintype ι] {A : ℕ → Matrix ι ι ℝ}
    (hA : ∀ n, (A n).PosSemidef) {B : Matrix ι ι ℝ}
    (hB : ∀ j l, Tendsto (fun n => A n j l) atTop (𝓝 (B j l))) : B.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun j l => ?_)
    fun x => ?_
  · have h1 : ∀ n, A n l j = A n j l := fun n => by
      have := congrFun (congrFun (hA n).1 j) l
      simpa [Matrix.conjTranspose_apply] using this
    simp only [star_trivial]
    exact tendsto_nhds_unique ((hB l j).congr h1) (hB j l)
  · have hlim : Tendsto (fun n => star x ⬝ᵥ (A n *ᵥ x)) atTop (𝓝 (star x ⬝ᵥ (B *ᵥ x))) := by
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_finsetSum _ fun j _ => (tendsto_finsetSum _ fun l _ =>
        (hB j l).mul tendsto_const_nhds).const_mul _
    exact ge_of_tendsto' hlim fun n => (hA n).dotProduct_mulVec_nonneg x

/-- The Lindeberg function of a sum of two nonnegative numbers:
`(a + b)² 1{a + b > ε} ≤ 4 (a² 1{a > ε/2} + b² 1{b > ε/2})`. -/
private theorem indicator_lt_sq_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ε : ℝ) :
    {x : ℝ | ε < x}.indicator (fun x => x ^ 2) (a + b) ≤
      4 * ({x : ℝ | ε / 2 < x}.indicator (fun x => x ^ 2) a +
        {x : ℝ | ε / 2 < x}.indicator (fun x => x ^ 2) b) := by
  have hI : ∀ y, 0 ≤ {x : ℝ | ε / 2 < x}.indicator (fun x => x ^ 2) y :=
    fun y => indicator_nonneg (fun x _ => sq_nonneg x) _
  by_cases h : ε < a + b
  · rw [indicator_of_mem (show a + b ∈ {x : ℝ | ε < x} from h)]
    by_cases h1 : ε / 2 < a
    · rw [indicator_of_mem (show a ∈ {x : ℝ | ε / 2 < x} from h1)]
      by_cases h2 : ε / 2 < b
      · rw [indicator_of_mem (show b ∈ {x : ℝ | ε / 2 < x} from h2)]
        nlinarith [sq_nonneg (a - b)]
      · rw [indicator_of_notMem (show b ∉ {x : ℝ | ε / 2 < x} from h2)]
        nlinarith
    · have h2 : ε / 2 < b := by linarith
      rw [indicator_of_notMem (show a ∉ {x : ℝ | ε / 2 < x} from h1),
        indicator_of_mem (show b ∈ {x : ℝ | ε / 2 < x} from h2)]
      nlinarith
  · rw [indicator_of_notMem (show a + b ∉ {x : ℝ | ε < x} from h)]
    exact mul_nonneg (by norm_num) (add_nonneg (hI a) (hI b))

end Tools

/-! ### The sequential empirical process on `𝒳ⁿ` -/

section SeqPi

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

private theorem abs_ite_mul_sub_integral_le {G : 𝒳 → ℝ} (hGi : Integrable G P) {f : 𝒳 → ℝ}
    (hf : ∀ z, |f z| ≤ G z) (b : Prop) [Decidable b] (y : 𝒳) :
    |(if b then (1 : ℝ) else 0) * (f y - ∫ z, f z ∂P)| ≤ G y + ∫ z, G z ∂P := by
  have hint : |∫ z, f z ∂P| ≤ ∫ z, G z ∂P :=
    abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun z => abs_nonneg _) hGi (Eventually.of_forall hf))
  have hG0 : 0 ≤ G y + ∫ z, G z ∂P :=
    add_nonneg ((abs_nonneg _).trans (hf y)) ((abs_nonneg _).trans hint)
  split_ifs
  · rw [one_mul]; exact (abs_sub _ _).trans (add_le_add (hf y) hint)
  · simpa using hG0

/-- **The sequential empirical process on `𝒳ⁿ`** (van der Vaart and Wellner (2023), §2.12.1,
p. 316, and §3.11.2, p. 556): for `y = (y₀, …, y_{n−1})`,
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(yᵢ) − Pf)`, as an element of `ℓ^∞([0, 1] × 𝓕)` for a
class with an integrable envelope `G`. It is `seqEmpProcLInf` evaluated at the first `n`
coordinates (`seqEmpProcPi_seqTake`); the library's `i` is the book's `i + 1`. -/
noncomputable def seqEmpProcPi (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : ℕ) (y : Fin n → 𝒳) :
    LInf (Set.Icc (0 : ℝ) 1 × 𝓕) :=
  ⟨fun p => (√(n : ℝ))⁻¹ * ∑ i : Fin n,
      (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        ((p.2 : 𝒳 → ℝ) (y i) - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P),
    memℓp_infty_iff.2 ⟨(√(n : ℝ))⁻¹ * ∑ i : Fin n, (G (y i) + ∫ z, G z ∂P), by
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_ite_mul_sub_integral_le hGi (hG p.2 p.2.2) _ _))
        (inv_nonneg.2 (Real.sqrt_nonneg _))⟩⟩

theorem seqEmpProcPi_apply (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : ℕ) (y : Fin n → 𝒳)
    (p : Set.Icc (0 : ℝ) 1 × 𝓕) :
    seqEmpProcPi P hGi hG n y p = (√(n : ℝ))⁻¹ * ∑ i : Fin n,
      (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        ((p.2 : 𝒳 → ℝ) (y i) - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P) := rfl

/-- `ℤₙ` on `𝒳ⁿ` at the first `n` coordinates of a sequence is the sequential empirical process
`seqEmpProcLInf` of the sequence. -/
theorem seqEmpProcPi_seqTake {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → 𝒳) :
    seqEmpProcPi P hGi hG n (seqTake n ω) =
      seqEmpProcLInf P hGi hG n (fun i => canonSample i ω) := by
  refine lp.ext (funext fun p => ?_)
  show seqEmpProcPi P hGi hG n (seqTake n ω) p = seqEmpProcLInf P hGi hG n _ p
  rw [seqEmpProcPi_apply, seqEmpProcLInf_apply, seqEmpProc, centeredPartialSum]
  congr 1
  exact sum_fin_indicator_mul (fun i => (p.2 : 𝒳 → ℝ) (ω i) - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P)
    (natFloor_mul_le p.1.2.2)

/-- **Theorem 2.12.1 on `𝒳ⁿ`** (van der Vaart and Wellner (2023), p. 317): for a nonempty
pointwise separable `IsDonskerL2` class of measurable functions with an integrable envelope,
`ℤₙ` converges under `Pⁿ` in `ℓ^∞([0, 1] × 𝓕)` to a tight Borel law with the Kiefer–Müller
marginals. This is `IsDonskerL2.exists_weakConv_seqEmpProcLInf` transported from `(𝒳^∞, P^∞)`
to `(𝒳ⁿ, Pⁿ)` (the coordinate projection is perfect). -/
theorem IsDonskerL2.exists_weakConv_seqEmpProcPi [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) (seqEmpProcPi P hGi hG) atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕), ν.map (coordVec c) = multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2) := by
  obtain ⟨ν, hνp, hνt, hνw, hνm⟩ := hD.exists_weakConv_seqEmpProcLInf hFm hGi hG hsep
  refine ⟨ν, hνp, hνt, ?_, fun k c => map_coordVec_eq (hνm k c)⟩
  refine (weakConv_canonLaw_seqTake_iff P (X := seqEmpProcPi P hGi hG)).1 ?_
  simpa only [seqEmpProcPi_seqTake] using hνw

end SeqPi

/-! ### Joint convergence under the null -/

section Kernel

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

theorem kieferMullerCov_comm (P : Measure 𝒳) (s t : ℝ) (f g : 𝒳 → ℝ) :
    kieferMullerCov P s t f g = kieferMullerCov P t s g f := by
  unfold kieferMullerCov
  rw [min_comm]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- **The covariance kernel of the joint limit** of `(ℤₙ, ∑ᵢ gₙᵢ(Xₙᵢ))` under the null, on the
formal union `([0, 1] × 𝓕) ⊔ {∗}` (van der Vaart and Wellner (2023), the display before
Theorem 3.11.17, p. 556): the Kiefer–Müller covariance `(s ∧ t)(Pfg − PfPg)` on
`[0, 1] × 𝓕`, the cross covariance `c(s, f)` and the variance `σ²` of the score sum. -/
noncomputable def seqScoreCov (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} (c : ℝ → (𝒳 → ℝ) → ℝ)
    (σ2 : ℝ) : (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit → (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit → ℝ
  | Sum.inl p, Sum.inl q => kieferMullerCov P p.1 q.1 p.2 q.2
  | Sum.inl p, Sum.inr _ => c p.1 p.2
  | Sum.inr _, Sum.inl q => c q.1 q.2
  | Sum.inr _, Sum.inr _ => σ2

theorem seqScoreCov_comm (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} (c : ℝ → (𝒳 → ℝ) → ℝ) (σ2 : ℝ)
    (a b : (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit) :
    seqScoreCov P c σ2 a b = seqScoreCov P c σ2 b a := by
  rcases a with p | _ <;> rcases b with q | _ <;> simp [seqScoreCov, kieferMullerCov_comm]

/-- The summands of `(ℤₙ, ∑ᵢ gₙᵢ(Xₙᵢ))` on the formal union: `n^{-1/2} 1{i < ⌊ns⌋} f(y)` at
`(s, f)` and `gₙᵢ(y)` at `∗`. -/
noncomputable def seqScoreTerm {𝓕 : Set (𝒳 → ℝ)} (g : ∀ n, Fin n → 𝒳 → ℝ) (n : ℕ)
    (i : Fin n) (y : 𝒳) : (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit → ℝ
  | Sum.inl p => (√(n : ℝ))⁻¹ *
      ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) * (p.2 : 𝒳 → ℝ) y)
  | Sum.inr _ => g n i y

variable {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {g : ∀ n, Fin n → 𝒳 → ℝ}

theorem seqScoreTerm_inl_sub_integral (n : ℕ) (i : Fin n) (y : 𝒳)
    (p : Set.Icc (0 : ℝ) 1 × 𝓕) :
    seqScoreTerm g n i y (Sum.inl p) - ∫ y', seqScoreTerm g n i y' (Sum.inl p) ∂P =
      (√(n : ℝ))⁻¹ * ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        ((p.2 : 𝒳 → ℝ) y - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P)) := by
  simp only [seqScoreTerm]
  rw [integral_const_mul, integral_const_mul]
  ring

theorem seqScoreTerm_inr_sub_integral (hg0 : ∀ n i, ∫ x, g n i x ∂P = 0) (n : ℕ) (i : Fin n)
    (y : 𝒳) (u : Unit) :
    seqScoreTerm (𝓕 := 𝓕) g n i y (Sum.inr u) -
      ∫ y', seqScoreTerm (𝓕 := 𝓕) g n i y' (Sum.inr u) ∂P = g n i y := by
  simp only [seqScoreTerm, hg0, sub_zero]

/-- `(ℤₙ, ∑ᵢ gₙᵢ(Xₙᵢ))` on the formal union is a sum of centered independent processes. -/
theorem sumLInf_seqEmpProcPi_apply {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hg0 : ∀ n i, ∫ x, g n i x ∂P = 0) (n : ℕ)
    (y : Fin n → 𝒳) (t : (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit) :
    sumLInf (seqEmpProcPi P hGi hG n y, realLInf (∑ i, g n i (y i))) t =
      ∑ i, (seqScoreTerm g n i (y i) t - ∫ y', seqScoreTerm g n i y' t ∂P) := by
  rcases t with p | u
  · rw [sumLInf_inl, seqEmpProcPi_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (seqScoreTerm_inl_sub_integral n i (y i) p).symm
  · rw [sumLInf_inr, realLInf_apply]
    exact Finset.sum_congr rfl fun i _ => (seqScoreTerm_inr_sub_integral hg0 n i (y i) u).symm

end Kernel

section JointNull

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {g : ∀ n, Fin n → 𝒳 → ℝ} {σ2 : ℝ}
  {c : ℝ → (𝒳 → ℝ) → ℝ}

/-- The covariances of the summands of `(ℤₙ, ∑ᵢ gₙᵢ(Xₙᵢ))` converge to `seqScoreCov`. -/
theorem tendsto_sum_integral_seqScoreTerm (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hg2 : ∀ n i, MemLp (g n i) 2 P) (hg0 : ∀ n i, ∫ x, g n i x ∂P = 0)
    (hvar : Tendsto (fun n => ∑ i, ∫ x, g n i x ^ 2 ∂P) atTop (𝓝 σ2))
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ 𝓕, Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ *
      ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) *
        ∫ x, f x * g n i x ∂P) atTop (𝓝 (c s f)))
    (a b : (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit) :
    Tendsto (fun n => ∑ i : Fin n,
      ∫ y, (seqScoreTerm g n i y a - ∫ y', seqScoreTerm g n i y' a ∂P) *
        (seqScoreTerm g n i y b - ∫ y', seqScoreTerm g n i y' b ∂P) ∂P) atTop
      (𝓝 (seqScoreCov P c σ2 a b)) := by
  have hsq : ∀ n : ℕ, (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := fun n => by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  -- the cross term
  have hcross : ∀ (p : Set.Icc (0 : ℝ) 1 × 𝓕) (n : ℕ) (i : Fin n),
      ∫ y, (√(n : ℝ))⁻¹ * ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        ((p.2 : 𝒳 → ℝ) y - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P)) * g n i y ∂P =
      (√(n : ℝ))⁻¹ * ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        ∫ x, (p.2 : 𝒳 → ℝ) x * g n i x ∂P) := by
    intro p n i
    have h1 : Integrable (fun x => (p.2 : 𝒳 → ℝ) x * g n i x) P :=
      (hf2 _ p.2.2).integrable_mul (hg2 n i)
    have h2 : Integrable (g n i) P := (hg2 n i).integrable one_le_two
    have : (fun y => (√(n : ℝ))⁻¹ * ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        ((p.2 : 𝒳 → ℝ) y - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P)) * g n i y) = fun y =>
        (√(n : ℝ))⁻¹ * ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          ((p.2 : 𝒳 → ℝ) y * g n i y - (∫ z, (p.2 : 𝒳 → ℝ) z ∂P) * g n i y)) := by
      funext y; ring
    rw [this, integral_const_mul, integral_const_mul, integral_sub h1 (h2.const_mul _),
      integral_const_mul, hg0, mul_zero, sub_zero]
  rcases a with p | u <;> rcases b with q | v
  · -- the Kiefer–Müller covariance
    simp only [seqScoreTerm_inl_sub_integral]
    have hC : ∀ n : ℕ, ∑ i : Fin n, ∫ y, (√(n : ℝ))⁻¹ *
        ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          ((p.2 : 𝒳 → ℝ) y - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P)) * ((√(n : ℝ))⁻¹ *
        ((if (i : ℕ) < ⌊(n : ℝ) * (q.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          ((q.2 : 𝒳 → ℝ) y - ∫ z, (q.2 : 𝒳 → ℝ) z ∂P))) ∂P =
        ((⌊min (p.1 : ℝ) q.1 * (n : ℝ)⌋₊ : ℝ) / n) * ∫ x, ((p.2 : 𝒳 → ℝ) x -
          ∫ z, (p.2 : 𝒳 → ℝ) z ∂P) * ((q.2 : 𝒳 → ℝ) x - ∫ z, (q.2 : 𝒳 → ℝ) z ∂P) ∂P := by
      intro n
      have hterm : ∀ i : Fin n, ∫ y, (√(n : ℝ))⁻¹ *
          ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
            ((p.2 : 𝒳 → ℝ) y - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P)) * ((√(n : ℝ))⁻¹ *
          ((if (i : ℕ) < ⌊(n : ℝ) * (q.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
            ((q.2 : 𝒳 → ℝ) y - ∫ z, (q.2 : 𝒳 → ℝ) z ∂P))) ∂P =
          (n : ℝ)⁻¹ * ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
            (if (i : ℕ) < ⌊(n : ℝ) * (q.1 : ℝ)⌋₊ then (1 : ℝ) else 0)) *
            ∫ x, ((p.2 : 𝒳 → ℝ) x - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P) *
              ((q.2 : 𝒳 → ℝ) x - ∫ z, (q.2 : 𝒳 → ℝ) z ∂P) ∂P := by
        intro i
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [← hsq n]
        ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_fin_indicator_mul_indicator (natFloor_mul_le p.1.2.2)]
      have hmono : Monotone fun t : ℝ => ⌊(n : ℝ) * t⌋₊ := fun a b hab =>
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))
      rw [← hmono.map_min, mul_comm (min (p.1 : ℝ) q.1), div_eq_inv_mul]
    refine Tendsto.congr (fun n => (hC n).symm) ?_
    exact ((tendsto_nat_floor_mul_div_atTop (le_min p.1.2.1 q.1.2.1)).comp
      tendsto_natCast_atTop_atTop).mul_const _
  · -- the cross covariance
    simp only [seqScoreTerm_inl_sub_integral, seqScoreTerm_inr_sub_integral hg0, hcross]
    refine (hc _ p.1.2 _ p.2.2).congr fun n => ?_
    rw [Finset.mul_sum]
  · simp only [seqScoreTerm_inl_sub_integral, seqScoreTerm_inr_sub_integral hg0]
    have : ∀ (n : ℕ) (i : Fin n), ∫ y, g n i y * ((√(n : ℝ))⁻¹ *
        ((if (i : ℕ) < ⌊(n : ℝ) * (q.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          ((q.2 : 𝒳 → ℝ) y - ∫ z, (q.2 : 𝒳 → ℝ) z ∂P))) ∂P =
        (√(n : ℝ))⁻¹ * ((if (i : ℕ) < ⌊(n : ℝ) * (q.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          ∫ x, (q.2 : 𝒳 → ℝ) x * g n i x ∂P) := fun n i => by
      rw [← hcross q n i]
      exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    simp only [this]
    refine (hc _ q.1.2 _ q.2.2).congr fun n => ?_
    rw [Finset.mul_sum]
  · simp only [seqScoreTerm_inr_sub_integral hg0]
    exact hvar.congr fun n => Finset.sum_congr rfl fun i _ =>
      integral_congr_ae (ae_of_all _ fun y => sq _)

end JointNull

section JointNullMarginals

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {g : ∀ n, Fin n → 𝒳 → ℝ} {σ2 : ℝ}
  {c : ℝ → (𝒳 → ℝ) → ℝ}

/-- **The joint marginal convergence under the null** (van der Vaart and Wellner (2023), the
display before Theorem 3.11.17, p. 556): for i.i.d. `Xₙ₁, …, Xₙₙ ∼ P` and scores `gₙᵢ` that are
measurable, centered, in `L₂(P)`, with `∑ᵢ Pgₙᵢ² → σ²` and the Lindeberg condition, and with
`n^{-1/2} ∑_{i < ⌊ns⌋} P f gₙᵢ → c(s, f)`, every finite-dimensional marginal of
`(ℤₙ, ∑ᵢ gₙᵢ(Xₙᵢ))` (indexed by points of the formal union `([0, 1] × 𝓕) ⊔ {∗}`) converges
weakly to the centered Gaussian law with covariance `seqScoreCov P c σ²`, which is positive
semidefinite. The proof is the multivariate Lindeberg–Feller theorem
(`weakConv_coordVec_multivariateGaussian_of_lindeberg`) with the envelope
`n^{-1/2} ∑ⱼ |fⱼ − Pfⱼ| + |gₙᵢ|`.

The book states this for `gₙᵢ = n^{-1/2} h(·, i/n)` with `c(s, f) = (P × λ) f h 1_{[0, s]}`
(`tendsto_cov_arrayScore` gives the covariance limit from (3.11.15)); here the scores are
general. The integrable envelope `G` is needed only for `ℤₙ` to be an element of
`ℓ^∞([0, 1] × 𝓕)`. -/
theorem weakConv_coordVec_seqEmpProcPi_score (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hgm : ∀ n i, Measurable (g n i)) (hg2 : ∀ n i, MemLp (g n i) 2 P)
    (hg0 : ∀ n i, ∫ x, g n i x ∂P = 0)
    (hvar : Tendsto (fun n => ∑ i, ∫ x, g n i x ^ 2 ∂P) atTop (𝓝 σ2))
    (hlind : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (g n i x) ∂P) atTop (𝓝 0))
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ 𝓕, Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ *
      ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) *
        ∫ x, f x * g n i x ∂P) atTop (𝓝 (c s f)))
    (k : ℕ) (c' : Fin k → (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit) :
    (Matrix.of fun j l => seqScoreCov P c σ2 (c' j) (c' l)).PosSemidef ∧
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => coordVec c' (sumLInf (seqEmpProcPi P hGi hG n y,
        realLInf (∑ i, g n i (y i))))) atTop
      (multivariateGaussian 0 (Matrix.of fun j l => seqScoreCov P c σ2 (c' j) (c' l))) := by
  classical
  set u : (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit → 𝒳 → ℝ :=
    Sum.elim (fun p y => (p.2 : 𝒳 → ℝ) y - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P) (fun _ _ => 0) with hudef
  have hu2 : ∀ t, MemLp (u t) 2 P := by
    rintro (p | _)
    · exact (hf2 _ p.2.2).sub (memLp_const _)
    · exact memLp_const 0
  have htm : ∀ (n : ℕ) (i : Fin n) (t : (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit),
      Measurable fun y => seqScoreTerm g n i y t := by
    rintro n i (p | _)
    · exact ((hFm _ p.2.2).const_mul _).const_mul _
    · exact hgm n i
  have hsq0 : ∀ n : ℕ, 0 ≤ (√(n : ℝ))⁻¹ := fun n => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hbd : ∀ (n : ℕ) (i : Fin n) y (t : (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit),
      |seqScoreTerm g n i y t - ∫ y', seqScoreTerm g n i y' t ∂P| ≤
        (√(n : ℝ))⁻¹ * |u t y| + |g n i y| := by
    rintro n i y (p | v)
    · rw [seqScoreTerm_inl_sub_integral]
      have h1 : |(√(n : ℝ))⁻¹ * ((if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          ((p.2 : 𝒳 → ℝ) y - ∫ z, (p.2 : 𝒳 → ℝ) z ∂P))| ≤
          (√(n : ℝ))⁻¹ * |u (Sum.inl p) y| := by
        rw [abs_mul, abs_of_nonneg (hsq0 n)]
        refine mul_le_mul_of_nonneg_left ?_ (hsq0 n)
        simp only [hudef, Sum.elim_inl]
        split_ifs <;> simp
      linarith [abs_nonneg (g n i y)]
    · rw [seqScoreTerm_inr_sub_integral hg0]
      have : 0 ≤ (√(n : ℝ))⁻¹ * |u (Sum.inr v) y| := mul_nonneg (hsq0 n) (abs_nonneg _)
      linarith
  -- the envelope
  set H : 𝒳 → ℝ := fun y => ∑ j, |u (c' j) y| with hHdef
  have hH2 : MemLp H 2 P := by
    convert memLp_finsetSum' Finset.univ fun j (_ : j ∈ Finset.univ) => (hu2 (c' j)).abs
      using 1
    funext y
    simp [hHdef, Finset.sum_apply]
  have hH0 : ∀ y, 0 ≤ H y := fun y => Finset.sum_nonneg fun j _ => abs_nonneg _
  set F : ∀ n : ℕ, Fin n → 𝒳 → ℝ := fun n i y => (√(n : ℝ))⁻¹ * H y + |g n i y| with hFdef
  have hF2 : ∀ (n : ℕ) (i : Fin n), MemLp (F n i) 2 P := fun n i =>
    (hH2.const_mul _).add (hg2 n i).abs
  have hF : ∀ (n : ℕ) (i : Fin n) y (j : Fin k),
      |seqScoreTerm g n i y (c' j) - ∫ y', seqScoreTerm g n i y' (c' j) ∂P| ≤ F n i y := by
    intro n i y j
    refine (hbd n i y (c' j)).trans ?_
    simp only [hFdef]
    have : |u (c' j) y| ≤ H y :=
      Finset.single_le_sum (f := fun j => |u (c' j) y|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
    have := mul_le_mul_of_nonneg_left this (hsq0 n)
    linarith
  -- the Lindeberg condition for the envelope
  have hFL : ∀ ε > 0, Tendsto (fun n => ∑ i : Fin n,
      ∫ y, {x : ℝ | ε < x}.indicator (fun x => x ^ 2) (F n i y) ∂P) atTop (𝓝 0) := by
    intro ε hε
    have hA := tendsto_natCast_mul_integral_indicator_inv_sqrt_mul (μ := P) hH2 (half_pos hε)
    have hB := hlind (ε / 2) (half_pos hε)
    have hlim := (hA.add hB).const_mul 4
    rw [add_zero, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => Finset.sum_nonneg fun i _ => integral_nonneg fun y =>
        indicator_nonneg (fun x _ => sq_nonneg x) _) fun n => ?_
    have hpt : ∀ (i : Fin n) y, {x : ℝ | ε < x}.indicator (fun x => x ^ 2) (F n i y) ≤
        4 * ({x : ℝ | ε / 2 < |x|}.indicator (fun x => x ^ 2) ((√(n : ℝ))⁻¹ * H y) +
          {x : ℝ | ε / 2 < |x|}.indicator (fun x => x ^ 2) (g n i y)) := by
      intro i y
      have ha : 0 ≤ (√(n : ℝ))⁻¹ * H y := mul_nonneg (hsq0 n) (hH0 y)
      have e1 : {x : ℝ | ε / 2 < x}.indicator (fun x => x ^ 2) ((√(n : ℝ))⁻¹ * H y) =
          {x : ℝ | ε / 2 < |x|}.indicator (fun x => x ^ 2) ((√(n : ℝ))⁻¹ * H y) := by
        simp only [Set.indicator, Set.mem_ofPred_eq, abs_of_nonneg ha]
      have e2 : {x : ℝ | ε / 2 < x}.indicator (fun x => x ^ 2) (|g n i y|) =
          {x : ℝ | ε / 2 < |x|}.indicator (fun x => x ^ 2) (g n i y) := by
        simp only [Set.indicator, Set.mem_ofPred_eq, sq_abs]
      rw [← e1, ← e2]
      exact indicator_lt_sq_add_le ha (abs_nonneg _) ε
    have hAi : Integrable (fun y => {x : ℝ | ε / 2 < |x|}.indicator (fun x => x ^ 2)
        ((√(n : ℝ))⁻¹ * H y)) P := integrable_indicator_abs_lt_sq (hH2.const_mul _) _
    have hBi : ∀ i : Fin n, Integrable (fun y => {x : ℝ | ε / 2 < |x|}.indicator
        (fun x => x ^ 2) (g n i y)) P := fun i => integrable_indicator_abs_lt_sq (hg2 n i) _
    refine (Finset.sum_le_sum fun i _ => integral_mono (integrable_indicator_lt_sq (hF2 n i) ε)
      ((hAi.add (hBi i)).const_mul 4) (hpt i)).trans (le_of_eq ?_)
    have : ∀ i : Fin n, ∫ y, 4 * ({x : ℝ | ε / 2 < |x|}.indicator (fun x => x ^ 2)
        ((√(n : ℝ))⁻¹ * H y) + {x : ℝ | ε / 2 < |x|}.indicator (fun x => x ^ 2) (g n i y)) ∂P =
        4 * (∫ y, {x : ℝ | ε / 2 < |x|}.indicator (fun x => x ^ 2) ((√(n : ℝ))⁻¹ * H y) ∂P +
          ∫ y, {x : ℝ | ε / 2 < |x|}.indicator (fun x => x ^ 2) (g n i y) ∂P) := fun i => by
      rw [integral_const_mul, integral_add hAi (hBi i)]
    simp only [Pi.add_apply]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the covariances
  have hK := tendsto_sum_integral_seqScoreTerm (P := P) (c := c) hf2 hg2 hg0 hvar hc
  -- the multivariate Lindeberg–Feller theorem
  have hmem : ∀ (n : ℕ) (x : Fin n → 𝒳), Memℓp (fun j : Fin k => ∑ i,
      (seqScoreTerm g n i (x i) (c' j) - ∫ y, seqScoreTerm g n i y (c' j) ∂P)) ∞ :=
    fun n x => memℓp_infty_iff.2 (Set.finite_range _).bddAbove
  set Xk : ∀ n : ℕ, (Fin n → 𝒳) → LInf (Fin k) := fun n x => ⟨_, hmem n x⟩ with hXkdef
  have h := weakConv_coordVec_multivariateGaussian_of_lindeberg (T := Fin k)
    (𝒳 := fun _ => 𝒳) (m := fun n => n) (P := fun _ _ => P)
    (Z := fun n i y j => seqScoreTerm g n i y (c' j)) (X := Xk)
    (fun n i t => htm n i (c' t)) (fun n x t => rfl) F hF2 hF hFL
    (K := fun j l => seqScoreCov P c σ2 (c' j) (c' l)) (fun j l => hK (c' j) (c' l)) k
    (fun j => j)
  have heq : (fun (n : ℕ) (x : Fin n → 𝒳) => coordVec (fun j : Fin k => j) (Xk n x)) =
      fun n y => coordVec c' (sumLInf (seqEmpProcPi P hGi hG n y,
        realLInf (∑ i, g n i (y i)))) := by
    funext n y
    simp only [coordVec, hXkdef]
    congr 1
    funext j
    exact (sumLInf_seqEmpProcPi_apply hGi hG hg0 n y (c' j)).symm
  rw [heq] at h
  refine ⟨?_, h⟩
  -- positive semidefiniteness, as a limit of covariance matrices
  set W : ∀ n : ℕ, Fin n → 𝒳 → EuclideanSpace ℝ (Fin k) := fun n i y =>
    WithLp.toLp 2 fun j => seqScoreTerm g n i y (c' j) - ∫ y', seqScoreTerm g n i y' (c' j) ∂P
    with hWdef
  have hW2 : ∀ (n : ℕ) (i : Fin n), MemLp (W n i) 2 P := fun n i =>
    MemLp.of_eval_piLp fun j => (hF2 n i).of_le (((htm n i (c' j)).sub_const _)
      ).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hF n i y j).trans (le_abs_self _))
  refine posSemidef_of_tendsto (A := fun n => ∑ i : Fin n,
    Matrix.of fun j l => ∫ y, W n i y j * W n i y l ∂P)
    (fun n => Matrix.posSemidef_sum _ fun i _ => posSemidef_secondMoment (hW2 n i))
    fun j l => ?_
  simp only [Matrix.sum_apply, Matrix.of_apply]
  exact hK (c' j) (c' l)

end JointNullMarginals

section JointNullLimit

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {g : ∀ n, Fin n → 𝒳 → ℝ} {σ2 : ℝ}
  {c : ℝ → (𝒳 → ℝ) → ℝ}

/-- **Joint convergence under the null in `ℓ^∞([0, 1] × 𝓕) × ℝ`** (van der Vaart and Wellner
(2023), the display before Theorem 3.11.17 and the tightness step of its proof, p. 557): if `ℤₙ`
is asymptotically tight in `ℓ^∞([0, 1] × 𝓕)` under `Pⁿ` (for instance, `𝓕` is
functionally Donsker, `IsDonskerL2.exists_weakConv_seqEmpProcPi`), then under the hypotheses of
`weakConv_coordVec_seqEmpProcPi_score` the pair `(ℤₙ, ∑ᵢ gₙᵢ(Xₙᵢ))`, identified with an element
of `ℓ^∞(([0, 1] × 𝓕) ⊔ {∗})` (`sumLInf`), converges weakly to a tight Borel law whose marginals
are centered Gaussian with covariance `seqScoreCov P c σ²`.

The book obtains joint tightness in `ℓ^∞([0, 1] × 𝓕) × ℝ` and applies Prohorov's theorem; here
the asymptotic tightness of both components and the marginal convergence give the joint limit
through Problem 1.5.3 (`exists_weakConv_sumLInf`). -/
theorem exists_weakConv_sumLInf_seqEmpProcPi_score (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hgm : ∀ n i, Measurable (g n i)) (hg2 : ∀ n i, MemLp (g n i) 2 P)
    (hg0 : ∀ n i, ∫ x, g n i x ∂P = 0)
    (hvar : Tendsto (fun n => ∑ i, ∫ x, g n i x ^ 2 ∂P) atTop (𝓝 σ2))
    (hlind : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (g n i x) ∂P) atTop (𝓝 0))
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ 𝓕, Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ *
      ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) *
        ∫ x, f x * g n i x ∂P) atTop (𝓝 (c s f)))
    (hT𝓕 : AsymptoticallyTight (fun n => Measure.pi fun _ : Fin n => P)
      (seqEmpProcPi P hGi hG) atTop) :
    ∃ ν : Measure (LInf ((Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ((Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n y => sumLInf (seqEmpProcPi P hGi hG n y, realLInf (∑ i, g n i (y i)))) atTop
        ν ∧
      ∀ k (c' : Fin k → (Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit), ν.map (coordVec c') =
        multivariateGaussian 0 (Matrix.of fun j l => seqScoreCov P c σ2 (c' j) (c' l)) := by
  have hmarg := weakConv_coordVec_seqEmpProcPi_score hFm hf2 hGi hG hgm hg2 hg0 hvar hlind hc
  -- the score sum, as an element of `ℓ^∞(Unit)`, is asymptotically tight
  have hY : AsymptoticallyTight (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => realLInf (∑ i, g n i (y i))) atTop := by
    have h1 := (hmarg 1 ![Sum.inr ()]).2
    have hφ : Continuous fun v : EuclideanSpace ℝ (Fin 1) => realLInf (v 0) :=
      continuous_realLInf.comp (PiLp.continuous_apply 2 _ 0)
    have h2 := h1.map hφ
    have h3 : (fun n (y : Fin n → 𝒳) => realLInf (coordVec ![Sum.inr ()] (sumLInf
        (seqEmpProcPi P hGi hG n y, realLInf (∑ i, g n i (y i)))) 0)) =
        fun n y => realLInf (∑ i, g n i (y i)) := by
      funext n y
      simp [coordVec]
    rw [h3] at h2
    exact h2.asymptoticallyTight_of_isTight
      (isTight_map_of_continuous (isTight_of_polishSpace _) hφ)
  have : Nonempty ((Set.Icc (0 : ℝ) 1 × 𝓕) ⊕ Unit) := ⟨Sum.inr ()⟩
  exact exists_weakConv_sumLInf hT𝓕 hY
    (fun k c' => multivariateGaussian 0 (Matrix.of fun j l => seqScoreCov P c σ2 (c' j) (c' l)))
    fun k c' => (hmarg k c').2

end JointNullLimit

/-! ### Le Cam's third lemma in `ℓ^∞(T)` for triangular arrays -/

section LeCamLInf

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {P Q : ∀ n, κ n → Measure 𝒳} [∀ n i, IsProbabilityMeasure (P n i)]
  [∀ n i, IsProbabilityMeasure (Q n i)] {g : ∀ n, κ n → 𝒳 → ℝ} {σ2 : ℝ}

/-- **Le Cam's third lemma in `ℓ^∞(T)` for triangular arrays with a Gaussian joint limit** (the
step "In view of Le Cam's third lemma" in the proof of Theorem 3.11.17, van der Vaart and
Wellner (2023), pp. 556–557, which is the argument of Theorem 3.11.12, p. 555). Let
`TriangularDQM P Q g σ²` hold and let `Xₙ` be statistics with values in `ℓ^∞(T)` such that under
the null `⊗ᵢ Pₙᵢ` the pair `(Xₙ, ∑ᵢ gₙᵢ(Xₙᵢ))`, as an element of `ℓ^∞(T ⊔ {∗})`, converges
weakly to a tight law `ν` whose marginals are centered Gaussian with a symmetric positive
semidefinite kernel `K`. Then under the alternatives `⊗ᵢ Qₙᵢ`, `Xₙ ⇝ X + c` with `X` the first
component of the limit and `c(t) = K(t, ∗)`.

The space `ℓ^∞(T)` need not be separable; the limit law is identified through its marginals
(`leCamLaw_map_coordVec_eq`) and its tightness. `K(∗, ∗) = σ²` is not assumed: it follows from
the convergence of `∑ᵢ gₙᵢ(Xₙᵢ)` to `N(0, σ²)`. -/
theorem TriangularDQM.weakConv_lInf_alt_of_weakConv_sumLInf (hT : TriangularDQM P Q g σ2)
    {T : Type*} {X : ∀ n, (κ n → 𝒳) → LInf T} {ν : Measure (LInf (T ⊕ Unit))}
    [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (T ⊕ Unit)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hjoint : WeakConv (fun n => Measure.pi (P n))
      (fun n y => sumLInf (X n y, realLInf (∑ i, g n i (y i)))) atTop ν)
    {K : T ⊕ Unit → T ⊕ Unit → ℝ} (hKs : ∀ a b, K a b = K b a)
    (hK : ∀ k (c : Fin k → T ⊕ Unit), (Matrix.of fun j l => K (c j) (c l)).PosSemidef)
    (hmarg : ∀ k (c : Fin k → T ⊕ Unit),
      ν.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l)))
    {cv : LInf T} (hcv : ∀ t, cv t = K (Sum.inl t) (Sum.inr ())) :
    WeakConv (fun n => Measure.pi (Q n)) X atTop ((ν.map lInfInl).map (· + cv)) := by
  -- the variance of the score coordinate is `σ²`
  have hVlaw := map_apply_linf_eq_gaussianReal hK hmarg (Sum.inr ())
  have hsum : WeakConv (fun n => Measure.pi (P n)) (fun n y => ∑ i, g n i (y i)) atTop
      (ν.map fun z => z (Sum.inr ())) := by
    have := hjoint.map (continuous_apply_linf (Sum.inr ()))
    simpa only [sumLInf_inr, realLInf_apply] using this
  have hgs : gaussianReal 0 (K (Sum.inr ()) (Sum.inr ())).toNNReal =
      gaussianReal 0 σ2.toNNReal := by
    rw [← hVlaw]
    exact WeakConv.unique hsum hT.weakConv_sum
  have hs0 : 0 ≤ K (Sum.inr ()) (Sum.inr ()) := by
    simpa using (hK 1 fun _ => Sum.inr ()).diag_nonneg (i := 0)
  have hss : K (Sum.inr ()) (Sum.inr ()) = σ2 := by
    have h1 := congrArg (fun μ => Var[id; μ]) hgs
    simp only [variance_id_gaussianReal] at h1
    rwa [Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hT.nonneg_variance] at h1
  -- Slutsky: `(Xₙ, log dQₙ/dPₙ)` and `(Xₙ, dQₙ/dPₙ)`
  set Φ : LInf (T ⊕ Unit) → LInf T × ℝ := fun z => (lInfInl z, z (Sum.inr ()) - σ2 / 2)
    with hΦdef
  have hΦc : Continuous Φ :=
    continuous_lInfInl.prodMk ((continuous_apply_linf _).sub continuous_const)
  have hnull : WeakConv (fun n => Measure.pi (P n))
      (fun n y => (X n y, ∑ i, g n i (y i) - σ2 / 2)) atTop (ν.map Φ) := by
    have h1 := hjoint.map hΦc
    have heq : (fun n (y : κ n → 𝒳) => Φ (sumLInf (X n y, realLInf (∑ i, g n i (y i))))) =
        fun n y => (X n y, ∑ i, g n i (y i) - σ2 / 2) := by
      funext n y
      exact Prod.ext (lInfInl_sumLInf _) rfl
    rwa [heq] at h1
  have hstep4 : WeakConv (fun n => Measure.pi (P n))
      (fun n y => (X n y, Real.log (likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y)))
      atTop (ν.map Φ) := by
    refine hnull.of_distTendstoOuterProb fun ε hε =>
      hT.tendsto_measure_pi_bad (half_pos hε) _ ?_
    intro n y hy hlan hLR
    have h2 := (TriangularDQM.log_likelihoodRatio_pi_close hlan hLR).2
    simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq] at hy
    rw [max_eq_right (abs_nonneg _)] at hy
    have : ∑ i, g n i (y i) - σ2 / 2 = ∑ i, g n i (y i) + -σ2 / 2 := by ring
    rw [this] at hy
    linarith
  set M := ν.map (tiltPair (S := T) () σ2) with hMdef
  have htm : Measurable (tiltPair (S := T) () σ2) := (continuous_tiltPair () σ2).measurable
  have hψ : Continuous fun p : LInf T × ℝ => (p.1, Real.exp p.2) :=
    continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)
  have hMeq : (ν.map Φ).map (fun p : LInf T × ℝ => (p.1, Real.exp p.2)) = M := by
    rw [Measure.map_map hψ.measurable hΦc.measurable]
    rfl
  have : IsProbabilityMeasure M := inferInstance
  have hstep5 : WeakConv (fun n => Measure.pi (P n))
      (fun n y => (X n y, likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y)) atTop M := by
    have h5 := hstep4.map hψ
    rw [hMeq] at h5
    refine h5.of_distTendstoOuterProb fun ε hε => hT.tendsto_measure_pi_bad one_pos _ ?_
    intro n y hy hlan hLR
    have h2 := (TriangularDQM.log_likelihoodRatio_pi_close hlan hLR).1
    simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.exp_log h2, sub_self,
      abs_zero, max_self] at hy
    linarith
  -- Le Cam's third lemma
  obtain ⟨hLp, hLw⟩ := hT.mutuallyContiguous.2.leCam_third (X := X) hstep5
  -- identification of the limit through its marginals
  have hLt := leCamLaw_isTight M fun ε hε => by
    obtain ⟨K₀, hK₀, hνK⟩ := hνt ε hε
    have hK₁ : IsCompact (lInfInl '' K₀) := hK₀.image continuous_lInfInl
    refine ⟨lInfInl '' K₀, hK₁, hνK.trans ?_⟩
    rw [hMdef, Measure.map_apply htm (measurable_fst hK₁.isClosed.measurableSet)]
    exact measure_mono fun z hz => ⟨z, hz, rfl⟩
  have hRt := isTight_map_of_continuous (isTight_map_of_continuous hνt continuous_lInfInl)
    (continuous_id.add continuous_const : Continuous fun x : LInf T => x + cv)
  have : IsProbabilityMeasure ((ν.map lInfInl).map (· + cv)) := inferInstance
  have hLeq : leCamLaw M = (ν.map lInfInl).map (· + cv) := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hLt hRt fun k c => ?_
    have := leCamLaw_map_coordVec_eq hKs hK hmarg () hcv c
    rwa [hss] at this
  rwa [hLeq] at hLw

end LeCamLInf

/-! ### Theorem 3.11.17 -/

section Theorem

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {Q : ∀ n, Fin n → Measure 𝒳}
  [∀ n i, IsProbabilityMeasure (Q n i)] {g : ∀ n, Fin n → 𝒳 → ℝ} {σ2 : ℝ}
  {c : ℝ → (𝒳 → ℝ) → ℝ}

/-- **Theorem 3.11.17, first assertion, for general triangular scores** (van der Vaart and
Wellner (2023), p. 557). Let the observations `Xₙ₁, …, Xₙₙ` be i.i.d. `P` under the null and
independent with laws `Qₙᵢ` under the alternative, and let `TriangularDQM P Q g σ²` hold
(the conclusion of Lemma 3.11.16). Let `𝓕` be a class of measurable `L₂(P)` functions with an
integrable envelope such that `ℤₙ ⇝ ν` in `ℓ^∞([0, 1] × 𝓕)` under `Pⁿ` with `ν` tight (`𝓕` is
functionally Donsker), and suppose `n^{-1/2} ∑_{i < ⌊ns⌋} P f gₙᵢ → c(s, f)` for every
`(s, f)`. Then `⊗ᵢ Qₙᵢ ◁▷ Pⁿ` and under the alternatives
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xₙᵢ) − Pf)` converges in `ℓ^∞([0, 1] × 𝓕)` to the law of
`ℤ + c`, `ℤ ∼ ν`, for any `c ∈ ℓ^∞([0, 1] × 𝓕)` with the given values.

The book takes `gₙᵢ = n^{-1/2} h(·, i/n)` under (3.11.14)–(3.11.15) and
`c(s, f) = (P × λ) f h 1_{[0, s]}`; that form is `weakConv_seqEmpProcPi_changePoint`. The book's
`𝓕` is `P`-Donsker; functional Donskerness is Theorem 2.12.1 (for `IsDonskerL2` classes,
`IsDonskerL2.exists_weakConv_seqEmpProcPi`). The integrable envelope is the library's
convention for `ℓ^∞`-valued sequential processes; the square integrability of the members of
`𝓕` is used for the multivariate central limit theorem, as in the book. -/
theorem weakConv_seqEmpProcPi_alt (hT : TriangularDQM (fun n (_ : Fin n) => P) Q g σ2)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ 𝓕, Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ *
      ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) *
        ∫ x, f x * g n i x ∂P) atTop (𝓝 (c s f)))
    {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hν : WeakConv (fun n => Measure.pi fun _ : Fin n => P) (seqEmpProcPi P hGi hG) atTop ν)
    {cv : LInf (Set.Icc (0 : ℝ) 1 × 𝓕)} (hcv : ∀ p, cv p = c p.1 p.2) :
    MutuallyContiguous (fun n => Measure.pi (Q n)) (fun n => Measure.pi fun _ : Fin n => P)
      atTop ∧
    WeakConv (fun n => Measure.pi (Q n)) (seqEmpProcPi P hGi hG) atTop (ν.map (· + cv)) := by
  have hmarg := weakConv_coordVec_seqEmpProcPi_score (c := c) hFm hf2 hGi hG hT.measurable
    hT.memLp hT.integral_eq_zero hT.tendsto_variance hT.lindeberg hc
  obtain ⟨ν', hν'p, hν't, hν'w, hν'm⟩ := exists_weakConv_sumLInf_seqEmpProcPi_score (c := c)
    hFm hf2 hGi hG hT.measurable hT.memLp hT.integral_eq_zero hT.tendsto_variance hT.lindeberg
    hc (hν.asymptoticallyTight_of_isTight hνt)
  have hνeq : ν = ν'.map lInfInl := by
    have h1 := hν'w.map continuous_lInfInl
    simp only [lInfInl_sumLInf] at h1
    exact WeakConv.unique hν h1
  refine ⟨hT.mutuallyContiguous, ?_⟩
  have := hT.weakConv_lInf_alt_of_weakConv_sumLInf hν't hν'w (seqScoreCov_comm P c σ2)
    (fun k c' => (hmarg k c').1) hν'm (cv := cv) hcv
  rwa [← hνeq] at this

end Theorem

/-! ### The book's form: scores `n^{-1/2} h(·, i/n)` -/

section BookForm

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- The signed form of `integral_prod_natCeil_eq`: for `n ≥ 1` and a jointly measurable `G`
whose slices `G(·, (i+1)/n)` are `P`-integrable,
`(P × λ) G(x, ⌈nt⌉₊/n) = n⁻¹ ∑_{i<n} P G(·, (i+1)/n)` (`λ` Lebesgue measure on `[0, 1]`). -/
theorem integral_prod_natCeil_eq_of_integrable {n : ℕ} (hn : 0 < n) {G : 𝒳 → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G))
    (hGi : ∀ i : Fin n, Integrable (fun x => G x ((((i : ℕ) : ℝ) + 1) / n)) P) :
    ∫ z, G z.1 (⌈(n : ℝ) * z.2⌉₊ / n) ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, G x ((((i : ℕ) : ℝ) + 1) / n) ∂P := by
  set ν₂ := P.prod (volume.restrict (Icc (0 : ℝ) 1)) with hν₂
  have hsm : Measurable fun z : 𝒳 × ℝ => (z.1, (⌈(n : ℝ) * z.2⌉₊ : ℝ) / n) :=
    measurable_fst.prodMk ((measurable_from_nat (f := fun k : ℕ => (k : ℝ) / n)).comp
      (Measurable.nat_ceil (measurable_const.mul measurable_snd)))
  have hcm : Measurable fun z : 𝒳 × ℝ => G z.1 (⌈(n : ℝ) * z.2⌉₊ / n) := hG.comp hsm
  have hci : Integrable (fun z : 𝒳 × ℝ => G z.1 (⌈(n : ℝ) * z.2⌉₊ / n)) ν₂ := by
    refine ⟨hcm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have := lintegral_prod_natCeil_eq (P := P) hn (F := fun x t => ‖G x t‖ₑ) hG.eNorm
    exact (le_of_eq this).trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2
      (by exact_mod_cast hn)) (ENNReal.sum_lt_top.2 fun i _ => (hGi i).2))
  have hp := integral_prod_natCeil_eq (P := P) hn (G := fun x t => max (G x t) 0)
    (hG.max measurable_const) (fun _ _ => le_max_right _ _) fun i => (hGi i).pos_part
  have hm := integral_prod_natCeil_eq (P := P) hn (G := fun x t => max (-G x t) 0)
    (hG.neg.max measurable_const) (fun _ _ => le_max_right _ _) fun i => (hGi i).neg_part
  calc ∫ z, G z.1 (⌈(n : ℝ) * z.2⌉₊ / n) ∂ν₂
      = ∫ z, (max (G z.1 (⌈(n : ℝ) * z.2⌉₊ / n)) 0 -
          max (-G z.1 (⌈(n : ℝ) * z.2⌉₊ / n)) 0) ∂ν₂ := by
        simp only [max_zero_sub_max_neg_zero_eq_self]
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, max (G x ((((i : ℕ) : ℝ) + 1) / n)) 0 ∂P -
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, max (-G x ((((i : ℕ) : ℝ) + 1) / n)) 0 ∂P := by
        rw [integral_sub hci.pos_part hci.neg_part]
        exact congrArg₂ _ hp hm
    _ = _ := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_sub (hGi i).pos_part (hGi i).neg_part]
        simp only [max_zero_sub_max_neg_zero_eq_self]

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The sums of the covariance display as integrals of the step approximation: for `n ≥ 1` and
`a ∈ ℕ`, `n^{-1/2} ∑_{i < a} P f gₙᵢ = (P × λ) f hₙ 1_{[0, a/n]}` for the scores
`gₙᵢ = n^{-1/2} h(·, (i+1)/n)` and `hₙ = stepApprox h n`. -/
theorem sum_integral_arrayScore_eq {h : 𝒳 → ℝ → ℝ} (hhm : Measurable (Function.uncurry h))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P) {f : 𝒳 → ℝ}
    (hfm : Measurable f) (hf2 : MemLp f 2 P) {n : ℕ} (hn : 0 < n) (a : ℕ) :
    (√(n : ℝ))⁻¹ * ∑ i : Fin n,
      (if (i : ℕ) < a then (1 : ℝ) else 0) * ∫ x, f x * arrayScore h n i x ∂P =
      ∫ z, f z.1 * stepApprox h n z.1 z.2 * (if z.2 ≤ (a : ℝ) / n then (1 : ℝ) else 0)
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hem : Measurable fun t : ℝ => if t ≤ (a : ℝ) / n then (1 : ℝ) else 0 :=
    measurable_const.ite measurableSet_Iic measurable_const
  have hGm : Measurable (Function.uncurry fun x t =>
      f x * h x t * (if t ≤ (a : ℝ) / n then (1 : ℝ) else 0)) :=
    ((hfm.comp measurable_fst).mul hhm).mul (hem.comp measurable_snd)
  have hGi : ∀ i : Fin n, Integrable (fun x => f x * h x ((((i : ℕ) : ℝ) + 1) / n) *
      (if (((i : ℕ) : ℝ) + 1) / n ≤ (a : ℝ) / n then (1 : ℝ) else 0)) P := fun i =>
    (hf2.integrable_mul (hslice2 _ (mem_Icc_succ_div i))).mul_const _
  have hstep := integral_prod_natCeil_eq_of_integrable hn hGm hGi
  have hc1 : ∀ t : ℝ, ((⌈(n : ℝ) * t⌉₊ : ℝ) / n ≤ (a : ℝ) / n ↔ t ≤ (a : ℝ) / n) := by
    intro t
    rw [div_le_div_iff_of_pos_right hn0, Nat.cast_le, Nat.ceil_le, le_div_iff₀ hn0, mul_comm]
  have hc2 : ∀ i : Fin n, ((((i : ℕ) : ℝ) + 1) / n ≤ (a : ℝ) / n ↔ (i : ℕ) < a) := by
    intro i
    rw [div_le_div_iff_of_pos_right hn0, Nat.lt_iff_add_one_le, ← Nat.cast_le (α := ℝ),
      Nat.cast_add, Nat.cast_one]
  have hl : ∫ z, f z.1 * stepApprox h n z.1 z.2 * (if z.2 ≤ (a : ℝ) / n then (1 : ℝ) else 0)
      ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) =
      ∫ z, f z.1 * h z.1 (⌈(n : ℝ) * z.2⌉₊ / n) *
        (if (⌈(n : ℝ) * z.2⌉₊ : ℝ) / n ≤ (a : ℝ) / n then (1 : ℝ) else 0)
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [stepApprox, hc1]
  rw [hl, hstep, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hc2 i, arrayScore]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← hsq]
  split_ifs <;> ring

/-- `(P × λ)(f(x)(1{t ≤ r} − 1{t ≤ s}))² ≤ Pf² (s − r)` for `r ≤ s` (`λ` Lebesgue measure on
`[0, 1]`). -/
theorem integral_sq_mul_indicator_sub_le {f : 𝒳 → ℝ} {r s : ℝ} (hrs : r ≤ s) :
    ∫ z, (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0) - f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0))
      ^ 2 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) ≤ (∫ x, f x ^ 2 ∂P) * (s - r) := by
  have hd : ∀ t : ℝ, ((if t ≤ r then (1 : ℝ) else 0) - (if t ≤ s then (1 : ℝ) else 0)) ^ 2 =
      (Ioc r s).indicator 1 t := by
    intro t
    by_cases h1 : t ≤ r
    · have h2 : t ≤ s := h1.trans hrs
      have h3 : t ∉ Ioc r s := fun h => absurd h.1 (not_lt.2 h1)
      simp [h1, h2, h3]
    · by_cases h2 : t ≤ s
      · have h3 : t ∈ Ioc r s := ⟨not_le.1 h1, h2⟩
        simp [h1, h2, h3]
      · have h3 : t ∉ Ioc r s := fun h => h2 h.2
        simp [h1, h2, h3]
  have hpt : ∀ z : 𝒳 × ℝ, (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0) -
      f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0)) ^ 2 = f z.1 ^ 2 * (Ioc r s).indicator 1 z.2 := by
    intro z
    rw [← hd z.2]
    ring
  simp_rw [hpt]
  rw [integral_prod_mul (fun x => f x ^ 2) ((Ioc r s).indicator 1),
    integral_indicator_one measurableSet_Ioc]
  refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun x => sq_nonneg _)
  rw [measureReal_def]
  calc ((volume.restrict (Icc (0 : ℝ) 1)) (Ioc r s)).toReal
      ≤ (volume (Ioc r s)).toReal :=
        ENNReal.toReal_mono (by simp [Real.volume_Ioc]) (Measure.restrict_le_self _)
    _ = s - r := by rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

/-- **The covariance limit of Theorem 3.11.17** (van der Vaart and Wellner (2023), the display
before the theorem, p. 556): for the scores `gₙᵢ = n^{-1/2} h(·, (i+1)/n)` (`arrayScore`,
library indexing `i ∈ Fin n`; the book's `h(·, i/n)`) under
(3.11.15), `h ∈ L₂(P × λ)` with `L₂(P)` slices, `f ∈ L₂(P)` and `s ∈ [0, 1]`,
`n^{-1/2} ∑_{i < ⌊ns⌋} P f gₙᵢ = n⁻¹ ∑_{i < ⌊ns⌋} P f h(·, (i+1)/n) → (P × λ) f h 1_{[0, s]}`.

The proof writes the sum as `(P × λ) f hₙ 1_{[0, ⌊ns⌋/n]}` with the step approximation `hₙ`
(`sum_integral_arrayScore_eq`) and bounds the two differences by the Cauchy–Schwarz inequality,
using `hₙ → h` in `L₂(P × λ)` and `λ(⌊ns⌋/n, s] ≤ 1/n`. -/
theorem tendsto_cov_arrayScore {h : 𝒳 → ℝ → ℝ} (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (h15 : TendstoStepApprox P h) {f : 𝒳 → ℝ} (hfm : Measurable f) (hf2 : MemLp f 2 P)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * ∑ i : Fin n,
      (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) * ∫ x, f x * arrayScore h n i x ∂P)
      atTop (𝓝 (∫ z, f z.1 * h z.1 z.2 * (if z.2 ≤ s then (1 : ℝ) else 0)
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))))) := by
  set lam : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hlam
  have : IsFiniteMeasure lam := ⟨by simp [hlam]⟩
  set ν₂ := P.prod lam with hν₂
  -- `f 1_{[0, r]} ∈ L₂(P × λ)`
  have hfw : ∀ r : ℝ, MemLp (fun z : 𝒳 × ℝ => f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0)) 2 ν₂ := by
    intro r
    refine (hf2.comp_fst lam).of_le ((hfm.comp measurable_fst).mul
      ((measurable_const.ite measurableSet_Iic measurable_const).comp
        measurable_snd)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> simp)
  set K1 : ℝ := ∫ z, f z.1 ^ 2 ∂ν₂ with hK1def
  have hK1 : 0 ≤ K1 := integral_nonneg fun z => sq_nonneg _
  have hfwsq : ∀ r : ℝ, ∫ z, (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0)) ^ 2 ∂ν₂ ≤ K1 :=
    fun r => integral_mono (hfw r).integrable_sq (hf2.comp_fst lam).integrable_sq fun z => by
      simp only; split_ifs <;> simp [sq_nonneg]
  set K2 : ℝ := ∫ z, h z.1 z.2 ^ 2 ∂ν₂ with hK2def
  have hK2 : 0 ≤ K2 := integral_nonneg fun z => sq_nonneg _
  have hh2' : MemLp (fun z : 𝒳 × ℝ => h z.1 z.2) 2 ν₂ := hh2
  -- `hₙ → h` in `L₂(P × λ)`
  have hD := eventually_memLp_sub_and_tendsto_integral_sq
    (f := fun n => Function.uncurry (stepApprox h n)) (measurable_stepApprox hhm) hh2 h15
  -- `f 1_{[0, ⌊ns⌋/n]} → f 1_{[0, s]}` in `L₂(P × λ)`
  set r : ℕ → ℝ := fun n => (⌊(n : ℝ) * s⌋₊ : ℝ) / n with hr
  have hrs : ∀ n : ℕ, 0 < n → r n ≤ s ∧ s - r n ≤ 1 / n := fun n hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨?_, ?_⟩
    · rw [hr, div_le_iff₀ hn0]
      have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hs.1)
      linarith [mul_comm (n : ℝ) s]
    · have := Nat.lt_floor_add_one ((n : ℝ) * s)
      rw [hr, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0, mul_comm]
      linarith
  set U2 : ℕ → 𝒳 × ℝ → ℝ := fun n z => f z.1 * (if z.2 ≤ r n then (1 : ℝ) else 0) -
    f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0) with hU2
  have hU20 : Tendsto (fun n => ∫ z, U2 n z ^ 2 ∂ν₂) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (∫ x, f x ^ 2 ∂P) * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (∫ x, f x ^ 2 ∂P)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => integral_nonneg fun z => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (integral_sq_mul_indicator_sub_le (hrs n hn).1).trans
      (mul_le_mul_of_nonneg_left (hrs n hn).2 (integral_nonneg fun x => sq_nonneg _))
  -- conclusion
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have hE1 := eventually_forall_abs_integral_mul_le hD.1 hD.2 hK1 hε4
  have hE2 := eventually_forall_abs_integral_mul_le (u := U2)
    (Eventually.of_forall fun n => (hfw _).sub (hfw s)) hU20 hK2 hε4
  obtain ⟨N, hN⟩ :=
    (hE1.and (hE2.and (hD.1.and (eventually_ge_atTop 1)))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN n hn
  rw [Real.dist_eq, sum_integral_arrayScore_eq hhm hslice2 hfm hf2 h4]
  have b1 := h1 _ (hfw (r n)) (hfwsq (r n))
  have b2 := h2 _ hh2' le_rfl
  have i1 : Integrable (fun z : 𝒳 × ℝ => (stepApprox h n z.1 z.2 - h z.1 z.2) *
      (f z.1 * (if z.2 ≤ r n then (1 : ℝ) else 0))) ν₂ := h3.integrable_mul (hfw _)
  have i2 : Integrable (fun z : 𝒳 × ℝ => h z.1 z.2 *
      (f z.1 * (if z.2 ≤ r n then (1 : ℝ) else 0))) ν₂ := hh2'.integrable_mul (hfw _)
  have i3 : Integrable (fun z : 𝒳 × ℝ => h z.1 z.2 *
      (f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0))) ν₂ := hh2'.integrable_mul (hfw s)
  have hdec : ∫ z, f z.1 * stepApprox h n z.1 z.2 * (if z.2 ≤ r n then (1 : ℝ) else 0) ∂ν₂ -
      ∫ z, f z.1 * h z.1 z.2 * (if z.2 ≤ s then (1 : ℝ) else 0) ∂ν₂ =
      ∫ z, (stepApprox h n z.1 z.2 - h z.1 z.2) *
        (f z.1 * (if z.2 ≤ r n then (1 : ℝ) else 0)) ∂ν₂ +
        ∫ z, U2 n z * h z.1 z.2 ∂ν₂ := by
    have e1 : ∫ z, f z.1 * stepApprox h n z.1 z.2 * (if z.2 ≤ r n then (1 : ℝ) else 0) ∂ν₂ =
        ∫ z, ((stepApprox h n z.1 z.2 - h z.1 z.2) *
          (f z.1 * (if z.2 ≤ r n then (1 : ℝ) else 0)) +
          h z.1 z.2 * (f z.1 * (if z.2 ≤ r n then (1 : ℝ) else 0))) ∂ν₂ :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    have e2 : ∫ z, f z.1 * h z.1 z.2 * (if z.2 ≤ s then (1 : ℝ) else 0) ∂ν₂ =
        ∫ z, h z.1 z.2 * (f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0)) ∂ν₂ :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    have e3 : ∫ z, U2 n z * h z.1 z.2 ∂ν₂ =
        ∫ z, (h z.1 z.2 * (f z.1 * (if z.2 ≤ r n then (1 : ℝ) else 0)) -
          h z.1 z.2 * (f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0))) ∂ν₂ :=
      integral_congr_ae (ae_of_all _ fun z => by simp only [hU2]; ring)
    rw [e1, e2, e3, integral_add i1 i2, integral_sub i2 i3]
    ring
  rw [show ((⌊(n : ℝ) * s⌋₊ : ℕ) : ℝ) / n = r n from rfl, hdec]
  calc _ ≤ |∫ z, (stepApprox h n z.1 z.2 - h z.1 z.2) *
          (f z.1 * (if z.2 ≤ r n then (1 : ℝ) else 0)) ∂ν₂| +
        |∫ z, U2 n z * h z.1 z.2 ∂ν₂| := abs_add_le _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add b1 b2
    _ < ε := by linarith

end BookForm

section BookTheorem

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {Pn : ∀ n, Fin n → Measure 𝒳}
  [∀ n i, IsProbabilityMeasure (Pn n i)] {h : 𝒳 → ℝ → ℝ}

omit [IsProbabilityMeasure P] in
/-- **The drift of Theorem 3.11.17 is bounded**: for a class with a square-integrable envelope
`G` and `h ∈ L₂(P × λ)`, `(s, f) ↦ (P × λ) f h 1_{[0, s]}` is an element of
`ℓ^∞([0, 1] × 𝓕)` (bounded by `(P × λ) G|h|`). The book's statement presupposes this. -/
theorem exists_lInf_changePointDrift (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    ∃ cv : LInf (Set.Icc (0 : ℝ) 1 × 𝓕), ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕,
      cv p = ∫ z, (p.2 : 𝒳 → ℝ) z.1 * h z.1 z.2 * (if z.2 ≤ (p.1 : ℝ) then (1 : ℝ) else 0)
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  set lam : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hlam
  have : IsFiniteMeasure lam := ⟨by simp [hlam]⟩
  have hB : Integrable (fun z : 𝒳 × ℝ => G z.1 * |h z.1 z.2|) (P.prod lam) :=
    (hG2.comp_fst lam).integrable_mul (hh2.abs)
  refine ⟨⟨fun p => ∫ z, (p.2 : 𝒳 → ℝ) z.1 * h z.1 z.2 *
      (if z.2 ≤ (p.1 : ℝ) then (1 : ℝ) else 0) ∂(P.prod lam),
    memℓp_infty_iff.2 ⟨∫ z, G z.1 * |h z.1 z.2| ∂(P.prod lam), ?_⟩⟩, fun p => rfl⟩
  rintro _ ⟨p, rfl⟩
  refine norm_integral_le_of_norm_le hB (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |(if z.2 ≤ (p.1 : ℝ) then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have h2 := hG _ p.2.2 z.1
  have h3 : |(p.2 : 𝒳 → ℝ) z.1| * |h z.1 z.2| ≤ G z.1 * |h z.1 z.2| :=
    mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  calc |(p.2 : 𝒳 → ℝ) z.1| * |h z.1 z.2| * |(if z.2 ≤ (p.1 : ℝ) then (1 : ℝ) else 0)|
      ≤ |(p.2 : 𝒳 → ℝ) z.1| * |h z.1 z.2| * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ G z.1 * |h z.1 z.2| := by rw [mul_one]; exact h3

/-- **Theorem 3.11.17, first assertion** (van der Vaart and Wellner (2023), p. 557). Let
`Pₙ = ⊗ᵢ Pₙᵢ` satisfy (3.11.14) and (3.11.15) with `h : 𝒳 × [0, 1] → ℝ` jointly measurable,
in `L₂(P × λ)`, with `L₂(P)` slices and `∫ h(x, t) dP(x) = 0` for every `t ∈ [0, 1]`. Let `𝓕`
be a class of measurable `L₂(P)` functions with an integrable envelope such that `ℤₙ ⇝ ν` in
`ℓ^∞([0, 1] × 𝓕)` under `Pⁿ` with `ν` tight. Then `Pₙ ◁▷ Pⁿ` and under `Pₙ`
`ℤₙ(s, f) = n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pf)` converges in `ℓ^∞([0, 1] × 𝓕)` to the law of
`ℤ(s, f) + (P × λ) f h 1_{[0, s]}`, `ℤ ∼ ν`.

Deviations from the book: the book's `𝓕` is `P`-Donsker and its `ℤ` is the Kiefer–Müller
process; here the null convergence of `ℤₙ` is the hypothesis (for `IsDonskerL2` classes it is
Theorem 2.12.1, see `IsDonskerL2.weakConv_seqEmpProcPi_changePoint`, where `ν` has the
Kiefer–Müller marginals). The integrable envelope is the library's convention for
`ℓ^∞`-valued sequential processes; the drift `c` is any element of `ℓ^∞([0, 1] × 𝓕)` with the
stated values (`exists_lInf_changePointDrift` constructs one for a square-integrable
envelope). Joint measurability of `h` and `L₂(P)` slices are the hypotheses of Lemma 3.11.16
in this library (`triangularDQM_of_arrayDifferentiableInQuadraticMean`). The library's
`i ∈ Fin n` is the book's `i + 1`. -/
theorem weakConv_seqEmpProcPi_changePoint (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (hslice0 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, h x t ∂P = 0)
    (h14 : ArrayDifferentiableInQuadraticMean P Pn h) (h15 : TendstoStepApprox P h)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hν : WeakConv (fun n => Measure.pi fun _ : Fin n => P) (seqEmpProcPi P hGi hG) atTop ν)
    {cv : LInf (Set.Icc (0 : ℝ) 1 × 𝓕)}
    (hcv : ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕, cv p = ∫ z, (p.2 : 𝒳 → ℝ) z.1 * h z.1 z.2 *
      (if z.2 ≤ (p.1 : ℝ) then (1 : ℝ) else 0) ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    MutuallyContiguous (fun n => Measure.pi (Pn n)) (fun n => Measure.pi fun _ : Fin n => P)
      atTop ∧
    WeakConv (fun n => Measure.pi (Pn n)) (seqEmpProcPi P hGi hG) atTop (ν.map (· + cv)) :=
  weakConv_seqEmpProcPi_alt (c := fun s f => ∫ z, f z.1 * h z.1 z.2 *
      (if z.2 ≤ s then (1 : ℝ) else 0) ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (triangularDQM_of_arrayDifferentiableInQuadraticMean hhm hh2 hslice2 hslice0 h14 h15)
    hFm hf2 hGi hG
    (fun _ hs f hf => tendsto_cov_arrayScore hhm hh2 hslice2 h15 (hFm f hf) (hf2 f hf) hs)
    hνt hν hcv

/-- **Theorem 3.11.17 for `IsDonskerL2` classes** (van der Vaart and Wellner (2023), p. 557,
with Theorem 2.12.1, p. 317): under (3.11.14)–(3.11.15) as in
`weakConv_seqEmpProcPi_changePoint`, for a nonempty pointwise separable `IsDonskerL2` class of
measurable functions with a square-integrable envelope there are a tight law `ν` on
`ℓ^∞([0, 1] × 𝓕)` with the Kiefer–Müller marginals `(s ∧ t)(Pfg − PfPg)` and a drift
`c ∈ ℓ^∞([0, 1] × 𝓕)`, `c(s, f) = (P × λ) f h 1_{[0, s]}`, such that `ℤₙ ⇝ ν` under `Pⁿ`,
`Pₙ ◁▷ Pⁿ`, and `ℤₙ ⇝ ν ∘ (· + c)⁻¹` under `Pₙ`. The square-integrable envelope (in place of
the book's `‖P‖_𝓕 < ∞`) is used for the boundedness of `c` and the library's `ℓ^∞`-valued
sequential process; pointwise separability is the hypothesis of the library's
Theorem 2.12.1. -/
theorem IsDonskerL2.weakConv_seqEmpProcPi_changePoint [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕)
    (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (hslice0 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, h x t ∂P = 0)
    (h14 : ArrayDifferentiableInQuadraticMean P Pn h) (h15 : TendstoStepApprox P h)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕), ν.map (coordVec c) = multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (seqEmpProcPi P (hG2.integrable one_le_two) hG) atTop ν ∧
      MutuallyContiguous (fun n => Measure.pi (Pn n)) (fun n => Measure.pi fun _ : Fin n => P)
        atTop ∧
      ∃ cv : LInf (Set.Icc (0 : ℝ) 1 × 𝓕), (∀ p : Set.Icc (0 : ℝ) 1 × 𝓕,
        cv p = ∫ z, (p.2 : 𝒳 → ℝ) z.1 * h z.1 z.2 * (if z.2 ≤ (p.1 : ℝ) then (1 : ℝ) else 0)
          ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))) ∧
        WeakConv (fun n => Measure.pi (Pn n)) (seqEmpProcPi P (hG2.integrable one_le_two) hG)
          atTop (ν.map (· + cv)) := by
  obtain ⟨ν, hνp, hνt, hνw, hνm⟩ :=
    hD.exists_weakConv_seqEmpProcPi hFm (hG2.integrable one_le_two) hG hsep
  obtain ⟨cv, hcv⟩ := exists_lInf_changePointDrift (h := h) hG2 hG hh2
  have := EmpiricalProcess.weakConv_seqEmpProcPi_changePoint hhm hh2 hslice2 hslice0 h14 h15
    hFm hD.1 (hG2.integrable one_le_two) hG hνt hνw hcv
  exact ⟨ν, hνp, hνt, hνm, hνw, this.1, cv, hcv, this.2⟩

end BookTheorem

/-! ### Example 3.11.18: change-point alternatives -/

section ChangePointExample

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)]
  {g : 𝒳 → ℝ} {t₀ : ℝ}

/-- The drift of Example 3.11.18: for `h(x, t) = g(x) 1{t > t₀}`, `t₀, s ∈ [0, 1]`,
`(P × λ) f h 1_{[0, s]} = (s − t₀)⁺ P(fg)`. -/
theorem integral_mul_changePointScore_eq (ht₀ : 0 ≤ t₀) {s : ℝ} (hs : s ≤ 1) {f : 𝒳 → ℝ} :
    ∫ z, f z.1 * changePointScore g t₀ z.1 z.2 * (if z.2 ≤ s then (1 : ℝ) else 0)
      ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) = max (s - t₀) 0 * ∫ x, f x * g x ∂P := by
  have hpt : ∀ z : 𝒳 × ℝ, f z.1 * changePointScore g t₀ z.1 z.2 *
      (if z.2 ≤ s then (1 : ℝ) else 0) = f z.1 * g z.1 * (Ioc t₀ s).indicator 1 z.2 := by
    intro z
    simp only [changePointScore, Set.indicator, mem_Ioc, Pi.one_apply]
    by_cases h1 : t₀ < z.2 <;> by_cases h2 : z.2 ≤ s <;> simp [h1, h2]
  simp_rw [hpt]
  rw [integral_prod_mul (fun x => f x * g x) ((Ioc t₀ s).indicator 1),
    integral_indicator_one measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
    show Ioc t₀ s ∩ Icc (0 : ℝ) 1 = Ioc t₀ s from
      inter_eq_left.2 fun t ht => ⟨ht₀.trans ht.1.le, ht.2.trans hs⟩,
    measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal', mul_comm]

/-- **Theorem 3.11.17 for the change-point alternatives of Example 3.11.18** (van der Vaart and
Wellner (2023), pp. 557–558). If `Pₙ` satisfies (3.11.10) with a measurable score `g` and
`t₀ ∈ (0, 1]` (the book has `t ∈ (0, 1)`; `t₀ = 1` is allowed here), then for the array
`Pₙᵢ = P` (`i ≤ ⌊nt₀⌋`), `Pₙᵢ = Pₙ` (`i > ⌊nt₀⌋`) and a class `𝓕` as in
`weakConv_seqEmpProcPi_changePoint`, `⊗ᵢ Pₙᵢ ◁▷ Pⁿ` and `ℤₙ` converges under the alternatives
to `ℤ(s, f) + (s − t₀)⁺ P(fg)`, `ℤ ∼ ν`. The drift `(s − t₀)⁺ P(fg)` is
`(P × λ) f h 1_{[0, s]}` for `h(x, t) = g(x) 1{t > t₀}` (`integral_mul_changePointScore_eq`). -/
theorem weakConv_seqEmpProcPi_changePointArray (hgm : Measurable g)
    (hdqm : DifferentiableInQuadraticMean P Pn g) (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hν : WeakConv (fun n => Measure.pi fun _ : Fin n => P) (seqEmpProcPi P hGi hG) atTop ν)
    {cv : LInf (Set.Icc (0 : ℝ) 1 × 𝓕)}
    (hcv : ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕,
      cv p = max ((p.1 : ℝ) - t₀) 0 * ∫ x, (p.2 : 𝒳 → ℝ) x * g x ∂P) :
    MutuallyContiguous (fun n => Measure.pi (changePointArray P Pn t₀ n))
      (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
    WeakConv (fun n => Measure.pi (changePointArray P Pn t₀ n)) (seqEmpProcPi P hGi hG) atTop
      (ν.map (· + cv)) := by
  have hg2 := memLp_two_of_differentiableInQuadraticMean hgm hdqm
  have hg0 := integral_eq_zero_of_differentiableInQuadraticMean hgm hdqm
  have hhm : Measurable (Function.uncurry (changePointScore g t₀)) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (hgm.comp measurable_fst) measurable_const
  refine weakConv_seqEmpProcPi_changePoint hhm (memLp_changePointScore hgm hg2)
    (fun t _ => ?_) (fun t _ => ?_) (arrayDifferentiableInQuadraticMean_changePoint hdqm)
    (tendstoStepApprox_changePointScore hgm hg2 ht₀.1) hFm hf2 hGi hG hνt hν fun p => ?_
  · by_cases ht : t₀ < t
    · simpa only [changePointScore, ht, ↓reduceIte] using hg2
    · simpa only [changePointScore, ht, ↓reduceIte] using memLp_const (0 : ℝ)
  · by_cases ht : t₀ < t
    · simpa only [changePointScore, ht, ↓reduceIte] using hg0
    · simp only [changePointScore, ht, ↓reduceIte, integral_zero]
  · rw [hcv, integral_mul_changePointScore_eq ht₀.1.le p.1.2.2]

/-- **Non-vacuity of Theorem 3.11.17 (Example 3.11.18)**: for `P = ½(δ₀ + δ₁)` on `ℝ`, the path
`dPₙ = (1 + g/√n) dP` with `g = −1` on `(−∞, 1/2]` and `1` elsewhere (which satisfies (3.11.10)),
the change point `t₀ = 1/2` and the rational half-line indicators `𝓕 = {1{x ≥ q} : q ∈ ℚ}`
(envelope `1`), every hypothesis of `weakConv_seqEmpProcPi_changePointArray` holds: `ℤₙ`
converges under `Pⁿ` to a tight law `ν` with the Kiefer–Müller marginals, and under the
alternatives to `ν ∘ (· + c)⁻¹` with a nonzero drift (`c(1, 1{x ≥ 1}) = ½ · ½ g(1) = ¼`). -/
theorem exists_weakConv_seqEmpProcPi_changePointArray_ratHalfLine :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (Pn : ℕ → Measure ℝ)
      (_ : ∀ n, IsProbabilityMeasure (Pn n)) (g : ℝ → ℝ),
      Measurable g ∧ DifferentiableInQuadraticMean P Pn g ∧
      ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × ratHalfLineClass)), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × ratHalfLineClass)),
          IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        (∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × ratHalfLineClass), ν.map (coordVec c) =
          multivariateGaussian 0
            (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) ∧
        WeakConv (fun n => Measure.pi fun _ : Fin n => P)
          (seqEmpProcPi P ((memLp_const (1 : ℝ)).integrable one_le_two)
            ratHalfLineClass_le_one) atTop ν ∧
        ∃ cv : LInf (Set.Icc (0 : ℝ) 1 × ratHalfLineClass), cv ≠ 0 ∧
          (∀ p : Set.Icc (0 : ℝ) 1 × ratHalfLineClass,
            cv p = max ((p.1 : ℝ) - 1 / 2) 0 * ∫ x, (p.2 : ℝ → ℝ) x * g x ∂P) ∧
          WeakConv (fun n => Measure.pi (changePointArray P Pn (1 / 2) n))
            (seqEmpProcPi P ((memLp_const (1 : ℝ)).integrable one_le_two)
              ratHalfLineClass_le_one) atTop (ν.map (· + cv)) := by
  -- the law, the score and the path
  set P : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) with hPdef
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  set g : ℝ → ℝ := fun x => if x ≤ 1 / 2 then -1 else 1 with hgdef
  have hgm : Measurable g := measurable_const.ite measurableSet_Iic measurable_const
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by simp only [g]; split_ifs <;> simp
  have hg0 : ∫ x, g x ∂P = 0 := by
    simp only [P, integral_smul_measure,
      integral_add_measure ((memLp_of_abs_le_one hgm hg1 1).integrable le_rfl)
        ((memLp_of_abs_le_one hgm hg1 1).integrable le_rfl), integral_dirac, g]
    norm_num
  have hPn : ∀ n, IsProbabilityMeasure (linPath P g n) :=
    isProbabilityMeasure_linPath hgm hg1 hg0
  have hdqm := differentiableInQuadraticMean_linPath (P := P) hgm hg1
  -- the null limit
  obtain ⟨ν, hνp, hνt, hνw, hνm⟩ := exists_weakConv_seqEmpProcLInf_ratHalfLine P
  have hνw' : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (seqEmpProcPi P ((memLp_const (1 : ℝ)).integrable one_le_two) ratHalfLineClass_le_one)
      atTop ν := by
    refine (weakConv_canonLaw_seqTake_iff P (X := seqEmpProcPi P
      ((memLp_const (1 : ℝ)).integrable one_le_two) ratHalfLineClass_le_one)).1 ?_
    simpa only [seqEmpProcPi_seqTake] using hνw
  have hFm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hF1 : ∀ f ∈ ratHalfLineClass, ∀ x, |f x| ≤ 1 := fun f hf x =>
    ratHalfLineClass_le_one f hf x
  have hf2 : ∀ f ∈ ratHalfLineClass, MemLp f 2 P := fun f hf =>
    memLp_of_abs_le_one (hFm f hf) (hF1 f hf) 2
  -- the drift
  obtain ⟨cv, hcv⟩ := exists_lInf_changePointDrift (P := P) (h := changePointScore g (1 / 2))
    (memLp_const (1 : ℝ)) ratHalfLineClass_le_one
    (memLp_changePointScore hgm (memLp_of_abs_le_one hgm hg1 2))
  have hcv' : ∀ p : Set.Icc (0 : ℝ) 1 × ratHalfLineClass,
      cv p = max ((p.1 : ℝ) - 1 / 2) 0 * ∫ x, (p.2 : ℝ → ℝ) x * g x ∂P := fun p => by
    rw [hcv, integral_mul_changePointScore_eq (by norm_num) p.1.2.2]
  have hres := weakConv_seqEmpProcPi_changePointArray (t₀ := 1 / 2) hgm hdqm
    ⟨by norm_num, by norm_num⟩ hFm hf2 _ _ hνt hνw' hcv'
  refine ⟨P, hP, linPath P g, hPn, g, hgm, hdqm, ν, hνp, hνt,
    fun k c => map_coordVec_eq (hνm k c), hνw', cv, ?_, hcv', hres.2⟩
  -- the drift is nonzero at `(1, 1{x ≥ 1})`
  intro h0
  set f₁ : ℝ → ℝ := (Ici ((1 : ℚ) : ℝ)).indicator fun _ => 1 with hf₁
  have hf₁m : f₁ ∈ ratHalfLineClass := ⟨1, rfl⟩
  set p₁ : Set.Icc (0 : ℝ) 1 × ratHalfLineClass := (⟨1, zero_le_one, le_rfl⟩, ⟨f₁, hf₁m⟩)
  have hfg : ∫ x, f₁ x * g x ∂P = 1 / 2 := by
    have hm : Measurable fun x => f₁ x * g x := (hFm f₁ hf₁m).mul hgm
    have hb : ∀ x, |f₁ x * g x| ≤ 1 := fun x => by
      rw [abs_mul]
      exact (mul_le_mul (hF1 f₁ hf₁m x) (hg1 x) (abs_nonneg _) zero_le_one).trans
        (le_of_eq (one_mul 1))
    rw [hPdef, integral_smul_measure,
      integral_add_measure ((memLp_of_abs_le_one hm hb 1).integrable le_rfl)
        ((memLp_of_abs_le_one hm hb 1).integrable le_rfl), integral_dirac, integral_dirac]
    simp only [f₁, g, Set.indicator, mem_Ici]
    norm_num
  have := hcv' p₁
  rw [h0, hfg] at this
  simp only [p₁] at this
  norm_num at this

end ChangePointExample

end EmpiricalProcess
