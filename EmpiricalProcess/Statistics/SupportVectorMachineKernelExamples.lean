/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SupportVectorMachineRate

/-!
# Support vector machines with Sobolev and Gaussian kernels (Examples 3.4.35–3.4.36)

van der Vaart and Wellner (2023), §3.4.12, Example 3.4.35 (Sobolev space, pp. 469–470), Example
3.4.36 (radial basis functions, pp. 470–472) and Problem 3.4.9 (p. 475). The examples bound the
modulus (3.4.31) by bracketing integrals of RKHS balls and balance the result against the bias
`P(m_{θₙ} − m_θ₀)`; this file proves the deterministic steps of these computations.

## Main results

* `abs_sum_mul_le_of_gram`: **Problem 3.4.9**: on a finite-dimensional space `lin(φ₁, …, φ_k)`
  whose Gram matrix `(Pφᵢφⱼ)` has smallest eigenvalue at least `λ > 0`,
  `‖β‖ ≤ λ^{−1/2} ‖b‖_{P,2}` and `|b(x)| ≤ λ^{−1/2} ‖b‖_{P,2} (∑ᵢ φᵢ(x)²)^{1/2}` for
  `b = ∑ βᵢφᵢ`; for polynomials of degree `< k` on `[0, 1]` this is the book's "the uniform
  norm of the polynomial `b` is bounded by a multiple of its `L₂`-norm".
* `abs_iterIntegral_le`: **the Sobolev bound of Example 3.4.35**: for `θ = I^k g` in the
  restricted Sobolev space `W^k_{2,0}[0, 1]` (`I g(x) = ∫₀ˣ g`, `g = θ^{(k)}`),
  `‖θ^{(l)}‖_∞ = ‖I^{k−l} g‖_∞ ≤ ‖g‖_{L₂[0,1]} = ‖θ‖_ℍ` for every `l < k`. This uniform bound
  is stronger than the book's `‖θ^{(l)}‖_{λ,2} ≤ ‖θ^{(k)}‖_{λ,2}` (p. 469), which it implies on
  `[0, 1]`.
* `le_of_le_mul_sqrt_add`, `not_forall_sqrt_recursion_le_printedBound`: the recursive bound of
  Example 3.4.35, `X ≤ a √X δ + R ⇒ X ≤ a²δ² + 2R`, and the misprint in `Mₙ(δ)` (below).
* `bandwidth_balance`: the bandwidth choice `σₙ = λₙ^{2/(α+2k)}` of Example 3.4.35, with the
  value `λₙ^{2α/(α+2k)}`, and its optimality up to a factor `2`.
* `rbf_rate_case_one`: the rate computation of Example 3.4.36 in the case `α ≤ ϰ/2 + 1/2`
  (logarithmic factors ignored), and the misprints in the displayed modulus and in the stated
  rate (below).

## Verified book errors

* **Misprint, Example 3.4.35** (p. 470): the recursion
  `‖θ − θ₀‖_∞ ≲ ‖θ − θ₀‖_∞^{1/2} δ + δ^{ϰ/(2ϰ+1)} + δ/λₙ + 1` gives
  `‖θ − θ₀‖_∞ ≲ δ² + δ/λₙ + 1`, not `Mₙ(δ) = δ² + δ/λₙ^{1/2} + 1`
  (`not_forall_sqrt_recursion_le_printedBound`). The next display,
  `γₙ(δ) = δ² + δ^{3/2}/λₙ^{1/2} + …`, is `Mₙ(δ)^{1/2} δ` for the corrected `Mₙ`; with the
  printed `Mₙ` it would contain `δ^{3/2}/λₙ^{1/4}`.
* **Misprint, Example 3.4.36** (p. 471): the displayed modulus
  `φₙ(δ) = J(δ)(1 + J(δ) δ/(δ² √n λₙ))` should have `γₙ(δ)²` in place of `δ²` (the `L₂` radius
  in Theorem 2.14.17, as in Example 3.4.35). With `γₙ(δ)²` the stated choices of `σₙ` and `λₙ`
  solve the rate equation; with `δ²` the rate equation fails by at least the factor
  `n^{1/(2α+3)}` (`rbf_rate_case_one`, first case; the second case `α ≥ ϰ/2 + 1/2` is
  `rbf_rate_case_two`, with the factor `n^{(ϰ+1)/(2(ϰ+1+αϰ+2α))}`).
* **Misstatement, Example 3.4.36** (p. 472): "the rates `δₙ` equal to `n^{−2α/(2α+3)}` and
  `n^{−α(ϰ+1)/(ϰ+1+αϰ+2α)}`": these are `σₙ^{αd} = δₙ²`, the rates for the excess risk
  `P(ℓ_{θ̂ₙ} − ℓ_θ₀)`; the rates for `δₙ` are their square roots.
* **Misprint, Example 3.4.35** (p. 470): in the display of `J̃`, the integrand
  `((δ/λₙ)/ε)^{1/ϰ}` should have exponent `1/k` (the entropy of the Sobolev ball of order `k`
  in the uniform norm is of order `(1/ε)^{1/k}`, Theorem 2.7.4), and the result should read
  `(δ/λₙ)^{1/(2k)} γ^{1−1/(2k)}`; the printed result mixes `k` and `ϰ`. Not formalized.
* The localization of Example 3.4.35 uses `δ^{ϰ/(2ϰ+1)}` where Lemma 3.4.29 gives
  `δ^{ϰ/(ϰ+1)}`; for `δ ≤ 1` the printed set is larger, so this weakens but does not invalidate
  the argument.

## Not formalized

The bracketing-entropy bounds of the RKHS balls (Theorem 2.7.4 for the Sobolev ball in the
uniform norm, Theorem 2.7.16 for the Gaussian RKHS), the integrals `J̃` of Example 3.4.35, the
Fourier computation of `‖θ₀ ∗ φ_{√2cσ}‖_ℍ` in Example 3.4.36, and the bias bounds through the
geometric noise exponent (the bias inequality of Lemma 3.4.34 is
`hingeExcess_smoothClassifier_le`).
-/

namespace EmpiricalProcess.SupportVectorMachines

open MeasureTheory Finset

/-! ### Problem 3.4.9: polynomials (finite-dimensional spaces) -/

/-- **Problem 3.4.9** (p. 475): if `λ ∑ βᵢ² ≤ P(∑ βᵢ φᵢ)²` for every `β` (`λ` a lower bound for
the smallest eigenvalue of the Gram matrix `(Pφᵢφⱼ)`), then for `b = ∑ βᵢ φᵢ`,
(ii) `‖β‖ ≤ λ^{−1/2} ‖b‖_{P,2}` and (i) `|b(x)| ≤ λ^{−1/2} ‖b‖_{P,2} (∑ φᵢ(x)²)^{1/2}`. -/
theorem abs_sum_mul_le_of_gram {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (φ : Fin k → Ω → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hgram : ∀ β : Fin k → ℝ, lam * ∑ i, β i ^ 2 ≤ ∫ x, (∑ i, β i * φ i x) ^ 2 ∂P)
    (β : Fin k → ℝ) :
    √(∑ i, β i ^ 2) ≤ (√lam)⁻¹ * √(∫ x, (∑ i, β i * φ i x) ^ 2 ∂P) ∧
    ∀ x, |∑ i, β i * φ i x| ≤
      (√lam)⁻¹ * √(∫ x, (∑ i, β i * φ i x) ^ 2 ∂P) * √(∑ i, φ i x ^ 2) := by
  have h1 : √(∑ i, β i ^ 2) ≤ (√lam)⁻¹ * √(∫ x, (∑ i, β i * φ i x) ^ 2 ∂P) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 hlam.le)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_inv_mul_iff₀ hlam]
    exact hgram β
  refine ⟨h1, fun x => ?_⟩
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |β i|) (fun i => |φ i x|)
  simp only [sq_abs] at hcs
  calc |∑ i, β i * φ i x| ≤ ∑ i, |β i| * |φ i x| := by
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun i => β i * φ i x) univ
    _ ≤ √(∑ i, β i ^ 2) * √(∑ i, φ i x ^ 2) := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)

/-- **Non-vacuity of `abs_sum_mul_le_of_gram`**: for the Dirac measure at `1` on `ℝ` and the
single function `φ₀(x) = x`, the Gram condition holds with `λ = 1`. -/
theorem abs_sum_mul_le_of_gram_nonvacuous :
    ∀ β : Fin 1 → ℝ, 1 * ∑ i, β i ^ 2 ≤
      ∫ x, (∑ i, β i * (fun (_ : Fin 1) (x : ℝ) => x) i x) ^ 2 ∂(Measure.dirac (1 : ℝ)) := by
  intro β
  simp

/-! ### Example 3.4.35: the restricted Sobolev space -/

/-- The iterated integral `I^m g`, `I g(x) = ∫₀ˣ g`. Every function in the restricted Sobolev
space `W^k_{2,0}[0, 1]` is `I^k g` for `g = θ^{(k)} ∈ L₂[0, 1]`, with `θ^{(l)} = I^{k−l} g`. -/
noncomputable def iterIntegral : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g => g
  | m + 1, g => fun x => ∫ t in (0 : ℝ)..x, iterIntegral m g t

/-- `|∫₀ˣ g| ≤ (∫₀¹ g²)^{1/2}` for `x ∈ [0, 1]` (the Cauchy–Schwarz inequality). -/
theorem abs_intervalIntegral_le_sqrt {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∫ t in (0 : ℝ)..x, g t| ≤ √(∫ t in (0 : ℝ)..1, g t ^ 2) := by
  obtain ⟨hx0, hx1⟩ := hx
  set G := ∫ t in (0 : ℝ)..1, g t ^ 2
  have hsub : Set.uIcc 0 x ⊆ Set.uIcc (0 : ℝ) 1 := Set.uIcc_subset_uIcc_left (by simp [hx0, hx1])
  have hgx : IntervalIntegrable g volume 0 x := hg.mono_set hsub
  have hg2x : IntervalIntegrable (fun t => g t ^ 2) volume 0 x := hg2.mono_set hsub
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hGx : ∫ t in (0 : ℝ)..x, g t ^ 2 ≤ G :=
    intervalIntegral.integral_mono_interval le_rfl hx0 hx1
      (Filter.Eventually.of_forall fun t => sq_nonneg _) hg2
  have habs : |∫ t in (0 : ℝ)..x, g t| ≤ ∫ t in (0 : ℝ)..x, |g t| :=
    intervalIntegral.abs_integral_le_integral_abs hx0
  -- `|g| ≤ (s g² + 1/s)/2` for every `s > 0`
  have hs : ∀ s : ℝ, 0 < s → ∫ t in (0 : ℝ)..x, |g t| ≤ (s * G + 1 / s) / 2 := fun s hs => by
    have hpt : ∀ t, |g t| ≤ (s * g t ^ 2 + 1 / s) / 2 := fun t => by
      rw [le_div_iff₀ two_pos]
      have : 0 ≤ (s * |g t| - 1) ^ 2 / s := by positivity
      have e : (s * |g t| - 1) ^ 2 / s = s * g t ^ 2 + 1 / s - 2 * |g t| := by
        field_simp; linear_combination s ^ 2 * sq_abs (g t)
      linarith
    calc ∫ t in (0 : ℝ)..x, |g t| ≤ ∫ t in (0 : ℝ)..x, (s * g t ^ 2 + 1 / s) / 2 :=
          intervalIntegral.integral_mono_on hx0 hgx.abs
            (((hg2x.const_mul s).add intervalIntegrable_const).div_const 2) fun t _ => hpt t
      _ = (s * (∫ t in (0 : ℝ)..x, g t ^ 2) + x / s) / 2 := by
          have e1 : ∫ t in (0 : ℝ)..x, (s * g t ^ 2 + 1 / s) =
              (∫ t in (0 : ℝ)..x, s * g t ^ 2) + ∫ t in (0 : ℝ)..x, 1 / s :=
            intervalIntegral.integral_add (hg2x.const_mul s) intervalIntegrable_const
          have e2 : ∫ t in (0 : ℝ)..x, s * g t ^ 2 = s * ∫ t in (0 : ℝ)..x, g t ^ 2 :=
            intervalIntegral.integral_const_mul s _
          have e3 : ∫ t in (0 : ℝ)..x, 1 / s = x / s := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div]
          rw [intervalIntegral.integral_div, e1, e2, e3]
      _ ≤ (s * G + 1 / s) / 2 :=
          div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hGx hs.le)
            (div_le_div_of_nonneg_right hx1 hs.le)) zero_le_two
  refine habs.trans (le_of_forall_pos_le_add fun η hη => ?_)
  have hpos : 0 < √G + η := by positivity
  have h := hs (1 / (√G + η)) (by positivity)
  refine h.trans ?_
  rw [one_div_one_div]
  have hGle : 1 / (√G + η) * G ≤ √G := by
    rw [one_div_mul_eq_div, div_le_iff₀ hpos]
    nlinarith [Real.sq_sqrt hG0, mul_nonneg (Real.sqrt_nonneg G) hη.le]
  linarith

/-- **The Sobolev bound of Example 3.4.35** (p. 469), in the form `‖θ^{(l)}‖_∞ ≤ ‖θ^{(k)}‖_{λ,2}`
for `l < k` on the restricted Sobolev space: for every `m ≥ 1` and `x ∈ [0, 1]`,
`|I^m g(x)| ≤ (∫₀¹ g²)^{1/2}`. This uniform bound is stronger than the book's
`‖θ^{(l)}‖_{λ,2} ≤ ‖θ^{(k)}‖_{λ,2}`. In particular the set `{θ : ‖θ‖_ℍ ≤ 1}` lies in the
uniform unit ball, together with the derivatives `θ', …, θ^{(k−1)}`. -/
theorem abs_iterIntegral_le {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1) :
    ∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iterIntegral m g x| ≤ √(∫ t in (0 : ℝ)..1, g t ^ 2) := by
  intro m hm
  induction m with
  | zero => exact absurd hm (by norm_num)
  | succ m ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      exact abs_intervalIntegral_le_sqrt hg hg2 hx
    · have ih' := ih hpos
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
        (f := iterIntegral m g) (C := √(∫ t in (0 : ℝ)..1, g t ^ 2)) fun t ht => by
          rw [Real.norm_eq_abs]
          refine ih' t ⟨?_, ?_⟩
          · rw [Set.uIoc_of_le hx.1] at ht; exact ht.1.le
          · rw [Set.uIoc_of_le hx.1] at ht; exact ht.2.trans hx.2
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hb
      exact hb.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hx.2)

/-- The recursive bound of Example 3.4.35 (p. 470): `X ≤ a √X δ + R` implies
`X ≤ a² δ² + 2R`. -/
theorem le_of_le_mul_sqrt_add {X a δ R : ℝ} (hX : 0 ≤ X) (h : X ≤ a * √X * δ + R) :
    X ≤ a ^ 2 * δ ^ 2 + 2 * R := by
  have hs := Real.sq_sqrt hX
  nlinarith [sq_nonneg (a * δ - √X)]

/-- **Misprint in Example 3.4.35** (p. 470): the recursive bound
`‖θ − θ₀‖_∞ ≲ ‖θ − θ₀‖_∞^{1/2} δ + δ/λ + 1` gives `‖θ − θ₀‖_∞ ≲ δ² + δ/λ + 1`
(`le_of_le_mul_sqrt_add`), not the book's `Mₙ(δ) = δ² + δ/λ^{1/2} + 1`: already for `δ = 1`
and unit constants, no `C` gives `X ≤ C (δ² + δ/√λ + 1)` for all `λ ∈ (0, 1]` and all `X ≥ 0`
satisfying `X ≤ √X δ + δ/λ + 1`. The book's next display
`γₙ(δ) = δ² + δ^{3/2}/λ^{1/2} + …` matches `Mₙ(δ)^{1/2} δ` only for the corrected `Mₙ`. -/
theorem not_forall_sqrt_recursion_le_printedBound :
    ¬ ∃ C : ℝ, ∀ X lam : ℝ, 0 < lam → lam ≤ 1 → 0 ≤ X → X ≤ √X * 1 + 1 / lam + 1 →
      X ≤ C * (1 ^ 2 + 1 / √lam + 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * |C| + 3)
  have hm0 : (0 : ℝ) < m := by linarith [abs_nonneg C]
  have hlam : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith [abs_nonneg C]
  have hlam1 : 1 / (m : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hsq : √(1 / (m : ℝ) ^ 2) = 1 / m := by
    rw [Real.sqrt_div' 1 (sq_nonneg _), Real.sqrt_one, Real.sqrt_sq hm0.le]
  have h := hC ((m : ℝ) ^ 2) (1 / (m : ℝ) ^ 2) hlam hlam1 (by positivity) (by
    rw [Real.sqrt_sq hm0.le, one_div_one_div]; nlinarith)
  rw [hsq, one_div_one_div] at h
  have : C * (1 ^ 2 + m + 1) ≤ |C| * (m + 2) := by
    nlinarith [le_abs_self C, abs_nonneg C]
  nlinarith [abs_nonneg C]

/-- **The bandwidth choice of Example 3.4.35** (p. 470): for `α, k, λ > 0`,
`σₙ = λ^{2/(α+2k)}` balances the two terms, `σₙ^α = λ² σₙ^{−2k} = λ^{2α/(α+2k)}`, and no
bandwidth does better than this value: `σ^α + λ² σ^{−2k} ≥ λ^{2α/(α+2k)}` for every `σ > 0`. -/
theorem bandwidth_balance {α k lam : ℝ} (hα : 0 < α) (hk : 0 < k) (hlam : 0 < lam) :
    (lam ^ (2 / (α + 2 * k))) ^ α = lam ^ (2 * α / (α + 2 * k)) ∧
    lam ^ 2 * (lam ^ (2 / (α + 2 * k))) ^ (-2 * k) = lam ^ (2 * α / (α + 2 * k)) ∧
    ∀ σ : ℝ, 0 < σ → lam ^ (2 * α / (α + 2 * k)) ≤ σ ^ α + lam ^ 2 * σ ^ (-2 * k) := by
  have hd : 0 < α + 2 * k := by linarith
  have e1 : (lam ^ (2 / (α + 2 * k))) ^ α = lam ^ (2 * α / (α + 2 * k)) := by
    rw [← Real.rpow_mul hlam.le]; congr 1; field_simp
  have e2 : lam ^ 2 * (lam ^ (2 / (α + 2 * k))) ^ (-2 * k) = lam ^ (2 * α / (α + 2 * k)) := by
    rw [← Real.rpow_mul hlam.le, ← Real.rpow_natCast, ← Real.rpow_add hlam]
    congr 1; field_simp; push_cast; ring
  refine ⟨e1, e2, fun σ hσ => ?_⟩
  set s := lam ^ (2 / (α + 2 * k))
  have hs : 0 < s := Real.rpow_pos_of_pos hlam _
  rcases le_or_gt s σ with h | h
  · have : s ^ α ≤ σ ^ α := Real.rpow_le_rpow hs.le h hα.le
    have : 0 ≤ lam ^ 2 * σ ^ (-2 * k) := by positivity
    linarith
  · have : s ^ (-2 * k) ≤ σ ^ (-2 * k) :=
      Real.rpow_le_rpow_of_nonpos hσ h.le (by linarith)
    have h2 : lam ^ 2 * s ^ (-2 * k) ≤ lam ^ 2 * σ ^ (-2 * k) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have : 0 ≤ σ ^ α := by positivity
    linarith


/-! ### Example 3.4.36: the rate computation for radial basis functions -/

/-- **The rate computation of Example 3.4.36** (pp. 471–472), first case `α ≤ ϰ/2 + 1/2`, with
logarithmic factors ignored. With `u = 1/(2α + 3)`, `σₙ = n^{−2u/d}`, `λₙ = n^{−(α+1)u}` and
`δₙ = n^{−αu}`, put `γₙ(δ) = δ^{3/2}/λₙ^{1/2} + δ + δ^{ϰ/(ϰ+1)}` and `J(δ) = γₙ(δ) σₙ^{−d/2}`.
Then (i) both bias equations `δₙ² = σₙ^{αd}` and `δₙ² = λₙ² σₙ^{−d}` hold; (ii) with the
maximal inequality of Theorem 2.14.17 in the form `φₙ(δ) = J (1 + J (δ/λₙ)/(γₙ(δ)² √n))`
(envelope `δ/λₙ`, `L₂` radius `γₙ(δ)`) the rate equation `φₙ(δₙ) ≤ 4 √n δₙ²` holds; (iii) with
the book's displayed `φₙ(δ) = J (1 + J (δ/λₙ)/(δ² √n))` it fails by at least the factor `n^u`:
`φₙ(δₙ) ≥ n^u √n δₙ²`. So the book's `δ²` in the display is a misprint for `γₙ(δ)²` (as in
Example 3.4.35). Moreover the book's rate `n^{−2α/(2α+3)}` is `δₙ² = σₙ^{αd}` (the rate of the
excess risk), not `δₙ = n^{−α/(2α+3)}`. The second case `α ≥ ϰ/2 + 1/2` is
`rbf_rate_case_two`. -/
theorem rbf_rate_case_one {α kap d n u σ lam δ γ J : ℝ} (hα : 0 < α) (hk : 0 < kap) (hd : 0 < d)
    (hcase : α ≤ kap / 2 + 1 / 2) (hn : 1 ≤ n) (hu : u = 1 / (2 * α + 3))
    (hσ : σ = n ^ (-2 * u / d)) (hlam : lam = n ^ (-(α + 1) * u)) (hδ : δ = n ^ (-α * u))
    (hγ : γ = δ ^ (3 / 2 : ℝ) / √lam + δ + δ ^ (kap / (kap + 1))) (hJ : J = γ * σ ^ (-d / 2)) :
    σ ^ (α * d) = δ ^ 2 ∧ lam ^ 2 * σ ^ (-d) = δ ^ 2 ∧
    J * (1 + J * (δ / lam) / (γ ^ 2 * √n)) ≤ 4 * (√n * δ ^ 2) ∧
    n ^ u * (√n * δ ^ 2) ≤ J * (1 + J * (δ / lam) / (δ ^ 2 * √n)) := by
  have hn0 : 0 < n := by linarith
  set L := Real.log n with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hn
  have hu0 : 0 < u := by rw [hu]; positivity
  have hE : ∀ e, n ^ e = Real.exp (L * e) := fun e => by rw [Real.rpow_def_of_pos hn0]
  have hpow : ∀ a r : ℝ, Real.exp a ^ r = Real.exp (a * r) := fun a r => by
    rw [← Real.exp_mul]
  have hsqrt : ∀ a : ℝ, √(Real.exp a) = Real.exp (a / 2) := fun a => by
    rw [Real.sqrt_eq_rpow, hpow]; ring_nf
  have hsq : ∀ a : ℝ, Real.exp a ^ 2 = Real.exp (2 * a) := fun a => by
    rw [← Real.exp_natCast_mul]; norm_num
  have hsn : √n = Real.exp (L / 2) := by rw [← hsqrt, hL, Real.exp_log hn0]
  have hnu : n ^ u = Real.exp (L * u) := hE u
  rw [hE] at hσ hlam hδ
  subst hσ hlam hδ
  -- the exponent identity `1/2 = (α + 3/2) u`
  have hhalf : (1 : ℝ) / 2 = (α + 3 / 2) * u := by rw [hu]; field_simp
  set g := (1 / 2 - α) * u
  have hγeq : γ = Real.exp (L * g) + Real.exp (L * (-α * u)) +
      Real.exp (L * (-α * u) * (kap / (kap + 1))) := by
    rw [hγ, hpow, hpow, hsqrt, ← Real.exp_sub]
    congr 2; simp only [g]; ring_nf
  have hlo : Real.exp (L * g) ≤ γ := by
    rw [hγeq]; linarith [Real.exp_pos (L * (-α * u)),
      Real.exp_pos (L * (-α * u) * (kap / (kap + 1)))]
  have hb2 : Real.exp (L * (-α * u)) ≤ Real.exp (L * g) := by
    rw [Real.exp_le_exp]; simp only [g]; nlinarith
  have hb3 : Real.exp (L * (-α * u) * (kap / (kap + 1))) ≤ Real.exp (L * g) := by
    rw [Real.exp_le_exp]
    have hk1 : 0 < kap + 1 := by linarith
    have : -α * (kap / (kap + 1)) ≤ 1 / 2 - α := by
      rw [show -α * (kap / (kap + 1)) = -α + α / (kap + 1) by field_simp; ring]
      have : α / (kap + 1) ≤ 1 / 2 := by rw [div_le_iff₀ hk1]; linarith
      linarith
    simp only [g]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hL0 hu0.le)]
  have hγ0 : 0 < γ := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hup : γ ≤ 3 * Real.exp (L * g) := by rw [hγeq]; linarith
  have hσd : Real.exp (L * (-2 * u / d)) ^ (-d / 2) = Real.exp (L * u) := by
    rw [hpow]; congr 1; field_simp
  rw [hσd] at hJ
  -- the rate scale `√n δ² = n^{(3/2 − α) u}`
  have hrate : √n * Real.exp (L * (-α * u)) ^ 2 = Real.exp (L * g + L * u) := by
    rw [hsn, hsq, ← Real.exp_add]; congr 1; simp only [g]; linear_combination L * hhalf
  have hdl : Real.exp (L * (-α * u)) / Real.exp (L * (-(α + 1) * u)) = Real.exp (L * u) := by
    rw [← Real.exp_sub]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow, hsq]; congr 1; field_simp
  · rw [hpow, hsq, hsq, ← Real.exp_add]; congr 1; field_simp; ring
  · -- corrected rate equation
    have h2 : J * (Real.exp (L * (-α * u)) / Real.exp (L * (-(α + 1) * u))) /
        (γ ^ 2 * √n) * J = √n * Real.exp (L * (-α * u)) ^ 2 := by
      rw [hdl, hJ, hrate, hsn]
      have e1 : γ * Real.exp (L * u) * Real.exp (L * u) / (γ ^ 2 * Real.exp (L / 2)) *
          (γ * Real.exp (L * u)) = Real.exp (L * u) ^ 3 / Real.exp (L / 2) := by
        field_simp
      rw [e1, ← Real.exp_natCast_mul, ← Real.exp_sub]
      congr 1; simp only [g]; push_cast; linear_combination (-L) * hhalf
    have h1 : J ≤ 3 * (√n * Real.exp (L * (-α * u)) ^ 2) := by
      rw [hJ, hrate, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
    have : J * (1 + J * (Real.exp (L * (-α * u)) / Real.exp (L * (-(α + 1) * u))) /
        (γ ^ 2 * √n)) = J + J * (Real.exp (L * (-α * u)) /
          Real.exp (L * (-(α + 1) * u))) / (γ ^ 2 * √n) * J := by ring
    rw [this, h2]
    linarith
  · -- the book's display fails by the factor `n^u`
    have hJlo : Real.exp (L * g) * Real.exp (L * u) ≤ J := by
      rw [hJ]; exact mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le
    have hJ0 : 0 ≤ J := le_trans (by positivity) hJlo
    have hden : 0 < Real.exp (L * (-α * u)) ^ 2 * √n := by positivity
    have key : n ^ u * (√n * Real.exp (L * (-α * u)) ^ 2) ≤
        J * (J * (Real.exp (L * (-α * u)) / Real.exp (L * (-(α + 1) * u))) /
          (Real.exp (L * (-α * u)) ^ 2 * √n)) := by
      rw [hdl, mul_div_assoc', le_div_iff₀ hden]
      have hJ2 : (Real.exp (L * g) * Real.exp (L * u)) ^ 2 ≤ J ^ 2 :=
        pow_le_pow_left₀ (by positivity) hJlo 2
      calc n ^ u * (√n * Real.exp (L * (-α * u)) ^ 2) *
            (Real.exp (L * (-α * u)) ^ 2 * √n)
          = Real.exp (L * u + (L / 2 + 2 * (L * (-α * u))) + (2 * (L * (-α * u)) + L / 2)) := by
            rw [hnu, hsn, hsq]; simp only [← Real.exp_add]
        _ = Real.exp (2 * (L * g) + 2 * (L * u) + L * u) := by
            congr 1; simp only [g]; linear_combination (2 * L) * hhalf
        _ = (Real.exp (L * g) * Real.exp (L * u)) ^ 2 * Real.exp (L * u) := by
            rw [mul_pow, hsq, hsq, ← Real.exp_add, ← Real.exp_add]
        _ ≤ J ^ 2 * Real.exp (L * u) :=
            mul_le_mul_of_nonneg_right hJ2 (Real.exp_pos _).le
        _ = J * (J * Real.exp (L * u)) := by ring
    nlinarith [key, hJ0]


/-- **Non-vacuity of `abs_iterIntegral_le`**: `g ≡ 1` satisfies both integrability hypotheses;
then `I^m g(x) = x^m/m!` and the bound reads `x^m/m! ≤ 1`. -/
theorem abs_iterIntegral_le_nonvacuous (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iterIntegral m (fun _ => (1 : ℝ)) x| ≤ √(∫ t in (0 : ℝ)..1, (fun _ => (1 : ℝ)) t ^ 2) :=
  abs_iterIntegral_le intervalIntegrable_const intervalIntegrable_const m hm x hx

/-- **Non-vacuity of `rbf_rate_case_one`**: `α = ϰ = d = 1` (so `α ≤ ϰ/2 + 1/2`) and `n = 2`. -/
theorem rbf_rate_case_one_nonvacuous :
    let u : ℝ := 1 / (2 * 1 + 3)
    let σ : ℝ := 2 ^ (-2 * u / 1)
    let lam : ℝ := 2 ^ (-(1 + 1) * u)
    let δ : ℝ := 2 ^ (-1 * u)
    let γ : ℝ := δ ^ (3 / 2 : ℝ) / √lam + δ + δ ^ ((1 : ℝ) / (1 + 1))
    let J : ℝ := γ * σ ^ (-1 / 2 : ℝ)
    σ ^ ((1 : ℝ) * 1) = δ ^ 2 ∧ lam ^ 2 * σ ^ (-1 : ℝ) = δ ^ 2 ∧
    J * (1 + J * (δ / lam) / (γ ^ 2 * √2)) ≤ 4 * (√2 * δ ^ 2) ∧
    (2 : ℝ) ^ u * (√2 * δ ^ 2) ≤ J * (1 + J * (δ / lam) / (δ ^ 2 * √2)) := by
  intro u σ lam δ γ J
  have h := rbf_rate_case_one (α := 1) (kap := 1) (d := 1) (n := 2) (u := u) (σ := σ)
    (lam := lam) (δ := δ) (γ := γ) (J := J) one_pos one_pos one_pos (by norm_num) (by norm_num)
    rfl rfl rfl rfl rfl rfl
  simpa only [neg_div] using h

end EmpiricalProcess.SupportVectorMachines
