/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BernoulliConcentrationMedian

/-!
# The median form of the Bernoulli concentration inequality with the constant `16`

The median form of Theorem 2.5 (p. 1176) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

with the paper's constant: for `S = sup_{t ∈ T} (aₜ + ∑ᵢ tᵢ εᵢ)` and
`σ = sup_{t ∈ T} ‖t‖₂`, `P(|S − Med(S)| ≥ u) ≤ 4 exp(−u²/(16 σ²))`.

## Route

The paper cites this inequality (to Talagrand and to Ledoux 2001, Cor. 4.10, whose proof uses
Talagrand's convex-distance inequality). Here it is proved from the convex property `(τ)` on
the discrete cube with Maurey's cost `|x − y|²/16` (B. Maurey (1991), Some deviation
inequalities, *Geom. Funct. Anal.* 1, 188–197: cost `|x − y|²/4` for coordinates in intervals
of length `1`), in minorant form: if `f : ℝⁿ → ℝ` is convex and
`h(ε) ≤ f(y) + |ε − y|²/16` for every sign vector `ε` and every `y ∈ ℝⁿ`, then
`E exp(h) · E exp(−f) ≤ 1` (`fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one_sixteen`). The
proof is the induction on the dimension used for the cost `|x − y|²/32` in
`EmpiricalProcess.Literature.BernoulliConcentration`, with a sharper one-dimensional step
(`exists_exp_sq_div_four_mul_add_le_four`).

For a level `k` and `u ≥ 0`, apply `(τ)` to the convex function
`f = λ max(S − k, 0)` with `λ = u/(8σ²)` and to `h = (u²/(16σ²)) 𝟙{S ≥ k + u}`: since `S` is
`σ`-Lipschitz, `λ max(S(y) − k, 0) + |x − y|²/16 ≥ u²/(16σ²)` whenever `S(x) ≥ k + u`
(`sq_div_le_mul_max_shiftedSupLin_add`). This gives
`P(S ≤ k) · P(S ≥ k + u) ≤ exp(−u²/(16σ²))`
(`fintypeAvg_ite_shiftedSup_le_mul_fintypeAvg_ite_ge_le`). With `k = m` and `k = m − u` for a
median `m`, each one-sided tail is at most `2 exp(−u²/(16σ²))`.

## Main declarations

* `exists_exp_sq_div_four_core_le`, `exists_exp_sq_div_four_mul_add_le_four`: the
  one-dimensional numerical inequalities.
* `fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one_sixteen`: the convex property `(τ)` on
  `{−1, 1}ⁿ` with cost `|x − y|²/16`.
* `fintypeAvg_ite_shiftedSup_le_mul_fintypeAvg_ite_ge_le`:
  `P(S ≤ k) · P(S ≥ k + u) ≤ exp(−u²/(16σ²))`.
* `fintypeAvg_ite_abs_shiftedSup_sub_median_le_sixteen`: **Theorem 2.5** of [BL14]
  (p. 1176), median form, `P(|S − m| ≥ u) ≤ 4 exp(−u²/(16σ²))` for every median `m`.
* `fintypeAvg_ite_abs_shiftedSup_sub_median_le_sixteen_single_sign`: non-vacuity for the
  non-constant `S = ε₀`.

## Deviations from [BL14]

* The index set of the process is `Fin n` and the index family `F` is finite and nonempty;
  the paper allows `T ⊆ ℓ²(I)` for countable `I` with `|S| < ∞` almost surely. The constant
  does not depend on `n` or `F`. The extension to an arbitrary family (finitely many
  coordinates) is in `EmpiricalProcess.Literature.BernoulliConcentrationInfinite`, and to a
  countable family on the coordinate set `ℕ` in `EmpiricalProcess.Literature.BednorzLatalaSeries`.
* A median is any `m` with `P(S ≥ m) ≥ 1/2` and `P(S ≤ m) ≥ 1/2`; the paper writes `Med(S)`.
* `σ > 0` is assumed (for `σ = 0`, `S` is constant and the bound is read as `0` for `u > 0`).
* The paper states `u > 0`; the bound is proved for `u ≥ 0`.
-/

namespace EmpiricalProcess.BednorzLatala

open Finset Real

/-! ### The one-dimensional inequality with the sharp cost -/

/-- The core numerical inequality for the cost `|x − y|²/16`: for `v ≥ 0` there is
`s ∈ [0, 1]` with `exp(s²/4 − s v) (1 + exp v) + exp(−v) ≤ 3` (`s = 2v` for `v ≤ 1/3`,
`s = 1` otherwise). -/
theorem exists_exp_sq_div_four_core_le {v : ℝ} (hv : 0 ≤ v) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ exp (s ^ 2 / 4 - s * v) * (1 + exp v) + exp (-v) ≤ 3 := by
  rcases le_or_gt v (1 / 3) with hv3 | hv3
  · refine ⟨2 * v, by linarith, by linarith, ?_⟩
    have he : (2 * v) ^ 2 / 4 - 2 * v * v = -v ^ 2 := by ring
    rw [he]
    have hp : exp (-v ^ 2) ≤ 1 / (1 + v ^ 2) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (v ^ 2)])
    have hq : exp v ≤ 1 / (1 - v) := by
      have h := add_one_le_exp (-v)
      rw [le_div_iff₀ (by linarith)]
      have : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos v]
    have hr : exp (-v) ≤ 1 / (1 + v) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp v])
    have hpoly : 1 / (1 + v ^ 2) * (1 + 1 / (1 - v)) + 1 / (1 + v) ≤ 3 := by
      have h1 : 0 < 1 - v := by linarith
      have h2 : 0 < 1 + v := by linarith
      have h3 : 0 < 1 + v ^ 2 := by positivity
      have he : 1 / (1 + v ^ 2) * (1 + 1 / (1 - v)) + 1 / (1 + v) =
          (3 - v ^ 3) / ((1 + v ^ 2) * (1 - v) * (1 + v)) := by
        field_simp
        ring
      rw [he, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (pow_nonneg hv 3) (by linarith : (0 : ℝ) ≤ 1 - 3 * v)]
    calc exp (-v ^ 2) * (1 + exp v) + exp (-v)
        ≤ 1 / (1 + v ^ 2) * (1 + 1 / (1 - v)) + 1 / (1 + v) := by
          gcongr
      _ ≤ 3 := hpoly
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    have hc8 : exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have h := add_one_le_exp (-(1 / 8 : ℝ))
      have : exp (1 / 8 : ℝ) * exp (-(1 / 8)) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (1 / 8 : ℝ)]
    have hc : exp (1 / 4 : ℝ) ≤ 64 / 49 := by
      have : exp (1 / 4 : ℝ) = exp (1 / 8) * exp (1 / 8) := by rw [← exp_add]; norm_num
      rw [this]
      nlinarith [exp_pos (1 / 8 : ℝ)]
    have hd : exp (-v) ≤ 18 / 25 := by
      have h := quadratic_le_exp_of_nonneg hv
      have : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
      have h3 : (25 / 18 : ℝ) ≤ 1 + v + v ^ 2 / 2 := by nlinarith
      nlinarith [exp_pos v, exp_pos (-v)]
    have he : exp ((1 : ℝ) ^ 2 / 4 - 1 * v) * (1 + exp v) + exp (-v) =
        exp (1 / 4) * exp (-v) + exp (1 / 4) + exp (-v) := by
      have hm : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
      rw [show (1 : ℝ) ^ 2 / 4 - 1 * v = 1 / 4 + -v by ring, exp_add]
      linear_combination exp (1 / 4 : ℝ) * hm
    rw [he]
    have hprod : exp (1 / 4) * exp (-v) ≤ 64 / 49 * (18 / 25) :=
      mul_le_mul hc hd (exp_pos _).le (by norm_num)
    nlinarith [exp_pos (-v), exp_pos (1 / 4 : ℝ)]

/-- The one-dimensional numerical inequality of the induction step for the cost
`|x − y|²/16`: for all real `α₀, α₁` there are `θ, θ' ∈ [0, 1]` with
`(exp((1 − θ)²/4 − θ α₀ − (1 − θ) α₁) + exp(θ'²/4 − θ' α₀ − (1 − θ') α₁)) (exp α₀ + exp α₁)
≤ 4`. -/
theorem exists_exp_sq_div_four_mul_add_le_four (α₀ α₁ : ℝ) :
    ∃ θ θ' : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ θ' ∧ θ' ≤ 1 ∧
      (exp ((1 - θ) ^ 2 / 4 - θ * α₀ - (1 - θ) * α₁) +
        exp (θ' ^ 2 / 4 - θ' * α₀ - (1 - θ') * α₁)) * (exp α₀ + exp α₁) ≤ 4 := by
  rcases le_total α₁ α₀ with h | h
  · obtain ⟨s, hs0, hs1, hs⟩ := exists_exp_sq_div_four_core_le (sub_nonneg.2 h)
    refine ⟨1, s, zero_le_one, le_rfl, hs0, hs1, ?_⟩
    have e1 : exp ((1 - 1) ^ 2 / 4 - 1 * α₀ - (1 - 1) * α₁) * (exp α₀ + exp α₁) =
        1 + exp (-(α₀ - α₁)) := by
      rw [mul_add, ← exp_add, ← exp_add]; norm_num; rw [neg_add_eq_sub, sub_eq_add_neg]
    have e2 : exp (s ^ 2 / 4 - s * α₀ - (1 - s) * α₁) * (exp α₀ + exp α₁) =
        exp (s ^ 2 / 4 - s * (α₀ - α₁)) * (1 + exp (α₀ - α₁)) := by
      rw [mul_add, mul_add, ← exp_add, ← exp_add, mul_one, ← exp_add]
      rw [add_comm (exp _) (exp _)]
      congr 1 <;> congr 1 <;> ring
    rw [add_mul, e1, e2]
    linarith
  · obtain ⟨s, hs0, hs1, hs⟩ := exists_exp_sq_div_four_core_le (sub_nonneg.2 h)
    refine ⟨1 - s, 0, by linarith, by linarith, le_rfl, zero_le_one, ?_⟩
    have e1 : exp (0 ^ 2 / 4 - 0 * α₀ - (1 - 0) * α₁) * (exp α₀ + exp α₁) =
        1 + exp (-(α₁ - α₀)) := by
      rw [mul_add, ← exp_add, ← exp_add]; norm_num
      rw [add_comm, neg_add_eq_sub, sub_eq_add_neg]
    have e2 : exp ((1 - (1 - s)) ^ 2 / 4 - (1 - s) * α₀ - (1 - (1 - s)) * α₁) *
        (exp α₀ + exp α₁) = exp (s ^ 2 / 4 - s * (α₁ - α₀)) * (1 + exp (α₁ - α₀)) := by
      rw [mul_add, mul_add, ← exp_add, ← exp_add, mul_one, ← exp_add]
      congr 1 <;> congr 1 <;> ring
    rw [add_mul, e1, e2]
    linarith

/-! ### The convex property `(τ)` on the discrete cube with the cost `|x − y|²/16` -/

/-- **The convex property `(τ)` on the discrete cube with Maurey's cost** (B. Maurey (1991),
Some deviation inequalities, *Geom. Funct. Anal.* 1, 188–197: cost `|x − y|²/4` for
coordinates in intervals of length `1`, i.e. `|x − y|²/16` on `{−1, 1}ⁿ`), in minorant form,
for the uniform law of `ε ∈ {−1, 1}ⁿ`: if `f : ℝⁿ → ℝ` is convex and
`h(ε) ≤ f(y) + |ε − y|²/16` for every sign vector `ε` and every `y ∈ ℝⁿ`, then
`E exp(h(ε)) · E exp(−f(ε)) ≤ 1`. Same induction as for the cost `|x − y|²/32`
(`fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one`), with the sharper one-dimensional step
`exists_exp_sq_div_four_mul_add_le_four`. -/
theorem fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one_sixteen :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), ConvexOn ℝ Set.univ f → ∀ h : (Fin n → Bool) → ℝ,
      (∀ e y, h e ≤ f y + (∑ i, (signVec e i - y i) ^ 2) / 16) →
      fintypeAvg (fun e ↦ exp (h e)) * fintypeAvg (fun e ↦ exp (-f (signVec e))) ≤ 1
  | 0, f, _, h, hh => by
    have e₀ : Fin 0 → Bool := Fin.elim0
    rw [fintypeAvg_of_subsingleton _ e₀, fintypeAvg_of_subsingleton _ e₀, ← exp_add]
    have := hh e₀ (signVec e₀)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div, add_zero] at this
    exact exp_le_one_iff.2 (by linarith)
  | n + 1, f, hf, h, hh => by
    set f₀ : (Fin n → ℝ) → ℝ := fun z ↦ f (Fin.cons (-1) z) with hf₀
    set f₁ : (Fin n → ℝ) → ℝ := fun z ↦ f (Fin.cons 1 z) with hf₁
    set g₀ : (Fin n → Bool) → (Fin n → ℝ) → ℝ :=
      fun x z ↦ f₀ z + (∑ i, (signVec x i - z i) ^ 2) / 16 with hg₀
    set g₁ : (Fin n → Bool) → (Fin n → ℝ) → ℝ :=
      fun x z ↦ f₁ z + (∑ i, (signVec x i - z i) ^ 2) / 16 with hg₁
    -- the convex combination of the two sections
    have key : ∀ (b : Bool) (x : Fin n → Bool) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ z₀ z₁,
        h (Fin.cons b x) ≤
          θ * g₀ x z₀ + (1 - θ) * g₁ x z₁ + (boolSign b - (1 - 2 * θ)) ^ 2 / 16 := by
      intro b x θ h0 h1 z₀ z₁
      set y : Fin (n + 1) → ℝ := θ • (Fin.cons (-1) z₀ : Fin (n + 1) → ℝ) +
        (1 - θ) • (Fin.cons 1 z₁ : Fin (n + 1) → ℝ) with hy
      have hyy := hh (Fin.cons b x) y
      have hc := hf.2 (Set.mem_univ (Fin.cons (-1) z₀ : Fin (n + 1) → ℝ))
        (Set.mem_univ (Fin.cons 1 z₁ : Fin (n + 1) → ℝ)) h0 (sub_nonneg.2 h1) (by ring)
      rw [← hy] at hc
      simp only [smul_eq_mul] at hc
      have e0 : y 0 = 1 - 2 * θ := by
        simp only [hy, Pi.add_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul]; ring
      have es : ∀ i : Fin n, y i.succ = θ * z₀ i + (1 - θ) * z₁ i := fun i ↦ by
        simp [hy]
      rw [Fin.sum_univ_succ, signVec_cons, Fin.cons_zero, e0] at hyy
      simp only [Fin.cons_succ, es] at hyy
      have hsq : ∀ i, (signVec x i - (θ * z₀ i + (1 - θ) * z₁ i)) ^ 2 ≤
          θ * (signVec x i - z₀ i) ^ 2 + (1 - θ) * (signVec x i - z₁ i) ^ 2 := fun i ↦ by
        nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (z₀ i - z₁ i))]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ hsq i
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
      simp only [hg₀, hg₁, hf₀, hf₁]
      nlinarith
    -- the infimum convolutions of the sections exist
    have hbdd₀ : ∀ x, BddBelow (Set.range (g₀ x)) := by
      intro x
      refine ⟨2 * (h (Fin.cons true x) - (boolSign true - (1 - 2 * (1 / 2))) ^ 2 / 16) -
        g₁ x 0, ?_⟩
      rintro _ ⟨z, rfl⟩
      have := key true x (1 / 2) (by norm_num) (by norm_num) z 0
      linarith
    have hbdd₁ : ∀ x, BddBelow (Set.range (g₁ x)) := by
      intro x
      refine ⟨2 * (h (Fin.cons true x) - (boolSign true - (1 - 2 * (1 / 2))) ^ 2 / 16) -
        g₀ x 0, ?_⟩
      rintro _ ⟨z, rfl⟩
      have := key true x (1 / 2) (by norm_num) (by norm_num) 0 z
      linarith
    set H₀ : (Fin n → Bool) → ℝ := fun x ↦ ⨅ z, g₀ x z with hH₀
    set H₁ : (Fin n → Bool) → ℝ := fun x ↦ ⨅ z, g₁ x z with hH₁
    have hH₀le : ∀ x z, H₀ x ≤ f₀ z + (∑ i, (signVec x i - z i) ^ 2) / 16 :=
      fun x z ↦ ciInf_le (hbdd₀ x) z
    have hH₁le : ∀ x z, H₁ x ≤ f₁ z + (∑ i, (signVec x i - z i) ^ 2) / 16 :=
      fun x z ↦ ciInf_le (hbdd₁ x) z
    have key2 : ∀ (b : Bool) (x : Fin n → Bool) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
        h (Fin.cons b x) ≤ θ * H₀ x + (1 - θ) * H₁ x + (boolSign b - (1 - 2 * θ)) ^ 2 / 16 := by
      intro b x θ h0 h1
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨z₀, hz₀⟩ := exists_lt_of_ciInf_lt (f := g₀ x) (lt_add_of_pos_right (H₀ x) hε)
      obtain ⟨z₁, hz₁⟩ := exists_lt_of_ciInf_lt (f := g₁ x) (lt_add_of_pos_right (H₁ x) hε)
      have := key b x θ h0 h1 z₀ z₁
      have i0 : θ * g₀ x z₀ ≤ θ * (H₀ x + ε) := mul_le_mul_of_nonneg_left hz₀.le h0
      have i1 : (1 - θ) * g₁ x z₁ ≤ (1 - θ) * (H₁ x + ε) :=
        mul_le_mul_of_nonneg_left hz₁.le (sub_nonneg.2 h1)
      nlinarith
    -- the induction hypotheses
    have ih₀ := fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one_sixteen n f₀
      (convexOn_comp_fin_cons hf (-1)) H₀ hH₀le
    have ih₁ := fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one_sixteen n f₁
      (convexOn_comp_fin_cons hf 1) H₁ hH₁le
    set A₀ := fintypeAvg (fun e ↦ exp (H₀ e)) with hA₀
    set A₁ := fintypeAvg (fun e ↦ exp (H₁ e)) with hA₁
    set a₀ := fintypeAvg (fun e ↦ exp (-f₀ (signVec e))) with ha₀
    set a₁ := fintypeAvg (fun e ↦ exp (-f₁ (signVec e))) with ha₁
    have hA₀p : 0 < A₀ := fintypeAvg_pos fun _ ↦ exp_pos _
    have hA₁p : 0 < A₁ := fintypeAvg_pos fun _ ↦ exp_pos _
    have ha₀p : 0 < a₀ := fintypeAvg_pos fun _ ↦ exp_pos _
    have ha₁p : 0 < a₁ := fintypeAvg_pos fun _ ↦ exp_pos _
    have hlog₀ : Real.log A₀ ≤ -Real.log a₀ := by
      have := Real.log_le_log (by positivity) ih₀
      rw [Real.log_one, Real.log_mul hA₀p.ne' ha₀p.ne'] at this
      linarith
    have hlog₁ : Real.log A₁ ≤ -Real.log a₁ := by
      have := Real.log_le_log (by positivity) ih₁
      rw [Real.log_one, Real.log_mul hA₁p.ne' ha₁p.ne'] at this
      linarith
    -- the two halves of `E exp h`
    have hT : ∀ (b : Bool) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
        fintypeAvg (fun x ↦ exp (h (Fin.cons b x))) ≤
          exp ((boolSign b - (1 - 2 * θ)) ^ 2 / 16 - θ * Real.log a₀ -
            (1 - θ) * Real.log a₁) := by
      intro b θ h0 h1
      set K := (boolSign b - (1 - 2 * θ)) ^ 2 / 16 with hK
      calc fintypeAvg (fun x ↦ exp (h (Fin.cons b x)))
          ≤ fintypeAvg (fun x ↦ exp K * exp (θ * H₀ x + (1 - θ) * H₁ x)) :=
            fintypeAvg_mono fun x ↦ by
              rw [← exp_add]; exact exp_le_exp.2 (by linarith [key2 b x θ h0 h1])
        _ = exp K * fintypeAvg (fun x ↦ exp (θ * H₀ x + (1 - θ) * H₁ x)) :=
            fintypeAvg_mul_left _ _
        _ ≤ exp K * exp (θ * Real.log A₀ + (1 - θ) * Real.log A₁) :=
            mul_le_mul_of_nonneg_left (fintypeAvg_exp_affine_le H₀ H₁ h0 h1) (exp_pos _).le
        _ ≤ exp K * exp (θ * -Real.log a₀ + (1 - θ) * -Real.log a₁) := by
            gcongr
        _ = _ := by rw [← exp_add]; congr 1; ring
    obtain ⟨θ, θ', h0, h1, h0', h1', hnum⟩ :=
      exists_exp_sq_div_four_mul_add_le_four (Real.log a₀) (Real.log a₁)
    have hTf := hT false θ h0 h1
    have hTt := hT true θ' h0' h1'
    rw [boolSign_false, show (-1 - (1 - 2 * θ)) ^ 2 / 16 = (1 - θ) ^ 2 / 4 by ring] at hTf
    rw [boolSign_true, show (1 - (1 - 2 * θ')) ^ 2 / 16 = θ' ^ 2 / 4 by ring] at hTt
    rw [exp_log ha₀p, exp_log ha₁p] at hnum
    have hsplit : fintypeAvg (fun e ↦ exp (-f (signVec e))) = (a₁ + a₀) / 2 := by
      rw [fintypeAvg_fin_cons]
      simp only [signVec_cons, boolSign_true, boolSign_false, ha₀, ha₁, hf₀, hf₁]
    rw [fintypeAvg_fin_cons (fun e ↦ exp (h e)), hsplit]
    have hpos : 0 ≤ a₁ + a₀ := by positivity
    calc (fintypeAvg (fun x ↦ exp (h (Fin.cons true x))) +
          fintypeAvg (fun x ↦ exp (h (Fin.cons false x)))) / 2 * ((a₁ + a₀) / 2)
        ≤ (exp (θ' ^ 2 / 4 - θ' * Real.log a₀ - (1 - θ') * Real.log a₁) +
          exp ((1 - θ) ^ 2 / 4 - θ * Real.log a₀ - (1 - θ) * Real.log a₁)) / 2 *
            ((a₁ + a₀) / 2) := by gcongr
      _ ≤ 1 := by nlinarith

/-! ### Theorem 2.5, median form, with the paper's constant -/

section Median

variable {n : ℕ} {τ : Type*}

/-- The Lipschitz step: if `S(x) ≥ k + u` (`u ≥ 0`) and `‖y_t‖₂ ≤ σ` on `F` (`σ > 0`), then
with `λ = u/(8σ²)`, `u²/(16σ²) ≤ λ max(S(z) − k, 0) + |x − z|²/16` for every `z ∈ ℝⁿ`. -/
theorem sq_div_le_mul_max_shiftedSupLin_add (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) {σ u k : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) (x z : Fin n → ℝ)
    (hx : k + u ≤ shiftedSupLin F hF a y x) :
    u ^ 2 / (16 * σ ^ 2) ≤
      u / (8 * σ ^ 2) * max (shiftedSupLin F hF a y z - k) 0 +
        (∑ i, (x i - z i) ^ 2) / 16 := by
  obtain ⟨t, ht, hxt⟩ := exists_mem_eq_sup' hF (fun t ↦ a t + ∑ i, y t i * x i)
  have hz := Finset.le_sup' (fun t ↦ a t + ∑ i, y t i * z i) ht
  set D := ∑ i, (x i - z i) ^ 2 with hD
  set p := ∑ i, y t i * (x i - z i) with hp
  have hpx : p = ∑ i, y t i * x i - ∑ i, y t i * z i := by
    rw [hp, ← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  have hS : shiftedSupLin F hF a y x - shiftedSupLin F hF a y z ≤ p := by
    simp only [shiftedSupLin]
    rw [hxt]
    linarith
  have hD0 : 0 ≤ D := sum_nonneg fun i _ ↦ sq_nonneg _
  have hcs : p ^ 2 ≤ σ ^ 2 * D :=
    (sum_mul_sq_le_sq_mul_sq univ (y t) (fun i ↦ x i - z i)).trans
      (mul_le_mul_of_nonneg_right (hy t ht) hD0)
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hlam : 0 ≤ u / (8 * σ ^ 2) := by positivity
  have hmax0 : 0 ≤ max (shiftedSupLin F hF a y z - k) 0 := le_max_right _ _
  rcases le_total u p with hup | hup
  · -- a large displacement: the cost term alone suffices
    have h1 : u ^ 2 ≤ σ ^ 2 * D := le_trans (by nlinarith) hcs
    have h2 : u ^ 2 / (16 * σ ^ 2) ≤ D / 16 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_nonneg hlam hmax0]
  · -- a small displacement: `S(z) − k ≥ u − p ≥ 0`
    have hmax : u - p ≤ max (shiftedSupLin F hF a y z - k) 0 :=
      le_trans (by linarith) (le_max_left _ _)
    have h1 : u / (8 * σ ^ 2) * (u - p) ≤
        u / (8 * σ ^ 2) * max (shiftedSupLin F hF a y z - k) 0 :=
      mul_le_mul_of_nonneg_left hmax hlam
    have h2 : p ^ 2 / (16 * σ ^ 2) ≤ D / 16 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h3 : u ^ 2 / (16 * σ ^ 2) ≤ u / (8 * σ ^ 2) * (u - p) + p ^ 2 / (16 * σ ^ 2) := by
      have : u / (8 * σ ^ 2) * (u - p) + p ^ 2 / (16 * σ ^ 2) - u ^ 2 / (16 * σ ^ 2) =
          (u - p) ^ 2 / (16 * σ ^ 2) := by
        field_simp
        ring
      have h4 : 0 ≤ (u - p) ^ 2 / (16 * σ ^ 2) := by positivity
      linarith
    linarith

/-- The two-level concentration inequality behind the median form: for
`S = max_{t ∈ F} (aₜ + ∑ᵢ yₜᵢ εᵢ)` with `‖y_t‖₂ ≤ σ` on `F` (`σ > 0`), every level `k` and
every `u ≥ 0`, `P(S ≤ k) · P(S ≥ k + u) ≤ exp(−u²/(16 σ²))`. Proof: the convex property `(τ)`
with cost `|x − y|²/16` applied to `f = λ max(S − k, 0)` (`λ = u/(8σ²)`) and the minorant
`h = (u²/(16σ²)) 𝟙{S ≥ k + u}`. -/
theorem fintypeAvg_ite_shiftedSup_le_mul_fintypeAvg_ite_ge_le (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ u : ℝ} (k : ℝ) (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) :
    fintypeAvg (fun e ↦ if bernoulliShiftedSup F hF a y e ≤ k then (1 : ℝ) else 0) *
      fintypeAvg (fun e ↦ if k + u ≤ bernoulliShiftedSup F hF a y e then (1 : ℝ) else 0) ≤
        exp (-u ^ 2 / (16 * σ ^ 2)) := by
  classical
  set S := shiftedSupLin F hF a y with hSdef
  set c := u ^ 2 / (16 * σ ^ 2) with hc
  set f : (Fin n → ℝ) → ℝ := fun z ↦ u / (8 * σ ^ 2) * max (S z - k) 0 with hf
  have hfconv : ConvexOn ℝ Set.univ f := by
    have h1 : ConvexOn ℝ Set.univ fun z ↦ max (S z - k) 0 :=
      ((convexOn_shiftedSupLin F hF a y).sub (concaveOn_const k convex_univ)).sup
        (convexOn_const 0 convex_univ)
    exact h1.smul (by positivity : (0 : ℝ) ≤ u / (8 * σ ^ 2))
  set h : (Fin n → Bool) → ℝ := fun e ↦ if k + u ≤ S (signVec e) then c else 0 with hh
  have hhf : ∀ e z, h e ≤ f z + (∑ i, (signVec e i - z i) ^ 2) / 16 := by
    intro e z
    simp only [hh]
    split_ifs with hev
    · exact sq_div_le_mul_max_shiftedSupLin_add F hF a y hσ hu hy _ z hev
    · have : 0 ≤ f z := mul_nonneg (by positivity) (le_max_right _ _)
      have : 0 ≤ (∑ i, (signVec e i - z i) ^ 2) / 16 :=
        div_nonneg (sum_nonneg fun i _ ↦ sq_nonneg _) (by norm_num)
      linarith
  have htau := fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one_sixteen n f hfconv h hhf
  set P₁ := fintypeAvg (fun e ↦ if bernoulliShiftedSup F hF a y e ≤ k then (1 : ℝ) else 0)
  set P₂ := fintypeAvg (fun e ↦ if k + u ≤ bernoulliShiftedSup F hF a y e then (1 : ℝ) else 0)
  have hP₁ : P₁ ≤ fintypeAvg (fun e ↦ exp (-f (signVec e))) := by
    refine fintypeAvg_mono fun e ↦ ?_
    split_ifs with hle
    · have : f (signVec e) = 0 := by
        simp only [hf]
        rw [max_eq_right (by rw [bernoulliShiftedSup_eq_shiftedSupLin] at hle; linarith),
          mul_zero]
      rw [this, neg_zero, exp_zero]
    · exact (exp_pos _).le
  have hP₂ : exp c * P₂ ≤ fintypeAvg (fun e ↦ exp (h e)) := by
    rw [← fintypeAvg_mul_left]
    refine fintypeAvg_mono fun e ↦ ?_
    simp only [hh]
    rw [show S (signVec e) = bernoulliShiftedSup F hF a y e from rfl]
    split_ifs with hev
    · simp
    · simp
  have hP₁0 : 0 ≤ P₁ :=
    mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
  have hP₂0 : 0 ≤ P₂ :=
    mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
  have hE0 : 0 ≤ fintypeAvg (fun e ↦ exp (-f (signVec e))) := hP₁0.trans hP₁
  have key : exp c * (P₁ * P₂) ≤ 1 := by
    calc exp c * (P₁ * P₂) = (exp c * P₂) * P₁ := by ring
      _ ≤ fintypeAvg (fun e ↦ exp (h e)) * fintypeAvg (fun e ↦ exp (-f (signVec e))) :=
          mul_le_mul hP₂ hP₁ hP₁0 ((mul_nonneg (exp_pos c).le hP₂0).trans hP₂)
      _ ≤ 1 := htau
  have hrw : -u ^ 2 / (16 * σ ^ 2) = -c := by rw [hc, neg_div]
  calc P₁ * P₂ = exp (-c) * (exp c * (P₁ * P₂)) := by
        rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    _ ≤ exp (-c) * 1 := mul_le_mul_of_nonneg_left key (exp_pos _).le
    _ = exp (-u ^ 2 / (16 * σ ^ 2)) := by rw [hrw, mul_one]

/-- **Theorem 2.5** of [BL14] (p. 1176), median form, with the paper's constant: for
`S = max_{t ∈ F} (aₜ + ∑ᵢ yₜᵢ εᵢ)` over a finite nonempty `F` with `‖y_t‖₂ ≤ σ` (`σ > 0`), and
every median `m` of `S` (`P(S ≥ m) ≥ 1/2`, `P(S ≤ m) ≥ 1/2`),
`P(|S − m| ≥ u) ≤ 4 exp(−u²/(16 σ²))` for `u ≥ 0`. -/
theorem fintypeAvg_ite_abs_shiftedSup_sub_median_le_sixteen (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ u m : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (hmed₁ : 1 / 2 ≤ fintypeAvg (fun e ↦ if m ≤ bernoulliShiftedSup F hF a y e
      then (1 : ℝ) else 0))
    (hmed₂ : 1 / 2 ≤ fintypeAvg (fun e ↦ if bernoulliShiftedSup F hF a y e ≤ m
      then (1 : ℝ) else 0)) :
    fintypeAvg (fun e ↦ if u ≤ |bernoulliShiftedSup F hF a y e - m| then (1 : ℝ) else 0) ≤
      4 * exp (-u ^ 2 / (16 * σ ^ 2)) := by
  set S := bernoulliShiftedSup F hF a y with hS
  set E := exp (-u ^ 2 / (16 * σ ^ 2)) with hE
  have hnn : ∀ p : (Fin n → Bool) → Prop, ∀ _ : DecidablePred p,
      0 ≤ fintypeAvg (fun e ↦ if p e then (1 : ℝ) else 0) := fun p _ ↦
    mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
  -- the upper side, from the level `k = m`
  have hU := fintypeAvg_ite_shiftedSup_le_mul_fintypeAvg_ite_ge_le F hF a y m hσ hu hy
  have hU' : fintypeAvg (fun e ↦ if m + u ≤ S e then (1 : ℝ) else 0) ≤ 2 * E := by
    have h0 := hnn (fun e ↦ m + u ≤ S e) inferInstance
    nlinarith
  -- the lower side, from the level `k = m − u`
  have hL := fintypeAvg_ite_shiftedSup_le_mul_fintypeAvg_ite_ge_le F hF a y (m - u) hσ hu hy
  rw [sub_add_cancel] at hL
  have hL' : fintypeAvg (fun e ↦ if S e ≤ m - u then (1 : ℝ) else 0) ≤ 2 * E := by
    have h0 := hnn (fun e ↦ S e ≤ m - u) inferInstance
    nlinarith
  have hsplit : fintypeAvg (fun e ↦ if u ≤ |S e - m| then (1 : ℝ) else 0) ≤
      fintypeAvg (fun e ↦ (if m + u ≤ S e then (1 : ℝ) else 0) +
        if S e ≤ m - u then (1 : ℝ) else 0) := by
    refine fintypeAvg_mono fun e ↦ ?_
    have hB : (0 : ℝ) ≤ if m + u ≤ S e then 1 else 0 := by split_ifs <;> norm_num
    have hC : (0 : ℝ) ≤ if S e ≤ m - u then 1 else 0 := by split_ifs <;> norm_num
    by_cases h1 : m + u ≤ S e
    · simp only [h1, ↓reduceIte] at hB ⊢
      split_ifs <;> linarith
    · by_cases h2 : S e ≤ m - u
      · simp only [h2, ↓reduceIte] at hC ⊢
        split_ifs <;> linarith
      · have h3 : ¬ u ≤ |S e - m| := by
          rw [le_abs']
          rintro (h | h) <;> [exact h2 (by linarith); exact h1 (by linarith)]
        simp only [h1, h2, h3, ↓reduceIte]
        norm_num
  rw [fintypeAvg_add] at hsplit
  linarith

/-- Non-vacuity of `fintypeAvg_ite_abs_shiftedSup_sub_median_le_sixteen` for a non-constant
supremum: with `n = 1`, `F = {0}`, `a = 0` and `y₀ = (1)`, `S = ε₀` is a single random sign,
`m = 0` is a median (both half-probabilities equal `1/2`), `σ = 1` bounds `‖y₀‖₂`, and at
`u = 1` the event `|S − m| ≥ 1` has probability `1 ≤ 4 exp(−1/16)`. -/
theorem fintypeAvg_ite_abs_shiftedSup_sub_median_le_sixteen_single_sign :
    fintypeAvg (fun e : Fin 1 → Bool ↦ if (1 : ℝ) ≤ |bernoulliShiftedSup ({0} : Finset ℕ)
        (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e - 0| then (1 : ℝ) else 0) = 1 ∧
    fintypeAvg (fun e : Fin 1 → Bool ↦ if (1 : ℝ) ≤ |bernoulliShiftedSup ({0} : Finset ℕ)
        (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ 1) e - 0| then (1 : ℝ) else 0) ≤
      4 * exp (-(1 : ℝ) ^ 2 / (16 * 1 ^ 2)) := by
  obtain ⟨h1, h2, h3, -⟩ := fintypeAvg_ite_abs_shiftedSup_sub_median_le_single_sign
  exact ⟨h3, fintypeAvg_ite_abs_shiftedSup_sub_median_le_sixteen _ _ _ _ one_pos zero_le_one
    (fun _ _ ↦ by simp) h1.ge h2.ge⟩

end Median

end EmpiricalProcess.BednorzLatala
