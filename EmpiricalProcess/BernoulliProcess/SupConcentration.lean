/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.Minoration

/-!
# Concentration of suprema of Bernoulli processes

A proof of the concentration inequality for suprema of Bernoulli processes, Theorem 2.5 of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203, p. 1176,

in the sub-Gaussian Laplace-transform form `BernoulliConcentration` of
`EmpiricalProcess.BernoulliProcess.Minoration`, with the explicit constant `L₁ = 8`.

The route is the convex infimum-convolution inequality (property `(τ)` for convex functions;
B. Maurey (1991), Some deviation inequalities, *Geom. Funct. Anal.* 1, 188–197, proves it for
product measures whose coordinates lie in intervals of length `1`, with cost `|x − y|²/4`; on
`{−1, 1}ⁿ` this is the cost `|x − y|²/16`, which would give `L₁ = 4`), in the following weaker
form on the discrete cube, with cost `|x − y|²/32` and hence `L₁ = 8`: for a
convex `f : ℝⁿ → ℝ` and the uniform law of `ε ∈ {−1, 1}ⁿ`,
`E exp(Q f(ε)) · E exp(−f(ε)) ≤ 1`, where `Q f(x) = inf_y (f(y) + |x − y|²/32)`. It is proved
here by induction on the dimension (convexity of `f` and of the squared distance, Hölder's
inequality, and a one-dimensional numerical inequality). Applied to `λ S` and `−λ S`, with
`S(x) = max_t (aₜ + ⟨y_t, x⟩)` convex and `σ`-Lipschitz, it gives
`E exp(λ S) · E exp(−λ S) ≤ exp(8 λ² σ²)`, and hence by Jensen's inequality
`E exp(λ (S − E S)) ≤ exp(8 λ² σ²)` for every real `λ`.

## Main declarations

* `signVec`: the point `(εᵢ)ᵢ ∈ {−1, 1}ⁿ ⊆ ℝⁿ` of a sign vector.
* `fintypeAvg_exp_affine_le`: Hölder's inequality for uniform averages, in exponential form.
* `exists_exp_mul_add_le_four`: the one-dimensional numerical inequality.
* `fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one`: the convex property `(τ)` on the discrete cube,
  in minorant form (no infimum needs to exist): if `h(ε) ≤ f(y) + |ε − y|²/32` for every sign
  vector `ε` and every `y ∈ ℝⁿ`, then `E exp(h) · E exp(−f) ≤ 1`.
* `shiftedSupLin`, `convexOn_shiftedSupLin`, `mul_shiftedSupLin_le`: the supremum
  `S(x) = max_t (aₜ + ⟨y_t, x⟩)` on `ℝⁿ`, convex and `σ`-Lipschitz.
* `fintypeAvg_exp_mul_fintypeAvg_exp_neg_shiftedSup_le`:
  `E exp(μ S) · E exp(−μ S) ≤ exp(8 μ² σ²)`.
* `bernoulliConcentration`: **Theorem 2.5** of [BL14] (p. 1176), as
  `BernoulliConcentration 8` (`fintypeAvg_exp_mul_shiftedSup_sub_le` for an index family in any
  universe).
* `fintypeAvg_ite_shiftedSup_sub_ge_le`, `fintypeAvg_ite_shiftedSup_sub_le_le`: the centered
  tails `P(S − E S ≥ u) ≤ exp(−u²/(32 σ²))` and `P(S − E S ≤ −u) ≤ exp(−u²/(32 σ²))`.
* `fintypeAvg_sup'_shiftedSup_le_sqrt_log` (and `_of_indep`): **Proposition 2.6** (p. 1176)
  without hypotheses, with `L₂ = 2 √8`.
* `finSupMean_biUnion_add_le_of_sudakov`, `bernoulliMinorationBound_of_sudakov`:
  **Proposition 2.8** (p. 1176), `exists_cover_bernoulliB_add_le_of_sudakov`:
  **Corollary 2.9** (p. 1177), and `exists_bernoulliB_restrictCoords_sdiff_le_of_sudakov`:
  **Proposition 2.10** (pp. 1177–1178), each from the minoration hypothesis
  `BernoulliSudakovMinoration` (Theorem 2.7) alone.

## Deviations from [BL14]

* [BL14] Theorem 2.5 states the median tail bound `P(|S − Med S| ≥ u) ≤ 4 exp(−u²/(16 σ²))`
  (citing Talagrand and Ledoux) and the mean-centered tail
  `P(|S − E S| ≥ u) ≤ 2 exp(−u²/(L₁ σ²))`. Here the mean-centered sub-Gaussian Laplace
  transform is proved, with Laplace-transform constant `8` (the library's `L₁`, which differs
  from the paper's `L₁`), and the two one-sided tails `exp(−u²/(32 σ²))`, which together give
  the mean-centered form with the paper's `L₁ = 32`. The median form (with `64 σ²` in place of
  `16 σ²`) and
  the bound `|E S − Med S| ≤ L σ` are derived from these tails in
  `EmpiricalProcess.BernoulliProcess.SupConcentrationMedian`; the median form with the
  paper's `16 σ²` is proved in `EmpiricalProcess.BernoulliProcess.SupConcentrationMedianSixteen`,
  and the Laplace-transform constant `4` in
  `EmpiricalProcess.BernoulliProcess.SupConcentrationLaplaceFour`.
* The index set is `Fin n` and the index family `F` is finite (an arbitrary type `τ`); the
  constant does not depend on `n` or on `F`.
* Theorem 2.7 (the Sudakov-type minoration) is proved, with `L₃ = 20000`, as
  `bernoulliSudakovMinoration` in `EmpiricalProcess.BernoulliProcess.SudakovMinoration`, which also
  states Propositions 2.8, 2.10 and Corollary 2.9 without hypotheses.
-/

namespace EmpiricalProcess.BernoulliProcess

open Finset Real

/-! ### Preliminaries -/

/-- The point `(εᵢ)ᵢ ∈ {−1, 1}ⁿ ⊆ ℝⁿ` of a sign vector `e`, with `εᵢ = boolSign (e i)`. -/
def signVec {n : ℕ} (e : Fin n → Bool) : Fin n → ℝ := fun i ↦ boolSign (e i)

theorem signVec_cons {n : ℕ} (b : Bool) (e : Fin n → Bool) :
    signVec (Fin.cons b e : Fin (n + 1) → Bool) = Fin.cons (boolSign b) (signVec e) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [signVec]

theorem fintypeAvg_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} (hf : ∀ ω, 0 < f ω) :
    0 < fintypeAvg f := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.2 hc) (sum_pos (fun ω _ ↦ hf ω) univ_nonempty)

theorem fintypeAvg_of_subsingleton {Ω : Type*} [Fintype Ω] [Subsingleton Ω] (f : Ω → ℝ)
    (ω : Ω) : fintypeAvg f = f ω := by
  have : Unique Ω := uniqueOfSubsingleton ω
  have hc : Fintype.card Ω = 1 := Fintype.card_unique
  simp only [fintypeAvg, hc, Nat.cast_one, inv_one, one_mul]
  rw [Fintype.sum_subsingleton _ ω]

/-- Averaging over `{±1}ⁿ⁺¹` splits along the first sign. -/
theorem fintypeAvg_fin_cons {n : ℕ} (φ : (Fin (n + 1) → Bool) → ℝ) :
    fintypeAvg φ = (fintypeAvg (fun e ↦ φ (Fin.cons true e)) +
      fintypeAvg (fun e ↦ φ (Fin.cons false e))) / 2 := by
  have hsum : ∑ e, φ e = ∑ e : Fin n → Bool, φ (Fin.cons true e) +
      ∑ e : Fin n → Bool, φ (Fin.cons false e) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    rfl
  simp only [fintypeAvg, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hsum]
  push_cast
  rw [pow_succ]
  field_simp

/-- Hölder's inequality for uniform averages, in exponential form:
`E exp(θ A + (1 − θ) B) ≤ exp(θ log E exp A + (1 − θ) log E exp B)` for `θ ∈ [0, 1]`. -/
theorem fintypeAvg_exp_affine_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A B : Ω → ℝ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    fintypeAvg (fun ω ↦ exp (θ * A ω + (1 - θ) * B ω)) ≤
      exp (θ * Real.log (fintypeAvg (fun ω ↦ exp (A ω))) +
        (1 - θ) * Real.log (fintypeAvg (fun ω ↦ exp (B ω)))) := by
  set PA := fintypeAvg (fun ω ↦ exp (A ω)) with hPA
  set PB := fintypeAvg (fun ω ↦ exp (B ω)) with hPB
  have hPA0 : 0 < PA := fintypeAvg_pos fun _ ↦ exp_pos _
  have hPB0 : 0 < PB := fintypeAvg_pos fun _ ↦ exp_pos _
  set K := θ * Real.log PA + (1 - θ) * Real.log PB with hK
  have hpt : ∀ ω, exp (θ * A ω + (1 - θ) * B ω) ≤
      exp K * (θ * (exp (A ω) / PA) + (1 - θ) * (exp (B ω) / PB)) := by
    intro ω
    have hc := convexOn_exp.2 (Set.mem_univ (A ω - Real.log PA))
      (Set.mem_univ (B ω - Real.log PB)) h0 (sub_nonneg.2 h1) (by ring)
    simp only [smul_eq_mul] at hc
    rw [exp_sub, exp_sub, exp_log hPA0, exp_log hPB0] at hc
    calc exp (θ * A ω + (1 - θ) * B ω)
        = exp K * exp (θ * (A ω - Real.log PA) + (1 - θ) * (B ω - Real.log PB)) := by
          rw [← exp_add]; congr 1; rw [hK]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (exp_pos _).le
  refine (fintypeAvg_mono hpt).trans ?_
  rw [fintypeAvg_mul_left, fintypeAvg_add, fintypeAvg_mul_left, fintypeAvg_mul_left]
  have e1 : fintypeAvg (fun ω ↦ exp (A ω) / PA) = 1 := by
    simp only [div_eq_mul_inv]
    rw [show (fun ω ↦ exp (A ω) * PA⁻¹) = fun ω ↦ PA⁻¹ * exp (A ω) from
      funext fun _ ↦ mul_comm _ _, fintypeAvg_mul_left, ← hPA, inv_mul_cancel₀ hPA0.ne']
  have e2 : fintypeAvg (fun ω ↦ exp (B ω) / PB) = 1 := by
    simp only [div_eq_mul_inv]
    rw [show (fun ω ↦ exp (B ω) * PB⁻¹) = fun ω ↦ PB⁻¹ * exp (B ω) from
      funext fun _ ↦ mul_comm _ _, fintypeAvg_mul_left, ← hPB, inv_mul_cancel₀ hPB0.ne']
  rw [e1, e2]
  simp

/-! ### The one-dimensional inequality -/

/-- The core numerical inequality: for `v ≥ 0` there is `s ∈ [0, 1]` with
`exp(s²/8 − s v) (1 + exp v) + exp(−v) ≤ 3` (`s = 4v` for `v ≤ 1/4`, `s = 1` otherwise). -/
theorem exists_exp_core_le {v : ℝ} (hv : 0 ≤ v) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ exp (s ^ 2 / 8 - s * v) * (1 + exp v) + exp (-v) ≤ 3 := by
  rcases le_or_gt v (1 / 4) with hv4 | hv4
  · refine ⟨4 * v, by linarith, by linarith, ?_⟩
    have he : (4 * v) ^ 2 / 8 - 4 * v * v = -(2 * v ^ 2) := by ring
    rw [he]
    have hp : exp (-(2 * v ^ 2)) ≤ 1 / (1 + 2 * v ^ 2) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (2 * v ^ 2)])
    have hq : exp v ≤ 1 / (1 - v) := by
      have h := add_one_le_exp (-v)
      rw [le_div_iff₀ (by linarith)]
      have : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos v]
    have hr : exp (-v) ≤ 1 / (1 + v) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp v])
    have hpoly : 1 / (1 + 2 * v ^ 2) * (1 + 1 / (1 - v)) + 1 / (1 + v) ≤ 3 := by
      have h1 : 0 < 1 - v := by linarith
      have h2 : 0 < 1 + v := by linarith
      have h3 : 0 < 1 + 2 * v ^ 2 := by positivity
      have he : 1 / (1 + 2 * v ^ 2) * (1 + 1 / (1 - v)) + 1 / (1 + v) =
          (3 + v ^ 2 - 2 * v ^ 3) / ((1 + 2 * v ^ 2) * (1 - v) * (1 + v)) := by
        field_simp
        ring
      rw [he, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hv hv) (by nlinarith : (0 : ℝ) ≤ 1 + v - 3 * v ^ 2)]
    calc exp (-(2 * v ^ 2)) * (1 + exp v) + exp (-v)
        ≤ 1 / (1 + 2 * v ^ 2) * (1 + 1 / (1 - v)) + 1 / (1 + v) := by
          gcongr
      _ ≤ 3 := hpoly
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    have hc : exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have h := add_one_le_exp (-(1 / 8 : ℝ))
      have : exp (1 / 8 : ℝ) * exp (-(1 / 8)) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (1 / 8 : ℝ)]
    have hd : exp (-v) ≤ 4 / 5 := by
      have h := add_one_le_exp v
      have : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos v, exp_pos (-v)]
    have he : exp ((1 : ℝ) ^ 2 / 8 - 1 * v) * (1 + exp v) + exp (-v) =
        exp (1 / 8) * exp (-v) + exp (1 / 8) + exp (-v) := by
      have hm : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
      rw [show (1 : ℝ) ^ 2 / 8 - 1 * v = 1 / 8 + -v by ring, exp_add]
      linear_combination exp (1 / 8 : ℝ) * hm
    rw [he]
    nlinarith [exp_pos (-v), exp_pos (1 / 8 : ℝ)]

/-- The one-dimensional numerical inequality of the induction step: for all real `α₀, α₁`
there are `θ, θ' ∈ [0, 1]` with
`(exp((1 − θ)²/8 − θ α₀ − (1 − θ) α₁) + exp(θ'²/8 − θ' α₀ − (1 − θ') α₁)) (exp α₀ + exp α₁) ≤ 4`. -/
theorem exists_exp_mul_add_le_four (α₀ α₁ : ℝ) :
    ∃ θ θ' : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ θ' ∧ θ' ≤ 1 ∧
      (exp ((1 - θ) ^ 2 / 8 - θ * α₀ - (1 - θ) * α₁) +
        exp (θ' ^ 2 / 8 - θ' * α₀ - (1 - θ') * α₁)) * (exp α₀ + exp α₁) ≤ 4 := by
  rcases le_total α₁ α₀ with h | h
  · obtain ⟨s, hs0, hs1, hs⟩ := exists_exp_core_le (sub_nonneg.2 h)
    refine ⟨1, s, zero_le_one, le_rfl, hs0, hs1, ?_⟩
    have e1 : exp ((1 - 1) ^ 2 / 8 - 1 * α₀ - (1 - 1) * α₁) * (exp α₀ + exp α₁) =
        1 + exp (-(α₀ - α₁)) := by
      rw [mul_add, ← exp_add, ← exp_add]; norm_num; rw [neg_add_eq_sub, sub_eq_add_neg]
    have e2 : exp (s ^ 2 / 8 - s * α₀ - (1 - s) * α₁) * (exp α₀ + exp α₁) =
        exp (s ^ 2 / 8 - s * (α₀ - α₁)) * (1 + exp (α₀ - α₁)) := by
      rw [mul_add, mul_add, ← exp_add, ← exp_add, mul_one, ← exp_add]
      rw [add_comm (exp _) (exp _)]
      congr 1 <;> congr 1 <;> ring
    rw [add_mul, e1, e2]
    linarith
  · obtain ⟨s, hs0, hs1, hs⟩ := exists_exp_core_le (sub_nonneg.2 h)
    refine ⟨1 - s, 0, by linarith, by linarith, le_rfl, zero_le_one, ?_⟩
    have e1 : exp (0 ^ 2 / 8 - 0 * α₀ - (1 - 0) * α₁) * (exp α₀ + exp α₁) =
        1 + exp (-(α₁ - α₀)) := by
      rw [mul_add, ← exp_add, ← exp_add]; norm_num
      rw [add_comm, neg_add_eq_sub, sub_eq_add_neg]
    have e2 : exp ((1 - (1 - s)) ^ 2 / 8 - (1 - s) * α₀ - (1 - (1 - s)) * α₁) *
        (exp α₀ + exp α₁) = exp (s ^ 2 / 8 - s * (α₁ - α₀)) * (1 + exp (α₁ - α₀)) := by
      rw [mul_add, mul_add, ← exp_add, ← exp_add, mul_one, ← exp_add]
      congr 1 <;> congr 1 <;> ring
    rw [add_mul, e1, e2]
    linarith

/-! ### The convex property `(τ)` on the discrete cube -/

/-- Fixing the first coordinate of a convex function on `ℝⁿ⁺¹` gives a convex function on `ℝⁿ`. -/
theorem convexOn_comp_fin_cons {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun z : Fin n → ℝ ↦ f (Fin.cons c z)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have he : (Fin.cons c (a • x + b • y) : Fin (n + 1) → ℝ) =
      a • (Fin.cons c x : Fin (n + 1) → ℝ) + b • (Fin.cons c y : Fin (n + 1) → ℝ) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← add_mul, hab, one_mul]
    · simp
  show f (Fin.cons c (a • x + b • y)) ≤ a • f (Fin.cons c x) + b • f (Fin.cons c y)
  rw [he]
  exact hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- **The convex property `(τ)` on the discrete cube** (after B. Maurey (1991), Some deviation
inequalities, *Geom. Funct. Anal.* 1, 188–197, who proves it for product measures with
coordinates in intervals of length `1` and cost `|x − y|²/4`, i.e. `|x − y|²/16` on
`{−1, 1}ⁿ`), in minorant form, for the uniform law of `ε ∈ {−1, 1}ⁿ` and the weaker cost
`|x − y|²/32`: if `f : ℝⁿ → ℝ` is convex and
`h(ε) ≤ f(y) + |ε − y|²/32` for every sign vector `ε` and every `y ∈ ℝⁿ`, then
`E exp(h(ε)) · E exp(−f(ε)) ≤ 1`.

The minorant form avoids the infimum convolution `Q f(x) = inf_y (f(y) + |x − y|²/32)` (the best
`h`), whose existence is not assumed. Proved by induction on `n`: the infimum over
`y = θ (−1, z₀) + (1 − θ) (1, z₁)` combines the two sections of `f` by convexity, Hölder's
inequality (`fintypeAvg_exp_affine_le`) combines the induction hypotheses, and
`exists_exp_mul_add_le_four` closes the one-dimensional step. -/
theorem fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), ConvexOn ℝ Set.univ f → ∀ h : (Fin n → Bool) → ℝ,
      (∀ e y, h e ≤ f y + (∑ i, (signVec e i - y i) ^ 2) / 32) →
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
      fun x z ↦ f₀ z + (∑ i, (signVec x i - z i) ^ 2) / 32 with hg₀
    set g₁ : (Fin n → Bool) → (Fin n → ℝ) → ℝ :=
      fun x z ↦ f₁ z + (∑ i, (signVec x i - z i) ^ 2) / 32 with hg₁
    -- the convex combination of the two sections
    have key : ∀ (b : Bool) (x : Fin n → Bool) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ z₀ z₁,
        h (Fin.cons b x) ≤
          θ * g₀ x z₀ + (1 - θ) * g₁ x z₁ + (boolSign b - (1 - 2 * θ)) ^ 2 / 32 := by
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
      refine ⟨2 * (h (Fin.cons true x) - (boolSign true - (1 - 2 * (1 / 2))) ^ 2 / 32) -
        g₁ x 0, ?_⟩
      rintro _ ⟨z, rfl⟩
      have := key true x (1 / 2) (by norm_num) (by norm_num) z 0
      linarith
    have hbdd₁ : ∀ x, BddBelow (Set.range (g₁ x)) := by
      intro x
      refine ⟨2 * (h (Fin.cons true x) - (boolSign true - (1 - 2 * (1 / 2))) ^ 2 / 32) -
        g₀ x 0, ?_⟩
      rintro _ ⟨z, rfl⟩
      have := key true x (1 / 2) (by norm_num) (by norm_num) 0 z
      linarith
    set H₀ : (Fin n → Bool) → ℝ := fun x ↦ ⨅ z, g₀ x z with hH₀
    set H₁ : (Fin n → Bool) → ℝ := fun x ↦ ⨅ z, g₁ x z with hH₁
    have hH₀le : ∀ x z, H₀ x ≤ f₀ z + (∑ i, (signVec x i - z i) ^ 2) / 32 :=
      fun x z ↦ ciInf_le (hbdd₀ x) z
    have hH₁le : ∀ x z, H₁ x ≤ f₁ z + (∑ i, (signVec x i - z i) ^ 2) / 32 :=
      fun x z ↦ ciInf_le (hbdd₁ x) z
    have key2 : ∀ (b : Bool) (x : Fin n → Bool) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
        h (Fin.cons b x) ≤ θ * H₀ x + (1 - θ) * H₁ x + (boolSign b - (1 - 2 * θ)) ^ 2 / 32 := by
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
    have ih₀ := fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one n f₀
      (convexOn_comp_fin_cons hf (-1)) H₀ hH₀le
    have ih₁ := fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one n f₁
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
          exp ((boolSign b - (1 - 2 * θ)) ^ 2 / 32 - θ * Real.log a₀ -
            (1 - θ) * Real.log a₁) := by
      intro b θ h0 h1
      set K := (boolSign b - (1 - 2 * θ)) ^ 2 / 32 with hK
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
      exists_exp_mul_add_le_four (Real.log a₀) (Real.log a₁)
    have hTf := hT false θ h0 h1
    have hTt := hT true θ' h0' h1'
    rw [boolSign_false, show (-1 - (1 - 2 * θ)) ^ 2 / 32 = (1 - θ) ^ 2 / 8 by ring] at hTf
    rw [boolSign_true, show (1 - (1 - 2 * θ')) ^ 2 / 32 = θ' ^ 2 / 8 by ring] at hTt
    rw [exp_log ha₀p, exp_log ha₁p] at hnum
    have hsplit : fintypeAvg (fun e ↦ exp (-f (signVec e))) = (a₁ + a₀) / 2 := by
      rw [fintypeAvg_fin_cons]
      simp only [signVec_cons, boolSign_true, boolSign_false, ha₀, ha₁, hf₀, hf₁]
    rw [fintypeAvg_fin_cons (fun e ↦ exp (h e)), hsplit]
    have hpos : 0 ≤ a₁ + a₀ := by positivity
    calc (fintypeAvg (fun x ↦ exp (h (Fin.cons true x))) +
          fintypeAvg (fun x ↦ exp (h (Fin.cons false x)))) / 2 * ((a₁ + a₀) / 2)
        ≤ (exp (θ' ^ 2 / 8 - θ' * Real.log a₀ - (1 - θ') * Real.log a₁) +
          exp ((1 - θ) ^ 2 / 8 - θ * Real.log a₀ - (1 - θ) * Real.log a₁)) / 2 *
            ((a₁ + a₀) / 2) := by gcongr
      _ ≤ 1 := by nlinarith

/-! ### Theorem 2.5 -/

section Concentration

variable {n : ℕ} {τ : Type*}

/-- `S(x) = max_{t ∈ F} (aₜ + ⟨y_t, x⟩)` on `ℝⁿ`: the extension to `ℝⁿ` of the supremum
`bernoulliShiftedSup` of a shifted Bernoulli process. -/
noncomputable def shiftedSupLin (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  F.sup' hF fun t ↦ a t + ∑ i, y t i * x i

theorem bernoulliShiftedSup_eq_shiftedSupLin (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) (e : Fin n → Bool) :
    bernoulliShiftedSup F hF a y e = shiftedSupLin F hF a y (signVec e) := rfl

/-- A maximum of affine functions is convex. -/
theorem convexOn_shiftedSupLin (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) : ConvexOn ℝ Set.univ (shiftedSupLin F hF a y) := by
  refine ⟨convex_univ, fun x _ z _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul, shiftedSupLin]
  refine Finset.sup'_le _ _ fun t ht ↦ ?_
  have h1 := Finset.le_sup' (fun t ↦ a t + ∑ i, y t i * x i) ht
  have h2 := Finset.le_sup' (fun t ↦ a t + ∑ i, y t i * z i) ht
  have hs : ∑ i, y t i * (p • x + q • z) i =
      p * ∑ i, y t i * x i + q * ∑ i, y t i * z i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hs]
  have hat : a t = p * a t + q * a t := by rw [← add_mul, hpq, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hq]

/-- The Lipschitz bound in the form used for the infimum convolution: if `‖y_t‖₂ ≤ σ` on `F` and
`μ ≥ 0`, then `μ S(x) ≤ μ S(z) + 8 μ² σ² + |x − z|²/32`. -/
theorem mul_shiftedSupLin_le (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) {σ μ : ℝ} (hμ : 0 ≤ μ) (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (x z : Fin n → ℝ) :
    μ * shiftedSupLin F hF a y x ≤
      μ * shiftedSupLin F hF a y z + 8 * μ ^ 2 * σ ^ 2 + (∑ i, (x i - z i) ^ 2) / 32 := by
  obtain ⟨t, ht, hx⟩ := exists_mem_eq_sup' hF (fun t ↦ a t + ∑ i, y t i * x i)
  have hz := Finset.le_sup' (fun t ↦ a t + ∑ i, y t i * z i) ht
  set D := ∑ i, (x i - z i) ^ 2 with hD
  set p := ∑ i, y t i * (x i - z i) with hp
  have hpx : p = ∑ i, y t i * x i - ∑ i, y t i * z i := by
    rw [hp, ← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  have hS : shiftedSupLin F hF a y x - shiftedSupLin F hF a y z ≤ p := by
    simp only [shiftedSupLin]
    rw [hx]
    linarith
  have hD0 : 0 ≤ D := sum_nonneg fun i _ ↦ sq_nonneg _
  have hcs : p ^ 2 ≤ σ ^ 2 * D :=
    (sum_mul_sq_le_sq_mul_sq univ (y t) (fun i ↦ x i - z i)).trans
      (mul_le_mul_of_nonneg_right (hy t ht) hD0)
  have hsq : (μ * p) ^ 2 ≤ (8 * μ ^ 2 * σ ^ 2 + D / 32) ^ 2 := by
    nlinarith [sq_nonneg (8 * μ ^ 2 * σ ^ 2 - D / 32), mul_le_mul_of_nonneg_left hcs (sq_nonneg μ)]
  have hK : μ * p ≤ 8 * μ ^ 2 * σ ^ 2 + D / 32 := by
    have h0 : 0 ≤ 8 * μ ^ 2 * σ ^ 2 + D / 32 := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hS hμ]

/-- `E exp(μ X − K) = exp(−K) E exp(μ X)`. -/
theorem fintypeAvg_exp_sub_const {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) (K : ℝ) :
    fintypeAvg (fun ω ↦ exp (X ω - K)) = exp (-K) * fintypeAvg (fun ω ↦ exp (X ω)) := by
  rw [← fintypeAvg_mul_left]
  congr 1
  funext ω
  rw [← exp_add]
  ring_nf

/-- The symmetric form of the concentration inequality: if `‖y_t‖₂ ≤ σ` on `F`, then
`E exp(μ S) · E exp(−μ S) ≤ exp(8 μ² σ²)` for every real `μ`, where
`S = max_{t ∈ F} (aₜ + ∑ᵢ y_{t,i} εᵢ)`. -/
theorem fintypeAvg_exp_mul_fintypeAvg_exp_neg_shiftedSup_le (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ : ℝ} (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) (μ : ℝ) :
    fintypeAvg (fun e ↦ exp (μ * bernoulliShiftedSup F hF a y e)) *
      fintypeAvg (fun e ↦ exp (-(μ * bernoulliShiftedSup F hF a y e))) ≤
        exp (8 * μ ^ 2 * σ ^ 2) := by
  -- the case `μ ≥ 0`
  have hpos : ∀ μ : ℝ, 0 ≤ μ →
      fintypeAvg (fun e ↦ exp (μ * bernoulliShiftedSup F hF a y e)) *
        fintypeAvg (fun e ↦ exp (-(μ * bernoulliShiftedSup F hF a y e))) ≤
          exp (8 * μ ^ 2 * σ ^ 2) := by
    intro μ hμ
    set K := 8 * μ ^ 2 * σ ^ 2 with hK
    have hconv : ConvexOn ℝ Set.univ (fun x ↦ μ * shiftedSupLin F hF a y x) := by
      simpa only [smul_eq_mul] using (convexOn_shiftedSupLin F hF a y).smul hμ
    have h := fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one n
      (fun x ↦ μ * shiftedSupLin F hF a y x) hconv
      (fun e ↦ μ * bernoulliShiftedSup F hF a y e - K) fun e z ↦ by
        have := mul_shiftedSupLin_le F hF a y hμ hy (signVec e) z
        rw [bernoulliShiftedSup_eq_shiftedSupLin]
        linarith
    rw [fintypeAvg_exp_sub_const] at h
    simp only [← bernoulliShiftedSup_eq_shiftedSupLin] at h
    have hK0 : exp (-K) * exp K = 1 := by rw [← exp_add]; simp
    calc _ = exp K * (exp (-K) * fintypeAvg (fun e ↦ exp (μ * bernoulliShiftedSup F hF a y e)) *
          fintypeAvg (fun e ↦ exp (-(μ * bernoulliShiftedSup F hF a y e)))) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (exp K), hK0, one_mul]
      _ ≤ exp K * 1 := mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = exp K := mul_one _
  rcases le_total 0 μ with hμ | hμ
  · exact hpos μ hμ
  · have := hpos (-μ) (neg_nonneg.2 hμ)
    simp only [neg_mul, neg_neg, neg_sq] at this
    rw [mul_comm]
    exact this

/-- **Theorem 2.5** of [BL14] (p. 1176), in sub-Gaussian Laplace-transform form with
`L₁ = 8`, for a family indexed by an arbitrary type: if `‖y_t‖₂ ≤ σ` on the finite nonempty
`F`, then `S = max_{t ∈ F} (aₜ + ∑ᵢ y_{t,i} εᵢ)` satisfies
`E exp(λ (S − E S)) ≤ exp(8 λ² σ²)` for every real `λ`. See `bernoulliConcentration`. -/
theorem fintypeAvg_exp_mul_shiftedSup_sub_le (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) {σ : ℝ} (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) (l : ℝ) :
    fintypeAvg (fun e ↦ exp (l * (bernoulliShiftedSup F hF a y e -
      fintypeAvg (bernoulliShiftedSup F hF a y)))) ≤ exp (8 * l ^ 2 * σ ^ 2) := by
  set S := bernoulliShiftedSup F hF a y with hS
  have hJ : exp (-(l * fintypeAvg S)) ≤ fintypeAvg (fun e ↦ exp (-(l * S e))) := by
    have := exp_fintypeAvg_le (fun e ↦ -l * S e)
    rw [fintypeAvg_mul_left] at this
    simpa only [neg_mul] using this
  have he : fintypeAvg (fun e ↦ exp (l * (S e - fintypeAvg S))) =
      fintypeAvg (fun e ↦ exp (l * S e)) * exp (-(l * fintypeAvg S)) := by
    rw [mul_comm, ← fintypeAvg_mul_left]
    congr 1
    funext e
    rw [← exp_add]
    ring_nf
  rw [he]
  calc fintypeAvg (fun e ↦ exp (l * S e)) * exp (-(l * fintypeAvg S))
      ≤ fintypeAvg (fun e ↦ exp (l * S e)) * fintypeAvg (fun e ↦ exp (-(l * S e))) :=
        mul_le_mul_of_nonneg_left hJ (fintypeAvg_pos fun _ ↦ exp_pos _).le
    _ ≤ exp (8 * l ^ 2 * σ ^ 2) :=
        fintypeAvg_exp_mul_fintypeAvg_exp_neg_shiftedSup_le F hF a y hy l

/-- **Theorem 2.5** of [BL14] (p. 1176), in sub-Gaussian Laplace-transform form with
`L₁ = 8`: for a finite nonempty family `F`, shifts `aₜ` and vectors `y_t` with `‖y_t‖₂ ≤ σ` on
`F`, the variable `S = max_{t ∈ F} (aₜ + ∑ᵢ y_{t,i} εᵢ)` satisfies
`E exp(λ (S − E S)) ≤ exp(8 λ² σ²)` for every real `λ`.

This discharges the hypothesis `BernoulliConcentration` of
`EmpiricalProcess.BernoulliProcess.Minoration`. [BL14] states the median form
`P(|S − Med S| ≥ u) ≤ 4 exp(−u²/(16 σ²))` (citing M. Talagrand (1988), *Proc. Amer. Math. Soc.*
104, 905–909, and M. Ledoux (2001), *The Concentration of Measure Phenomenon*, Corollary 4.10);
the proof here goes through the convex property `(τ)`
(`fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one`) and Jensen's inequality instead. -/
theorem bernoulliConcentration : BernoulliConcentration 8 :=
  fun _ _ F hF a y _ hy l ↦ fintypeAvg_exp_mul_shiftedSup_sub_le F hF a y hy l

/-- Chernoff's bound for uniform averages: if `c > 0`, `σ > 0`, `u ≥ 0` and
`E exp(λ X) ≤ exp(c λ² σ²)` for every `λ ≥ 0`, then `P(X ≥ u) ≤ exp(−u²/(4 c σ²))`.
Measure-theoretic analogues in Mathlib are `ProbabilityTheory.measure_ge_le_exp_mul_mgf` and
`ProbabilityTheory.HasSubgaussianMGF.measure_ge_le`. -/
theorem fintypeAvg_ite_le_exp_of_mgf {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) {c σ u : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) (hu : 0 ≤ u)
    (h : ∀ l : ℝ, 0 ≤ l → fintypeAvg (fun ω ↦ exp (l * X ω)) ≤ exp (c * l ^ 2 * σ ^ 2)) :
    fintypeAvg (fun ω ↦ if u ≤ X ω then (1 : ℝ) else 0) ≤ exp (-u ^ 2 / (4 * c * σ ^ 2)) := by
  set l := u / (2 * c * σ ^ 2) with hl
  have hl0 : 0 ≤ l := by positivity
  have hpt : ∀ ω, (if u ≤ X ω then (1 : ℝ) else 0) ≤ exp (-(l * u)) * exp (l * X ω) := by
    intro ω
    rw [← exp_add]
    split_ifs with hω
    · exact one_le_exp (by nlinarith)
    · exact (exp_pos _).le
  refine (fintypeAvg_mono hpt).trans ?_
  rw [fintypeAvg_mul_left]
  calc exp (-(l * u)) * fintypeAvg (fun ω ↦ exp (l * X ω))
      ≤ exp (-(l * u)) * exp (c * l ^ 2 * σ ^ 2) :=
        mul_le_mul_of_nonneg_left (h l hl0) (exp_pos _).le
    _ = exp (-u ^ 2 / (4 * c * σ ^ 2)) := by
        rw [← exp_add]
        congr 1
        rw [hl]
        field_simp
        ring

/-- The upper tail in [BL14] Theorem 2.5 (p. 1176), centered at the mean:
`P(S − E S ≥ u) ≤ exp(−u²/(32 σ²))` for `σ > 0` and `u ≥ 0`, if `‖y_t‖₂ ≤ σ` on `F`. -/
theorem fintypeAvg_ite_shiftedSup_sub_ge_le (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) :
    fintypeAvg (fun e ↦ if u ≤ bernoulliShiftedSup F hF a y e -
        fintypeAvg (bernoulliShiftedSup F hF a y) then (1 : ℝ) else 0) ≤
      exp (-u ^ 2 / (32 * σ ^ 2)) :=
  (fintypeAvg_ite_le_exp_of_mgf _ (by norm_num : (0 : ℝ) < 8) hσ hu fun l _ ↦
    fintypeAvg_exp_mul_shiftedSup_sub_le F hF a y hy l).trans_eq (by norm_num)

/-- The lower tail in [BL14] Theorem 2.5 (p. 1176), centered at the mean:
`P(S − E S ≤ −u) ≤ exp(−u²/(32 σ²))` for `σ > 0` and `u ≥ 0`, if `‖y_t‖₂ ≤ σ` on `F`. -/
theorem fintypeAvg_ite_shiftedSup_sub_le_le (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) :
    fintypeAvg (fun e ↦ if bernoulliShiftedSup F hF a y e -
        fintypeAvg (bernoulliShiftedSup F hF a y) ≤ -u then (1 : ℝ) else 0) ≤
      exp (-u ^ 2 / (32 * σ ^ 2)) := by
  have h := fintypeAvg_ite_le_exp_of_mgf (fun e ↦ -(bernoulliShiftedSup F hF a y e -
    fintypeAvg (bernoulliShiftedSup F hF a y))) (by norm_num : (0 : ℝ) < 8) hσ hu fun l _ ↦ by
      have := fintypeAvg_exp_mul_shiftedSup_sub_le F hF a y hy (-l)
      simpa only [neg_mul, mul_neg, neg_sq] using this
  rw [show (4 : ℝ) * 8 = 32 by norm_num] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext e
  congr 1
  exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Concentration

/-! ### Propositions 2.6, 2.8, 2.10 and Corollary 2.9 without the concentration hypothesis -/

section Corollaries

variable {n : ℕ}

/-- **Proposition 2.6** of [BL14] (p. 1176) without hypotheses, with `L₂ = 2 √8`: if `‖y_t‖₂ ≤ σ`
on the finite set `F` and `Y¹, …, Y^m` are independent copies of the Bernoulli process, then
`E max_{k ≤ m} max_{t ∈ F} (aₜ + Y^k_t) ≤ E max_{t ∈ F} (aₜ + Y¹_t) + 2 √8 σ √log m`.
The deviations are those of `fintypeAvg_sup'_shiftedSup_le`. -/
theorem fintypeAvg_sup'_shiftedSup_le_sqrt_log {τ : Type} (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (m : ℕ) [NeZero m] :
    fintypeAvg (fun ē : Fin m → Fin n → Bool ↦
        univ.sup' univ_nonempty (fun k ↦ bernoulliShiftedSup F hF a y (ē k))) ≤
      fintypeAvg (bernoulliShiftedSup F hF a y) + 2 * √8 * σ * √(Real.log m) :=
  fintypeAvg_sup'_shiftedSup_le bernoulliConcentration F hF a y hσ hy m

/-- **Proposition 2.6** of [BL14] (p. 1176) without hypotheses, with a process `Z` independent of
the copies (a function of an independent uniform variable on a finite type `Ω`). -/
theorem fintypeAvg_sup'_shiftedSup_le_sqrt_log_of_indep {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {τ : Type} (F : Finset τ) (hF : F.Nonempty) (Z : Ω → τ → ℝ) (y : τ → Fin n → ℝ) {σ : ℝ}
    (hσ : 0 ≤ σ) (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) (m : ℕ) [NeZero m] :
    fintypeAvg (fun ω ↦ fintypeAvg (fun ē : Fin m → Fin n → Bool ↦
        univ.sup' univ_nonempty (fun k ↦ bernoulliShiftedSup F hF (Z ω) y (ē k)))) ≤
      fintypeAvg (fun ω ↦ fintypeAvg (bernoulliShiftedSup F hF (Z ω) y)) +
        2 * √8 * σ * √(Real.log m) :=
  fintypeAvg_sup'_shiftedSup_le_of_indep bernoulliConcentration F hF Z y hσ hy m

/-- **Proposition 2.8** of [BL14] (p. 1176) for finite sets, in real form, from the minoration
hypothesis (Theorem 2.7, `BernoulliSudakovMinoration L₃`) alone, with `L₅ = 2 √8`:
`min(a √log m, a²/b)/L₃ + minₗ b(Fₗ) ≤ b(⋃ₗ Fₗ) + 2 √8 σ √log m`. The deviations are those of
`finSupMean_biUnion_add_le`. -/
theorem finSupMean_biUnion_add_le_of_sudakov {L₃ : ℝ} (hS : BernoulliSudakovMinoration L₃)
    {m : ℕ} [NeZero m] (t : Fin m → Fin n → ℝ) {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ : 0 ≤ σ) (hsep : ∀ l l', l ≠ l' → a ≤ lTwoDist (t l) (t l')) (hinf : ∀ l i, |t l i| ≤ b)
    (F : Fin m → Finset (Fin n → ℝ)) (hFne : ∀ l, (F l).Nonempty)
    (hFball : ∀ l, (F l : Set (Fin n → ℝ)) ⊆ lTwoBall (t l) σ) :
    min (a * √(Real.log m)) (a ^ 2 / b) / L₃ +
        univ.inf' univ_nonempty (fun l ↦ finSupMean (rademacherMeasure n) bernoulliProc (F l))
      ≤ finSupMean (rademacherMeasure n) bernoulliProc (univ.biUnion F) +
        2 * √8 * σ * √(Real.log m) :=
  finSupMean_biUnion_add_le bernoulliConcentration hS t ha hb hσ hsep hinf F hFne hFball

/-- **Proposition 2.8** of [BL14] (p. 1176), as `BernoulliMinorationBound L₃ (2 √8)`, from the
minoration hypothesis (Theorem 2.7, `BernoulliSudakovMinoration L₃`) alone. -/
theorem bernoulliMinorationBound_of_sudakov {L₃ : ℝ} (hS : BernoulliSudakovMinoration L₃)
    (hL₃ : 0 < L₃) : BernoulliMinorationBound L₃ (2 * √8) :=
  bernoulliMinorationBound_of_concentration_of_sudakov bernoulliConcentration hS hL₃

/-- **Corollary 2.9** of [BL14] (p. 1177) from the minoration hypothesis (Theorem 2.7) alone,
with `L₆ = max(2, 2 L₃ (2 √8 + 2))`. -/
theorem exists_cover_bernoulliB_add_le_of_sudakov {L₃ : ℝ}
    (hS : BernoulliSudakovMinoration L₃) (hL₃ : 0 < L₃) {T : Set (Fin n → ℝ)} {m : ℕ}
    (hm : 0 < m) {b σ : ℝ} (hb : ∀ t ∈ T, ∀ i, |t i| ≤ b) (hbσ : b * √(Real.log m) ≤ σ) :
    ∃ C : Fin (m - 1) → Set (Fin n → ℝ), (∀ k, C k ⊆ T) ∧
      (∀ k, lTwoDiam (C k) ≤ ENNReal.ofReal (max 2 (2 * L₃ * (2 * √8 + 2)) * σ)) ∧
      ∀ D ⊆ T \ ⋃ k, C k, D.Nonempty → lTwoDiam D ≤ ENNReal.ofReal σ →
        bernoulliB D + ENNReal.ofReal (σ * √(Real.log m)) ≤ bernoulliB T :=
  exists_cover_bernoulliB_add_le_of_concentration_of_sudakov bernoulliConcentration hS hL₃ hm hb
    hbσ

/-- **Proposition 2.10** of [BL14] (pp. 1177–1178) from the minoration hypothesis
(Theorem 2.7) alone, with `L₇ = max(4 √8 + 1, 1/L₃)`. The deviations are those of
`exists_bernoulliB_restrictCoords_sdiff_le`. -/
theorem exists_bernoulliB_restrictCoords_sdiff_le_of_sudakov {L₃ : ℝ}
    (hS : BernoulliSudakovMinoration L₃) (hL₃ : 0 < L₃)
    {T : Set (Fin n → ℝ)} (hT : T.Nonempty) (J : Finset (Fin n)) {m : ℕ} (hm : 0 < m)
    {b c σ lam : ℝ} (hb : 0 < b) (hc : 0 < c) (hσ : 0 < σ) (hlam : 1 ≤ lam)
    (hbσ : b * √(Real.log m) ≤ lam * σ)
    (hJ : ∀ t ∈ T, ∀ s ∈ T, lTwoDist (restrictCoords J t) (restrictCoords J s) ≤ c)
    (hinf : ∀ t ∈ T, ∀ s ∈ T, ∀ i, |t i - s i| ≤ b) :
    ∃ p : Fin m → Fin n → ℝ, (∀ l, p l ∈ T) ∧ (T ⊆ ⋃ l, lTwoBall (p l) σ ∨
      (bernoulliB (restrictCoords J '' (T \ ⋃ l, lTwoBall (p l) σ))).toReal ≤
        (bernoulliB T).toReal -
          (σ / (4 * lam * L₃) - max (4 * √8 + 1) L₃⁻¹ * c) * √(Real.log m)) :=
  exists_bernoulliB_restrictCoords_sdiff_le bernoulliConcentration hS hL₃ hT J hm hb hc hσ hlam
    hbσ hJ hinf

end Corollaries

/-! ### Examples

`bernoulliConcentration`, `fintypeAvg_ite_shiftedSup_sub_ge_le` and the two forms of
Proposition 2.6 above have no hypotheses beyond the data. The minoration hypothesis
`BernoulliSudakovMinoration 20000` is proved in
`EmpiricalProcess.BernoulliProcess.SudakovMinoration`, which gives unconditional examples of
Propositions 2.8 and 2.10. -/

/-- Theorem 2.5 with one coordinate, `y = 1`, no shift and `σ = 1`: `cosh λ ≤ exp(8 λ²)`. -/
example (l : ℝ) : (exp l + exp (-l)) / 2 ≤ exp (8 * l ^ 2) := by
  have h := bernoulliConcentration 1 ({()} : Finset Unit) (singleton_nonempty _) (fun _ ↦ 0)
    (fun _ _ ↦ 1) 1 (by simp) l
  have hS : bernoulliShiftedSup ({()} : Finset Unit) (singleton_nonempty _) (fun _ ↦ 0)
      (fun _ _ ↦ 1) = fun e : Fin 1 → Bool ↦ boolSign (e 0) := by
    funext e; simp [bernoulliShiftedSup, bernoulliProc]
  rw [hS, fintypeAvg_fin_one boolSign] at h
  have h0 : (boolSign true + boolSign false) / 2 = 0 := by simp
  rw [h0, fintypeAvg_fin_one (fun b ↦ exp (l * (boolSign b - 0)))] at h
  simpa using h

/-- Proposition 2.6 with one coordinate, the singleton family `y = 1`, no shift and `m = 2`:
since `E max(ε₁, ε₂) = 1/2` and `E ε = 0`, it gives `1/2 ≤ 2 √8 √log 2`. -/
example : (1 : ℝ) / 2 ≤ 2 * √8 * √(Real.log 2) := by
  have h := fintypeAvg_sup'_shiftedSup_le_sqrt_log ({()} : Finset Unit) (singleton_nonempty _)
    (fun _ ↦ 0) (fun _ (_ : Fin 1) ↦ (1 : ℝ)) zero_le_one (by simp) 2
  have hS : bernoulliShiftedSup ({()} : Finset Unit) (singleton_nonempty _) (fun _ ↦ 0)
      (fun _ _ ↦ 1) = fun e : Fin 1 → Bool ↦ boolSign (e 0) := by
    funext e; simp [bernoulliShiftedSup, bernoulliProc]
  rw [hS, fintypeAvg_fin_one boolSign] at h
  have hL : fintypeAvg (fun ē : Fin 2 → Fin 1 → Bool ↦
      univ.sup' univ_nonempty (fun k ↦ boolSign (ē k 0))) = 1 / 2 := by
    have hmax2 : ∀ f : Fin 2 → ℝ, univ.sup' univ_nonempty f = max (f 0) (f 1) := fun f ↦
      le_antisymm (sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp)
        (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))
    simp only [hmax2]
    rw [fintypeAvg_update (0 : Fin 2)]
    simp only [Function.update_self, ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      not_false_eq_true, Function.update_of_ne]
    set g : Bool → ℝ := fun b ↦ (max 1 (boolSign b) + max (-1) (boolSign b)) / 2 with hg
    have hin : (fun ē : Fin 2 → Fin 1 → Bool ↦ fintypeAvg (fun x : Fin 1 → Bool ↦
        max (boolSign (x 0)) (boolSign (ē 1 0)))) = fun ē ↦ g (ē 1 0) := funext fun ē ↦ by
      rw [fintypeAvg_fin_one (fun b ↦ max (boolSign b) (boolSign (ē 1 0)))]
      simp [hg]
    rw [hin, fintypeAvg_apply (1 : Fin 2) (fun x : Fin 1 → Bool ↦ g (x 0)), fintypeAvg_fin_one g]
    norm_num [hg]
  simp only [hL, boolSign_true, boolSign_false] at h
  norm_num at h
  linarith

/-- The upper tail of Theorem 2.5 with one coordinate, `y = 1`, no shift, `σ = 1` and `u = 1`:
`P(ε ≥ 1) = 1/2 ≤ exp(−1/32)`. -/
example : (1 : ℝ) / 2 ≤ exp (-1 / 32) := by
  have h := fintypeAvg_ite_shiftedSup_sub_ge_le ({()} : Finset Unit) (singleton_nonempty _)
    (fun _ ↦ 0) (fun _ (_ : Fin 1) ↦ (1 : ℝ)) one_pos zero_le_one (u := 1) (by simp)
  have hS : bernoulliShiftedSup ({()} : Finset Unit) (singleton_nonempty _) (fun _ ↦ 0)
      (fun _ _ ↦ 1) = fun e : Fin 1 → Bool ↦ boolSign (e 0) := by
    funext e; simp [bernoulliShiftedSup, bernoulliProc]
  rw [hS, fintypeAvg_fin_one boolSign] at h
  rw [fintypeAvg_fin_one (fun b ↦ if 1 ≤ boolSign b - (boolSign true + boolSign false) / 2
    then (1 : ℝ) else 0)] at h
  norm_num at h
  linarith

end EmpiricalProcess.BernoulliProcess
