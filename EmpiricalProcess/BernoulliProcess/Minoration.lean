/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.Estimates
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Bernoulli processes: Propositions 2.6, 2.8 and 2.10 from concentration and minoration

Results from Section 2 ("Estimates for Bernoulli processes", pp. 1176–1179) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

in the setting of `EmpiricalProcess.BernoulliProcess.Basic` (index set `I = Fin n`, `b(T)` by
the finite-subset convention of p. 1167, with values in `ℝ≥0∞`).

Two deep results of Talagrand that [BL14] cites without proof enter as explicit hypotheses:
`BernoulliConcentration L₁` (Theorem 2.5, in sub-Gaussian Laplace-transform form) and
`BernoulliSudakovMinoration L₃` (Theorem 2.7). Propositions 2.6, 2.8 and 2.10 and Corollary 2.9
are derived from them (`L₁` here is the Laplace-transform constant, not the paper's
mean-centered tail constant). The first is proved, with `L₁ = 8`, as `bernoulliConcentration` in
`EmpiricalProcess.BernoulliProcess.SupConcentration`, which also restates these results without
it; the second is proved, with `L₃ = 20000`, as `bernoulliSudakovMinoration` in
`EmpiricalProcess.BernoulliProcess.SudakovMinoration`.

## Main declarations

* `fintypeAvg`: the uniform average over a finite type (expectations over sign vectors),
  with `fintypeAvg_update` (one copy of `({±1}ⁿ)^m` is independent of the others) and
  `fintypeAvg_mergeOn` (merging two independent sign vectors along `J`).
* `fintypeAvg_sup'_le_of_mgf`: the log-sum-exp maximal inequality
  `E maxₖ Wₖ ≤ 2 √A s √log m` from `E exp(λ Wₖ) ≤ exp(A λ² s²)`, without independence.
* `BernoulliConcentration L₁`: **Theorem 2.5** (p. 1176), as a hypothesis (proved for
  `L₁ = 8` in `EmpiricalProcess.BernoulliProcess.SupConcentration`).
* `BernoulliSudakovMinoration L₃`: **Theorem 2.7** (p. 1176), as a hypothesis (proved for
  `L₃ = 20000` in `EmpiricalProcess.BernoulliProcess.SudakovMinoration`).
* `BernoulliConcentration.pos`: the hypothesis forces `L₁ > 0` (so no sign condition on `L₁`
  is assumed elsewhere).
* `fintypeAvg_sup'_shiftedSup_le`, `fintypeAvg_sup'_shiftedSup_le_of_indep`:
  **Proposition 2.6** (p. 1176), with `L₂ = 2 √L₁`.
* `finSupMean_biUnion_add_le`, `bernoulliMinorationBound_of_concentration_of_sudakov`:
  **Proposition 2.8** (p. 1176), with `L₄ = L₃` and `L₅ = 2 √L₁`; this discharges the hypothesis
  `BernoulliMinorationBound` of `EmpiricalProcess.BernoulliProcess.Estimates`.
* `exists_cover_bernoulliB_add_le_of_concentration_of_sudakov`: **Corollary 2.9** (p. 1177)
  from Theorems 2.5 and 2.7 alone.
* `exists_bernoulliB_restrictCoords_sdiff_le`: **Proposition 2.10** (pp. 1177–1178), with
  `L₇ = max(4 √L₁ + 1, 1/L₃)`.

## Deviations from [BL14]

* The index set is finite (`Fin n`); the paper's statements are for a countable `I`. All
  constants are independent of `n`.
* Theorem 2.5 is assumed in the form `E exp(λ (S − E S)) ≤ exp(L₁ λ² σ²)` for all real `λ`,
  which is equivalent up to the value of the universal constant to the paper's centered tail
  bound; the median form of Theorem 2.5 is proved, with a weaker constant, in
  `EmpiricalProcess.BernoulliProcess.SupConcentrationMedian`, and with the paper's constant in
  `EmpiricalProcess.BernoulliProcess.SupConcentrationMedianSixteen`.
* Proposition 2.6 is proved for a deterministic shift `a` (equivalently, conditionally on `Z`)
  and for `Z` a function of an independent uniform variable on a finite type; the process is
  indexed by a finite subset `F` of an arbitrary type `τ` (the paper's `T` may be infinite), and
  the copies are indexed by `Fin m`.
* Proposition 2.8 is proved for arbitrary nonempty `Hₗ` and `m ≥ 1`, which the paper leaves
  implicit (as recorded for `BernoulliMinorationBound`). The argument is that of the Gaussian
  case: no independence between `X_{tₗ}` and the local suprema is needed.
* Proposition 2.10 requires `T` nonempty (for empty `T` there are no points `tₗ ∈ T`; the paper
  leaves this implicit), allows `J = ∅`, and is stated with real numbers (`b(T) < ∞` because
  `T` has bounded `ℓ^∞`-diameter). The random greedy points are exact maximizers over finite
  candidate sets, so the slack `c √log m` of the paper's choice is not needed, and the paper's
  infimum `α` is replaced by a proof by contradiction.
* Not formalized here: Theorems 2.5 and 2.7 themselves (hypotheses; they are proved in
  `EmpiricalProcess.BernoulliProcess.SupConcentration` and
  `EmpiricalProcess.BernoulliProcess.SudakovMinoration`), the median form and the bound
  `|E S − Med S| ≤ L σ` of Theorem 2.5 (proved in
  `EmpiricalProcess.BernoulliProcess.SupConcentrationMedian`), and the countable-index
  versions.
-/

namespace EmpiricalProcess.BernoulliProcess

open Finset Real
open scoped ENNReal Pointwise

/-! ### Uniform averages over a finite type -/

section Average

variable {Ω : Type*} [Fintype Ω]

/-- The uniform average `|Ω|⁻¹ ∑_ω f(ω)` over a finite type (the expectation under the uniform
law; for `Ω = {±1}ⁿ` this is the expectation over a Bernoulli sequence). -/
noncomputable def fintypeAvg (f : Ω → ℝ) : ℝ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f ω

theorem fintypeAvg_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : fintypeAvg f ≤ fintypeAvg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ ↦ h ω) (by positivity)

theorem fintypeAvg_add (f g : Ω → ℝ) :
    fintypeAvg (fun ω ↦ f ω + g ω) = fintypeAvg f + fintypeAvg g := by
  simp [fintypeAvg, sum_add_distrib, mul_add]

theorem fintypeAvg_sub (f g : Ω → ℝ) :
    fintypeAvg (fun ω ↦ f ω - g ω) = fintypeAvg f - fintypeAvg g := by
  simp [fintypeAvg, sum_sub_distrib, mul_sub]

theorem fintypeAvg_const [Nonempty Ω] (c : ℝ) : fintypeAvg (fun _ : Ω ↦ c) = c := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [fintypeAvg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem fintypeAvg_add_const [Nonempty Ω] (f : Ω → ℝ) (c : ℝ) :
    fintypeAvg (fun ω ↦ f ω + c) = fintypeAvg f + c := by
  rw [fintypeAvg_add, fintypeAvg_const]

theorem fintypeAvg_sub_const [Nonempty Ω] (f : Ω → ℝ) (c : ℝ) :
    fintypeAvg (fun ω ↦ f ω - c) = fintypeAvg f - c := by
  rw [fintypeAvg_sub, fintypeAvg_const]

theorem fintypeAvg_sum {κ : Type*} (s : Finset κ) (f : κ → Ω → ℝ) :
    fintypeAvg (fun ω ↦ ∑ k ∈ s, f k ω) = ∑ k ∈ s, fintypeAvg (f k) := by
  simp only [fintypeAvg]
  rw [sum_comm, mul_sum]

theorem fintypeAvg_mul_left (c : ℝ) (f : Ω → ℝ) :
    fintypeAvg (fun ω ↦ c * f ω) = c * fintypeAvg f := by
  simp only [fintypeAvg, ← mul_sum]
  ring

/-- Jensen's inequality for the exponential: `exp (E f) ≤ E exp f`. -/
theorem exp_fintypeAvg_le [Nonempty Ω] (f : Ω → ℝ) :
    exp (fintypeAvg f) ≤ fintypeAvg (fun ω ↦ exp (f ω)) := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h := convexOn_exp.map_sum_le (t := univ) (w := fun _ ↦ (Fintype.card Ω : ℝ)⁻¹)
    (p := f) (fun _ _ ↦ by positivity) (by
      rw [sum_const, card_univ, nsmul_eq_mul]; field_simp) (fun _ _ ↦ Set.mem_univ _)
  simpa [fintypeAvg, smul_eq_mul, mul_sum] using h

end Average

/-! ### Averages over products of copies -/

section Product

variable {ι X : Type*} [DecidableEq ι]

theorem update_funSplitAt_symm (k : ι) (x x' : X) (r : {j // j ≠ k} → X) :
    Function.update ((Equiv.funSplitAt k X).symm (x', r)) k x =
      (Equiv.funSplitAt k X).symm (x, r) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]

variable [Fintype ι] [Fintype X] [Nonempty X]

/-- Averaging over `ι → X` can be done by first averaging the `k`-th coordinate: the `k`-th
copy is independent of the others. -/
theorem fintypeAvg_update (k : ι) (f : (ι → X) → ℝ) :
    fintypeAvg f =
      fintypeAvg (fun e : ι → X ↦ fintypeAvg (fun x : X ↦ f (Function.update e k x))) := by
  have hsum : ∑ e : ι → X, ∑ x : X, f (Function.update e k x) =
      (Fintype.card X : ℝ) * ∑ e : ι → X, f e := by
    rw [← (Equiv.funSplitAt k X).symm.sum_comp (fun e ↦ ∑ x : X, f (Function.update e k x)),
      ← (Equiv.funSplitAt k X).symm.sum_comp f, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [update_funSplitAt_symm]
    rw [sum_const, card_univ, nsmul_eq_mul, sum_comm]
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [fintypeAvg]
  rw [← mul_sum, ← mul_assoc, hsum]
  field_simp

/-- The `k`-th copy of a uniform vector in `ι → X` is uniform on `X`. -/
theorem fintypeAvg_apply (k : ι) (g : X → ℝ) :
    fintypeAvg (fun e : ι → X ↦ g (e k)) = fintypeAvg g := by
  rw [fintypeAvg_update k]
  simp only [Function.update_self]
  exact fintypeAvg_const _

/-- The vector that takes the coordinates in `J` from `e'` and the others from `e₀`. -/
def mergeOn (J : Finset ι) (e' e₀ : ι → X) : ι → X := fun i ↦ if i ∈ J then e' i else e₀ i

/-- Merging two independent uniform vectors along `J` gives a uniform vector. -/
theorem fintypeAvg_mergeOn (J : Finset ι) (G : (ι → X) → ℝ) :
    fintypeAvg (fun e₀ : ι → X ↦ fintypeAvg (fun e' : ι → X ↦ G (mergeOn J e' e₀))) =
      fintypeAvg G := by
  let ψ : Equiv.Perm ((ι → X) × (ι → X)) :=
    Function.Involutive.toPerm (fun p ↦ (mergeOn J p.2 p.1, mergeOn J p.1 p.2)) fun p ↦ by
      ext i <;> by_cases hi : i ∈ J <;> simp [mergeOn, hi]
  have hsum : ∑ e₀ : ι → X, ∑ e' : ι → X, G (mergeOn J e' e₀) =
      (Fintype.card (ι → X) : ℝ) * ∑ e, G e := by
    rw [← Fintype.sum_prod_type' (f := fun e₀ e' ↦ G (mergeOn J e' e₀))]
    have : ∑ p : (ι → X) × (ι → X), G (mergeOn J p.2 p.1) = ∑ p : (ι → X) × (ι → X), G p.1 :=
      Equiv.sum_comp ψ (fun p ↦ G p.1)
    rw [this, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum]
  have : (Fintype.card (ι → X) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [fintypeAvg]
  rw [← mul_sum, ← mul_assoc, hsum]
  field_simp

end Product

/-! ### The log-sum-exp maximal inequality -/

/-- If `D ≤ P/λ + Qλ` for every `λ > 0`, with `P, Q ≥ 0`, then `D ≤ 2 √(PQ)`. -/
theorem le_two_mul_sqrt_of_forall {D P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ l : ℝ, 0 < l → D ≤ P / l + Q * l) : D ≤ 2 * √(P * Q) := by
  rcases hP.eq_or_lt with rfl | hP'
  · rw [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hD
    push Not at hD
    have := h (D / (2 * Q + 1)) (by positivity)
    rw [zero_div, zero_add, mul_div_assoc', le_div_iff₀ (by positivity)] at this
    nlinarith
  rcases hQ.eq_or_lt with rfl | hQ'
  · rw [mul_zero, Real.sqrt_zero, mul_zero]
    by_contra hD
    push Not at hD
    have := h ((P + 1) / D) (by positivity)
    rw [zero_mul, add_zero, div_div_eq_mul_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  have hsP := Real.sqrt_pos.2 hP'
  have hsQ := Real.sqrt_pos.2 hQ'
  have := h (√P / √Q) (by positivity)
  refine this.trans_eq ?_
  rw [Real.sqrt_mul hP]
  have e1 : P = √P * √P := (Real.mul_self_sqrt hP).symm
  have e2 : Q = √Q * √Q := (Real.mul_self_sqrt hQ).symm
  have h1 : P / (√P / √Q) = √P * √Q := by
    rw [div_div_eq_mul_div, div_eq_iff hsP.ne']; nth_rewrite 1 [e1]; ring
  have h2 : Q * (√P / √Q) = √P * √Q := by
    rw [mul_div_assoc', div_eq_iff hsQ.ne']; nth_rewrite 1 [e2]; ring
  rw [h1, h2]; ring

/-- The log-sum-exp maximal inequality for averages over a finite type: if
`E exp(λ Wₖ) ≤ exp(A λ² s²)` for every `λ > 0` and every `k ≤ m`, then
`E maxₖ Wₖ ≤ 2 √A s √(log m)`. No independence is needed. -/
theorem fintypeAvg_sup'_le_of_mgf {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m : ℕ} [NeZero m]
    (W : Fin m → Ω → ℝ) {A s : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s)
    (h : ∀ l : ℝ, 0 < l → ∀ k, fintypeAvg (fun ω ↦ exp (l * W k ω)) ≤ exp (A * l ^ 2 * s ^ 2)) :
    fintypeAvg (fun ω ↦ univ.sup' univ_nonempty (fun k ↦ W k ω)) ≤ 2 * √A * s * √(Real.log m) := by
  set D := fintypeAvg (fun ω ↦ univ.sup' univ_nonempty (fun k ↦ W k ω)) with hD
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have key : ∀ l : ℝ, 0 < l → D ≤ Real.log m / l + A * s ^ 2 * l := by
    intro l hl
    have h1 : exp (l * D) ≤ m * exp (A * l ^ 2 * s ^ 2) := by
      calc exp (l * D) = exp (fintypeAvg (fun ω ↦ l * univ.sup' univ_nonempty
              (fun k ↦ W k ω))) := by rw [fintypeAvg_mul_left]
        _ ≤ fintypeAvg (fun ω ↦ exp (l * univ.sup' univ_nonempty (fun k ↦ W k ω))) :=
            exp_fintypeAvg_le _
        _ ≤ fintypeAvg (fun ω ↦ ∑ k, exp (l * W k ω)) := by
            refine fintypeAvg_mono fun ω ↦ ?_
            obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin m))
              (fun k ↦ W k ω)
            rw [hk]
            exact single_le_sum (f := fun k ↦ exp (l * W k ω)) (fun _ _ ↦ (exp_pos _).le)
              (mem_univ k)
        _ = ∑ k, fintypeAvg (fun ω ↦ exp (l * W k ω)) := fintypeAvg_sum _ _
        _ ≤ ∑ _k : Fin m, exp (A * l ^ 2 * s ^ 2) := sum_le_sum fun k _ ↦ h l hl k
        _ = m * exp (A * l ^ 2 * s ^ 2) := by simp
    have h2 : l * D ≤ Real.log m + A * l ^ 2 * s ^ 2 := by
      have := Real.log_le_log (exp_pos _) h1
      rwa [Real.log_exp, Real.log_mul hm.ne' (exp_pos _).ne', Real.log_exp] at this
    rw [div_add' _ _ _ hl.ne', le_div_iff₀ hl]
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have := le_two_mul_sqrt_of_forall (Real.log_nonneg hm1) (by positivity) key
  refine this.trans_eq ?_
  rw [Real.sqrt_mul (Real.log_nonneg hm1), Real.sqrt_mul hA, Real.sqrt_sq hs]
  ring

/-! ### Bernoulli averages -/

variable {n : ℕ}

theorem fintypeAvg_eq_rad (f : (Fin n → Bool) → ℝ) :
    fintypeAvg f = ((2 : ℝ) ^ n)⁻¹ * ∑ e, f e := by
  simp [fintypeAvg]

theorem finSupMean_eq_fintypeAvg {F : Finset (Fin n → ℝ)} (hF : F.Nonempty) :
    finSupMean (rademacherMeasure n) bernoulliProc F =
      fintypeAvg (fun e ↦ F.sup' hF (fun t ↦ bernoulliProc t e)) := by
  rw [finSupMean_rad_eq hF, fintypeAvg_eq_rad]

theorem fintypeAvg_bernoulliProc (t : Fin n → ℝ) : fintypeAvg (bernoulliProc t) = 0 := by
  rw [fintypeAvg_eq_rad, sum_bernoulliProc_eq_zero, mul_zero]

theorem fintypeAvg_sup'_eq_finSupMean_image {m : ℕ} [NeZero m] (t : Fin m → Fin n → ℝ) :
    fintypeAvg (fun e ↦ univ.sup' univ_nonempty (fun l ↦ bernoulliProc (t l) e)) =
      finSupMean (rademacherMeasure n) bernoulliProc (univ.image t) := by
  classical
  rw [finSupMean_eq_fintypeAvg (univ_nonempty.image t)]
  congr 1
  funext e
  rw [sup'_image]
  rfl

/-- `b` of a finite family of points is the average of the maximum. -/
theorem bernoulliB_range {m : ℕ} [NeZero m] (t : Fin m → Fin n → ℝ) :
    bernoulliB (Set.range t) =
      ENNReal.ofReal (fintypeAvg (fun e ↦ univ.sup' univ_nonempty
        (fun l ↦ bernoulliProc (t l) e))) := by
  classical
  have hcoe : ((univ.image t : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) = Set.range t := by
    simp
  rw [← hcoe, bernoulliB_coe_finset, fintypeAvg_sup'_eq_finSupMean_image]

/-- `‖t − s‖₂ ≤ σ` in squared form. -/
theorem sum_sq_sub_le_of_mem_lTwoBall {s t : Fin n → ℝ} {σ : ℝ} (h : s ∈ lTwoBall t σ) :
    ∑ i, (s i - t i) ^ 2 ≤ σ ^ 2 :=
  (Real.sqrt_le_iff.1 h).2

/-! ### The concentration and minoration hypotheses -/

/-- `S(e) = max_{t ∈ F} (aₜ + ∑ᵢ y_{t,i} εᵢ)`, the supremum of a shifted Bernoulli process over a
finite index set `F`, at the sign vector `e`. -/
noncomputable def bernoulliShiftedSup {τ : Type*} (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) (e : Fin n → Bool) : ℝ :=
  F.sup' hF fun t ↦ a t + bernoulliProc (y t) e

/-- The concentration of suprema of Bernoulli processes ([BL14], **Theorem 2.5**, p. 1176), in
sub-Gaussian Laplace-transform form, for the index sets `Fin n` with `L₁` independent of `n`:
for a finite nonempty family `F`, shifts `aₜ` and vectors `y_t` with `‖y_t‖₂ ≤ σ` on `F`, the
variable `S = max_{t ∈ F} (aₜ + ∑ᵢ y_{t,i} εᵢ)` satisfies `E exp(λ (S − E S)) ≤ exp(L₁ λ² σ²)`
for every real `λ`.

Recorded as a hypothesis here; it is proved with `L₁ = 8` as `bernoulliConcentration` in
`EmpiricalProcess.BernoulliProcess.SupConcentration`, and with `L₁ = 4` as
`bernoulliConcentration_four` in `EmpiricalProcess.BernoulliProcess.SupConcentrationLaplaceFour`.
[BL14] states the tail bound `P(|S − Med S| ≥ u) ≤ 4 exp(−u²/(16 σ²))`, citing
M. Talagrand (1988), An isoperimetric theorem on the cube and the Khintchine–Kahane
inequalities, *Proc. Amer. Math. Soc.* 104, 905–909, and M. Ledoux (2001), *The Concentration
of Measure Phenomenon*, AMS, Corollary 4.10 (`x ↦ max_t (aₜ + ⟨y_t, x⟩)` is convex and
`σ`-Lipschitz (Euclidean) on `[−1, 1]ⁿ`), together with its centered consequence
`P(|S − E S| ≥ u) ≤ 2 exp(−u²/(L σ²))` (the paper calls this tail constant `L₁`; here `L₁`
names the Laplace-transform constant).
A centered variable with such tails has a sub-Gaussian Laplace transform with a constant
depending only on `L` (see, e.g.,
R. Vershynin (2018), *High-Dimensional Probability*, Cambridge Univ. Press, Proposition 2.5.2).
The index family is an arbitrary type `τ` (a set `T ⊆ ℝⁿ` with shifts is the case `τ = ℝⁿ`).
For `σ = 0` all `y_t` vanish, `S` is constant and the bound is trivial. -/
def BernoulliConcentration (L₁ : ℝ) : Prop :=
  ∀ (n : ℕ) {τ : Type} (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ) (y : τ → Fin n → ℝ)
    (σ : ℝ), (∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) → ∀ l : ℝ,
      fintypeAvg (fun e ↦ exp (l * (bernoulliShiftedSup F hF a y e -
        fintypeAvg (bernoulliShiftedSup F hF a y))))
        ≤ exp (L₁ * l ^ 2 * σ ^ 2)

/-- The constant of `BernoulliConcentration` is positive: for one sign `ε` and `λ = 1` the
hypothesis reads `cosh 1 = E exp(ε) ≤ exp L₁`. -/
theorem BernoulliConcentration.pos {L₁ : ℝ} (hC : BernoulliConcentration L₁) : 0 < L₁ := by
  have h := hC 1 ({()} : Finset Unit) (singleton_nonempty _) (fun _ ↦ 0) (fun _ _ ↦ 1) 1
    (by simp) 1
  have hS : bernoulliShiftedSup ({()} : Finset Unit) (singleton_nonempty _) (fun _ ↦ 0)
      (fun _ _ ↦ 1) = fun e : Fin 1 → Bool ↦ boolSign (e 0) := by
    funext e; simp [bernoulliShiftedSup, bernoulliProc]
  rw [hS, fintypeAvg_apply 0 boolSign] at h
  have h0 : fintypeAvg boolSign = 0 := by simp [fintypeAvg]
  rw [h0, fintypeAvg_apply 0 (fun b ↦ exp (1 * (boolSign b - 0)))] at h
  simp only [fintypeAvg, Fintype.card_bool, Fintype.sum_bool, boolSign_true, boolSign_false,
    sub_zero, one_mul, one_pow, mul_one] at h
  have h1 : 2 < exp 1 := by linarith [add_one_lt_exp (one_ne_zero (α := ℝ))]
  have h2 : 0 < exp (-1) := exp_pos _
  have h3 : exp 0 < exp L₁ := by rw [exp_zero]; norm_num at h; linarith
  exact exp_lt_exp.1 h3

theorem BernoulliConcentration.nonneg {L₁ : ℝ} (hC : BernoulliConcentration L₁) : 0 ≤ L₁ :=
  hC.pos.le

/-- The Sudakov-type minoration for Bernoulli processes ([BL14], **Theorem 2.7**, p. 1176), for
the index sets `Fin n` with `L₃` independent of `n`: if `t₁, …, t_m ∈ ℝⁿ` (`m ≥ 1`) and
`a, b > 0` satisfy display (5), `‖tₗ − tₗ'‖₂ ≥ a` for `l ≠ l'` and `‖tₗ‖_∞ ≤ b`, then
`E max_{l ≤ m} ∑ᵢ t_{l,i} εᵢ ≥ min(a √log m, a²/b) / L₃`.

Recorded as a hypothesis here; it is proved with `L₃ = 20000` as `bernoulliSudakovMinoration`
in `EmpiricalProcess.BernoulliProcess.SudakovMinoration`. It is due to M. Talagrand (1993),
Regularity of infinitely divisible processes, *Ann. Probab.* 21, 362–432; see also M. Talagrand
(2005), *The Generic Chaining*, Springer, Theorem 4.2.4. It holds for a universal `L₃ > 0`. The
paper leaves `m ≥ 1` implicit (for `m = 0` there are no points). -/
def BernoulliSudakovMinoration (L₃ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < m → ∀ (t : Fin m → Fin n → ℝ) (a b : ℝ), 0 < a → 0 < b →
    (∀ l l', l ≠ l' → a ≤ lTwoDist (t l) (t l')) → (∀ l i, |t l i| ≤ b) →
      ENNReal.ofReal (min (a * √(Real.log m)) (a ^ 2 / b) / L₃) ≤ bernoulliB (Set.range t)

/-- The real form of `BernoulliSudakovMinoration`. -/
theorem BernoulliSudakovMinoration.le_fintypeAvg {L₃ : ℝ} (hS : BernoulliSudakovMinoration L₃)
    {m : ℕ} [NeZero m] (t : Fin m → Fin n → ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hsep : ∀ l l', l ≠ l' → a ≤ lTwoDist (t l) (t l'))
    (hinf : ∀ l i, |t l i| ≤ b) :
    min (a * √(Real.log m)) (a ^ 2 / b) / L₃ ≤
      fintypeAvg (fun e ↦ univ.sup' univ_nonempty (fun l ↦ bernoulliProc (t l) e)) := by
  have h := hS n m (Nat.pos_of_ne_zero (NeZero.ne m)) t a b ha hb hsep hinf
  rw [bernoulliB_range] at h
  refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h
  rw [fintypeAvg_sup'_eq_finSupMean_image]
  exact finSupMean_rad_nonneg _

/-! ### Proposition 2.6 -/

/-- **Proposition 2.6** of [BL14] (p. 1176; R. Latała (2008), On the boundedness of Bernoulli
processes over thin sets, *Electron. Commun. Probab.* 13, Corollary 1), for a deterministic
shift: if `Y¹, …, Y^m` are i.i.d. copies of the Bernoulli process `Y_t = ∑ᵢ y_{t,i} εᵢ` and
`‖y_t‖₂ ≤ σ` on the finite set `F`, then
`E max_{k ≤ m} max_{t ∈ F} (aₜ + Y^k_t) ≤ E max_{t ∈ F} (aₜ + Y¹_t) + 2 √L₁ σ √log m`. The
copies are the coordinates of a uniform `ē ∈ ({±1}ⁿ)^m`. Proved from `BernoulliConcentration`
by the log-sum-exp inequality, so `L₂ = 2 √L₁`; a process `Z` independent of the copies enters
as the shift `a` (`fintypeAvg_sup'_shiftedSup_le_of_indep`). The family `y` is indexed by an
arbitrary type. -/
theorem fintypeAvg_sup'_shiftedSup_le {L₁ : ℝ} (hC : BernoulliConcentration L₁)
    {τ : Type} (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (m : ℕ) [NeZero m] :
    fintypeAvg (fun ē : Fin m → Fin n → Bool ↦
        univ.sup' univ_nonempty (fun k ↦ bernoulliShiftedSup F hF a y (ē k))) ≤
      fintypeAvg (bernoulliShiftedSup F hF a y) + 2 * √L₁ * σ * √(Real.log m) := by
  set S := bernoulliShiftedSup F hF a y with hS
  set W : Fin m → (Fin m → Fin n → Bool) → ℝ := fun k ē ↦ S (ē k) - fintypeAvg S with hW
  have hpt : ∀ ē : Fin m → Fin n → Bool, univ.sup' univ_nonempty (fun k ↦ S (ē k)) =
      univ.sup' univ_nonempty (fun k ↦ W k ē) + fintypeAvg S := by
    intro ē
    rw [Finset.sup'_add]
    simp [hW]
  simp_rw [hpt]
  rw [fintypeAvg_add_const, add_comm]
  gcongr
  refine fintypeAvg_sup'_le_of_mgf W hC.nonneg hσ fun l _ k ↦ ?_
  have := fintypeAvg_apply k (fun e ↦ exp (l * (S e - fintypeAvg S)))
  simp only [hW]
  rw [this]
  exact hC n F hF a y σ hy l

/-- **Proposition 2.6** of [BL14] (p. 1176) with a process `Z` independent of the copies: `Z` is
a function of an independent uniform variable on a finite type `Ω`. -/
theorem fintypeAvg_sup'_shiftedSup_le_of_indep {L₁ : ℝ} (hC : BernoulliConcentration L₁)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {τ : Type} (F : Finset τ)
    (hF : F.Nonempty) (Z : Ω → τ → ℝ) (y : τ → Fin n → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) (m : ℕ) [NeZero m] :
    fintypeAvg (fun ω ↦ fintypeAvg (fun ē : Fin m → Fin n → Bool ↦
        univ.sup' univ_nonempty (fun k ↦ bernoulliShiftedSup F hF (Z ω) y (ē k)))) ≤
      fintypeAvg (fun ω ↦ fintypeAvg (bernoulliShiftedSup F hF (Z ω) y)) +
        2 * √L₁ * σ * √(Real.log m) := by
  rw [← fintypeAvg_add_const]
  exact fintypeAvg_mono fun ω ↦ fintypeAvg_sup'_shiftedSup_le hC F hF (Z ω) y hσ hy m

/-! ### Proposition 2.8 -/

theorem bernoulliShiftedSup_zero_sub (F : Finset (Fin n → ℝ)) (hF : F.Nonempty) (s : Fin n → ℝ)
    (e : Fin n → Bool) :
    bernoulliShiftedSup F hF (fun _ ↦ 0) (fun t ↦ t - s) e =
      F.sup' hF (fun t ↦ bernoulliProc t e) - bernoulliProc s e := by
  simp only [bernoulliShiftedSup, zero_add, bernoulliProc_sub]
  rw [sub_eq_add_neg, Finset.sup'_add]
  simp only [sub_eq_add_neg]

/-- **Proposition 2.8** of [BL14] (p. 1176) for finite sets, in real form: with `m ≥ 1` points
satisfying (5) and finite nonempty `Fₗ ⊆ B(tₗ, σ)`,
`min(a √log m, a²/b)/L₃ + minₗ b(Fₗ) ≤ b(⋃ₗ Fₗ) + 2 √L₁ σ √log m`. Proved from the
concentration hypothesis (Theorem 2.5) and the minoration hypothesis (Theorem 2.7), by the
argument of the Gaussian case: `max_{⋃ Fₗ} X ≥ maxₗ X_{tₗ} + minₗ E Yₗ − maxₗ (E Yₗ − Yₗ)`
with `Yₗ = max_{t ∈ Fₗ} X_{t − tₗ}`, and the last term is controlled by the log-sum-exp
inequality. -/
theorem finSupMean_biUnion_add_le {L₁ L₃ : ℝ} (hC : BernoulliConcentration L₁)
    (hS : BernoulliSudakovMinoration L₃) {m : ℕ} [NeZero m] (t : Fin m → Fin n → ℝ)
    {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 ≤ σ)
    (hsep : ∀ l l', l ≠ l' → a ≤ lTwoDist (t l) (t l')) (hinf : ∀ l i, |t l i| ≤ b)
    (F : Fin m → Finset (Fin n → ℝ)) (hFne : ∀ l, (F l).Nonempty)
    (hFball : ∀ l, (F l : Set (Fin n → ℝ)) ⊆ lTwoBall (t l) σ) :
    min (a * √(Real.log m)) (a ^ 2 / b) / L₃ +
        univ.inf' univ_nonempty (fun l ↦ finSupMean (rademacherMeasure n) bernoulliProc (F l))
      ≤ finSupMean (rademacherMeasure n) bernoulliProc (univ.biUnion F) +
        2 * √L₁ * σ * √(Real.log m) := by
  classical
  have hU : (univ.biUnion F).Nonempty :=
    (hFne ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩).mono (subset_biUnion_of_mem F (mem_univ _))
  set M : Fin m → (Fin n → Bool) → ℝ := fun l e ↦ (F l).sup' (hFne l) (fun s ↦ bernoulliProc s e)
    with hM
  set Y : Fin m → (Fin n → Bool) → ℝ :=
    fun l ↦ bernoulliShiftedSup (F l) (hFne l) (fun _ ↦ 0) (fun s ↦ s - t l) with hY
  set W : Fin m → (Fin n → Bool) → ℝ := fun l e ↦ fintypeAvg (Y l) - Y l e with hW
  have hYM : ∀ l e, Y l e = M l e - bernoulliProc (t l) e := fun l e ↦
    bernoulliShiftedSup_zero_sub _ _ _ _
  have hEY : ∀ l, fintypeAvg (Y l) = finSupMean (rademacherMeasure n) bernoulliProc (F l) := by
    intro l
    rw [finSupMean_eq_fintypeAvg (hFne l), show Y l = fun e ↦ M l e - bernoulliProc (t l) e from
      funext (hYM l), fintypeAvg_sub, fintypeAvg_bernoulliProc, sub_zero]
  set c := univ.inf' univ_nonempty
    (fun l ↦ finSupMean (rademacherMeasure n) bernoulliProc (F l)) with hc
  -- the pointwise inequality
  have hpt : ∀ e, univ.sup' univ_nonempty (fun l ↦ bernoulliProc (t l) e) + c -
      univ.sup' univ_nonempty (fun l ↦ W l e) ≤
      (univ.biUnion F).sup' hU (fun s ↦ bernoulliProc s e) := by
    intro e
    obtain ⟨l, -, hl⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin m))
      (fun l ↦ bernoulliProc (t l) e)
    rw [hl]
    have h1 : c ≤ fintypeAvg (Y l) := by rw [hEY]; exact inf'_le _ (mem_univ l)
    have h2 : W l e ≤ univ.sup' univ_nonempty (fun l ↦ W l e) := le_sup' (fun l ↦ W l e)
      (mem_univ l)
    have h3 : M l e ≤ (univ.biUnion F).sup' hU (fun s ↦ bernoulliProc s e) :=
      sup'_mono _ (subset_biUnion_of_mem F (mem_univ l)) (hFne l)
    have h4 : M l e = bernoulliProc (t l) e + fintypeAvg (Y l) - W l e := by
      show M l e = _ + _ - (fintypeAvg (Y l) - Y l e)
      rw [hYM]; ring
    linarith
  have hmin := hS.le_fintypeAvg t ha hb hsep hinf
  have hmax : fintypeAvg (fun e ↦ univ.sup' univ_nonempty (fun l ↦ W l e)) ≤
      2 * √L₁ * σ * √(Real.log m) := by
    refine fintypeAvg_sup'_le_of_mgf W hC.nonneg hσ fun r _ l ↦ ?_
    have h := hC n (F l) (hFne l) (fun _ ↦ 0) (fun s ↦ s - t l) σ
      (fun s hs ↦ sum_sq_sub_le_of_mem_lTwoBall (hFball l hs)) (-r)
    have he : ∀ e, r * W l e = -r * (Y l e - fintypeAvg (Y l)) := fun e ↦ by rw [hW]; ring
    simp_rw [he]
    refine h.trans_eq ?_
    ring_nf
  have havg := fintypeAvg_mono hpt
  rw [fintypeAvg_sub, fintypeAvg_add_const, ← finSupMean_eq_fintypeAvg hU] at havg
  linarith

/-- **Proposition 2.8** of [BL14] (p. 1176; Talagrand (2005), Proposition 4.2.2), proved from
the concentration hypothesis (Theorem 2.5, `BernoulliConcentration L₁`) and the minoration
hypothesis (Theorem 2.7, `BernoulliSudakovMinoration L₃`), with `L₄ = L₃` and `L₅ = 2 √L₁`.
This discharges the literature hypothesis `BernoulliMinorationBound` of
`exists_cover_bernoulliB_add_le` (Corollary 2.9) in terms of Theorems 2.5 and 2.7. The sets
`Hₗ` are arbitrary nonempty subsets of the balls, with `b` by the finite-subset convention. -/
theorem bernoulliMinorationBound_of_concentration_of_sudakov {L₁ L₃ : ℝ}
    (hC : BernoulliConcentration L₁)
    (hS : BernoulliSudakovMinoration L₃) (hL₃ : 0 < L₃) :
    BernoulliMinorationBound L₃ (2 * √L₁) := by
  classical
  intro n m hm t a b σ ha hb hσ hsep hinf H hHne hHball
  have : NeZero m := ⟨hm.ne'⟩
  set K := ENNReal.ofReal (min (a * √(Real.log m)) (a ^ 2 / b) / L₃) with hK
  set R := bernoulliB (⋃ l, H l) + ENNReal.ofReal (2 * √L₁ * σ * √(Real.log m)) with hR
  have hmin0 : 0 ≤ min (a * √(Real.log m)) (a ^ 2 / b) / L₃ :=
    div_nonneg (le_min (by positivity) (by positivity)) hL₃.le
  -- the finite stage, lifted to `ℝ≥0∞`
  have hfin : ∀ F : Fin m → Finset (Fin n → ℝ), (∀ l, (F l).Nonempty) →
      (∀ l, (F l : Set (Fin n → ℝ)) ⊆ H l) → ∀ l₀,
      (∀ l, finSupMean (rademacherMeasure n) bernoulliProc (F l₀) ≤
        finSupMean (rademacherMeasure n) bernoulliProc (F l)) →
      K + ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc (F l₀)) ≤ R := by
    intro F hFne hFH l₀ hl₀
    have h := finSupMean_biUnion_add_le hC hS t ha hb hσ.le hsep hinf F hFne
      fun l ↦ (hFH l).trans (hHball l)
    have hinf' : univ.inf' univ_nonempty
        (fun l ↦ finSupMean (rademacherMeasure n) bernoulliProc (F l)) =
        finSupMean (rademacherMeasure n) bernoulliProc (F l₀) :=
      le_antisymm (inf'_le _ (mem_univ l₀)) (le_inf' _ _ fun l _ ↦ hl₀ l)
    rw [hinf'] at h
    have hUH : ((univ.biUnion F : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ⊆ ⋃ l, H l := by
      intro x hx
      simp only [coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hx
      obtain ⟨l, hl⟩ := hx
      exact Set.mem_iUnion.2 ⟨l, hFH l hl⟩
    calc K + ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc (F l₀))
        = ENNReal.ofReal (min (a * √(Real.log m)) (a ^ 2 / b) / L₃ +
            finSupMean (rademacherMeasure n) bernoulliProc (F l₀)) :=
          (ENNReal.ofReal_add hmin0 (finSupMean_rad_nonneg _)).symm
      _ ≤ ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc (univ.biUnion F) +
            2 * √L₁ * σ * √(Real.log m)) := ENNReal.ofReal_le_ofReal h
      _ ≤ ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc (univ.biUnion F)) +
            ENNReal.ofReal (2 * √L₁ * σ * √(Real.log m)) := ENNReal.ofReal_add_le
      _ ≤ R := by
          rw [hR, ← bernoulliB_coe_finset]
          gcongr
          exact bernoulliB_mono hUH
  -- the trivial bound `K ≤ R`, from singletons
  have hKR : K ≤ R := by
    choose h hh using hHne
    obtain ⟨l₀, -, hl₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin m))
      (fun l ↦ finSupMean (rademacherMeasure n) bernoulliProc {h l})
    refine le_trans le_self_add (hfin (fun l ↦ {h l}) (fun _ ↦ singleton_nonempty _)
      (fun l ↦ by simpa using hh l) l₀ fun l ↦ ?_)
    rw [← hl₀]; exact inf'_le _ (mem_univ l)
  by_contra hlt
  push Not at hlt
  have hl : ∀ l, ∃ F : Finset (Fin n → ℝ), (F : Set (Fin n → ℝ)) ⊆ H l ∧
      R < K + ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc F) := by
    intro l
    have h1 : R < K + bernoulliB (H l) := hlt.trans_le (by gcongr; exact iInf_le _ l)
    have h2 : R - K < bernoulliB (H l) := ENNReal.sub_lt_of_lt_add hKR (by rwa [add_comm])
    obtain ⟨F, h3⟩ := lt_iSup_iff.1 h2
    obtain ⟨hF, h4⟩ := lt_iSup_iff.1 h3
    exact ⟨F, hF, ENNReal.lt_add_of_sub_lt_left (Or.inr ENNReal.ofReal_ne_top) h4⟩
  choose F hFH hFR using hl
  have hFne : ∀ l, (F l).Nonempty := by
    intro l
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := hFR l
    rw [hne] at this
    simp [finSupMean] at this
    exact absurd hKR (not_le.2 this)
  obtain ⟨l₀, -, hl₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin m))
    (fun l ↦ finSupMean (rademacherMeasure n) bernoulliProc (F l))
  have := hfin F hFne hFH l₀ fun l ↦ by rw [← hl₀]; exact inf'_le _ (mem_univ l)
  exact absurd (hFR l₀) (not_lt.2 this)

/-- **Corollary 2.9** of [BL14] (p. 1177) from the concentration and minoration hypotheses
(Theorems 2.5 and 2.7) alone, through `bernoulliMinorationBound_of_concentration_of_sudakov`, with
`L₆ = max(2, 2 L₃ (2 √L₁ + 2))`. -/
theorem exists_cover_bernoulliB_add_le_of_concentration_of_sudakov {L₁ L₃ : ℝ}
    (hC : BernoulliConcentration L₁) (hS : BernoulliSudakovMinoration L₃)
    (hL₃ : 0 < L₃) {T : Set (Fin n → ℝ)} {m : ℕ} (hm : 0 < m) {b σ : ℝ}
    (hb : ∀ t ∈ T, ∀ i, |t i| ≤ b) (hbσ : b * √(Real.log m) ≤ σ) :
    ∃ C : Fin (m - 1) → Set (Fin n → ℝ), (∀ k, C k ⊆ T) ∧
      (∀ k, lTwoDiam (C k) ≤ ENNReal.ofReal (max 2 (2 * L₃ * (2 * √L₁ + 2)) * σ)) ∧
      ∀ D ⊆ T \ ⋃ k, C k, D.Nonempty → lTwoDiam D ≤ ENNReal.ofReal σ →
        bernoulliB D + ENNReal.ofReal (σ * √(Real.log m)) ≤ bernoulliB T :=
  exists_cover_bernoulliB_add_le
    (bernoulliMinorationBound_of_concentration_of_sudakov hC hS hL₃) hL₃
    (by positivity) hm hb hbσ

/-! ### Proposition 2.10: auxiliary facts -/

theorem fintypeAvg_comm {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (f : Ω → Ω' → ℝ) :
    fintypeAvg (fun ω ↦ fintypeAvg (fun ω' ↦ f ω ω')) =
      fintypeAvg (fun ω' ↦ fintypeAvg (fun ω ↦ f ω ω')) := by
  simp only [fintypeAvg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem restrictCoords_sub (J : Finset (Fin n)) (s t : Fin n → ℝ) :
    restrictCoords J (s - t) = restrictCoords J s - restrictCoords J t := by
  funext i
  simp only [restrictCoords, Pi.sub_apply]
  split_ifs <;> simp

/-- Splitting the coordinates along `J`: `X_{v_J}(e) + X_{v_{Jᶜ}}(e₀) = X_v(e')`, where `e'` takes
the signs in `J` from `e` and the others from `e₀`. -/
theorem bernoulliProc_restrictCoords_add (J : Finset (Fin n)) (v : Fin n → ℝ)
    (e e₀ : Fin n → Bool) :
    bernoulliProc (restrictCoords J v) e + bernoulliProc (restrictCoords Jᶜ v) e₀ =
      bernoulliProc v (mergeOn J e e₀) := by
  simp only [bernoulliProc, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ J <;> simp [restrictCoords, mergeOn, hi]

/-- `‖v‖₂² = ‖v_J‖₂² + ‖v_{Jᶜ}‖₂²`. -/
theorem sum_sq_eq_restrictCoords_add (J : Finset (Fin n)) (v : Fin n → ℝ) :
    ∑ i, v i ^ 2 = ∑ i, restrictCoords J v i ^ 2 + ∑ i, restrictCoords Jᶜ v i ^ 2 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ J <;> simp [restrictCoords, hi]

/-- A set of bounded `ℓ^∞`-diameter has finite `b`. -/
theorem bernoulliB_ne_top_of_abs_sub_le {T : Set (Fin n → ℝ)} {t₀ : Fin n → ℝ} {b : ℝ}
    (h : ∀ t ∈ T, ∀ i, |t i - t₀ i| ≤ b) : bernoulliB T ≠ ⊤ := by
  have hsub : T ⊆ ((fun t ↦ t - t₀) '' T) + ({t₀} : Set (Fin n → ℝ)) := by
    intro t ht
    exact Set.mem_add.2 ⟨t - t₀, ⟨t, ht, rfl⟩, t₀, rfl, by simp⟩
  have h1 : lOneSup ((fun t ↦ t - t₀) '' T) ≤ ENNReal.ofReal (n * b) := by
    refine iSup₂_le fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨t, ht, rfl⟩ := hs
    calc lOne (t - t₀) = ∑ i, |t i - t₀ i| := rfl
      _ ≤ ∑ _i : Fin n, b := sum_le_sum fun i _ ↦ h t ht i
      _ = n * b := by simp
  have h2 : bernoulliB ({t₀} : Set (Fin n → ℝ)) ≠ ⊤ := by
    rw [← coe_singleton, bernoulliB_coe_finset]; exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top ?_ (bernoulliB_le_add hsub)
  exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((bernoulliB_le_lOneSup _).trans h1), h2⟩

/-- `E max_{t ∈ F} X_{(t − t₀)_J}` is `b` of the finite set `{t_J : t ∈ F}`. -/
theorem fintypeAvg_shiftedSup_restrictCoords (J : Finset (Fin n)) (t₀ : Fin n → ℝ)
    {F : Finset (Fin n → ℝ)} (hF : F.Nonempty) :
    fintypeAvg (bernoulliShiftedSup F hF (fun _ ↦ 0) (fun t ↦ restrictCoords J (t - t₀))) =
      finSupMean (rademacherMeasure n) bernoulliProc (F.image (restrictCoords J)) := by
  classical
  rw [finSupMean_eq_fintypeAvg (hF.image _)]
  have hpt : ∀ e, bernoulliShiftedSup F hF (fun _ ↦ 0) (fun t ↦ restrictCoords J (t - t₀)) e =
      (F.image (restrictCoords J)).sup' (hF.image _) (fun t ↦ bernoulliProc t e) -
        bernoulliProc (restrictCoords J t₀) e := by
    intro e
    simp only [bernoulliShiftedSup, zero_add, restrictCoords_sub, bernoulliProc_sub]
    rw [sup'_image, sub_eq_add_neg, Finset.sup'_add]
    simp only [Function.comp_apply, sub_eq_add_neg]
  rw [show bernoulliShiftedSup F hF (fun _ ↦ 0) (fun t ↦ restrictCoords J (t - t₀)) = _ from
      funext hpt,
    fintypeAvg_sub, fintypeAvg_bernoulliProc, sub_zero]

/-- From `x < b_J(A)` (with `A` nonempty and `b_J(A)` finite) to a finite nonempty `F ⊆ A`
with `x ≤ E max_{t ∈ F} X_{(t − t₀)_J}`. -/
theorem exists_finset_le_fintypeAvg_shiftedSup (J : Finset (Fin n)) (t₀ : Fin n → ℝ)
    {A : Set (Fin n → ℝ)} (hA : A.Nonempty) (hfin : bernoulliB (restrictCoords J '' A) ≠ ⊤)
    {x : ℝ} (hx : x < (bernoulliB (restrictCoords J '' A)).toReal) :
    ∃ F : Finset (Fin n → ℝ), ∃ hF : F.Nonempty, (F : Set (Fin n → ℝ)) ⊆ A ∧
      x ≤ fintypeAvg
        (bernoulliShiftedSup F hF (fun _ ↦ 0) (fun t ↦ restrictCoords J (t - t₀))) := by
  classical
  rcases lt_or_ge x 0 with hx0 | hx0
  · obtain ⟨a, ha⟩ := hA
    refine ⟨{a}, singleton_nonempty a, by simpa using ha, ?_⟩
    rw [fintypeAvg_shiftedSup_restrictCoords]
    exact hx0.le.trans (finSupMean_rad_nonneg _)
  have h1 : ENNReal.ofReal x < bernoulliB (restrictCoords J '' A) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hx0 hfin).2 hx
  obtain ⟨G, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hG, h3⟩ := lt_iSup_iff.1 h2
  have h4 : x < finSupMean (rademacherMeasure n) bernoulliProc G :=
    (ENNReal.ofReal_lt_ofReal_iff'.1 h3).1
  obtain ⟨F, hFA, hFG⟩ := Finset.subset_set_image_iff.1 hG
  have hGne : G.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    simp [hne, finSupMean] at h4
    linarith
  have hFne : F.Nonempty := by
    rw [← hFG] at hGne; exact hGne.of_image
  refine ⟨F, hFne, hFA, ?_⟩
  rw [fintypeAvg_shiftedSup_restrictCoords, hFG]
  exact h4.le

/-! ### Proposition 2.10: the random greedy points -/

section RandomGreedy

variable (T : Set (Fin n → ℝ)) (J : Finset (Fin n)) (t₀ : Fin n → ℝ) (σ x : ℝ)

/-- A finite nonempty `F` outside the balls `B(y, σ)`, `y ∈ L`, with
`E max_{t ∈ F} ∑_{i ∈ J} (tᵢ − t₀ᵢ) εᵢ ≥ x` (proof of Proposition 2.10 of [BL14]). -/
def IsGreedyCandidate (L : List (Fin n → ℝ)) (F : Finset (Fin n → ℝ)) : Prop :=
  ∃ hF : F.Nonempty, (F : Set (Fin n → ℝ)) ⊆ remSet T σ L ∧
    x ≤ fintypeAvg (bernoulliShiftedSup F hF (fun _ ↦ 0) (fun t ↦ restrictCoords J (t - t₀)))

open Classical in
/-- A candidate set if one exists, and `{t₀}` otherwise. -/
noncomputable def greedySet (L : List (Fin n → ℝ)) : Finset (Fin n → ℝ) :=
  if h : ∃ F, IsGreedyCandidate T J t₀ σ x L F then h.choose else {t₀}

theorem greedySet_nonempty (L : List (Fin n → ℝ)) : (greedySet T J t₀ σ x L).Nonempty := by
  unfold greedySet
  split_ifs with h
  · exact h.choose_spec.1
  · exact singleton_nonempty _

theorem greedySet_spec {L : List (Fin n → ℝ)} (h : ∃ F, IsGreedyCandidate T J t₀ σ x L F) :
    IsGreedyCandidate T J t₀ σ x L (greedySet T J t₀ σ x L) := by
  unfold greedySet
  split_ifs
  exact Exists.choose_spec _

theorem greedySet_subset (ht₀ : t₀ ∈ T) (L : List (Fin n → ℝ)) :
    (greedySet T J t₀ σ x L : Set (Fin n → ℝ)) ⊆ T := by
  unfold greedySet
  split_ifs with h
  · exact h.choose_spec.2.1.trans (remSet_subset T σ L)
  · simpa using ht₀

/-- The point of `greedySet L` maximizing `∑_{i ∈ J} (tᵢ − t₀ᵢ) εᵢ` at the signs `e`. -/
noncomputable def greedyPoint (L : List (Fin n → ℝ)) (e : Fin n → Bool) : Fin n → ℝ :=
  (exists_mem_eq_sup' (greedySet_nonempty T J t₀ σ x L)
    (fun t ↦ (0 : ℝ) + bernoulliProc (restrictCoords J (t - t₀)) e)).choose

theorem greedyPoint_mem (L : List (Fin n → ℝ)) (e : Fin n → Bool) :
    greedyPoint T J t₀ σ x L e ∈ greedySet T J t₀ σ x L :=
  (exists_mem_eq_sup' (greedySet_nonempty T J t₀ σ x L)
    (fun t ↦ (0 : ℝ) + bernoulliProc (restrictCoords J (t - t₀)) e)).choose_spec.1

theorem bernoulliShiftedSup_greedySet (L : List (Fin n → ℝ)) (e : Fin n → Bool) :
    bernoulliShiftedSup (greedySet T J t₀ σ x L) (greedySet_nonempty T J t₀ σ x L) (fun _ ↦ 0)
        (fun t ↦ restrictCoords J (t - t₀)) e =
      bernoulliProc (restrictCoords J (greedyPoint T J t₀ σ x L e - t₀)) e := by
  have := (exists_mem_eq_sup' (greedySet_nonempty T J t₀ σ x L)
    (fun t ↦ (0 : ℝ) + bernoulliProc (restrictCoords J (t - t₀)) e)).choose_spec.2
  rw [bernoulliShiftedSup, this, zero_add]
  rfl

variable {m : ℕ}

/-- The `k`-th copy of the signs, for `k < m`, and a fixed sign vector otherwise. -/
def copyAt (ē : Fin m → Fin n → Bool) (k : ℕ) : Fin n → Bool :=
  if h : k < m then ē ⟨k, h⟩ else fun _ ↦ true

/-- The list `[t₁, …, t_k]` of the first `k` random greedy points; `t_{k+1}` depends only on the
copies `ē₁, …, ē_{k+1}`. -/
noncomputable def greedyPoints (ē : Fin m → Fin n → Bool) : ℕ → List (Fin n → ℝ)
  | 0 => []
  | k + 1 => greedyPoints ē k ++ [greedyPoint T J t₀ σ x (greedyPoints ē k) (copyAt ē k)]

theorem mem_greedyPoints {ē : Fin m → Fin n → Bool} {k : ℕ} {y : Fin n → ℝ} :
    y ∈ greedyPoints T J t₀ σ x ē k ↔
      ∃ l < k, y = greedyPoint T J t₀ σ x (greedyPoints T J t₀ σ x ē l) (copyAt ē l) := by
  induction k with
  | zero => simp [greedyPoints]
  | succ k ih =>
    simp only [greedyPoints, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨l, hl, rfl⟩ | rfl)
      · exact ⟨l, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · exact Or.inl ⟨l, hl, rfl⟩
      · exact Or.inr rfl

theorem length_greedyPoints (ē : Fin m → Fin n → Bool) (k : ℕ) :
    (greedyPoints T J t₀ σ x ē k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [greedyPoints, ih]

theorem greedyPoints_subset (ht₀ : t₀ ∈ T) (ē : Fin m → Fin n → Bool) (k : ℕ) :
    ∀ y ∈ greedyPoints T J t₀ σ x ē k, y ∈ T := by
  intro y hy
  obtain ⟨l, -, rfl⟩ := (mem_greedyPoints T J t₀ σ x).1 hy
  exact greedySet_subset T J t₀ σ x ht₀ _ (greedyPoint_mem T J t₀ σ x _ _)

/-- The first `k` greedy points depend only on the first `k` copies. -/
theorem greedyPoints_congr {ē ē' : Fin m → Fin n → Bool} {k : ℕ}
    (h : ∀ j : Fin m, (j : ℕ) < k → ē j = ē' j) :
    greedyPoints T J t₀ σ x ē k = greedyPoints T J t₀ σ x ē' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : copyAt ē k = copyAt ē' k := by
      unfold copyAt
      split_ifs with hkm
      · exact h ⟨k, hkm⟩ (by simp)
      · rfl
    simp only [greedyPoints, ih fun j hj ↦ h j (by omega), hk]

theorem greedyPoints_update (ē : Fin m → Fin n → Bool) (k : Fin m) (e : Fin n → Bool) :
    greedyPoints T J t₀ σ x (Function.update ē k e) k = greedyPoints T J t₀ σ x ē k :=
  greedyPoints_congr T J t₀ σ x fun j hj ↦
    Function.update_of_ne (fun h ↦ by rw [h] at hj; exact lt_irrefl _ hj) _ _

end RandomGreedy

/-! ### Proposition 2.10 -/

/-- **Proposition 2.10** of [BL14] (pp. 1177–1178), proved from the concentration hypothesis
(Theorem 2.5, `BernoulliConcentration L₁`) and the minoration hypothesis (Theorem 2.7,
`BernoulliSudakovMinoration L₃`), with `L₇ = max(4 √L₁ + 1, 1/L₃)`. Let `m ≥ 1`, `b, c, σ > 0`,
`λ ≥ 1` with `b √log m ≤ λ σ`, `J ⊆ {1, …, n}`, and let `T ⊆ ℝⁿ` be nonempty with
`d_J(t, s) = ‖t_J − s_J‖₂ ≤ c` and `‖t − s‖_∞ ≤ b` for `t, s ∈ T` (display (6)). Then there are
`t₁, …, t_m ∈ T` such that either `T ⊆ ⋃ₗ B(tₗ, σ)` or (display (7))
`b_J(T \ ⋃ₗ B(tₗ, σ)) ≤ b(T) − (σ/(4 λ L₃) − L₇ c) √log m`.
Here `B(t, σ)` is the closed `ℓ²` ball, `b_J(A) = b({t_J : t ∈ A})` with `t_J` the vector with
the coordinates outside `J` set to `0`, and both sides are real numbers: `b(T)` is finite since
`T` has bounded `ℓ^∞`-diameter (`bernoulliB_ne_top_of_abs_sub_le`).

The proof follows the paper: the random greedy points `t_k` are chosen from `T` minus the balls
around the previous points, using the `k`-th independent copy of the signs on `J`; Proposition
2.6 bounds the expected maximum from above, Theorem 2.7 (applied to the coordinates outside `J`,
which are `σ/2`-separated) and the concentration of the `J`-parts bound it from below. Two
details differ from the paper. Each random point is an exact maximizer over a finite candidate
set (which makes `T` arbitrary, with `b` by the finite-subset convention, and removes the slack
`c √log m` of the paper's choice), and the paper's infimum `α` over all `t₁, …, t_m` is
replaced by a proof by contradiction.

Deviations: `T` must be nonempty (the paper leaves it implicit; for empty `T` there are no
points `tₗ ∈ T`), `J` may be empty, and the constant `L₇` is explicit. -/
theorem exists_bernoulliB_restrictCoords_sdiff_le {L₁ L₃ : ℝ} (hC : BernoulliConcentration L₁)
    (hS : BernoulliSudakovMinoration L₃) (hL₃ : 0 < L₃)
    {T : Set (Fin n → ℝ)} (hT : T.Nonempty) (J : Finset (Fin n)) {m : ℕ} (hm : 0 < m)
    {b c σ lam : ℝ} (hb : 0 < b) (hc : 0 < c) (hσ : 0 < σ) (hlam : 1 ≤ lam)
    (hbσ : b * √(Real.log m) ≤ lam * σ)
    (hJ : ∀ t ∈ T, ∀ s ∈ T, lTwoDist (restrictCoords J t) (restrictCoords J s) ≤ c)
    (hinf : ∀ t ∈ T, ∀ s ∈ T, ∀ i, |t i - s i| ≤ b) :
    ∃ p : Fin m → Fin n → ℝ, (∀ l, p l ∈ T) ∧ (T ⊆ ⋃ l, lTwoBall (p l) σ ∨
      (bernoulliB (restrictCoords J '' (T \ ⋃ l, lTwoBall (p l) σ))).toReal ≤
        (bernoulliB T).toReal -
          (σ / (4 * lam * L₃) - max (4 * √L₁ + 1) L₃⁻¹ * c) * √(Real.log m)) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨t₀, ht₀⟩ := hT
  set L₇ := max (4 * √L₁ + 1) L₃⁻¹ with hL₇
  set D := σ / (4 * lam * L₃) - L₇ * c with hD
  set lg := √(Real.log m) with hlg
  set β := (bernoulliB T).toReal with hβ
  set x := β - D * lg with hx
  have hTfin : bernoulliB T ≠ ⊤ :=
    bernoulliB_ne_top_of_abs_sub_le (fun t ht i ↦ hinf t ht t₀ ht₀ i)
  have hJle : ∀ A ⊆ T, (bernoulliB (restrictCoords J '' A)).toReal ≤ β := fun A hA ↦
    ENNReal.toReal_mono hTfin ((bernoulliB_restrictCoords_le J A).trans (bernoulliB_mono hA))
  have hJfin : ∀ A ⊆ T, bernoulliB (restrictCoords J '' A) ≠ ⊤ := fun A hA ↦
    ne_top_of_le_ne_top hTfin ((bernoulliB_restrictCoords_le J A).trans (bernoulliB_mono hA))
  -- the trivial case `D √log m ≤ 0`
  by_cases hDpos : D * lg ≤ 0
  · refine ⟨fun _ ↦ t₀, fun _ ↦ ht₀, Or.inr ?_⟩
    exact (hJle _ Set.sdiff_subset).trans (by linarith)
  push Not at hDpos
  have hlg0 : 0 ≤ lg := Real.sqrt_nonneg _
  have hlgpos : 0 < lg := by
    rcases hlg0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hDpos; exact absurd hDpos (lt_irrefl 0)
    · exact h
  have hDp : 0 < D := pos_of_mul_pos_left hDpos hlg0
  have hL₇₃ : 1 ≤ L₇ * L₃ := by
    have h1 : L₃⁻¹ ≤ L₇ := le_max_right _ _
    calc (1 : ℝ) = L₃⁻¹ * L₃ := (inv_mul_cancel₀ hL₃.ne').symm
      _ ≤ L₇ * L₃ := mul_le_mul_of_nonneg_right h1 hL₃.le
  have hσc : 2 * c ≤ σ := by
    have h1 : L₇ * c < σ / (4 * lam * L₃) := by linarith
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : 1 ≤ L₇ * L₃ * lam := by nlinarith
    nlinarith
  by_contra H
  push Not at H
  -- every list of fewer than `m` points of `T` has a candidate set
  have hgood : ∀ L : List (Fin n → ℝ), (∀ y ∈ L, y ∈ T) → L.length < m →
      ∃ F, IsGreedyCandidate T J t₀ σ x L F := by
    intro L hLT hLm
    set p : Fin m → Fin n → ℝ := fun l ↦ L.getD l t₀ with hp
    have hpT : ∀ l, p l ∈ T := by
      intro l
      simp only [hp, List.getD_eq_getElem?_getD]
      cases h : L[(l : ℕ)]? with
      | none => exact ht₀
      | some y => exact hLT y (List.mem_of_getElem? h)
    obtain ⟨hcov, hlt⟩ := H p hpT
    set A := T \ ⋃ l, lTwoBall (p l) σ with hA
    have hAR : A ⊆ remSet T σ L := by
      rintro s ⟨hsT, hsU⟩
      refine ⟨hsT, fun y hy ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have hpi : p ⟨i, hi.trans hLm⟩ = L[i] := by
        simp only [hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have : s ∉ lTwoBall (p ⟨i, hi.trans hLm⟩) σ := fun hs ↦ hsU (Set.mem_iUnion.2 ⟨_, hs⟩)
      rw [hpi] at this
      simpa [lTwoBall] using this
    have hAne : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, hA, Set.sdiff_eq_empty] at h
      exact hcov h
    obtain ⟨F, hF, hFA, hFx⟩ :=
      exists_finset_le_fintypeAvg_shiftedSup J t₀ hAne (hJfin A Set.sdiff_subset) hlt
    exact ⟨F, hF, hFA.trans hAR, hFx⟩
  -- the random greedy points
  set P := greedyPoints T J t₀ σ x (m := m) with hP
  set tp : (Fin m → Fin n → Bool) → Fin m → Fin n → ℝ :=
    fun ē k ↦ greedyPoint T J t₀ σ x (P ē k) (ē k) with htp
  have hcopy : ∀ (ē : Fin m → Fin n → Bool) (k : Fin m), copyAt ē k = ē k := fun ē k ↦ by
    simp [copyAt]
  have hspec : ∀ ē (k : Fin m), IsGreedyCandidate T J t₀ σ x (P ē k)
      (greedySet T J t₀ σ x (P ē k)) := fun ē k ↦
    greedySet_spec T J t₀ σ x (hgood _ (greedyPoints_subset T J t₀ σ x ht₀ ē k)
      (by rw [length_greedyPoints]; exact k.2))
  have htpT : ∀ ē k, tp ē k ∈ T := fun ē k ↦
    greedySet_subset T J t₀ σ x ht₀ _ (greedyPoint_mem T J t₀ σ x _ _)
  have hsep_pts : ∀ ē (k k' : Fin m), k' < k → σ < lTwoDist (tp ē k) (tp ē k') := by
    intro ē k k' hkk'
    have hmem : tp ē k' ∈ P ē k :=
      (mem_greedyPoints T J t₀ σ x).2 ⟨k', hkk', by rw [hcopy]⟩
    exact ((hspec ē k).choose_spec.1 (greedyPoint_mem T J t₀ σ x _ _)).2 _ hmem
  -- the `J`-parts are bounded by `c`
  set y : (Fin n → ℝ) → Fin n → ℝ := fun t ↦ restrictCoords J (t - t₀) with hy
  have hyc : ∀ t ∈ T, ∑ i, y t i ^ 2 ≤ c ^ 2 := by
    intro t ht
    have h := (Real.sqrt_le_iff.1 (hJ t ht t₀ ht₀)).2
    simpa [hy, restrictCoords_sub] using h
  -- the finite set of all values of the random points
  set 𝔽 := (univ : Finset (Fin m × (Fin m → Fin n → Bool))).image (fun q ↦ tp q.2 q.1)
    with h𝔽
  have htp𝔽 : ∀ ē k, tp ē k ∈ 𝔽 := fun ē k ↦ mem_image.2 ⟨(k, ē), mem_univ _, rfl⟩
  have h𝔽ne : 𝔽.Nonempty := ⟨_, htp𝔽 (fun _ _ ↦ true) ⟨0, hm⟩⟩
  have h𝔽T : (𝔽 : Set (Fin n → ℝ)) ⊆ T := by
    intro t ht
    obtain ⟨q, -, rfl⟩ := mem_image.1 ht
    exact htpT _ _
  set Z : (Fin n → Bool) → (Fin n → ℝ) → ℝ :=
    fun e₀ t ↦ bernoulliProc (restrictCoords Jᶜ (t - t₀)) e₀ with hZ
  -- the upper bound: Proposition 2.6 and the merging of signs
  have hU := fintypeAvg_sup'_shiftedSup_le_of_indep hC 𝔽 h𝔽ne Z y hc.le
    (fun t ht ↦ hyc t (h𝔽T ht)) m
  have hmerge : fintypeAvg (fun e₀ ↦ fintypeAvg (bernoulliShiftedSup 𝔽 h𝔽ne (Z e₀) y)) ≤ β := by
    have hpt : ∀ e₀ e, bernoulliShiftedSup 𝔽 h𝔽ne (Z e₀) y e =
        𝔽.sup' h𝔽ne (fun t ↦ bernoulliProc t (mergeOn J e e₀)) -
          bernoulliProc t₀ (mergeOn J e e₀) := by
      intro e₀ e
      show 𝔽.sup' h𝔽ne (fun t ↦ Z e₀ t + bernoulliProc (y t) e) = _
      rw [sub_eq_add_neg, Finset.sup'_add]
      congr 1
      funext t
      show bernoulliProc (restrictCoords Jᶜ (t - t₀)) e₀ +
        bernoulliProc (restrictCoords J (t - t₀)) e = _
      rw [add_comm, bernoulliProc_restrictCoords_add, bernoulliProc_sub, sub_eq_add_neg]
    have hpt' : ∀ e₀, bernoulliShiftedSup 𝔽 h𝔽ne (Z e₀) y = fun e ↦
        𝔽.sup' h𝔽ne (fun t ↦ bernoulliProc t (mergeOn J e e₀)) -
          bernoulliProc t₀ (mergeOn J e e₀) := fun e₀ ↦ funext (hpt e₀)
    simp_rw [hpt']
    rw [fintypeAvg_mergeOn J (fun u ↦ 𝔽.sup' h𝔽ne (fun t ↦ bernoulliProc t u) -
      bernoulliProc t₀ u), fintypeAvg_sub, fintypeAvg_bernoulliProc, sub_zero,
      ← finSupMean_eq_fintypeAvg h𝔽ne]
    refine (ENNReal.ofReal_le_iff_le_toReal hTfin).1 ?_
    rw [← bernoulliB_coe_finset]
    exact bernoulliB_mono h𝔽T
  -- the `J`-parts of the random points and their concentration
  set Sk : (Fin m → Fin n → Bool) → Fin m → (Fin n → Bool) → ℝ := fun ē k ↦
    bernoulliShiftedSup (greedySet T J t₀ σ x (P ē k)) (greedySet_nonempty T J t₀ σ x _)
      (fun _ ↦ 0) y
    with hSk
  set W : Fin m → (Fin m → Fin n → Bool) → ℝ :=
    fun k ē ↦ fintypeAvg (Sk ē k) - Sk ē k (ē k) with hW
  have hEk : ∀ ē k, x ≤ fintypeAvg (Sk ē k) := fun ē k ↦ (hspec ē k).choose_spec.2
  have hSkV : ∀ ē k, Sk ē k (ē k) = bernoulliProc (y (tp ē k)) (ē k) := fun ē k ↦
    bernoulliShiftedSup_greedySet T J t₀ σ x _ _
  have hWmgf : ∀ l : ℝ, 0 < l → ∀ k, fintypeAvg (fun ē ↦ exp (l * W k ē)) ≤
      exp (L₁ * l ^ 2 * c ^ 2) := by
    intro l _ k
    rw [fintypeAvg_update k]
    calc _ ≤ fintypeAvg (fun _ : Fin m → Fin n → Bool ↦ exp (L₁ * l ^ 2 * c ^ 2)) := by
          refine fintypeAvg_mono fun ē ↦ ?_
          have hupd : ∀ e : Fin n → Bool, W k (Function.update ē k e) =
              -(Sk ē k e - fintypeAvg (Sk ē k)) := by
            intro e
            have hP' : P (Function.update ē k e) k = P ē k := greedyPoints_update T J t₀ σ x ē k e
            simp only [hW, hSk, Function.update_self]
            rw [hP']
            ring
          simp_rw [hupd, mul_neg, ← neg_mul]
          refine (hC n _ _ (fun _ ↦ 0) y c (fun t ht ↦ hyc t
            (greedySet_subset T J t₀ σ x ht₀ _ ht)) (-l)).trans_eq ?_
          ring_nf
      _ = _ := fintypeAvg_const _
  have hmaxW := fintypeAvg_sup'_le_of_mgf W hC.nonneg hc.le hWmgf
  -- Theorem 2.7 for the parts outside `J`
  have hZmin : ∀ ē, σ * lg / (4 * lam * L₃) ≤ fintypeAvg (fun e₀ ↦
      univ.sup' univ_nonempty (fun k ↦ Z e₀ (tp ē k))) := by
    intro ē
    set u : Fin m → Fin n → ℝ := fun k ↦ restrictCoords Jᶜ (tp ē k - t₀) with hu
    have hsepu : ∀ k k', k ≠ k' → σ / 2 ≤ lTwoDist (u k) (u k') := by
      have key : ∀ k k' : Fin m, k' < k → σ / 2 ≤ lTwoDist (u k) (u k') := by
        intro k k' hkk'
        have h1 := hsep_pts ē k k' hkk'
        have h2 : σ ^ 2 < ∑ i, (tp ē k i - tp ē k' i) ^ 2 := by
          have := (Real.lt_sqrt hσ.le).1 h1
          simpa [lTwoDist] using this
        have h3 := (Real.sqrt_le_iff.1 (hJ _ (htpT ē k) _ (htpT ē k'))).2
        have h4 := sum_sq_eq_restrictCoords_add J (tp ē k - tp ē k')
        have h5 : ∑ i, (u k i - u k' i) ^ 2 = ∑ i, restrictCoords Jᶜ (tp ē k - tp ē k') i ^ 2 := by
          refine sum_congr rfl fun i _ ↦ ?_
          simp only [hu, restrictCoords_sub, Pi.sub_apply]
          ring
        have h6 : ∑ i, restrictCoords J (tp ē k - tp ē k') i ^ 2 =
            ∑ i, (restrictCoords J (tp ē k) i - restrictCoords J (tp ē k') i) ^ 2 := by
          simp [restrictCoords_sub]
        refine Real.le_sqrt_of_sq_le ?_
        simp only [Pi.sub_apply] at h4
        nlinarith
      intro k k' hne
      rcases lt_or_gt_of_ne hne with h | h
      · rw [lTwoDist_comm]; exact key k' k h
      · exact key k k' h
    have hinfu : ∀ k i, |u k i| ≤ b := by
      intro k i
      simp only [hu, restrictCoords]
      split_ifs
      · exact hinf _ (htpT ē k) _ ht₀ i
      · simp [hb.le]
    have h := hS.le_fintypeAvg u (by positivity) hb hsepu hinfu
    have hcmp : σ * lg / (4 * lam * L₃) ≤ min (σ / 2 * lg) ((σ / 2) ^ 2 / b) / L₃ := by
      rw [show σ * lg / (4 * lam * L₃) = σ * lg / (4 * lam) / L₃ by field_simp]
      refine div_le_div_of_nonneg_right (le_min ?_ ?_) hL₃.le
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hσ.le hlg0) (sub_nonneg.2 hlam)]
      · rw [div_le_div_iff₀ (by positivity) hb]
        nlinarith [mul_le_mul_of_nonneg_left hbσ hσ.le]
    exact hcmp.trans (h.trans_eq rfl)
  -- the pointwise lower bound
  have hpt : ∀ e₀ ē, univ.sup' univ_nonempty (fun k ↦ Z e₀ (tp ē k)) + x -
      univ.sup' univ_nonempty (fun k ↦ W k ē) ≤
      univ.sup' univ_nonempty (fun k ↦ bernoulliShiftedSup 𝔽 h𝔽ne (Z e₀) y (ē k)) := by
    intro e₀ ē
    obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin m))
      (fun k ↦ Z e₀ (tp ē k))
    rw [hk]
    have h1 : Z e₀ (tp ē k) + bernoulliProc (y (tp ē k)) (ē k) ≤
        bernoulliShiftedSup 𝔽 h𝔽ne (Z e₀) y (ē k) :=
      le_sup' (fun t ↦ Z e₀ t + bernoulliProc (y t) (ē k)) (htp𝔽 ē k)
    have h2 : W k ē ≤ univ.sup' univ_nonempty (fun k ↦ W k ē) :=
      le_sup' (fun k ↦ W k ē) (mem_univ k)
    have h3 : bernoulliShiftedSup 𝔽 h𝔽ne (Z e₀) y (ē k) ≤
        univ.sup' univ_nonempty (fun k ↦ bernoulliShiftedSup 𝔽 h𝔽ne (Z e₀) y (ē k)) :=
      le_sup' (fun k ↦ bernoulliShiftedSup 𝔽 h𝔽ne (Z e₀) y (ē k)) (mem_univ k)
    have h4 : W k ē = fintypeAvg (Sk ē k) - bernoulliProc (y (tp ē k)) (ē k) := by
      rw [← hSkV]
    have h5 := hEk ē k
    linarith
  -- averaging
  have havg := fintypeAvg_mono fun e₀ ↦ fintypeAvg_mono (hpt e₀)
  have hlow : σ * lg / (4 * lam * L₃) + x - 2 * √L₁ * c * lg ≤
      fintypeAvg (fun e₀ ↦ fintypeAvg (fun ē ↦ univ.sup' univ_nonempty
        (fun k ↦ Z e₀ (tp ē k)) + x - univ.sup' univ_nonempty (fun k ↦ W k ē))) := by
    simp_rw [fintypeAvg_sub, fintypeAvg_add_const]
    rw [fintypeAvg_const, fintypeAvg_comm]
    have : σ * lg / (4 * lam * L₃) ≤ fintypeAvg (fun ē ↦ fintypeAvg (fun e₀ ↦
        univ.sup' univ_nonempty (fun k ↦ Z e₀ (tp ē k)))) := by
      rw [← fintypeAvg_const (Ω := Fin m → Fin n → Bool) (σ * lg / (4 * lam * L₃))]
      exact fintypeAvg_mono hZmin
    linarith
  have hfinal := hlow.trans (havg.trans (hU.trans (add_le_add_left hmerge _)))
  have hL₇' : 4 * √L₁ + 1 ≤ L₇ := le_max_left _ _
  have : σ * lg / (4 * lam * L₃) = σ / (4 * lam * L₃) * lg := by ring
  rw [this, hx, hD] at hfinal
  nlinarith [mul_pos hc hlgpos]

/-! ### Non-vacuity examples

The hypothesis `BernoulliConcentration 8` is proved in
`EmpiricalProcess.BernoulliProcess.SupConcentration`, which also gives unconditional examples
(`BernoulliConcentration 4` is `bernoulliConcentration_four`).
`BernoulliSudakovMinoration 20000` is proved in
`EmpiricalProcess.BernoulliProcess.SudakovMinoration`, which also gives unconditional examples. The
examples below discharge all remaining hypotheses on concrete data and derive non-trivial
conclusions from the two hypotheses. -/

/-- The average over one Bernoulli sign: `E g(ε) = (g(1) + g(−1))/2`. -/
theorem fintypeAvg_fin_one (g : Bool → ℝ) :
    fintypeAvg (fun e : Fin 1 → Bool ↦ g (e 0)) = (g true + g false) / 2 := by
  rw [fintypeAvg_apply 0 g]
  simp [fintypeAvg]
  ring

/-- Proposition 2.6 with one coordinate, the singleton family `y = 1`, no shift and `m = 2`:
since `E max(ε₁, ε₂) = 1/2` and `E ε = 0`, it gives `1/2 ≤ 2 √L₁ √log 2`. -/
example {L₁ : ℝ} (hC : BernoulliConcentration L₁) : (1 : ℝ) / 2 ≤ 2 * √L₁ * √(Real.log 2) := by
  have h := fintypeAvg_sup'_shiftedSup_le hC ({()} : Finset Unit) (singleton_nonempty _)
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

/-- Proposition 2.8 with one coordinate, the points `0` and `2`, `a = b = 2`, `σ = 0` and
`Fₗ = {tₗ}`: it gives `min(2 √log 2, 2)/L₃ ≤ b({0, 2}) = 1`. -/
example {L₁ L₃ : ℝ} (hC : BernoulliConcentration L₁) (hS : BernoulliSudakovMinoration L₃) :
    min (2 * √(Real.log 2)) 2 / L₃ ≤ 1 := by
  classical
  set t : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 2] with ht
  have h := finSupMean_biUnion_add_le hC hS t (a := 2) (b := 2) (σ := 0) two_pos two_pos le_rfl
    (by
      intro l l' hll'
      refine Real.le_sqrt_of_sq_le ?_
      fin_cases l <;> fin_cases l' <;> simp_all [t])
    (by intro l i; fin_cases l <;> simp [t])
    (fun l ↦ {t l}) (fun _ ↦ singleton_nonempty _)
    (fun l ↦ by simp [lTwoBall, lTwoDist])
  have hinf : 0 ≤ univ.inf' univ_nonempty
      (fun l ↦ finSupMean (rademacherMeasure 1) bernoulliProc {t l}) :=
    le_inf' _ _ fun _ _ ↦ finSupMean_rad_nonneg _
  have hU : finSupMean (rademacherMeasure 1) bernoulliProc (univ.biUnion fun l ↦ {t l}) = 1 := by
    have hset : (univ.biUnion fun l ↦ ({t l} : Finset (Fin 1 → ℝ))) = {t 0, t 1} := by
      ext v; simp [Fin.exists_fin_two]
    rw [hset, finSupMean_eq_fintypeAvg (insert_nonempty _ _)]
    have : (fun e : Fin 1 → Bool ↦ ({t 0, t 1} : Finset (Fin 1 → ℝ)).sup' (insert_nonempty _ _)
        (fun s ↦ bernoulliProc s e)) = fun e ↦ max 0 (2 * boolSign (e 0)) := by
      funext e; simp [t, bernoulliProc]
    rw [this, fintypeAvg_fin_one (fun b ↦ max 0 (2 * boolSign b))]
    norm_num
  rw [hU, mul_zero, zero_mul, add_zero] at h
  have : (2 : ℝ) ^ 2 / 2 = 2 := by norm_num
  rw [this, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
  linarith

/-- A non-trivial instance of Proposition 2.10: `T = {0, 3, 6} ⊆ ℝ¹`, `J = ∅`, `m = 2`, `σ = 1`,
`b = λ = 6` and `c = 1/(48 L₃ L₇)`, so that `σ/(4λL₃) − L₇ c = 1/(48 L₃) > 0`. The three points
are `3` apart, so no two balls of radius `1` cover `T`, and the second alternative gives
`√log 2 /(48 L₃) ≤ b(T)`. -/
example {L₁ L₃ : ℝ} (hC : BernoulliConcentration L₁) (hS : BernoulliSudakovMinoration L₃)
    (hL₃ : 0 < L₃) :
    √(Real.log 2) / (48 * L₃) ≤
      (bernoulliB ({fun _ ↦ 0, fun _ ↦ 3, fun _ ↦ 6} : Set (Fin 1 → ℝ))).toReal := by
  set L₇ := max (4 * √L₁ + 1) L₃⁻¹ with hL₇
  have hL₇pos : 0 < L₇ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set T : Set (Fin 1 → ℝ) := {fun _ ↦ 0, fun _ ↦ 3, fun _ ↦ 6} with hT
  have hlog : √(Real.log ((2 : ℕ) : ℝ)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    exact Real.sqrt_le_one.mpr (by rw [Nat.cast_ofNat]; linarith)
  obtain ⟨p, -, hp⟩ := exists_bernoulliB_restrictCoords_sdiff_le hC hS hL₃ (T := T)
    ⟨fun _ ↦ 0, by simp [hT]⟩ ∅ (m := 2) (by norm_num) (b := 6) (c := 1 / (48 * L₃ * L₇))
    (σ := 1) (lam := 6) (by norm_num) (by positivity) one_pos (by norm_num) (by linarith)
    (fun t _ s _ ↦ by simp [restrictCoords, lTwoDist]; positivity)
    (by
      intro t ht s hs i
      simp only [hT, Set.mem_insert_iff, Set.mem_singleton_iff] at ht hs
      rcases ht with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> norm_num)
  rcases hp with hcov | hle
  · exfalso
    set q : Fin 3 → Fin 1 → ℝ := fun i _ ↦ 3 * (i : ℝ) with hq
    have hqT : ∀ i, q i ∈ T := by
      intro i; fin_cases i <;> simp [hq, hT]; norm_num
    have hex : ∀ i, ∃ l, q i ∈ lTwoBall (p l) 1 := fun i ↦ Set.mem_iUnion.1 (hcov (hqT i))
    choose f hf using hex
    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have h1 : lTwoDist (q i) (q j) ≤ 2 := by
      have := lTwoDist_triangle (q i) (p (f i)) (q j)
      have h2 : lTwoDist (p (f i)) (q j) ≤ 1 := by
        rw [lTwoDist_comm, hfij]; exact hf j
      have h3 : lTwoDist (q i) (p (f i)) ≤ 1 := hf i
      linarith
    have h4 : lTwoDist (q i) (q j) = |3 * (i : ℝ) - 3 * (j : ℝ)| := by
      simp [lTwoDist, hq, Real.sqrt_sq_eq_abs]
    rw [h4] at h1
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num at h1
  · have hD : 1 / (4 * 6 * L₃) - L₇ * (1 / (48 * L₃ * L₇)) = 1 / (48 * L₃) := by
      field_simp; ring
    rw [hD, Nat.cast_ofNat] at hle
    have h0 := ENNReal.toReal_nonneg (a := bernoulliB (restrictCoords ∅ '' (T \
      ⋃ l, lTwoBall (p l) 1)))
    rw [div_mul_eq_mul_div, one_mul] at hle
    linarith

end EmpiricalProcess.BernoulliProcess
