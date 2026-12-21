/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# A finite-sample maximal inequality for the empirical bootstrap

Fix data `x : Fin n → 𝒳` and an arbitrary class `𝓗` of real functions on `𝒳`; no measurability
or boundedness is assumed, and suprema over `𝓗` are taken in `ℝ≥0∞`. Given the data, Efron's
bootstrap draws an index map `I : Fin n → Fin n` uniformly (van der Vaart and Wellner (2023),
§3.7.1, p. 492), and the bootstrap empirical process is `Ĝₙ h = n^{-1/2} ∑ⱼ (h(x_{I j}) − ℙₙ h)`.
The main result, `bootSupMean_le`, is the finite-sample bound, for `1 ≤ n₀ ≤ n`,

  `E_M ‖Ĝₙ‖_𝓗 ≤ 4 (n₀ − 1) n^{-1/4} ℙₙ‖δₓ‖_𝓗 + 8 max_{n₀ ≤ k ≤ n} R_k`,

where `ℙₙ‖δₓ‖_𝓗 = n⁻¹ ∑ᵢ sup_{h ∈ 𝓗} |h(xᵢ)|` and
`R_k = E_σ E_e sup_{h ∈ 𝓗} |k^{-1/2} ∑_{i<k} eᵢ h(x_{σ i})|` is the Rademacher average of a
subsample of size `k` drawn without replacement (`σ` a uniform permutation, `e` uniform signs).
`R_k` sums over the first `k` positions, whereas Lemmas 2.9.1 and 3.7.7 take sums from `n₀` to
`k`; by contraction (`unifAvg_supAbs_Ico_le`) the book's quantity is at most `R_k`, and `R_k` is
the quantity after the Jensen step following (3.7.5), p. 498.
It is a version, for the Efron bootstrap given the data and without Poissonization, of the bound
obtained in the proof of Theorem 3.7.3 (pp. 497–498) from Lemma 3.7.6 (p. 499) and the
multiplier inequalities of Lemmas 2.9.1 (pp. 267–268) and 3.7.7 (pp. 499–500). All expectations
are finite uniform averages (`unifAvg`), so the statement is combinatorial.

## Proof

1. Symmetrization given the data (Lemma 2.3.1, p. 172, for the law `ℙₙ`):
   `E_M ‖Ĝₙ‖_𝓗 ≤ 2 n^{-1/2} E_{I,e} ‖∑ⱼ eⱼ δ_{x_{I j}}‖_𝓗` (`bootSupMean_le_two_mul`).
2. Regrouping: `∑ⱼ eⱼ δ_{x_{I j}} = ∑ᵢ Wᵢ δ_{xᵢ}` with `Wᵢ = ∑_{j : I j = i} eⱼ`.
3. Sign flips: `Wᵢ` may be replaced by `e'ᵢ |Wᵢ|` with independent signs `e'`
   (`unifAvg_supAbs_signCount`).
4. Exchangeability: `(I, e) ↦ (σ ∘ I, e)` permutes the `Wᵢ`, so the positions may be shuffled by
   an independent uniform permutation (`unifAvg_signedSup_eq`).
5. For fixed nonnegative weights sorted decreasingly, the first `n₀ − 1` terms are bounded by the
   envelope and the others by Abel summation and contraction (dropping terms does not increase a
   Rademacher average), as in the proofs of Lemmas 2.9.1 and 3.7.7 (`permSignedSup_le`). In place
   of the `L_{2,1}` norm used there, the weight factor `∑ₖ √k (ξ_(k) − ξ_(k+1))` is bounded by
   `2 n^{1/4} (∑ᵢ ξᵢ⁴)^{1/4}`.
6. The fourth moment bound `E ∑ᵢ Wᵢ⁴ ≤ 6n` (`avg_sum_signCount_pow_four_le`, from the Rademacher
   bound `E(∑ⱼ cⱼ eⱼ)⁴ ≤ 3 (∑ⱼ cⱼ²)²` and `P(I a = I c) = 1/n` for `a ≠ c`) and Jensen's
   inequality for `t ↦ t^{1/4}` give the constants.

## Main declarations

* `bootSupMean 𝓗 x`, `permRadAvg 𝓗 x k`, `envAvg 𝓗 x`: the quantities of the inequality.
* `bootSupMean_le`: the maximal inequality.
* `bootWeight n K`, `sum_bootWeight_le`, `bootSupMean_le_weighted`: the weighted form
  `E_M ‖Ĝₙ‖_𝓗 ≤ 4 (n₀ − 1) n^{-1/4} ℙₙ‖δₓ‖_𝓗 + ∑_{n₀ ≤ K ≤ n} w_K R_K` with data-free weights
  `w_K` of total mass at most `8`, from which `bootSupMean_le` follows.

## Implementation notes

`permRadAvg 𝓗 x k` normalizes by `√k` and sums over the positions `i < k` (counted from `0`),
that is, over the first `k` coordinates of the permuted sample. The factor `n^{-1/4}` is the
`ℝ≥0∞`-power `(n : ℝ≥0∞) ^ (-(1 / 4 : ℝ))`; `natCast_rpow_neg_quarter` identifies it with
`(√√n)⁻¹`. The constants `4` and `8` come from `2 · 6^{1/4} ≤ 4` and `4 · 6^{1/4} ≤ 8`.

The constants `4` and `8` and the fourth-moment weight bound
`∑ₖ √k (ξ_(k) − ξ_(k+1)) ≤ 2 n^{1/4} (∑ᵢ ξᵢ⁴)^{1/4}` (in place of `‖ξ‖_{2,1}`) are this
library's, not the book's: Lemma 3.7.7 has `2 (n₀ − 1) E max|ξᵢ| / √n` and `2 ‖ξ₁‖_{2,1}`. The
first-term rate `n^{-1/4}` parallels the book's fourth-moment bound for symmetrized Poisson
multipliers (Problem 3.7.4, p. 505), used on p. 498.
-/

namespace EmpiricalProcess

open Finset
open scoped ENNReal

variable {𝒳 : Type*} {n : ℕ}

/-! ### Suprema over the class and uniform averages -/

/-- `‖F‖_𝓗 = sup_{h ∈ 𝓗} |F h|`, taken in `ℝ≥0∞`. -/
noncomputable def supAbs (𝓗 : Set (𝒳 → ℝ)) (F : (𝒳 → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ h ∈ 𝓗, ENNReal.ofReal |F h|

variable {𝓗 : Set (𝒳 → ℝ)}

/-- Monotonicity of `‖·‖_𝓗` under pointwise domination on `𝓗`. -/
theorem supAbs_mono {F G : (𝒳 → ℝ) → ℝ} (hFG : ∀ h ∈ 𝓗, |F h| ≤ |G h|) :
    supAbs 𝓗 F ≤ supAbs 𝓗 G :=
  iSup₂_mono fun h hh => ENNReal.ofReal_le_ofReal (hFG h hh)

/-- The triangle inequality for `‖·‖_𝓗`. -/
theorem supAbs_add_le (F G : (𝒳 → ℝ) → ℝ) :
    supAbs 𝓗 (fun h => F h + G h) ≤ supAbs 𝓗 F + supAbs 𝓗 G :=
  iSup₂_le fun h hh => (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans
    ((ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).le.trans
      (add_le_add (le_iSup₂_of_le h hh le_rfl) (le_iSup₂_of_le h hh le_rfl)))

/-- Homogeneity of `‖·‖_𝓗`. -/
theorem supAbs_const_mul (c : ℝ) (F : (𝒳 → ℝ) → ℝ) :
    supAbs 𝓗 (fun h => c * F h) = ENNReal.ofReal |c| * supAbs 𝓗 F := by
  simp only [supAbs, ENNReal.mul_iSup, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]

/-- The triangle inequality for finite sums. -/
theorem supAbs_sum_le {ι : Type*} (s : Finset ι) (F : ι → (𝒳 → ℝ) → ℝ) :
    supAbs 𝓗 (fun h => ∑ i ∈ s, F i h) ≤ ∑ i ∈ s, supAbs 𝓗 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supAbs]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (supAbs_add_le _ _).trans (add_le_add le_rfl ih)

/-- The average of `f` over a finite set with the uniform weights. -/
noncomputable def unifAvg {W : Type*} [Fintype W] (f : W → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, f w

section unifAvg

variable {W V : Type*} [Fintype W] [Fintype V]

/-- Monotonicity of the uniform average. -/
theorem unifAvg_mono {f g : W → ℝ≥0∞} (h : ∀ w, f w ≤ g w) : unifAvg f ≤ unifAvg g :=
  mul_le_mul_right (Finset.sum_le_sum fun w _ => h w) _

/-- Additivity of the uniform average. -/
theorem unifAvg_add (f g : W → ℝ≥0∞) :
    unifAvg (fun w => f w + g w) = unifAvg f + unifAvg g := by
  simp only [unifAvg, Finset.sum_add_distrib, mul_add]

/-- Homogeneity of the uniform average. -/
theorem unifAvg_const_mul (c : ℝ≥0∞) (f : W → ℝ≥0∞) :
    unifAvg (fun w => c * f w) = c * unifAvg f := by
  simp only [unifAvg, ← Finset.mul_sum]
  ring

/-- The uniform average commutes with finite sums. -/
theorem unifAvg_sum {ι : Type*} (s : Finset ι) (f : ι → W → ℝ≥0∞) :
    unifAvg (fun w => ∑ k ∈ s, f k w) = ∑ k ∈ s, unifAvg (f k) := by
  simp only [unifAvg, Finset.mul_sum]
  exact Finset.sum_comm

/-- The uniform average of a constant. -/
theorem unifAvg_const [Nonempty W] (c : ℝ≥0∞) : unifAvg (fun _ : W => c) = c := by
  simp only [unifAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

/-- The uniform law is invariant under bijections. -/
theorem unifAvg_comp_perm (e : Equiv.Perm W) (f : W → ℝ≥0∞) :
    unifAvg (fun w => f (e w)) = unifAvg f := by
  simp only [unifAvg, Equiv.sum_comp e f]

/-- Fubini's theorem for iterated uniform averages. -/
theorem unifAvg_comm (f : W → V → ℝ≥0∞) :
    unifAvg (fun w => unifAvg (fun v => f w v)) = unifAvg (fun v => unifAvg (fun w => f w v)) := by
  simp only [unifAvg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring

/-- The uniform law on a product is the product of the uniform laws. -/
theorem unifAvg_prod (f : W × V → ℝ≥0∞) :
    unifAvg f = unifAvg (fun w => unifAvg (fun v => f (w, v))) := by
  simp only [unifAvg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, Finset.mul_sum]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by ring

/-- Uniform averages of nonnegative reals may be computed in `ℝ`. -/
theorem unifAvg_ofReal [Nonempty W] (f : W → ℝ) (hf : ∀ w, 0 ≤ f w) :
    unifAvg (fun w => ENNReal.ofReal (f w)) =
      ENNReal.ofReal ((Fintype.card W : ℝ)⁻¹ * ∑ w, f w) := by
  have hc : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [unifAvg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun w _ => hf w,
    ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]

end unifAvg

/-! ### Signs -/

/-- `boolSign` turns `==` into multiplication of signs. -/
theorem boolSign_beq (b c : Bool) : boolSign (b == c) = boolSign b * boolSign c := by
  cases b <;> cases c <;> norm_num [boolSign]

/-- Signs have absolute value one. -/
theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- `w = sign(w) |w|`, with the sign of `0` taken to be `+1`. -/
theorem boolSign_decide_mul_abs (w : ℝ) : boolSign (decide (0 ≤ w)) * |w| = w := by
  by_cases hw : 0 ≤ w
  · simp [hw, abs_of_nonneg hw]
  · simp [hw, abs_of_neg (not_le.1 hw)]

/-- Coordinatewise multiplication of a sign vector by the fixed signs `m`. -/
def signFlip (m : Fin n → Bool) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun e i => e i == m i) fun e => by
    funext i
    show ((e i == m i) == m i) = e i
    cases e i <;> cases m i <;> rfl

/-- `signFlip m` multiplies the signs coordinatewise by those of `m`. -/
theorem boolSign_signFlip (m e : Fin n → Bool) (i : Fin n) :
    boolSign (signFlip m e i) = boolSign (e i) * boolSign (m i) := boolSign_beq _ _

/-- The flip of the coordinate `j` of a sign vector. -/
def flipAt (j : Fin n) : Equiv.Perm (Fin n → Bool) := signFlip fun i => decide (i ≠ j)

/-- `flipAt j` changes the sign of the coordinate `j`. -/
theorem boolSign_flipAt_self (j : Fin n) (e : Fin n → Bool) :
    boolSign (flipAt j e j) = -boolSign (e j) := by
  simp [flipAt, boolSign_signFlip]

/-- `flipAt j` leaves the other coordinates unchanged. -/
theorem flipAt_of_ne {i j : Fin n} (h : i ≠ j) (e : Fin n → Bool) : flipAt j e i = e i := by
  simp [flipAt, signFlip, h]

/-- `E[e_a e_b e_c e_d] = 0` for uniform signs when the index `a` occurs only once. -/
theorem sum_boolSign_four_eq_zero {a b c d : Fin n} (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) :
    ∑ e : Fin n → Bool, boolSign (e a) * boolSign (e b) * boolSign (e c) * boolSign (e d) = 0 := by
  have h := Equiv.sum_comp (flipAt a)
    (fun e => boolSign (e a) * boolSign (e b) * boolSign (e c) * boolSign (e d))
  simp only [boolSign_flipAt_self, flipAt_of_ne (Ne.symm hb), flipAt_of_ne (Ne.symm hc),
    flipAt_of_ne (Ne.symm hd), neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-- For uniform signs, `E[e_a e_b e_c e_d] ≤ 1{a = b, c = d} + 1{a = c, b = d} + 1{a = d, b = c}`
(written for the sum over all sign vectors). -/
theorem sum_boolSign_four_le (a b c d : Fin n) :
    ∑ e : Fin n → Bool, boolSign (e a) * boolSign (e b) * boolSign (e c) * boolSign (e d) ≤
      Fintype.card (Fin n → Bool) * ((if a = b ∧ c = d then 1 else 0) +
        (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0) : ℝ) := by
  by_cases hp : (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  · have h1 : (1 : ℝ) ≤ (if a = b ∧ c = d then 1 else 0) + (if a = c ∧ b = d then 1 else 0) +
        (if a = d ∧ b = c then 1 else 0) := by
      have hnn : ∀ (p : Prop) [Decidable p], (0 : ℝ) ≤ if p then 1 else 0 := fun p _ => by
        split_ifs <;> norm_num
      rcases hp with h | h | h
      · rw [ite_eq_left h]; linarith [hnn (a = c ∧ b = d), hnn (a = d ∧ b = c)]
      · rw [ite_eq_left h]; linarith [hnn (a = b ∧ c = d), hnn (a = d ∧ b = c)]
      · rw [ite_eq_left h]; linarith [hnn (a = b ∧ c = d), hnn (a = c ∧ b = d)]
    calc _ ≤ ∑ e : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum fun e _ =>
          (le_abs_self _).trans
            (by simp only [abs_mul, abs_boolSign, mul_one, le_refl])
      _ = Fintype.card (Fin n → Bool) * 1 := by simp
      _ ≤ _ := by gcongr
  · have hu : (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∨ (b ≠ a ∧ b ≠ c ∧ b ≠ d) ∨ (c ≠ a ∧ c ≠ b ∧ c ≠ d) ∨
        (d ≠ a ∧ d ≠ b ∧ d ≠ c) := by
      simp only [ne_eq, Fin.ext_iff] at hp ⊢
      omega
    have h0 : ∑ e : Fin n → Bool,
        boolSign (e a) * boolSign (e b) * boolSign (e c) * boolSign (e d) = 0 := by
      rcases hu with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact sum_boolSign_four_eq_zero h1 h2 h3
      · rw [← sum_boolSign_four_eq_zero h1 h2 h3]
        exact Finset.sum_congr rfl fun e _ => by ring
      · rw [← sum_boolSign_four_eq_zero h1 h2 h3]
        exact Finset.sum_congr rfl fun e _ => by ring
      · rw [← sum_boolSign_four_eq_zero h1 h2 h3]
        exact Finset.sum_congr rfl fun e _ => by ring
    rw [h0]
    positivity

/-- **Fourth moment of a Rademacher sum** (Khintchine's inequality with `p = 4`): for
nonnegative `c`, `E(∑ⱼ cⱼ eⱼ)⁴ ≤ 3 (∑ⱼ cⱼ²)²`. -/
theorem sum_rademacher_pow_four_le (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) :
    ∑ e : Fin n → Bool, (∑ j, c j * boolSign (e j)) ^ 4 ≤
      Fintype.card (Fin n → Bool) * (3 * (∑ j, c j ^ 2) ^ 2) := by
  have hexp : ∀ e : Fin n → Bool, (∑ j, c j * boolSign (e j)) ^ 4 =
      ∑ a, ∑ b, ∑ k, ∑ d, c a * c b * c k * c d *
        (boolSign (e a) * boolSign (e b) * boolSign (e k) * boolSign (e d)) := by
    intro e
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hexp]
  calc ∑ e : Fin n → Bool, ∑ a, ∑ b, ∑ k, ∑ d, c a * c b * c k * c d *
        (boolSign (e a) * boolSign (e b) * boolSign (e k) * boolSign (e d))
      = ∑ a, ∑ b, ∑ k, ∑ d, c a * c b * c k * c d * ∑ e : Fin n → Bool,
        (boolSign (e a) * boolSign (e b) * boolSign (e k) * boolSign (e d)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ a, ∑ b, ∑ k, ∑ d, c a * c b * c k * c d * (Fintype.card (Fin n → Bool) *
        ((if a = b ∧ k = d then 1 else 0) + (if a = k ∧ b = d then 1 else 0) +
          (if a = d ∧ b = k then 1 else 0) : ℝ)) := by
        gcongr with a _ b _ k _ d _
        · exact mul_nonneg (mul_nonneg (mul_nonneg (hc a) (hc b)) (hc k)) (hc d)
        · exact sum_boolSign_four_le a b k d
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_and]
        simp [Finset.sum_ite_eq]
        have hsq : (∑ j, c j ^ 2) ^ 2 = ∑ x, ∑ y, c x ^ 2 * c y ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
        simp only [hsq, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-! ### Resampling identities -/

/-- Resampling one coordinate of a uniform map: `|α| ∑_I f I = ∑_I ∑_v f (I[a ↦ v])`. -/
theorem card_mul_sum_eq_sum_sum_update {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (a : ι) (f : (ι → α) → ℝ) :
    (Fintype.card α : ℝ) * ∑ I, f I = ∑ I, ∑ v, f (Function.update I a v) := by
  let Φ : (ι → α) × α → (ι → α) × α := fun p => (Function.update p.1 a p.2, p.1 a)
  have hΦ : Function.Involutive Φ := by
    rintro ⟨I, v⟩
    simp [Φ]
  have h := Equiv.sum_comp (hΦ.toPerm Φ) (fun p => f p.1)
  simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type, Φ] at h
  rw [h]
  simp [Finset.mul_sum]

/-- The marginal law of one coordinate of a uniform index map is uniform:
`n ∑_J g (J j) = nⁿ ∑_v g v`. -/
theorem natCast_mul_sum_apply (j : Fin n) (g : Fin n → ℝ) :
    (n : ℝ) * ∑ J : Fin n → Fin n, g (J j) = Fintype.card (Fin n → Fin n) * ∑ v, g v := by
  have h := card_mul_sum_eq_sum_sum_update j (fun J : Fin n → Fin n => g (J j))
  simp only [Function.update_self, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  exact h

/-- Two distinct coordinates of a uniform index map coincide with probability `1/n`:
`n ∑_I 1{I a = I c} = nⁿ` for `a ≠ c`. -/
theorem natCast_mul_sum_ite_eq {a c : Fin n} (hac : a ≠ c) :
    (n : ℝ) * ∑ I : Fin n → Fin n, (if I a = I c then 1 else 0 : ℝ) =
      Fintype.card (Fin n → Fin n) := by
  have h := card_mul_sum_eq_sum_sum_update a
    (fun I : Fin n → Fin n => (if I a = I c then 1 else 0 : ℝ))
  simp only [Function.update_self, Function.update_of_ne hac.symm, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  exact h

/-- The marginal law of one coordinate of a uniform permutation is uniform. -/
theorem unifAvg_perm_apply (i : Fin n) (f : Fin n → ℝ≥0∞) :
    unifAvg (fun τ : Equiv.Perm (Fin n) => f (τ i)) = (n : ℝ≥0∞)⁻¹ * ∑ l, f l := by
  have hi : ∀ i', unifAvg (fun τ : Equiv.Perm (Fin n) => f (τ i')) =
      unifAvg (fun τ : Equiv.Perm (Fin n) => f (τ i)) := by
    intro i'
    rw [← unifAvg_comp_perm (Equiv.mulRight (Equiv.swap i' i))]
    simp [Equiv.Perm.mul_apply]
  have hsum : ∑ i' : Fin n, unifAvg (fun τ : Equiv.Perm (Fin n) => f (τ i')) = ∑ l, f l := by
    rw [← unifAvg_sum]
    simp_rw [Equiv.sum_comp]
    exact unifAvg_const _
  have hn : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [← hsum, ← mul_assoc, ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]

/-! ### The bootstrap quantities -/

/-- `E_M ‖Ĝₙ‖_𝓗` for fixed data `x`: the average over all index maps `I : Fin n → Fin n` (the
conditional law of an Efron bootstrap sample given the data, §3.7.1, p. 492) of
`sup_{h ∈ 𝓗} |n^{-1/2} ∑ⱼ (h(x_{I j}) − ℙₙ h)|`. -/
noncomputable def bootSupMean (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) : ℝ≥0∞ :=
  ((Fintype.card (Fin n → Fin n) : ℝ≥0∞))⁻¹ * ∑ I : Fin n → Fin n,
    ⨆ h ∈ 𝓗, ENNReal.ofReal |(√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i))|

/-- The Rademacher average `E_σ E_e sup_{h ∈ 𝓗} |k^{-1/2} ∑_{i < k} eᵢ h(x_{σ i})|` of a
subsample of size `k` drawn without replacement (the first `k` coordinates after a uniform
permutation `σ`). -/
noncomputable def permRadAvg (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (k : ℕ) : ℝ≥0∞ :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin n),
    ((Fintype.card (Fin n → Bool) : ℝ≥0∞))⁻¹ * ∑ e : Fin n → Bool,
      ⨆ h ∈ 𝓗, ENNReal.ofReal
        |(√(k : ℝ))⁻¹ * ∑ i : Fin n with i.val < k, boolSign (e i) * h (x (σ i))|

/-- The empirical mean `ℙₙ ‖δₓ‖_𝓗 = n⁻¹ ∑ᵢ sup_{h ∈ 𝓗} |h(xᵢ)|` of the envelope. -/
noncomputable def envAvg (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * ∑ i, ⨆ h ∈ 𝓗, ENNReal.ofReal |h (x i)|

/-- `bootSupMean` as a uniform average. -/
theorem bootSupMean_eq (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) :
    bootSupMean 𝓗 x = unifAvg fun I : Fin n → Fin n => supAbs 𝓗 fun h =>
      (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i)) := rfl

/-- `permRadAvg` as an iterated uniform average. -/
theorem permRadAvg_eq (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (k : ℕ) :
    permRadAvg 𝓗 x k = unifAvg fun σ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
      supAbs 𝓗 fun h =>
        (√(k : ℝ))⁻¹ * ∑ i : Fin n with i.val < k, boolSign (e i) * h (x (σ i)) := rfl

/-- `envAvg` in terms of `‖·‖_𝓗`. -/
theorem envAvg_eq (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) :
    envAvg 𝓗 x = (n : ℝ≥0∞)⁻¹ * ∑ i, supAbs 𝓗 fun h => h (x i) := rfl

/-! ### Step 1: symmetrization given the data -/

/-- **Symmetrization given the data** (Lemma 2.3.1, p. 172, with `Φ(x) = x`, applied to the
empirical law `ℙₙ`): `E_M ‖Ĝₙ‖_𝓗 ≤ 2 n^{-1/2} E_I E_e ‖∑ⱼ eⱼ δ_{x_{I j}}‖_𝓗`. -/
theorem bootSupMean_le_two_mul (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) :
    bootSupMean 𝓗 x ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * unifAvg fun I : Fin n → Fin n =>
      unifAvg fun e : Fin n → Bool => supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (x (I j))) := by
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  set N := Fintype.card (Fin n → Fin n) with hN_def
  have hN : (N : ℝ) ≠ 0 := by
    rw [hN_def]
    exact_mod_cast Fintype.card_ne_zero
  set D : (Fin n → Fin n) → (Fin n → Fin n) → (𝒳 → ℝ) → ℝ :=
    fun I J h => ∑ j, (h (x (I j)) - h (x (J j))) with hD
  set S1 : (Fin n → Fin n) → (Fin n → Bool) → ℝ≥0∞ :=
    fun I e => supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (x (I j)) with hS1
  have hmarg : ∀ (h : 𝒳 → ℝ) (j : Fin n),
      (N : ℝ)⁻¹ * ∑ J : Fin n → Fin n, h (x (J j)) = (n : ℝ)⁻¹ * ∑ i, h (x i) := by
    intro h j
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos j).ne'
    have := natCast_mul_sum_apply j (fun v => h (x v))
    field_simp
    linarith
  have hcent : ∀ I (h : 𝒳 → ℝ), ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i)) =
      (N : ℝ)⁻¹ * ∑ J, D I J h := by
    intro I h
    have hc : ∑ J : Fin n → Fin n, D I J h =
        ∑ j, ∑ J : Fin n → Fin n, (h (x (I j)) - h (x (J j))) := by
      simp only [hD]
      exact Finset.sum_comm
    conv_rhs => rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← hmarg h j, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have hstep : ∀ I, (supAbs 𝓗 fun h =>
      (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i))) ≤
      ENNReal.ofReal (√(n : ℝ))⁻¹ * unifAvg (fun J => supAbs 𝓗 (D I J)) := by
    intro I
    rw [supAbs_const_mul, abs_of_nonneg (by positivity)]
    gcongr
    simp_rw [hcent I]
    rw [supAbs_const_mul, abs_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos
      (by positivity), ENNReal.ofReal_natCast]
    exact mul_le_mul_right (supAbs_sum_le _ _) _
  have hswap : ∀ e : Fin n → Bool,
      unifAvg (fun I => unifAvg fun J => supAbs 𝓗 (D I J)) ≤ 2 * unifAvg (fun I => S1 I e) := by
    intro e
    let swf : (Fin n → Fin n) × (Fin n → Fin n) → (Fin n → Fin n) × (Fin n → Fin n) :=
      fun p => (fun j => if e j then p.1 j else p.2 j, fun j => if e j then p.2 j else p.1 j)
    have hswf : Function.Involutive swf := by
      rintro ⟨I, J⟩
      ext j <;> by_cases h : e j <;> simp [swf, h]
    let sw : Equiv.Perm ((Fin n → Fin n) × (Fin n → Fin n)) :=
      ⟨swf, swf, hswf.leftInverse, hswf.rightInverse⟩
    rw [← unifAvg_prod (fun p => supAbs 𝓗 (D p.1 p.2)), ← unifAvg_comp_perm sw]
    calc unifAvg (fun p => supAbs 𝓗 (D (sw p).1 (sw p).2))
        ≤ unifAvg (fun p : (Fin n → Fin n) × (Fin n → Fin n) => S1 p.1 e + S1 p.2 e) := by
          refine unifAvg_mono fun p => ?_
          have : D (sw p).1 (sw p).2 = fun h => ∑ j, boolSign (e j) * h (x (p.1 j)) +
              (-1) * ∑ j, boolSign (e j) * h (x (p.2 j)) := by
            funext h
            simp only [hD, sw, swf, Equiv.coe_fn_mk]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : e j <;> simp [hj] <;> ring
          rw [this]
          refine (supAbs_add_le _ _).trans ?_
          rw [supAbs_const_mul]
          simp [hS1]
      _ = 2 * unifAvg (fun I => S1 I e) := by
          rw [unifAvg_add, unifAvg_prod (fun p : (Fin n → Fin n) × (Fin n → Fin n) => S1 p.1 e),
            unifAvg_prod (fun p : (Fin n → Fin n) × (Fin n → Fin n) => S1 p.2 e)]
          simp only [unifAvg_const]
          rw [two_mul]
  rw [bootSupMean_eq]
  calc unifAvg (fun I : Fin n → Fin n => supAbs 𝓗 fun h =>
        (√(n : ℝ))⁻¹ * ∑ j, (h (x (I j)) - (n : ℝ)⁻¹ * ∑ i, h (x i)))
      ≤ unifAvg (fun I => ENNReal.ofReal (√(n : ℝ))⁻¹ * unifAvg (fun J => supAbs 𝓗 (D I J))) :=
        unifAvg_mono hstep
    _ = ENNReal.ofReal (√(n : ℝ))⁻¹ *
          unifAvg (fun e : Fin n → Bool => unifAvg (fun I => unifAvg fun J => supAbs 𝓗 (D I J))) :=
        by rw [unifAvg_const_mul, unifAvg_const]
    _ ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ * unifAvg (fun e => 2 * unifAvg (fun I => S1 I e)) :=
        mul_le_mul_right (unifAvg_mono hswap) _
    _ = _ := by
        rw [unifAvg_const_mul, unifAvg_comm]

/-! ### Steps 2 and 3: regrouping and sign flips -/

/-- `Wᵢ(I, e) = ∑_{j : I j = i} eⱼ`, the signed number of times the observation `i` is drawn. -/
noncomputable def signCount (I : Fin n → Fin n) (e : Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ j, if I j = i then boolSign (e j) else 0

/-- Regrouping: `∑ⱼ eⱼ g(I j) = ∑ᵢ Wᵢ(I, e) g(i)`. -/
theorem sum_boolSign_mul_eq_sum_signCount (I : Fin n → Fin n) (e : Fin n → Bool)
    (g : Fin n → ℝ) : ∑ j, boolSign (e j) * g (I j) = ∑ i, signCount I e i * g i := by
  simp only [signCount, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- `E_e sup_{h ∈ 𝓗} |∑ᵢ ξᵢ eᵢ h(x_{τ i})|` for fixed weights `ξ` and permutation `τ`. -/
noncomputable def signedSup (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (ξ : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) : ℝ≥0∞ :=
  unifAvg fun e : Fin n → Bool => supAbs 𝓗 fun h => ∑ i, ξ i * (boolSign (e i) * h (x (τ i)))

/-- `E_τ E_e sup_{h ∈ 𝓗} |∑ᵢ ξᵢ eᵢ h(x_{τ i})|` with `τ` a uniform permutation. -/
noncomputable def permSignedSup (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (ξ : Fin n → ℝ) : ℝ≥0∞ :=
  unifAvg fun τ => signedSup 𝓗 x ξ τ

/-- Flipping the signs `eⱼ` with `I j = i` for the `i` in a set multiplies `Wᵢ` by `−1`; with an
independent sign vector `e'` this gives `E_e ‖∑ᵢ Wᵢ δ_{xᵢ}‖_𝓗 = E_e E_{e'} ‖∑ᵢ e'ᵢ |Wᵢ| δ_{xᵢ}‖_𝓗`
(as in the proofs of Lemma 2.9.1, p. 267, and of Theorem 3.7.3, p. 498, where `Ñᵢ` is replaced
by `εᵢ|Ñᵢ|`). -/
theorem unifAvg_supAbs_signCount (x : Fin n → 𝒳) (I : Fin n → Fin n) :
    unifAvg (fun e : Fin n → Bool => supAbs 𝓗 fun h => ∑ i, signCount I e i * h (x i)) =
      unifAvg (fun e => signedSup 𝓗 x (fun i => |signCount I e i|) 1) := by
  set G : (Fin n → ℝ) → ℝ≥0∞ := fun w => supAbs 𝓗 fun h => ∑ i, w i * h (x i) with hG
  have h1 : ∀ e' : Fin n → Bool, unifAvg (fun e => G (signCount I e)) =
      unifAvg (fun e => G fun i => boolSign (e' i) * signCount I e i) := by
    intro e'
    rw [← unifAvg_comp_perm (signFlip fun j => e' (I j))]
    refine congrArg unifAvg (funext fun e => congrArg G (funext fun i => ?_))
    simp only [signCount, Finset.mul_sum, boolSign_signFlip]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hj]
      ring
    · simp
  have h2 : ∀ w : Fin n → ℝ, unifAvg (fun e' : Fin n → Bool => G fun i => boolSign (e' i) * w i) =
      unifAvg (fun e' : Fin n → Bool => G fun i => boolSign (e' i) * |w i|) := by
    intro w
    rw [← unifAvg_comp_perm (signFlip fun i => decide (0 ≤ w i))
      (fun e' => G fun i => boolSign (e' i) * |w i|)]
    refine congrArg unifAvg (funext fun e' => congrArg G (funext fun i => ?_))
    rw [boolSign_signFlip, mul_assoc, boolSign_decide_mul_abs]
  have h1' : (fun e' : Fin n → Bool =>
      unifAvg (fun e => G fun i => boolSign (e' i) * signCount I e i)) =
      fun _ => unifAvg (fun e => G (signCount I e)) := funext fun e' => (h1 e').symm
  calc unifAvg (fun e => G (signCount I e))
      = unifAvg (fun e' : Fin n → Bool =>
          unifAvg fun e => G fun i => boolSign (e' i) * signCount I e i) := by
        rw [h1', unifAvg_const]
    _ = unifAvg (fun e => unifAvg fun e' : Fin n → Bool =>
          G fun i => boolSign (e' i) * signCount I e i) := unifAvg_comm _
    _ = unifAvg (fun e => unifAvg fun e' : Fin n → Bool =>
          G fun i => boolSign (e' i) * |signCount I e i|) :=
        congrArg unifAvg (funext fun e => h2 _)
    _ = _ := by
        refine congrArg unifAvg (funext fun e => congrArg unifAvg (funext fun e' => ?_))
        refine congrArg (supAbs 𝓗) (funext fun h => Finset.sum_congr rfl fun i _ => ?_)
        simp only [Equiv.Perm.one_apply]
        ring

/-! ### Step 4: exchangeability -/

/-- Relabelling the positions: `signedSup` is invariant under `(ξ, τ) ↦ (ξ ∘ π, τ ∘ π)`. -/
theorem signedSup_comp (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (π τ : Equiv.Perm (Fin n)) :
    signedSup 𝓗 x (fun i => ξ (π i)) (τ * π) = signedSup 𝓗 x ξ τ := by
  let P : Equiv.Perm (Fin n → Bool) :=
    ⟨fun e => e ∘ π, fun e => e ∘ π.symm,
      fun e => by funext i; exact congrArg e (π.apply_symm_apply i),
      fun e => by funext i; exact congrArg e (π.symm_apply_apply i)⟩
  unfold signedSup
  conv_lhs => rw [← unifAvg_comp_perm P]
  refine congrArg unifAvg (funext fun e => congrArg (supAbs 𝓗) (funext fun h => ?_))
  simp only [P, Equiv.coe_fn_mk, Function.comp_apply, Equiv.Perm.mul_apply]
  exact Equiv.sum_comp π (fun i => ξ i * (boolSign (e i) * h (x (τ i))))

/-- `permSignedSup` is invariant under permutations of the weights. -/
theorem permSignedSup_comp (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    permSignedSup 𝓗 x (fun i => ξ (π i)) = permSignedSup 𝓗 x ξ := by
  unfold permSignedSup
  conv_lhs => rw [← unifAvg_comp_perm (Equiv.mulRight π)]
  simp only [Equiv.coe_mulRight, signedSup_comp]

/-- Relabelling the observations by `σ⁻¹` permutes the multipliers by `σ`. -/
theorem signCount_comp (σ : Equiv.Perm (Fin n)) (I : Fin n → Fin n) (e : Fin n → Bool)
    (i : Fin n) : signCount (fun j => σ.symm (I j)) e i = signCount I e (σ i) := by
  simp only [signCount, Equiv.symm_apply_eq]

/-- **Exchangeability** of the bootstrap multipliers: `(I, e) ↦ (σ ∘ I, e)` preserves the uniform
law and permutes the `Wᵢ`, so the positions may be shuffled by an independent uniform
permutation. -/
theorem unifAvg_signedSup_eq (x : Fin n → 𝒳) :
    unifAvg (fun I : Fin n → Fin n => unifAvg fun e : Fin n → Bool =>
      signedSup 𝓗 x (fun i => |signCount I e i|) 1) =
    unifAvg (fun I : Fin n → Fin n => unifAvg fun e : Fin n → Bool =>
      permSignedSup 𝓗 x (fun i => |signCount I e i|)) := by
  have key : ∀ σ : Equiv.Perm (Fin n),
      unifAvg (fun I : Fin n → Fin n => unifAvg fun e : Fin n → Bool =>
        signedSup 𝓗 x (fun i => |signCount I e i|) 1) =
      unifAvg (fun I : Fin n → Fin n => unifAvg fun e : Fin n → Bool =>
        signedSup 𝓗 x (fun i => |signCount I e i|) σ⁻¹) := by
    intro σ
    let A : Equiv.Perm (Fin n → Fin n) :=
      ⟨fun I j => σ.symm (I j), fun I j => σ (I j),
        fun I => by funext j; exact σ.apply_symm_apply (I j),
        fun I => by funext j; exact σ.symm_apply_apply (I j)⟩
    rw [← unifAvg_comp_perm A]
    refine congrArg unifAvg (funext fun I => congrArg unifAvg (funext fun e => ?_))
    simp only [A, Equiv.coe_fn_mk, signCount_comp]
    rw [← signedSup_comp x (fun i => |signCount I e i|) σ σ⁻¹, inv_mul_cancel]
  calc _ = unifAvg (fun σ : Equiv.Perm (Fin n) =>
        unifAvg (fun I : Fin n → Fin n => unifAvg fun e : Fin n → Bool =>
          signedSup 𝓗 x (fun i => |signCount I e i|) 1)) := (unifAvg_const _).symm
    _ = unifAvg (fun σ : Equiv.Perm (Fin n) =>
        unifAvg (fun I : Fin n → Fin n => unifAvg fun e : Fin n → Bool =>
          signedSup 𝓗 x (fun i => |signCount I e i|) σ⁻¹)) := congrArg unifAvg (funext key)
    _ = unifAvg (fun I : Fin n → Fin n => unifAvg fun e : Fin n → Bool =>
        unifAvg fun σ : Equiv.Perm (Fin n) =>
          signedSup 𝓗 x (fun i => |signCount I e i|) σ⁻¹) := by
        rw [unifAvg_comm]
        exact congrArg unifAvg (funext fun I => unifAvg_comm _)
    _ = _ := by
        refine congrArg unifAvg (funext fun I => congrArg unifAvg (funext fun e => ?_))
        exact unifAvg_comp_perm (Equiv.inv _) (fun τ => signedSup 𝓗 x _ τ)

/-! ### Step 5: the deterministic bound for sorted weights -/

/-- The extension of `ξ : Fin n → ℝ` by zero to `ℕ`. -/
noncomputable def extNat (ξ : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then ξ ⟨k, h⟩ else 0

/-- The summand `eᵢ h(x_{τ i})`, indexed by `ℕ` and extended by zero. -/
noncomputable def signedTerm (x : Fin n → 𝒳) (τ : Equiv.Perm (Fin n)) (e : Fin n → Bool) (i : ℕ)
    (h : 𝒳 → ℝ) : ℝ :=
  if hi : i < n then boolSign (e ⟨i, hi⟩) * h (x (τ ⟨i, hi⟩)) else 0

/-- The sum over `Fin n` as a sum over `range n`. -/
theorem sum_eq_sum_range_extNat (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (e : Fin n → Bool) (h : 𝒳 → ℝ) :
    ∑ i, ξ i * (boolSign (e i) * h (x (τ i))) =
      ∑ i ∈ range n, extNat ξ i * signedTerm x τ e i h := by
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp [extNat, signedTerm, hi']

/-- The sum over the first `k` positions as a sum over `range k`. -/
theorem sum_filter_eq_sum_range_signedTerm (x : Fin n → 𝒳) (τ : Equiv.Perm (Fin n))
    (e : Fin n → Bool) (h : 𝒳 → ℝ) {k : ℕ} (hk : k ≤ n) :
    ∑ i : Fin n with i.val < k, boolSign (e i) * h (x (τ i)) =
      ∑ i ∈ range k, signedTerm x τ e i h := by
  have hr : ∑ i ∈ range k, signedTerm x τ e i h =
      ∑ i ∈ range n, if i < k then signedTerm x τ e i h else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [hr, Finset.sum_filter, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp [signedTerm, hi']

/-- **Abel summation** for weights decreasing to zero:
`∑_{m ≤ i < N} aᵢ Fᵢ = ∑_{m ≤ k < N} (a_k − a_{k+1}) ∑_{m ≤ i ≤ k} Fᵢ` when `a_N = 0`. -/
theorem sum_Ico_mul_eq_abel (a F : ℕ → ℝ) {m N : ℕ} (hN : a N = 0) :
    ∑ i ∈ Ico m N, a i * F i =
      ∑ k ∈ Ico m N, (a k - a (k + 1)) * ∑ i ∈ Ico m (k + 1), F i := by
  have htel : ∀ i, i ≤ N → a i = ∑ k ∈ Ico i N, (a k - a (k + 1)) := by
    intro i hi
    rw [Finset.sum_Ico_eq_sum_range]
    have := Finset.sum_range_sub' (fun k => a (i + k)) (N - i)
    simp only [add_zero, Nat.add_sub_cancel' hi, hN, sub_zero] at this
    rw [← this]
    rfl
  calc ∑ i ∈ Ico m N, a i * F i
      = ∑ i ∈ Ico m N, ∑ k ∈ Ico i N, (a k - a (k + 1)) * F i :=
        Finset.sum_congr rfl fun i hi => by
          rw [htel i (Finset.mem_Ico.1 hi).2.le, Finset.sum_mul]
    _ = ∑ k ∈ Ico m N, ∑ i ∈ Ico m (k + 1), (a k - a (k + 1)) * F i :=
        Finset.sum_comm' (by intro i k; simp only [Finset.mem_Ico]; omega)
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]

/-- Abel summation under the supremum norm. -/
theorem supAbs_sum_Ico_le (a : ℕ → ℝ) (ha : Antitone a) (F : ℕ → (𝒳 → ℝ) → ℝ) {m N : ℕ}
    (hN : a N = 0) :
    supAbs 𝓗 (fun h => ∑ i ∈ Ico m N, a i * F i h) ≤
      ∑ k ∈ Ico m N, ENNReal.ofReal (a k - a (k + 1)) *
        supAbs 𝓗 (fun h => ∑ i ∈ Ico m (k + 1), F i h) := by
  simp_rw [sum_Ico_mul_eq_abel a _ hN]
  refine (supAbs_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [supAbs_const_mul, abs_of_nonneg (sub_nonneg.2 (ha (Nat.le_succ k)))]

/-- Changing one sign: if `X` and `Y` do not depend on `eⱼ`, then
`E_e ‖X‖_𝓗 ≤ E_e ‖eⱼ Y + X‖_𝓗` (Jensen's inequality over `eⱼ`, which has mean zero). -/
theorem unifAvg_supAbs_le_flip (j : Fin n) (X Y : (Fin n → Bool) → (𝒳 → ℝ) → ℝ)
    (hX : ∀ e, X (flipAt j e) = X e) (hY : ∀ e, Y (flipAt j e) = Y e) :
    unifAvg (fun e => supAbs 𝓗 (X e)) ≤
      unifAvg (fun e => supAbs 𝓗 fun h => boolSign (e j) * Y e h + X e h) := by
  have hflip : unifAvg (fun e => supAbs 𝓗 fun h => boolSign (e j) * Y e h + X e h) =
      unifAvg (fun e => supAbs 𝓗 fun h => -(boolSign (e j) * Y e h) + X e h) := by
    rw [← unifAvg_comp_perm (flipAt j)]
    simp only [hX, hY, boolSign_flipAt_self, neg_mul]
  have h2 : ∀ e, 2 * supAbs 𝓗 (X e) ≤ (supAbs 𝓗 fun h => boolSign (e j) * Y e h + X e h) +
      supAbs 𝓗 fun h => -(boolSign (e j) * Y e h) + X e h := by
    intro e
    have h2X : (2 : ℝ≥0∞) * supAbs 𝓗 (X e) = supAbs 𝓗 (fun h => 2 * X e h) := by
      rw [supAbs_const_mul]
      norm_num
    rw [h2X]
    refine le_trans (le_of_eq ?_) (supAbs_add_le _ _)
    congr 1
    funext h
    ring
  have h3 : 2 * unifAvg (fun e => supAbs 𝓗 (X e)) ≤
      2 * unifAvg (fun e => supAbs 𝓗 fun h => boolSign (e j) * Y e h + X e h) := by
    rw [← unifAvg_const_mul]
    refine (unifAvg_mono h2).trans (le_of_eq ?_)
    rw [unifAvg_add, ← hflip, two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h3

/-- **Contraction**: dropping the first `m` terms does not increase the Rademacher average,
`E_e ‖∑_{m ≤ i < k} eᵢ δ_{x_{τ i}}‖_𝓗 ≤ E_e ‖∑_{i < k} eᵢ δ_{x_{τ i}}‖_𝓗`. -/
theorem unifAvg_supAbs_Ico_le (x : Fin n → 𝒳) (τ : Equiv.Perm (Fin n)) {m k : ℕ}
    (hmk : m ≤ k) (hk : k ≤ n) :
    unifAvg (fun e => supAbs 𝓗 fun h => ∑ i ∈ Ico m k, signedTerm x τ e i h) ≤
      unifAvg (fun e => supAbs 𝓗 fun h => ∑ i ∈ range k, signedTerm x τ e i h) := by
  induction m with
  | zero => rw [Finset.range_eq_Ico]
  | succ m ih =>
    refine le_trans ?_ (ih (by omega))
    have hm : m < n := by omega
    have := unifAvg_supAbs_le_flip (𝓗 := 𝓗) ⟨m, hm⟩
      (fun e h => ∑ i ∈ Ico (m + 1) k, signedTerm x τ e i h) (fun _ h => h (x (τ ⟨m, hm⟩)))
      ?_ (fun _ => rfl)
    · refine this.trans (le_of_eq ?_)
      refine congrArg unifAvg (funext fun e => congrArg (supAbs 𝓗) (funext fun h => ?_))
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < k)]
      simp [signedTerm, hm]
    · intro e
      funext h
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.1 hi
      unfold signedTerm
      split_ifs with hin
      · rw [flipAt_of_ne]
        intro heq
        have := congrArg Fin.val heq
        simp only at this
        omega
      · rfl

/-- The unnormalized Rademacher average of the first `k` terms is `√k · permRadAvg 𝓗 x k`. -/
theorem unifAvg_supAbs_range_eq (x : Fin n → 𝒳) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    unifAvg (fun τ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
      supAbs 𝓗 fun h => ∑ i ∈ range k, signedTerm x τ e i h) =
      ENNReal.ofReal √(k : ℝ) * permRadAvg 𝓗 x k := by
  have hkpos : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hpr : permRadAvg 𝓗 x k = ENNReal.ofReal (√(k : ℝ))⁻¹ *
      unifAvg (fun τ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
        supAbs 𝓗 fun h => ∑ i ∈ range k, signedTerm x τ e i h) := by
    rw [permRadAvg_eq, ← unifAvg_const_mul]
    refine congrArg unifAvg (funext fun τ => ?_)
    rw [← unifAvg_const_mul]
    refine congrArg unifAvg (funext fun e => ?_)
    rw [← abs_of_pos (inv_pos.2 hkpos), ← supAbs_const_mul]
    refine congrArg (supAbs 𝓗) (funext fun h => ?_)
    rw [sum_filter_eq_sum_range_signedTerm x τ e h hk, abs_of_pos (inv_pos.2 hkpos)]
  rw [hpr, ← mul_assoc, ← ENNReal.ofReal_mul hkpos.le, mul_inv_cancel₀ hkpos.ne',
    ENNReal.ofReal_one, one_mul]

/-- `(t^{1/4})⁴ = t` for `t ≥ 0`. -/
theorem sqrt_sqrt_pow_four {t : ℝ} (ht : 0 ≤ t) : (√√t) ^ 4 = t := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt ht]

/-- The weight bound: if `a` is nonnegative and decreasing with `(k + 1) a_k⁴ ≤ q⁴`, then
`∑_{k < N} (a_k − a_{k+1}) √(k + 1) ≤ 2 q N^{1/4}` (the analogue of the `L_{2,1}` bound in the
proof of Lemma 2.9.1, p. 268, which Lemma 3.7.7 reuses; the fourth-moment form is this
library's). -/
theorem sum_range_sub_mul_sqrt_le (a : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k) {q : ℝ} (hq : 0 ≤ q)
    (haq : ∀ k : ℕ, ((k : ℝ) + 1) * a k ^ 4 ≤ q ^ 4) (N : ℕ) :
    ∑ k ∈ range N, (a k - a (k + 1)) * √((k : ℝ) + 1) ≤ 2 * q * √√(N : ℝ) := by
  have hsplit : ∀ N : ℕ, ∑ k ∈ range N, (a k - a (k + 1)) * √((k : ℝ) + 1) =
      ∑ k ∈ range N, a k * (√((k : ℝ) + 1) - √(k : ℝ)) - a N * √(N : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring
  have hterm : ∀ k : ℕ, a k * (√((k : ℝ) + 1) - √(k : ℝ)) ≤
      2 * q * (√√((k : ℝ) + 1) - √√(k : ℝ)) := by
    intro k
    set u := √√((k : ℝ) + 1) with hu
    set v := √√(k : ℝ) with hv
    have hu2 : u ^ 2 = √((k : ℝ) + 1) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hv2 : v ^ 2 = √(k : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hv0 : 0 ≤ v := Real.sqrt_nonneg _
    have huv : v ≤ u := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))
    have hu4 : u ^ 4 = (k : ℝ) + 1 := sqrt_sqrt_pow_four (by positivity)
    have hua : u * a k ≤ q := by
      have h4 : (u * a k) ^ 4 ≤ q ^ 4 := by
        rw [mul_pow, hu4]
        exact haq k
      exact (pow_le_pow_iff_left₀ (mul_nonneg (hv0.trans huv) (ha0 k)) hq
        (by norm_num)).1 h4
    rw [← hu2, ← hv2]
    nlinarith [mul_nonneg (sub_nonneg.2 hua) (sub_nonneg.2 huv),
      mul_nonneg (ha0 k) (sq_nonneg (u - v))]
  rw [hsplit N]
  have hfin : ∑ k ∈ range N, 2 * q * (√√((k : ℝ) + 1) - √√(k : ℝ)) = 2 * q * √√(N : ℝ) := by
    rw [← Finset.mul_sum]
    have := Finset.sum_range_sub (fun k : ℕ => √√(k : ℝ)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.sqrt_zero, sub_zero] at this
    rw [this]
  have hN0 : 0 ≤ a N * √(N : ℝ) := mul_nonneg (ha0 N) (Real.sqrt_nonneg _)
  linarith [Finset.sum_le_sum fun k (_ : k ∈ range N) => hterm k]

/-- Reindexing `k ↦ k + 1` from `[n₀ − 1, N)` to `[n₀, N]`. -/
theorem sum_Ico_pred_eq_sum_Icc {M : Type*} [AddCommMonoid M] (g : ℕ → M) {n₀ N : ℕ}
    (h1 : 1 ≤ n₀) : ∑ k ∈ Ico (n₀ - 1) N, g (k + 1) = ∑ K ∈ Icc n₀ N, g K := by
  refine Finset.sum_nbij' (fun k => k + 1) (fun K => K - 1) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro k hk
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
  all_goals omega

/-- `extNat ξ` is nonnegative for nonnegative `ξ`. -/
theorem extNat_nonneg {ξ : Fin n → ℝ} (hξ0 : ∀ i, 0 ≤ ξ i) (k : ℕ) : 0 ≤ extNat ξ k := by
  unfold extNat
  split_ifs
  · exact hξ0 _
  · exact le_rfl

/-- `extNat ξ` is decreasing for nonnegative decreasing `ξ`. -/
theorem extNat_antitone {ξ : Fin n → ℝ} (hξ0 : ∀ i, 0 ≤ ξ i) (hξ : Antitone ξ) :
    Antitone (extNat ξ) := by
  intro k l hkl
  unfold extNat
  split_ifs with hl hk hk
  · exact hξ (Fin.mk_le_mk.2 hkl)
  · omega
  · exact hξ0 _
  · exact le_rfl

/-- `extNat ξ` vanishes at `n`. -/
theorem extNat_self (ξ : Fin n → ℝ) : extNat ξ n = 0 := by simp [extNat]

/-- The bound `(k + 1) ξₖ⁴ ≤ q⁴` passes to the extension by zero. -/
theorem extNat_pow_four_le {ξ : Fin n → ℝ} {q : ℝ}
    (hξq : ∀ i : Fin n, ((i : ℝ) + 1) * ξ i ^ 4 ≤ q ^ 4) (k : ℕ) :
    ((k : ℝ) + 1) * extNat ξ k ^ 4 ≤ q ^ 4 := by
  unfold extNat
  split_ifs with hk
  · exact hξq ⟨k, hk⟩
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- The total Abel weight: for `a = extNat ξ` with `ξ` nonnegative, decreasing and
`(i + 1) ξᵢ⁴ ≤ q⁴`, `∑_{n₀ ≤ K ≤ n} (a_{K−1} − a_K) √K ≤ 2 q n^{1/4}`. -/
theorem sum_Icc_extNat_sub_mul_sqrt_le {ξ : Fin n → ℝ} (hξ0 : ∀ i, 0 ≤ ξ i) (hξ : Antitone ξ)
    {q : ℝ} (hq : 0 ≤ q) (hξq : ∀ i : Fin n, ((i : ℝ) + 1) * ξ i ^ 4 ≤ q ^ 4) {n₀ : ℕ}
    (h1 : 1 ≤ n₀) :
    ∑ K ∈ Icc n₀ n, (extNat ξ (K - 1) - extNat ξ K) * √(K : ℝ) ≤ 2 * q * √√(n : ℝ) := by
  have hanti := extNat_antitone hξ0 hξ
  rw [← sum_Ico_pred_eq_sum_Icc (fun K => (extNat ξ (K - 1) - extNat ξ K) * √(K : ℝ)) h1]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_
    (sum_range_sub_mul_sqrt_le _ (extNat_nonneg hξ0) hq (extNat_pow_four_le hξq) n)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2
    (Finset.mem_Ico.1 hk).2) fun k _ _ => ?_
  exact mul_nonneg (sub_nonneg.2 (hanti (Nat.le_succ k))) (Real.sqrt_nonneg _)

/-- **The deterministic bound, weighted form** (proofs of Lemma 2.9.1, p. 268, and
Lemma 3.7.7, p. 500): for nonnegative decreasing weights with `(i + 1) ξᵢ⁴ ≤ q⁴`, `a = extNat ξ`
and `1 ≤ n₀ ≤ n`,
`E_τ E_e ‖∑ᵢ ξᵢ eᵢ δ_{x_{τ i}}‖_𝓗 ≤ q (n₀ − 1) ℙₙ‖δₓ‖_𝓗 + ∑_{n₀ ≤ K ≤ n} (a_{K−1} − a_K) √K R_K`,
where `R_K` is `permRadAvg 𝓗 x K`. -/
theorem permSignedSup_le_weighted_of_antitone (x : Fin n → 𝒳) (ξ : Fin n → ℝ)
    (hξ0 : ∀ i, 0 ≤ ξ i) (hξ : Antitone ξ) {q : ℝ} (hq : 0 ≤ q)
    (hξq : ∀ i : Fin n, ((i : ℝ) + 1) * ξ i ^ 4 ≤ q ^ 4) {n₀ : ℕ} (h1 : 1 ≤ n₀) (h2 : n₀ ≤ n) :
    permSignedSup 𝓗 x ξ ≤ ENNReal.ofReal q * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x) +
      ∑ K ∈ Icc n₀ n,
        ENNReal.ofReal ((extNat ξ (K - 1) - extNat ξ K) * √(K : ℝ)) * permRadAvg 𝓗 x K := by
  set a := extNat ξ with ha_def
  set m := n₀ - 1 with hm_def
  have hmn : m ≤ n := by omega
  have ha0 : ∀ k, 0 ≤ a k := extNat_nonneg hξ0
  have hanti : Antitone a := extNat_antitone hξ0 hξ
  have haN : a n = 0 := extNat_self ξ
  have haq : ∀ k : ℕ, ((k : ℝ) + 1) * a k ^ 4 ≤ q ^ 4 := extNat_pow_four_le hξq
  have haq' : ∀ k, a k ≤ q := by
    intro k
    have h4 : a k ^ 4 ≤ q ^ 4 := by
      have := haq k
      have : a k ^ 4 ≤ ((k : ℝ) + 1) * a k ^ 4 := by
        have : 0 ≤ a k ^ 4 := by positivity
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith
    exact (pow_le_pow_iff_left₀ (ha0 k) hq (by norm_num)).1 h4
  -- the pointwise split
  have hpt : ∀ τ e, (supAbs 𝓗 fun h => ∑ i, ξ i * (boolSign (e i) * h (x (τ i)))) ≤
      ∑ i ∈ range m, ENNReal.ofReal q * supAbs 𝓗 (signedTerm x τ e i) +
      ∑ k ∈ Ico m n, ENNReal.ofReal (a k - a (k + 1)) *
        supAbs 𝓗 (fun h => ∑ i ∈ Ico m (k + 1), signedTerm x τ e i h) := by
    intro τ e
    simp_rw [sum_eq_sum_range_extNat x ξ τ e, ← Finset.sum_range_add_sum_Ico _ hmn]
    refine (supAbs_add_le _ _).trans (add_le_add ?_ (supAbs_sum_Ico_le a hanti _ haN))
    refine (supAbs_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [supAbs_const_mul, abs_of_nonneg (ha0 i)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (haq' i)) _
  -- the first part
  have henv : ∀ i ∈ range m, unifAvg (fun τ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
      ENNReal.ofReal q * supAbs 𝓗 (signedTerm x τ e i)) = ENNReal.ofReal q * envAvg 𝓗 x := by
    intro i hi
    have hi' : i < n := by have := Finset.mem_range.1 hi; omega
    have hS : ∀ τ e, supAbs 𝓗 (signedTerm x τ e i) =
        supAbs 𝓗 (fun h => h (x (τ ⟨i, hi'⟩))) := by
      intro τ e
      have hst : signedTerm x τ e i = fun h => boolSign (e ⟨i, hi'⟩) * h (x (τ ⟨i, hi'⟩)) := by
        funext h
        simp [signedTerm, hi']
      rw [hst, supAbs_const_mul, abs_boolSign, ENNReal.ofReal_one, one_mul]
    simp only [hS, unifAvg_const_mul, unifAvg_const]
    rw [envAvg_eq, unifAvg_perm_apply ⟨i, hi'⟩ (fun l => supAbs 𝓗 fun h => h (x l))]
  -- the second part
  have hR : ∀ k ∈ Ico m n, unifAvg (fun τ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
      ENNReal.ofReal (a k - a (k + 1)) *
        supAbs 𝓗 (fun h => ∑ i ∈ Ico m (k + 1), signedTerm x τ e i h)) ≤
      ENNReal.ofReal ((a k - a (k + 1)) * √((k : ℝ) + 1)) * permRadAvg 𝓗 x (k + 1) := by
    intro k hk
    have hk' := Finset.mem_Ico.1 hk
    simp only [unifAvg_const_mul]
    rw [ENNReal.ofReal_mul (sub_nonneg.2 (hanti (Nat.le_succ k))), mul_assoc]
    refine mul_le_mul_right ?_ _
    calc unifAvg (fun τ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
          supAbs 𝓗 (fun h => ∑ i ∈ Ico m (k + 1), signedTerm x τ e i h))
        ≤ unifAvg (fun τ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
          supAbs 𝓗 (fun h => ∑ i ∈ range (k + 1), signedTerm x τ e i h)) :=
          unifAvg_mono fun τ => unifAvg_supAbs_Ico_le x τ (by omega) (by omega)
      _ = ENNReal.ofReal √((k + 1 : ℕ) : ℝ) * permRadAvg 𝓗 x (k + 1) :=
          unifAvg_supAbs_range_eq x (by omega) (by omega)
      _ = ENNReal.ofReal √((k : ℝ) + 1) * permRadAvg 𝓗 x (k + 1) := by
          push_cast
          rfl
  calc permSignedSup 𝓗 x ξ
      ≤ unifAvg (fun τ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
          ∑ i ∈ range m, ENNReal.ofReal q * supAbs 𝓗 (signedTerm x τ e i) +
          ∑ k ∈ Ico m n, ENNReal.ofReal (a k - a (k + 1)) *
            supAbs 𝓗 (fun h => ∑ i ∈ Ico m (k + 1), signedTerm x τ e i h)) :=
        unifAvg_mono fun τ => unifAvg_mono fun e => hpt τ e
    _ = ∑ i ∈ range m, unifAvg (fun τ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
          ENNReal.ofReal q * supAbs 𝓗 (signedTerm x τ e i)) +
        ∑ k ∈ Ico m n, unifAvg (fun τ : Equiv.Perm (Fin n) => unifAvg fun e : Fin n → Bool =>
          ENNReal.ofReal (a k - a (k + 1)) *
            supAbs 𝓗 (fun h => ∑ i ∈ Ico m (k + 1), signedTerm x τ e i h)) := by
        simp only [unifAvg_add, unifAvg_sum]
    _ ≤ ∑ i ∈ range m, ENNReal.ofReal q * envAvg 𝓗 x +
        ∑ k ∈ Ico m n,
          ENNReal.ofReal ((a k - a (k + 1)) * √((k : ℝ) + 1)) * permRadAvg 𝓗 x (k + 1) :=
        add_le_add (le_of_eq (Finset.sum_congr rfl henv)) (Finset.sum_le_sum hR)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← sum_Ico_pred_eq_sum_Icc _ h1]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [hm_def, ENNReal.natCast_sub, Nat.cast_one]
        ring

/-- **The deterministic bound** (proofs of Lemma 2.9.1, p. 268, and Lemma 3.7.7, p. 500): for
nonnegative decreasing weights with `(i + 1) ξᵢ⁴ ≤ q⁴` and `1 ≤ n₀ ≤ n`,
`E_τ E_e ‖∑ᵢ ξᵢ eᵢ δ_{x_{τ i}}‖_𝓗 ≤ q ((n₀ − 1) ℙₙ‖δₓ‖_𝓗 + 2 n^{1/4} max_{n₀ ≤ k ≤ n} R_k)`, where
`R_k` is `permRadAvg 𝓗 x k`. -/
theorem permSignedSup_le_of_antitone (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (hξ0 : ∀ i, 0 ≤ ξ i)
    (hξ : Antitone ξ) {q : ℝ} (hq : 0 ≤ q) (hξq : ∀ i : Fin n, ((i : ℝ) + 1) * ξ i ^ 4 ≤ q ^ 4)
    {n₀ : ℕ} (h1 : 1 ≤ n₀) (h2 : n₀ ≤ n) :
    permSignedSup 𝓗 x ξ ≤ ENNReal.ofReal q * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x +
      ENNReal.ofReal (2 * √√(n : ℝ)) * ⨆ k ∈ Icc n₀ n, permRadAvg 𝓗 x k) := by
  refine (permSignedSup_le_weighted_of_antitone x ξ hξ0 hξ hq hξq h1 h2).trans ?_
  set R := ⨆ k ∈ Icc n₀ n, permRadAvg 𝓗 x k with hR
  have hanti := extNat_antitone hξ0 hξ
  have hsum : ∑ K ∈ Icc n₀ n,
      ENNReal.ofReal ((extNat ξ (K - 1) - extNat ξ K) * √(K : ℝ)) * permRadAvg 𝓗 x K ≤
      ENNReal.ofReal (2 * q * √√(n : ℝ)) * R := by
    calc _ ≤ ∑ K ∈ Icc n₀ n,
          ENNReal.ofReal ((extNat ξ (K - 1) - extNat ξ K) * √(K : ℝ)) * R :=
          Finset.sum_le_sum fun K hK => mul_le_mul_right
            (le_iSup₂_of_le (f := fun k _ => permRadAvg 𝓗 x k) K hK le_rfl) _
      _ = ENNReal.ofReal (∑ K ∈ Icc n₀ n, (extNat ξ (K - 1) - extNat ξ K) * √(K : ℝ)) * R := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun K _ =>
            mul_nonneg (sub_nonneg.2 (hanti (Nat.sub_le K 1))) (Real.sqrt_nonneg _)]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (sum_Icc_extNat_sub_mul_sqrt_le hξ0 hξ hq hξq h1)) _
  have h2q : ENNReal.ofReal (2 * q * √√(n : ℝ)) =
      ENNReal.ofReal q * ENNReal.ofReal (2 * √√(n : ℝ)) := by
    rw [← ENNReal.ofReal_mul hq]
    ring_nf
  calc _ ≤ ENNReal.ofReal q * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x) +
        ENNReal.ofReal (2 * q * √√(n : ℝ)) * R := add_le_add le_rfl hsum
    _ = _ := by
        rw [h2q]
        ring

/-- The permutation sorting `ξ` decreasingly. -/
noncomputable def sortPerm (ξ : Fin n → ℝ) : Equiv.Perm (Fin n) := Tuple.sort fun i => -ξ i

/-- `ξ ∘ sortPerm ξ` is decreasing. -/
theorem antitone_comp_sortPerm (ξ : Fin n → ℝ) : Antitone fun i => ξ (sortPerm ξ i) :=
  fun i j hij => by
    have := Tuple.monotone_sort (fun i => -ξ i) hij
    simp only [Function.comp_apply] at this
    show ξ (Tuple.sort (fun i => -ξ i) j) ≤ ξ (Tuple.sort (fun i => -ξ i) i)
    linarith

/-- For the `i`-th largest weight `ξ_(i)` (counted from `0`), `(i + 1) ξ_(i)⁴ ≤ ∑ⱼ ξⱼ⁴`. -/
theorem sorted_pow_four_le (ξ : Fin n → ℝ) (hξ0 : ∀ i, 0 ≤ ξ i) (i : Fin n) :
    ((i : ℝ) + 1) * ξ (sortPerm ξ i) ^ 4 ≤ (√√(∑ j, ξ j ^ 4)) ^ 4 := by
  have hanti := antitone_comp_sortPerm ξ
  rw [sqrt_sqrt_pow_four (Finset.sum_nonneg fun i _ => by positivity)]
  calc ((i : ℝ) + 1) * ξ (sortPerm ξ i) ^ 4 = ∑ j ∈ Finset.Iic i, ξ (sortPerm ξ i) ^ 4 := by
        rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ j ∈ Finset.Iic i, ξ (sortPerm ξ j) ^ 4 := Finset.sum_le_sum fun j hj =>
        pow_le_pow_left₀ (hξ0 _) (hanti (Finset.mem_Iic.1 hj)) 4
    _ ≤ ∑ j, ξ (sortPerm ξ j) ^ 4 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun j _ _ => by positivity
    _ = ∑ j, ξ j ^ 4 := Equiv.sum_comp (sortPerm ξ) (fun j => ξ j ^ 4)

/-- The decreasing rearrangement of `ξ`, extended by zero to `ℕ`: `sortedWeight ξ k = ξ_(k)`. -/
noncomputable def sortedWeight (ξ : Fin n → ℝ) : ℕ → ℝ := extNat fun i => ξ (sortPerm ξ i)

/-- The Abel weight `c_K(ξ) = (ξ_(K−1) − ξ_(K)) √K` of the sample size `K` (order statistics
counted from `0`, with `ξ_(n) = 0`). -/
noncomputable def abelCoef (ξ : Fin n → ℝ) (K : ℕ) : ℝ :=
  (sortedWeight ξ (K - 1) - sortedWeight ξ K) * √(K : ℝ)

/-- The Abel weights of nonnegative weights are nonnegative. -/
theorem abelCoef_nonneg {ξ : Fin n → ℝ} (hξ0 : ∀ i, 0 ≤ ξ i) (K : ℕ) : 0 ≤ abelCoef ξ K :=
  mul_nonneg (sub_nonneg.2 (extNat_antitone (fun _ => hξ0 _) (antitone_comp_sortPerm ξ)
    (Nat.sub_le K 1))) (Real.sqrt_nonneg _)

/-- `∑_{n₀ ≤ K ≤ n} c_K(ξ) ≤ 2 (∑ⱼ ξⱼ⁴)^{1/4} n^{1/4}`. -/
theorem sum_abelCoef_le {ξ : Fin n → ℝ} (hξ0 : ∀ i, 0 ≤ ξ i) {n₀ : ℕ} (h1 : 1 ≤ n₀) :
    ∑ K ∈ Icc n₀ n, abelCoef ξ K ≤ 2 * √√(∑ j, ξ j ^ 4) * √√(n : ℝ) :=
  sum_Icc_extNat_sub_mul_sqrt_le (fun _ => hξ0 _) (antitone_comp_sortPerm ξ)
    (Real.sqrt_nonneg _) (sorted_pow_four_le ξ hξ0) h1

/-- **The deterministic bound for arbitrary nonnegative weights, weighted form**:
`E_τ E_e ‖∑ᵢ ξᵢ eᵢ δ_{x_{τ i}}‖_𝓗 ≤
  (∑ⱼ ξⱼ⁴)^{1/4} (n₀ − 1) ℙₙ‖δₓ‖_𝓗 + ∑_{n₀ ≤ K ≤ n} c_K(ξ) permRadAvg 𝓗 x K`. -/
theorem permSignedSup_le_weighted (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (hξ0 : ∀ i, 0 ≤ ξ i)
    {n₀ : ℕ} (h1 : 1 ≤ n₀) (h2 : n₀ ≤ n) :
    permSignedSup 𝓗 x ξ ≤ ENNReal.ofReal (√√(∑ i, ξ i ^ 4)) * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x) +
      ∑ K ∈ Icc n₀ n, ENNReal.ofReal (abelCoef ξ K) * permRadAvg 𝓗 x K := by
  rw [← permSignedSup_comp x ξ (sortPerm ξ)]
  exact permSignedSup_le_weighted_of_antitone x _ (fun _ => hξ0 _) (antitone_comp_sortPerm ξ)
    (Real.sqrt_nonneg _) (sorted_pow_four_le ξ hξ0) h1 h2

/-- **The deterministic bound for arbitrary nonnegative weights.** Sorting the weights
decreasingly (`ξ ↦ ξ ∘ π`, which leaves `permSignedSup` unchanged) and using
`(i + 1) ξ_(i)⁴ ≤ ∑ⱼ ξⱼ⁴` for the `i`-th largest weight `ξ_(i)` (counted from `0`),
`E_τ E_e ‖∑ᵢ ξᵢ eᵢ δ_{x_{τ i}}‖_𝓗 ≤ (∑ⱼ ξⱼ⁴)^{1/4}
  ((n₀ − 1) ℙₙ‖δₓ‖_𝓗 + 2 n^{1/4} max_{n₀ ≤ k ≤ n} permRadAvg 𝓗 x k)`. -/
theorem permSignedSup_le (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (hξ0 : ∀ i, 0 ≤ ξ i) {n₀ : ℕ}
    (h1 : 1 ≤ n₀) (h2 : n₀ ≤ n) :
    permSignedSup 𝓗 x ξ ≤ ENNReal.ofReal (√√(∑ i, ξ i ^ 4)) * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x +
      ENNReal.ofReal (2 * √√(n : ℝ)) * ⨆ k ∈ Icc n₀ n, permRadAvg 𝓗 x k) := by
  rw [← permSignedSup_comp x ξ (sortPerm ξ)]
  exact permSignedSup_le_of_antitone x _ (fun _ => hξ0 _) (antitone_comp_sortPerm ξ)
    (Real.sqrt_nonneg _) (sorted_pow_four_le ξ hξ0) h1 h2

/-! ### Step 6: moments of the bootstrap multipliers -/

/-- **Fourth moment of the bootstrap multipliers**: `E_I E_e ∑ᵢ Wᵢ(I, e)⁴ ≤ 6n`. Given `I`, the
Rademacher fourth moment bound gives `E_e Wᵢ⁴ ≤ 3 Mᵢ²` with `Mᵢ = #{j : I j = i}`, and
`E_I ∑ᵢ Mᵢ² = ∑_{a, c} P(I a = I c) ≤ 2n`. -/
theorem avg_sum_signCount_pow_four_le :
    (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I : Fin n → Fin n,
      (Fintype.card (Fin n → Bool) : ℝ)⁻¹ * ∑ e : Fin n → Bool, ∑ i, signCount I e i ^ 4 ≤
        6 * n := by
  set N := (Fintype.card (Fin n → Fin n) : ℝ) with hN_def
  set B := (Fintype.card (Fin n → Bool) : ℝ) with hB_def
  have hB : 0 < B := by
    rw [hB_def]
    exact_mod_cast Fintype.card_pos
  have hN : 0 < N := by
    have : Nonempty (Fin n → Fin n) := ⟨id⟩
    rw [hN_def]
    exact_mod_cast Fintype.card_pos
  have hI : ∀ I : Fin n → Fin n, B⁻¹ * ∑ e : Fin n → Bool, ∑ i, signCount I e i ^ 4 ≤
      3 * ∑ a, ∑ c, (if I a = I c then 1 else 0 : ℝ) := by
    intro I
    have hW : ∀ e i, signCount I e i =
        ∑ j, (if I j = i then (1 : ℝ) else 0) * boolSign (e j) := by
      intro e i
      simp only [signCount, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    calc B⁻¹ * ∑ i, ∑ e : Fin n → Bool, signCount I e i ^ 4
        ≤ B⁻¹ * ∑ i, B * (3 * (∑ j, (if I j = i then (1 : ℝ) else 0) ^ 2) ^ 2) := by
          gcongr with i
          simp_rw [hW]
          exact sum_rademacher_pow_four_le _ fun j => by split_ifs <;> norm_num
      _ = 3 * ∑ i, (∑ j, (if I j = i then (1 : ℝ) else 0)) ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> norm_num
      _ = 3 * ∑ a, ∑ c, (if I a = I c then 1 else 0 : ℝ) := by
          congr 1
          simp_rw [sq, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ite_true]
          by_cases hac : I a = I c
          · simp [hac]
          · simp [hac, Ne.symm hac]
  have hpair : ∀ a c : Fin n, N⁻¹ * ∑ I : Fin n → Fin n, (if I a = I c then 1 else 0 : ℝ) ≤
      (if a = c then 1 else 0) + (n : ℝ)⁻¹ := by
    intro a c
    by_cases hac : a = c
    · subst hac
      simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← hN_def, inv_mul_cancel₀ hN.ne']
      have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      linarith
    · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos a).ne'
      have h := natCast_mul_sum_ite_eq hac
      have hs : ∑ I : Fin n → Fin n, (if I a = I c then 1 else 0 : ℝ) = N / n := by
        rw [eq_div_iff hn, mul_comm]
        exact h
      rw [hs, ite_eq_right hac, zero_add, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hN.ne',
        one_mul]
  calc N⁻¹ * ∑ I : Fin n → Fin n, B⁻¹ * ∑ e : Fin n → Bool, ∑ i, signCount I e i ^ 4
      ≤ N⁻¹ * ∑ I : Fin n → Fin n, 3 * ∑ a, ∑ c, (if I a = I c then 1 else 0 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => hI I) (by positivity)
    _ = 3 * ∑ a, ∑ c, N⁻¹ * ∑ I : Fin n → Fin n, (if I a = I c then 1 else 0 : ℝ) := by
        simp only [Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun I _ => by ring
    _ ≤ 3 * ∑ a : Fin n, ∑ c : Fin n, ((if a = c then 1 else 0) + (n : ℝ)⁻¹) := by
        gcongr with a _ c _
        exact hpair a c
    _ = 6 * n := by
        have hc : ∀ a : Fin n, ∑ c : Fin n, ((if a = c then 1 else 0) + (n : ℝ)⁻¹) = 2 := by
          intro a
          have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos a).ne'
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rw [mul_inv_cancel₀ hn]
          norm_num
        simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Jensen's inequality for the square root under a uniform average. -/
theorem avg_sqrt_le {W : Type*} [Fintype W] [Nonempty W] (X : W → ℝ) (hX : ∀ w, 0 ≤ X w) :
    (Fintype.card W : ℝ)⁻¹ * ∑ w, √(X w) ≤ √((Fintype.card W : ℝ)⁻¹ * ∑ w, X w) := by
  have hc : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun w => √(X w))
  have hsq : ∀ w, √(X w) ^ 2 = X w := fun w => Real.sq_sqrt (hX w)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hsq] at hcs
  rw [mul_pow]
  calc ((Fintype.card W : ℝ)⁻¹) ^ 2 * (∑ w, √(X w)) ^ 2
      ≤ ((Fintype.card W : ℝ)⁻¹) ^ 2 * ((Fintype.card W : ℝ) * ∑ w, X w) := by gcongr
    _ = (Fintype.card W : ℝ)⁻¹ * ∑ w, X w := by
        field_simp

/-- Jensen's inequality for `t ↦ t^{1/4}` under a uniform average. -/
theorem avg_sqrt_sqrt_le {W : Type*} [Fintype W] [Nonempty W] (X : W → ℝ)
    (hX : ∀ w, 0 ≤ X w) :
    (Fintype.card W : ℝ)⁻¹ * ∑ w, √√(X w) ≤ √√((Fintype.card W : ℝ)⁻¹ * ∑ w, X w) :=
  (avg_sqrt_le (fun w => √(X w)) fun _ => Real.sqrt_nonneg _).trans
    (Real.sqrt_le_sqrt (avg_sqrt_le X hX))

/-- Homogeneity of the uniform average, with the constant on the right. -/
theorem unifAvg_mul_const {W : Type*} [Fintype W] (f : W → ℝ≥0∞) (c : ℝ≥0∞) :
    unifAvg (fun w => f w * c) = unifAvg f * c := by
  simp only [mul_comm _ c, unifAvg_const_mul]

/-- `n^{-1/4}` in `ℝ≥0∞` as a real fourth root. -/
theorem natCast_rpow_neg_quarter (hn : 0 < n) :
    (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) = ENNReal.ofReal (√√(n : ℝ))⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hn', Real.rpow_neg hn'.le,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]
  norm_num

/-! ### The maximal inequality -/

/-- Jensen's inequality with the fourth moment bound: `E_I E_e (∑ᵢ Wᵢ⁴)^{1/4} ≤ (6n)^{1/4}`. -/
theorem unifAvg_sqrt_sqrt_sum_signCount_le :
    unifAvg (fun I : Fin n → Fin n => unifAvg fun e : Fin n → Bool =>
      ENNReal.ofReal (√√(∑ i, signCount I e i ^ 4))) ≤ ENNReal.ofReal (√√(6 * n)) := by
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  set Q : (Fin n → Fin n) → (Fin n → Bool) → ℝ := fun I e => ∑ i, signCount I e i ^ 4 with hQ
  have hQ0 : ∀ I e, 0 ≤ Q I e := fun I e => Finset.sum_nonneg fun i _ => by positivity
  simp only [unifAvg_ofReal _ (fun e => Real.sqrt_nonneg _)]
  rw [unifAvg_ofReal]
  swap
  · intro I
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => Real.sqrt_nonneg _)
  refine ENNReal.ofReal_le_ofReal ?_
  calc (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I : Fin n → Fin n,
        (Fintype.card (Fin n → Bool) : ℝ)⁻¹ * ∑ e : Fin n → Bool, √√(Q I e)
      ≤ (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I : Fin n → Fin n,
        √√((Fintype.card (Fin n → Bool) : ℝ)⁻¹ * ∑ e : Fin n → Bool, Q I e) := by
        gcongr with I
        exact avg_sqrt_sqrt_le _ (hQ0 I)
    _ ≤ √√((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I : Fin n → Fin n,
        (Fintype.card (Fin n → Bool) : ℝ)⁻¹ * ∑ e : Fin n → Bool, Q I e) :=
        avg_sqrt_sqrt_le _ fun I =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hQ0 I e)
    _ ≤ √√(6 * n) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt avg_sum_signCount_pow_four_le)

/-- The constants: `c = 2 n^{-1/2} (6n)^{1/4}` satisfies `c ≤ 4 n^{-1/4}` and
`c · 2 n^{1/4} ≤ 8`. -/
theorem bootConst_le (hn : 0 < n) :
    ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * ENNReal.ofReal (√√(6 * n))) ≤
        4 * (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) ∧
      ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * ENNReal.ofReal (√√(6 * n))) *
        ENNReal.ofReal (2 * √√(n : ℝ)) ≤ 8 := by
  set s := √√(n : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  have hsq : √(n : ℝ) = s ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have h6 : √√(6 * (n : ℝ)) = √√6 * s := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Real.sqrt_nonneg _)]
  have h62 : √√(6 : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  set c := ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * ENNReal.ofReal (√√(6 * n))) with hc
  have hc' : c = 2 * ENNReal.ofReal (√√6 * s⁻¹) := by
    rw [hc, h6, hsq, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  constructor
  · rw [hc', natCast_rpow_neg_quarter hn, ← hs, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h62 (by positivity))
  · rw [hc', mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have : √√6 * s⁻¹ * (2 * s) = 2 * √√6 := by field_simp
    rw [this, show (8 : ℝ≥0∞) = 2 * 4 by norm_num]
    refine mul_le_mul_right ?_ _
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Steps 1–4 combined: `E_M ‖Ĝₙ‖_𝓗 ≤ 2 n^{-1/2} E_{I,e} E_τ E_{e'} ‖∑ᵢ |Wᵢ| e'ᵢ δ_{x_{τ i}}‖_𝓗`. -/
theorem bootSupMean_le_permSignedSup (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) :
    bootSupMean 𝓗 x ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * unifAvg fun I : Fin n → Fin n =>
      unifAvg fun e : Fin n → Bool => permSignedSup 𝓗 x fun i => |signCount I e i|) := by
  refine (bootSupMean_le_two_mul 𝓗 x).trans (le_of_eq ?_)
  have hreg : ∀ (I : Fin n → Fin n) (e : Fin n → Bool),
      (supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (x (I j))) =
        supAbs 𝓗 fun h => ∑ i, signCount I e i * h (x i) := fun I e =>
    congrArg (supAbs 𝓗) (funext fun h => sum_boolSign_mul_eq_sum_signCount I e fun i => h (x i))
  simp only [hreg]
  rw [congrArg unifAvg (funext fun I => unifAvg_supAbs_signCount (𝓗 := 𝓗) x I),
    unifAvg_signedSup_eq]

/-- **The data-free bootstrap weights.** `bootWeight n K = 2 n^{-1/2} E_{I,e} c_K(|W(I, e)|)`,
the average over the bootstrap multipliers `Wᵢ(I, e) = ∑_{j : I j = i} eⱼ` of the Abel weight
`c_K(ξ) = (ξ_(K−1) − ξ_(K)) √K` (`abelCoef`) of the sample size `K`. It depends only on `n`
and `K`, not on the data or the class. -/
noncomputable def bootWeight (n K : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * unifAvg fun I : Fin n → Fin n =>
    unifAvg fun e : Fin n → Bool => ENNReal.ofReal (abelCoef (fun i => |signCount I e i|) K))

/-- The bootstrap weights of the sample sizes `n₀ ≤ K ≤ n` sum to at most `8`. -/
theorem sum_bootWeight_le {n₀ : ℕ} (h1 : 1 ≤ n₀) (h2 : n₀ ≤ n) :
    ∑ K ∈ Icc n₀ n, bootWeight n K ≤ 8 := by
  have hn : 0 < n := by omega
  have hpt : ∀ (I : Fin n → Fin n) (e : Fin n → Bool),
      ∑ K ∈ Icc n₀ n, ENNReal.ofReal (abelCoef (fun i => |signCount I e i|) K) ≤
        ENNReal.ofReal (√√(∑ i, signCount I e i ^ 4)) * ENNReal.ofReal (2 * √√(n : ℝ)) := by
    intro I e
    rw [← ENNReal.ofReal_sum_of_nonneg fun K _ => abelCoef_nonneg (fun i => abs_nonneg _) K,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal
      ((sum_abelCoef_le (fun i => abs_nonneg _) h1).trans (le_of_eq ?_))
    have hq : ∑ i, |signCount I e i| ^ 4 = ∑ i, signCount I e i ^ 4 :=
      Finset.sum_congr rfl fun i _ => Even.pow_abs ⟨2, rfl⟩ _
    rw [hq]
    ring
  calc ∑ K ∈ Icc n₀ n, bootWeight n K
      = ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * unifAvg fun I : Fin n → Fin n =>
          unifAvg fun e : Fin n → Bool => ∑ K ∈ Icc n₀ n,
            ENNReal.ofReal (abelCoef (fun i => |signCount I e i|) K)) := by
        simp only [bootWeight, unifAvg_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * unifAvg fun I : Fin n → Fin n =>
          unifAvg fun e : Fin n → Bool => ENNReal.ofReal (√√(∑ i, signCount I e i ^ 4)) *
            ENNReal.ofReal (2 * √√(n : ℝ))) :=
        mul_le_mul_right (mul_le_mul_right
          (unifAvg_mono fun I => unifAvg_mono fun e => hpt I e) _) _
    _ = ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * unifAvg fun I : Fin n → Fin n =>
          unifAvg fun e : Fin n → Bool => ENNReal.ofReal (√√(∑ i, signCount I e i ^ 4))) *
            ENNReal.ofReal (2 * √√(n : ℝ)) := by
        simp only [unifAvg_mul_const]
        ring
    _ ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * ENNReal.ofReal (√√(6 * n))) *
          ENNReal.ofReal (2 * √√(n : ℝ)) :=
        mul_le_mul_left (mul_le_mul_right
          (mul_le_mul_right unifAvg_sqrt_sqrt_sum_signCount_le _) _) _
    _ ≤ 8 := (bootConst_le hn).2

/-- **A finite-sample maximal inequality for the empirical bootstrap, weighted form.** For data
`x : Fin n → 𝒳`, an arbitrary class `𝓗` and `1 ≤ n₀ ≤ n`,
`E_M ‖Ĝₙ‖_𝓗 ≤ 4 (n₀ − 1) n^{-1/4} ℙₙ‖δₓ‖_𝓗 + ∑_{n₀ ≤ K ≤ n} w_K R_K`,
with `R_K = permRadAvg 𝓗 x K` and the data-free weights `w_K = bootWeight n K`, whose sum is at
most `8` (`sum_bootWeight_le`). This intermediate weighted form is not stated in
van der Vaart and Wellner (2023): since the multipliers `Wᵢ` do not depend on the data, the Abel
weights of the proof of Lemma 2.9.1 (p. 268) average to data-free constants. -/
theorem bootSupMean_le_weighted (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) {n₀ : ℕ} (h1 : 1 ≤ n₀)
    (h2 : n₀ ≤ n) :
    bootSupMean 𝓗 x ≤ 4 * (n₀ - 1 : ℝ≥0∞) * (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) * envAvg 𝓗 x +
      ∑ K ∈ Icc n₀ n, bootWeight n K * permRadAvg 𝓗 x K := by
  have hn : 0 < n := by omega
  set E := (n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x with hE
  calc bootSupMean 𝓗 x
      ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * unifAvg fun I : Fin n → Fin n =>
          unifAvg fun e : Fin n → Bool => permSignedSup 𝓗 x fun i => |signCount I e i|) :=
        bootSupMean_le_permSignedSup 𝓗 x
    _ ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * unifAvg fun I : Fin n → Fin n =>
          unifAvg fun e : Fin n → Bool =>
            ENNReal.ofReal (√√(∑ i, signCount I e i ^ 4)) * E +
            ∑ K ∈ Icc n₀ n,
              ENNReal.ofReal (abelCoef (fun i => |signCount I e i|) K) * permRadAvg 𝓗 x K) := by
        refine mul_le_mul_right (mul_le_mul_right
          (unifAvg_mono fun I => unifAvg_mono fun e => ?_) _) _
        have := permSignedSup_le_weighted (𝓗 := 𝓗) x (fun i => |signCount I e i|)
          (fun i => abs_nonneg _) h1 h2
        have hq : ∑ i, |signCount I e i| ^ 4 = ∑ i, signCount I e i ^ 4 :=
          Finset.sum_congr rfl fun i _ => Even.pow_abs ⟨2, rfl⟩ _
        rw [hq] at this
        exact this
    _ = ENNReal.ofReal (√(n : ℝ))⁻¹ * (2 * unifAvg fun I : Fin n → Fin n =>
          unifAvg fun e : Fin n → Bool => ENNReal.ofReal (√√(∑ i, signCount I e i ^ 4))) * E +
        ∑ K ∈ Icc n₀ n, bootWeight n K * permRadAvg 𝓗 x K := by
        simp only [unifAvg_add, unifAvg_sum, unifAvg_mul_const, bootWeight]
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun K _ => by ring
    _ ≤ 4 * (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) * E + ∑ K ∈ Icc n₀ n, bootWeight n K * permRadAvg 𝓗 x K :=
        add_le_add (mul_le_mul_left ((mul_le_mul_right (mul_le_mul_right
          unifAvg_sqrt_sqrt_sum_signCount_le _) _).trans (bootConst_le hn).1) _) le_rfl
    _ = _ := by
        rw [hE]
        ring

/-- **A finite-sample maximal inequality for the empirical bootstrap** (an analogue of
Lemma 3.7.7 (p. 499) of van der Vaart and Wellner (2023), with the library's constants, for the
Efron bootstrap given the data and without Poissonization). For data `x : Fin n → 𝒳`, an
arbitrary class `𝓗` and `1 ≤ n₀ ≤ n`,
`E_M ‖Ĝₙ‖_𝓗 ≤ 4 (n₀ − 1) n^{-1/4} ℙₙ‖δₓ‖_𝓗 +
  8 max_{n₀ ≤ k ≤ n} E_σ E_e ‖k^{-1/2} ∑_{i<k} eᵢ δ_{x_{σ i}}‖_𝓗`,
where `E_M` averages over the `nⁿ` index maps `I` (`bootSupMean`), `ℙₙ‖δₓ‖_𝓗` is `envAvg`
and the last average, over uniform permutations `σ` and signs `e`, is `permRadAvg 𝓗 x k`.

The proof follows Lemma 2.3.1 (p. 172) and the proofs of Lemmas 2.9.1 (p. 268) and 3.7.7:
symmetrization given the data (`bootSupMean_le_two_mul`), regrouping into the multipliers
`Wᵢ = ∑_{j : I j = i} eⱼ` and a sign flip (`unifAvg_supAbs_signCount`), exchangeability of the
multipliers (`unifAvg_signedSup_eq`), the sorted Abel summation bound
(`permSignedSup_le_weighted`), and the fourth moment bound `E ∑ᵢ Wᵢ⁴ ≤ 6n`
(`avg_sum_signCount_pow_four_le`) with Jensen's inequality. It follows from the weighted form
`bootSupMean_le_weighted` and `sum_bootWeight_le`. -/
theorem bootSupMean_le (𝓗 : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) {n₀ : ℕ} (h1 : 1 ≤ n₀)
    (h2 : n₀ ≤ n) :
    bootSupMean 𝓗 x ≤ 4 * (n₀ - 1 : ℝ≥0∞) * (n : ℝ≥0∞) ^ (-(1 / 4 : ℝ)) * envAvg 𝓗 x +
      8 * ⨆ k ∈ Icc n₀ n, permRadAvg 𝓗 x k := by
  refine (bootSupMean_le_weighted 𝓗 x h1 h2).trans (add_le_add le_rfl ?_)
  calc ∑ K ∈ Icc n₀ n, bootWeight n K * permRadAvg 𝓗 x K
      ≤ ∑ K ∈ Icc n₀ n, bootWeight n K * ⨆ k ∈ Icc n₀ n, permRadAvg 𝓗 x k :=
        Finset.sum_le_sum fun K hK => mul_le_mul_right
          (le_iSup₂_of_le (f := fun k _ => permRadAvg 𝓗 x k) K hK le_rfl) _
    _ = (∑ K ∈ Icc n₀ n, bootWeight n K) * ⨆ k ∈ Icc n₀ n, permRadAvg 𝓗 x k :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 8 * ⨆ k ∈ Icc n₀ n, permRadAvg 𝓗 x k := mul_le_mul_left (sum_bootWeight_le h1 h2) _

end EmpiricalProcess
