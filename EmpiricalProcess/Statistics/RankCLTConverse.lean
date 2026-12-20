/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.FellerConverse
import EmpiricalProcess.Statistics.DeficientBootstrap
import EmpiricalProcess.Statistics.RankCLTBook

/-!
# The rank central limit theorem: the "only if" direction

van der Vaart and Wellner (2023), Proposition A.5.3 (p. 627; the book refers to Hájek (1961),
"Some extensions of the Wald–Wolfowitz–Noether theorem", Ann. Math. Statist. 32, 506–523).
For score vectors `a, b ∈ ℝᴺ` and `σ` uniform on the permutations of `{0, …, N − 1}`, let
`S = ∑ᵢ aᵢ b_{σ i}`, `A² = ∑ (aᵢ − ā)²`, `B² = ∑ (bᵢ − b̄)²`. Under the Noether conditions
`maxᵢ (aᵢ − ā)²/A² → 0` and `maxᵢ (bᵢ − b̄)²/B² → 0`, the proposition states that
`(S − E S)/σ(S) ⇝ N(0, 1)` if and only if the Lindeberg-type condition
`∑_{(i,j) : √N |aᵢ − ā| |bⱼ − b̄| > ε A B} (aᵢ − ā)² (bⱼ − b̄)²/(A² B²) → 0` holds for every
`ε > 0`. The "if" direction is `tendsto_rankStdLaw_of_lindeberg` (it needs no Noether
condition). This file proves the "only if" direction in the book's generality, and the
equivalence.

## Main results

* `hajekPerm`, `sum_hajekPerm`: **Hájek's coupling**. For `J ∈ {0, …, N − 1}ᴺ` and a
  tie-breaking permutation `τ`, `hajekPerm J τ` ranks the positions by `J` (ties broken by
  `τ`). For `(J, τ)` uniform, `hajekPerm J τ` is a uniform permutation while the coordinates of
  `J` are independent and uniform; the coupling is order preserving
  (`hajekPerm_lt_of_lt`).
* `avg_sq_rankStat_sub_hajek_le`: **Hájek's projection bound**, with an explicit constant.
  For `∑ a = 0`, nondecreasing `c` with `|c| ≤ M` and `N ≥ 2`,
  `E (S − T)² ≤ 8 M ∑ a² (∑ c²)^{1/2}/(N − 1)`, where `S = ∑ᵢ aᵢ c(σ i)` and
  `T = ∑ᵢ aᵢ c(J i)` is a sum of independent terms. Relative to `var S` the bound is
  `8 M/(∑ c²)^{1/2}` for centred `c`, which tends to zero under the Noether condition.
  The proof combines an exchangeability step (`sum_sum_sq_rankStat_sub_le`), the layer
  decomposition of a monotone vector into crossings (`hajekCross`), the binomial
  variance of the number of crossings at each level (`sum_sum_sum_abs_hajekCross_le`), and a
  summation bound for monotone sequences (`sum_sum_mul_min_sqrt_le_of_monotone`).
* `norm_rankCharFun_sub_prod_le_of_abs_le`: the characteristic function of `√(N − 1) S/(A B)`
  is within `|t| √(8 η)` of the product of the characteristic functions of the independent
  projection summands when `|c| ≤ η (∑ c²)^{1/2}`.
* `tendsto_rankLindebergRatio_of_tendsto_rankStdLaw`: **Proposition A.5.3, "only if"**.
* `tendsto_rankStdLaw_iff_lindeberg`: **Proposition A.5.3**, both directions.
* Examples: `tendsto_rankLindebergRatio_shiftedSigns_of_converse` discharges every hypothesis
  of the converse; `not_tendsto_rankStdLaw_blockScores` uses it to show that the standardized
  overlap count of two `k`-subsets of `k²` positions is not asymptotically normal, although
  both Noether conditions hold.

## Relation to the book

* The statement is the book's, with the arrays indexed along an arbitrary filter (the book:
  the sequence `N n = n`; the equivalence uses a countably generated filter, as the "if"
  direction does), the Noether conditions in squared form (`∀ δ > 0`, eventually
  `(aᵢ − ā)² ≤ δ A²` for all `i`), and nondegeneracy `A, B > 0` assumed eventually (the book
  divides by `A B` without comment).
* The book gives no proof. The proof here follows Hájek's route (sorting `b`, projecting the
  rank statistic onto a sum of independent terms, and applying Feller's converse of the
  Lindeberg–Feller theorem, `tendsto_lindeberg_of_tendsto_prod_integral_cexp`); the coupling,
  the projection bound with its constant `8`, and the comparison of Lindeberg sums
  (`rankLindeberg_term_le_two_mul_indicator`, which costs a factor `2` and `ε ↦ ε/2`) are the
  library's own.

## Not formalized

* The rank statistic is treated through its law (`rankStdLaw`) and characteristic function;
  no random-variable formulation on a common probability space is given.
* Rates of convergence are not stated beyond the explicit finite-`N` bounds above.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Complex

section Coupling

variable {N : ℕ}

/-- The sorting key `τ i + N J i` of position `i` in Hájek's coupling: positions are sorted by
`J i`, ties broken by the permutation `τ`. -/
def hajekKey (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) (i : Fin N) : ℕ :=
  (τ i : ℕ) + (J i : ℕ) * N

theorem hajekKey_injective (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) :
    Function.Injective (hajekKey J τ) := by
  intro i l h
  have hm : ∀ m, hajekKey J τ m % N = τ m := fun m => by
    rw [hajekKey, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (τ m).isLt]
  have : (τ i : ℕ) = τ l := by rw [← hm i, ← hm l, h]
  exact τ.injective (Fin.ext this)

theorem hajekKey_lt_of_lt (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) {i l : Fin N}
    (h : J i < J l) : hajekKey J τ i < hajekKey J τ l := by
  have h1 : (J i : ℕ) + 1 ≤ J l := h
  have h2 : (τ i : ℕ) < N := (τ i).isLt
  calc hajekKey J τ i = (τ i : ℕ) + (J i : ℕ) * N := rfl
    _ < N + (J i : ℕ) * N := by omega
    _ = ((J i : ℕ) + 1) * N := by ring
    _ ≤ (J l : ℕ) * N := Nat.mul_le_mul_right _ h1
    _ ≤ hajekKey J τ l := Nat.le_add_left _ _

/-- The rank of position `i` in Hájek's coupling: the number of positions with a smaller key. -/
def hajekRank (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun l => hajekKey J τ l < hajekKey J τ i).card

theorem hajekRank_lt (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) (i : Fin N) :
    hajekRank J τ i < N := by
  have hsub : (Finset.univ.filter fun l => hajekKey J τ l < hajekKey J τ i) ⊆
      Finset.univ.erase i := fun l hl => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.2 ⟨fun h => by subst h; exact lt_irrefl _ hl, Finset.mem_univ _⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  have : 0 < N := i.pos
  rw [hajekRank]; omega

theorem hajekRank_lt_iff (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) (i l : Fin N) :
    hajekRank J τ i < hajekRank J τ l ↔ hajekKey J τ i < hajekKey J τ l := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    refine absurd h (not_lt.2 (Finset.card_le_card fun m hm => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    omega
  · intro h
    refine Finset.card_lt_card ⟨fun m hm => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      omega
    · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      simp at this

theorem hajekRank_injective (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) :
    Function.Injective (hajekRank J τ) := by
  intro i l h
  refine hajekKey_injective J τ (le_antisymm ?_ ?_)
  · exact not_lt.1 fun h' => absurd ((hajekRank_lt_iff J τ l i).2 h') (by omega)
  · exact not_lt.1 fun h' => absurd ((hajekRank_lt_iff J τ i l).2 h') (by omega)

/-- **Hájek's coupling permutation**: for positions `J ∈ {0, …, N − 1}ᴺ` and a tie-breaking
permutation `τ`, `hajekPerm J τ i` is the rank of position `i` when positions are sorted by
`J`, ties broken by `τ`. For `(J, τ)` uniform, it is a uniform permutation
(`sum_hajekPerm`). -/
noncomputable def hajekPerm (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun i => ⟨hajekRank J τ i, hajekRank_lt J τ i⟩)
    (Finite.injective_iff_bijective.1 fun _ _ h =>
      hajekRank_injective J τ (congrArg Fin.val h))

theorem hajekPerm_lt_iff (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) (i l : Fin N) :
    hajekPerm J τ i < hajekPerm J τ l ↔ hajekKey J τ i < hajekKey J τ l := by
  rw [Fin.lt_def]
  exact hajekRank_lt_iff J τ i l

/-- The coupling is order preserving: `J i < J l` implies `σ i < σ l`. -/
theorem hajekPerm_lt_of_lt (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) {i l : Fin N}
    (h : J i < J l) : hajekPerm J τ i < hajekPerm J τ l :=
  (hajekPerm_lt_iff J τ i l).2 (hajekKey_lt_of_lt J τ h)

/-- Relabelling the positions relabels the coupling permutation. -/
theorem hajekPerm_comp (J : Fin N → Fin N) (τ π : Equiv.Perm (Fin N)) (i : Fin N) :
    hajekPerm (fun m => J (π m)) (τ * π) i = hajekPerm J τ (π i) := by
  apply Fin.ext
  change hajekRank (fun m => J (π m)) (τ * π) i = hajekRank J τ (π i)
  have hk : ∀ m, hajekKey (fun m => J (π m)) (τ * π) m = hajekKey J τ (π m) := fun m => rfl
  simp only [hajekRank, hk, Finset.card_filter]
  exact Equiv.sum_comp π (fun m => if hajekKey J τ m < hajekKey J τ (π i) then 1 else 0)

/-- Relabelling invariance of the uniform law on `(J, τ)`. -/
theorem sum_sum_hajek_comp {M : Type*} [AddCommMonoid M]
    (G : (Fin N → Fin N) → Equiv.Perm (Fin N) → M) (π : Equiv.Perm (Fin N)) :
    ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), G (fun m => J (π m)) (τ * π) =
      ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), G J τ := by
  let e : (Fin N → Fin N) ≃ (Fin N → Fin N) :=
    { toFun := fun J m => J (π m)
      invFun := fun J m => J (π.symm m)
      left_inv := fun J => by funext m; simp
      right_inv := fun J => by funext m; simp }
  rw [← Equiv.sum_comp e (fun J => ∑ τ : Equiv.Perm (Fin N), G J τ)]
  refine Finset.sum_congr rfl fun J _ => ?_
  exact Equiv.sum_comp (Equiv.mulRight π) (fun τ => G (e J) τ)

/-- **Hájek's coupling permutation is uniform**: for every `g`,
`∑_{J, τ} g(σ_{J,τ}) = Nᴺ ∑_π g(π)`. -/
theorem sum_hajekPerm (g : Equiv.Perm (Fin N) → ℂ) :
    ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), g (hajekPerm J τ) =
      (N : ℂ) ^ N * ∑ π : Equiv.Perm (Fin N), g π := by
  have h : ∀ π : Equiv.Perm (Fin N),
      ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), g (hajekPerm J τ) =
        ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), g (hajekPerm J τ * π) := by
    intro π
    rw [← sum_sum_hajek_comp (fun J τ => g (hajekPerm J τ)) π]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hajekPerm_comp]
  have hf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have key : (N.factorial : ℂ) *
      ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), g (hajekPerm J τ) =
      (N.factorial : ℂ) * ((N : ℂ) ^ N * ∑ π : Equiv.Perm (Fin N), g π) := by
    have hc : ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℂ) = N.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    calc (N.factorial : ℂ) *
          ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), g (hajekPerm J τ)
        = ∑ π : Equiv.Perm (Fin N),
            ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), g (hajekPerm J τ * π) := by
          rw [← hc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun π _ => h π
      _ = ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), ∑ π : Equiv.Perm (Fin N), g π := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          exact Equiv.sum_comp (Equiv.mulLeft (hajekPerm J τ)) g
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  exact mul_left_cancel₀ hf key

end Coupling

section Deterministic

/-- **A summation bound for monotone sequences** (the deterministic core of Hájek's projection
bound): let `f` be nondecreasing on `{0, …, N − 1}` with
`f(x)² min(x + 1, N − x) ≤ B²` (true when `B² = ∑ₓ f(x)²`, `sq_mul_min_le_sum_sq_of_monotone`), and
write `δₖ = f(k + 1) − f(k)`, `mₖ = min(k + 1, N − 1 − k)`. Then
`∑_{k,l < N−1} δₖ δₗ min(√mₖ, √mₗ) ≤ 4 B (f(N − 1) − f(0))`. -/
theorem sum_sum_mul_min_sqrt_le_of_monotone {N : ℕ} {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmono : ∀ k, k + 1 < N → f k ≤ f (k + 1))
    (hsq : ∀ x, x < N → f x ^ 2 * ((min (x + 1) (N - x) : ℕ) : ℝ) ≤ B ^ 2) :
    ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1),
      (f (k + 1) - f k) * (f (l + 1) - f l) *
        min √((min (k + 1) (N - 1 - k) : ℕ) : ℝ) √((min (l + 1) (N - 1 - l) : ℕ) : ℝ) ≤
      4 * B * (f (N - 1) - f 0) := by
  set m : ℕ → ℕ := fun k => min (k + 1) (N - 1 - k) with hm
  set w : ℕ → ℝ := fun k => √((m k : ℕ) : ℝ) with hw
  set δ : ℕ → ℝ := fun k => f (k + 1) - f k with hδ
  have hδ0 : ∀ k ∈ Finset.range (N - 1), 0 ≤ δ k := fun k hk => by
    rw [Finset.mem_range] at hk
    simp only [hδ]; linarith [hmono k (by omega)]
  have hw0 : ∀ k, 0 ≤ w k := fun k => Real.sqrt_nonneg _
  -- Step a: split the minimum.
  have hmin : ∀ k l, min (w k) (w l) ≤
      (if m l ≤ m k then w l else 0) + (if m k ≤ m l then w k else 0) := by
    intro k l
    by_cases h : m l ≤ m k
    · simp only [h, ↓reduceIte]
      have : w l ≤ w k := Real.sqrt_le_sqrt (by exact_mod_cast h)
      rw [min_eq_right this]
      have : 0 ≤ (if m k ≤ m l then w k else 0) := by split_ifs <;> simp [hw0]
      linarith
    · have h' : m k ≤ m l := by omega
      simp only [h, h', ↓reduceIte]
      have : w k ≤ w l := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m k ≤ m l))
      rw [min_eq_left this, zero_add]
  -- Step c: the inner sum telescopes.
  have hinner : ∀ l ∈ Finset.range (N - 1),
      ∑ k ∈ Finset.range (N - 1), (if m l ≤ m k then δ k else 0) =
        f (N - m l) - f (m l - 1) := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [← Finset.sum_filter]
    have hfil : (Finset.range (N - 1)).filter (fun k => m l ≤ m k) =
        Finset.Ico (m l - 1) (N - m l) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hm]
      omega
    have hle : m l - 1 ≤ N - m l := by simp only [hm]; omega
    rw [hfil, Finset.sum_Ico_eq_sub _ hle, Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  -- Step d: the local bound.
  have hloc : ∀ l ∈ Finset.range (N - 1), w l * (f (N - m l) - f (m l - 1)) ≤ 2 * B := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hm1 : 1 ≤ m l := by simp only [hm]; omega
    have hm2 : 2 * m l ≤ N := by simp only [hm]; omega
    have hpt : ∀ x, x < N → m l ≤ min (x + 1) (N - x) → w l * |f x| ≤ B := by
      intro x hx hmx
      have h1 := hsq x hx
      have h2 : f x ^ 2 * (m l : ℝ) ≤ B ^ 2 :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hmx) (sq_nonneg _)).trans h1
      have : w l * |f x| = √(f x ^ 2 * (m l : ℝ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]
      rw [this]
      calc √(f x ^ 2 * (m l : ℝ)) ≤ √(B ^ 2) := Real.sqrt_le_sqrt h2
        _ = B := Real.sqrt_sq hB
    have ha := hpt (N - m l) (by omega) (by omega)
    have hb := hpt (m l - 1) (by omega) (by omega)
    have hwl := hw0 l
    calc w l * (f (N - m l) - f (m l - 1)) ≤ w l * (|f (N - m l)| + |f (m l - 1)|) := by
          gcongr
          linarith [le_abs_self (f (N - m l)), neg_abs_le (f (m l - 1))]
      _ ≤ 2 * B := by linarith
  -- Assemble.
  set F : ℝ := ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1),
    δ k * δ l * (if m l ≤ m k then w l else 0) with hF
  have h1 : ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1),
      δ k * δ l * min (w k) (w l) ≤ F + F := by
    have hsw : ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1),
        δ k * δ l * (if m k ≤ m l then w k else 0) = F := by
      rw [hF, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    suffices hs : ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1),
        δ k * δ l * min (w k) (w l) ≤ F + ∑ k ∈ Finset.range (N - 1),
          ∑ l ∈ Finset.range (N - 1), δ k * δ l * (if m k ≤ m l then w k else 0) by
      rwa [hsw] at hs
    rw [hF, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hmin k l) (mul_nonneg (hδ0 k hk) (hδ0 l hl))
  have h2 : F ≤ 2 * B * (f (N - 1) - f 0) := by
    have e : F = ∑ l ∈ Finset.range (N - 1), δ l * (w l * (f (N - m l) - f (m l - 1))) := by
      rw [hF, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [← hinner l hl, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [e]
    calc ∑ l ∈ Finset.range (N - 1), δ l * (w l * (f (N - m l) - f (m l - 1)))
        ≤ ∑ l ∈ Finset.range (N - 1), δ l * (2 * B) :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hloc l hl) (hδ0 l hl)
      _ = 2 * B * (f (N - 1) - f 0) := by
          rw [← Finset.sum_mul, Finset.sum_range_sub]; ring
  calc _ = ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1),
        δ k * δ l * min (w k) (w l) := rfl
    _ ≤ F + F := h1
    _ ≤ 4 * B * (f (N - 1) - f 0) := by linarith

end Deterministic

section Projection

variable {N k : ℕ}

/-- A vector on `Fin N` extended by zero to `ℕ`. -/
private noncomputable def extendFinZero (c : Fin N → ℝ) : ℕ → ℝ :=
  fun r => if h : r < N then c ⟨r, h⟩ else 0

private theorem extendFinZero_apply (c : Fin N → ℝ) (x : Fin N) : extendFinZero c x = c x := by
  simp [extendFinZero, x.isLt]

/-- For monotone `c` on `Fin N`: `c(x)² min(x + 1, N − x) ≤ ∑ c²`. -/
theorem sq_mul_min_le_sum_sq_of_monotone {c : Fin N → ℝ} (hc : Monotone c) (x : Fin N) :
    c x ^ 2 * ((min ((x : ℕ) + 1) (N - x) : ℕ) : ℝ) ≤ ∑ y, c y ^ 2 := by
  rcases le_or_gt 0 (c x) with h0 | h0
  · have hsub : ∑ y ∈ Finset.Ici x, c x ^ 2 ≤ ∑ y, c y ^ 2 := by
      refine (Finset.sum_le_sum fun y hy => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun y _ _ => sq_nonneg (c y))
      exact pow_le_pow_left₀ h0 (hc (Finset.mem_Ici.1 hy)) 2
    rw [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul] at hsub
    have hmin : ((min ((x : ℕ) + 1) (N - x) : ℕ) : ℝ) ≤ ((N - x : ℕ) : ℝ) := by
      exact_mod_cast min_le_right _ _
    calc c x ^ 2 * ((min ((x : ℕ) + 1) (N - x) : ℕ) : ℝ) ≤ c x ^ 2 * ((N - x : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hmin (sq_nonneg _)
      _ ≤ _ := by rw [mul_comm]; exact hsub
  · have hsub : ∑ y ∈ Finset.Iic x, c x ^ 2 ≤ ∑ y, c y ^ 2 := by
      refine (Finset.sum_le_sum fun y hy => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun y _ _ => sq_nonneg (c y))
      have := hc (Finset.mem_Iic.1 hy)
      nlinarith
    rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul] at hsub
    have hmin : ((min ((x : ℕ) + 1) (N - x) : ℕ) : ℝ) ≤ (((x : ℕ) + 1 : ℕ) : ℝ) := by
      exact_mod_cast min_le_left _ _
    calc c x ^ 2 * ((min ((x : ℕ) + 1) (N - x) : ℕ) : ℝ) ≤ c x ^ 2 * (((x : ℕ) + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hmin (sq_nonneg _)
      _ ≤ _ := by rw [mul_comm]; exact hsub

/-- Telescoping representation `c(x) = c(0) + ∑_{k < N − 1} (c(k + 1) − c(k)) 1{k < x}`. -/
private theorem extendFinZero_eq_add_sum (c : Fin N → ℝ) (x : Fin N) :
    c x = extendFinZero c 0 + ∑ k ∈ Finset.range (N - 1),
      (extendFinZero c (k + 1) - extendFinZero c k) * (if k < (x : ℕ) then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hfil : (Finset.range (N - 1)).filter (fun k => k < (x : ℕ)) = Finset.range x := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have := x.isLt
    omega
  rw [hfil, Finset.sum_range_sub, extendFinZero_apply]
  ring

/-- The crossing indicator `1{k < σ i} − 1{k < J i}` of Hájek's coupling. -/
noncomputable def hajekCross (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) (k : ℕ)
    (i : Fin N) : ℝ :=
  (if k < (hajekPerm J τ i : ℕ) then 1 else 0) - (if k < (J i : ℕ) then 1 else 0)

theorem abs_hajekCross_le_one (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) (k : ℕ)
    (i : Fin N) : |hajekCross J τ k i| ≤ 1 := by
  unfold hajekCross
  split_ifs <;> norm_num

/-- `c(σ i) − c(J i) = ∑ₖ (c(k + 1) − c(k)) (1{k < σ i} − 1{k < J i})`. -/
private theorem sub_eq_sum_hajekCross (c : Fin N → ℝ) (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N))
    (i : Fin N) :
    c (hajekPerm J τ i) - c (J i) = ∑ k ∈ Finset.range (N - 1),
      (extendFinZero c (k + 1) - extendFinZero c k) * hajekCross J τ k i := by
  rw [extendFinZero_eq_add_sum c (hajekPerm J τ i), extendFinZero_eq_add_sum c (J i),
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [hajekCross]; ring

/-- The crossings at a level `k` all have the same sign. -/
theorem hajekCross_sign (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) (k : ℕ) :
    (∀ i, 0 ≤ hajekCross J τ k i) ∨ (∀ i, hajekCross J τ k i ≤ 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨i, hi⟩, ⟨l, hl⟩⟩ := h
  unfold hajekCross at hi hl
  have hi' : ¬ k < (hajekPerm J τ i : ℕ) ∧ k < (J i : ℕ) := by
    by_cases h1 : k < (hajekPerm J τ i : ℕ) <;> by_cases h2 : k < (J i : ℕ) <;>
      simp only [h1, h2, ↓reduceIte] at hi <;> first | exact ⟨h1, h2⟩ | norm_num at hi
  have hl' : k < (hajekPerm J τ l : ℕ) ∧ ¬ k < (J l : ℕ) := by
    by_cases h1 : k < (hajekPerm J τ l : ℕ) <;> by_cases h2 : k < (J l : ℕ) <;>
      simp only [h1, h2, ↓reduceIte] at hl <;> first | exact ⟨h1, h2⟩ | norm_num at hl
  have hJ : J l < J i := by rw [Fin.lt_def]; omega
  have := hajekPerm_lt_of_lt J τ hJ
  rw [Fin.lt_def] at this
  omega

/-- `∑_{x ∈ Fin N} 1{k < x} = N − 1 − k` for `k < N`. -/
private theorem sum_fin_ite_lt_val (hk : k < N) :
    ∑ x : Fin N, (if k < (x : ℕ) then (1 : ℝ) else 0) = (N : ℝ) - 1 - k := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if k < x then (1 : ℝ) else 0) N, Finset.sum_boole]
  have hfil : (Finset.range N).filter (fun x => k < x) = Finset.Ico (k + 1) N := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfil, Nat.card_Ico, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The number of crossings at level `k` is `|∑ᵢ u(J i)|` with the centred indicator
`u(x) = 1{k < x} − (N − 1 − k)/N`. -/
theorem sum_abs_hajekCross (hk : k < N) (J : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) :
    ∑ i, |hajekCross J τ k i| = |∑ i, ((if k < (J i : ℕ) then (1 : ℝ) else 0) -
      ((N : ℝ) - 1 - k) / N)| := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsum : ∑ i, hajekCross J τ k i = -∑ i, ((if k < (J i : ℕ) then (1 : ℝ) else 0) -
      ((N : ℝ) - 1 - k) / N) := by
    simp only [hajekCross, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Equiv.sum_comp (hajekPerm J τ) (fun x : Fin N => if k < (x : ℕ) then (1 : ℝ) else 0),
      sum_fin_ite_lt_val hk]
    field_simp
    ring
  rw [← abs_neg, ← hsum]
  rcases hajekCross_sign J τ k with h | h
  · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => h i)]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (h i)
  · rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => h i), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonpos (h i)

/-- The expected number of crossings at level `k < N − 1`:
`∑_{J, τ} ∑ᵢ |1{k < σ i} − 1{k < J i}| ≤ Nᴺ N! √(min(k + 1, N − 1 − k))`. -/
theorem sum_sum_sum_abs_hajekCross_le (hk : k + 1 < N) :
    ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), ∑ i, |hajekCross J τ k i| ≤
      (N : ℝ) ^ N * N.factorial * √((min (k + 1) (N - 1 - k) : ℕ) : ℝ) := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set q : ℝ := ((N : ℝ) - 1 - k) / N with hq
  set u : Fin N → ℝ := fun x => (if k < (x : ℕ) then (1 : ℝ) else 0) - q with hu
  have hu0 : ∑ x, u x = 0 := by
    simp only [hu, Finset.sum_sub_distrib, sum_fin_ite_lt_val (by omega : k < N),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq]
    field_simp
    ring
  have hu2 : ∑ x, u x ^ 2 ≤ ((min (k + 1) (N - 1 - k) : ℕ) : ℝ) := by
    have e : ∀ x : Fin N, u x ^ 2 = (if k < (x : ℕ) then (1 : ℝ) else 0) * (1 - 2 * q) +
        q ^ 2 := fun x => by simp only [hu]; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, sum_fin_ite_lt_val (by omega : k < N),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq]
    have hcast : ((min (k + 1) (N - 1 - k) : ℕ) : ℝ) = min ((k : ℝ) + 1) ((N : ℝ) - 1 - k) := by
      rw [Nat.cast_min, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring_nf
    rw [hcast]
    have e2 : ((N : ℝ) - 1 - k) * (1 - 2 * (((N : ℝ) - 1 - k) / N)) +
        N * (((N : ℝ) - 1 - k) / N) ^ 2 = ((N : ℝ) - 1 - k) * (k + 1) / N := by
      field_simp; ring
    rw [e2]
    have hk1 : (0 : ℝ) ≤ k + 1 := by positivity
    have hk2 : (0 : ℝ) ≤ (N : ℝ) - 1 - k := by
      have : ((k + 1 : ℕ) : ℝ) < N := by exact_mod_cast hk
      push_cast at this; linarith
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hNr]; nlinarith
    · rw [div_le_iff₀ hNr]; nlinarith
  have hX : ∀ J : Fin N → Fin N, ∀ τ : Equiv.Perm (Fin N),
      ∑ i, |hajekCross J τ k i| = |∑ i, u (J i)| := fun J τ =>
    sum_abs_hajekCross (by omega) J τ
  have hcs : ∑ J : Fin N → Fin N, |∑ i, u (J i)| ≤ (N : ℝ) ^ N * √(∑ x, u x ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin N → Fin N => (1 : ℝ))
      (fun J => |∑ i, u (J i)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at h
    rw [sum_resampleIndex_sq_sum_apply hN0 hu0, Fintype.card_fun, Fintype.card_fin] at h
    have hNN : (0 : ℝ) ≤ (N : ℝ) ^ N := by positivity
    push_cast at h
    rw [div_self hNr.ne', mul_one, Real.sqrt_mul hNN, ← mul_assoc,
      Real.mul_self_sqrt hNN] at h
    exact h
  calc ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), ∑ i, |hajekCross J τ k i|
      = (N.factorial : ℝ) * ∑ J : Fin N → Fin N, |∑ i, u (J i)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        simp only [hX, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (N.factorial : ℝ) * ((N : ℝ) ^ N * √(∑ x, u x ^ 2)) := by gcongr
    _ ≤ (N.factorial : ℝ) * ((N : ℝ) ^ N * √((min (k + 1) (N - 1 - k) : ℕ) : ℝ)) := by
        gcongr
    _ = _ := by ring

end Projection

section HajekBound

variable {N : ℕ}

/-- The displacement bound for Hájek's coupling, in terms of the range of `c`. -/
private theorem sum_sum_sum_sq_hajek_sub_le_aux {c : Fin N → ℝ} (hc : Monotone c) :
    ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), ∑ i, (c (hajekPerm J τ i) - c (J i)) ^ 2 ≤
      (N : ℝ) ^ N * N.factorial *
        (4 * √(∑ x, c x ^ 2) * (extendFinZero c (N - 1) - extendFinZero c 0)) := by
  set f := extendFinZero c with hf
  set δ : ℕ → ℝ := fun k => f (k + 1) - f k with hδ
  set X : (Fin N → Fin N) → Equiv.Perm (Fin N) → ℕ → ℝ :=
    fun J τ k => ∑ i, |hajekCross J τ k i| with hX
  set w : ℕ → ℝ := fun k => √((min (k + 1) (N - 1 - k) : ℕ) : ℝ) with hw
  set K : ℝ := (N : ℝ) ^ N * N.factorial with hK
  have hK0 : 0 ≤ K := by positivity
  have hfx : ∀ x (hx : x < N), f x = c ⟨x, hx⟩ := fun x hx => by
    simp [hf, extendFinZero, hx]
  have hδ0 : ∀ k ∈ Finset.range (N - 1), 0 ≤ δ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [hδ]
    rw [hfx k (by omega), hfx (k + 1) (by omega), sub_nonneg]
    exact hc (by rw [Fin.le_def]; simp)
  -- Pointwise bound.
  have hpt : ∀ J τ, ∑ i, (c (hajekPerm J τ i) - c (J i)) ^ 2 ≤
      ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1),
        δ k * δ l * min (X J τ k) (X J τ l) := by
    intro J τ
    have hDi : ∀ i, (c (hajekPerm J τ i) - c (J i)) ^ 2 ≤
        ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1),
          δ k * δ l * (|hajekCross J τ k i| * |hajekCross J τ l i|) := by
      intro i
      rw [sub_eq_sum_hajekCross c J τ i]
      have habs : |∑ k ∈ Finset.range (N - 1), δ k * hajekCross J τ k i| ≤
          ∑ k ∈ Finset.range (N - 1), δ k * |hajekCross J τ k i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k hk => ?_)
        rw [abs_mul, abs_of_nonneg (hδ0 k hk)]
      calc (∑ k ∈ Finset.range (N - 1), δ k * hajekCross J τ k i) ^ 2
          = |∑ k ∈ Finset.range (N - 1), δ k * hajekCross J τ k i| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ k ∈ Finset.range (N - 1), δ k * |hajekCross J τ k i|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = _ := by
            rw [sq, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    refine (Finset.sum_le_sum fun i _ => hDi i).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (mul_nonneg (hδ0 k hk) (hδ0 l hl))
    · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (abs_nonneg _)
        (abs_hajekCross_le_one J τ l i)
    · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (abs_nonneg _)
        (abs_hajekCross_le_one J τ k i)
  -- Expected crossings.
  have hXsum : ∀ k ∈ Finset.range (N - 1),
      ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), X J τ k ≤ K * w k := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact sum_sum_sum_abs_hajekCross_le (by omega)
  -- Assemble.
  have hdet := sum_sum_mul_min_sqrt_le_of_monotone (N := N) (f := f) (B := √(∑ x, c x ^ 2))
    (Real.sqrt_nonneg _) (fun k hk => by
      rw [hfx k (by omega), hfx (k + 1) hk]
      exact hc (by rw [Fin.le_def]; simp))
    (fun x hx => by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg (c y)), hfx x hx]
      exact sq_mul_min_le_sum_sq_of_monotone hc ⟨x, hx⟩)
  calc ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), ∑ i, (c (hajekPerm J τ i) - c (J i)) ^ 2
      ≤ ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
          ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1),
            δ k * δ l * min (X J τ k) (X J τ l) :=
        Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun τ _ => hpt J τ
    _ = ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1), δ k * δ l *
          ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), min (X J τ k) (X J τ l) := by
        simp only [Finset.mul_sum]
        calc _ = ∑ J : Fin N → Fin N, ∑ k ∈ Finset.range (N - 1), ∑ τ : Equiv.Perm (Fin N),
              ∑ l ∈ Finset.range (N - 1), δ k * δ l * min (X J τ k) (X J τ l) :=
              Finset.sum_congr rfl fun J _ => Finset.sum_comm
          _ = ∑ k ∈ Finset.range (N - 1), ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
              ∑ l ∈ Finset.range (N - 1), δ k * δ l * min (X J τ k) (X J τ l) :=
              Finset.sum_comm
          _ = ∑ k ∈ Finset.range (N - 1), ∑ J : Fin N → Fin N, ∑ l ∈ Finset.range (N - 1),
              ∑ τ : Equiv.Perm (Fin N), δ k * δ l * min (X J τ k) (X J τ l) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1), δ k * δ l *
          (K * min (w k) (w l)) := by
        refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hδ0 k hk) (hδ0 l hl))
        rw [mul_min_of_nonneg _ _ hK0]
        refine le_min ?_ ?_
        · exact (Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun τ _ =>
            min_le_left _ _).trans (hXsum k hk)
        · exact (Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun τ _ =>
            min_le_right _ _).trans (hXsum l hl)
    _ = K * ∑ k ∈ Finset.range (N - 1), ∑ l ∈ Finset.range (N - 1), δ k * δ l *
          min (w k) (w l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ K * (4 * √(∑ x, c x ^ 2) * (f (N - 1) - f 0)) :=
        mul_le_mul_of_nonneg_left hdet hK0

/-- **The displacement bound for Hájek's coupling**: for `N ≥ 1` and nondecreasing scores `c`
with `|c| ≤ M`, `∑_{J, τ} ∑ᵢ (c(σ i) − c(J i))² ≤ Nᴺ N! · 8 M (∑ c²)^{1/2}`. -/
theorem sum_sum_sum_sq_hajek_sub_le (hN : 0 < N) {c : Fin N → ℝ} (hc : Monotone c) {M : ℝ}
    (hM : ∀ x, |c x| ≤ M) :
    ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), ∑ i, (c (hajekPerm J τ i) - c (J i)) ^ 2 ≤
      (N : ℝ) ^ N * N.factorial * (8 * M * √(∑ x, c x ^ 2)) := by
  have hrange : extendFinZero c (N - 1) - extendFinZero c 0 ≤ 2 * M := by
    have e1 : extendFinZero c (N - 1) = c ⟨N - 1, by omega⟩ := by
      simp [extendFinZero, (by omega : N - 1 < N)]
    have e0 : extendFinZero c 0 = c ⟨0, by omega⟩ := by
      simp [extendFinZero, hN]
    rw [e1, e0]
    linarith [le_abs_self (c ⟨N - 1, by omega⟩), neg_abs_le (c ⟨0, by omega⟩),
      hM ⟨N - 1, by omega⟩, hM ⟨0, by omega⟩]
  have hK : (0 : ℝ) ≤ (N : ℝ) ^ N * N.factorial := by positivity
  refine (sum_sum_sum_sq_hajek_sub_le_aux hc).trans ?_
  have hB := Real.sqrt_nonneg (∑ x, c x ^ 2)
  calc (N : ℝ) ^ N * N.factorial *
        (4 * √(∑ x, c x ^ 2) * (extendFinZero c (N - 1) - extendFinZero c 0))
      ≤ (N : ℝ) ^ N * N.factorial * (4 * √(∑ x, c x ^ 2) * (2 * M)) := by gcongr
    _ = _ := by ring

/-- **Hájek's projection identity** (exchangeability step): for `∑ a = 0` and `N ≥ 2`, the
squared distance between the rank statistic `S = ∑ᵢ aᵢ c(σ i)` and its projection
`T = ∑ᵢ aᵢ c(J i)` (a sum of independent terms) satisfies
`∑_{J, τ} (S − T)² ≤ ∑ a²/(N − 1) · ∑_{J, τ} ∑ᵢ (c(σ i) − c(J i))²`. -/
theorem sum_sum_sq_rankStat_sub_le (hN : 2 ≤ N) {a : Fin N → ℝ} (ha : ∑ i, a i = 0)
    (c : Fin N → ℝ) :
    ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
      (rankStat a c (hajekPerm J τ) - ∑ i, a i * c (J i)) ^ 2 ≤
      (∑ i, a i ^ 2) / (N - 1) * ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
        ∑ i, (c (hajekPerm J τ i) - c (J i)) ^ 2 := by
  set D : (Fin N → Fin N) → Equiv.Perm (Fin N) → Fin N → ℝ :=
    fun J τ i => c (hajekPerm J τ i) - c (J i) with hD
  have hST : ∀ J τ, rankStat a c (hajekPerm J τ) - ∑ i, a i * c (J i) =
      ∑ i, a i * D J τ i := fun J τ => by
    simp only [rankStat, hD, mul_sub, Finset.sum_sub_distrib]
  simp only [hST]
  have hrel : ∀ π : Equiv.Perm (Fin N),
      ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), (∑ i, a i * D J τ i) ^ 2 =
        ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), (∑ i, a i * D J τ (π i)) ^ 2 := by
    intro π
    rw [← sum_sum_hajek_comp (fun J τ => (∑ i, a i * D J τ i) ^ 2) π]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [hD, hajekPerm_comp]
  have hinv : ∀ (d : Fin N → ℝ) (π : Equiv.Perm (Fin N)),
      ∑ i, a i * d (π i) = rankStat d a π⁻¹ := by
    intro d π
    rw [rankStat, ← Equiv.sum_comp π (fun i => d i * a (π⁻¹ i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have key : (N.factorial : ℝ) *
      ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), (∑ i, a i * D J τ i) ^ 2 ≤
      (N.factorial : ℝ) * ((∑ i, a i ^ 2) / (N - 1) *
        ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), ∑ i, D J τ i ^ 2) := by
    have hc : ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ) = N.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    calc (N.factorial : ℝ) *
          ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), (∑ i, a i * D J τ i) ^ 2
        = ∑ π : Equiv.Perm (Fin N), ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
            (∑ i, a i * D J τ (π i)) ^ 2 := by
          rw [← hc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun π _ => hrel π
      _ = ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), ∑ π : Equiv.Perm (Fin N),
            rankStat (D J τ) a π ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [hinv]
          exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N)))
            (fun π => rankStat (D J τ) a π ^ 2)
      _ ≤ ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
            (N.factorial : ℝ) * ((∑ i, D J τ i ^ 2) * (∑ i, a i ^ 2) / (N - 1)) := by
          refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun τ _ => ?_
          have h := avg_perm_rankStat_sq_le hN (D J τ) ha
          rw [inv_mul_le_iff₀ hf] at h
          exact h
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          ring
  exact le_of_mul_le_mul_left key hf

/-- **Hájek's projection bound** (after Hájek (1961), here with an explicit constant): let
`N ≥ 2`, `∑ a = 0`, `c` nondecreasing with `|c x| ≤ M`, `σ = hajekPerm J τ` for `(J, τ)`
uniform on `{0, …, N − 1}ᴺ × Sym(N)` (so that `σ` is a uniform permutation, `sum_hajekPerm`,
and `J` has independent uniform coordinates). Then the rank statistic
`S = ∑ᵢ aᵢ c(σ i)` and the sum of independent terms `T = ∑ᵢ aᵢ c(J i)` satisfy
`E (S − T)² ≤ 8 M (∑ a²) (∑ c²)^{1/2}/(N − 1)`. Relative to `var S = ∑ a² ∑ (c − c̄)²/(N − 1)`
this is `8 M/(∑ c²)^{1/2}` when `∑ c = 0`: small under the Noether condition. -/
theorem avg_sq_rankStat_sub_hajek_le (hN : 2 ≤ N) {a c : Fin N → ℝ} (ha : ∑ i, a i = 0)
    (hc : Monotone c) {M : ℝ} (hM : ∀ x, |c x| ≤ M) :
    ((N : ℝ) ^ N * N.factorial)⁻¹ * ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
      (rankStat a c (hajekPerm J τ) - ∑ i, a i * c (J i)) ^ 2 ≤
      8 * M * (∑ i, a i ^ 2) * √(∑ x, c x ^ 2) / (N - 1) := by
  have hK : (0 : ℝ) < (N : ℝ) ^ N * N.factorial := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    positivity
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hA : 0 ≤ (∑ i, a i ^ 2) / (N - 1) :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hN1.le
  have hB := Real.sqrt_nonneg (∑ x, c x ^ 2)
  rw [inv_mul_le_iff₀ hK]
  calc ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
        (rankStat a c (hajekPerm J τ) - ∑ i, a i * c (J i)) ^ 2
      ≤ (∑ i, a i ^ 2) / (N - 1) * ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
          ∑ i, (c (hajekPerm J τ i) - c (J i)) ^ 2 := sum_sum_sq_rankStat_sub_le hN ha c
    _ ≤ (∑ i, a i ^ 2) / (N - 1) * ((N : ℝ) ^ N * N.factorial *
          (8 * M * √(∑ x, c x ^ 2))) :=
        mul_le_mul_of_nonneg_left (sum_sum_sum_sq_hajek_sub_le (by omega) hc hM) hA
    _ = _ := by field_simp

end HajekBound

section CharFun

variable {N : ℕ}

/-- The characteristic function of the rank statistic does not change when the second score
vector is permuted. -/
theorem rankCharFun_comp_perm (a b : Fin N → ℝ) (ρ : Equiv.Perm (Fin N)) (t : ℝ) :
    rankCharFun a (b ∘ ρ) t = rankCharFun a b t := by
  rw [rankCharFun, rankCharFun]
  apply congrArg (fun z : ℂ => (N.factorial : ℂ)⁻¹ * z)
  exact Equiv.sum_comp (Equiv.mulLeft ρ)
    (fun σ => exp (((t * ∑ i, a i * b (σ i) : ℝ) : ℂ) * I))

/-- The Lindeberg ratio does not change when the second score vector is permuted. -/
theorem rankLindebergRatio_comp_perm (a b : Fin N → ℝ) (ρ : Equiv.Perm (Fin N)) (ε : ℝ) :
    rankLindebergRatio a (b ∘ ρ) ε = rankLindebergRatio a b ε := by
  have hB : ∑ l, (b ∘ ρ) l ^ 2 = ∑ l, b l ^ 2 := Equiv.sum_comp ρ (fun l => b l ^ 2)
  rw [rankLindebergRatio, rankLindebergRatio, hB]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp ρ (fun j => if ε * √((∑ l, a l ^ 2) * ∑ l, b l ^ 2) <
    √(N : ℝ) * |a i * b j| then a i ^ 2 * b j ^ 2 else 0)

/-- One coordinate of a uniform index map is uniform (complex-valued version). -/
private theorem sum_resampleIndex_apply_complex (hN : 0 < N) (g : Fin N → ℂ) (l : Fin N) :
    ∑ J : Fin N → Fin N, g (J l) =
      (((Fintype.card (Fin N → Fin N) : ℝ) / N : ℝ) : ℂ) * ∑ v, g v := by
  apply Complex.ext
  · rw [Complex.re_sum, Complex.re_ofReal_mul, Complex.re_sum]
    exact sum_resampleIndex_apply hN (fun v => (g v).re) l
  · rw [Complex.im_sum, Complex.im_ofReal_mul, Complex.im_sum]
    exact sum_resampleIndex_apply hN (fun v => (g v).im) l

/-- The rank characteristic function as an average over Hájek's coupling. -/
theorem rankCharFun_eq_avg_hajek (hN : 0 < N) (a c : Fin N → ℝ) (s : ℝ) :
    rankCharFun a c s = (((N : ℝ) ^ N * N.factorial : ℝ) : ℂ)⁻¹ *
      ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
        exp (((s * rankStat a c (hajekPerm J τ) : ℝ) : ℂ) * I) := by
  rw [sum_hajekPerm (fun σ => exp (((s * rankStat a c σ : ℝ) : ℂ) * I)), rankCharFun]
  have hN0 : (N : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN.ne')
  have hKc : (((N : ℝ) ^ N * N.factorial : ℝ) : ℂ) = (N : ℂ) ^ N * N.factorial := by
    push_cast; ring
  rw [hKc, mul_inv, mul_comm ((N : ℂ) ^ N)⁻¹, mul_assoc, inv_mul_cancel_left₀ hN0]
  rfl

/-- The product of the characteristic functions of the independent summands
`aᵢ c(J i)` as an average over `J` (and, trivially, `τ`). -/
theorem prod_avg_cexp_eq_avg_hajek (hN : 0 < N) (a c : Fin N → ℝ) (s : ℝ) :
    ∏ i, ((N : ℂ)⁻¹ * ∑ j, exp (((s * (a i * c j)) : ℝ) * I)) =
      (((N : ℝ) ^ N * N.factorial : ℝ) : ℂ)⁻¹ *
        ∑ J : Fin N → Fin N, ∑ _τ : Equiv.Perm (Fin N),
          exp (((s * ∑ i, a i * c (J i) : ℝ) : ℂ) * I) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have hexp : ∀ J : Fin N → Fin N, ∏ i, exp (((s * (a i * c (J i))) : ℝ) * I) =
      exp (((s * ∑ i, a i * c (J i) : ℝ) : ℂ) * I) := by
    intro J
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  simp_rw [hexp]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hKc : (((N : ℝ) ^ N * N.factorial : ℝ) : ℂ) = (N : ℂ) ^ N * N.factorial := by
    push_cast; ring
  rw [hKc, ← mul_assoc, mul_inv, mul_assoc ((N : ℂ) ^ N)⁻¹, inv_mul_cancel₀ hf, mul_one,
    inv_pow]

/-- **Coupling bound for characteristic functions**: the characteristic function of the rank
statistic and the product of the characteristic functions of its Hájek projection differ by
at most `|s| (E (S − T)²)^{1/2}`. -/
theorem norm_rankCharFun_sub_prod_le (hN : 0 < N) (a c : Fin N → ℝ) (s : ℝ) :
    ‖rankCharFun a c s - ∏ i, ((N : ℂ)⁻¹ * ∑ j, exp (((s * (a i * c j)) : ℝ) * I))‖ ≤
      |s| * √(((N : ℝ) ^ N * N.factorial)⁻¹ * ∑ J : Fin N → Fin N,
        ∑ τ : Equiv.Perm (Fin N), (rankStat a c (hajekPerm J τ) - ∑ i, a i * c (J i)) ^ 2) := by
  set K : ℝ := (N : ℝ) ^ N * N.factorial with hK
  have hK0 : 0 < K := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    have : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    positivity
  set S : (Fin N → Fin N) × Equiv.Perm (Fin N) → ℝ :=
    fun w => rankStat a c (hajekPerm w.1 w.2) with hS
  set T : (Fin N → Fin N) × Equiv.Perm (Fin N) → ℝ :=
    fun w => ∑ i, a i * c (w.1 i) with hT
  rw [rankCharFun_eq_avg_hajek hN, prod_avg_cexp_eq_avg_hajek hN, ← mul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hprod : ∀ F : (Fin N → Fin N) → Equiv.Perm (Fin N) → ℂ,
      ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), F J τ =
        ∑ w : (Fin N → Fin N) × Equiv.Perm (Fin N), F w.1 w.2 := fun F =>
    (Fintype.sum_prod_type (fun w => F w.1 w.2)).symm
  have hprodR : ∀ F : (Fin N → Fin N) → Equiv.Perm (Fin N) → ℝ,
      ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N), F J τ =
        ∑ w : (Fin N → Fin N) × Equiv.Perm (Fin N), F w.1 w.2 := fun F =>
    (Fintype.sum_prod_type (fun w => F w.1 w.2)).symm
  rw [hprod, hprodR]
  have hcard : (Fintype.card ((Fin N → Fin N) × Equiv.Perm (Fin N)) : ℝ) = K := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    push_cast; rfl
  have hv1 : ∑ _w : (Fin N → Fin N) × Equiv.Perm (Fin N), K⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ hK0.ne']
  have hcs := sum_mul_abs_le_sqrt_sum_mul_sq (W := (Fin N → Fin N) × Equiv.Perm (Fin N))
    (v := fun _ => K⁻¹) (f := fun w => s * (S w - T w)) (fun _ => by positivity) hv1
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK0]
  calc K⁻¹ * ‖∑ w : (Fin N → Fin N) × Equiv.Perm (Fin N),
        (exp (((s * S w : ℝ) : ℂ) * I) - exp (((s * T w : ℝ) : ℂ) * I))‖
      ≤ K⁻¹ * ∑ w : (Fin N → Fin N) × Equiv.Perm (Fin N), |s * S w - s * T w| := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        exact norm_cexp_mul_I_sub_cexp_mul_I_le _ _
    _ = ∑ w : (Fin N → Fin N) × Equiv.Perm (Fin N), K⁻¹ * |s * (S w - T w)| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [mul_sub]
    _ ≤ √(∑ w : (Fin N → Fin N) × Equiv.Perm (Fin N), K⁻¹ * (s * (S w - T w)) ^ 2) := hcs
    _ = |s| * √(K⁻¹ * ∑ w : (Fin N → Fin N) × Equiv.Perm (Fin N), (S w - T w) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg s), Finset.mul_sum,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun w _ => by ring

/-- **The characteristic-function form of Hájek's projection**: for `N ≥ 2`, centred `a`,
nondecreasing `c` with `|c x| ≤ η (∑ c²)^{1/2}` and `A² = ∑ a² > 0`, `B² = ∑ c² > 0`, the
characteristic function of `√(N − 1) S/(A B)` at `t` differs from
`∏ᵢ N⁻¹ ∑ⱼ exp(i t √(N − 1) aᵢ cⱼ/(A B))` by at most `|t| √(8 η)`. -/
theorem norm_rankCharFun_sub_prod_le_of_abs_le (hN : 2 ≤ N) {a c : Fin N → ℝ}
    (ha : ∑ i, a i = 0) (hc : Monotone c) (hP : 0 < (∑ i, a i ^ 2) * ∑ i, c i ^ 2) {η : ℝ}
    (hη : 0 ≤ η) (hM : ∀ x, |c x| ≤ η * √(∑ i, c i ^ 2)) (t : ℝ) :
    ‖rankCharFun a c (t * √((N : ℝ) - 1) / √((∑ i, a i ^ 2) * ∑ i, c i ^ 2)) -
      ∏ i, ((N : ℂ)⁻¹ * ∑ j, exp (((t * √((N : ℝ) - 1) /
        √((∑ i, a i ^ 2) * ∑ i, c i ^ 2) * (a i * c j)) : ℝ) * I))‖ ≤ |t| * √(8 * η) := by
  set A2 := ∑ i, a i ^ 2 with hA2
  set B2 := ∑ i, c i ^ 2 with hB2
  have hA0 : 0 ≤ A2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB0 : 0 ≤ B2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set s := t * √((N : ℝ) - 1) / √(A2 * B2) with hs
  refine (norm_rankCharFun_sub_prod_le (by omega) a c s).trans ?_
  set V := ((N : ℝ) ^ N * N.factorial)⁻¹ * ∑ J : Fin N → Fin N, ∑ τ : Equiv.Perm (Fin N),
    (rankStat a c (hajekPerm J τ) - ∑ i, a i * c (J i)) ^ 2 with hV
  have hV1 := avg_sq_rankStat_sub_hajek_le hN ha hc hM
  rw [← hA2, ← hB2] at hV1
  have hBB : √B2 * √B2 = B2 := Real.mul_self_sqrt hB0
  have hBpos : 0 < B2 := lt_of_le_of_ne hB0 fun h => by
    rw [← h, mul_zero] at hP; exact lt_irrefl _ hP
  have hApos : 0 < A2 := lt_of_le_of_ne hA0 fun h => by
    rw [← h, zero_mul] at hP; exact lt_irrefl _ hP
  have hV1' : V ≤ 8 * η * A2 * B2 / (N - 1) := by
    refine hV1.trans_eq ?_
    rw [show 8 * (η * √B2) * A2 * √B2 / (N - 1) = 8 * η * A2 * (√B2 * √B2) / (N - 1) by ring,
      hBB]
  have hV2 : s ^ 2 * V ≤ 8 * η * t ^ 2 := by
    have hs2 : s ^ 2 = t ^ 2 * (N - 1) / (A2 * B2) := by
      rw [hs, div_pow, mul_pow, Real.sq_sqrt hN1.le, Real.sq_sqrt hP.le]
    rw [hs2]
    calc t ^ 2 * (N - 1) / (A2 * B2) * V
        ≤ t ^ 2 * (N - 1) / (A2 * B2) * (8 * η * A2 * B2 / (N - 1)) := by gcongr
      _ = 8 * η * t ^ 2 := by field_simp
  have hV0 : 0 ≤ V := by
    rw [hV]; positivity
  calc |s| * √V = √(s ^ 2 * V) := by
        rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]
    _ ≤ √(8 * η * t ^ 2) := Real.sqrt_le_sqrt hV2
    _ = |t| * √(8 * η) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, mul_comm]

end CharFun

section Converse

/-- Comparison of one term of the book's Lindeberg ratio with the Lindeberg function of the
projection summand: for `N ≥ 2`, `P > 0` and `κ = √(N − 1)/√P`,
`x² 1{ε √P < √N |x|}/P ≤ 2 N⁻¹ (κ x)² 1{|κ x| > ε/2}`. -/
theorem rankLindeberg_term_le_two_mul_indicator {N : ℕ} (hN : 2 ≤ N) {P : ℝ} (hP : 0 < P)
    (ε x : ℝ) :
    (if ε * √P < √(N : ℝ) * |x| then x ^ 2 else 0) / P ≤
      2 * ((N : ℝ)⁻¹ * {y : ℝ | ε / 2 < |y|}.indicator (fun y => y ^ 2)
        (√((N : ℝ) - 1) / √P * x)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hsP : 0 < √P := Real.sqrt_pos.2 hP
  split_ifs with h
  · have hroot : √(N : ℝ) ≤ 2 * √((N : ℝ) - 1) := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hmem : ε / 2 < |√((N : ℝ) - 1) / √P * x| := by
      rw [abs_mul, abs_of_pos (div_pos (Real.sqrt_pos.2 hN1) hsP), div_mul_eq_mul_div,
        lt_div_iff₀ hsP]
      have := mul_le_mul_of_nonneg_right hroot (abs_nonneg x)
      linarith
    rw [Set.indicator_of_mem (by exact hmem)]
    rw [mul_pow, div_pow, Real.sq_sqrt hN1.le, Real.sq_sqrt hP.le]
    rw [div_le_iff₀ hP]
    have hx := sq_nonneg x
    have : x ^ 2 ≤ 2 * ((N : ℝ)⁻¹ * ((N - 1) / P * x ^ 2)) * P := by
      field_simp
      nlinarith
    exact this
  · rw [zero_div]
    exact mul_nonneg zero_le_two (mul_nonneg (inv_nonneg.2 hNpos.le)
      (Set.indicator_nonneg (fun y _ => sq_nonneg y) _))

private theorem rank_projection_char_limit {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} (hN : Tendsto N l atTop) (a b : ∀ n, Fin (N n) → ℝ)
    (hA : ∀ᶠ n in l, 0 < ∑ i, centredScores (a n) i ^ 2)
    (hB : ∀ᶠ n in l, 0 < ∑ i, centredScores (b n) i ^ 2)
    (hNa : ∀ δ > 0, ∀ᶠ n in l, ∀ i,
      centredScores (a n) i ^ 2 ≤ δ * ∑ j, centredScores (a n) j ^ 2)
    (hNb : ∀ δ > 0, ∀ᶠ n in l, ∀ i,
      centredScores (b n) i ^ 2 ≤ δ * ∑ j, centredScores (b n) j ^ 2)
    (hconv : Tendsto (β := ProbabilityMeasure ℝ)
      (fun n => ⟨rankStdLaw (a n) (b n), inferInstance⟩) l
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩)) :
    let a' : ∀ n, Fin (N n) → ℝ := fun n => centredScores (a n)
    let cb : ∀ n, Fin (N n) → ℝ := fun n => centredScores (b n)
    let c : ∀ n, Fin (N n) → ℝ := fun n => cb n ∘ Tuple.sort (cb n)
    let A2 : ι → ℝ := fun n => ∑ i, a' n i ^ 2
    let B2 : ι → ℝ := fun n => ∑ i, c n i ^ 2
    let φ : ι → ℝ → ℂ := fun n t => ∏ i, ((N n : ℂ)⁻¹ * ∑ j,
    exp (((t * √((N n : ℝ) - 1) / √(A2 n * B2 n) * (a' n i * c n j)) : ℝ) * I))
    ∀ t, Tendsto (fun n => φ n t) l (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ)) := by
  dsimp only
  set a' : ∀ n, Fin (N n) → ℝ := fun n => centredScores (a n) with ha'
  set cb : ∀ n, Fin (N n) → ℝ := fun n => centredScores (b n) with hcb
  set c : ∀ n, Fin (N n) → ℝ := fun n => cb n ∘ Tuple.sort (cb n) with hc
  have hcmono : ∀ n, Monotone (c n) := fun n => Tuple.monotone_sort (cb n)
  have hsum_a : ∀ n, ∑ i, a' n i = 0 := fun n => sum_centredScores _
  have hsum_c : ∀ n, ∑ i, c n i = 0 := fun n => by
    simp only [hc, Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sort (cb n)) (cb n)]
    exact sum_centredScores _
  have hsq_c : ∀ n, ∑ i, c n i ^ 2 = ∑ i, cb n i ^ 2 := fun n =>
    Equiv.sum_comp (Tuple.sort (cb n)) (fun i => cb n i ^ 2)
  set A2 : ι → ℝ := fun n => ∑ i, a' n i ^ 2 with hA2
  set B2 : ι → ℝ := fun n => ∑ i, c n i ^ 2 with hB2
  set κ : ι → ℝ := fun n => √((N n : ℝ) - 1) / √(A2 n * B2 n) with hκ
  have hB' : ∀ᶠ n in l, 0 < B2 n := hB.mono fun n h => by simp only [hB2, hsq_c]; exact h
  -- Step 1: convergence of the characteristic functions of the standardized statistic.
  have hcf : ∀ t : ℝ, Tendsto (fun n => charFun (rankStdLaw (a n) (b n)) t) l
      (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ)) := by
    intro t
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hconv
      (BoundedContinuousFunction.innerProbChar t)
    simp only [ProbabilityMeasure.coe_mk, ← charFun_eq_integral_innerProbChar] at h
    have hlim : charFun (gaussianReal 0 1) t = (Real.exp (-(t ^ 2 / 2)) : ℂ) := by
      rw [charFun_gaussianReal]
      push_cast
      congr 1
      ring
    rwa [hlim] at h
  -- Step 2: the product of the characteristic functions of the projection summands.
  set φ : ι → ℝ → ℂ := fun n t => ∏ i, ((N n : ℂ)⁻¹ * ∑ j,
    exp (((t * √((N n : ℝ) - 1) / √(A2 n * B2 n) * (a' n i * c n j)) : ℝ) * I)) with hφdef
  have hφ : ∀ t, Tendsto (fun n => φ n t) l (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ)) := by
    intro t
    rw [Metric.tendsto_nhds]
    intro γ hγ
    set η : ℝ := (γ / (2 * (|t| + 1))) ^ 2 / 8 with hη
    have hη0 : 0 < η := by positivity
    have hηt : |t| * √(8 * η) < γ / 2 := by
      have e : √(8 * η) = γ / (2 * (|t| + 1)) := by
        rw [hη, mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0),
          Real.sqrt_sq (by positivity)]
      rw [e, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg t]
    filter_upwards [Metric.tendsto_nhds.1 (hcf t) (γ / 2) (by positivity),
      hNb (η ^ 2) (by positivity), hA, hB', hN.eventually_ge_atTop 2] with n hn hnb hnA hnB hn2
    have hM : ∀ x, |c n x| ≤ η * √(B2 n) := by
      intro x
      have h1 : c n x ^ 2 ≤ η ^ 2 * B2 n := by
        have e : B2 n = ∑ i, cb n i ^ 2 := hsq_c n
        rw [e]
        exact hnb (Tuple.sort (cb n) x)
      calc |c n x| = √(c n x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √(η ^ 2 * B2 n) := Real.sqrt_le_sqrt h1
        _ = η * √(B2 n) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη0.le]
    have hkey := norm_rankCharFun_sub_prod_le_of_abs_le hn2 (hsum_a n) (hcmono n)
      (mul_pos hnA hnB) hη0.le hM t
    have hrank : rankCharFun (a' n) (c n) (t * √((N n : ℝ) - 1) / √(A2 n * B2 n)) =
        charFun (rankStdLaw (a n) (b n)) t := by
      rw [charFun_rankStdLaw hn2 (by rw [← hsq_c]; exact mul_pos hnA hnB),
        hc, rankCharFun_comp_perm, show B2 n = ∑ l, cb n l ^ 2 from hsq_c n]
    rw [hrank] at hkey
    rw [dist_eq_norm] at hn ⊢
    calc ‖φ n t - (Real.exp (-(t ^ 2 / 2)) : ℂ)‖
        ≤ ‖φ n t - charFun (rankStdLaw (a n) (b n)) t‖ +
            ‖charFun (rankStdLaw (a n) (b n)) t - (Real.exp (-(t ^ 2 / 2)) : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < γ / 2 + γ / 2 := by
          refine add_lt_add_of_le_of_lt ?_ hn
          rw [norm_sub_rev]
          exact hkey.trans hηt.le
      _ = γ := by ring
  exact hφ

/-- **The rank central limit theorem, "only if" direction** (van der Vaart and Wellner (2023),
Proposition A.5.3, p. 627; Hájek (1961)): along any filter, let `N n → ∞`, let `a n, b n` be
score vectors with `A² = ∑ (aᵢ − ā)² > 0` and `B² = ∑ (bᵢ − b̄)² > 0` eventually, satisfying
the Noether conditions `maxᵢ (aᵢ − ā)²/A² → 0` and `maxᵢ (bᵢ − b̄)²/B² → 0` (in the form
`∀ δ > 0`, eventually `(aᵢ − ā)² ≤ δ A²` for all `i`). If the law of the standardized rank
statistic `(Sₙ − E Sₙ)/σ(Sₙ)` converges weakly to `N(0, 1)`, then the Lindeberg-type
condition `∑_{(i,j) : √N |aᵢ − ā| |bⱼ − b̄| > ε A B} (aᵢ − ā)² (bⱼ − b̄)²/(A² B²) → 0` holds
for every `ε > 0`.

Proof (following Hájek): sort `b`; couple the uniform permutation with independent uniform
positions `J` (`hajekPerm`), so that `S` is close in `L²` to the sum of independent terms
`T = ∑ᵢ (aᵢ − ā)(b_{J i} − b̄)` under the Noether condition on `b`
(`avg_sq_rankStat_sub_hajek_le`); hence `T/σ(S)` is asymptotically normal, its summands are
uniformly negligible by the Noether condition on `a`, and Feller's converse
(`tendsto_lindeberg_of_tendsto_prod_integral_cexp`) yields the Lindeberg condition for `T`,
which dominates the book's ratio (`rankLindeberg_term_le_two_mul_indicator`). -/
theorem tendsto_rankLindebergRatio_of_tendsto_rankStdLaw {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} (hN : Tendsto N l atTop) (a b : ∀ n, Fin (N n) → ℝ)
    (hA : ∀ᶠ n in l, 0 < ∑ i, centredScores (a n) i ^ 2)
    (hB : ∀ᶠ n in l, 0 < ∑ i, centredScores (b n) i ^ 2)
    (hNa : ∀ δ > 0, ∀ᶠ n in l, ∀ i,
      centredScores (a n) i ^ 2 ≤ δ * ∑ j, centredScores (a n) j ^ 2)
    (hNb : ∀ δ > 0, ∀ᶠ n in l, ∀ i,
      centredScores (b n) i ^ 2 ≤ δ * ∑ j, centredScores (b n) j ^ 2)
    (hconv : Tendsto (β := ProbabilityMeasure ℝ)
      (fun n => ⟨rankStdLaw (a n) (b n), inferInstance⟩) l
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => rankLindebergRatio (centredScores (a n)) (centredScores (b n)) ε) l
      (𝓝 0) := by
  set a' : ∀ n, Fin (N n) → ℝ := fun n => centredScores (a n) with ha'
  set cb : ∀ n, Fin (N n) → ℝ := fun n => centredScores (b n) with hcb
  set c : ∀ n, Fin (N n) → ℝ := fun n => cb n ∘ Tuple.sort (cb n) with hc
  have hcmono : ∀ n, Monotone (c n) := fun n => Tuple.monotone_sort (cb n)
  have hsum_a : ∀ n, ∑ i, a' n i = 0 := fun n => sum_centredScores _
  have hsum_c : ∀ n, ∑ i, c n i = 0 := fun n => by
    simp only [hc, Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sort (cb n)) (cb n)]
    exact sum_centredScores _
  have hsq_c : ∀ n, ∑ i, c n i ^ 2 = ∑ i, cb n i ^ 2 := fun n =>
    Equiv.sum_comp (Tuple.sort (cb n)) (fun i => cb n i ^ 2)
  set A2 : ι → ℝ := fun n => ∑ i, a' n i ^ 2 with hA2
  set B2 : ι → ℝ := fun n => ∑ i, c n i ^ 2 with hB2
  set κ : ι → ℝ := fun n => √((N n : ℝ) - 1) / √(A2 n * B2 n) with hκ
  have hB' : ∀ᶠ n in l, 0 < B2 n := hB.mono fun n h => by simp only [hB2, hsq_c]; exact h
  set φ : ι → ℝ → ℂ := fun n t => ∏ i, ((N n : ℂ)⁻¹ * ∑ j,
    exp (((t * √((N n : ℝ) - 1) / √(A2 n * B2 n) * (a' n i * c n j)) : ℝ) * I)) with hφdef
  have hφ : ∀ t, Tendsto (fun n => φ n t) l (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ)) :=
    rank_projection_char_limit hN a b hA hB hNa hNb hconv
  -- Step 3: Feller's converse for the projection.
  have hne : ∀ n, Nonempty (Fin (N n) → Fin (N n)) := fun n => ⟨id⟩
  have hP : ∀ n, IsProbabilityMeasure (unifLaw (id : (Fin (N n) → Fin (N n)) → _)) :=
    fun n => isProbabilityMeasure_unifLaw _
  set Z : ∀ n, Fin (N n) → (Fin (N n) → Fin (N n)) → ℝ :=
    fun n i J => κ n * (a' n i * c n (J i)) with hZ
  have hint : ∀ n (i : Fin (N n)) (g : ℝ → ℝ),
      ∫ J, g (Z n i J) ∂unifLaw (id : (Fin (N n) → Fin (N n)) → _) =
        (N n : ℝ)⁻¹ * ∑ j, g (κ n * (a' n i * c n j)) := by
    intro n i g
    have hpos : 0 < N n := i.pos
    rw [integral_unifLaw, smul_eq_mul]
    simp only [id, hZ]
    rw [sum_resampleIndex_apply hpos (fun j => g (κ n * (a' n i * c n j))) i]
    have hcard : (Fintype.card (Fin (N n) → Fin (N n)) : ℝ) ≠ 0 := by positivity
    field_simp
  have hintC : ∀ n (i : Fin (N n)) (t : ℝ),
      ∫ J, exp ((t * Z n i J : ℝ) * I) ∂unifLaw (id : (Fin (N n) → Fin (N n)) → _) =
        (N n : ℂ)⁻¹ * ∑ j, exp (((t * (κ n * (a' n i * c n j))) : ℝ) * I) := by
    intro n i t
    have hpos : 0 < N n := i.pos
    rw [integral_unifLaw, Complex.real_smul]
    simp only [id, hZ]
    rw [sum_resampleIndex_apply_complex hpos
      (fun j => exp (((t * (κ n * (a' n i * c n j))) : ℝ) * I)) i]
    have hcard : (Fintype.card (Fin (N n) → Fin (N n)) : ℝ) ≠ 0 := by positivity
    have hcardC : (Fintype.card (Fin (N n) → Fin (N n)) : ℂ) ≠ 0 := by exact_mod_cast hcard
    have hN0 : (N n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [← mul_assoc]
    apply congrArg (fun z : ℂ => z * ∑ j, exp (((t * (κ n * (a' n i * c n j))) : ℝ) * I))
    push_cast
    field_simp
  have hvar : ∀ n (i : Fin (N n)),
      ∫ J, Z n i J ^ 2 ∂unifLaw (id : (Fin (N n) → Fin (N n)) → _) =
        κ n ^ 2 * a' n i ^ 2 * B2 n / N n := by
    intro n i
    rw [hint n i (fun y => y ^ 2)]
    simp only [hB2, Finset.mul_sum]
    rw [div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hκ2 : ∀ n, 2 ≤ N n → 0 < A2 n * B2 n → κ n ^ 2 = (N n - 1) / (A2 n * B2 n) := by
    intro n hn2 hP
    have hN1 : (0 : ℝ) ≤ N n - 1 := by
      have : (2 : ℝ) ≤ N n := by exact_mod_cast hn2
      linarith
    simp only [hκ]
    rw [div_pow, Real.sq_sqrt hN1, Real.sq_sqrt hP.le]
  have hFeller := tendsto_lindeberg_of_tendsto_prod_integral_cexp
    (P := fun n => unifLaw (id : (Fin (N n) → Fin (N n)) → _)) (Z := Z) (v := 1)
    (fun n i => MemLp.of_discrete)
    (fun n i => by
      have h := hint n i id
      simp only [id] at h
      rw [h]
      simp only [← Finset.mul_sum, hsum_c, mul_zero])
    (by
      have hNr : Tendsto (fun n => (N n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
      have hlim : Tendsto (fun n => 1 - ((N n : ℝ))⁻¹) l (𝓝 1) := by
        simpa using (tendsto_inv_atTop_zero.comp hNr).const_sub 1
      refine hlim.congr' ?_
      filter_upwards [hA, hB', hN.eventually_ge_atTop 2] with n hnA hnB hn2
      have hN1 : (0 : ℝ) < N n - 1 := by
        have : (2 : ℝ) ≤ N n := by exact_mod_cast hn2
        linarith
      simp only [hvar, hκ2 n hn2 (mul_pos hnA hnB)]
      rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      have eA : ∑ i, a' n i ^ 2 = A2 n := rfl
      rw [eA]
      have hN0 : (N n : ℝ) ≠ 0 := by positivity
      have hA0 : A2 n ≠ 0 := hnA.ne'
      have hB0 : B2 n ≠ 0 := hnB.ne'
      field_simp)
    (fun δ hδ => by
      filter_upwards [hNa δ hδ, hA, hB', hN.eventually_ge_atTop 2] with n hna hnA hnB hn2 i
      have hN1 : (0 : ℝ) < N n - 1 := by
        have : (2 : ℝ) ≤ N n := by exact_mod_cast hn2
        linarith
      have hNp : (0 : ℝ) < N n := by linarith
      rw [hvar, hκ2 n hn2 (mul_pos hnA hnB)]
      have hai := hna i
      have e : (N n - 1 : ℝ) / (A2 n * B2 n) * a' n i ^ 2 * B2 n / N n =
          (N n - 1) / N n * (a' n i ^ 2 / A2 n) := by
        field_simp
      rw [e]
      have h1 : (N n - 1 : ℝ) / N n ≤ 1 := by rw [div_le_one hNp]; linarith
      have h2 : a' n i ^ 2 / A2 n ≤ δ := by rw [div_le_iff₀ hnA]; exact hai
      calc (N n - 1 : ℝ) / N n * (a' n i ^ 2 / A2 n) ≤ 1 * δ :=
            mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = δ := one_mul δ)
    (fun t => by
      rw [show -(1 * t ^ 2 / 2) = -(t ^ 2 / 2) by ring]
      refine (hφ t).congr fun n => ?_
      simp only [hφdef]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hintC n i t]
      apply congrArg (fun z : ℂ => (N n : ℂ)⁻¹ * z)
      refine Finset.sum_congr rfl fun j _ => ?_
      apply congrArg (fun z : ℝ => exp ((z : ℂ) * I))
      simp only [hκ]
      ring)
    (by positivity : (0 : ℝ) < ε / 2)
  -- Step 4: the book's ratio is dominated by twice the projection's Lindeberg sum.
  refine squeeze_zero' (Eventually.of_forall fun n => rankLindebergRatio_nonneg _ _ _) ?_
    (by simpa using hFeller.const_mul 2)
  filter_upwards [hA, hB', hN.eventually_ge_atTop 2] with n hnA hnB hn2
  have hPpos : 0 < A2 n * B2 n := mul_pos hnA hnB
  rw [show rankLindebergRatio (centredScores (a n)) (centredScores (b n)) ε =
      rankLindebergRatio (a' n) (c n) ε by rw [hc, rankLindebergRatio_comp_perm]]
  calc rankLindebergRatio (a' n) (c n) ε
      = ∑ i, ∑ j, (if ε * √((∑ l, a' n l ^ 2) * ∑ l, c n l ^ 2) <
          √(N n : ℝ) * |a' n i * c n j| then (a' n i * c n j) ^ 2 else 0) /
            ((∑ l, a' n l ^ 2) * ∑ l, c n l ^ 2) := by
        rw [rankLindebergRatio, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]
    _ ≤ ∑ i, ∑ j, 2 * ((N n : ℝ)⁻¹ * {y : ℝ | ε / 2 < |y|}.indicator (fun y => y ^ 2)
          (κ n * (a' n i * c n j))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          rankLindeberg_term_le_two_mul_indicator hn2 hPpos ε _
    _ = 2 * ∑ i, ∫ J, {y : ℝ | ε / 2 < |y|}.indicator (fun y => y ^ 2) (Z n i J)
          ∂unifLaw (id : (Fin (N n) → Fin (N n)) → _) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hint n i ({y : ℝ | ε / 2 < |y|}.indicator fun y => y ^ 2), ← Finset.mul_sum,
          ← Finset.mul_sum]

end Converse

section Iff

/-- **The rank central limit theorem** (van der Vaart and Wellner (2023), Proposition A.5.3,
p. 627; Hájek (1961)), both directions: along a countably generated filter, let `N n → ∞`,
let `a n, b n` be score vectors with `A, B > 0` eventually satisfying the Noether conditions.
Then the law of the standardized rank statistic `(Sₙ − E Sₙ)/σ(Sₙ)` converges weakly to
`N(0, 1)` if and only if the Lindeberg-type condition holds for every `ε > 0`.

The Noether conditions are used only for the "only if" direction
(`tendsto_rankLindebergRatio_of_tendsto_rankStdLaw`); the "if" direction
(`tendsto_rankStdLaw_of_lindeberg`) holds without them. -/
theorem tendsto_rankStdLaw_iff_lindeberg {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {N : ι → ℕ} (hN : Tendsto N l atTop) (a b : ∀ n, Fin (N n) → ℝ)
    (hA : ∀ᶠ n in l, 0 < ∑ i, centredScores (a n) i ^ 2)
    (hB : ∀ᶠ n in l, 0 < ∑ i, centredScores (b n) i ^ 2)
    (hNa : ∀ δ > 0, ∀ᶠ n in l, ∀ i,
      centredScores (a n) i ^ 2 ≤ δ * ∑ j, centredScores (a n) j ^ 2)
    (hNb : ∀ δ > 0, ∀ᶠ n in l, ∀ i,
      centredScores (b n) i ^ 2 ≤ δ * ∑ j, centredScores (b n) j ^ 2) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨rankStdLaw (a n) (b n), inferInstance⟩)
        l (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) ↔
      ∀ ε > 0, Tendsto (fun n => rankLindebergRatio (centredScores (a n))
        (centredScores (b n)) ε) l (𝓝 0) :=
  ⟨fun h _ hε => tendsto_rankLindebergRatio_of_tendsto_rankStdLaw hN a b hA hB hNa hNb h hε,
    tendsto_rankStdLaw_of_lindeberg hN a b hA hB⟩

end Iff

section ConverseExample

/-- **Non-vacuity of the "only if" direction**: for the uncentred scores `aᵢ = 1 + sᵢ`,
`bᵢ = sᵢ` with `s = (1, …, 1, −1, …, −1)` on `2k` positions, every hypothesis of
`tendsto_rankLindebergRatio_of_tendsto_rankStdLaw` is discharged (the Noether conditions hold
since all centred scores have modulus one, and asymptotic normality is
`tendsto_rankStdLaw_shiftedSigns`), and the theorem returns the Lindeberg condition. -/
theorem tendsto_rankLindebergRatio_shiftedSigns_of_converse {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => rankLindebergRatio
      (centredScores (N := k + k) (fun i => twoSampleSigns k i + 1))
      (centredScores (twoSampleSigns k)) ε) atTop (𝓝 0) := by
  have hb : ∀ k, centredScores (twoSampleSigns k) = twoSampleSigns k := fun k => by
    simpa using centredScores_twoSampleSigns_add k 0
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < ∑ i, twoSampleSigns k i ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [sum_twoSampleSigns_sq]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnoe : ∀ δ > 0, ∀ᶠ k : ℕ in atTop, ∀ i,
      twoSampleSigns k i ^ 2 ≤ δ * ∑ j, twoSampleSigns k j ^ 2 := by
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
    filter_upwards [eventually_ge_atTop m] with k hk i
    have h1 : twoSampleSigns k i ^ 2 = 1 := by
      simp only [twoSampleSigns]; split_ifs <;> norm_num
    rw [h1, sum_twoSampleSigns_sq]
    have hk' : δ⁻¹ < (k : ℝ) := hm.trans_le (by exact_mod_cast hk)
    have := (inv_lt_iff_one_lt_mul₀ hδ).1 hk'
    nlinarith
  refine tendsto_rankLindebergRatio_of_tendsto_rankStdLaw (N := fun k => k + k)
    tendsto_add_self_atTop (fun k => fun i => twoSampleSigns k i + 1) twoSampleSigns ?_ ?_ ?_ ?_
    tendsto_rankStdLaw_shiftedSigns hε
  · simpa only [centredScores_twoSampleSigns_add] using hpos
  · simpa only [hb] using hpos
  · simpa only [centredScores_twoSampleSigns_add] using hnoe
  · simpa only [hb] using hnoe

end ConverseExample

section BlockExample

/-- Block indicator scores on `k²` positions: `1` on the first `k`, `0` elsewhere. The rank
statistic with `a = b` equal to these scores counts the overlap of a fixed `k`-subset with a
uniformly random `k`-subset of `k²` positions (hypergeometric, asymptotically Poisson(1)). -/
noncomputable def blockScores (k : ℕ) : Fin (k * k) → ℝ :=
  fun i => if (i : ℕ) < k then 1 else 0

theorem sum_blockScores (k : ℕ) : ∑ i, blockScores k i = k := by
  rw [show (∑ i, blockScores k i) = ∑ i : Fin (k * k), (fun m : ℕ => if m < k then (1 : ℝ)
      else 0) i from rfl, Fin.sum_univ_eq_sum_range (fun m => if m < k then (1 : ℝ) else 0),
    Finset.sum_boole]
  have hfil : (Finset.range (k * k)).filter (fun m => m < k) = Finset.range k := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le h (Nat.le_mul_self k), h⟩
  rw [hfil, Finset.card_range]

theorem centredScores_blockScores {k : ℕ} (hk : 1 ≤ k) (i : Fin (k * k)) :
    centredScores (blockScores k) i = (if (i : ℕ) < k then 1 else 0) - 1 / k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp only [centredScores, scoreMean]
  rw [sum_blockScores]
  simp only [blockScores]
  congr 1
  push_cast
  field_simp

theorem sum_centredScores_blockScores_sq {k : ℕ} (hk : 1 ≤ k) :
    ∑ i, centredScores (blockScores k) i ^ 2 = (k : ℝ) - 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have e : ∀ i : Fin (k * k), centredScores (blockScores k) i ^ 2 =
      blockScores k i * (1 - 2 / k) + 1 / ((k : ℝ) * k) := by
    intro i
    rw [centredScores_blockScores hk, blockScores]
    split_ifs <;> field_simp <;> ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, sum_blockScores, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The Lindeberg ratio of the block scores stays at least `1/4` (for `ε = 1/4`, `k ≥ 2`):
the `k²` pairs inside the block each carry the large product `(1 − 1/k)²`. -/
theorem quarter_le_rankLindebergRatio_blockScores {k : ℕ} (hk : 2 ≤ k) :
    1 / 4 ≤ rankLindebergRatio (centredScores (blockScores k))
      (centredScores (blockScores k)) (1 / 4) := by
  have hk1 : 1 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  set x := centredScores (blockScores k) with hx
  have hA := sum_centredScores_blockScores_sq hk1
  rw [← hx] at hA
  set S : Finset (Fin (k * k)) := Finset.univ.filter fun i => (i : ℕ) < k with hS
  have hcardS : S.card = k := by
    have h := sum_blockScores k
    simp only [blockScores] at h
    rw [Finset.sum_boole] at h
    exact_mod_cast h
  have hxS : ∀ i ∈ S, x i = 1 - 1 / k := fun i hi => by
    rw [hx, centredScores_blockScores hk1]
    simp only [(Finset.mem_filter.1 hi).2, ↓reduceIte]
  have hsq : √(((k : ℝ) - 1) * ((k : ℝ) - 1)) = k - 1 := Real.sqrt_mul_self (by linarith)
  have hkk : √((k * k : ℕ) : ℝ) = k := by push_cast; exact Real.sqrt_mul_self (by positivity)
  have hterm : ∀ i ∈ S, ∀ j ∈ S, (if 1 / 4 * √((∑ l, x l ^ 2) * ∑ l, x l ^ 2) <
      √((k * k : ℕ) : ℝ) * |x i * x j| then x i ^ 2 * x j ^ 2 else 0) = (1 - 1 / k) ^ 4 := by
    intro i hi j hj
    rw [hxS i hi, hxS j hj, hA, hsq, hkk]
    have hpos : 0 ≤ (1 - 1 / (k : ℝ)) * (1 - 1 / k) := by
      have : 1 / (k : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hcond : 1 / 4 * (↑k - 1) < ↑k * ((1 - 1 / (k : ℝ)) * (1 - 1 / ↑k)) := by
      have : 1 / (k : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have e : (k : ℝ) * ((1 - 1 / k) * (1 - 1 / k)) = (k - 1) * (1 - 1 / k) := by
        field_simp
      rw [e]
      nlinarith
    rw [abs_of_nonneg hpos]
    simp only [hcond, ↓reduceIte]
    ring
  have hnn : ∀ i j, 0 ≤ (if 1 / 4 * √((∑ l, x l ^ 2) * ∑ l, x l ^ 2) <
      √((k * k : ℕ) : ℝ) * |x i * x j| then x i ^ 2 * x j ^ 2 else 0) := fun i j => by
    split_ifs <;> positivity
  have hlow : (k : ℝ) * k * (1 - 1 / k) ^ 4 ≤ ∑ i, ∑ j, (if 1 / 4 *
      √((∑ l, x l ^ 2) * ∑ l, x l ^ 2) < √((k * k : ℕ) : ℝ) * |x i * x j|
      then x i ^ 2 * x j ^ 2 else 0) := by
    calc (k : ℝ) * k * (1 - 1 / k) ^ 4 = ∑ i ∈ S, ∑ j ∈ S, (1 - 1 / (k : ℝ)) ^ 4 := by
          simp only [Finset.sum_const, hcardS, nsmul_eq_mul]; ring
      _ = ∑ i ∈ S, ∑ j ∈ S, (if 1 / 4 * √((∑ l, x l ^ 2) * ∑ l, x l ^ 2) <
          √((k * k : ℕ) : ℝ) * |x i * x j| then x i ^ 2 * x j ^ 2 else 0) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
            (hterm i hi j hj).symm
      _ ≤ ∑ i ∈ S, ∑ j, _ := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ => hnn i j
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => Finset.sum_nonneg fun j _ => hnn i j
  rw [rankLindebergRatio, le_div_iff₀ (by rw [hA]; nlinarith)]
  refine le_trans ?_ hlow
  rw [hA]
  have e : (k : ℝ) * k * (1 - 1 / k) ^ 4 = ((k : ℝ) - 1) ^ 4 / (k * k) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((k : ℝ) - 2), sq_nonneg ((k : ℝ) - 1)]

/-- **The "only if" direction detects non-normality**: for the block scores
(`a = b = 1` on `k` of `k²` positions), both Noether conditions hold, but the Lindeberg-type
condition fails, so by `tendsto_rankLindebergRatio_of_tendsto_rankStdLaw` the standardized
rank statistic (the standardized overlap count of two `k`-subsets of `k²` positions) does not
converge in distribution to `N(0, 1)`. -/
theorem not_tendsto_rankStdLaw_blockScores :
    ¬ Tendsto (β := ProbabilityMeasure ℝ) (fun k => ⟨rankStdLaw (N := k * k) (blockScores k)
      (blockScores k), inferInstance⟩) atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  intro h
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < ∑ i, centredScores (blockScores k) i ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [sum_centredScores_blockScores_sq (by omega)]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnoe : ∀ δ > 0, ∀ᶠ k : ℕ in atTop, ∀ i,
      centredScores (blockScores k) i ^ 2 ≤ δ * ∑ j, centredScores (blockScores k) j ^ 2 := by
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (δ⁻¹ + 1)
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 2] with k hk hk2 i
    rw [sum_centredScores_blockScores_sq (by omega), centredScores_blockScores (by omega)]
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hk' : δ⁻¹ + 1 < (k : ℝ) := hm.trans_le (by exact_mod_cast hk)
    have h1 : 1 ≤ δ * ((k : ℝ) - 1) := by
      have := (inv_lt_iff_one_lt_mul₀ hδ).1 (by linarith : δ⁻¹ < (k : ℝ) - 1)
      linarith
    have h2 : ((if (i : ℕ) < k then (1 : ℝ) else 0) - 1 / k) ^ 2 ≤ 1 := by
      have : 0 < 1 / (k : ℝ) := by positivity
      have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      split_ifs <;> nlinarith
    linarith
  have hL := tendsto_rankLindebergRatio_of_tendsto_rankStdLaw (N := fun k => k * k)
    (tendsto_atTop_mono (fun k => Nat.le_mul_self k) tendsto_id) blockScores blockScores
    hpos hpos hnoe hnoe h (by norm_num : (0 : ℝ) < 1 / 4)
  have hge : ∀ᶠ k : ℕ in atTop, 1 / 4 ≤ rankLindebergRatio (centredScores (blockScores k))
      (centredScores (blockScores k)) (1 / 4) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact quarter_le_rankLindebergRatio_blockScores hk
  have := ge_of_tendsto hL hge
  norm_num at this

end BlockExample

end EmpiricalProcess
