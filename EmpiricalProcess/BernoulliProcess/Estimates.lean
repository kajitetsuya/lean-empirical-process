/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.Basic
import EmpiricalProcess.Bootstrap.Inequality

/-!
# Bernoulli processes: comparison, the diameter bound and the decomposition lemma

Results from Section 2 ("Estimates for Bernoulli processes", pp. 1174–1179) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

in the setting of `EmpiricalProcess.BernoulliProcess.Basic` (index set `I = Fin n`, `b(T)` by
the finite-subset convention of p. 1167, with values in `ℝ≥0∞`).

## Main declarations

* `sup'_add_add_sup'_sub_le`: the two-point inequality behind the comparison theorem.
* `sum_sup'_le_of_abs_sub_le`: **Theorem 2.2** of [BL14] (p. 1175; Talagrand's comparison
  theorem for Bernoulli processes) in a finite, general form: for a finite nonempty family `F`,
  shifts `aₜ` and coefficient vectors `x_t, y_t` indexed by a finite set `ι` with
  `|y_{s,i} − y_{t,i}| ≤ |x_{s,i} − x_{t,i}|` for all `s, t ∈ F` and all `i`,
  `E max_{t ∈ F} (aₜ + ∑ᵢ y_{t,i} εᵢ) ≤ E max_{t ∈ F} (aₜ + ∑ᵢ x_{t,i} εᵢ)`, written as sums
  over all sign vectors.
* `bernoulliB_le_of_dominated`: `b(S) ≤ b(T)` whenever some `ψ : S → T` is coordinatewise
  expanding, `|sᵢ − s'ᵢ| ≤ |ψ(s)ᵢ − ψ(s')ᵢ|`.
* `bernoulliB_image_contraction_le`: **Theorem 2.2** with **Remark 2.3** (p. 1175), for
  contractions `φᵢ` with no condition on `φᵢ(0)`: `E sup_{t ∈ T} ∑ᵢ φᵢ(tᵢ) εᵢ ≤ b(T)`.
* `bernoulliB_restrictCoords_le`: display **(4)** (p. 1175), `b_J(T) ≤ b(T)` for `J ⊆ I`.
* `sum_sup'_sum_prod_le`: **Corollary 2.4** (p. 1175), in finite form and for general
  functions of the index (not only of the coordinate `tᵢ`), comparing averages over sign
  vectors.
* `lTwoNorm_mul_card_le`: the Khintchine-type bound `‖t‖₂ ≤ √3 E|∑ᵢ tᵢ εᵢ|`.
* `ofReal_lTwoDist_le_bernoulliB`, `lTwoDiam_le_four_mul_bernoulliB`: **Lemma 2.1** (p. 1175),
  `Δ₂(T) ≤ 4 b(T)`, through the sharper `‖t − s‖₂ ≤ 2√3 b(T)` for `s, t ∈ T`.
* `BernoulliMinorationBound L₄ L₅`: **Proposition 2.8** (p. 1176), which [BL14] cites from
  Talagrand without proof, as a `Prop` hypothesis.
* `exists_cover_bernoulliB_add_le`: **Corollary 2.9** (p. 1177), the greedy decomposition
  lemma, proved from `BernoulliMinorationBound`.

## Deviations from [BL14]

* The index set is finite (`Fin n`, or a finite type `ι` in the sum forms). The paper's
  statements are for a countable `I` and `T ⊆ ℓ²(I)`; passing from finite to countable `I`
  is formalized only for Theorem 1.1 (`EmpiricalProcess.BernoulliProcess.Countable`).
* Theorem 2.2 is proved in a more general form: the coefficients `x_t, y_t` are arbitrary
  functions of the index `t`, the domination is required only on `F`, and shifts `aₜ` are
  allowed. Remark 2.3 (dropping `φᵢ(0) = 0`) is automatic for finite `I`. The proof is the
  classical one (one coordinate at a time, pairing each sign vector with the one whose `j`-th
  sign is flipped); the paper cites the theorem from Talagrand.
* The paper derives (4) from Jensen's inequality; here it is the special case
  `φᵢ = 1_{i ∈ J} · id` of Theorem 2.2.
* The paper proves Lemma 2.1 from `(1/2) E|X_t − X_s| ≥ (1/4) ‖t − s‖₂`, i.e. Khintchine's
  inequality with constant `1/2`; here the constant `1/√3` is derived from the fourth moment by
  two applications of the Cauchy–Schwarz inequality, which gives `‖t − s‖₂ ≤ 2√3 b(T)` and
  hence the paper's `4 b(T)`.
* Proposition 2.8 is stated with nonempty sets `Hₗ` and `m ≥ 1`. The paper leaves both
  implicit; with the convention `b(∅) = 0` the inequality fails for empty `Hₗ` (and for `m = 0`
  the minimum over no sets is `+∞`).
* Inequalities with a subtraction are written additively in `ℝ≥0∞`: Proposition 2.8 as
  `min(a √log m, a²/b)/L₄ + minₗ b(Hₗ) ≤ b(⋃ Hₗ) + L₅ σ √log m` and the conclusion of
  Corollary 2.9 as `b(D) + σ √log m ≤ b(T)`. For finite `b(T)` these are the paper's forms; for
  `b(T) = ∞` the paper's conclusion is vacuous and so is this one.
* Corollary 2.9 is stated with `L₆ = max(2, 2 L₄ (L₅ + 2))`, as in its proof. The paper fixes no
  sign for `σ`; for `σ √log m ≤ 0` the conclusion is the monotonicity `b(D) ≤ b(T)` (and the
  sets `Cₖ` may be taken empty). The greedy choices are made by Hilbert's choice operator with
  slack `σ √log m`, as in the paper.
* Not formalized here: the concentration inequality (Theorem 2.5), Proposition 2.6, the
  Sudakov-type minoration (Theorem 2.7), Proposition 2.8 itself, and Proposition 2.10.
  `EmpiricalProcess.BernoulliProcess.Minoration` proves Propositions 2.6, 2.8 (hence
  `BernoulliMinorationBound`) and 2.10 from Theorems 2.5 and 2.7 taken as hypotheses; these
  are proved in `EmpiricalProcess.BernoulliProcess.SupConcentration` and
  `EmpiricalProcess.BernoulliProcess.SudakovMinoration`, the latter giving
  `BernoulliMinorationBound 20000 (2 √8)` (`bernoulliMinorationBound`).
-/

namespace EmpiricalProcess.BernoulliProcess

open MeasureTheory Finset
open scoped ENNReal

/-! ### The comparison theorem in finite form -/

section Comparison

variable {ι τ : Type*} [DecidableEq ι]

/-- The sign vector with its `j`-th sign flipped, as an involution of `{±1}^ι`. -/
def flipCoord (j : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (fun e i ↦ if i = j then !e i else e i) fun e ↦ by
    funext i
    by_cases h : i = j <;> simp [h]

theorem flipCoord_apply (j : ι) (e : ι → Bool) (i : ι) :
    flipCoord j e i = if i = j then !e i else e i := rfl

theorem boolSign_flipCoord_self (j : ι) (e : ι → Bool) :
    boolSign (flipCoord j e j) = -boolSign (e j) := by
  simp [flipCoord_apply, boolSign_not]

theorem flipCoord_of_ne {i j : ι} (h : i ≠ j) (e : ι → Bool) : flipCoord j e i = e i := by
  simp [flipCoord_apply, h]

variable [Fintype ι]

/-- The two-point inequality behind Theorem 2.2 of [BL14]: if
`|y_s − y_t| ≤ |x_s − x_t|` on `F`, then
`max (a + y) + max (a − y) ≤ max (a + x) + max (a − x)`. -/
theorem sup'_add_add_sup'_sub_le {F : Finset τ} (hF : F.Nonempty) (a x y : τ → ℝ)
    (h : ∀ s ∈ F, ∀ t ∈ F, |y s - y t| ≤ |x s - x t|) :
    F.sup' hF (fun t ↦ a t + y t) + F.sup' hF (fun t ↦ a t - y t) ≤
      F.sup' hF (fun t ↦ a t + x t) + F.sup' hF (fun t ↦ a t - x t) := by
  obtain ⟨s, hs, hs'⟩ := Finset.exists_mem_eq_sup' hF (fun t ↦ a t + y t)
  obtain ⟨t, ht, ht'⟩ := Finset.exists_mem_eq_sup' hF (fun t ↦ a t - y t)
  rw [hs', ht']
  have hyx := (le_abs_self _).trans (h s hs t ht)
  rcases le_total (x t) (x s) with hle | hle
  · have h1 := Finset.le_sup' (fun t ↦ a t + x t) hs
    have h2 := Finset.le_sup' (fun t ↦ a t - x t) ht
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at hyx
    linarith
  · have h1 := Finset.le_sup' (fun t ↦ a t + x t) ht
    have h2 := Finset.le_sup' (fun t ↦ a t - x t) hs
    rw [abs_of_nonpos (sub_nonpos.2 hle)] at hyx
    linarith

theorem sum_mul_boolSign_eq_erase (w : ι → ℝ) (e : ι → Bool) (j : ι) :
    ∑ i, w i * boolSign (e i) =
      (∑ i ∈ univ.erase j, w i * boolSign (e i)) + w j * boolSign (e j) := by
  rw [add_comm]
  exact (Finset.add_sum_erase _ _ (mem_univ j)).symm

theorem sum_mul_boolSign_flipCoord (w : ι → ℝ) (e : ι → Bool) (j : ι) :
    ∑ i, w i * boolSign (flipCoord j e i) =
      (∑ i ∈ univ.erase j, w i * boolSign (e i)) - w j * boolSign (e j) := by
  rw [sum_mul_boolSign_eq_erase w _ j, boolSign_flipCoord_self]
  have : ∑ i ∈ univ.erase j, w i * boolSign (flipCoord j e i) =
      ∑ i ∈ univ.erase j, w i * boolSign (e i) :=
    sum_congr rfl fun i hi ↦ by rw [flipCoord_of_ne (ne_of_mem_erase hi)]
  rw [this]
  ring

/-- One step of the comparison: replacing the coefficients of one coordinate. -/
private theorem sum_sup'_step {F : Finset τ} (hF : F.Nonempty) (a : τ → ℝ) (u v : τ → ι → ℝ)
    (j : ι) (hoff : ∀ t, ∀ i, i ≠ j → u t i = v t i)
    (hj : ∀ s ∈ F, ∀ t ∈ F, |u s j - u t j| ≤ |v s j - v t j|) :
    ∑ e : ι → Bool, F.sup' hF (fun t ↦ a t + ∑ i, u t i * boolSign (e i)) ≤
      ∑ e : ι → Bool, F.sup' hF (fun t ↦ a t + ∑ i, v t i * boolSign (e i)) := by
  set G : (τ → ι → ℝ) → (ι → Bool) → ℝ :=
    fun w e ↦ F.sup' hF (fun t ↦ a t + ∑ i, w t i * boolSign (e i)) with hG
  have hflip : ∀ w, ∑ e, G w (flipCoord j e) = ∑ e, G w e :=
    fun w ↦ Equiv.sum_comp (flipCoord j) (G w)
  have hpt : ∀ e, G u e + G u (flipCoord j e) ≤ G v e + G v (flipCoord j e) := by
    intro e
    set A : τ → ℝ := fun t ↦ a t + ∑ i ∈ univ.erase j, v t i * boolSign (e i) with hA
    have hoff' : ∀ t, ∑ i ∈ univ.erase j, u t i * boolSign (e i) =
        ∑ i ∈ univ.erase j, v t i * boolSign (e i) := fun t ↦
      sum_congr rfl fun i hi ↦ by rw [hoff t i (ne_of_mem_erase hi)]
    have e1 : (fun t ↦ a t + ∑ i, u t i * boolSign (e i)) =
        fun t ↦ A t + u t j * boolSign (e j) := funext fun t ↦ by
      rw [sum_mul_boolSign_eq_erase _ _ j, hoff' t, hA]; ring
    have e2 : (fun t ↦ a t + ∑ i, u t i * boolSign (flipCoord j e i)) =
        fun t ↦ A t - u t j * boolSign (e j) := funext fun t ↦ by
      rw [sum_mul_boolSign_flipCoord _ _ j, hoff' t, hA]; ring
    have e3 : (fun t ↦ a t + ∑ i, v t i * boolSign (e i)) =
        fun t ↦ A t + v t j * boolSign (e j) := funext fun t ↦ by
      rw [sum_mul_boolSign_eq_erase _ _ j, hA]; ring
    have e4 : (fun t ↦ a t + ∑ i, v t i * boolSign (flipCoord j e i)) =
        fun t ↦ A t - v t j * boolSign (e j) := funext fun t ↦ by
      rw [sum_mul_boolSign_flipCoord _ _ j, hA]; ring
    simp only [hG]
    rw [e1, e2, e3, e4]
    refine sup'_add_add_sup'_sub_le hF A (fun t ↦ v t j * boolSign (e j))
      (fun t ↦ u t j * boolSign (e j)) fun s hs t ht ↦ ?_
    rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_boolSign, mul_one, mul_one]
    exact hj s hs t ht
  have hsum := sum_le_sum fun e (_ : e ∈ (univ : Finset (ι → Bool))) ↦ hpt e
  rw [sum_add_distrib, sum_add_distrib, hflip, hflip] at hsum
  simp only [hG] at hsum ⊢
  linarith

/-- **Theorem 2.2** of [BL14] (p. 1175; Talagrand's comparison theorem), finite form: if
`|y_{s,i} − y_{t,i}| ≤ |x_{s,i} − x_{t,i}|` for all `s, t ∈ F` and all `i`, then
`E max_{t ∈ F} (aₜ + ∑ᵢ y_{t,i} εᵢ) ≤ E max_{t ∈ F} (aₜ + ∑ᵢ x_{t,i} εᵢ)` (sums over all sign
vectors). The paper's contractions `φᵢ` are the case `x_t = t`, `y_{t,i} = φᵢ(tᵢ)`, `a = 0`; the
shifts `aₜ`, a finite index type `ι` and a domination given only on `F` are generalizations. -/
theorem sum_sup'_le_of_abs_sub_le {F : Finset τ} (hF : F.Nonempty) (a : τ → ℝ)
    (x y : τ → ι → ℝ) (h : ∀ i, ∀ s ∈ F, ∀ t ∈ F, |y s i - y t i| ≤ |x s i - x t i|) :
    ∑ e : ι → Bool, F.sup' hF (fun t ↦ a t + ∑ i, y t i * boolSign (e i)) ≤
      ∑ e : ι → Bool, F.sup' hF (fun t ↦ a t + ∑ i, x t i * boolSign (e i)) := by
  let z : Finset ι → τ → ι → ℝ := fun S t i ↦ if i ∈ S then y t i else x t i
  have key : ∀ S : Finset ι,
      ∑ e : ι → Bool, F.sup' hF (fun t ↦ a t + ∑ i, z S t i * boolSign (e i)) ≤
        ∑ e : ι → Bool, F.sup' hF (fun t ↦ a t + ∑ i, x t i * boolSign (e i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [z]
    | insert j S hj ih =>
      refine le_trans (sum_sup'_step hF a _ _ j ?_ ?_) ih
      · intro t i hi
        simp [z, Finset.mem_insert, hi]
      · intro s hs t ht
        simpa [z, hj] using h j s hs t ht
  have hz : z univ = y := by funext t i; simp [z]
  simpa [hz] using key univ

end Comparison

/-! ### Consequences for `b(T)` -/

variable {n : ℕ}

theorem finSupMean_rad_eq {F : Finset (Fin n → ℝ)} (hF : F.Nonempty) :
    finSupMean (rademacherMeasure n) bernoulliProc F =
      ((2 : ℝ) ^ n)⁻¹ * ∑ e, F.sup' hF (fun t ↦ bernoulliProc t e) := by
  simp only [finSupMean, hF, ↓reduceDIte]
  exact integral_rad _

/-- A lower bound for `b(T)` from a pointwise bound by a finite maximum:
if `g(e) ≤ max_{t ∈ F} X_t(e)` for all signs `e`, with `F ⊆ T` finite and nonempty, then
`E g ≤ b(T)`. -/
theorem ofReal_avg_le_bernoulliB {T : Set (Fin n → ℝ)} {F : Finset (Fin n → ℝ)}
    (hF : F.Nonempty) (hFT : (F : Set (Fin n → ℝ)) ⊆ T) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ e, g e ≤ F.sup' hF (fun t ↦ bernoulliProc t e)) :
    ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ * ∑ e, g e) ≤ bernoulliB T := by
  refine le_trans ?_ (le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ)) (_ : (G : Set _) ⊆ T) ↦
    ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc G)) F hFT le_rfl)
  rw [finSupMean_rad_eq hF]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ hg e) (by positivity))

/-- Comparison for `b`: if `ψ` maps `S` into `T` and expands every coordinate,
`|sᵢ − s'ᵢ| ≤ |ψ(s)ᵢ − ψ(s')ᵢ|` for `s, s' ∈ S`, then `b(S) ≤ b(T)` (a consequence of
Theorem 2.2 of [BL14], p. 1175). -/
theorem bernoulliB_le_of_dominated {S T : Set (Fin n → ℝ)} (ψ : (Fin n → ℝ) → Fin n → ℝ)
    (hψ : Set.MapsTo ψ S T) (h : ∀ s ∈ S, ∀ s' ∈ S, ∀ i, |s i - s' i| ≤ |ψ s i - ψ s' i|) :
    bernoulliB S ≤ bernoulliB T := by
  classical
  refine iSup₂_le fun F hF ↦ ?_
  by_cases hne : F.Nonempty
  swap
  · simp [finSupMean, hne]
  have himg : ((F.image ψ : Finset _) : Set (Fin n → ℝ)) ⊆ T := by
    intro x hx
    rw [coe_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact hψ (hF hs)
  refine le_trans ?_ (le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ)) (_ : (G : Set _) ⊆ T) ↦
    ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc G)) _ himg le_rfl)
  rw [finSupMean_rad_eq hne, finSupMean_rad_eq (hne.image ψ)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hcmp := sum_sup'_le_of_abs_sub_le hne (fun _ ↦ 0) (fun s ↦ ψ s) (fun s ↦ s)
    fun i s hs s' hs' ↦ h s (hF hs) s' (hF hs') i
  simp only [zero_add] at hcmp
  refine hcmp.trans_eq (sum_congr rfl fun e _ ↦ ?_)
  rw [Finset.sup'_image]
  rfl

/-- **Theorem 2.2** of [BL14] (p. 1175), with **Remark 2.3**: for contractions
`φᵢ : ℝ → ℝ` (`|φᵢ(x) − φᵢ(y)| ≤ |x − y|`),
`E sup_{t ∈ T} ∑ᵢ φᵢ(tᵢ) εᵢ ≤ E sup_{t ∈ T} ∑ᵢ tᵢ εᵢ`. The paper assumes `φᵢ(0) = 0` and
removes it in Remark 2.3 under `(φᵢ(0)) ∈ ℓ²(I)`, which is automatic for the finite index set
`Fin n` used here. -/
theorem bernoulliB_image_contraction_le (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i x y, |φ i x - φ i y| ≤ |x - y|) (T : Set (Fin n → ℝ)) :
    bernoulliB ((fun t i ↦ φ i (t i)) '' T) ≤ bernoulliB T := by
  classical
  set Φ : (Fin n → ℝ) → Fin n → ℝ := fun t i ↦ φ i (t i) with hΦ
  refine bernoulliB_le_of_dominated (Function.invFunOn Φ T) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact Function.invFunOn_mem ⟨t, ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ i
    have e1 := Function.invFunOn_eq (f := Φ) ⟨t, ht, rfl⟩
    have e2 := Function.invFunOn_eq (f := Φ) ⟨t', ht', rfl⟩
    calc |Φ t i - Φ t' i| =
        |Φ (Function.invFunOn Φ T (Φ t)) i - Φ (Function.invFunOn Φ T (Φ t')) i| := by
          rw [e1, e2]
      _ ≤ _ := hφ i _ _

/-- The vector `t_J`: the coordinates outside `J` set to `0`. The quantity
`b_J(T) = E sup_{t ∈ T} ∑_{i ∈ J} tᵢ εᵢ` of [BL14] (p. 1177) is `b(restrictCoords J '' T)`. -/
def restrictCoords (J : Finset (Fin n)) (t : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ J then t i else 0

/-- Display **(4)** of [BL14] (p. 1175): `b_J(T) ≤ b(T)` for `J ⊆ I`. The paper uses Jensen's
inequality; here it is the case `φᵢ = 1_{i ∈ J} · id` of Theorem 2.2. -/
theorem bernoulliB_restrictCoords_le (J : Finset (Fin n)) (T : Set (Fin n → ℝ)) :
    bernoulliB (restrictCoords J '' T) ≤ bernoulliB T :=
  bernoulliB_image_contraction_le (fun i x ↦ if i ∈ J then x else 0)
    (fun i x y ↦ by split_ifs <;> simp) T

/-! ### Corollary 2.4 -/

section Corollary

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Multiplying the signs `e_{(i,j)}` by `d_i`, an involution of `{±1}^{ι × κ}`. -/
def prodSignFlip (d : ι → Bool) : Equiv.Perm (ι × κ → Bool) :=
  Function.Involutive.toPerm (fun e p ↦ e p == d p.1) fun e ↦ by
    funext p
    show ((e p == d p.1) == d p.1) = e p
    cases e p <;> cases d p.1 <;> rfl

/-- **Corollary 2.4** of [BL14] (p. 1175), finite form: if
`∑_{j} |f_{i,j}(s) − f_{i,j}(t)| ≤ |gᵢ(s) − gᵢ(t)|` for all `s, t ∈ F` and all `i`, then
`E max_{t ∈ F} ∑_{i,j} f_{i,j}(t) ε_{i,j} ≤ E max_{t ∈ F} ∑ᵢ gᵢ(t) εᵢ`, written with sums over
all sign vectors (the factors are the numbers of sign vectors, so this compares averages).
The paper's `f_{i,j}(tᵢ)`, `gᵢ(tᵢ)` are functions of the coordinate `tᵢ` only, its index sets
`I, J` are countable and it assumes square summability; here the index sets are finite and the
functions may depend on the whole index `t`. -/
theorem sum_sup'_sum_prod_le {F : Finset τ} (hF : F.Nonempty) (f : ι → κ → τ → ℝ)
    (g : ι → τ → ℝ) (h : ∀ i, ∀ s ∈ F, ∀ t ∈ F, ∑ j, |f i j s - f i j t| ≤ |g i s - g i t|) :
    (Fintype.card (ι → Bool) : ℝ) *
        ∑ e : ι × κ → Bool, F.sup' hF (fun t ↦ ∑ p, f p.1 p.2 t * boolSign (e p)) ≤
      (Fintype.card (ι × κ → Bool) : ℝ) *
        ∑ d : ι → Bool, F.sup' hF (fun t ↦ ∑ i, g i t * boolSign (d i)) := by
  set S1 := ∑ e : ι × κ → Bool, F.sup' hF (fun t ↦ ∑ p, f p.1 p.2 t * boolSign (e p)) with hS1
  have hre : ∀ d : ι → Bool, S1 = ∑ e : ι × κ → Bool, F.sup' hF
      (fun t ↦ ∑ i, (∑ j, f i j t * boolSign (e (i, j))) * boolSign (d i)) := by
    intro d
    rw [hS1, ← Equiv.sum_comp (prodSignFlip d)]
    refine sum_congr rfl fun e _ ↦ ?_
    congr 1
    funext t
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    show f i j t * boolSign (e (i, j) == d i) = _
    rw [boolSign_beq]
    ring
  calc (Fintype.card (ι → Bool) : ℝ) * S1 = ∑ _d : ι → Bool, S1 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ d : ι → Bool, ∑ e : ι × κ → Bool, F.sup' hF
          (fun t ↦ ∑ i, (∑ j, f i j t * boolSign (e (i, j))) * boolSign (d i)) :=
        sum_congr rfl fun d _ ↦ hre d
    _ = ∑ e : ι × κ → Bool, ∑ d : ι → Bool, F.sup' hF
          (fun t ↦ ∑ i, (∑ j, f i j t * boolSign (e (i, j))) * boolSign (d i)) := sum_comm
    _ ≤ ∑ _e : ι × κ → Bool, ∑ d : ι → Bool, F.sup' hF
          (fun t ↦ ∑ i, g i t * boolSign (d i)) := by
        refine sum_le_sum fun e _ ↦ ?_
        have hc := sum_sup'_le_of_abs_sub_le hF (fun _ ↦ 0) (fun t i ↦ g i t)
          (fun t i ↦ ∑ j, f i j t * boolSign (e (i, j))) fun i s hs t ht ↦ by
            rw [← sum_sub_distrib]
            refine (abs_sum_le_sum_abs _ _).trans
              ((sum_le_sum fun j _ ↦ ?_).trans (h i s hs t ht))
            rw [← sub_mul, abs_mul, abs_boolSign, mul_one]
        simpa only [zero_add] using hc
    _ = (Fintype.card (ι × κ → Bool) : ℝ) *
          ∑ d : ι → Bool, F.sup' hF (fun t ↦ ∑ i, g i t * boolSign (d i)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

end Corollary

/-! ### Lemma 2.1: the diameter bound -/

/-- `E εₐ ε_b = 1{a = b}`, written as a sum over all sign vectors. -/
theorem sum_boolSign_mul_boolSign (a b : Fin n) :
    ∑ e : Fin n → Bool, boolSign (e a) * boolSign (e b) =
      if a = b then (Fintype.card (Fin n → Bool) : ℝ) else 0 := by
  split_ifs with hab
  · subst hab
    have : ∀ e : Fin n → Bool, boolSign (e a) * boolSign (e a) = 1 := fun e ↦ by
      cases e a <;> simp [boolSign]
    simp only [this, sum_const, card_univ, nsmul_eq_mul, mul_one]
  · have h := Equiv.sum_comp (flipAt a) (fun e ↦ boolSign (e a) * boolSign (e b))
    simp only [boolSign_flipAt_self, flipAt_of_ne (Ne.symm hab), neg_mul,
      Finset.sum_neg_distrib] at h
    linarith

/-- `E X_t² = ‖t‖₂²`, as a sum over all sign vectors. -/
theorem sum_bernoulliProc_sq (t : Fin n → ℝ) :
    ∑ e, bernoulliProc t e ^ 2 = Fintype.card (Fin n → Bool) * ∑ i, t i ^ 2 := by
  have hexp : ∀ e, bernoulliProc t e ^ 2 =
      ∑ a, ∑ b, t a * t b * (boolSign (e a) * boolSign (e b)) := fun e ↦ by
    rw [bernoulliProc, sq, Finset.sum_mul_sum]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  simp_rw [hexp]
  rw [sum_comm]
  have hin : ∀ a : Fin n, ∑ e : Fin n → Bool, ∑ b, t a * t b * (boolSign (e a) * boolSign (e b)) =
      Fintype.card (Fin n → Bool) * t a ^ 2 := by
    intro a
    rw [sum_comm]
    simp_rw [← mul_sum, sum_boolSign_mul_boolSign, mul_ite, mul_zero, sum_ite_eq, mem_univ,
      ite_true]
    ring
  rw [sum_congr rfl fun a _ ↦ hin a, ← mul_sum]

/-- `E X_t⁴ ≤ 3 ‖t‖₂⁴` (Khintchine's inequality with `p = 4`), as a sum over all sign vectors. -/
theorem sum_bernoulliProc_pow_four_le (t : Fin n → ℝ) :
    ∑ e, bernoulliProc t e ^ 4 ≤ Fintype.card (Fin n → Bool) * (3 * (∑ i, t i ^ 2) ^ 2) := by
  have h := sum_rademacher_pow_four_le (fun i ↦ |t i|) (fun i ↦ abs_nonneg _)
  simp only [sq_abs] at h
  refine le_of_eq_of_le ?_ h
  calc ∑ e, bernoulliProc t e ^ 4 = ∑ e, (fun e : Fin n → Bool ↦
        (∑ j, |t j| * boolSign (e j)) ^ 4) (xorEquiv (fun i ↦ decide (t i < 0)) e) := by
        refine sum_congr rfl fun e _ ↦ ?_
        simp only [bernoulliProc]
        congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        show t i * boolSign (e i) = |t i| * boolSign (xor (e i) (decide (t i < 0)))
        rw [mul_comm (|t i|), boolSign_xor_mul_abs, mul_comm]
    _ = _ := Equiv.sum_comp (xorEquiv fun i ↦ decide (t i < 0))
          (fun e : Fin n → Bool ↦ (∑ j, |t j| * boolSign (e j)) ^ 4)

/-- The Khintchine-type lower bound `‖t‖₂ ≤ √3 E|∑ᵢ tᵢ εᵢ|`, as a sum over all sign vectors;
from `E X² ≤ (E|X|)^{2/3} (E X⁴)^{1/3}` (two applications of the Cauchy–Schwarz inequality) and
`E X⁴ ≤ 3 (E X²)²`. -/
theorem lTwoNorm_mul_card_le (t : Fin n → ℝ) :
    √(∑ i, t i ^ 2) * Fintype.card (Fin n → Bool) ≤ √3 * ∑ e, |bernoulliProc t e| := by
  set N : ℝ := (Fintype.card (Fin n → Bool) : ℝ) with hNdef
  set q := ∑ i, t i ^ 2 with hqdef
  set X := fun e ↦ bernoulliProc t e with hX
  set M1 := ∑ e, |X e| with hM1def
  set M2 := ∑ e, X e ^ 2 with hM2def
  set M3 := ∑ e, |X e| ^ 3 with hM3def
  set M4 := ∑ e, X e ^ 4 with hM4def
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hq : 0 ≤ q := sum_nonneg fun i _ ↦ sq_nonneg _
  have hM1 : 0 ≤ M1 := sum_nonneg fun e _ ↦ abs_nonneg _
  have hM2 : M2 = N * q := sum_bernoulliProc_sq t
  have hM4 : M4 ≤ N * (3 * q ^ 2) := sum_bernoulliProc_pow_four_le t
  have c1 : M2 ^ 2 ≤ M1 * M3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun e ↦ √|X e|) (fun e ↦ √|X e| * |X e|)
    have h1 : ∀ e, √|X e| * (√|X e| * |X e|) = X e ^ 2 := fun e ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have h2 : ∀ e, √|X e| ^ 2 = |X e| := fun e ↦ Real.sq_sqrt (abs_nonneg _)
    have h3 : ∀ e, (√|X e| * |X e|) ^ 2 = |X e| ^ 3 := fun e ↦ by rw [mul_pow, h2]; ring
    simp only [h1, h2, h3] at hcs
    exact hcs
  have c2 : M3 ^ 2 ≤ M2 * M4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun e ↦ |X e|) (fun e ↦ X e ^ 2)
    have h1 : ∀ e, |X e| * X e ^ 2 = |X e| ^ 3 := fun e ↦ by rw [← sq_abs (X e)]; ring
    have h2 : ∀ e, |X e| ^ 2 = X e ^ 2 := fun e ↦ sq_abs _
    have h3 : ∀ e, (X e ^ 2) ^ 2 = X e ^ 4 := fun e ↦ by ring
    simp only [h1, h2, h3] at hcs
    exact hcs
  rcases hq.eq_or_lt with hq0 | hqpos
  · rw [← hq0, Real.sqrt_zero, zero_mul]
    exact mul_nonneg (Real.sqrt_nonneg _) hM1
  have hM3 : 0 ≤ M3 := sum_nonneg fun e _ ↦ pow_nonneg (abs_nonneg _) _
  have e1 : (M2 ^ 2) ^ 2 ≤ (M1 * M3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) c1 2
  have e2 : (M1 * M3) ^ 2 ≤ M1 ^ 2 * (N * q * (N * (3 * q ^ 2))) := by
    rw [mul_pow]
    gcongr
    refine c2.trans ?_
    rw [hM2]
    gcongr
  have key : N ^ 2 * q * (N ^ 2 * q ^ 3) ≤ 3 * M1 ^ 2 * (N ^ 2 * q ^ 3) := by
    calc N ^ 2 * q * (N ^ 2 * q ^ 3) = (M2 ^ 2) ^ 2 := by rw [hM2]; ring
      _ ≤ M1 ^ 2 * (N * q * (N * (3 * q ^ 2))) := e1.trans e2
      _ = 3 * M1 ^ 2 * (N ^ 2 * q ^ 3) := by ring
  have key' : q * N ^ 2 ≤ 3 * M1 ^ 2 := by
    have := le_of_mul_le_mul_right key (by positivity)
    linarith
  calc √q * N = √(q * N ^ 2) := by rw [Real.sqrt_mul hq, Real.sqrt_sq hN.le]
    _ ≤ √(3 * M1 ^ 2) := Real.sqrt_le_sqrt key'
    _ = √3 * M1 := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM1]

/-- The `ℓ²` distance `‖s − t‖₂ = (∑ᵢ (sᵢ − tᵢ)²)^{1/2}`. -/
noncomputable def lTwoDist (s t : Fin n → ℝ) : ℝ := √(∑ i, (s i - t i) ^ 2)

/-- The `ℓ²` diameter `Δ₂(T) = sup_{s, t ∈ T} ‖s − t‖₂` in `ℝ≥0∞` (`0` for empty `T`). -/
noncomputable def lTwoDiam (T : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨆ s ∈ T, ⨆ t ∈ T, ENNReal.ofReal (lTwoDist s t)

theorem sum_bernoulliProc_eq_zero (t : Fin n → ℝ) : ∑ e, bernoulliProc t e = 0 := by
  have h := integral_bernoulliProc t
  rw [integral_rad] at h
  rcases mul_eq_zero.1 h with h0 | h0
  · exact absurd h0 (by positivity)
  · exact h0

theorem bernoulliProc_sub (s t : Fin n → ℝ) (e : Fin n → Bool) :
    bernoulliProc (s - t) e = bernoulliProc s e - bernoulliProc t e := by
  simp [bernoulliProc, sub_mul, sum_sub_distrib]

/-- **Lemma 2.1** of [BL14] (p. 1175), pointwise and sharper: `‖s − t‖₂ ≤ 2√3 b(T)` for
`s, t ∈ T`. The paper's proof uses `E max(X_s, X_t) = E|X_s − X_t| / 2` and Khintchine's
inequality with constant `1/2`; here the constant `1/√3` comes from `lTwoNorm_mul_card_le`. -/
theorem ofReal_lTwoDist_le_bernoulliB {T : Set (Fin n → ℝ)} {s t : Fin n → ℝ} (hs : s ∈ T)
    (ht : t ∈ T) : ENNReal.ofReal (lTwoDist s t) ≤ ENNReal.ofReal (2 * √3) * bernoulliB T := by
  classical
  have hpair : ({s, t} : Finset (Fin n → ℝ)).Nonempty := insert_nonempty _ _
  have hsub : (({s, t} : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ⊆ T := by
    intro x hx
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hs
    · exact ht
  have hb := ofReal_avg_le_bernoulliB hpair hsub
    (fun e ↦ max (bernoulliProc s e) (bernoulliProc t e)) fun e ↦
      max_le (le_sup' (fun u ↦ bernoulliProc u e) (mem_insert_self _ _))
        (le_sup' (fun u ↦ bernoulliProc u e) (mem_insert_of_mem (mem_singleton_self _)))
  have hmax : ∀ e, max (bernoulliProc s e) (bernoulliProc t e) =
      (bernoulliProc s e + bernoulliProc t e + |bernoulliProc (s - t) e|) / 2 := by
    intro e
    rw [bernoulliProc_sub]
    rcases le_total (bernoulliProc s e) (bernoulliProc t e) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  have hsum : ∑ e, max (bernoulliProc s e) (bernoulliProc t e) =
      (∑ e, |bernoulliProc (s - t) e|) / 2 := by
    simp_rw [hmax]
    rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_bernoulliProc_eq_zero,
      sum_bernoulliProc_eq_zero, zero_add, zero_add]
  have hN : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  have hK := lTwoNorm_mul_card_le (s - t)
  simp only [Pi.sub_apply, hN] at hK
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hd : lTwoDist s t ≤
      2 * √3 * (((2 : ℝ) ^ n)⁻¹ * ∑ e, max (bernoulliProc s e) (bernoulliProc t e)) := by
    rw [hsum, lTwoDist]
    have hK' := (le_div_iff₀ h2n).2 hK
    refine hK'.trans_eq ?_
    field_simp
  calc ENNReal.ofReal (lTwoDist s t)
      ≤ ENNReal.ofReal (2 * √3 * (((2 : ℝ) ^ n)⁻¹ *
          ∑ e, max (bernoulliProc s e) (bernoulliProc t e))) := ENNReal.ofReal_le_ofReal hd
    _ = ENNReal.ofReal (2 * √3) * ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ *
          ∑ e, max (bernoulliProc s e) (bernoulliProc t e)) := ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := by gcongr

/-- **Lemma 2.1** of [BL14] (p. 1175): `Δ₂(T) ≤ 4 b(T)`. -/
theorem lTwoDiam_le_four_mul_bernoulliB (T : Set (Fin n → ℝ)) :
    lTwoDiam T ≤ 4 * bernoulliB T := by
  have h4 : ENNReal.ofReal (2 * √3) ≤ 4 := by
    have : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    calc ENNReal.ofReal (2 * √3) ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 4 := by norm_num
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_
  exact (ofReal_lTwoDist_le_bernoulliB hs ht).trans (by gcongr)


/-! ### `ℓ²` balls -/

/-- The closed `ℓ²` ball `B(t, r) = {s : ‖s − t‖₂ ≤ r}` ([BL14], pp. 1176–1177). -/
def lTwoBall (t : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) := {s | lTwoDist s t ≤ r}

theorem lTwoDist_eq_dist (s t : Fin n → ℝ) :
    lTwoDist s t = dist (WithLp.toLp 2 s) (WithLp.toLp 2 t) := by
  rw [EuclideanSpace.dist_eq]
  simp [lTwoDist, Real.dist_eq, sq_abs]

theorem lTwoDist_comm (s t : Fin n → ℝ) : lTwoDist s t = lTwoDist t s := by
  rw [lTwoDist_eq_dist, lTwoDist_eq_dist, dist_comm]

theorem lTwoDist_self (t : Fin n → ℝ) : lTwoDist t t = 0 := by
  rw [lTwoDist_eq_dist, dist_self]

theorem lTwoDist_triangle (s t u : Fin n → ℝ) : lTwoDist s u ≤ lTwoDist s t + lTwoDist t u := by
  rw [lTwoDist_eq_dist, lTwoDist_eq_dist, lTwoDist_eq_dist]
  exact dist_triangle _ _ _

theorem lTwoDiam_le_of_subset_lTwoBall {C : Set (Fin n → ℝ)} {t : Fin n → ℝ} {r : ℝ}
    (h : C ⊆ lTwoBall t r) : lTwoDiam C ≤ ENNReal.ofReal (2 * r) := by
  refine iSup₂_le fun s hs ↦ iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
  have h1 : lTwoDist s t ≤ r := h hs
  have h2 : lTwoDist u t ≤ r := h hu
  rw [lTwoDist_comm u t] at h2
  linarith [lTwoDist_triangle s t u]

theorem subset_lTwoBall_of_lTwoDiam_le {D : Set (Fin n → ℝ)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hD : lTwoDiam D ≤ ENNReal.ofReal σ) {t : Fin n → ℝ} (ht : t ∈ D) : D ⊆ lTwoBall t σ := by
  intro s hs
  have : ENNReal.ofReal (lTwoDist s t) ≤ ENNReal.ofReal σ :=
    le_trans (le_iSup₂_of_le (f := fun s (_ : s ∈ D) ↦ ⨆ u ∈ D, ENNReal.ofReal (lTwoDist s u))
      s hs (le_iSup₂_of_le (f := fun u (_ : u ∈ D) ↦ ENNReal.ofReal (lTwoDist s u)) t ht le_rfl))
      hD
  exact (ENNReal.ofReal_le_ofReal_iff hσ).1 this

/-- `E sup_{t ∈ T} X_t` (finite-subset convention) is monotone in `T`. -/
theorem expSup_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (Fin n → ℝ) → Ω → ℝ) {S T : Set (Fin n → ℝ)} (h : S ⊆ T) :
    expSup μ X S ≤ expSup μ X T :=
  iSup₂_le fun F hF ↦ le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ))
    (_ : (G : Set (Fin n → ℝ)) ⊆ T) ↦ ENNReal.ofReal (finSupMean μ X G)) F (hF.trans h) le_rfl

theorem bernoulliB_mono {S T : Set (Fin n → ℝ)} (h : S ⊆ T) : bernoulliB S ≤ bernoulliB T :=
  expSup_mono _ _ h

/-! ### Proposition 2.8 as a hypothesis -/

/-- **Proposition 2.8** of [BL14] (p. 1176; Talagrand, cited there as Proposition 4.2.2 of
M. Talagrand (2005), *The Generic Chaining*, Springer), for the index sets `Fin n` with
constants `L₄, L₅` independent of `n`: if `t₁, …, t_m ∈ ℝⁿ` (`m ≥ 1`) and `a, b > 0` satisfy
display (5), `‖tₗ − tₗ'‖₂ ≥ a` for `l ≠ l'` and `‖tₗ‖_∞ ≤ b`, then for every `σ > 0` and all
nonempty `Hₗ ⊆ B(tₗ, σ)`,
`b(⋃ₗ Hₗ) ≥ min(a √log m, a²/b) / L₄ − L₅ σ √log m + minₗ b(Hₗ)`, written additively.
Recorded as a hypothesis; not proved in this file.
`EmpiricalProcess.BernoulliProcess.bernoulliMinorationBound_of_concentration_of_sudakov` (in
`EmpiricalProcess.BernoulliProcess.Minoration`) derives it, with `L₄ = L₃` and
`L₅ = 2 √L₁`, from Theorems 2.5 and 2.7 taken as hypotheses, and
`EmpiricalProcess.BernoulliProcess.bernoulliMinorationBound_of_sudakov` (in
`EmpiricalProcess.BernoulliProcess.SupConcentration`) from Theorem 2.7 alone, with
`L₅ = 2 √8`. It holds with `L₄ = 20000`, `L₅ = 2 √8`
(`EmpiricalProcess.BernoulliProcess.bernoulliMinorationBound` in
`EmpiricalProcess.BernoulliProcess.SudakovMinoration`). -/
def BernoulliMinorationBound (L₄ L₅ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < m → ∀ (t : Fin m → Fin n → ℝ) (a b σ : ℝ), 0 < a → 0 < b → 0 < σ →
    (∀ l l', l ≠ l' → a ≤ lTwoDist (t l) (t l')) → (∀ l i, |t l i| ≤ b) →
    ∀ H : Fin m → Set (Fin n → ℝ), (∀ l, (H l).Nonempty) → (∀ l, H l ⊆ lTwoBall (t l) σ) →
      ENNReal.ofReal (min (a * √(Real.log m)) (a ^ 2 / b) / L₄) + ⨅ l, bernoulliB (H l) ≤
        bernoulliB (⋃ l, H l) + ENNReal.ofReal (L₅ * σ * √(Real.log m))

/-! ### The greedy construction -/

/-- A point of `S` whose value `f` is within `ε` of the supremum of `f` over `S`. -/
theorem exists_mem_iSup_le_add {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ≥0∞)
    (hfin : ⨆ t ∈ S, f t ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t ∈ S, ⨆ s ∈ S, f s ≤ f t + ε := by
  by_cases hM : ⨆ t ∈ S, f t = 0
  · obtain ⟨t, ht⟩ := hS
    exact ⟨t, ht, by rw [hM]; exact zero_le⟩
  have hlt : (⨆ t ∈ S, f t) - ε < ⨆ t ∈ S, f t := ENNReal.sub_lt_self hfin hM hε
  obtain ⟨t, ht, hlt'⟩ := lt_biSup_iff.1 hlt
  exact ⟨t, ht, tsub_le_iff_right.1 hlt'.le⟩

/-- The points of `T` outside the closed balls `B(x, a)`, `x ∈ L`. -/
def remSet (T : Set (Fin n → ℝ)) (a : ℝ) (L : List (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {s | s ∈ T ∧ ∀ x ∈ L, a < lTwoDist s x}

/-- The greedy choice: a point `t` of the remaining set `R` with
`b(R ∩ B(t, σ)) ≥ sup_{s ∈ R} b(R ∩ B(s, σ)) − ε` ([BL14], proof of Corollary 2.9). -/
noncomputable def greedyPick (T : Set (Fin n → ℝ)) (a σ : ℝ) (ε : ℝ≥0∞)
    (L : List (Fin n → ℝ)) : Fin n → ℝ :=
  Classical.epsilon fun t ↦ t ∈ remSet T a L ∧
    ⨆ s ∈ remSet T a L, bernoulliB (remSet T a L ∩ lTwoBall s σ) ≤
      bernoulliB (remSet T a L ∩ lTwoBall t σ) + ε

/-- The list `[t₀, …, t_{k−1}]` of the first `k` greedy centers. -/
noncomputable def greedyList (T : Set (Fin n → ℝ)) (a σ : ℝ) (ε : ℝ≥0∞) :
    ℕ → List (Fin n → ℝ)
  | 0 => []
  | k + 1 => greedyList T a σ ε k ++ [greedyPick T a σ ε (greedyList T a σ ε k)]

section Greedy

variable (T : Set (Fin n → ℝ)) (a σ : ℝ) (ε : ℝ≥0∞)

theorem mem_greedyList {k : ℕ} {x : Fin n → ℝ} :
    x ∈ greedyList T a σ ε k ↔ ∃ l < k, x = greedyPick T a σ ε (greedyList T a σ ε l) := by
  induction k with
  | zero => simp [greedyList]
  | succ k ih =>
    simp only [greedyList, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨l, hl, rfl⟩ | rfl)
      · exact ⟨l, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · exact Or.inl ⟨l, hl, rfl⟩
      · exact Or.inr rfl

theorem mem_remSet_greedyList {k : ℕ} {s : Fin n → ℝ} :
    s ∈ remSet T a (greedyList T a σ ε k) ↔
      s ∈ T ∧ ∀ l < k, a < lTwoDist s (greedyPick T a σ ε (greedyList T a σ ε l)) := by
  simp only [remSet, Set.mem_ofPred_eq, mem_greedyList]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun l hl ↦ h _ ⟨l, hl, rfl⟩⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun x ⟨l, hl, hx⟩ ↦ hx ▸ h l hl⟩

theorem remSet_greedyList_anti {k l : ℕ} (hlk : l ≤ k) :
    remSet T a (greedyList T a σ ε k) ⊆ remSet T a (greedyList T a σ ε l) := by
  intro s hs
  rw [mem_remSet_greedyList] at hs ⊢
  exact ⟨hs.1, fun j hj ↦ hs.2 j (by omega)⟩

theorem remSet_subset (L : List (Fin n → ℝ)) : remSet T a L ⊆ T := fun _ hs ↦ hs.1

/-- The greedy choice has the required property whenever the remaining set is nonempty and
`b(T) < ∞`, `ε ≠ 0`. -/
theorem greedyPick_spec (hT : bernoulliB T ≠ ⊤) (hε : ε ≠ 0) (L : List (Fin n → ℝ))
    (hR : (remSet T a L).Nonempty) :
    greedyPick T a σ ε L ∈ remSet T a L ∧
      ⨆ s ∈ remSet T a L, bernoulliB (remSet T a L ∩ lTwoBall s σ) ≤
        bernoulliB (remSet T a L ∩ lTwoBall (greedyPick T a σ ε L) σ) + ε := by
  refine Classical.epsilon_spec (p := fun t ↦ t ∈ remSet T a L ∧
    ⨆ s ∈ remSet T a L, bernoulliB (remSet T a L ∩ lTwoBall s σ) ≤
      bernoulliB (remSet T a L ∩ lTwoBall t σ) + ε) ?_
  refine exists_mem_iSup_le_add hR _ ?_ hε
  refine ne_top_of_le_ne_top hT (iSup₂_le fun s _ ↦ bernoulliB_mono ?_)
  exact Set.inter_subset_left.trans (remSet_subset T a L)

end Greedy

/-! ### Corollary 2.9 -/

/-- **Corollary 2.9** of [BL14] (p. 1177), from Proposition 2.8 (`BernoulliMinorationBound`):
if `‖t‖_∞ ≤ b` for all `t ∈ T` and `b √log m ≤ σ` (`m ≥ 1`), there are sets
`C₁, …, C_{m−1} ⊆ T` with `Δ₂(Cₖ) ≤ L₆ σ`, `L₆ = max(2, 2 L₄ (L₅ + 2))`, such that every
nonempty `D ⊆ T \ ⋃ₖ Cₖ` with `Δ₂(D) ≤ σ` has `b(D) + σ √log m ≤ b(T)`, i.e.
`b(D) ≤ b(T) − σ √log m`. The proof is the paper's greedy construction. Non-vacuity: the
hypothesis `BernoulliMinorationBound 20000 (2 √8)` holds (`bernoulliMinorationBound` in
`EmpiricalProcess.BernoulliProcess.SudakovMinoration`); the remaining hypotheses hold, e.g., for any
`T` with `‖t‖_∞ ≤ b`, `m ≥ 2` and `σ = b √log m > 0`. -/
theorem exists_cover_bernoulliB_add_le {L₄ L₅ : ℝ} (hP : BernoulliMinorationBound L₄ L₅)
    (hL₄ : 0 < L₄) (hL₅ : 0 ≤ L₅) {T : Set (Fin n → ℝ)} {m : ℕ} (hm : 0 < m) {b σ : ℝ}
    (hb : ∀ t ∈ T, ∀ i, |t i| ≤ b) (hbσ : b * √(Real.log m) ≤ σ) :
    ∃ C : Fin (m - 1) → Set (Fin n → ℝ), (∀ k, C k ⊆ T) ∧
      (∀ k, lTwoDiam (C k) ≤ ENNReal.ofReal (max 2 (2 * L₄ * (L₅ + 2)) * σ)) ∧
      ∀ D ⊆ T \ ⋃ k, C k, D.Nonempty → lTwoDiam D ≤ ENNReal.ofReal σ →
        bernoulliB D + ENNReal.ofReal (σ * √(Real.log m)) ≤ bernoulliB T := by
  classical
  set L₆ := max 2 (2 * L₄ * (L₅ + 2)) with hL₆
  set lam := √(Real.log m) with hlam
  -- the trivial cases: `b(T) = ∞`, or `σ √log m ≤ 0`
  by_cases htriv : bernoulliB T = ⊤ ∨ σ * lam ≤ 0
  · refine ⟨fun _ ↦ ∅, fun _ ↦ Set.empty_subset _, fun _ ↦ ?_, fun D hD _ _ ↦ ?_⟩
    · simp [lTwoDiam]
    rcases htriv with h | h
    · rw [h]; exact le_top
    · rw [ENNReal.ofReal_of_nonpos h, add_zero]
      exact bernoulliB_mono (hD.trans Set.sdiff_subset)
  simp only [not_or, not_le] at htriv
  obtain ⟨hTfin, hσlam⟩ := htriv
  have hlam0 : 0 ≤ lam := Real.sqrt_nonneg _
  have hσ : 0 < σ := by
    by_contra h; have h' := not_lt.1 h; nlinarith
  have hlampos : 0 < lam := by
    by_contra h; have h' := not_lt.1 h; nlinarith
  set ε := ENNReal.ofReal (σ * lam) with hεdef
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.2 hσlam).ne'
  set a := L₆ * σ / 2 with ha
  have hL₆2 : 2 ≤ L₆ := le_max_left _ _
  have haσ : σ ≤ a := by rw [ha]; nlinarith
  have ha0 : 0 < a := hσ.trans_le haσ
  set c : ℕ → Fin n → ℝ := fun l ↦ greedyPick T a σ ε (greedyList T a σ ε l) with hc
  set R : ℕ → Set (Fin n → ℝ) := fun l ↦ remSet T a (greedyList T a σ ε l) with hR
  refine ⟨fun k ↦ T ∩ lTwoBall (c k) a, fun k ↦ Set.inter_subset_left, fun k ↦ ?_, ?_⟩
  · refine (lTwoDiam_le_of_subset_lTwoBall Set.inter_subset_right).trans_eq ?_
    rw [ha]; ring_nf
  intro D hD hDne hDdiam
  -- `D` lies in the last remaining set
  have hDR : D ⊆ R (m - 1) := by
    intro s hs
    have hs' := hD hs
    simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, Set.mem_inter_iff, not_and] at hs'
    rw [hR, mem_remSet_greedyList]
    refine ⟨hs'.1, fun l hl ↦ ?_⟩
    have := hs'.2 ⟨l, hl⟩ hs'.1
    simp only [lTwoBall, Set.mem_ofPred_eq, not_le] at this
    exact this
  have hRne : ∀ l ≤ m - 1, (R l).Nonempty := fun l hl ↦
    (hDne.mono hDR).mono (remSet_greedyList_anti T a σ ε hl)
  have hspec : ∀ l < m - 1, c l ∈ R l ∧
      ⨆ s ∈ R l, bernoulliB (R l ∩ lTwoBall s σ) ≤ bernoulliB (R l ∩ lTwoBall (c l) σ) + ε :=
    fun l hl ↦ greedyPick_spec T a σ ε hTfin hε _ (hRne l hl.le)
  obtain ⟨tD, htD⟩ := hDne
  have hDball : D ⊆ lTwoBall tD σ := subset_lTwoBall_of_lTwoDiam_le hσ.le hDdiam htD
  -- the points and the sets of the minoration bound
  set p : Fin m → Fin n → ℝ := fun l ↦ if (l : ℕ) < m - 1 then c l else tD with hp
  set H : Fin m → Set (Fin n → ℝ) :=
    fun l ↦ if (l : ℕ) < m - 1 then R l ∩ lTwoBall (c l) σ else D with hH
  have hRT : ∀ l, R l ⊆ T := fun l ↦ remSet_subset T a _
  have hpT : ∀ l, p l ∈ T := by
    intro l
    by_cases hl : (l : ℕ) < m - 1
    · simp only [hp, hl, ↓reduceIte]; exact hRT _ (hspec l hl).1
    · simp only [hp, hl, ↓reduceIte]; exact hRT _ (hDR htD)
  -- separation: for `l < l'`, `a < ‖p l' − p l‖₂`
  have hsep_lt : ∀ l l' : Fin m, (l : ℕ) < l' → a < lTwoDist (p l') (p l) := by
    intro l l' hll'
    have hl : (l : ℕ) < m - 1 := by have := l'.2; omega
    have hpl : p l = c l := by simp [hp, hl]
    rw [hpl]
    by_cases hl' : (l' : ℕ) < m - 1
    · have hpl' : p l' = c l' := by simp [hp, hl']
      rw [hpl']
      have := (hspec l' hl').1
      rw [hR, mem_remSet_greedyList] at this
      exact this.2 l hll'
    · have hpl' : p l' = tD := by simp [hp, hl']
      rw [hpl']
      have := hDR htD
      rw [hR, mem_remSet_greedyList] at this
      exact this.2 l hl
  have hsep : ∀ l l' : Fin m, l ≠ l' → a ≤ lTwoDist (p l) (p l') := by
    intro l l' hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
    · rw [lTwoDist_comm]; exact (hsep_lt l l' h).le
    · exact (hsep_lt l' l h).le
  set b' := σ / lam with hb'
  have hb'0 : 0 < b' := div_pos hσ hlampos
  have hbb' : b ≤ b' := by rw [hb', le_div_iff₀ hlampos]; exact hbσ
  have hpb : ∀ l i, |p l i| ≤ b' := fun l i ↦ (hb _ (hpT l) i).trans hbb'
  have hHne : ∀ l, (H l).Nonempty := by
    intro l
    by_cases hl : (l : ℕ) < m - 1
    · simp only [hH, hl, ↓reduceIte]
      exact ⟨c l, (hspec l hl).1, by simp [lTwoBall, lTwoDist_self, hσ.le]⟩
    · simp only [hH, hl, ↓reduceIte]; exact ⟨tD, htD⟩
  have hHball : ∀ l, H l ⊆ lTwoBall (p l) σ := by
    intro l
    by_cases hl : (l : ℕ) < m - 1
    · simp only [hH, hp, hl, ↓reduceIte]; exact Set.inter_subset_right
    · simp only [hH, hp, hl, ↓reduceIte]; exact hDball
  have hPm := hP n m hm p a b' σ ha0 hb'0 hσ hsep hpb H hHne hHball
  rw [← hlam] at hPm
  -- `b(D) ≤ minₗ b(Hₗ) + ε`
  have hDH : bernoulliB D ≤ (⨅ l, bernoulliB (H l)) + ε := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun l ↦ ?_
    by_cases hl : (l : ℕ) < m - 1
    · simp only [hH, hl, ↓reduceIte]
      have hDRl : D ⊆ R l := hDR.trans (remSet_greedyList_anti T a σ ε (by omega))
      calc bernoulliB D ≤ bernoulliB (R l ∩ lTwoBall tD σ) :=
            bernoulliB_mono (Set.subset_inter hDRl hDball)
        _ ≤ ⨆ s ∈ R l, bernoulliB (R l ∩ lTwoBall s σ) :=
            le_iSup₂_of_le (f := fun s (_ : s ∈ R l) ↦ bernoulliB (R l ∩ lTwoBall s σ))
              tD (hDRl htD) le_rfl
        _ ≤ _ := (hspec l hl).2
    · simp only [hH, hl, ↓reduceIte]; exact le_self_add
  -- the minoration term dominates `(L₅ + 2) σ √log m`
  have hmin : min (a * lam) (a ^ 2 / b') = a * lam := by
    refine min_eq_left ?_
    rw [hb', div_div_eq_mul_div, le_div_iff₀ hσ]
    have : a * lam * σ ≤ a ^ 2 * lam := by
      calc a * lam * σ ≤ a * lam * a := mul_le_mul_of_nonneg_left haσ (by positivity)
        _ = a ^ 2 * lam := by ring
    linarith [this]
  have hK : (L₅ + 2) * (σ * lam) ≤ a * lam / L₄ := by
    rw [le_div_iff₀ hL₄, ha]
    have h1 : 2 * L₄ * (L₅ + 2) ≤ L₆ := le_max_right _ _
    have h2 : 0 ≤ σ * lam := (mul_pos hσ hlampos).le
    nlinarith
  have hKe : ENNReal.ofReal (L₅ * σ * lam) + (ε + ε) ≤
      ENNReal.ofReal (min (a * lam) (a ^ 2 / b') / L₄) := by
    rw [hmin, hεdef, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hUT : bernoulliB (⋃ l, H l) ≤ bernoulliB T := by
    refine bernoulliB_mono (Set.iUnion_subset fun l ↦ ?_)
    by_cases hl : (l : ℕ) < m - 1
    · simp only [hH, hl, ↓reduceIte]; exact Set.inter_subset_left.trans (hRT _)
    · simp only [hH, hl, ↓reduceIte]; exact hDR.trans (hRT _)
  -- conclude
  have hfinal : (⨅ l, bernoulliB (H l)) + (ε + ε) ≤ bernoulliB (⋃ l, H l) := by
    refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (L₅ * σ * lam))
      ENNReal.ofReal_ne_top ?_
    calc (⨅ l, bernoulliB (H l)) + (ε + ε) + ENNReal.ofReal (L₅ * σ * lam)
        = ENNReal.ofReal (L₅ * σ * lam) + (ε + ε) + ⨅ l, bernoulliB (H l) := by ring
      _ ≤ ENNReal.ofReal (min (a * lam) (a ^ 2 / b') / L₄) + ⨅ l, bernoulliB (H l) := by
          gcongr
      _ ≤ _ := hPm
  calc bernoulliB D + ε ≤ (⨅ l, bernoulliB (H l)) + ε + ε := by gcongr
    _ = (⨅ l, bernoulliB (H l)) + (ε + ε) := by rw [add_assoc]
    _ ≤ bernoulliB (⋃ l, H l) := hfinal
    _ ≤ bernoulliB T := hUT

/-! ### Non-vacuity examples -/

/-- Theorem 2.2 applies to the contractions `φᵢ = |·|`. -/
example (T : Set (Fin n → ℝ)) : bernoulliB ((fun t i ↦ |t i|) '' T) ≤ bernoulliB T :=
  bernoulliB_image_contraction_le (fun _ x ↦ |x|) (fun _ x y ↦ abs_abs_sub_abs_le_abs_sub x y) T

/-- Corollary 2.4 with a one-point second index: its hypothesis holds with equality. -/
example {τ : Type*} {F : Finset τ} (hF : F.Nonempty) (g : Fin n → τ → ℝ) :
    (Fintype.card (Fin n → Bool) : ℝ) *
        ∑ e : Fin n × Unit → Bool, F.sup' hF (fun t ↦ ∑ p, g p.1 t * boolSign (e p)) ≤
      (Fintype.card (Fin n × Unit → Bool) : ℝ) *
        ∑ d : Fin n → Bool, F.sup' hF (fun t ↦ ∑ i, g i t * boolSign (d i)) :=
  sum_sup'_sum_prod_le hF (fun i _ t ↦ g i t) g fun i s _ t _ ↦ by simp

/-- Lemma 2.1 has a nontrivial conclusion: two points at `ℓ²` distance `1` force `b(T) > 0`. -/
example : 0 < bernoulliB ({fun _ ↦ 1, 0} : Set (Fin 1 → ℝ)) := by
  have h := ofReal_lTwoDist_le_bernoulliB (T := ({fun _ ↦ 1, 0} : Set (Fin 1 → ℝ)))
    (s := fun _ ↦ 1) (t := 0) (by simp) (by simp)
  have hd : lTwoDist (fun _ : Fin 1 ↦ (1 : ℝ)) 0 = 1 := by simp [lTwoDist]
  rw [hd, ENNReal.ofReal_one] at h
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [h0, mul_zero] at h
  exact one_ne_zero (nonpos_iff_eq_zero.1 h)

end EmpiricalProcess.BernoulliProcess
