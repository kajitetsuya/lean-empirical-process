/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaChopping
import EmpiricalProcess.Literature.BednorzLatalaMinoration
import Mathlib.Algebra.Order.Chebyshev

/-!
# Chopped processes: Propositions 4.2(ii), 4.3 and 4.5 of Bednorz and Latała

Section 4 ("Chopping maps", pp. 1184–1186) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

in the setting of `EmpiricalProcess.Literature.BednorzLatala` (index set `I = Fin n`).

## Processes with finitely many signs

For a finite type `ι` of coordinates and coefficients `c : ι → τ → ℝ`, the process
`Y_t = ∑_{p ∈ ι} c_p(t) ε_p` has, by the finite-subset convention of [BL14], p. 1167, the
functional `E sup_{t ∈ T} Y_t = signExpSup c T` (the supremum over finite nonempty `F ⊆ T` of the
uniform average over sign vectors of `max_{t ∈ F} Y_t`) and the canonical distance
`(E(Y_t − Y_s)²)^{1/2} = (signDistSq c s t)^{1/2}`, with diameter `signDiam c T`.
The chopped process `X_t(J, u, k, j)` of [BL14], p. 1185, is the case
`c = chopCoef r J u k j` (`chopFunctional_eq_signExpSup`, `chopDistSq_eq_signDistSq`).

The comparison results used below are, for these processes:

* `signSupAvg_comp_equiv`: relabelling the signs does not change the functional;
* `signSupAvg_le_of_abs_sub_le`: Theorem 2.2 of [BL14] (contraction);
* `signSupAvg_le_of_injective`: dropping coordinates (display (4) of [BL14]);
* `signSupAvg_prod_le`: Corollary 2.4 of [BL14] (splitting coordinates).

## Chopped processes of families of finite sets

A family `𝒢 = (Gᵢ)_{i ∈ I}` of finite subsets of `ℝ` (p. 1184) is described by monotone chains
`a i 0 ≤ a i 1 ≤ ⋯ ≤ a i K` (`chainCoef a K`): `X_t(𝒢) = ∑ᵢ ∑_{l < K} φ_{a i l, a i (l+1)}(tᵢ)
ε_{i,l}`. Repeated points give degenerate pieces with `φ ≡ 0`, so every family can be written
with a common length `K`, and a refinement `𝒢 ⊆ 𝒢'` with the same minima and maxima (display
(19)) can be written with `R` pieces of `𝒢'` in each piece of `𝒢` (`a' i (R l) = a i l`).

## Main declarations

* `signSupAvg_chainCoef_refine_le`: **Proposition 4.2(ii)** (p. 1184),
  `E sup_{t ∈ T} X_t(𝒢') ≤ E sup_{t ∈ T} X_t(𝒢)` for a refinement with the same extreme points.
* `signDistSq_chainCoef_refine_le`, `signDistSq_chainCoef_le_mul_refine`:
  **Proposition 4.3** (p. 1185), (i) `d_{𝒢'} ≤ d_𝒢` and (ii) `d_𝒢 ≤ √R d_{𝒢'}` when each piece
  of `𝒢` contains `R` pieces of `𝒢'`.
* `gridLo_le_gridLo`, `gridHi_le_gridHi`: the grid `G(x, k', j)` lies inside `G(x, k, j)` for
  `k ≤ k' ≤ j`.
* `chopFunctional_anti`, `chopDiam_anti`: **Proposition 4.5** (p. 1186),
  `F(T, J', u, k', j') ≤ F(T, J, u, k, j)` and `Δ(T, J', u, k', j') ≤ Δ(T, J, u, k, j)` for
  `J' ⊆ J`, `k ≤ k'`, `j ≤ j'`, `k ≤ j`, `k' ≤ j'`.

All results are unconditional, and their hypotheses are satisfiable (for instance by the
grids: `gridChain_mono`, `gridChain_refine`), so none is vacuous.

## Deviations from [BL14]

* The families `𝒢` are finite (index set `Fin n`) and given by chains with a common number of
  pieces; refinements are written with a common number `R` of pieces of `𝒢'` in each piece of
  `𝒢` (possibly degenerate), which covers the general case of (19) after padding. In
  Proposition 4.3(ii) the paper's bound `q` on the number of points of `𝒢'` in a piece of `𝒢`
  is this `R`.
* `r` is a positive integer (the paper: `r ≥ 4`); Proposition 4.5 holds for every `r ≥ 1`.
* The comparison results are stated for arbitrary finite coordinate types and index types
  `τ`, not only for the families of [BL14].
-/

namespace EmpiricalProcess.BednorzLatala

open Finset
open scoped ENNReal

/-! ### Averages over unused signs -/

section Avg

/-- Averaging a function of the first factor of a product over the whole product. -/
theorem fintypeAvg_comp_fst {A B Ω : Type*} [Fintype A] [Fintype B] [Fintype Ω] [Nonempty B]
    (Φ : Ω ≃ A × B) (H : A → ℝ) : fintypeAvg (fun ω ↦ H (Φ ω).1) = fintypeAvg H := by
  unfold fintypeAvg
  rw [Equiv.sum_comp Φ (fun x ↦ H x.1), Fintype.card_congr Φ, Fintype.card_prod,
    Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  rw [mul_inv, mul_assoc, ← mul_assoc _ (Fintype.card B : ℝ), mul_comm _ (Fintype.card B : ℝ)]
  rw [← mul_assoc, mul_inv_cancel₀ hB, mul_one]

open scoped Classical in
/-- For an injective `g : ι → κ`, the sign vectors on `κ` split into those on `ι` (through
`g`) and those on the complement of the range of `g`. -/
noncomputable def arrowEquivOfInjective {ι κ X : Type*} (g : ι → κ)
    (hg : Function.Injective g) :
    (κ → X) ≃ (ι → X) × ({q // q ∉ Set.range g} → X) where
  toFun e := (e ∘ g, fun c ↦ e c.1)
  invFun x q := if h : q ∈ Set.range g then x.1 h.choose else x.2 ⟨q, h⟩
  left_inv e := by
    funext q
    by_cases h : q ∈ Set.range g
    · simp only [h, dite_true, Function.comp]
      rw [h.choose_spec]
    · simp [h]
  right_inv x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_
    · funext i
      have h : g i ∈ Set.range g := ⟨i, rfl⟩
      simp only [Function.comp, h, dite_true]
      rw [hg h.choose_spec]
    · funext c
      simp [c.2]

/-- Signs on coordinates outside the range of an injective `g` average out:
`E_{ε ∈ {±1}^κ} H(ε ∘ g) = E_{ε ∈ {±1}^ι} H(ε)`. -/
theorem fintypeAvg_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (g : ι → κ)
    (hg : Function.Injective g) (H : (ι → Bool) → ℝ) :
    fintypeAvg (fun e : κ → Bool ↦ H (e ∘ g)) = fintypeAvg H := by
  classical
  exact fintypeAvg_comp_fst (arrowEquivOfInjective (X := Bool) g hg) H

end Avg

/-! ### Processes with finitely many signs -/

section SignProcess

variable {ι κ M τ : Type*} [Fintype ι] [Fintype κ] [Fintype M] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq M]

/-- `E max_{t ∈ F} ∑_{p ∈ ι} c_p(t) ε_p`, for a finite nonempty `F`, as an average over all sign
vectors. -/
noncomputable def signSupAvg (c : ι → τ → ℝ) (F : Finset τ) (hF : F.Nonempty) : ℝ :=
  fintypeAvg fun e : ι → Bool ↦ F.sup' hF fun t ↦ ∑ p, c p t * boolSign (e p)

/-- `E sup_{t ∈ T} ∑_{p ∈ ι} c_p(t) ε_p` by the finite-subset convention of [BL14], p. 1167,
in `ℝ≥0∞`. -/
noncomputable def signExpSup (c : ι → τ → ℝ) (T : Set τ) : ℝ≥0∞ :=
  ⨆ (F : Finset τ) (_ : (F : Set τ) ⊆ T) (hF : F.Nonempty), ENNReal.ofReal (signSupAvg c F hF)

/-- The squared canonical distance `E(Y_t − Y_s)² = ∑_p (c_p(t) − c_p(s))²` of
`Y_t = ∑_p c_p(t) ε_p`. -/
def signDistSq (c : ι → τ → ℝ) (s t : τ) : ℝ := ∑ p, (c p t - c p s) ^ 2

/-- The diameter of `T` for the canonical distance of `Y_t = ∑_p c_p(t) ε_p`, in `ℝ≥0∞`. -/
noncomputable def signDiam (c : ι → τ → ℝ) (T : Set τ) : ℝ≥0∞ :=
  ⨆ s ∈ T, ⨆ t ∈ T, ENNReal.ofReal √(signDistSq c s t)

omit [DecidableEq ι] in
theorem signDistSq_nonneg (c : ι → τ → ℝ) (s t : τ) : 0 ≤ signDistSq c s t :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- From the finite sets to the functional: a comparison of `signSupAvg` on every finite
nonempty `F ⊆ T` gives the comparison of `signExpSup`. -/
theorem signExpSup_le_of_forall {c : ι → τ → ℝ} {c' : κ → τ → ℝ} {T : Set τ}
    (h : ∀ F : Finset τ, (F : Set τ) ⊆ T → ∀ hF : F.Nonempty,
      signSupAvg c' F hF ≤ signSupAvg c F hF) :
    signExpSup c' T ≤ signExpSup c T := by
  refine iSup₂_le fun F hFT ↦ iSup_le fun hF ↦ ?_
  refine le_trans (ENNReal.ofReal_le_ofReal (h F hFT hF)) ?_
  exact le_iSup₂_of_le (f := fun (G : Finset τ) (_ : (G : Set τ) ⊆ T) ↦
    ⨆ hG : G.Nonempty, ENNReal.ofReal (signSupAvg c G hG)) F hFT (le_iSup_of_le hF le_rfl)

theorem signExpSup_mono (c : ι → τ → ℝ) {S T : Set τ} (h : S ⊆ T) :
    signExpSup c S ≤ signExpSup c T :=
  iSup₂_le fun F hFS ↦ le_iSup₂_of_le (f := fun (G : Finset τ) (_ : (G : Set τ) ⊆ T) ↦
    ⨆ hG : G.Nonempty, ENNReal.ofReal (signSupAvg c G hG)) F (hFS.trans h) le_rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- A comparison of distances on `T` gives the comparison of diameters. -/
theorem signDiam_le_of_forall {c : ι → τ → ℝ} {c' : κ → τ → ℝ} {T : Set τ}
    (h : ∀ s ∈ T, ∀ t ∈ T, signDistSq c' s t ≤ signDistSq c s t) :
    signDiam c' T ≤ signDiam c T := by
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (h s hs t ht))) ?_
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ T) ↦ ⨆ t ∈ T, ENNReal.ofReal √(signDistSq c s t))
    s hs (le_iSup₂_of_le (f := fun t (_ : t ∈ T) ↦ ENNReal.ofReal √(signDistSq c s t)) t ht
      le_rfl)

omit [DecidableEq ι] in
theorem signDiam_mono (c : ι → τ → ℝ) {S T : Set τ} (h : S ⊆ T) :
    signDiam c S ≤ signDiam c T :=
  iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦
    le_iSup₂_of_le (f := fun s (_ : s ∈ T) ↦ ⨆ t ∈ T, ENNReal.ofReal √(signDistSq c s t))
      s (h hs) (le_iSup₂_of_le (f := fun t (_ : t ∈ T) ↦ ENNReal.ofReal √(signDistSq c s t))
        t (h ht) le_rfl)

omit [DecidableEq ι] in
/-- A bound on the diameter bounds every distance. -/
theorem signDistSq_le_of_signDiam_le {c : ι → τ → ℝ} {T : Set τ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : signDiam c T ≤ ENNReal.ofReal D) {s t : τ} (hs : s ∈ T) (ht : t ∈ T) :
    signDistSq c s t ≤ D ^ 2 := by
  have h : ENNReal.ofReal √(signDistSq c s t) ≤ ENNReal.ofReal D :=
    le_trans (le_iSup₂_of_le (f := fun s (_ : s ∈ T) ↦ ⨆ t ∈ T,
      ENNReal.ofReal √(signDistSq c s t)) s hs
      (le_iSup₂_of_le (f := fun t (_ : t ∈ T) ↦ ENNReal.ofReal √(signDistSq c s t))
        t ht le_rfl)) hD
  rw [ENNReal.ofReal_le_ofReal_iff hD0] at h
  calc signDistSq c s t = √(signDistSq c s t) ^ 2 :=
        (Real.sq_sqrt (signDistSq_nonneg _ _ _)).symm
    _ ≤ D ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

omit [DecidableEq ι] in
/-- A bound on every distance bounds the diameter. -/
theorem signDiam_le_of_signDistSq_le {c : ι → τ → ℝ} {T : Set τ} {D : ℝ} (hD0 : 0 ≤ D)
    (h : ∀ s ∈ T, ∀ t ∈ T, signDistSq c s t ≤ D ^ 2) : signDiam c T ≤ ENNReal.ofReal D := by
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_le_left hD0]
  exact h s hs t ht

/-- Relabelling the signs along an equivalence `e : κ ≃ ι` does not change the functional. -/
theorem signSupAvg_comp_equiv (e : κ ≃ ι) (c : ι → τ → ℝ) {F : Finset τ} (hF : F.Nonempty) :
    signSupAvg (fun q ↦ c (e q)) F hF = signSupAvg c F hF := by
  unfold signSupAvg
  have h := fintypeAvg_comp_injective (e : κ → ι) e.injective
    (fun d : κ → Bool ↦ F.sup' hF fun t ↦ ∑ q, c (e q) t * boolSign (d q))
  rw [← h]
  congr 1
  funext d
  congr 1
  funext t
  exact Equiv.sum_comp e (fun p ↦ c p t * boolSign (d p))

omit [DecidableEq ι] [DecidableEq κ] in
theorem signDistSq_comp_equiv (e : κ ≃ ι) (c : ι → τ → ℝ) (s t : τ) :
    signDistSq (fun q ↦ c (e q)) s t = signDistSq c s t :=
  Equiv.sum_comp e (fun p ↦ (c p t - c p s) ^ 2)

/-- **Theorem 2.2** of [BL14] (p. 1175) for processes with finitely many signs: if
`|c'_p(s) − c'_p(t)| ≤ |c_p(s) − c_p(t)|` on `F`, then
`E max_{t ∈ F} ∑ c'_p(t) ε_p ≤ E max_{t ∈ F} ∑ c_p(t) ε_p`. -/
theorem signSupAvg_le_of_abs_sub_le {F : Finset τ} (hF : F.Nonempty) (c c' : ι → τ → ℝ)
    (h : ∀ p, ∀ s ∈ F, ∀ t ∈ F, |c' p s - c' p t| ≤ |c p s - c p t|) :
    signSupAvg c' F hF ≤ signSupAvg c F hF := by
  have hcmp := sum_sup'_le_of_abs_sub_le hF (fun _ ↦ 0) (fun t p ↦ c p t) (fun t p ↦ c' p t)
    fun p s hs t ht ↦ h p s hs t ht
  simp only [zero_add] at hcmp
  exact mul_le_mul_of_nonneg_left hcmp (by positivity)

/-- Dropping coordinates (display (4) of [BL14], p. 1175): for an injective `g : κ → ι`,
`E max_{t ∈ F} ∑_{q ∈ κ} c_{g(q)}(t) ε_q ≤ E max_{t ∈ F} ∑_{p ∈ ι} c_p(t) ε_p`. -/
theorem signSupAvg_le_of_injective {F : Finset τ} (hF : F.Nonempty)
    (c : ι → τ → ℝ) (g : κ → ι) (hg : Function.Injective g) :
    signSupAvg (fun q ↦ c (g q)) F hF ≤ signSupAvg c F hF := by
  set c'' : ι → τ → ℝ := fun p t ↦ if p ∈ univ.image g then c p t else 0 with hc''
  have h1 : signSupAvg (fun q ↦ c (g q)) F hF = signSupAvg c'' F hF := by
    unfold signSupAvg
    rw [← fintypeAvg_comp_injective g hg (fun d : κ → Bool ↦
      F.sup' hF fun t ↦ ∑ q, c (g q) t * boolSign (d q))]
    congr 1
    funext e
    congr 1
    funext t
    simp only [hc'', ite_mul, zero_mul, Function.comp]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_image fun a _ b _ h ↦ hg h]
  rw [h1]
  refine signSupAvg_le_of_abs_sub_le hF c c'' fun p s _ t _ ↦ ?_
  simp only [hc'']
  split_ifs
  · exact le_rfl
  · simp

/-- **Corollary 2.4** of [BL14] (p. 1175) for processes with finitely many signs: if each
coordinate `i` is split into coordinates `(i, m)`, `m ∈ M`, with
`∑_m |c'_{i,m}(s) − c'_{i,m}(t)| ≤ |c_i(s) − c_i(t)|` on `F`, then
`E max_{t ∈ F} ∑_{i,m} c'_{i,m}(t) ε_{i,m} ≤ E max_{t ∈ F} ∑ᵢ c_i(t) εᵢ`. -/
theorem signSupAvg_prod_le {F : Finset τ} (hF : F.Nonempty)
    (c : ι → τ → ℝ) (c' : ι × M → τ → ℝ)
    (h : ∀ i, ∀ s ∈ F, ∀ t ∈ F, ∑ m, |c' (i, m) s - c' (i, m) t| ≤ |c i s - c i t|) :
    signSupAvg c' F hF ≤ signSupAvg c F hF := by
  have hcmp := sum_sup'_sum_prod_le hF (fun i m t ↦ c' (i, m) t) c h
  have hc1 : (0 : ℝ) < Fintype.card (ι → Bool) := by positivity
  have hc2 : (0 : ℝ) < Fintype.card (ι × M → Bool) := by positivity
  unfold signSupAvg fintypeAvg
  set A := ∑ e : ι × M → Bool, F.sup' hF (fun t ↦ ∑ p, c' p t * boolSign (e p))
  set B := ∑ d : ι → Bool, F.sup' hF (fun t ↦ ∑ i, c i t * boolSign (d i))
  set c1 := (Fintype.card (ι → Bool) : ℝ)
  set c2 := (Fintype.card (ι × M → Bool) : ℝ)
  calc c2⁻¹ * A = (c1 * A) / (c1 * c2) := by field_simp
    _ ≤ (c2 * B) / (c1 * c2) := div_le_div_of_nonneg_right hcmp (by positivity)
    _ = c1⁻¹ * B := by field_simp

omit [DecidableEq ι] in
/-- The distance analogue of `signSupAvg_le_of_abs_sub_le`. -/
theorem signDistSq_le_of_abs_sub_le (c c' : ι → τ → ℝ) {s t : τ}
    (h : ∀ p, |c' p s - c' p t| ≤ |c p s - c p t|) : signDistSq c' s t ≤ signDistSq c s t := by
  refine sum_le_sum fun p _ ↦ ?_
  rw [← sq_abs, ← sq_abs (c p t - c p s), abs_sub_comm, abs_sub_comm (c p t)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h p) 2

omit [DecidableEq κ] in
/-- The distance analogue of `signSupAvg_le_of_injective`. -/
theorem signDistSq_le_of_injective (c : ι → τ → ℝ) (g : κ → ι)
    (hg : Function.Injective g) (s t : τ) :
    signDistSq (fun q ↦ c (g q)) s t ≤ signDistSq c s t := by
  unfold signDistSq
  rw [← sum_image (f := fun p ↦ (c p t - c p s) ^ 2) fun a _ b _ h ↦ hg h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _

omit [DecidableEq ι] [DecidableEq M] in
/-- The distance analogue of `signSupAvg_prod_le` (Proposition 4.3(i) of [BL14]). -/
theorem signDistSq_prod_le (c : ι → τ → ℝ) (c' : ι × M → τ → ℝ) {s t : τ}
    (h : ∀ i, ∑ m, |c' (i, m) s - c' (i, m) t| ≤ |c i s - c i t|) :
    signDistSq c' s t ≤ signDistSq c s t := by
  unfold signDistSq
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ ↦ ?_
  calc ∑ m, (c' (i, m) t - c' (i, m) s) ^ 2 = ∑ m, (c' (i, m) s - c' (i, m) t) ^ 2 :=
        sum_congr rfl fun m _ ↦ by ring
    _ ≤ (∑ m, |c' (i, m) s - c' (i, m) t|) ^ 2 := sum_sq_le_sq_sum_abs _ _
    _ ≤ |c i s - c i t| ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) (h i) 2
    _ = (c i t - c i s) ^ 2 := by rw [sq_abs, ← neg_sub, neg_sq]

omit [DecidableEq ι] [DecidableEq M] in
/-- The reverse comparison (Proposition 4.3(ii) of [BL14]): if each coordinate is split into
`|M|` coordinates with `|c_i(s) − c_i(t)| ≤ ∑_m |c'_{i,m}(s) − c'_{i,m}(t)|`, then
`d_c(s, t)² ≤ |M| d_{c'}(s, t)²`. -/
theorem signDistSq_le_card_mul_prod (c : ι → τ → ℝ) (c' : ι × M → τ → ℝ) {s t : τ}
    (h : ∀ i, |c i s - c i t| ≤ ∑ m, |c' (i, m) s - c' (i, m) t|) :
    signDistSq c s t ≤ Fintype.card M * signDistSq c' s t := by
  unfold signDistSq
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  calc (c i t - c i s) ^ 2 = |c i s - c i t| ^ 2 := by rw [sq_abs, ← neg_sub, neg_sq]
    _ ≤ (∑ m, |c' (i, m) s - c' (i, m) t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ ≤ (univ : Finset M).card * ∑ m, |c' (i, m) s - c' (i, m) t| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = Fintype.card M * ∑ m, (c' (i, m) t - c' (i, m) s) ^ 2 := by
        rw [card_univ]
        congr 1
        refine sum_congr rfl fun m _ ↦ ?_
        rw [sq_abs, ← neg_sub, neg_sq]

end SignProcess

/-! ### Chopped processes of families of finite sets -/

section Chain

variable {n : ℕ}

/-- The coefficient `φ_{a_{i,l}, a_{i,l+1}}(tᵢ)` of `ε_{i,l}` in the chopped process
`X_t(𝒢) = ∑ᵢ ∑_{l < K} φ_{a_{i,l}, a_{i,l+1}}(tᵢ) ε_{i,l}` of [BL14], p. 1184, for the family
`Gᵢ = {a_{i,0} ≤ ⋯ ≤ a_{i,K}}`. -/
def chainCoef (a : Fin n → ℕ → ℝ) (K : ℕ) (p : Fin n × Fin K) (t : Fin n → ℝ) : ℝ :=
  chop (a p.1 p.2) (a p.1 (p.2 + 1)) (t p.1)

/-- The pieces of a refinement grouped by the piece of the coarse family that contains them:
the coefficient of `ε_{(i,l),m}` is `φ_{a'_{i, m + R l}, a'_{i, m + R l + 1}}(tᵢ)`. -/
def refineCoef (a' : Fin n → ℕ → ℝ) (K R : ℕ) (p : (Fin n × Fin K) × Fin R)
    (t : Fin n → ℝ) : ℝ :=
  chop (a' p.1.1 (p.2 + R * p.1.2)) (a' p.1.1 (p.2 + R * p.1.2 + 1)) (t p.1.1)

/-- The relabelling `Fin n × Fin (K R) ≃ (Fin n × Fin K) × Fin R`, `(i, m + R l) ↦ ((i, l), m)`. -/
def refineEquiv (n K R : ℕ) : (Fin n × Fin K) × Fin R ≃ Fin n × Fin (K * R) :=
  (Equiv.prodAssoc (Fin n) (Fin K) (Fin R)).trans
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)

theorem chainCoef_refineEquiv (a' : Fin n → ℕ → ℝ) (K R : ℕ) (p : (Fin n × Fin K) × Fin R) :
    chainCoef a' (K * R) (refineEquiv n K R p) = refineCoef a' K R p := by
  funext t
  rfl

/-- Lemma 4.1 of [BL14] for one block of a refinement: the `R` pieces of `𝒢'` inside a piece of
`𝒢` have increments adding up to the increment of that piece. -/
theorem sum_abs_refineCoef_sub {a a' : Fin n → ℕ → ℝ} (ha' : ∀ i, Monotone (a' i)) {K R : ℕ}
    (hR : ∀ i, ∀ l ≤ K, a' i (R * l) = a i l) (i : Fin n) (l : Fin K) (s t : Fin n → ℝ) :
    ∑ m, |refineCoef a' K R ((i, l), m) s - refineCoef a' K R ((i, l), m) t| =
      |chainCoef a K (i, l) s - chainCoef a K (i, l) t| := by
  have hmono : Monotone fun m : ℕ ↦ a' i (m + R * l) := fun x y hxy ↦
    ha' i (by omega)
  have h := sum_abs_chop_sub hmono R (s i) (t i)
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ |chop (a' i (m + R * l)) (a' i (m + 1 + R * l)) (s i)
    - chop (a' i (m + R * l)) (a' i (m + 1 + R * l)) (t i)|) R] at h
  have e0 : a' i (0 + R * l) = a i l := by rw [zero_add]; exact hR i l l.2.le
  have e1 : a' i (R + R * l) = a i (l + 1) := by
    rw [show R + R * (l : ℕ) = R * ((l : ℕ) + 1) by ring]; exact hR i _ l.2
  rw [e0, e1] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [refineCoef, show (m : ℕ) + 1 + R * l = m + R * l + 1 by ring]

/-- **Proposition 4.2(ii)** of [BL14] (p. 1184): if the family `𝒢'` (chains `a'`, `K R` pieces)
refines `𝒢` (chains `a`, `K` pieces) with the same extreme points, `R` pieces of `𝒢'` in each
piece of `𝒢` (`a'_{i, R l} = a_{i,l}` for `l ≤ K`), then
`E max_{t ∈ F} X_t(𝒢') ≤ E max_{t ∈ F} X_t(𝒢)`. -/
theorem signSupAvg_chainCoef_refine_le {a a' : Fin n → ℕ → ℝ} (ha' : ∀ i, Monotone (a' i))
    {K R : ℕ} (hR : ∀ i, ∀ l ≤ K, a' i (R * l) = a i l) {F : Finset (Fin n → ℝ)}
    (hF : F.Nonempty) :
    signSupAvg (chainCoef a' (K * R)) F hF ≤ signSupAvg (chainCoef a K) F hF := by
  rw [← signSupAvg_comp_equiv (refineEquiv n K R)]
  simp only [chainCoef_refineEquiv]
  exact signSupAvg_prod_le hF _ _ fun p s _ t _ ↦
    (sum_abs_refineCoef_sub ha' hR p.1 p.2 s t).le

/-- **Proposition 4.2(ii)** of [BL14] (p. 1184), for the functional `E sup_{t ∈ T}`. -/
theorem signExpSup_chainCoef_refine_le {a a' : Fin n → ℕ → ℝ} (ha' : ∀ i, Monotone (a' i))
    {K R : ℕ} (hR : ∀ i, ∀ l ≤ K, a' i (R * l) = a i l) (T : Set (Fin n → ℝ)) :
    signExpSup (chainCoef a' (K * R)) T ≤ signExpSup (chainCoef a K) T :=
  signExpSup_le_of_forall fun _ _ hF ↦ signSupAvg_chainCoef_refine_le ha' hR hF

/-- **Proposition 4.3(i)** of [BL14] (p. 1185): `d_{𝒢'} ≤ d_𝒢` for a refinement with the same
extreme points. -/
theorem signDistSq_chainCoef_refine_le {a a' : Fin n → ℕ → ℝ} (ha' : ∀ i, Monotone (a' i))
    {K R : ℕ} (hR : ∀ i, ∀ l ≤ K, a' i (R * l) = a i l) (s t : Fin n → ℝ) :
    signDistSq (chainCoef a' (K * R)) s t ≤ signDistSq (chainCoef a K) s t := by
  rw [← signDistSq_comp_equiv (refineEquiv n K R)]
  simp only [chainCoef_refineEquiv]
  exact signDistSq_prod_le _ _ fun p ↦ (sum_abs_refineCoef_sub ha' hR p.1 p.2 s t).le

/-- **Proposition 4.3(ii)** of [BL14] (p. 1185): if each piece of `𝒢` contains `R` pieces of
the refinement `𝒢'`, then `d_𝒢 ≤ √R d_{𝒢'}`, in squared form. -/
theorem signDistSq_chainCoef_le_mul_refine {a a' : Fin n → ℕ → ℝ}
    (ha' : ∀ i, Monotone (a' i)) {K R : ℕ} (hR : ∀ i, ∀ l ≤ K, a' i (R * l) = a i l)
    (s t : Fin n → ℝ) :
    signDistSq (chainCoef a K) s t ≤ R * signDistSq (chainCoef a' (K * R)) s t := by
  rw [← signDistSq_comp_equiv (refineEquiv n K R) (chainCoef a' (K * R))]
  simp only [chainCoef_refineEquiv]
  have h := signDistSq_le_card_mul_prod (chainCoef a K) (refineCoef a' K R) (s := s) (t := t)
    fun p ↦ (sum_abs_refineCoef_sub ha' hR p.1 p.2 s t).ge
  simpa only [Fintype.card_fin] using h

end Chain

/-! ### The grids `G(x, k, j)` -/

section Grid

variable {n : ℕ}

/-- The chains of the grids `G(uᵢ, k, j)`, `i ∈ J` (and the empty family outside `J`):
`a_{i,l} = (w_{k,j}(uᵢ) + l) r^{−j}`. -/
noncomputable def gridChain (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ) (i : Fin n)
    (l : ℕ) : ℝ :=
  if i ∈ J then (gridLo r k j (u i) + l) * (r : ℝ) ^ (-j) else 0

theorem gridChain_mono (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ) (i : Fin n) :
    Monotone (gridChain r J u k j i) := by
  intro x y hxy
  unfold gridChain
  split_ifs
  · have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
    have : (gridLo r k j (u i) : ℝ) + x ≤ gridLo r k j (u i) + y := by linarith
    exact mul_le_mul_of_nonneg_right this (zpow_nonneg (Nat.cast_nonneg r) _)
  · exact le_rfl

theorem chop_self (a x : ℝ) : chop a a x = 0 := by
  unfold chop; simp

theorem chopCoef_eq_chainCoef (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ) :
    (fun p : Fin n × Fin (chopCount r k j) ↦ chopCoef r J u k j p.1 p.2) =
      chainCoef (gridChain r J u k j) (chopCount r k j) := by
  funext p t
  unfold chopCoef chainCoef gridChain
  split_ifs
  · push_cast; ring_nf
  · rw [chop_self]

/-- `F(T, J, u, k, j)` is the functional of the process with coefficients `chopCoef`. -/
theorem chopFunctional_eq_signExpSup (r : ℕ) (T : Set (Fin n → ℝ)) (J : Finset (Fin n))
    (u : Fin n → ℝ) (k j : ℤ) :
    chopFunctional r T J u k j =
      signExpSup (fun p : Fin n × Fin (chopCount r k j) ↦ chopCoef r J u k j p.1 p.2) T :=
  rfl

/-- `d(J, u, k, j)(s, t)²` is the squared canonical distance of the process with coefficients
`chopCoef`. -/
theorem chopDistSq_eq_signDistSq (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ)
    (s t : Fin n → ℝ) :
    chopDistSq r J u k j s t =
      signDistSq (fun p : Fin n × Fin (chopCount r k j) ↦ chopCoef r J u k j p.1 p.2) s t := by
  unfold chopDistSq signDistSq
  rw [Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (· ∈ J)]
  have h0 : ∑ i ∈ univ.filter (fun i ↦ i ∉ J), ∑ l : Fin (chopCount r k j),
      (chopCoef r J u k j i l t - chopCoef r J u k j i l s) ^ 2 = 0 := by
    refine sum_eq_zero fun i hi ↦ sum_eq_zero fun l _ ↦ ?_
    simp [chopCoef, (mem_filter.1 hi).2]
  rw [h0, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_Ioc_chop_eq_range r j _ _ fun a b ↦ (chop a b (t i) - chop a b (s i)) ^ 2,
    gridHi_sub_gridLo, Int.toNat_natCast,
    ← Fin.sum_univ_eq_sum_range (fun l ↦ (chop ((gridLo r k j (u i) + l) * (r : ℝ) ^ (-j))
      ((gridLo r k j (u i) + ((l : ℕ) + 1)) * (r : ℝ) ^ (-j)) (t i) -
      chop ((gridLo r k j (u i) + l) * (r : ℝ) ^ (-j))
      ((gridLo r k j (u i) + ((l : ℕ) + 1)) * (r : ℝ) ^ (-j)) (s i)) ^ 2)]
  refine sum_congr rfl fun l _ ↦ ?_
  simp [chopCoef, hi]

/-- `Δ(T, J, u, k, j)` is the diameter for the canonical distance of the process with
coefficients `chopCoef`. -/
theorem chopDiam_eq_signDiam (r : ℕ) (T : Set (Fin n → ℝ)) (J : Finset (Fin n))
    (u : Fin n → ℝ) (k j : ℤ) :
    chopDiam r T J u k j =
      signDiam (fun p : Fin n × Fin (chopCount r k j) ↦ chopCoef r J u k j p.1 p.2) T := by
  unfold chopDiam signDiam
  simp only [chopDistSq_eq_signDistSq]

theorem chopCount_mul {r : ℕ} {k j j' : ℤ} (hkj : k ≤ j) (hjj : j ≤ j') :
    chopCount r k j' = chopCount r k j * r ^ (j' - j).toNat := by
  unfold chopCount
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

theorem gridChain_refine {r : ℕ} (hr : 1 ≤ r) (J : Finset (Fin n)) (u : Fin n → ℝ) {k j j' : ℤ}
    (hkj : k ≤ j) (hjj : j ≤ j') (i : Fin n) (l : ℕ) :
    gridChain r J u k j' i (r ^ (j' - j).toNat * l) = gridChain r J u k j i l := by
  unfold gridChain
  split_ifs
  · have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hlo : gridLo r k j' (u i) = gridLo r k j (u i) * r ^ (j' - j).toNat := by
      unfold gridLo
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    have hpow : ((r : ℝ) ^ (j' - j).toNat) * (r : ℝ) ^ (-j') = (r : ℝ) ^ (-j) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hr0.ne']
      ring_nf
    rw [hlo]
    push_cast
    rw [← hpow]
    ring
  · rfl

/-- **Proposition 4.5** of [BL14] (p. 1186) in `j`, via Proposition 4.2(ii) and (21):
`F(T, J, u, k, j') ≤ F(T, J, u, k, j)` for `k ≤ j ≤ j'`. -/
theorem chopFunctional_anti_right {r : ℕ} (hr : 1 ≤ r) (T : Set (Fin n → ℝ))
    (J : Finset (Fin n)) (u : Fin n → ℝ) {k j j' : ℤ} (hkj : k ≤ j) (hjj : j ≤ j') :
    chopFunctional r T J u k j' ≤ chopFunctional r T J u k j := by
  rw [chopFunctional_eq_signExpSup, chopFunctional_eq_signExpSup, chopCoef_eq_chainCoef,
    chopCoef_eq_chainCoef, chopCount_mul hkj hjj]
  exact signExpSup_chainCoef_refine_le (gridChain_mono r J u k j')
    (fun i l _ ↦ gridChain_refine hr J u hkj hjj i l) T

/-- **Proposition 4.5** of [BL14] (p. 1186) in `j` for the distance, via Proposition 4.3(i):
`d(J, u, k, j') ≤ d(J, u, k, j)` for `k ≤ j ≤ j'`. -/
theorem chopDistSq_anti_right {r : ℕ} (hr : 1 ≤ r) (J : Finset (Fin n)) (u : Fin n → ℝ)
    {k j j' : ℤ} (hkj : k ≤ j) (hjj : j ≤ j') (s t : Fin n → ℝ) :
    chopDistSq r J u k j' s t ≤ chopDistSq r J u k j s t := by
  rw [chopDistSq_eq_signDistSq, chopDistSq_eq_signDistSq, chopCoef_eq_chainCoef,
    chopCoef_eq_chainCoef, chopCount_mul hkj hjj]
  exact signDistSq_chainCoef_refine_le (gridChain_mono r J u k j')
    (fun i l _ ↦ gridChain_refine hr J u hkj hjj i l) s t

/-- `(⌈y⌉ − 4) R ≤ ⌈R y⌉ − 4` for an integer `R ≥ 1`. -/
theorem ceil_sub_four_mul_le (R : ℕ) (hR : 1 ≤ R) (y : ℝ) :
    (⌈y⌉ - 4) * (R : ℤ) ≤ ⌈(R : ℝ) * y⌉ - 4 := by
  rcases hR.eq_or_lt with h | h
  · subst h; simp
  · have h1 : (⌈y⌉ : ℝ) < y + 1 := Int.ceil_lt_add_one y
    have h2 : (R : ℝ) * y ≤ ⌈(R : ℝ) * y⌉ := Int.le_ceil _
    have h3 : (2 : ℝ) ≤ R := by exact_mod_cast h
    have : ((⌈y⌉ : ℝ) - 4) * R < ⌈(R : ℝ) * y⌉ - 4 := by nlinarith
    exact_mod_cast this.le

/-- `⌈R y⌉ + 3 ≤ (⌈y⌉ + 3) R` for an integer `R ≥ 1`. -/
theorem ceil_mul_add_three_le (R : ℕ) (hR : 1 ≤ R) (y : ℝ) :
    ⌈(R : ℝ) * y⌉ + 3 ≤ (⌈y⌉ + 3) * (R : ℤ) := by
  have h1 : ⌈(R : ℝ) * y⌉ ≤ R * ⌈y⌉ := by
    rw [Int.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_left (Int.le_ceil y) (Nat.cast_nonneg R)
  have h2 : (1 : ℤ) ≤ R := by exact_mod_cast hR
  nlinarith

theorem gridIdx_eq {r : ℕ} (hr : 1 ≤ r) {k k' : ℤ} (hkk : k ≤ k') (x : ℝ) :
    gridIdx r k' x = ⌈((r ^ (k' - k).toNat : ℕ) : ℝ) * ((r : ℝ) ^ k * x)⌉ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold gridIdx
  congr 1
  push_cast
  rw [← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hr0.ne']
  ring_nf

/-- The grid `G(x, k', j)` starts after `G(x, k, j)` for `k ≤ k' ≤ j` ([BL14], p. 1185). -/
theorem gridLo_le_gridLo {r : ℕ} (hr : 1 ≤ r) {k k' j : ℤ} (hkk : k ≤ k') (hkj : k' ≤ j)
    (x : ℝ) : gridLo r k j x ≤ gridLo r k' j x := by
  have hR : 1 ≤ r ^ (k' - k).toNat := Nat.one_le_pow _ _ hr
  have h := ceil_sub_four_mul_le _ hR ((r : ℝ) ^ k * x)
  unfold gridLo
  rw [gridIdx_eq hr hkk x]
  unfold gridIdx
  have hp : (r : ℤ) ^ (j - k).toNat = (r : ℤ) ^ (k' - k).toNat * (r : ℤ) ^ (j - k').toNat := by
    rw [← pow_add]; congr 1; omega
  rw [hp, ← mul_assoc]
  push_cast at h ⊢
  exact mul_le_mul_of_nonneg_right h (pow_nonneg (Int.natCast_nonneg r) _)

/-- The grid `G(x, k', j)` ends before `G(x, k, j)` for `k ≤ k' ≤ j` ([BL14], p. 1185). -/
theorem gridHi_le_gridHi {r : ℕ} (hr : 1 ≤ r) {k k' j : ℤ} (hkk : k ≤ k') (hkj : k' ≤ j)
    (x : ℝ) : gridHi r k' j x ≤ gridHi r k j x := by
  have hR : 1 ≤ r ^ (k' - k).toNat := Nat.one_le_pow _ _ hr
  have h := ceil_mul_add_three_le _ hR ((r : ℝ) ^ k * x)
  unfold gridHi
  rw [gridIdx_eq hr hkk x]
  unfold gridIdx
  have hp : (r : ℤ) ^ (j - k).toNat = (r : ℤ) ^ (k' - k).toNat * (r : ℤ) ^ (j - k').toNat := by
    rw [← pow_add]; congr 1; omega
  rw [hp]
  push_cast at h ⊢
  rw [← mul_assoc ((⌈(r : ℝ) ^ k * x⌉ : ℤ) + 3)]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg (Int.natCast_nonneg r) _)

/-- The pieces of `G(uᵢ, k', j)` among those of `G(uᵢ, k, j)`: piece `l` of the former is
piece `l + w_{k',j}(uᵢ) − w_{k,j}(uᵢ)` of the latter. -/
noncomputable def gridShift {r : ℕ} (hr : 1 ≤ r) (u : Fin n → ℝ) (k k' j : ℤ)
    (p : Fin n × Fin (chopCount r k' j)) : Fin n × Fin (chopCount r k j) :=
  (p.1, ⟨((p.2 : ℕ) + (gridLo r k' j (u p.1) - gridLo r k j (u p.1)).toNat) %
    chopCount r k j, Nat.mod_lt _ (Nat.mul_pos (by norm_num) (pow_pos hr _))⟩)

theorem gridShift_val {r : ℕ} (hr : 1 ≤ r) (u : Fin n → ℝ) {k k' j : ℤ} (hkk : k ≤ k')
    (hkj : k' ≤ j) (p : Fin n × Fin (chopCount r k' j)) :
    (((gridShift hr u k k' j p).2 : ℕ) : ℤ) =
      p.2 + (gridLo r k' j (u p.1) - gridLo r k j (u p.1)) := by
  have h1 := gridLo_le_gridLo hr hkk hkj (u p.1)
  have h2 := gridHi_le_gridHi hr hkk hkj (u p.1)
  have h3 := gridHi_sub_gridLo r k j (u p.1)
  have h4 := gridHi_sub_gridLo r k' j (u p.1)
  have h5 := p.2.2
  unfold gridShift
  simp only
  rw [Nat.mod_eq_of_lt]
  · push_cast; rw [Int.toNat_of_nonneg (by omega)]
  · have : ((p.2 : ℕ) : ℤ) + (gridLo r k' j (u p.1) - gridLo r k j (u p.1)).toNat <
        chopCount r k j := by
      rw [Int.toNat_of_nonneg (by omega)]
      have : ((p.2 : ℕ) : ℤ) < chopCount r k' j := by exact_mod_cast h5
      omega
    exact_mod_cast this

theorem gridShift_injective {r : ℕ} (hr : 1 ≤ r) (u : Fin n → ℝ) {k k' j : ℤ} (hkk : k ≤ k')
    (hkj : k' ≤ j) : Function.Injective (gridShift hr u k k' j) := by
  intro p q h
  have h1 : p.1 = q.1 := by have := congrArg Prod.fst h; exact this
  have h2 := congrArg (fun x ↦ (((x.2 : ℕ) : ℤ))) h
  simp only [gridShift_val hr u hkk hkj] at h2
  rw [h1] at h2
  refine Prod.ext h1 (Fin.ext ?_)
  have : ((p.2 : ℕ) : ℤ) = q.2 := by linarith
  exact_mod_cast this

theorem chopCoef_gridShift {r : ℕ} (hr : 1 ≤ r) (J : Finset (Fin n)) (u : Fin n → ℝ)
    {k k' j : ℤ} (hkk : k ≤ k') (hkj : k' ≤ j) (p : Fin n × Fin (chopCount r k' j)) :
    chopCoef r J u k j (gridShift hr u k k' j p).1 (gridShift hr u k k' j p).2 =
      chopCoef r J u k' j p.1 p.2 := by
  have h := gridShift_val hr u hkk hkj p
  have hr' : ((((gridShift hr u k k' j p).2 : ℕ) : ℤ) : ℝ) =
      (((p.2 : ℕ) : ℤ) : ℝ) + ((gridLo r k' j (u p.1) : ℝ) - gridLo r k j (u p.1)) := by
    rw [h]; push_cast; ring
  funext t
  unfold chopCoef
  have e1 : (gridShift hr u k k' j p).1 = p.1 := rfl
  rw [e1]
  split_ifs
  · push_cast at hr'
    have a1 : (gridLo r k j (u p.1) : ℝ) + (((gridShift hr u k k' j p).2 : ℕ) : ℝ) =
        gridLo r k' j (u p.1) + ((p.2 : ℕ) : ℝ) := by rw [hr']; ring
    have a2 : (gridLo r k j (u p.1) : ℝ) + ((((gridShift hr u k k' j p).2 : ℕ) : ℝ) + 1) =
        gridLo r k' j (u p.1) + (((p.2 : ℕ) : ℝ) + 1) := by rw [hr']; ring
    rw [a1, a2]
  · rfl

/-- **Proposition 4.5** of [BL14] (p. 1186) in `k`, via (4): `F(T, J, u, k', j) ≤ F(T, J, u, k, j)`
for `k ≤ k' ≤ j`. -/
theorem chopFunctional_anti_left {r : ℕ} (hr : 1 ≤ r) (T : Set (Fin n → ℝ))
    (J : Finset (Fin n)) (u : Fin n → ℝ) {k k' j : ℤ} (hkk : k ≤ k') (hkj : k' ≤ j) :
    chopFunctional r T J u k' j ≤ chopFunctional r T J u k j := by
  rw [chopFunctional_eq_signExpSup, chopFunctional_eq_signExpSup]
  refine signExpSup_le_of_forall fun F _ hF ↦ ?_
  have h := signSupAvg_le_of_injective hF
    (fun p : Fin n × Fin (chopCount r k j) ↦ chopCoef r J u k j p.1 p.2)
    (gridShift hr u k k' j) (gridShift_injective hr u hkk hkj)
  simp only [chopCoef_gridShift hr J u hkk hkj] at h
  exact h

/-- **Proposition 4.5** of [BL14] (p. 1186) in `k` for the distance:
`d(J, u, k', j) ≤ d(J, u, k, j)` for `k ≤ k' ≤ j`. -/
theorem chopDistSq_anti_left {r : ℕ} (hr : 1 ≤ r) (J : Finset (Fin n)) (u : Fin n → ℝ)
    {k k' j : ℤ} (hkk : k ≤ k') (hkj : k' ≤ j) (s t : Fin n → ℝ) :
    chopDistSq r J u k' j s t ≤ chopDistSq r J u k j s t := by
  rw [chopDistSq_eq_signDistSq, chopDistSq_eq_signDistSq]
  have h := signDistSq_le_of_injective
    (fun p : Fin n × Fin (chopCount r k j) ↦ chopCoef r J u k j p.1 p.2)
    (gridShift hr u k k' j) (gridShift_injective hr u hkk hkj) s t
  simp only [chopCoef_gridShift hr J u hkk hkj] at h
  exact h

/-- **Proposition 4.5** of [BL14] (p. 1186) in `J`, via Theorem 2.2:
`F(T, J', u, k, j) ≤ F(T, J, u, k, j)` for `J' ⊆ J`. -/
theorem chopFunctional_mono_coords (r : ℕ) (T : Set (Fin n → ℝ)) {J J' : Finset (Fin n)}
    (hJ : J' ⊆ J) (u : Fin n → ℝ) (k j : ℤ) :
    chopFunctional r T J' u k j ≤ chopFunctional r T J u k j := by
  rw [chopFunctional_eq_signExpSup, chopFunctional_eq_signExpSup]
  refine signExpSup_le_of_forall fun F _ hF ↦ signSupAvg_le_of_abs_sub_le hF _ _
    fun p s _ t _ ↦ ?_
  unfold chopCoef
  by_cases h : p.1 ∈ J'
  · simp [h, hJ h]
  · simp only [h, ite_false, sub_self, abs_zero]
    exact abs_nonneg _

/-- **Proposition 4.5** of [BL14] (p. 1186): for `J' ⊆ J`, `k ≤ k'`, `j ≤ j'`, `k ≤ j` and
`k' ≤ j'`, `F(T, J', u, k', j') ≤ F(T, J, u, k, j)`. Here `r ≥ 1` (the paper: `r ≥ 4`). -/
theorem chopFunctional_anti {r : ℕ} (hr : 1 ≤ r) (T : Set (Fin n → ℝ)) {J J' : Finset (Fin n)}
    (hJ : J' ⊆ J) (u : Fin n → ℝ) {k k' j j' : ℤ} (hkk : k ≤ k') (hjj : j ≤ j') (hkj : k ≤ j)
    (hkj' : k' ≤ j') :
    chopFunctional r T J' u k' j' ≤ chopFunctional r T J u k j :=
  (chopFunctional_mono_coords r T hJ u k' j').trans <|
    (chopFunctional_anti_left hr T J u hkk hkj').trans (chopFunctional_anti_right hr T J u hkj hjj)

/-- **Proposition 4.5** of [BL14] (p. 1186) for the distances. -/
theorem chopDistSq_anti {r : ℕ} (hr : 1 ≤ r) {J J' : Finset (Fin n)} (hJ : J' ⊆ J)
    (u : Fin n → ℝ) {k k' j j' : ℤ} (hkk : k ≤ k') (hjj : j ≤ j') (hkj : k ≤ j) (hkj' : k' ≤ j')
    (s t : Fin n → ℝ) : chopDistSq r J' u k' j' s t ≤ chopDistSq r J u k j s t :=
  (chopDistSq_mono hJ r u k' j' s t).trans <|
    (chopDistSq_anti_left hr J u hkk hkj' s t).trans (chopDistSq_anti_right hr J u hkj hjj s t)

/-- **Proposition 4.5** of [BL14] (p. 1186) for the diameters:
`Δ(T, J', u, k', j') ≤ Δ(T, J, u, k, j)`. -/
theorem chopDiam_anti {r : ℕ} (hr : 1 ≤ r) (T : Set (Fin n → ℝ)) {J J' : Finset (Fin n)}
    (hJ : J' ⊆ J) (u : Fin n → ℝ) {k k' j j' : ℤ} (hkk : k ≤ k') (hjj : j ≤ j') (hkj : k ≤ j)
    (hkj' : k' ≤ j') : chopDiam r T J' u k' j' ≤ chopDiam r T J u k j := by
  unfold chopDiam
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
    (chopDistSq_anti hr hJ u hkk hjj hkj hkj' s t))) ?_
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ T) ↦ ⨆ t ∈ T,
    ENNReal.ofReal √(chopDistSq r J u k j s t)) s hs
    (le_iSup₂_of_le (f := fun t (_ : t ∈ T) ↦ ENNReal.ofReal √(chopDistSq r J u k j s t)) t ht
      le_rfl)

/-- `F(·, J, u, k, j)` is monotone in the set. -/
theorem chopFunctional_mono_set (r : ℕ) {S T : Set (Fin n → ℝ)} (h : S ⊆ T)
    (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ) :
    chopFunctional r S J u k j ≤ chopFunctional r T J u k j := by
  rw [chopFunctional_eq_signExpSup, chopFunctional_eq_signExpSup]
  exact signExpSup_mono _ h

/-- `Δ(·, J, u, k, j)` is monotone in the set. -/
theorem chopDiam_mono_set (r : ℕ) {S T : Set (Fin n → ℝ)} (h : S ⊆ T)
    (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ) :
    chopDiam r S J u k j ≤ chopDiam r T J u k j := by
  rw [chopDiam_eq_signDiam, chopDiam_eq_signDiam]
  exact signDiam_mono _ h

end Grid

end EmpiricalProcess.BednorzLatala
