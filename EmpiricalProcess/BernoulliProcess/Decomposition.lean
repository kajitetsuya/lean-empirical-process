/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.ChoppedProcess
import EmpiricalProcess.BernoulliProcess.SudakovMinoration

/-!
# Decomposition lemmas: Propositions 5.1 and 5.2 of Bednorz and Latała

Section 5 ("Decomposition lemmas", pp. 1186–1189) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

in the setting of `EmpiricalProcess.BernoulliProcess.Basic` (index set `I = Fin n`).

A process `Y_t = ∑_{p ∈ ι} c_p(t) ε_p` with finitely many signs is the Bernoulli process of the
vectors `(c_p(t))_p ∈ ℝ^{|ι|}` (`signExpSup_eq_bernoulliB`, `lTwoDist_signEmbed`), so the
decomposition results of Section 2 (Corollary 2.9 and Proposition 2.10, proved unconditionally
in `EmpiricalProcess.BernoulliProcess.SudakovMinoration`) apply to it. Proposition 5.1 is Corollary
2.9 for the chopped process `X_t(J, u, k, j)`; Proposition 5.2 is Proposition 2.10 for the chopped
process of the family `𝒢'` that refines the grids `G(uᵢ, k, j + 1)` by the grids
`G(u'ᵢ, j + 2, j + 2)`.

## Main declarations

* `signEmbed`, `signExpSup_eq_bernoulliB`, `signDiam_eq_lTwoDiam`: the bridge to `b` and `Δ₂`.
* `exists_cover_signExpSup_add_le`: Corollary 2.9 for processes with finitely many signs.
* `exists_cover_chopFunctional_add_le`: **Proposition 5.1** (p. 1187), with
  `L₆ = max(2, 2 · 20000 · (2 √8 + 2))` (`coverDiamConst`).
* `windowChain`: the family `𝒢'` of the proof of Proposition 5.2, refining `G(uᵢ, k, j + 1)`
  with 9 (possibly degenerate) pieces in each piece; `windowIdx`, `windowGridIdx`: the pieces of
  the windows `G(u'ᵢ, j + 2, j + 2)` as pieces of `𝒢'` and of `G(uᵢ, k, j + 2)`;
  `window_inside`: these windows lie in `G(uᵢ, k, j + 2)` when `|uᵢ − u'ᵢ| ≤ 2 r^{−k}`.
* `exists_cover_chopFunctional_window`: **Proposition 5.2** (p. 1187), with
  `L₈ = 288 · 20000 · max(4 √8 + 1, 1/20000)` (`windowSepConst`) and `L₉ = 288 · 20000`.
* `chopDiam_window_le`: `Δ(T, J', u', j + 2, j + 2) ≤ Δ(T, J, u, k, j + 2)` (p. 1189).
* `exists_cover_chopFunctional_decomp`: **Corollary 5.3** (pp. 1188–1189), with
  `r₀ = L₆ L₈`, `L₁₀ = L₆ L₈`, `L₁₁ = √2 L₆ L₈ / √(log 2)`, `L₁₂ = √2 L₉ / √(log 2)`.

All results are unconditional: Corollary 2.9 and Proposition 2.10 are used in the forms proved
from Theorems 2.5 and 2.7 (`bernoulliMinorationBound`, `bernoulliConcentration`,
`bernoulliSudakovMinoration`).

## Deviations from [BL14]

* The conclusions are written additively in `ℝ≥0∞`, e.g.
  `F(D, J, u, k, j) + σ √log m ≤ F(T, J, u, k, j)`. The sets `D` are nonempty, as in
  Proposition 5.1 and Corollary 2.9 of the paper.
* The empty set `D` is excluded in (C1) of Corollary 5.3, as in Proposition 5.1 and
  Corollary 2.9; the paper's statement of (C1) (p. 1189) leaves this implicit. It is a
  convention gap rather than an error: the paper does not define `F(∅)`, and with
  `E sup_∅ = −∞` (C1) holds trivially, while with the library's convention `F(∅) = 0` the
  inequality would fail for `D = ∅`.
* Proposition 5.2 is proved for `r ≥ 2` (the paper: `r ≥ 4`) and `c > 0`, and allows `T = ∅`.
  The family `𝒢'` (`Gᵢ ∪ G(u'ᵢ, j + 2, j + 2)` for `i ∈ J'`) is written with exactly 9 pieces
  in each piece of `G(uᵢ, k, j + 1)`, some of them degenerate; this is the bound `q = 9` of
  Proposition 4.3(ii) used in the paper.
* Corollary 5.3 gives sets that cover `T` instead of a partition (each condition passes to
  subsets), `u'` need not lie in `T`, and (C2b) is stated with `F(T, J, u, k, j + 1)`; the bound
  by `F(T, J, u, k, j)` follows from Proposition 4.5 (`chopFunctional_anti_right`).
* The constants are explicit.
-/

namespace EmpiricalProcess.BernoulliProcess

open Finset
open scoped ENNReal

/-! ### Processes with finitely many signs as Bernoulli processes -/

section Embed

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector `(c_p(t))_p ∈ ℝ^{|ι|}`, with the coordinates relabelled by `Fin |ι|`. -/
noncomputable def signEmbed (c : ι → τ → ℝ) (t : τ) : Fin (Fintype.card ι) → ℝ :=
  fun q ↦ c ((Fintype.equivFin ι).symm q) t

theorem signSupAvg_eq_finSupMean [DecidableEq τ] (c : ι → τ → ℝ) {F : Finset τ}
    (hF : F.Nonempty) :
    signSupAvg c F hF =
      finSupMean (rademacherMeasure (Fintype.card ι)) bernoulliProc (F.image (signEmbed c)) := by
  rw [← signSupAvg_comp_equiv (Fintype.equivFin ι).symm c hF, finSupMean_rad_eq (hF.image _)]
  unfold signSupAvg fintypeAvg
  congr 1
  · simp
  · refine sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sup'_image]
    rfl

omit [DecidableEq ι] in
theorem lTwoDist_signEmbed (c : ι → τ → ℝ) (s t : τ) :
    lTwoDist (signEmbed c s) (signEmbed c t) = √(signDistSq c s t) := by
  unfold lTwoDist signEmbed signDistSq
  congr 1
  rw [← Equiv.sum_comp (Fintype.equivFin ι).symm (fun p ↦ (c p t - c p s) ^ 2)]
  refine sum_congr rfl fun q _ ↦ ?_
  ring

omit [DecidableEq ι] in
theorem signDiam_eq_lTwoDiam (c : ι → τ → ℝ) (A : Set τ) :
    signDiam c A = lTwoDiam (signEmbed c '' A) := by
  unfold signDiam lTwoDiam
  rw [iSup_image]
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ ?_
  rw [iSup_image]
  refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
  rw [lTwoDist_signEmbed]

/-- `E sup_{t ∈ T} ∑_p c_p(t) ε_p = b({(c_p(t))_p : t ∈ T})`. -/
theorem signExpSup_eq_bernoulliB (c : ι → τ → ℝ) (T : Set τ) :
    signExpSup c T = bernoulliB (signEmbed c '' T) := by
  classical
  apply le_antisymm
  · refine iSup₂_le fun F hFT ↦ iSup_le fun hF ↦ ?_
    rw [signSupAvg_eq_finSupMean c hF]
    refine le_iSup₂_of_le (f := fun (G : Finset (Fin (Fintype.card ι) → ℝ))
      (_ : (G : Set (Fin (Fintype.card ι) → ℝ)) ⊆ signEmbed c '' T) ↦
      ENNReal.ofReal (finSupMean (rademacherMeasure (Fintype.card ι)) bernoulliProc G))
      (F.image (signEmbed c)) ?_ le_rfl
    rw [coe_image]
    exact Set.image_mono hFT
  · refine iSup₂_le fun G hG ↦ ?_
    by_cases hGne : G.Nonempty
    · have : Nonempty τ := by
        obtain ⟨x, hx⟩ := hGne
        obtain ⟨t, _, _⟩ := hG hx
        exact ⟨t⟩
      set F := G.image (Function.invFunOn (signEmbed c) T) with hFdef
      have hFT : (F : Set τ) ⊆ T := by
        intro x hx
        rw [hFdef, coe_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact Function.invFunOn_mem (hG hy)
      have hFG : F.image (signEmbed c) = G := by
        rw [hFdef, image_image]
        conv_rhs => rw [← image_id (s := G)]
        refine image_congr fun y hy ↦ ?_
        exact Function.invFunOn_eq (hG hy)
      have hF : F.Nonempty := hGne.image _
      rw [← hFG, ← signSupAvg_eq_finSupMean c hF]
      exact le_iSup₂_of_le (f := fun (F : Finset τ) (_ : (F : Set τ) ⊆ T) ↦
        ⨆ hF : F.Nonempty, ENNReal.ofReal (signSupAvg c F hF)) F hFT (le_iSup_of_le hF le_rfl)
    · simp [finSupMean, hGne]

/-- Corollary 2.9 of [BL14] (p. 1177) for processes with finitely many signs: if `|c_p(t)| ≤ b`
on `T` and `b √log m ≤ σ` (`m ≥ 1`), there are `C₁, …, C_{m−1} ⊆ T` with diameters at most
`L₆ σ`, `L₆ = max(2, 2 · 20000 · (2 √8 + 2))`, such that every nonempty
`D ⊆ T \ ⋃ₗ Cₗ` of diameter at most `σ` has `E sup_D Y + σ √log m ≤ E sup_T Y`. -/
theorem exists_cover_signExpSup_add_le (c : ι → τ → ℝ) {T : Set τ} {m : ℕ} (hm : 0 < m)
    {b σ : ℝ} (hb : ∀ t ∈ T, ∀ p, |c p t| ≤ b) (hbσ : b * √(Real.log m) ≤ σ) :
    ∃ C : Fin (m - 1) → Set τ, (∀ l, C l ⊆ T) ∧
      (∀ l, signDiam c (C l) ≤
        ENNReal.ofReal (max 2 (2 * 20000 * (2 * √8 + 2)) * σ)) ∧
      ∀ D ⊆ T \ ⋃ l, C l, D.Nonempty → signDiam c D ≤ ENNReal.ofReal σ →
        signExpSup c D + ENNReal.ofReal (σ * √(Real.log m)) ≤ signExpSup c T := by
  have hb' : ∀ x ∈ signEmbed c '' T, ∀ q, |x q| ≤ b := by
    rintro _ ⟨t, ht, rfl⟩ q
    exact hb t ht _
  obtain ⟨C, hCT, hCdiam, hC⟩ := exists_cover_bernoulliB_add_le bernoulliMinorationBound
    (by norm_num) (by positivity) hm hb' hbσ
  refine ⟨fun l ↦ T ∩ signEmbed c ⁻¹' C l, fun l ↦ Set.inter_subset_left, fun l ↦ ?_, ?_⟩
  · rw [signDiam_eq_lTwoDiam]
    refine le_trans ?_ (hCdiam l)
    unfold lTwoDiam
    refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_
    have hs' : s ∈ C l := by obtain ⟨x, hx, rfl⟩ := hs; exact hx.2
    have ht' : t ∈ C l := by obtain ⟨x, hx, rfl⟩ := ht; exact hx.2
    exact le_iSup₂_of_le (f := fun s (_ : s ∈ C l) ↦ ⨆ t ∈ C l, ENNReal.ofReal (lTwoDist s t))
      s hs' (le_iSup₂_of_le (f := fun t (_ : t ∈ C l) ↦ ENNReal.ofReal (lTwoDist s t)) t ht'
        le_rfl)
  · intro D hD hDne hDdiam
    rw [signExpSup_eq_bernoulliB, signExpSup_eq_bernoulliB]
    refine hC _ ?_ (hDne.image _) (by rwa [← signDiam_eq_lTwoDiam])
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨htT, htC⟩ := hD ht
    refine ⟨⟨t, htT, rfl⟩, ?_⟩
    simp only [Set.mem_iUnion, not_exists] at htC ⊢
    intro l hl
    exact htC l ⟨htT, hl⟩

end Embed

/-! ### Proposition 5.1 -/

theorem abs_chop_sub_le_sub {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |chop a b x - chop a b y| ≤ b - a := by
  rw [chop_sub_chop]
  have h1 : a ≤ min b (max x a) := le_min hab (le_max_right _ _)
  have h2 : a ≤ min b (max y a) := le_min hab (le_max_right _ _)
  have h3 := min_le_left b (max x a)
  have h4 := min_le_left b (max y a)
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem abs_chop_le_sub {a b : ℝ} (hab : a ≤ b) (x : ℝ) : |chop a b x| ≤ b - a := by
  simpa [chop_zero] using abs_chop_sub_le_sub hab x 0

variable {n : ℕ}

/-- The coefficients of `X_t(J, u, k, j)` are bounded by the mesh `r^{−j}`. -/
theorem abs_chopCoef_le (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ) (i : Fin n)
    (l : Fin (chopCount r k j)) (t : Fin n → ℝ) :
    |chopCoef r J u k j i l t| ≤ (r : ℝ) ^ (-j) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) ^ (-j) := zpow_nonneg (Nat.cast_nonneg r) _
  unfold chopCoef
  split_ifs
  · refine (abs_chop_le_sub ?_ _).trans (le_of_eq (by ring))
    nlinarith
  · simpa using hr0

/-- **Proposition 5.1** of [BL14] (p. 1187), from Corollary 2.9: if `r^{−j} √log m ≤ σ`
(`m ≥ 1`), there are `C₁, …, C_{m−1} ⊆ T` with `Δ(Cₗ, J, u, k, j) ≤ L₆ σ`,
`L₆ = max(2, 2 · 20000 · (2 √8 + 2))`, such that every nonempty `D ⊆ T \ ⋃ₗ Cₗ` with
`Δ(D, J, u, k, j) ≤ σ` has `F(D, J, u, k, j) + σ √log m ≤ F(T, J, u, k, j)`. No relation
between `j` and `k` is needed. Non-vacuity: for `m ≥ 2` and `σ = r^{−j} √log m > 0` the
hypotheses hold for every `T`, and the conclusion is a nontrivial decrease of `F` on the
nonempty sets `D` of small diameter outside the `Cₗ`. -/
theorem exists_cover_chopFunctional_add_le (r : ℕ) (T : Set (Fin n → ℝ)) (J : Finset (Fin n))
    (u : Fin n → ℝ) (k j : ℤ) {m : ℕ} (hm : 0 < m) {σ : ℝ}
    (hσ : (r : ℝ) ^ (-j) * √(Real.log m) ≤ σ) :
    ∃ C : Fin (m - 1) → Set (Fin n → ℝ), (∀ l, C l ⊆ T) ∧
      (∀ l, chopDiam r (C l) J u k j ≤
        ENNReal.ofReal (max 2 (2 * 20000 * (2 * √8 + 2)) * σ)) ∧
      ∀ D ⊆ T \ ⋃ l, C l, D.Nonempty → chopDiam r D J u k j ≤ ENNReal.ofReal σ →
        chopFunctional r D J u k j + ENNReal.ofReal (σ * √(Real.log m)) ≤
          chopFunctional r T J u k j := by
  simp only [chopDiam_eq_signDiam, chopFunctional_eq_signExpSup]
  exact exists_cover_signExpSup_add_le _ hm (fun t _ p ↦ abs_chopCoef_le r J u k j p.1 p.2 t) hσ


/-! ### The family `𝒢'` of Proposition 5.2 -/

/-- One block of the integer chain of the family `𝒢'` of the proof of Proposition 5.2 of
[BL14] (p. 1187), in units of `r^{−j−2}`: the piece `[A, A + r]`, `A = A₀ + L r`, of the coarse
grid is cut at the points `α ≤ α + 1 ≤ ⋯ ≤ β` of the window `[P, P + 7]` that lie in it
(`α`, `β` are `P`, `P + 7` clamped to `[A, A + r]`), giving 9 pieces, some of them degenerate.
Without a window (`win = false`) the piece is not cut. -/
def windowBlock (r : ℕ) (A0 P : ℤ) (win : Bool) (L q : ℕ) : ℤ :=
  if q = 0 then A0 + L * r
  else if win then
    min (max (A0 + L * r) (min (A0 + L * r + r) (P + 7)))
      (max (A0 + L * r) (min (A0 + L * r + r) P) + ((q : ℤ) - 1))
  else A0 + L * r + r

/-- The integer chain of `𝒢'` for one coordinate: point `9 L + q` is `windowBlock L q`. -/
def windowChainInt (r : ℕ) (A0 P : ℤ) (win : Bool) (m : ℕ) : ℤ :=
  windowBlock r A0 P win (m / 9) (m % 9)

theorem windowBlock_ge (r : ℕ) (A0 P : ℤ) (win : Bool) (L q : ℕ) :
    A0 + L * r ≤ windowBlock r A0 P win L q := by
  unfold windowBlock
  simp only [min_def, max_def]
  split_ifs <;> omega

theorem windowBlock_le (r : ℕ) (A0 P : ℤ) (win : Bool) (L q : ℕ) :
    windowBlock r A0 P win L q ≤ A0 + L * r + r := by
  unfold windowBlock
  simp only [min_def, max_def]
  split_ifs <;> omega

theorem windowBlock_succ_le (r : ℕ) (A0 P : ℤ) (win : Bool) (L q : ℕ) :
    windowBlock r A0 P win L q ≤ windowBlock r A0 P win L (q + 1) := by
  have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  unfold windowBlock
  simp only [Nat.succ_ne_zero q, ite_false]
  by_cases hq0 : q = 0
  · subst hq0
    simp only [ite_true]
    cases win
    · simp only [Bool.false_eq_true, ite_false]; linarith
    · simp only [ite_true, zero_add, Nat.cast_one, sub_self, add_zero]
      exact le_min (le_max_left _ _) (le_max_left _ _)
  · simp only [hq0, ite_false]
    cases win
    · simp
    · simp only [ite_true]
      exact min_le_min_left _ (by push_cast; linarith)

theorem windowChainInt_succ (r : ℕ) (A0 P : ℤ) (win : Bool) (m : ℕ) :
    windowChainInt r A0 P win m ≤ windowChainInt r A0 P win (m + 1) ∧
      windowChainInt r A0 P win (m + 1) ≤ windowChainInt r A0 P win m + r := by
  unfold windowChainInt
  have hA := windowBlock_ge r A0 P win (m / 9) (m % 9)
  rcases Nat.lt_or_ge (m % 9) 8 with h | h
  · have h1 : (m + 1) / 9 = m / 9 := by omega
    have h2 : (m + 1) % 9 = m % 9 + 1 := by omega
    rw [h1, h2]
    have hB := windowBlock_le r A0 P win (m / 9) (m % 9 + 1)
    exact ⟨windowBlock_succ_le r A0 P win _ _, by linarith⟩
  · have h1 : (m + 1) / 9 = m / 9 + 1 := by omega
    have h2 : (m + 1) % 9 = 0 := by omega
    rw [h1, h2]
    have hB := windowBlock_le r A0 P win (m / 9) (m % 9)
    have e : windowBlock r A0 P win (m / 9 + 1) 0 = A0 + (m / 9 : ℕ) * r + r := by
      unfold windowBlock; push_cast; ring
    rw [e]
    constructor <;> linarith

theorem windowChainInt_mul (r : ℕ) (A0 P : ℤ) (win : Bool) (l : ℕ) :
    windowChainInt r A0 P win (9 * l) = A0 + l * r := by
  unfold windowChainInt windowBlock
  rw [show 9 * l / 9 = l by omega, show 9 * l % 9 = 0 by omega]
  simp

/-- The position in the chain of `𝒢'` of the window piece `[P + l, P + l + 1]`. -/
def windowPos (r : ℕ) (A0 P : ℤ) (l : ℕ) : ℕ :=
  9 * ((P + l - A0) / r).toNat + (1 + (P + l) - max (A0 + ((P + l - A0) / r).toNat * r) P).toNat

theorem windowPos_spec {r : ℕ} (hr : 1 ≤ r) {A0 P : ℤ} (hAP : A0 ≤ P) {l : ℕ} (hl : l ≤ 6) :
    windowChainInt r A0 P true (windowPos r A0 P l) = P + l ∧
      windowChainInt r A0 P true (windowPos r A0 P l + 1) = P + l + 1 ∧
      ((windowPos r A0 P l / 9 : ℕ) : ℤ) * r ≤ P + l - A0 := by
  have hr0 : (0 : ℤ) < r := by exact_mod_cast hr
  set d := P + l - A0 with hd
  have hd0 : 0 ≤ d := by omega
  set L' := d / r with hL'
  have hL0 : 0 ≤ L' := Int.ediv_nonneg hd0 hr0.le
  have hL1 : L' * r ≤ d := Int.ediv_mul_le d hr0.ne'
  have hL2 : d < (L' + 1) * r := Int.lt_ediv_add_one_mul_self d hr0
  rw [add_mul, one_mul] at hL2
  have hLc : ((L'.toNat : ℕ) : ℤ) = L' := Int.toNat_of_nonneg hL0
  set q := (1 + (P + l) - max (A0 + ((L'.toNat : ℕ) : ℤ) * r) P).toNat with hq
  have hqc : (q : ℤ) = 1 + (P + l) - max (A0 + L' * r) P := by
    rw [hq, hLc, Int.toNat_of_nonneg (by omega)]
  have hq1 : 1 ≤ q := by omega
  have hq7 : q ≤ 7 := by omega
  have hpos : windowPos r A0 P l = 9 * L'.toNat + q := by
    unfold windowPos; rw [← hd, ← hL']
  rw [hpos]
  unfold windowChainInt windowBlock
  rw [show (9 * L'.toNat + q) / 9 = L'.toNat by omega, show (9 * L'.toNat + q) % 9 = q by omega,
    show (9 * L'.toNat + q + 1) / 9 = L'.toNat by omega,
    show (9 * L'.toNat + q + 1) % 9 = q + 1 by omega, hLc]
  simp only [show q ≠ 0 by omega, show q + 1 ≠ 0 by omega, ite_false, ite_true]
  push_cast
  simp only [min_def, max_def]
  refine ⟨?_, ?_, by omega⟩ <;> split_ifs <;> omega


theorem windowChainInt_mono (r : ℕ) (A0 P : ℤ) (win : Bool) :
    Monotone (windowChainInt r A0 P win) :=
  monotone_nat_of_le_succ fun m ↦ (windowChainInt_succ r A0 P win m).1

theorem gridLo_add_two {r : ℕ} {k j : ℤ} (hkj : k ≤ j + 1) (x : ℝ) :
    gridLo r k (j + 2) x = gridLo r k (j + 1) x * r := by
  unfold gridLo
  rw [mul_assoc, ← pow_succ]
  congr 2
  omega

/-- The chains of the family `𝒢'` of the proof of Proposition 5.2 ([BL14], p. 1187):
`G'ᵢ = G(uᵢ, k, j + 1) ∪ G(u'ᵢ, j + 2, j + 2)` for `i ∈ J'` and `G'ᵢ = G(uᵢ, k, j + 1)` for
`i ∈ J \ J'`, written with 9 pieces (some of them degenerate) in each piece of
`G(uᵢ, k, j + 1)`. -/
noncomputable def windowChain (r : ℕ) (J J' : Finset (Fin n)) (u u' : Fin n → ℝ) (k j : ℤ)
    (i : Fin n) (m : ℕ) : ℝ :=
  if i ∈ J then
    (windowChainInt r (gridLo r k (j + 2) (u i)) (gridLo r (j + 2) (j + 2) (u' i))
      (decide (i ∈ J')) m : ℝ) * (r : ℝ) ^ (-(j + 2))
  else 0

theorem windowChain_mono (r : ℕ) (J J' : Finset (Fin n)) (u u' : Fin n → ℝ) (k j : ℤ)
    (i : Fin n) : Monotone (windowChain r J J' u u' k j i) := by
  intro a b hab
  unfold windowChain
  split_ifs
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast windowChainInt_mono _ _ _ _ hab)
      (zpow_nonneg (Nat.cast_nonneg r) _)
  · exact le_rfl

theorem zpow_mul_self_eq {r : ℕ} (hr : 1 ≤ r) (j : ℤ) :
    (r : ℝ) * (r : ℝ) ^ (-(j + 2)) = (r : ℝ) ^ (-(j + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← zpow_one_add₀ hr0.ne']
  congr 1
  ring

/-- `𝒢'` refines `G(·, k, j + 1)` with 9 pieces in each piece. -/
theorem windowChain_refine {r : ℕ} (hr : 1 ≤ r) (J J' : Finset (Fin n)) (u u' : Fin n → ℝ)
    {k j : ℤ} (hkj : k ≤ j + 1) (i : Fin n) (l : ℕ) :
    windowChain r J J' u u' k j i (9 * l) = gridChain r J u k (j + 1) i l := by
  unfold windowChain gridChain
  split_ifs
  · rw [windowChainInt_mul, gridLo_add_two hkj, ← zpow_mul_self_eq hr]
    push_cast
    ring
  · rfl

/-- The pieces of `𝒢'` have length at most `r^{−j−1}`. -/
theorem windowChain_succ_sub_le {r : ℕ} (hr : 1 ≤ r) (J J' : Finset (Fin n))
    (u u' : Fin n → ℝ) (k j : ℤ) (i : Fin n) (m : ℕ) :
    windowChain r J J' u u' k j i (m + 1) - windowChain r J J' u u' k j i m ≤
      (r : ℝ) ^ (-(j + 1)) := by
  have hpos : (0 : ℝ) ≤ (r : ℝ) ^ (-(j + 1)) := zpow_nonneg (Nat.cast_nonneg r) _
  unfold windowChain
  split_ifs
  · rw [← sub_mul, ← zpow_mul_self_eq hr]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (Nat.cast_nonneg r) _)
    have := (windowChainInt_succ r (gridLo r k (j + 2) (u i)) (gridLo r (j + 2) (j + 2) (u' i))
      (decide (i ∈ J')) m).2
    have h : ((windowChainInt r (gridLo r k (j + 2) (u i)) (gridLo r (j + 2) (j + 2) (u' i))
        (decide (i ∈ J')) (m + 1) : ℤ) : ℝ) ≤
        (windowChainInt r (gridLo r k (j + 2) (u i)) (gridLo r (j + 2) (j + 2) (u' i))
        (decide (i ∈ J')) m : ℝ) + r := by exact_mod_cast this
    linarith
  · simpa using hpos

theorem abs_chainCoef_windowChain_sub_le {r : ℕ} (hr : 1 ≤ r) (J J' : Finset (Fin n))
    (u u' : Fin n → ℝ) (k j : ℤ) (M : ℕ) (p : Fin n × Fin M) (s t : Fin n → ℝ) :
    |chainCoef (windowChain r J J' u u' k j) M p s - chainCoef (windowChain r J J' u u' k j) M p t|
      ≤ (r : ℝ) ^ (-(j + 1)) := by
  unfold chainCoef
  refine (abs_chop_sub_le_sub (windowChain_mono r J J' u u' k j p.1 (Nat.le_succ _)) _ _).trans ?_
  exact windowChain_succ_sub_le hr J J' u u' k j p.1 p.2

/-- The window `G(x', j + 2, j + 2)` lies inside `G(x, k, j + 2)` when `|x − x'| ≤ 2 r^{−k}`
([BL14], p. 1187), in units of `r^{−j−2}`. -/
theorem window_inside {r : ℕ} (hr : 2 ≤ r) {k j : ℤ} (hkj : k ≤ j) {x x' : ℝ}
    (h : |x - x'| ≤ 2 * (r : ℝ) ^ (-k)) :
    gridLo r k (j + 2) x ≤ gridLo r (j + 2) (j + 2) x' ∧
      gridLo r (j + 2) (j + 2) x' + 7 ≤ gridLo r k (j + 2) x + chopCount r k (j + 1) * r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set e := (j + 2 - k).toNat with he
  have he2 : 2 ≤ e := by omega
  have hcount : (chopCount r k (j + 1) * r : ℤ) = 7 * (r : ℤ) ^ e := by
    unfold chopCount
    push_cast
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega
  have hlo : gridLo r k (j + 2) x = (⌈(r : ℝ) ^ k * x⌉ - 4) * (r : ℤ) ^ e := by
    unfold gridLo gridIdx; rfl
  have hlo' : gridLo r (j + 2) (j + 2) x' = ⌈(r : ℝ) ^ (j + 2) * x'⌉ - 4 := by
    unfold gridLo gridIdx; simp
  set R : ℝ := (r : ℝ) ^ e with hR
  have hR4 : (4 : ℝ) ≤ R := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      _ ≤ (r : ℝ) ^ e := pow_le_pow_right₀ (by linarith) he2
  have hpow : (r : ℝ) ^ (j + 2) = R * (r : ℝ) ^ k := by
    rw [hR, ← zpow_natCast, ← zpow_add₀ hr0.ne', he, Int.toNat_of_nonneg (by omega)]
    ring_nf
  have hpowk : (r : ℝ) ^ (j + 2) * (r : ℝ) ^ (-k) = R := by
    rw [hpow, mul_assoc, ← zpow_add₀ hr0.ne']; simp
  set y := (r : ℝ) ^ k * x with hy
  set y' := (r : ℝ) ^ (j + 2) * x' with hy'
  have hdiff : |y' - R * y| ≤ 2 * R := by
    have : y' - R * y = (r : ℝ) ^ (j + 2) * (x' - x) := by rw [hy, hy', hpow]; ring
    rw [this, abs_mul, abs_of_pos (zpow_pos hr0 _), abs_sub_comm]
    calc (r : ℝ) ^ (j + 2) * |x - x'| ≤ (r : ℝ) ^ (j + 2) * (2 * (r : ℝ) ^ (-k)) :=
          mul_le_mul_of_nonneg_left h (zpow_nonneg hr0.le _)
      _ = 2 * R := by rw [← hpowk]; ring
  rw [abs_le] at hdiff
  have hc1 : (⌈y⌉ : ℝ) < y + 1 := Int.ceil_lt_add_one y
  have hc2 : y ≤ (⌈y⌉ : ℝ) := Int.le_ceil y
  have hc3 : (⌈y'⌉ : ℝ) < y' + 1 := Int.ceil_lt_add_one y'
  have hc4 : y' ≤ (⌈y'⌉ : ℝ) := Int.le_ceil y'
  rw [hlo, hlo', hcount]
  constructor
  · have : ((⌈y⌉ : ℝ) - 4) * R < (⌈y'⌉ : ℝ) - 4 + 1 := by nlinarith
    have : ((⌈y⌉ - 4) * (r : ℤ) ^ e : ℤ) < ⌈y'⌉ - 4 + 1 := by
      have e1 : (((⌈y⌉ - 4) * (r : ℤ) ^ e : ℤ) : ℝ) = ((⌈y⌉ : ℝ) - 4) * R := by
        push_cast; rfl
      exact_mod_cast (e1 ▸ this)
    omega
  · have : (⌈y'⌉ : ℝ) - 4 + 7 < ((⌈y⌉ : ℝ) - 4) * R + 7 * R + 1 := by nlinarith
    have : (⌈y'⌉ - 4 + 7 : ℤ) < (⌈y⌉ - 4) * (r : ℤ) ^ e + 7 * (r : ℤ) ^ e + 1 := by
      have e1 : (((⌈y⌉ - 4) * (r : ℤ) ^ e + 7 * (r : ℤ) ^ e + 1 : ℤ) : ℝ) =
          ((⌈y⌉ : ℝ) - 4) * R + 7 * R + 1 := by push_cast; rfl
      have e2 : (((⌈y'⌉ - 4 + 7 : ℤ)) : ℝ) = (⌈y'⌉ : ℝ) - 4 + 7 := by push_cast; ring
      exact_mod_cast (e1 ▸ e2 ▸ this)
    omega


/-! ### Proposition 5.2 -/

section Injective

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Theorem 2.2 and display (4) of [BL14] combined: if `g : κ → ι` is injective and
`|c'_q(s) − c'_q(t)| ≤ |c_{g(q)}(s) − c_{g(q)}(t)|` on `F`, then
`E max_F ∑ c'_q ε_q ≤ E max_F ∑ c_p ε_p`. -/
theorem signSupAvg_le_of_injective_of_abs_sub_le {F : Finset τ} (hF : F.Nonempty)
    (c : ι → τ → ℝ) (c' : κ → τ → ℝ) (g : κ → ι) (hg : Function.Injective g)
    (h : ∀ q, ∀ s ∈ F, ∀ t ∈ F, |c' q s - c' q t| ≤ |c (g q) s - c (g q) t|) :
    signSupAvg c' F hF ≤ signSupAvg c F hF :=
  (signSupAvg_le_of_abs_sub_le hF (fun q ↦ c (g q)) c' h).trans
    (signSupAvg_le_of_injective hF c g hg)

omit [DecidableEq κ] in
/-- The distance analogue of `signSupAvg_le_of_injective_of_abs_sub_le`. -/
theorem signDistSq_le_of_injective_of_abs_sub_le (c : ι → τ → ℝ) (c' : κ → τ → ℝ)
    (g : κ → ι) (hg : Function.Injective g) {s t : τ}
    (h : ∀ q, |c' q s - c' q t| ≤ |c (g q) s - c (g q) t|) :
    signDistSq c' s t ≤ signDistSq c s t :=
  (signDistSq_le_of_abs_sub_le (fun q ↦ c (g q)) c' h).trans
    (signDistSq_le_of_injective c g hg s t)

omit [DecidableEq κ] in
/-- The distance of the process restricted to the coordinates `g(S)` is at most the distance of
a process `c'` that agrees with `c ∘ g` on `S`. -/
theorem signDistSq_restrict_image_le (c : ι → τ → ℝ) (c' : κ → τ → ℝ)
    (g : κ → ι) (hg : Function.Injective g) (S : Finset κ) (hcoef : ∀ q ∈ S, c (g q) = c' q)
    (s t : τ) :
    signDistSq (fun p t ↦ if p ∈ S.image g then c p t else 0) s t ≤ signDistSq c' s t := by
  unfold signDistSq
  have e : ∀ p, ((if p ∈ S.image g then c p t else 0) -
      (if p ∈ S.image g then c p s else 0)) ^ 2 =
      if p ∈ S.image g then (c p t - c p s) ^ 2 else 0 := by
    intro p; split_ifs <;> simp
  rw [sum_congr rfl fun p _ ↦ e p, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_image fun a _ b _ h ↦ hg h]
  calc ∑ q ∈ S, (c (g q) t - c (g q) s) ^ 2 = ∑ q ∈ S, (c' q t - c' q s) ^ 2 :=
        sum_congr rfl fun q hq ↦ by rw [hcoef q hq]
    _ ≤ ∑ q, (c' q t - c' q s) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _

end Injective

theorem chopCount_pos {r : ℕ} (hr : 1 ≤ r) (k j : ℤ) : 0 < chopCount r k j :=
  Nat.mul_pos (by norm_num) (pow_pos hr _)

theorem chopCount_self (r : ℕ) (j : ℤ) : chopCount r j j = 7 := by
  simp [chopCount]

/-- The window hypothesis of Proposition 5.2, in units of `r^{−j−2}`: for `i ∈ J'` the window
`G(u'ᵢ, j + 2, j + 2)` lies inside `G(uᵢ, k, j + 2)`. -/
def WindowInside (r : ℕ) (J' : Finset (Fin n)) (u u' : Fin n → ℝ) (k j : ℤ) : Prop :=
  ∀ i ∈ J', gridLo r k (j + 2) (u i) ≤ gridLo r (j + 2) (j + 2) (u' i) ∧
    gridLo r (j + 2) (j + 2) (u' i) + 7 ≤ gridLo r k (j + 2) (u i) + chopCount r k (j + 1) * r

/-- The piece `l` of the window `G(u'ᵢ, j + 2, j + 2)` as a piece of `𝒢'` for `i ∈ J'` (and the
piece `l` of `𝒢'` for `i ∉ J'`). -/
noncomputable def windowIdx {r : ℕ} (hr : 1 ≤ r) (J' : Finset (Fin n)) (u u' : Fin n → ℝ)
    (k j : ℤ) (p : Fin n × Fin (chopCount r (j + 2) (j + 2))) :
    Fin n × Fin (chopCount r k (j + 1) * 9) :=
  (p.1, ⟨(if p.1 ∈ J' then windowPos r (gridLo r k (j + 2) (u p.1))
      (gridLo r (j + 2) (j + 2) (u' p.1)) p.2 else p.2) % (chopCount r k (j + 1) * 9),
    Nat.mod_lt _ (Nat.mul_pos (chopCount_pos hr _ _) (by norm_num))⟩)

theorem windowIdx_val_of_mem {r : ℕ} (hr : 1 ≤ r) {J' : Finset (Fin n)} {u u' : Fin n → ℝ}
    {k j : ℤ} (hW : WindowInside r J' u u' k j) {p : Fin n × Fin (chopCount r (j + 2) (j + 2))}
    (hi : p.1 ∈ J') :
    ((windowIdx hr J' u u' k j p).2 : ℕ) = windowPos r (gridLo r k (j + 2) (u p.1))
      (gridLo r (j + 2) (j + 2) (u' p.1)) p.2 := by
  have hl : (p.2 : ℕ) ≤ 6 := by
    have := p.2.2; have := chopCount_self r (j + 2); omega
  obtain ⟨h1, h2⟩ := hW p.1 hi
  have hs := (windowPos_spec hr h1 hl).2.2
  unfold windowIdx
  simp only [hi, ite_true]
  apply Nat.mod_eq_of_lt
  set m := windowPos r (gridLo r k (j + 2) (u p.1)) (gridLo r (j + 2) (j + 2) (u' p.1)) p.2
  have hr0 : (0 : ℤ) < r := by exact_mod_cast hr
  have h3 : ((m / 9 : ℕ) : ℤ) * r < (chopCount r k (j + 1) : ℤ) * r := by
    have : ((p.2 : ℕ) : ℤ) ≤ 6 := by exact_mod_cast hl
    linarith
  have h4 : m / 9 < chopCount r k (j + 1) := by
    exact_mod_cast lt_of_mul_lt_mul_right h3 hr0.le
  omega

theorem windowIdx_injective {r : ℕ} (hr : 1 ≤ r) {J' : Finset (Fin n)} {u u' : Fin n → ℝ}
    {k j : ℤ} (hW : WindowInside r J' u u' k j) :
    Function.Injective (windowIdx hr J' u u' k j) := by
  intro p q h
  have h1 : p.1 = q.1 := by have := congrArg Prod.fst h; exact this
  have h2 : ((windowIdx hr J' u u' k j p).2 : ℕ) = ((windowIdx hr J' u u' k j q).2 : ℕ) := by
    rw [h]
  refine Prod.ext h1 (Fin.ext ?_)
  have hp6 : (p.2 : ℕ) ≤ 6 := by have := p.2.2; have := chopCount_self r (j + 2); omega
  have hq6 : (q.2 : ℕ) ≤ 6 := by have := q.2.2; have := chopCount_self r (j + 2); omega
  by_cases hi : p.1 ∈ J'
  · have hi' : q.1 ∈ J' := h1 ▸ hi
    rw [windowIdx_val_of_mem hr hW hi, windowIdx_val_of_mem hr hW hi', h1] at h2
    obtain ⟨hA, _⟩ := hW q.1 hi'
    have e1 := (windowPos_spec hr hA hp6).1
    have e2 := (windowPos_spec hr hA hq6).1
    rw [h2] at e1
    have : ((p.2 : ℕ) : ℤ) = q.2 := by linarith
    exact_mod_cast this
  · have hi' : q.1 ∉ J' := h1 ▸ hi
    have hK : 7 ≤ chopCount r k (j + 1) * 9 := by
      have := chopCount_pos hr k (j + 1); omega
    unfold windowIdx at h2
    simp only [hi, hi', ite_false] at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2

/-- On `J'`, the pieces of `𝒢'` given by `windowIdx` are the pieces of the window. -/
theorem chainCoef_windowIdx {r : ℕ} (hr : 1 ≤ r) {J J' : Finset (Fin n)} (hJ' : J' ⊆ J)
    {u u' : Fin n → ℝ} {k j : ℤ} (hW : WindowInside r J' u u' k j)
    {p : Fin n × Fin (chopCount r (j + 2) (j + 2))} (hi : p.1 ∈ J') :
    chainCoef (windowChain r J J' u u' k j) (chopCount r k (j + 1) * 9)
        (windowIdx hr J' u u' k j p) = chopCoef r J' u' (j + 2) (j + 2) p.1 p.2 := by
  have hl : (p.2 : ℕ) ≤ 6 := by
    have := p.2.2; have := chopCount_self r (j + 2); omega
  obtain ⟨hA, _⟩ := hW p.1 hi
  obtain ⟨e1, e2, _⟩ := windowPos_spec hr hA hl
  funext t
  unfold chainCoef chopCoef windowChain
  have hfst : (windowIdx hr J' u u' k j p).1 = p.1 := rfl
  rw [windowIdx_val_of_mem hr hW hi, hfst]
  simp only [hJ' hi, hi, ite_true, decide_true, e1, e2]
  push_cast
  ring_nf

/-- The piece `l` of the window `G(u'ᵢ, j + 2, j + 2)` as a piece of `G(uᵢ, k, j + 2)` for
`i ∈ J'` (and the piece `l` for `i ∉ J'`). -/
noncomputable def windowGridIdx {r : ℕ} (hr : 1 ≤ r) (J' : Finset (Fin n)) (u u' : Fin n → ℝ)
    (k j : ℤ) (p : Fin n × Fin (chopCount r (j + 2) (j + 2))) :
    Fin n × Fin (chopCount r k (j + 2)) :=
  (p.1, ⟨(if p.1 ∈ J' then (gridLo r (j + 2) (j + 2) (u' p.1) + p.2 -
      gridLo r k (j + 2) (u p.1)).toNat else p.2) % chopCount r k (j + 2),
    Nat.mod_lt _ (chopCount_pos hr _ _)⟩)

theorem windowGridIdx_val_of_mem {r : ℕ} (hr : 1 ≤ r) {J' : Finset (Fin n)}
    {u u' : Fin n → ℝ} {k j : ℤ} (hkj : k ≤ j) (hW : WindowInside r J' u u' k j)
    {p : Fin n × Fin (chopCount r (j + 2) (j + 2))} (hi : p.1 ∈ J') :
    (((windowGridIdx hr J' u u' k j p).2 : ℕ) : ℤ) =
      gridLo r (j + 2) (j + 2) (u' p.1) + p.2 - gridLo r k (j + 2) (u p.1) := by
  have hl : (p.2 : ℕ) ≤ 6 := by
    have := p.2.2; have := chopCount_self r (j + 2); omega
  obtain ⟨h1, h2⟩ := hW p.1 hi
  have hc : chopCount r k (j + 2) = chopCount r k (j + 1) * r := by
    rw [chopCount_mul (by omega : k ≤ j + 1) (by omega : j + 1 ≤ j + 2)]
    simp
  have hl' : ((p.2 : ℕ) : ℤ) ≤ 6 := by exact_mod_cast hl
  have hlt : (gridLo r (j + 2) (j + 2) (u' p.1) + p.2 - gridLo r k (j + 2) (u p.1)) <
      (chopCount r k (j + 2) : ℤ) := by
    rw [hc]; push_cast; linarith
  have h0 : 0 ≤ gridLo r (j + 2) (j + 2) (u' p.1) + p.2 - gridLo r k (j + 2) (u p.1) := by
    omega
  unfold windowGridIdx
  simp only [hi, ite_true]
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg h0]

theorem windowGridIdx_injective {r : ℕ} (hr : 1 ≤ r) {J' : Finset (Fin n)}
    {u u' : Fin n → ℝ} {k j : ℤ} (hkj : k ≤ j) (hW : WindowInside r J' u u' k j) :
    Function.Injective (windowGridIdx hr J' u u' k j) := by
  intro p q h
  have h1 : p.1 = q.1 := by have := congrArg Prod.fst h; exact this
  have h2 : (((windowGridIdx hr J' u u' k j p).2 : ℕ) : ℤ) =
      ((windowGridIdx hr J' u u' k j q).2 : ℕ) := by rw [h]
  refine Prod.ext h1 (Fin.ext ?_)
  by_cases hi : p.1 ∈ J'
  · have hi' : q.1 ∈ J' := h1 ▸ hi
    rw [windowGridIdx_val_of_mem hr hkj hW hi, windowGridIdx_val_of_mem hr hkj hW hi', h1] at h2
    have : ((p.2 : ℕ) : ℤ) = q.2 := by linarith
    exact_mod_cast this
  · have hi' : q.1 ∉ J' := h1 ▸ hi
    have hp6 : (p.2 : ℕ) < 7 := by have := p.2.2; have := chopCount_self r (j + 2); omega
    have hq6 : (q.2 : ℕ) < 7 := by have := q.2.2; have := chopCount_self r (j + 2); omega
    have hK : 7 ≤ chopCount r k (j + 2) := by
      unfold chopCount; have := Nat.one_le_pow (j + 2 - k).toNat r hr; omega
    unfold windowGridIdx at h2
    simp only [hi, hi', ite_false] at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    exact_mod_cast h2

theorem chopCoef_windowGridIdx {r : ℕ} (hr : 1 ≤ r) {J J' : Finset (Fin n)} (hJ' : J' ⊆ J)
    {u u' : Fin n → ℝ} {k j : ℤ} (hkj : k ≤ j) (hW : WindowInside r J' u u' k j)
    {p : Fin n × Fin (chopCount r (j + 2) (j + 2))} (hi : p.1 ∈ J') :
    chopCoef r J u k (j + 2) (windowGridIdx hr J' u u' k j p).1
        (windowGridIdx hr J' u u' k j p).2 = chopCoef r J' u' (j + 2) (j + 2) p.1 p.2 := by
  have hv := windowGridIdx_val_of_mem hr hkj hW hi
  have hv' : (((windowGridIdx hr J' u u' k j p).2 : ℕ) : ℝ) =
      (gridLo r (j + 2) (j + 2) (u' p.1) : ℝ) + ((p.2 : ℕ) : ℝ) -
        gridLo r k (j + 2) (u p.1) := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) hv
    push_cast at this
    exact this
  have hfst : (windowGridIdx hr J' u u' k j p).1 = p.1 := rfl
  funext t
  unfold chopCoef
  rw [hfst]
  simp only [hJ' hi, hi, ite_true]
  rw [hv']
  ring_nf


/-- **Proposition 5.2** of [BL14] (p. 1187), from Proposition 2.10 (with `L₃ = 20000`,
`L₇ = max(4 √8 + 1, 1/20000)`): let `r ≥ 2`, `k ≤ j`, `J' ⊆ J` with `|uᵢ − u'ᵢ| ≤ 2 r^{−k}` for
`i ∈ J'`, and `Δ(T, J, u, k, j + 2) ≤ c` with `c > 0`. If `r^{−j−1} √log m ≤ σ` (`m ≥ 1`) and
`L₈ c ≤ σ`, `L₈ = 288 L₃ L₇`, there are `A₁, …, A_m ⊆ T` with `Δ(Aₗ, J, u, k, j + 1) ≤ σ` such
that either `T ⊆ ⋃ₗ Aₗ` or (display (22))
`F(T \ ⋃ₗ Aₗ, J', u', j + 2, j + 2) + σ √log m / L₉ ≤ F(T, J, u, k, j + 1)`, `L₉ = 288 L₃`.

The proof is the paper's: the family `𝒢'` (`windowChain`) refines `G(uᵢ, k, j + 1)` with 9
pieces in each piece, so `E sup X(𝒢') ≤ F(T, J, u, k, j + 1)` (Proposition 4.2(ii)) and
`d(J, u, k, j + 1) ≤ 3 d_{𝒢'}` (Proposition 4.3(ii)); the pieces of the windows
`G(u'ᵢ, j + 2, j + 2)`, `i ∈ J'`, are pieces of `𝒢'` (`windowIdx`) and of `G(uᵢ, k, j + 2)`
(`windowGridIdx`). Proposition 2.10 is applied to the vectors of `𝒢'`-coefficients with
`b = r^{−j−1}`, `λ = 6`, `σ* = σ/6` and the coordinates `J*` of the window pieces.

Deviations: `r ≥ 2` (the paper: `r ≥ 4`), `c > 0`, the constants are explicit, and (22) is
written additively in `ℝ≥0∞`. Non-vacuity: for `T` with small `Δ(T, J, u, k, j + 2)` (e.g. a
single point and any `c > 0`), `m ≥ 2` and `σ = max(r^{−j−1} √log m, L₈ c)` all hypotheses
hold. -/
theorem exists_cover_chopFunctional_window {r : ℕ} (hr : 2 ≤ r) (T : Set (Fin n → ℝ))
    {J J' : Finset (Fin n)} (hJ' : J' ⊆ J) (u u' : Fin n → ℝ) {k j : ℤ} (hkj : k ≤ j)
    (hu : ∀ i ∈ J', |u i - u' i| ≤ 2 * (r : ℝ) ^ (-k)) {m : ℕ} (hm : 0 < m) {c σ : ℝ}
    (hc : 0 < c) (hT : chopDiam r T J u k (j + 2) ≤ ENNReal.ofReal c)
    (hσm : (r : ℝ) ^ (-(j + 1)) * √(Real.log m) ≤ σ)
    (hσc : 288 * 20000 * max (4 * √8 + 1) 20000⁻¹ * c ≤ σ) :
    ∃ A : Fin m → Set (Fin n → ℝ), (∀ l, A l ⊆ T) ∧
      (∀ l, chopDiam r (A l) J u k (j + 1) ≤ ENNReal.ofReal σ) ∧
      (T ⊆ ⋃ l, A l ∨
        chopFunctional r (T \ ⋃ l, A l) J' u' (j + 2) (j + 2) +
            ENNReal.ofReal (σ * √(Real.log m) / (288 * 20000)) ≤
          chopFunctional r T J u k (j + 1)) := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set L₇ := max (4 * √8 + 1) (20000 : ℝ)⁻¹ with hL₇
  have hL₇pos : 0 < L₇ := lt_max_of_lt_right (by norm_num)
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσc
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ Set.empty_subset _, fun _ ↦ ?_, Or.inl (by simp [hTe])⟩
    simp [chopDiam]
  have hW : WindowInside r J' u u' k j := fun i hi ↦ window_inside hr hkj (hu i hi)
  set K := chopCount r k (j + 1) with hK
  set c' : Fin n × Fin (K * 9) → (Fin n → ℝ) → ℝ :=
    chainCoef (windowChain r J J' u u' k j) (K * 9) with hc'
  set cw : Fin n × Fin (chopCount r (j + 2) (j + 2)) → (Fin n → ℝ) → ℝ :=
    fun p ↦ chopCoef r J' u' (j + 2) (j + 2) p.1 p.2 with hcw
  set W0 : Finset (Fin n × Fin (chopCount r (j + 2) (j + 2))) := univ.filter (·.1 ∈ J')
    with hW0
  set g := windowIdx hr1 J' u u' k j with hg
  have hginj : Function.Injective g := windowIdx_injective hr1 hW
  set Jstar : Finset (Fin n × Fin (K * 9)) := W0.image g with hJstar
  set c'' : Fin n × Fin (K * 9) → (Fin n → ℝ) → ℝ :=
    fun p t ↦ if p ∈ Jstar then c' p t else 0 with hc''
  set eqv := Fintype.equivFin (Fin n × Fin (K * 9)) with heqv
  set JN : Finset (Fin (Fintype.card (Fin n × Fin (K * 9)))) := Jstar.image eqv with hJN
  set S := signEmbed c' '' T with hS
  have hmem : ∀ q, q ∈ JN ↔ eqv.symm q ∈ Jstar := fun q ↦ by
    rw [hJN, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro h; exact ⟨_, h, by simp⟩
  have hrestrict : ∀ t, restrictCoords JN (signEmbed c' t) = signEmbed c'' t := by
    intro t
    funext q
    unfold restrictCoords signEmbed
    simp only [hc'', hmem, heqv]
  -- the coefficients of the window pieces
  have hcw0 : ∀ p, p ∉ W0 → cw p = fun _ ↦ 0 := by
    intro p hp
    funext t
    have : p.1 ∉ J' := by simpa [hW0] using hp
    simp [hcw, chopCoef, this]
  have hcwg : ∀ p ∈ W0, c' (g p) = cw p := by
    intro p hp
    have : p.1 ∈ J' := by simpa [hW0] using hp
    exact chainCoef_windowIdx hr1 hJ' hW this
  -- distances on the window coordinates
  have hdistJ : ∀ s ∈ T, ∀ t ∈ T, signDistSq c'' s t ≤ c ^ 2 := by
    intro s hs t ht
    calc signDistSq c'' s t ≤ signDistSq cw s t :=
          signDistSq_restrict_image_le c' cw g hginj W0 hcwg s t
      _ ≤ signDistSq (fun p : Fin n × Fin (chopCount r k (j + 2)) ↦
            chopCoef r J u k (j + 2) p.1 p.2) s t := by
          refine signDistSq_le_of_injective_of_abs_sub_le _ cw
            (windowGridIdx hr1 J' u u' k j) (windowGridIdx_injective hr1 hkj hW) fun p ↦ ?_
          by_cases hp : p ∈ W0
          · have hi : p.1 ∈ J' := by simpa [hW0] using hp
            rw [chopCoef_windowGridIdx hr1 hJ' hkj hW hi]
          · rw [hcw0 p hp]; simp
      _ = chopDistSq r J u k (j + 2) s t := (chopDistSq_eq_signDistSq _ _ _ _ _ _ _).symm
      _ ≤ c ^ 2 := chopDistSq_le_of_chopDiam_le hT hs ht hc.le
  have hJdist : ∀ x ∈ S, ∀ y ∈ S, lTwoDist (restrictCoords JN x) (restrictCoords JN y) ≤ c := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
    rw [hrestrict, hrestrict, lTwoDist_signEmbed]
    rw [Real.sqrt_le_left hc.le]
    exact hdistJ t ht s hs
  have hinf : ∀ x ∈ S, ∀ y ∈ S, ∀ q, |x q - y q| ≤ (r : ℝ) ^ (-(j + 1)) := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ q
    exact abs_chainCoef_windowChain_sub_le hr1 J J' u u' k j _ _ t s
  have hb : (0 : ℝ) < (r : ℝ) ^ (-(j + 1)) := zpow_pos hr0 _
  obtain ⟨p, hpS, hp⟩ := exists_bernoulliB_restrictCoords_sdiff_le bernoulliConcentration
    bernoulliSudakovMinoration (by norm_num) (hTne.image _) JN hm hb hc
    (by positivity : (0 : ℝ) < σ / 6) (by norm_num : (1 : ℝ) ≤ 6) (by linarith) hJdist hinf
  refine ⟨fun l ↦ T ∩ signEmbed c' ⁻¹' lTwoBall (p l) (σ / 6), fun l ↦ Set.inter_subset_left,
    fun l ↦ ?_, ?_⟩
  · -- the diameters, via Proposition 4.3(ii)
    rw [chopDiam_eq_signDiam, chopCoef_eq_chainCoef]
    refine signDiam_le_of_signDistSq_le hσ.le fun s hs t ht ↦ ?_
    have h1 : lTwoDist (signEmbed c' s) (signEmbed c' t) ≤ σ / 3 := by
      have hs' : lTwoDist (signEmbed c' s) (p l) ≤ σ / 6 := hs.2
      have ht' : lTwoDist (signEmbed c' t) (p l) ≤ σ / 6 := ht.2
      calc lTwoDist (signEmbed c' s) (signEmbed c' t) ≤
            lTwoDist (signEmbed c' s) (p l) + lTwoDist (p l) (signEmbed c' t) :=
            lTwoDist_triangle _ _ _
        _ ≤ σ / 6 + σ / 6 := by rw [lTwoDist_comm (p l)]; linarith
        _ = σ / 3 := by ring
    rw [lTwoDist_signEmbed, Real.sqrt_le_left (by positivity)] at h1
    have h2 := signDistSq_chainCoef_le_mul_refine (K := K) (windowChain_mono r J J' u u' k j)
      (fun i l _ ↦ windowChain_refine hr1 J J' u u' (by omega : k ≤ j + 1) i l) s t
    push_cast at h2
    calc _ ≤ 9 * signDistSq c' s t := h2
      _ ≤ 9 * (σ / 3) ^ 2 := by linarith
      _ = σ ^ 2 := by ring
  · rcases hp with hcov | hdec
    · left
      intro t ht
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hcov ⟨t, ht, rfl⟩)
      exact Set.mem_iUnion.2 ⟨l, ht, hl⟩
    · right
      set B := T \ ⋃ l, T ∩ signEmbed c' ⁻¹' lTwoBall (p l) (σ / 6) with hB
      set Y := bernoulliB (restrictCoords JN '' (S \ ⋃ l, lTwoBall (p l) (σ / 6))) with hY
      -- `F(B, J', u', j + 2, j + 2) ≤ Y`
      have h1 : chopFunctional r B J' u' (j + 2) (j + 2) ≤ Y := by
        rw [chopFunctional_eq_signExpSup]
        refine le_trans (signExpSup_le_of_forall (c := c'') fun F _ hF ↦ ?_) ?_
        · refine signSupAvg_le_of_injective_of_abs_sub_le hF c'' cw g hginj fun q s _ t _ ↦ ?_
          by_cases hq : q ∈ W0
          · have : g q ∈ Jstar := mem_image_of_mem g hq
            simp only [hc'', this, ite_true, hcwg q hq]
            exact le_rfl
          · rw [hcw0 q hq]; simp
        · rw [signExpSup_eq_bernoulliB]
          refine bernoulliB_mono ?_
          rintro _ ⟨t, ht, rfl⟩
          refine ⟨signEmbed c' t, ⟨⟨t, ht.1, rfl⟩, ?_⟩, hrestrict t⟩
          simp only [Set.mem_iUnion, not_exists]
          intro l hl
          exact ht.2 (Set.mem_iUnion.2 ⟨l, ht.1, hl⟩)
      -- `b(S) ≤ F(T, J, u, k, j + 1)`
      have h2 : bernoulliB S ≤ chopFunctional r T J u k (j + 1) := by
        rw [hS, ← signExpSup_eq_bernoulliB, chopFunctional_eq_signExpSup, chopCoef_eq_chainCoef]
        exact signExpSup_chainCoef_refine_le (windowChain_mono r J J' u u' k j)
          (fun i l _ ↦ windowChain_refine hr1 J J' u u' (by omega : k ≤ j + 1) i l) T
      -- finiteness
      obtain ⟨t₁, ht₁⟩ := hTne
      have hSfin : bernoulliB S ≠ ⊤ :=
        bernoulliB_ne_top_of_abs_sub_le (t₀ := signEmbed c' t₁) fun x hx q ↦
          hinf x hx _ ⟨t₁, ht₁, rfl⟩ q
      have hYS : Y ≤ bernoulliB S :=
        (bernoulliB_mono (Set.image_mono Set.sdiff_subset)).trans
          (bernoulliB_restrictCoords_le JN S)
      have hYfin : Y ≠ ⊤ := ne_top_of_le_ne_top hSfin hYS
      -- the real inequality
      have hδ : σ * √(Real.log m) / (288 * 20000) ≤
          (σ / 6 / (4 * 6 * 20000) - L₇ * c) * √(Real.log m) := by
        have hL : L₇ * c ≤ σ / (288 * 20000) := by
          rw [le_div_iff₀ (by norm_num)]; linarith
        have hsq : 0 ≤ √(Real.log m) := Real.sqrt_nonneg _
        have : σ / (288 * 20000) ≤ σ / 6 / (4 * 6 * 20000) - L₇ * c := by linarith
        calc σ * √(Real.log m) / (288 * 20000) = σ / (288 * 20000) * √(Real.log m) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this hsq
      have hε : 0 ≤ σ * √(Real.log m) / (288 * 20000) := by positivity
      have hreal : Y.toReal + σ * √(Real.log m) / (288 * 20000) ≤ (bernoulliB S).toReal := by
        have := hdec
        rw [← hL₇] at this
        linarith
      calc chopFunctional r B J' u' (j + 2) (j + 2) +
            ENNReal.ofReal (σ * √(Real.log m) / (288 * 20000))
          ≤ Y + ENNReal.ofReal (σ * √(Real.log m) / (288 * 20000)) := add_le_add_left h1 _
        _ = ENNReal.ofReal (Y.toReal + σ * √(Real.log m) / (288 * 20000)) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε, ENNReal.ofReal_toReal hYfin]
        _ ≤ ENNReal.ofReal (bernoulliB S).toReal := ENNReal.ofReal_le_ofReal hreal
        _ = bernoulliB S := ENNReal.ofReal_toReal hSfin
        _ ≤ _ := h2


/-- `d(J', u', j + 2, j + 2) ≤ d(J, u, k, j + 2)` when the windows `G(u'ᵢ, j + 2, j + 2)`,
`i ∈ J' ⊆ J`, lie inside `G(uᵢ, k, j + 2)` ([BL14], p. 1187). -/
theorem chopDistSq_window_le {r : ℕ} (hr : 1 ≤ r) {J J' : Finset (Fin n)} (hJ' : J' ⊆ J)
    {u u' : Fin n → ℝ} {k j : ℤ} (hkj : k ≤ j) (hW : WindowInside r J' u u' k j)
    (s t : Fin n → ℝ) :
    chopDistSq r J' u' (j + 2) (j + 2) s t ≤ chopDistSq r J u k (j + 2) s t := by
  rw [chopDistSq_eq_signDistSq, chopDistSq_eq_signDistSq]
  refine signDistSq_le_of_injective_of_abs_sub_le _ _ (windowGridIdx hr J' u u' k j)
    (windowGridIdx_injective hr hkj hW) fun p ↦ ?_
  by_cases hi : p.1 ∈ J'
  · rw [chopCoef_windowGridIdx hr hJ' hkj hW hi]
  · simp [chopCoef, hi]

theorem chopDiam_window_le {r : ℕ} (hr : 1 ≤ r) (T : Set (Fin n → ℝ)) {J J' : Finset (Fin n)}
    (hJ' : J' ⊆ J) {u u' : Fin n → ℝ} {k j : ℤ} (hkj : k ≤ j)
    (hW : WindowInside r J' u u' k j) :
    chopDiam r T J' u' (j + 2) (j + 2) ≤ chopDiam r T J u k (j + 2) := by
  rw [chopDiam_eq_signDiam, chopDiam_eq_signDiam]
  refine signDiam_le_of_forall fun s _ t _ ↦ ?_
  rw [← chopDistSq_eq_signDistSq, ← chopDistSq_eq_signDistSq]
  exact chopDistSq_window_le hr hJ' hkj hW s t

/-- Non-vacuity of `exists_cover_chopFunctional_window`: its hypotheses hold for the one-point set
`T = {0} ⊆ ℝ¹` with `r = 2`, `J = J' = ∅`, `k = j = 0`, `m = 1`, `c = 1` and
`σ = 288 · 20000 · max(4 √8 + 1, 1/20000)`. -/
example : ∃ A : Fin 1 → Set (Fin 1 → ℝ), (∀ l, A l ⊆ {0}) ∧
    (∀ l, chopDiam 2 (A l) (∅ : Finset (Fin 1)) 0 0 (0 + 1) ≤
      ENNReal.ofReal (288 * 20000 * max (4 * √8 + 1) 20000⁻¹ * 1)) ∧
    (({0} : Set (Fin 1 → ℝ)) ⊆ ⋃ l, A l ∨
      chopFunctional 2 (({0} : Set (Fin 1 → ℝ)) \ ⋃ l, A l) (∅ : Finset (Fin 1)) 0 (0 + 2)
          (0 + 2) +
          ENNReal.ofReal (288 * 20000 * max (4 * √8 + 1) 20000⁻¹ * 1 *
            √(Real.log ((1 : ℕ) : ℝ)) / (288 * 20000)) ≤
        chopFunctional 2 ({0} : Set (Fin 1 → ℝ)) (∅ : Finset (Fin 1)) 0 0 (0 + 1)) := by
  refine exists_cover_chopFunctional_window (r := 2) le_rfl {0} subset_rfl 0 0 le_rfl
    (by simp) one_pos one_pos ?_ ?_ le_rfl
  · unfold chopDiam
    simp [chopDistSq]
  · simp only [Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero]
    positivity

/-! ### Corollary 5.3 -/

/-- The constant `L₆ = max(2, 2 L₄ (L₅ + 2))` of Corollary 2.9 with `L₄ = 20000`,
`L₅ = 2 √8`. -/
noncomputable def coverDiamConst : ℝ := max 2 (2 * 20000 * (2 * √8 + 2))

/-- The constant `L₈ = 288 L₃ L₇` of Proposition 5.2 with `L₃ = 20000`,
`L₇ = max(4 √8 + 1, 1/20000)`. -/
noncomputable def windowSepConst : ℝ := 288 * 20000 * max (4 * √8 + 1) 20000⁻¹

theorem two_le_coverDiamConst : 2 ≤ coverDiamConst := le_max_left _ _

theorem one_le_windowSepConst : 1 ≤ windowSepConst := by
  unfold windowSepConst
  have : (1 : ℝ) ≤ max (4 * √8 + 1) 20000⁻¹ :=
    le_max_of_le_left (by linarith [Real.sqrt_nonneg 8])
  nlinarith

/-- `√(log 2^{2^l}) = √2^l √(log 2)`. -/
theorem sqrt_log_two_pow_two_pow (l : ℕ) :
    √(Real.log ((2 ^ 2 ^ l : ℕ) : ℝ)) = √2 ^ l * √(Real.log 2) := by
  have h1 : Real.log ((2 ^ 2 ^ l : ℕ) : ℝ) = (2 : ℝ) ^ l * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h2 : (2 : ℝ) ^ l = (√2 ^ l) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [h1, Real.sqrt_mul (by positivity), h2, Real.sqrt_sq (by positivity)]

theorem sqrt_log_two_le_one : √(Real.log 2) ≤ 1 := by
  rw [Real.sqrt_le_one]
  have := Real.log_two_lt_d9
  linarith

theorem sqrt_log_two_pos : 0 < √(Real.log 2) := Real.sqrt_pos.2 (Real.log_pos (by norm_num))

/-- **Corollary 5.3** of [BL14] (pp. 1188–1189): let `r ≥ 2` with `r ≥ r₀ = L₆ L₈`
(`coverDiamConst * windowSepConst`), `k ≤ j`, `l ≥ 0`, and
`J' = {i ∈ J : |uᵢ − u'ᵢ| ≤ 2 r^{−k}}`. Then `T` is covered by `N_{l+1} = 2^{2^{l+1}}` sets
`Aₚ ⊆ T`, each satisfying one of

* (C1) every nonempty `D ⊆ Aₚ` with `Δ(D, J, u, k, j + 2) ≤ 2^{(l+1)/2} r^{−j−1} / L₁₀` has
  `F(D, J, u, k, j + 2) + 2^{l+1} r^{−j−1} / L₁₁ ≤ F(T, J, u, k, j + 2)`;
* (C2) `Δ(Aₚ, J', u', j + 2, j + 2) ≤ Δ(Aₚ, J, u, k, j + 2) ≤ 2^{(l+1)/2} r^{−j−1}` and
  `F(Aₚ, J', u', j + 2, j + 2) + 2^{l+1} r^{−j−1} / L₁₂ ≤ F(T, J, u, k, j + 1)`;
* (C3) `Δ(Aₚ, J, u, k, j + 1) ≤ 2^{(l+1)/2} r^{−j−1}`,

with `L₁₀ = L₆ L₈`, `L₁₁ = √2 L₆ L₈ / √(log 2)`, `L₁₂ = √2 · 288 · 20000 / √(log 2)`.
The paper's `n ≥ 1` is `l + 1`.

Deviations: the paper asks for a partition; here the sets cover `T` and are not required to be
disjoint (each condition passes to subsets, so the sets `Aₚ \ ⋃_{q < p} A_q` form a partition
with the same properties). (C1) is stated for nonempty `D` (for `D = ∅` the paper's inequality
can fail), (C2b) is stated with `F(T, J, u, k, j + 1)` (the bound by `F(T, J, u, k, j)` follows
from Proposition 4.5, `chopFunctional_anti_right`), the inequalities are written additively in
`ℝ≥0∞`, `u'` need not lie in `T`, and the constants are explicit. Non-vacuity: the hypothesis
`r₀ ≤ r` holds for `r = 2^92` (`four_mul_decompConstTen_sq_le` in
`EmpiricalProcess.BernoulliProcess.Conjecture`), and then for every `T`. -/
theorem exists_cover_chopFunctional_decomp {r : ℕ} (hr : 2 ≤ r)
    (hr₀ : coverDiamConst * windowSepConst ≤ r) (T : Set (Fin n → ℝ)) (J : Finset (Fin n))
    (u u' : Fin n → ℝ) {k j : ℤ} (hkj : k ≤ j) (l : ℕ) :
    ∃ A : Fin (2 ^ 2 ^ (l + 1)) → Set (Fin n → ℝ), (∀ p, A p ⊆ T) ∧ T ⊆ ⋃ p, A p ∧ ∀ p,
      (∀ D ⊆ A p, D.Nonempty →
          chopDiam r D J u k (j + 2) ≤ ENNReal.ofReal (√2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1)) /
            (coverDiamConst * windowSepConst)) →
          chopFunctional r D J u k (j + 2) + ENNReal.ofReal (2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1)) /
            (√2 * (coverDiamConst * windowSepConst) / √(Real.log 2))) ≤
            chopFunctional r T J u k (j + 2)) ∨
      (chopDiam r (A p) (J.filter fun i ↦ |u i - u' i| ≤ 2 * (r : ℝ) ^ (-k)) u' (j + 2) (j + 2) ≤
          chopDiam r (A p) J u k (j + 2) ∧
        chopDiam r (A p) J u k (j + 2) ≤ ENNReal.ofReal (√2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1))) ∧
        chopFunctional r (A p) (J.filter fun i ↦ |u i - u' i| ≤ 2 * (r : ℝ) ^ (-k)) u'
            (j + 2) (j + 2) + ENNReal.ofReal (2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1)) /
              (√2 * (288 * 20000) / √(Real.log 2))) ≤
          chopFunctional r T J u k (j + 1)) ∨
      chopDiam r (A p) J u k (j + 1) ≤ ENNReal.ofReal (√2 ^ (l + 1) * (r : ℝ) ^ (-(j + 1))) := by
  classical
  set J' := J.filter fun i ↦ |u i - u' i| ≤ 2 * (r : ℝ) ^ (-k) with hJ'def
  have hJ' : J' ⊆ J := filter_subset _ _
  have hu : ∀ i ∈ J', |u i - u' i| ≤ 2 * (r : ℝ) ^ (-k) := fun i hi ↦ (mem_filter.1 hi).2
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set L₆ := coverDiamConst
  set L₈ := windowSepConst
  have hL₆ : 2 ≤ L₆ := two_le_coverDiamConst
  have hL₈ : 1 ≤ L₈ := one_le_windowSepConst
  set m := 2 ^ 2 ^ l with hmdef
  have hm : 0 < m := by positivity
  set R := (r : ℝ) ^ (-(j + 1)) with hRdef
  have hR : 0 < R := zpow_pos hr0 _
  have hRj2 : (r : ℝ) ^ (-(j + 2)) * r = R := by
    rw [hRdef, mul_comm, ← zpow_one_add₀ hr0.ne']; congr 1; ring
  set s2 := √2 with hs2
  have hs2pos : 0 < s2 := by positivity
  have hs2sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
  set lg := √(Real.log 2) with hlg
  have hlgpos : 0 < lg := sqrt_log_two_pos
  have hlg1 : lg ≤ 1 := sqrt_log_two_le_one
  have hlogm : √(Real.log m) = s2 ^ l * lg := by
    rw [hmdef]; exact sqrt_log_two_pow_two_pow l
  have hpow : (2 : ℝ) ^ (l + 1) = s2 ^ (l + 1) * s2 ^ l * s2 := by
    rw [show s2 ^ (l + 1) * s2 ^ l * s2 = (s2 * s2) ^ (l + 1) by ring, hs2sq]
  have hsl : 0 < s2 ^ l := pow_pos hs2pos l
  -- Proposition 5.1 at level `j + 2`
  set σ₁ := s2 ^ (l + 1) * R / (L₆ * L₈) with hσ₁
  have hσ₁m : (r : ℝ) ^ (-(j + 2)) * √(Real.log m) ≤ σ₁ := by
    rw [hlogm, hσ₁]
    have hL : 0 < L₆ * L₈ := by positivity
    rw [le_div_iff₀ hL]
    have h1 : (r : ℝ) ^ (-(j + 2)) * (s2 ^ l * lg) * (L₆ * L₈) ≤
        (r : ℝ) ^ (-(j + 2)) * (s2 ^ l * lg) * r :=
      mul_le_mul_of_nonneg_left hr₀ (by positivity)
    have h2 : (r : ℝ) ^ (-(j + 2)) * (s2 ^ l * lg) * r = s2 ^ l * lg * R := by
      rw [← hRj2]; ring
    have h3 : s2 ^ l * lg * R ≤ s2 ^ (l + 1) * R := by
      rw [pow_succ]
      have : lg ≤ s2 := hlg1.trans (by rw [hs2]; exact Real.one_lt_sqrt_two.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hsl.le) hR.le
    linarith
  obtain ⟨C, hCT, hCdiam, hC⟩ := exists_cover_chopFunctional_add_le r T J u k (j + 2) hm hσ₁m
  -- Proposition 5.2 on each `C q`
  set c := s2 ^ (l + 1) * R / L₈ with hc
  have hcpos : 0 < c := by positivity
  have hCc : ∀ q, chopDiam r (C q) J u k (j + 2) ≤ ENNReal.ofReal c := by
    intro q
    refine (hCdiam q).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    show L₆ * σ₁ = c
    rw [hσ₁, hc]; field_simp
  set σ := s2 ^ (l + 1) * R with hσ
  have hσm : R * √(Real.log m) ≤ σ := by
    rw [hlogm, hσ, pow_succ]
    have : lg ≤ s2 := hlg1.trans (by rw [hs2]; exact Real.one_lt_sqrt_two.le)
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hR.le hsl.le)]
  have hσc : 288 * 20000 * max (4 * √8 + 1) 20000⁻¹ * c ≤ σ := by
    rw [hc, hσ, show 288 * 20000 * max (4 * √8 + 1) 20000⁻¹ = L₈ from rfl]
    have : (0 : ℝ) < L₈ := by linarith
    field_simp; exact le_rfl
  have h52 := fun q ↦ exists_cover_chopFunctional_window hr (C q) hJ' u u' hkj hu hm hcpos
    (hCc q) hσm hσc
  choose B hBC hBdiam hBdec using h52
  -- the family
  set fam : Option (Fin (m - 1) × Option (Fin m)) → Set (Fin n → ℝ) := fun o ↦
    match o with
    | none => T \ ⋃ q, C q
    | some (q, none) => C q \ ⋃ q', B q q'
    | some (q, some q') => B q q' with hfam
  have hcard : Fintype.card (Option (Fin (m - 1) × Option (Fin m))) = 2 ^ 2 ^ (l + 1) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have : 2 ^ 2 ^ (l + 1) = m * m := by rw [hmdef, pow_succ, pow_mul, sq]
    rw [this]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hm', Nat.add_sub_cancel]
    ring
  set e := Fintype.equivFinOfCardEq hcard
  have hsub : ∀ o, fam o ⊆ T := by
    rintro (_ | ⟨q, _ | q'⟩)
    · exact Set.sdiff_subset
    · exact Set.sdiff_subset.trans (hCT q)
    · exact (hBC q q').trans (hCT q)
  refine ⟨fun p ↦ fam (e.symm p), fun p ↦ hsub _, ?_, fun p ↦ ?_⟩
  · intro t ht
    have hex : ∃ o, t ∈ fam o := by
      by_cases h1 : t ∈ ⋃ q, C q
      · obtain ⟨q, hq⟩ := Set.mem_iUnion.1 h1
        by_cases h2 : t ∈ ⋃ q', B q q'
        · obtain ⟨q', hq'⟩ := Set.mem_iUnion.1 h2
          exact ⟨some (q, some q'), hq'⟩
        · exact ⟨some (q, none), hq, h2⟩
      · exact ⟨none, ht, h1⟩
    obtain ⟨o, ho⟩ := hex
    exact Set.mem_iUnion.2 ⟨e o, by simpa using ho⟩
  · simp only
    generalize e.symm p = o
    rcases o with _ | ⟨q, _ | q'⟩
    · -- (C1)
      left
      intro D hD hDne hDdiam
      have hD' : D ⊆ T \ ⋃ q, C q := hD
      have hDσ : chopDiam r D J u k (j + 2) ≤ ENNReal.ofReal σ₁ := hDdiam
      refine (le_of_eq ?_).trans (hC D hD' hDne hDσ)
      congr 2
      rw [hσ₁, hlogm, hpow]
      field_simp
      ring
    · -- the remainder of `C q`: (C3) if it is empty, (C2) otherwise
      rcases hBdec q with hcov | hdec
      · right; right
        have : fam (some (q, none)) = ∅ := Set.sdiff_eq_empty.2 hcov
        rw [this]
        simp [chopDiam]
      · right; left
        have hsub' : fam (some (q, none)) ⊆ C q := Set.sdiff_subset
        refine ⟨chopDiam_window_le hr1 _ hJ' hkj fun i hi ↦ window_inside hr hkj (hu i hi),
          ?_, ?_⟩
        · refine (chopDiam_mono_set r hsub' J u k (j + 2)).trans ((hCc q).trans ?_)
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hc]
          exact div_le_self (by positivity) hL₈
        · refine (le_of_eq ?_).trans
            (hdec.trans (chopFunctional_mono_set r (hCT q) J u k (j + 1)))
          congr 2
          rw [hσ, hlogm, hpow]
          field_simp
    · -- (C3)
      right; right
      exact hBdiam q q'

end EmpiricalProcess.BernoulliProcess
