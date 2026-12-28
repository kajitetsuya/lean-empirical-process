/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.MaximalStandardized
import EmpiricalProcess.Bracketing.L2Donsker

/-!
# The bracketing maximal inequality with an envelope

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14.2,
Theorem 2.14.16 (p. 337, proof pp. 340–341).

## Main results

* `outerLIntegral_empProcSup_le_l2Bracketing_envelope`: **Theorem 2.14.16** in nonstandardized
  form, first inequality. For a class `𝓕` of measurable functions with `|f| ≤ G` for a
  measurable `G`, `‖f‖_{P,2} ≤ σ`, and every `δ > 0`, with `N = N_[](δ, 𝓕, L₂(P))`,
  `L = 1 + log N` and `a = δ / √L`:
  `E* ‖𝔾ₙ‖_𝓕 ≤ 191 J̃_[](δ, 𝓕, L₂(P)) + 2 σ √L + 2 √n P G 1{G > √n a}`.
* `outerLIntegral_empProcSup_le_l2Bracketing_envelope_of_le`: the second inequality (the case
  `‖f‖_{P,2} ≤ δ`), with constant `193`.
* `outerLIntegral_empProcSup_le_l2Bracketing_envelope_one`: the third inequality,
  `E* ‖𝔾ₙ‖_𝓕 ≤ 195 J̃_[](δ, 𝓕, L₂(P))` whenever `‖G‖_{P,2} ≤ δ`.
* `outerLIntegral_empProcSup_le_l2Bracketing_envelope_std`,
  `…_envelope_std_of_le`, `…_envelope_std_one`: the three displays of Theorem 2.14.16 in the
  book's standardized form, with `J_[](δ, 𝓕 | F, L₂(P))` (p. 337) and `a(δ) = δ ‖F‖_{P,2} /
  √(1 + log N_[](δ ‖F‖_{P,2}, 𝓕, L₂(P)))`.

Supporting results, of independent use:

* `outerLIntegral_empProcSup_le_bracketing_entropy_of_ne_top`: Theorem 2.14.18′ (p. 339) with
  the root term of the chain kept explicit, `E* ‖𝔾ₙ‖_𝓕 ≤ 77 J̃ + 4 (1 + log N_[](δ)) / √n` in the
  Bernstein "norm".
* `outerLIntegral_empProcSup_le_l2Bracketing_entropy`: its `L₂(P)` form for classes bounded by
  `M`, `E* ‖𝔾ₙ‖_𝓗 ≤ 109 J̃ + 8 M (1 + log N_[](δ)) / √n`. Since `δ √(1 + log N_[](δ)) ≤ J̃`,
  it always implies Theorem 2.14.17′ (p. 338) up to constants, and it reduces to `O(J̃)` when
  `M ≤ √n δ / √(1 + log N_[](δ))`.
* `outerLIntegral_empProcSup_le_l2Bracketing_root`: the first step of the proof of
  Theorem 2.14.16 for a class bounded by `K` with `‖h‖_{P,2} ≤ σ`, splitting off the
  representatives of a minimal bracket cover at level `δ`.
* `l2BracketingNumber_indicator_image_le`, `l2BracketingNumber_sub_rep_le`: bracketing numbers
  of truncated classes and of the differences with the representatives.

## Proof

Not the book's route in its details, though the same decomposition. The book runs the chain of
Theorem 2.5.6 with `L₂(P)` brackets and `q₂ = ∞`. Here the class is first truncated at
`G ≤ √n a`, which produces the tail term; the truncated class is split into the representatives
`fᵢ` of a minimal bracket cover at level `δ` (Bernstein's inequality for the finitely many
`fᵢ 1{G ≤ √n a}`, bounded by `√n a`, gives the term `σ √L` and a multiple of `δ √L ≤ J̃`) and the
differences `f − fᵢ`, a class bounded by `2 √n a`, of `L₂(P)` size `δ`, with
`N_[](ε) ≤ N_[](ε, 𝓕)²` for `ε ≤ δ`. To the differences the library's chaining bound of
Theorem 2.14.18′ applies after scaling, with the root term of the chain kept explicit (rather
than bounded by `J̃² / (δ² √n)` as in Theorem 2.14.17′); at the truncation level `√n a` the root
term is again a multiple of `δ √L`.

## Conventions and deviations (the library's own)

* All constants (`77`, `109`, `155`, `191`, `193`, `195`) are the library's; the book's `≲`
  constants are unspecified.
* The expectation is the outer expectation on `(𝒳ⁿ, Pⁿ)` of `sup_{f ∈ 𝓕} |𝔾ₙ f|` (p. 172),
  as in `EmpiricalProcess.Bracketing.Maximal`.
* The envelope `G` need not be square integrable in the first two inequalities, and only
  `|f| ≤ G` is used; the third needs `‖G‖_{P,2} ≤ δ`. The book assumes a measurable envelope
  (with `‖F‖_{P,2}` in the standardization); the standardized forms here require
  `0 < ‖F‖_{P,2} < ∞`.
* The book's `sup_f ‖f‖_{P,2}` in the last term of the first inequality is any bound `σ ≥ 0`
  on `‖f‖_{P,2}`; in the second inequality the book's strict `‖f‖_{P,2} < δ ‖F‖_{P,2}` is
  relaxed to `≤`.
* In the third inequality the book takes `δ = 2` in the second one; here the first inequality is
  applied at `δ = ‖F‖_{P,2}` and the tail is bounded by Markov's inequality. With the library's
  strict bracket sizes (`‖u − l‖ < ε`) the single bracket `[−F, F]` has size exactly
  `2 ‖F‖_{P,2}`, so the book's `a(2) = 2 ‖F‖_{P,2}` is not used.
* Bracket endpoints are measurable and square integrable (`L2Admissible`), which can only
  enlarge bracketing numbers.
-/

open MeasureTheory Set
open Finset (range)
open scoped ENNReal NNReal

namespace EmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Theorem 2.14.18′ with the root term explicit -/

/-- The library's Theorem 2.14.18′ (van der Vaart and Wellner 2023, p. 339) with the root term
of the chain kept explicit: if every `f ∈ F` is measurable with `‖f‖_{P,B} ≤ δ` and
`J̃ = J̃_[](δ, F, ‖·‖_{P,B}) < ∞`, then `E*_P ‖𝔾ₙ‖_F ≤ 77 J̃ + 4 (1 + log N_[](δ)) / √n`, with
`N_[](δ) = N_[](δ, F, ‖·‖_{P,B})`. Theorem 2.14.18′ itself follows from
`δ √(1 + log N_[](δ)) ≤ J̃`. -/
theorem outerLIntegral_empProcSup_le_bracketing_entropy_of_ne_top
    (P : Measure 𝒳) [IsProbabilityMeasure P] {F : Set (𝒳 → ℝ)} {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ)
    (hF : ∀ f ∈ F, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal δ)
    (hJ : bBracketingIntegral P δ F ≠ ⊤) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P F) ≤
      ENNReal.ofReal (77 * (bBracketingIntegral P δ F).toReal +
        4 * entropyLog (dyadicCount (BernsteinAdmissible P) (bernsteinBracketSize P) δ F 0) /
          Real.sqrt n) := by
  rcases Set.eq_empty_or_nonempty F with rfl | ⟨f₀, hf₀⟩
  · refine (outerLIntegral_le_lintegral (U := fun _ => 0) measurable_const fun x => ?_).trans ?_
    · simp [empProcSup]
    · simp
  have hFsq : ∀ f ∈ F, Measurable f ∧ bernsteinFunSq P f ≤ ENNReal.ofReal (δ ^ 2) :=
    fun f hf => ⟨(hF f hf).1, (bernsteinFun_le_ofReal_iff P f hδ.le).1 (hF f hf).2⟩
  have hJ' : bracketingIntegral (BernsteinAdmissible P) (bernsteinBracketSize P) δ F ≠ ⊤ := hJ
  let N : ℕ → ℕ := dyadicCount (BernsteinAdmissible P) (bernsteinBracketSize P) δ F
  have hcov : ∀ q, ∃ b : Fin (N q) → (𝒳 → ℝ) × (𝒳 → ℝ),
      IsBracketCover (BernsteinAdmissible P) (bernsteinBracketSize P)
        (ENNReal.ofReal (δ / 2 ^ q)) F b := fun q =>
    exists_cover_of_bracketingNumber_ne_top
      (bracketingNumber_ne_top_of_bracketingIntegral_ne_top hδ hJ' (by positivity))
  choose b hb using hcov
  let C : BracketChain F :=
    ⟨N, fun q i => (b q i).1, fun q i => (b q i).2, fun q f hf => (hb q).2 f hf⟩
  have hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i) := fun q i =>
    ⟨((hb q).1 i).1.1, ((hb q).1 i).1.2.1⟩
  have hs : ∀ q i, bernsteinFunSq P (C.u q i - C.l q i) < ENNReal.ofReal ((δ / 2 ^ q) ^ 2) :=
    fun q i => (bernsteinFun_lt_ofReal_iff P _ (by positivity)).1 ((hb q).1 i).2.2
  have hne : ∀ q, Nonempty (Tup C.N q) := fun q => ⟨C.idx q ⟨f₀, hf₀⟩⟩
  have hcard : ∀ q, Fintype.card (Tup C.N q) =
      dyadicProd (BernsteinAdmissible P) (bernsteinBracketSize P) δ F q := fun q => by
    rw [Tup.card]; exact Fin.prod_univ_eq_prod_range N (q + 1)
  set M := dyadicProd (BernsteinAdmissible P) (bernsteinBracketSize P) δ F with hM
  set J := (bBracketingIntegral P δ F).toReal with hJdef
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL1 : ∀ q, 1 ≤ entropyLog (M q) := fun q => one_le_entropyLog _
  have hsL1 : ∀ q, 1 ≤ √(entropyLog (M q)) := fun q => by
    rw [Real.one_le_sqrt]; exact hL1 q
  have hsL : ∀ q, 0 < √(entropyLog (M q)) := fun q => zero_lt_one.trans_le (hsL1 q)
  let t : ℕ → ℝ := fun q => Real.sqrt n * ((δ / 2 ^ q) / √(entropyLog (M (q + 1))))
  have ht : ∀ q, 0 < t q := fun q => by
    have := hsL (q + 1)
    show 0 < Real.sqrt n * ((δ / 2 ^ q) / √(entropyLog (M (q + 1))))
    positivity
  have hmain := C.outerLIntegral_empProcSup_le_chain t hFsq hm hs hn hδ ht hne (n + 1)
  have hE : ∀ m : ℕ, 1 + Real.log (m : ℝ) = entropyLog m := fun m => rfl
  simp only [hcard, hE] at hmain
  refine hmain.trans ?_
  have hB : ∀ q ∈ Finset.Ico 1 (n + 1 + 1), 2 * (δ / 2 ^ q) * √(entropyLog (M q)) +
      2 * (t (q - 1) / Real.sqrt n) * entropyLog (M q) ≤
        6 * (δ / 2 ^ q * √(entropyLog (M q))) := by
    intro q hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := (Finset.mem_Ico.1 hq).1; omega⟩
    show 2 * (δ / 2 ^ (r + 1)) * √(entropyLog (M (r + 1))) +
      2 * (Real.sqrt n * ((δ / 2 ^ (r + 1 - 1)) / √(entropyLog (M (r + 1 - 1 + 1)))) /
        Real.sqrt n) * entropyLog (M (r + 1)) ≤ _
    simp only [Nat.add_sub_cancel]
    rw [two_mul_thr_div_mul (hL1 _) hsn]
    have h2 : δ / 2 ^ r = 2 * (δ / 2 ^ (r + 1)) := by rw [pow_succ]; field_simp
    rw [h2]
    linarith
  have hL : ∀ q ∈ Finset.Ico 1 (n + 1 + 1), 2 * (δ / 2 ^ (q - 1)) * √(entropyLog (M q)) +
      2 * (t (q - 1) / Real.sqrt n) * entropyLog (M q) ≤
        8 * (δ / 2 ^ q * √(entropyLog (M q))) := by
    intro q hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := (Finset.mem_Ico.1 hq).1; omega⟩
    show 2 * (δ / 2 ^ (r + 1 - 1)) * √(entropyLog (M (r + 1))) +
      2 * (Real.sqrt n * ((δ / 2 ^ (r + 1 - 1)) / √(entropyLog (M (r + 1 - 1 + 1)))) /
        Real.sqrt n) * entropyLog (M (r + 1)) ≤ _
    simp only [Nat.add_sub_cancel]
    rw [two_mul_thr_div_mul (hL1 _) hsn]
    have h2 : δ / 2 ^ r = 2 * (δ / 2 ^ (r + 1)) := by rw [pow_succ]; field_simp
    rw [h2]
    linarith
  have hc : ∑ q ∈ range (n + 1 + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q)
      + 2 * Real.sqrt n * t (n + 1) ≤
      2 * ∑ q ∈ range (n + 1 + 1), δ / 2 ^ q * √(entropyLog (M (q + 1))) + δ := by
    have h1 : ∑ q ∈ range (n + 1 + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q) =
        2 * ∑ q ∈ range (n + 1 + 1), δ / 2 ^ q * √(entropyLog (M (q + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      exact two_mul_sq_div_thr (by positivity) (hsL _) hsn
    rw [h1]
    have h2 := two_mul_sqrt_mul_thr_le (n := n) hδ (hsL1 (n + 1 + 1))
    have h3 : 2 * Real.sqrt n * t (n + 1) =
        2 * Real.sqrt n * (Real.sqrt n * (δ / 2 ^ (n + 1) / √(entropyLog (M (n + 1 + 1))))) :=
      rfl
    linarith
  calc _ ≤ ENNReal.ofReal (2 * δ * √(entropyLog (M 0)) +
          2 * (1 / Real.sqrt n) * entropyLog (M 0)) +
        (ENNReal.ofReal (2 * δ * √(entropyLog (M 0)) +
          2 * (1 / Real.sqrt n) * entropyLog (M 0)) +
          ∑ q ∈ Finset.Ico 1 (n + 1 + 1), ENNReal.ofReal (6 * (δ / 2 ^ q * √(entropyLog (M q))))) +
        ∑ q ∈ Finset.Ico 1 (n + 1 + 1), ENNReal.ofReal (8 * (δ / 2 ^ q * √(entropyLog (M q)))) +
        ENNReal.ofReal (2 * ∑ q ∈ range (n + 1 + 1), δ / 2 ^ q * √(entropyLog (M (q + 1)))
          + δ) := by
        gcongr with q hq q hq
        · exact hB q hq
        · exact hL q hq
    _ = ENNReal.ofReal ((2 * δ * √(entropyLog (M 0)) +
          2 * (1 / Real.sqrt n) * entropyLog (M 0)) +
        ((2 * δ * √(entropyLog (M 0)) + 2 * (1 / Real.sqrt n) * entropyLog (M 0)) +
          6 * ∑ q ∈ Finset.Ico 1 (n + 1 + 1), δ / 2 ^ q * √(entropyLog (M q))) +
        8 * ∑ q ∈ Finset.Ico 1 (n + 1 + 1), δ / 2 ^ q * √(entropyLog (M q)) +
        (2 * ∑ q ∈ range (n + 1 + 1), δ / 2 ^ q * √(entropyLog (M (q + 1))) + δ)) := by
        have hl0 := hL1 0
        rw [Finset.mul_sum _ _ (6 : ℝ), Finset.mul_sum _ _ (8 : ℝ),
          ← ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity),
          ← ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hS := sum_dyadic_prod_entropy_le hδ hJ' (n + 1)
        have hS' := sum_Ico_dyadic_prod_entropy_le_half (adm := BernsteinAdmissible P)
          (size := bernsteinBracketSize P) hδ.le F (n + 1)
        have hF4 := mul_sqrt_entropyLog_dyadicCount_zero_le hδ hJ'
        have hδJ := le_toReal_bracketingIntegral (adm := BernsteinAdmissible P)
          (size := bernsteinBracketSize P) δ hJ'
        have hM0 : M 0 = dyadicCount (BernsteinAdmissible P) (bernsteinBracketSize P) δ F 0 := by
          simp [hM, dyadicProd]
        rw [← hM0] at hF4 ⊢
        rw [← hM] at hS hS'
        change _ ≤ J at hF4 hδJ
        change _ ≤ 8 * J at hS
        have h4 : 4 * entropyLog (M 0) / Real.sqrt n =
            2 * (2 * (1 / Real.sqrt n) * entropyLog (M 0)) := by ring
        rw [h4]
        linarith

/-- `entropyLog` is monotone on `ℕ`. -/
theorem entropyLog_mono {a b : ℕ} (h : a ≤ b) : entropyLog a ≤ entropyLog b := by
  unfold entropyLog
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, Real.log_zero, add_zero]
    linarith [Real.log_natCast_nonneg b]
  · have := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h : (a : ℝ) ≤ b)
    linarith

/-- `77 √2 ≤ 109`. -/
private theorem seventySeven_mul_sqrt_two_le : 77 * Real.sqrt 2 ≤ 109 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- `109 √2 ≤ 155`. -/
private theorem oneHundredNine_mul_sqrt_two_le : 109 * Real.sqrt 2 ≤ 155 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-! ### The `L₂(P)` form for bounded classes -/

/-- **`L₂(P)` bracketing maximal inequality for bounded classes with the root term explicit.**
If every `h ∈ 𝓗` is measurable with `|h| ≤ M` and `‖h‖_{P,2} ≤ δ`, and
`J̃ = J̃_[](δ, 𝓗, L₂(P)) < ∞`, then
`E* ‖𝔾ₙ‖_𝓗 ≤ 109 J̃ + 8 M (1 + log N_[](δ, 𝓗, L₂(P))) / √n`.
This is the library's Theorem 2.14.18′ (van der Vaart and Wellner 2023, p. 339) with the root
term explicit (`outerLIntegral_empProcSup_le_bracketing_entropy_of_ne_top`), applied to `𝓗`
scaled by `1/(2M)`, where `‖·‖_{P,B} ≤ √2 ‖·‖_{P,2}`. Since `δ √(1 + log N_[](δ)) ≤ J̃`, the last
term is at most `8 M J̃² / (δ² √n)`, which recovers Theorem 2.14.17′ (p. 338); the explicit form
is what the proof of Theorem 2.14.16 (pp. 340–341) needs at the truncation level
`M ≍ √n δ / √(1 + log N_[](δ))`. -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_entropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] (𝓗 : Set (𝒳 → ℝ)) {n : ℕ} {δ M : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hM : 0 < M)
    (h𝓗 : ∀ h ∈ 𝓗, Measurable h ∧ (∀ x, |h x| ≤ M) ∧ eLpNorm h 2 P ≤ ENNReal.ofReal δ)
    (hJ : l2BracketingIntegral P δ 𝓗 ≠ ⊤) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓗) ≤
      ENNReal.ofReal (109 * (l2BracketingIntegral P δ 𝓗).toReal +
        8 * M * entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat /
          Real.sqrt n) := by
  set c := 2 * M with hcdef
  have hc : 0 < c := by positivity
  set H := (fun f => c⁻¹ • f) '' 𝓗 with hHdef
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  set δB := Real.sqrt 2 * (δ / c) with hδBdef
  have hδB : 0 < δB := by positivity
  have hHhalf : ∀ h ∈ H, ∀ x, |h x| ≤ 1 / 2 := by
    rintro _ ⟨f, hf, rfl⟩ x
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc]
    rw [inv_mul_le_iff₀ hc, hcdef]
    linarith [(h𝓗 f hf).2.1 x]
  have hH : ∀ h ∈ H, Measurable h ∧ bernsteinFun P h ≤ ENNReal.ofReal δB := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hm, -, h2⟩ := h𝓗 f hf
    refine ⟨hm.const_smul _, (bernsteinFun_le_sqrt_two_mul_eLpNorm P fun x =>
      (hHhalf _ ⟨f, hf, rfl⟩ x).trans (by norm_num)).trans ?_⟩
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hc.le), hδBdef,
      ENNReal.ofReal_mul hs2.le, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    gcongr
  set J := l2BracketingIntegral P δ 𝓗 with hJdef
  set j := J.toReal with hjdef
  have hj : 0 ≤ j := ENNReal.toReal_nonneg
  have hJj : J = ENNReal.ofReal j := (ENNReal.ofReal_toReal hJ).symm
  -- the Bernstein bracketing integral of the scaled class
  have hJB : bBracketingIntegral P δB H ≤ ENNReal.ofReal (Real.sqrt 2 * c⁻¹ * j) := by
    calc bBracketingIntegral P δB H
        ≤ ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral P (δ / c) H :=
          bBracketingIntegral_le_sqrt_two_mul_l2BracketingIntegral P hHhalf (δ / c)
      _ ≤ ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal c⁻¹ * J) := by
          gcongr
          exact l2BracketingIntegral_inv_smul_image_le P hc δ 𝓗
      _ = ENNReal.ofReal (Real.sqrt 2 * c⁻¹ * j) := by
          rw [hJj, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ← ENNReal.ofReal_mul hs2.le,
            mul_assoc]
  have hJBt : bBracketingIntegral P δB H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJB
  have hJBr : (bBracketingIntegral P δB H).toReal ≤ Real.sqrt 2 * c⁻¹ * j :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hJB
  -- the bracketing number at level `0`
  have hN : l2BracketingNumber P (ENNReal.ofReal δ) 𝓗 ≠ ⊤ :=
    bracketingNumber_ne_top_of_bracketingIntegral_ne_top (adm := L2Admissible P)
      (size := l2BracketSize P) hδ hJ hδ
  have hNB : bracketingNumber (BernsteinAdmissible P) (bernsteinBracketSize P)
      (ENNReal.ofReal (δB / 2 ^ 0)) H ≤ l2BracketingNumber P (ENNReal.ofReal δ) 𝓗 := by
    rw [pow_zero, div_one]
    refine (bracketingNumber_bernstein_le_l2BracketingNumber P hHhalf (δ / c)).trans ?_
    refine l2BracketingNumber_smul_image_le P (inv_pos.2 hc) (le_of_eq ?_) 𝓗
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), div_eq_inv_mul]
  have hLB : entropyLog (dyadicCount (BernsteinAdmissible P) (bernsteinBracketSize P) δB H 0) ≤
      entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat :=
    entropyLog_mono (ENat.toNat_le_toNat hNB hN)
  have hmax := outerLIntegral_empProcSup_le_bracketing_entropy_of_ne_top P hn hδB hH hJBt
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set L := entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat with hLdef
  set LB := entropyLog (dyadicCount (BernsteinAdmissible P) (bernsteinBracketSize P) δB H 0)
  have hLB0 : 0 ≤ LB := zero_le_one.trans (one_le_entropyLog _)
  calc outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓗)
      = outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
          (fun x => ENNReal.ofReal c * empProcSup P H x) := by
        congr 1
        funext x
        exact empProcSup_eq_mul_inv_smul_image P hc 𝓗 x
    _ ≤ ENNReal.ofReal c * outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P H) :=
        outerLIntegral_const_mul_le _ _
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal
          (77 * (bBracketingIntegral P δB H).toReal + 4 * LB / Real.sqrt n) := by
        gcongr
    _ = ENNReal.ofReal (c * (77 * (bBracketingIntegral P δB H).toReal +
          4 * LB / Real.sqrt n)) := (ENNReal.ofReal_mul hc.le).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : c * (77 * (bBracketingIntegral P δB H).toReal) ≤ 77 * Real.sqrt 2 * j := by
          have := mul_le_mul_of_nonneg_left hJBr (by positivity : (0 : ℝ) ≤ 77 * c)
          calc c * (77 * (bBracketingIntegral P δB H).toReal)
              ≤ 77 * c * (Real.sqrt 2 * c⁻¹ * j) := by linarith
            _ = 77 * Real.sqrt 2 * j := by field_simp
        have h2 : 77 * Real.sqrt 2 * j ≤ 109 * j :=
          mul_le_mul_of_nonneg_right seventySeven_mul_sqrt_two_le hj
        have h3 : c * (4 * LB / Real.sqrt n) ≤ 8 * M * L / Real.sqrt n := by
          rw [hcdef, show 2 * M * (4 * LB / Real.sqrt n) = 8 * M * LB / Real.sqrt n by ring]
          gcongr
        nlinarith

/-! ### Bracketing numbers of truncated classes and of differences -/

/-- Restricting to a measurable set does not increase `L₂(P)` bracketing numbers:
`N_[](ε, {f 1_s : f ∈ 𝓕}, L₂(P)) ≤ N_[](ε, 𝓕, L₂(P))` (truncate each bracket). -/
theorem l2BracketingNumber_indicator_image_le (P : Measure 𝒳) {s : Set 𝒳} (hs : MeasurableSet s)
    (ε : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) :
    l2BracketingNumber P ε ((fun f => s.indicator f) '' 𝓕) ≤ l2BracketingNumber P ε 𝓕 := by
  unfold l2BracketingNumber bracketingNumber
  refine le_iInf₂ fun m ⟨b, hb⟩ => iInf₂_le_of_le m ?_ le_rfl
  refine ⟨fun i => (s.indicator (b i).1, s.indicator (b i).2), fun i => ?_, ?_⟩
  · obtain ⟨⟨hl, hu, hl2, hu2⟩, hlu, hsize⟩ := hb.1 i
    refine ⟨⟨hl.indicator hs, hu.indicator hs, hl2.indicator hs.nullMeasurableSet,
      hu2.indicator hs.nullMeasurableSet⟩, fun x => ?_, ?_⟩
    · by_cases hx : x ∈ s
      · simp only [indicator_of_mem hx]; exact hlu x
      · simp only [indicator_of_notMem hx]; exact le_rfl
    · have he : s.indicator (b i).2 - s.indicator (b i).1 = s.indicator ((b i).2 - (b i).1) := by
        funext x; by_cases hx : x ∈ s <;> simp [hx]
      show eLpNorm (s.indicator (b i).2 - s.indicator (b i).1) 2 P < ε
      rw [he]
      exact (eLpNorm_indicator_le _ hs.nullMeasurableSet).trans_lt hsize
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨i, hl, hu⟩ := hb.2 f hf
    refine ⟨i, fun x => ?_, fun x => ?_⟩ <;> by_cases hx : x ∈ s <;> simp [hx, hl x, hu x]

/-- `J̃_[](δ, {f 1_s : f ∈ 𝓕}, L₂(P)) ≤ J̃_[](δ, 𝓕, L₂(P))` for measurable `s`. -/
theorem l2BracketingIntegral_indicator_image_le (P : Measure 𝒳) {s : Set 𝒳}
    (hs : MeasurableSet s) (δ : ℝ) (𝓕 : Set (𝒳 → ℝ)) :
    l2BracketingIntegral P δ ((fun f => s.indicator f) '' 𝓕) ≤ l2BracketingIntegral P δ 𝓕 :=
  lintegral_mono fun _ => entropyIntegrand_mono (l2BracketingNumber_indicator_image_le P hs _ 𝓕)

/-- **Differences with representatives.** If every `g ∈ 𝓓` is `h − rᵢ` for some `h ∈ 𝓗` and one
of `N` fixed square-integrable measurable functions `rᵢ`, then
`N_[](ε, 𝓓, L₂(P)) ≤ N · N_[](ε, 𝓗, L₂(P))` (shift each bracket by each `rᵢ`). -/
theorem l2BracketingNumber_sub_rep_le (P : Measure 𝒳) {𝓗 𝓓 : Set (𝒳 → ℝ)} {N : ℕ}
    (r : Fin N → 𝒳 → ℝ) (hr : ∀ i, Measurable (r i) ∧ MemLp (r i) 2 P)
    (h𝓓 : ∀ g ∈ 𝓓, ∃ i, ∃ h ∈ 𝓗, g = h - r i) (ε : ℝ≥0∞) :
    l2BracketingNumber P ε 𝓓 ≤ N * l2BracketingNumber P ε 𝓗 := by
  by_cases hN0 : N = 0
  · subst hN0
    have h𝓓e : 𝓓 = ∅ := eq_empty_of_forall_notMem fun g hg => by
      obtain ⟨i, -⟩ := h𝓓 g hg
      exact i.elim0
    subst h𝓓e
    unfold l2BracketingNumber bracketingNumber
    refine (iInf₂_le 0 ⟨Fin.elim0, fun i => i.elim0, fun g hg => hg.elim⟩).trans ?_
    simp
  by_cases htop : l2BracketingNumber P ε 𝓗 = ⊤
  · rw [htop, ENat.mul_top (by exact_mod_cast hN0)]
    exact le_top
  obtain ⟨c, hc⟩ := exists_cover_of_bracketingNumber_ne_top htop
  set m := (l2BracketingNumber P ε 𝓗).toNat with hm
  let e := finProdFinEquiv (m := N) (n := m)
  let b : Fin (N * m) → (𝒳 → ℝ) × (𝒳 → ℝ) := fun k =>
    ((c (e.symm k).2).1 - r (e.symm k).1, (c (e.symm k).2).2 - r (e.symm k).1)
  have hcov : IsBracketCover (L2Admissible P) (l2BracketSize P) ε 𝓓 b := by
    refine ⟨fun k => ?_, fun g hg => ?_⟩
    · obtain ⟨⟨hl, hu, hl2, hu2⟩, hlu, hsize⟩ := hc.1 (e.symm k).2
      obtain ⟨hrm, hr2⟩ := hr (e.symm k).1
      refine ⟨⟨hl.sub hrm, hu.sub hrm, hl2.sub hr2, hu2.sub hr2⟩, fun x => ?_, ?_⟩
      · exact sub_le_sub_right (hlu x) _
      · show eLpNorm (((c (e.symm k).2).2 - r (e.symm k).1) -
          ((c (e.symm k).2).1 - r (e.symm k).1)) 2 P < ε
        rw [sub_sub_sub_cancel_right]
        exact hsize
    · obtain ⟨i, h, hh, rfl⟩ := h𝓓 g hg
      obtain ⟨j, hl, hu⟩ := hc.2 h hh
      refine ⟨e (i, j), fun x => ?_, fun x => ?_⟩
      · simp only [b, Equiv.symm_apply_apply, Pi.sub_apply]
        exact sub_le_sub_right (hl x) _
      · simp only [b, Equiv.symm_apply_apply, Pi.sub_apply]
        exact sub_le_sub_right (hu x) _
  calc l2BracketingNumber P ε 𝓓 ≤ ((N * m : ℕ) : ℕ∞) := by
        unfold l2BracketingNumber bracketingNumber
        exact iInf₂_le _ ⟨b, hcov⟩
    _ = N * l2BracketingNumber P ε 𝓗 := by rw [Nat.cast_mul, hm, ENat.natCast_toNat htop]

/-- For the differences of `l2BracketingNumber_sub_rep_le` with `N = N_[](δ, 𝓗, L₂(P))`:
`J̃_[](δ, 𝓓, L₂(P)) ≤ √2 J̃_[](δ, 𝓗, L₂(P))`, since `N_[](ε, 𝓓) ≤ N_[](ε, 𝓗)²` for `ε ≤ δ`. -/
theorem l2BracketingIntegral_sub_rep_le (P : Measure 𝒳) {𝓗 𝓓 : Set (𝒳 → ℝ)} {δ : ℝ}
    (hδ : 0 < δ) (hJ : l2BracketingIntegral P δ 𝓗 ≠ ⊤)
    (r : Fin (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat → 𝒳 → ℝ)
    (hr : ∀ i, Measurable (r i) ∧ MemLp (r i) 2 P)
    (h𝓓 : ∀ g ∈ 𝓓, ∃ i, ∃ h ∈ 𝓗, g = h - r i) :
    l2BracketingIntegral P δ 𝓓 ≤ ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral P δ 𝓗 := by
  unfold l2BracketingIntegral bracketingIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_
  have hεt : bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓗 ≠ ⊤ :=
    bracketingNumber_ne_top_of_bracketingIntegral_ne_top hδ hJ hε.1
  set k := (bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓗).toNat
    with hk
  have hNk : (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat ≤ k :=
    ENat.toNat_le_toNat (bracketingNumber_antitone_radius (ENNReal.ofReal_le_ofReal hε.2)) hεt
  have hle : bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓓 ≤
      ((k ^ 2 : ℕ) : ℕ∞) := by
    refine (l2BracketingNumber_sub_rep_le P r hr h𝓓 _).trans ?_
    change _ * bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓗 ≤ _
    rw [← ENat.natCast_toNat hεt, ← hk, ← Nat.cast_mul, sq]
    exact Nat.cast_le.2 (Nat.mul_le_mul_right _ hNk)
  have h := entropyIntegrand_le_of_le_sq hle
  rw [hk, ENat.natCast_toNat hεt] at h
  exact h

/-- `1 + log N_[](δ, 𝓓) ≤ 2 (1 + log N_[](δ, 𝓗))` for the differences of
`l2BracketingNumber_sub_rep_le` with `N = N_[](δ, 𝓗, L₂(P)) < ∞`. -/
theorem entropyLog_l2BracketingNumber_sub_rep_le (P : Measure 𝒳) {𝓗 𝓓 : Set (𝒳 → ℝ)} {δ : ℝ}
    (hδt : l2BracketingNumber P (ENNReal.ofReal δ) 𝓗 ≠ ⊤)
    (r : Fin (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat → 𝒳 → ℝ)
    (hr : ∀ i, Measurable (r i) ∧ MemLp (r i) 2 P)
    (h𝓓 : ∀ g ∈ 𝓓, ∃ i, ∃ h ∈ 𝓗, g = h - r i) :
    entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓓).toNat ≤
      2 * entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat := by
  have hle : l2BracketingNumber P (ENNReal.ofReal δ) 𝓓 ≤
      (((l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat *
        (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat : ℕ) : ℕ∞) := by
    refine (l2BracketingNumber_sub_rep_le P r hr h𝓓 _).trans (le_of_eq ?_)
    rw [Nat.cast_mul, ENat.natCast_toNat hδt]
  have h1 := entropyLog_mono (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _))
  rw [ENat.toNat_natCast] at h1
  linarith [entropyLog_mul_le (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat
    (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat]

/-! ### The first step: representatives of a bracket cover -/

/-- `P g² ≤ σ²` when `‖g‖_{P,2} ≤ σ`. -/
theorem integral_sq_le_sq_of_eLpNorm_le (P : Measure 𝒳) {g : 𝒳 → ℝ} (hg : MemLp g 2 P)
    {σ : ℝ} (hσ : 0 ≤ σ) (h : eLpNorm g 2 P ≤ ENNReal.ofReal σ) : ∫ x, g x ^ 2 ∂P ≤ σ ^ 2 := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at h
  have heq : ∫ x, ‖g x‖ ^ (ENNReal.toReal 2) ∂P = ∫ x, g x ^ 2 ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq, ENNReal.toReal_ofNat, ENNReal.ofReal_le_ofReal_iff hσ] at h
  have hI : 0 ≤ ∫ x, g x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have hs : (∫ x, g x ^ 2 ∂P) ^ (2⁻¹ : ℝ) = Real.sqrt (∫ x, g x ^ 2 ∂P) := by
    rw [Real.sqrt_eq_rpow, one_div]
  rw [hs] at h
  calc ∫ x, g x ^ 2 ∂P = Real.sqrt (∫ x, g x ^ 2 ∂P) ^ 2 := (Real.sq_sqrt hI).symm
    _ ≤ σ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- A measurable function with `|g| ≤ K` is in `L₂(P)` for finite `P`. -/
theorem memLp_two_of_abs_le (P : Measure 𝒳) [IsFiniteMeasure P] {g : 𝒳 → ℝ}
    (hg : Measurable g) {K : ℝ} (hK : ∀ x, |g x| ≤ K) : MemLp g 2 P :=
  MemLp.of_bound hg.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)

/-- **The first step of the proof of Theorem 2.14.16** (van der Vaart and Wellner 2023,
pp. 340–341), for a class bounded by `K`. If every `h ∈ 𝓗` is measurable with `|h| ≤ K` and
`‖h‖_{P,2} ≤ σ`, and `J̃ = J̃_[](δ, 𝓗, L₂(P)) < ∞`, then with `L = 1 + log N_[](δ, 𝓗, L₂(P))`:
`E* ‖𝔾ₙ‖_𝓗 ≤ 2 σ √L + 34 K L / √n + 155 J̃`.
Proof: pick a minimal cover by `N` brackets of size `< δ` and a representative `fᵢ ∈ 𝓗` in each
nonempty bracket; then `‖𝔾ₙ‖_𝓗 ≤ maxᵢ |𝔾ₙ fᵢ| + ‖𝔾ₙ‖_𝓓` for the differences
`𝓓 = {h − fᵢ}`. Bernstein's inequality bounds the first term by `2 σ √L + 2 K L / √n`, and
`outerLIntegral_empProcSup_le_l2Bracketing_entropy` the second, since `|h − fᵢ| ≤ 2K`,
`‖h − fᵢ‖_{P,2} < δ` and `N_[](ε, 𝓓) ≤ N_[](ε, 𝓗)²` for `ε ≤ δ`. -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_root (P : Measure 𝒳) [IsProbabilityMeasure P]
    (𝓗 : Set (𝒳 → ℝ)) {n : ℕ} {δ σ K : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hσ : 0 < σ) (hK : 0 < K)
    (h𝓗 : ∀ h ∈ 𝓗, Measurable h ∧ (∀ x, |h x| ≤ K) ∧ eLpNorm h 2 P ≤ ENNReal.ofReal σ)
    (hJ : l2BracketingIntegral P δ 𝓗 ≠ ⊤) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓗) ≤
      ENNReal.ofReal
        (2 * σ * √(entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat) +
          34 * K * entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat / Real.sqrt n +
          155 * (l2BracketingIntegral P δ 𝓗).toReal) := by
  classical
  rcases Set.eq_empty_or_nonempty 𝓗 with rfl | ⟨h₀, hh₀⟩
  · refine (outerLIntegral_le_lintegral (U := fun _ => 0) measurable_const fun x => ?_).trans ?_
    · simp [empProcSup]
    · simp
  have hNt : l2BracketingNumber P (ENNReal.ofReal δ) 𝓗 ≠ ⊤ :=
    bracketingNumber_ne_top_of_bracketingIntegral_ne_top (adm := L2Admissible P)
      (size := l2BracketSize P) hδ hJ hδ
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top hNt
  set N := (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat with hNdef
  set L := entropyLog N with hLdef
  let inB : Fin N → (𝒳 → ℝ) → Prop := fun i h => (b i).1 ≤ h ∧ h ≤ (b i).2
  let rep : Fin N → 𝒳 → ℝ := fun i => if hi : ∃ h ∈ 𝓗, inB i h then hi.choose else 0
  have hrep_spec : ∀ i, (∃ h ∈ 𝓗, inB i h) → rep i ∈ 𝓗 ∧ inB i (rep i) := fun i hi => by
    simp only [rep, hi, ↓reduceDIte]
    exact hi.choose_spec
  have hrep : ∀ i, Measurable (rep i) ∧ (∀ x, |rep i x| ≤ K) ∧
      eLpNorm (rep i) 2 P ≤ ENNReal.ofReal σ := by
    intro i
    by_cases hi : ∃ h ∈ 𝓗, inB i h
    · exact h𝓗 _ (hrep_spec i hi).1
    · simp only [rep, hi, ↓reduceDIte]
      exact ⟨measurable_const, fun x => by simp [hK.le], by simp⟩
  have hrepL : ∀ i, MemLp (rep i) 2 P := fun i => memLp_two_of_abs_le P (hrep i).1 (hrep i).2.1
  have hidx : ∀ h ∈ 𝓗, ∃ i, inB i h := fun h hh => hb.2 h hh
  have : Nonempty (Fin N) := ⟨(hidx h₀ hh₀).choose⟩
  set 𝓓 : Set (𝒳 → ℝ) := {g | ∃ i, ∃ h ∈ 𝓗, inB i h ∧ g = h - rep i} with h𝓓def
  -- the pointwise decomposition
  have hsplit : ∀ x : Fin n → 𝒳, empProcSup P 𝓗 x ≤
      (⨆ i, ENNReal.ofReal |empProc P (rep i) x|) + empProcSup P 𝓓 x := by
    intro x
    refine iSup₂_le fun h hh => ?_
    obtain ⟨i, hi⟩ := hidx h hh
    have hhI : Integrable h P :=
      (memLp_two_of_abs_le P (h𝓗 h hh).1 (h𝓗 h hh).2.1).integrable one_le_two
    have hrI : Integrable (rep i) P := (hrepL i).integrable one_le_two
    have hmem : h - rep i ∈ 𝓓 := ⟨i, h, hh, hi, rfl⟩
    have heq : empProc P h x = empProc P (rep i) x + empProc P (h - rep i) x := by
      rw [← empProc_add P hrI (hhI.sub hrI)]
      congr 1
      abel
    rw [heq]
    calc ENNReal.ofReal |empProc P (rep i) x + empProc P (h - rep i) x|
        ≤ ENNReal.ofReal (|empProc P (rep i) x| + |empProc P (h - rep i) x|) :=
          ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |empProc P (rep i) x| + ENNReal.ofReal |empProc P (h - rep i) x| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := add_le_add (le_iSup (fun i => ENNReal.ofReal |empProc P (rep i) x|) i)
          (le_iSup₂_of_le (h - rep i) hmem le_rfl)
  -- the root term
  have hm0 := BracketChain.measurable_iSup_abs_empProc (P := P) rep (fun i => (hrep i).1) n
  have hroot := lintegral_iSup_empProc_le_of_bounded P rep (fun i => (hrep i).1) hσ hK
    (fun i x => (hrep i).2.1 x)
    (fun i => integral_sq_le_sq_of_eLpNorm_le P (hrepL i) hσ.le (hrep i).2.2) hn
  simp only [Fintype.card_fin] at hroot
  have hLe : 1 + Real.log N = L := rfl
  rw [hLe] at hroot
  -- the differences
  have h𝓓 : ∀ g ∈ 𝓓, Measurable g ∧ (∀ x, |g x| ≤ 2 * K) ∧
      eLpNorm g 2 P ≤ ENNReal.ofReal δ := by
    rintro _ ⟨i, h, hh, hi, rfl⟩
    have hri := (hrep_spec i ⟨h, hh, hi⟩).2
    obtain ⟨hm, hbd, -⟩ := h𝓗 h hh
    refine ⟨hm.sub (hrep i).1, fun x => ?_, ?_⟩
    · have h1 := (hrep i).2.1 x
      rw [Pi.sub_apply]
      exact (abs_sub _ _).trans (by linarith [hbd x])
    · obtain ⟨-, -, hsize⟩ := hb.1 i
      refine (eLpNorm_mono_real (hm.sub (hrep i).1).aestronglyMeasurable fun x => ?_).trans
        hsize.le
      rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply]
      have := hi.1 x; have := hi.2 x; have := hri.1 x; have := hri.2 x
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h𝓓r : ∀ g ∈ 𝓓, ∃ i, ∃ h ∈ 𝓗, g = h - rep i := by
    rintro _ ⟨i, h, hh, -, rfl⟩
    exact ⟨i, h, hh, rfl⟩
  have hrr : ∀ i, Measurable (rep i) ∧ MemLp (rep i) 2 P := fun i => ⟨(hrep i).1, hrepL i⟩
  have hJD := l2BracketingIntegral_sub_rep_le P hδ hJ rep hrr h𝓓r
  have hJDt : l2BracketingIntegral P δ 𝓓 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ) hJD
  have hLD := entropyLog_l2BracketingNumber_sub_rep_le P hNt rep hrr h𝓓r
  have hD := outerLIntegral_empProcSup_le_l2Bracketing_entropy P 𝓓 hn hδ
    (by positivity : 0 < 2 * K) h𝓓 hJDt
  set j := (l2BracketingIntegral P δ 𝓗).toReal with hjdef
  have hj : 0 ≤ j := ENNReal.toReal_nonneg
  have hjD : (l2BracketingIntegral P δ 𝓓).toReal ≤ Real.sqrt 2 * j := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hJD.trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), hjdef, ENNReal.ofReal_toReal hJ]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL1 : 1 ≤ L := one_le_entropyLog _
  calc outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓗)
      ≤ outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
          (fun x => (⨆ i, ENNReal.ofReal |empProc P (rep i) x|) + empProcSup P 𝓓 x) :=
        outerLIntegral_mono hsplit
    _ ≤ outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
          (fun x => ⨆ i, ENNReal.ofReal |empProc P (rep i) x|) +
        outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓓) :=
        outerLIntegral_add_le _ _
    _ ≤ ENNReal.ofReal (2 * σ * Real.sqrt L + 2 * (K / Real.sqrt n) * L) +
        ENNReal.ofReal (109 * (l2BracketingIntegral P δ 𝓓).toReal +
          8 * (2 * K) * entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓓).toNat /
            Real.sqrt n) := by
        rw [outerLIntegral_of_measurable hm0]
        exact add_le_add hroot hD
    _ ≤ _ := by
        have hLD0 : 0 ≤ entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓓).toNat :=
          zero_le_one.trans (one_le_entropyLog _)
        rw [← ENNReal.ofReal_add
          (add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
            (mul_nonneg (by positivity) (by linarith)))
          (add_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hLD0) hsn.le))]
        apply ENNReal.ofReal_le_ofReal
        set LD := entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓓).toNat
        have h1 : 109 * (l2BracketingIntegral P δ 𝓓).toReal ≤ 155 * j := by
          have := oneHundredNine_mul_sqrt_two_le
          nlinarith
        have h2 : 8 * (2 * K) * LD / Real.sqrt n ≤ 32 * K * L / Real.sqrt n := by
          rw [div_le_div_iff_of_pos_right hsn]
          nlinarith
        have h3 : 2 * (K / Real.sqrt n) * L + 32 * K * L / Real.sqrt n =
            34 * K * L / Real.sqrt n := by ring
        linarith

/-! ### Theorem 2.14.16 -/

/-- `δ √(1 + log N_[](δ, 𝓕, L₂(P))) ≤ J̃_[](δ, 𝓕, L₂(P))`, in extended values. -/
theorem ofReal_mul_sqrt_entropyLog_le_l2BracketingIntegral (P : Measure 𝒳) {δ : ℝ} (hδ : 0 < δ)
    (𝓕 : Set (𝒳 → ℝ)) :
    ENNReal.ofReal (δ * √(entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓕).toNat)) ≤
      l2BracketingIntegral P δ 𝓕 := by
  by_cases hJ : l2BracketingIntegral P δ 𝓕 = ⊤
  · rw [hJ]; exact le_top
  have h := mul_sqrt_entropyLog_dyadicCount_zero_le (adm := L2Admissible P)
    (size := l2BracketSize P) hδ hJ
  have h0 : dyadicCount (L2Admissible P) (l2BracketSize P) δ 𝓕 0 =
      (l2BracketingNumber P (ENNReal.ofReal δ) 𝓕).toNat := by
    simp [dyadicCount, l2BracketingNumber]
  rw [h0] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hJ).2 h

/-- **Theorem 2.14.16** (van der Vaart and Wellner 2023, p. 337), first inequality, in
nonstandardized form, with explicit constants. Let `𝓕` be a class of measurable functions with
`|f| ≤ G` for a measurable `G` and `‖f‖_{P,2} ≤ σ` for every `f ∈ 𝓕`, and let `δ > 0`,
`N = N_[](δ, 𝓕, L₂(P))`, `L = 1 + log N` and `a = δ / √L`. Then
`E* ‖𝔾ₙ‖_𝓕 ≤ 191 J̃_[](δ, 𝓕, L₂(P)) + 2 σ √L + 2 √n P G 1{G > √n a}`.

With `δ` replaced by `δ ‖F‖_{P,2}` this is the book's first display
(`outerLIntegral_empProcSup_le_l2Bracketing_envelope_std`). Deviations: the book's constant is
unspecified; its `sup_f ‖f‖_{P,2}` is any bound `σ`; `G` need not be square integrable (only
`|f| ≤ G` is used, and the bound is trivial when `P G 1{G > √n a} = ∞`). The proof follows the
book's decomposition with the chaining step taken from the library's Theorem 2.14.18′ (see the
module docstring). -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_envelope (P : Measure 𝒳)
    [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) {G : 𝒳 → ℝ} (hGm : Measurable G) {n : ℕ}
    {δ σ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ G x) ∧ eLpNorm f 2 P ≤ ENNReal.ofReal σ) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕) ≤
      191 * l2BracketingIntegral P δ 𝓕 +
        ENNReal.ofReal
          (2 * σ * √(entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓕).toNat)) +
        2 * ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, {z | Real.sqrt n * (δ /
          √(entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓕).toNat)) < G z}.indicator
            (fun z => ENNReal.ofReal (G z)) z ∂P := by
  set L := entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓕).toNat with hLdef
  have hL1 : 1 ≤ L := one_le_entropyLog _
  have hsL : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set K := Real.sqrt n * (δ / √L) with hKdef
  have hK : 0 < K := by positivity
  set q : 𝒳 → ℝ≥0∞ := {z | K < G z}.indicator (fun z => ENNReal.ofReal (G z)) with hqdef
  have hsetm : MeasurableSet {z | K < G z} := measurableSet_lt measurable_const hGm
  have hqm : Measurable q := (ENNReal.measurable_ofReal.comp hGm).indicator hsetm
  set J := l2BracketingIntegral P δ 𝓕 with hJdef
  by_cases hJ : J = ⊤
  · rw [hJ, ENNReal.mul_top (by norm_num), top_add, top_add]
    exact le_top
  by_cases hq : ∫⁻ z, q z ∂P = ⊤
  · rw [hq, ENNReal.mul_top (mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.2 hsn).ne'), add_top]
    exact le_top
  -- the real tail function
  set qR : 𝒳 → ℝ := {z | K < G z}.indicator G with hqRdef
  have hqR0 : ∀ z, 0 ≤ qR z := fun z => by
    by_cases hz : K < G z
    · rw [hqRdef, indicator_of_mem (show z ∈ {z | K < G z} from hz)]; linarith
    · rw [hqRdef, indicator_of_notMem (show z ∉ {z | K < G z} from hz)]
  have hqq : (fun z => ENNReal.ofReal (qR z)) = q := by
    funext z
    by_cases hz : K < G z
    · rw [hqRdef, hqdef, indicator_of_mem (show z ∈ {z | K < G z} from hz),
        indicator_of_mem (show z ∈ {z | K < G z} from hz)]
    · rw [hqRdef, hqdef, indicator_of_notMem (show z ∉ {z | K < G z} from hz),
        indicator_of_notMem (show z ∉ {z | K < G z} from hz), ENNReal.ofReal_zero]
  have hqI : Integrable qR P := by
    refine (integrable_toReal_of_lintegral_ne_top hqm.aemeasurable hq).congr
      (Filter.Eventually.of_forall fun z => ?_)
    rw [← hqq]
    exact ENNReal.toReal_ofReal (hqR0 z)
  -- the truncated class
  set s : Set 𝒳 := {z | G z ≤ K} with hsdef
  have hsm : MeasurableSet s := measurableSet_le hGm measurable_const
  set 𝓗 := (fun f => s.indicator f) '' 𝓕 with h𝓗def
  have h𝓗 : ∀ h ∈ 𝓗, Measurable h ∧ (∀ x, |h x| ≤ K) ∧
      eLpNorm h 2 P ≤ ENNReal.ofReal (σ + δ) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hm, hb, h2⟩ := h𝓕 f hf
    refine ⟨hm.indicator hsm, fun x => ?_, ?_⟩
    · show |s.indicator f x| ≤ K
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]; exact (hb x).trans hx
      · rw [indicator_of_notMem hx, abs_zero]; exact hK.le
    · show eLpNorm (s.indicator f) 2 P ≤ _
      exact (eLpNorm_indicator_le _ hsm.nullMeasurableSet).trans
        (h2.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hJH : l2BracketingIntegral P δ 𝓗 ≤ J := l2BracketingIntegral_indicator_image_le P hsm δ 𝓕
  have hJHt : l2BracketingIntegral P δ 𝓗 ≠ ⊤ := ne_top_of_le_ne_top hJ hJH
  have hNt : l2BracketingNumber P (ENNReal.ofReal δ) 𝓕 ≠ ⊤ :=
    bracketingNumber_ne_top_of_bracketingIntegral_ne_top (adm := L2Admissible P)
      (size := l2BracketSize P) hδ hJ hδ
  have hLH : entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat ≤ L :=
    entropyLog_mono (ENat.toNat_le_toNat (l2BracketingNumber_indicator_image_le P hsm _ 𝓕) hNt)
  have hroot := outerLIntegral_empProcSup_le_l2Bracketing_root P 𝓗 hn hδ (by positivity) hK
    h𝓗 hJHt
  -- the pointwise split
  set T : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt n) *
    ((n : ℝ≥0∞)⁻¹ * ∑ i, q (y i) + ∫⁻ z, q z ∂P) with hTdef
  have hsplit : ∀ y, empProcSup P 𝓕 y ≤ empProcSup P 𝓗 y + T y := by
    intro y
    refine iSup₂_le fun f hf => ?_
    obtain ⟨hm, hb, h2⟩ := h𝓕 f hf
    have hlt : eLpNorm f 2 P < ⊤ := h2.trans_lt ENNReal.ofReal_lt_top
    have hfL : MemLp f 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hlt
    have hfI : Integrable f P := hfL.integrable one_le_two
    set t := {z | K < G z}.indicator f with htdef
    have htI : Integrable t P := hfI.indicator hsetm
    have hsI : Integrable (s.indicator f) P := hfI.indicator hsm
    have hft : f = s.indicator f + t := by
      funext z
      by_cases hz : G z ≤ K
      · rw [Pi.add_apply, indicator_of_mem (show z ∈ s from hz),
          htdef, indicator_of_notMem (show z ∉ {z | K < G z} from not_lt.2 hz), add_zero]
      · rw [Pi.add_apply, indicator_of_notMem (show z ∉ s from hz),
          htdef, indicator_of_mem (show z ∈ {z | K < G z} from lt_of_not_ge hz), zero_add]
    have htq : ∀ z, |t z| ≤ qR z := fun z => by
      by_cases hz : K < G z
      · rw [htdef, hqRdef, indicator_of_mem (show z ∈ {z | K < G z} from hz),
          indicator_of_mem (show z ∈ {z | K < G z} from hz)]
        exact hb z
      · rw [htdef, hqRdef, indicator_of_notMem (show z ∉ {z | K < G z} from hz),
          indicator_of_notMem (show z ∉ {z | K < G z} from hz), abs_zero]
    have hT : ENNReal.ofReal |empProc P t y| ≤ T y := by
      refine (ofReal_abs_empProc_le htI hqI htq y).trans (le_of_eq ?_)
      rw [hTdef]
      simp only [← hqq]
    have hS : ENNReal.ofReal |empProc P (s.indicator f) y| ≤ empProcSup P 𝓗 y :=
      le_iSup₂_of_le (s.indicator f) (mem_image_of_mem _ hf) le_rfl
    rw [empProc_congr P hft y, empProc_add P hsI htI]
    calc ENNReal.ofReal |empProc P (s.indicator f) y + empProc P t y|
        ≤ ENNReal.ofReal (|empProc P (s.indicator f) y| + |empProc P t y|) :=
          ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |empProc P (s.indicator f) y| + ENNReal.ofReal |empProc P t y| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ empProcSup P 𝓗 y + T y := add_le_add hS hT
  have hTm : Measurable T :=
    measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hqm.comp (measurable_pi_apply i))).add measurable_const)
  have hTint : ∫⁻ y, T y ∂(Measure.pi fun _ : Fin n ↦ P) =
      2 * ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, q z ∂P := by
    have hm : Measurable fun y : Fin n → 𝒳 => (n : ℝ≥0∞)⁻¹ * ∑ i, q (y i) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ => hqm.comp (measurable_pi_apply i))
    rw [hTdef, lintegral_const_mul _ (hm.add_const _), lintegral_add_right _ measurable_const,
      lintegral_pi_mean P hqm hn, lintegral_const, measure_univ, mul_one]
    ring
  -- the real bound for the truncated class
  set j := J.toReal with hjdef
  have hJj : J = ENNReal.ofReal j := (ENNReal.ofReal_toReal hJ).symm
  have hδL : δ * √L ≤ j :=
    (ENNReal.ofReal_le_iff_le_toReal hJ).1
      (ofReal_mul_sqrt_entropyLog_le_l2BracketingIntegral P hδ 𝓕)
  have hjH : (l2BracketingIntegral P δ 𝓗).toReal ≤ j := ENNReal.toReal_mono hJ hJH
  set LH := entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓗).toNat with hLHdef
  have hLH1 : 1 ≤ LH := one_le_entropyLog _
  have hreal : 2 * (σ + δ) * √LH + 34 * K * LH / Real.sqrt n +
      155 * (l2BracketingIntegral P δ 𝓗).toReal ≤ 2 * σ * √L + 191 * j := by
    have hsLH : √LH ≤ √L := Real.sqrt_le_sqrt hLH
    have hKL : K * L / Real.sqrt n = δ * √L := by
      calc K * L / Real.sqrt n = δ * (L / √L) := by rw [hKdef]; field_simp
        _ = δ * √L := by rw [Real.div_sqrt]
    have h1 : 34 * K * LH / Real.sqrt n ≤ 34 * (δ * √L) := by
      rw [← hKL]
      have : K * LH ≤ K * L := mul_le_mul_of_nonneg_left hLH hK.le
      calc 34 * K * LH / Real.sqrt n = 34 * (K * LH / Real.sqrt n) := by ring
        _ ≤ 34 * (K * L / Real.sqrt n) := by gcongr
    have h2 : 2 * (σ + δ) * √LH ≤ 2 * σ * √L + 2 * (δ * √L) := by nlinarith
    linarith
  calc outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕)
      ≤ outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (fun y => empProcSup P 𝓗 y + T y) :=
        outerLIntegral_mono hsplit
    _ ≤ outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓗) +
        outerLIntegral (Measure.pi fun _ : Fin n ↦ P) T := outerLIntegral_add_le _ _
    _ ≤ ENNReal.ofReal (2 * σ * √L + 191 * j) +
        2 * ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, q z ∂P := by
        rw [outerLIntegral_of_measurable hTm, hTint]
        exact add_le_add (hroot.trans (ENNReal.ofReal_le_ofReal hreal)) le_rfl
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), add_comm (ENNReal.ofReal _),
          ENNReal.ofReal_mul (by norm_num), hJj]
        norm_num

/-- **Theorem 2.14.16** (van der Vaart and Wellner 2023, p. 337), second inequality, in
nonstandardized form: if moreover `‖f‖_{P,2} ≤ δ` for every `f ∈ 𝓕`, then
`E* ‖𝔾ₙ‖_𝓕 ≤ 193 J̃_[](δ, 𝓕, L₂(P)) + 2 √n P G 1{G > √n a}`, `a = δ / √(1 + log N_[](δ))`.
The book assumes `‖f‖_{P,2} < δ ‖F‖_{P,2}` (strict); `≤` suffices. -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_envelope_of_le (P : Measure 𝒳)
    [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) {G : 𝒳 → ℝ} (hGm : Measurable G) {n : ℕ}
    {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ G x) ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕) ≤
      193 * l2BracketingIntegral P δ 𝓕 +
        2 * ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, {z | Real.sqrt n * (δ /
          √(entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓕).toNat)) < G z}.indicator
            (fun z => ENNReal.ofReal (G z)) z ∂P := by
  refine (outerLIntegral_empProcSup_le_l2Bracketing_envelope P 𝓕 hGm hn hδ hδ.le h𝓕).trans ?_
  gcongr
  have h := ofReal_mul_sqrt_entropyLog_le_l2BracketingIntegral P hδ 𝓕
  rw [show (2 : ℝ) * δ = 2 * δ from rfl, mul_assoc, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]
  calc 191 * l2BracketingIntegral P δ 𝓕 + 2 * ENNReal.ofReal
        (δ * √(entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓕).toNat))
      ≤ 191 * l2BracketingIntegral P δ 𝓕 + 2 * l2BracketingIntegral P δ 𝓕 := by gcongr
    _ = 193 * l2BracketingIntegral P δ 𝓕 := by ring

/-- **Theorem 2.14.16** (van der Vaart and Wellner 2023, p. 337), third inequality, in
nonstandardized form: if `|f| ≤ G` for every `f ∈ 𝓕`, with `G` measurable and
`‖G‖_{P,2} ≤ δ`, then `E* ‖𝔾ₙ‖_𝓕 ≤ 195 J̃_[](δ, 𝓕, L₂(P))`.
The book takes `δ = 2` in its second inequality, using that `𝓕` lies in the bracket `[−F, F]`;
here the first inequality is applied with `σ = δ` and the tail is bounded by
`√n P G 1{G > √n a} ≤ P G² / a ≤ δ √L` (Markov). -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_envelope_one (P : Measure 𝒳)
    [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) {G : 𝒳 → ℝ} (hGm : Measurable G) {n : ℕ}
    {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hG2 : eLpNorm G 2 P ≤ ENNReal.ofReal δ)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ ∀ x, |f x| ≤ G x) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕) ≤
      195 * l2BracketingIntegral P δ 𝓕 := by
  have h𝓕' : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ G x) ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ :=
    fun f hf => ⟨(h𝓕 f hf).1, (h𝓕 f hf).2, (eLpNorm_mono_real (h𝓕 f hf).1.aestronglyMeasurable
      fun x => by rw [Real.norm_eq_abs]; exact (h𝓕 f hf).2 x).trans hG2⟩
  refine (outerLIntegral_empProcSup_le_l2Bracketing_envelope_of_le P 𝓕 hGm hn hδ h𝓕').trans ?_
  set L := entropyLog (l2BracketingNumber P (ENNReal.ofReal δ) 𝓕).toNat with hLdef
  have hL1 : 1 ≤ L := one_le_entropyLog _
  have hsL : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set K := Real.sqrt n * (δ / √L) with hKdef
  have hK : 0 < K := by positivity
  -- Markov: `P G 1{G > K} ≤ K⁻¹ P G²`
  have hpt : ∀ z, {z | K < G z}.indicator (fun z => ENNReal.ofReal (G z)) z ≤
      ENNReal.ofReal K⁻¹ * ‖G z‖ₑ ^ (2 : ℝ) := by
    intro z
    by_cases hz : K < G z
    · rw [indicator_of_mem (show z ∈ {z | K < G z} from hz), Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← ENNReal.ofReal_mul
          (inv_nonneg.2 hK.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hG0 : 0 < G z := hK.trans hz
      rw [abs_of_pos hG0, Real.rpow_two, inv_mul_eq_div, le_div_iff₀ hK]
      nlinarith
    · rw [indicator_of_notMem (show z ∉ {z | K < G z} from hz)]
      exact zero_le
  have hint : ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (δ ^ 2) := by
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := P) (f := G) two_ne_zero
      ENNReal.ofNat_ne_top hGm.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat] at h
    have h2 : (∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂P) = eLpNorm G 2 P ^ (2 : ℝ) := by
      rw [h, ← ENNReal.rpow_mul]; norm_num
    rw [h2]
    calc eLpNorm G 2 P ^ (2 : ℝ) ≤ ENNReal.ofReal δ ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hG2 (by norm_num)
      _ = ENNReal.ofReal (δ ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hδ.le (by norm_num), Real.rpow_two]
  have htail : 2 * ENNReal.ofReal (Real.sqrt n) *
      ∫⁻ z, {z | K < G z}.indicator (fun z => ENNReal.ofReal (G z)) z ∂P ≤
        2 * ENNReal.ofReal (δ * √L) := by
    calc 2 * ENNReal.ofReal (Real.sqrt n) *
          ∫⁻ z, {z | K < G z}.indicator (fun z => ENNReal.ofReal (G z)) z ∂P
        ≤ 2 * ENNReal.ofReal (Real.sqrt n) *
            (ENNReal.ofReal K⁻¹ * ENNReal.ofReal (δ ^ 2)) := by
          gcongr
          calc ∫⁻ z, {z | K < G z}.indicator (fun z => ENNReal.ofReal (G z)) z ∂P
              ≤ ∫⁻ z, ENNReal.ofReal K⁻¹ * ‖G z‖ₑ ^ (2 : ℝ) ∂P := lintegral_mono hpt
            _ = ENNReal.ofReal K⁻¹ * ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂P :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ _ := by gcongr
      _ = 2 * ENNReal.ofReal (δ * √L) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hK.le), mul_assoc,
            ← ENNReal.ofReal_mul hsn.le]
          congr 2
          rw [hKdef]
          field_simp
  have hJ := ofReal_mul_sqrt_entropyLog_le_l2BracketingIntegral P hδ 𝓕
  calc 193 * l2BracketingIntegral P δ 𝓕 + 2 * ENNReal.ofReal (Real.sqrt n) *
        ∫⁻ z, {z | K < G z}.indicator (fun z => ENNReal.ofReal (G z)) z ∂P
      ≤ 193 * l2BracketingIntegral P δ 𝓕 + 2 * l2BracketingIntegral P δ 𝓕 := by
        exact add_le_add le_rfl (htail.trans (by gcongr))
    _ = 195 * l2BracketingIntegral P δ 𝓕 := by ring

/-! ### The book's standardized forms -/

/-- **Theorem 2.14.16** (van der Vaart and Wellner 2023, p. 337), first inequality, in the
book's standardized form, with explicit constants: for a class `𝓕` of measurable functions with
measurable envelope `F` (`|f| ≤ F`), `0 < ‖F‖_{P,2} < ∞`, `‖f‖_{P,2} ≤ σ` on `𝓕`, and `δ > 0`,
with `N = N_[](δ ‖F‖_{P,2}, 𝓕, L₂(P))`, `L = 1 + log N` and `a(δ) = δ ‖F‖_{P,2} / √L`:
`E* ‖𝔾ₙ‖_𝓕 ≤ 191 J_[](δ, 𝓕 | F, L₂(P)) ‖F‖_{P,2} + 2 σ √L + 2 √n P F 1{F > √n a(δ)}`.
The book's `sup_f ‖f‖_{P,2}` is any bound `σ`; its constants are unspecified. -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_envelope_std (P : Measure 𝒳)
    [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : eLpNorm F 2 P ≠ 0) (hFt : eLpNorm F 2 P ≠ ⊤) {n : ℕ} {δ σ : ℝ} (hn : 0 < n)
    (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ F x) ∧ eLpNorm f 2 P ≤ ENNReal.ofReal σ) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕) ≤
      191 * stdBracketingIntegral (L2Admissible P) (l2BracketSize P) (eLpNorm F 2 P).toReal δ 𝓕 *
          eLpNorm F 2 P +
        ENNReal.ofReal (2 * σ * √(entropyLog
          (l2BracketingNumber P (ENNReal.ofReal (δ * (eLpNorm F 2 P).toReal)) 𝓕).toNat)) +
        2 * ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, {z | Real.sqrt n *
          (δ * (eLpNorm F 2 P).toReal / √(entropyLog (l2BracketingNumber P
            (ENNReal.ofReal (δ * (eLpNorm F 2 P).toReal)) 𝓕).toNat)) < F z}.indicator
            (fun z => ENNReal.ofReal (F z)) z ∂P := by
  set r := (eLpNorm F 2 P).toReal with hrdef
  have hr : 0 < r := ENNReal.toReal_pos hF0 hFt
  have h := outerLIntegral_empProcSup_le_l2Bracketing_envelope P 𝓕 hFm hn (mul_pos hδ hr) hσ h𝓕
  have hJ : l2BracketingIntegral P (δ * r) 𝓕 =
      stdBracketingIntegral (L2Admissible P) (l2BracketSize P) r δ 𝓕 * eLpNorm F 2 P := by
    rw [l2BracketingIntegral, mul_comm δ r, bracketingIntegral_mul_eq _ _ hr, mul_comm,
      hrdef, ENNReal.ofReal_toReal hFt]
  rw [hJ, ← mul_assoc] at h
  exact h

/-- **Theorem 2.14.16** (van der Vaart and Wellner 2023, p. 337), second inequality, in the
book's standardized form: if moreover `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` for every `f ∈ 𝓕` (the book:
`<`), then
`E* ‖𝔾ₙ‖_𝓕 ≤ 193 J_[](δ, 𝓕 | F, L₂(P)) ‖F‖_{P,2} + 2 √n P F 1{F > √n a(δ)}`. -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_envelope_std_of_le (P : Measure 𝒳)
    [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : eLpNorm F 2 P ≠ 0) (hFt : eLpNorm F 2 P ≠ ⊤) {n : ℕ} {δ : ℝ} (hn : 0 < n)
    (hδ : 0 < δ)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ F x) ∧
      eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕) ≤
      193 * stdBracketingIntegral (L2Admissible P) (l2BracketSize P) (eLpNorm F 2 P).toReal δ 𝓕 *
          eLpNorm F 2 P +
        2 * ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, {z | Real.sqrt n *
          (δ * (eLpNorm F 2 P).toReal / √(entropyLog (l2BracketingNumber P
            (ENNReal.ofReal (δ * (eLpNorm F 2 P).toReal)) 𝓕).toNat)) < F z}.indicator
            (fun z => ENNReal.ofReal (F z)) z ∂P := by
  set r := (eLpNorm F 2 P).toReal with hrdef
  have hr : 0 < r := ENNReal.toReal_pos hF0 hFt
  have hFr : eLpNorm F 2 P = ENNReal.ofReal r := (ENNReal.ofReal_toReal hFt).symm
  have h𝓕' : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ F x) ∧
      eLpNorm f 2 P ≤ ENNReal.ofReal (δ * r) := fun f hf =>
    ⟨(h𝓕 f hf).1, (h𝓕 f hf).2.1, (h𝓕 f hf).2.2.trans (by rw [hFr, ENNReal.ofReal_mul hδ.le])⟩
  have h := outerLIntegral_empProcSup_le_l2Bracketing_envelope_of_le P 𝓕 hFm hn
    (mul_pos hδ hr) h𝓕'
  have hJ : l2BracketingIntegral P (δ * r) 𝓕 =
      stdBracketingIntegral (L2Admissible P) (l2BracketSize P) r δ 𝓕 * eLpNorm F 2 P := by
    rw [l2BracketingIntegral, mul_comm δ r, bracketingIntegral_mul_eq _ _ hr, mul_comm,
      hrdef, ENNReal.ofReal_toReal hFt]
  rw [hJ, ← mul_assoc] at h
  exact h

/-- **Theorem 2.14.16** (van der Vaart and Wellner 2023, p. 337), third inequality, in the
book's standardized form: for any class `𝓕` of measurable functions with measurable envelope
`F`, `0 < ‖F‖_{P,2} < ∞`: `E* ‖𝔾ₙ‖_𝓕 ≤ 195 J_[](1, 𝓕 | F, L₂(P)) ‖F‖_{P,2}`. -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_envelope_std_one (P : Measure 𝒳)
    [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : eLpNorm F 2 P ≠ 0) (hFt : eLpNorm F 2 P ≠ ⊤) {n : ℕ} (hn : 0 < n)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ ∀ x, |f x| ≤ F x) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕) ≤
      195 * stdBracketingIntegral (L2Admissible P) (l2BracketSize P) (eLpNorm F 2 P).toReal 1 𝓕 *
        eLpNorm F 2 P := by
  set r := (eLpNorm F 2 P).toReal with hrdef
  have hr : 0 < r := ENNReal.toReal_pos hF0 hFt
  have h := outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P 𝓕 hFm hn hr
    (le_of_eq (ENNReal.ofReal_toReal hFt).symm) h𝓕
  have hJ : l2BracketingIntegral P r 𝓕 =
      stdBracketingIntegral (L2Admissible P) (l2BracketSize P) r 1 𝓕 * eLpNorm F 2 P := by
    rw [l2BracketingIntegral, ← mul_one r, bracketingIntegral_mul_eq _ _ hr, mul_one, mul_comm,
      hrdef, ENNReal.ofReal_toReal hFt]
  rw [hJ, ← mul_assoc] at h
  exact h

/-! ### Non-vacuity -/

/-- A singleton class has `J̃_[](δ, {f}, L₂(P)) ≤ δ` for `f ∈ L₂(P)` measurable: the bracket
`[f, f]` has size `0`. -/
theorem l2BracketingIntegral_singleton_le (P : Measure 𝒳) {f : 𝒳 → ℝ} (hfm : Measurable f)
    (hf2 : MemLp f 2 P) (δ : ℝ) :
    l2BracketingIntegral P δ {f} ≤ ENNReal.ofReal δ := by
  have hN : ∀ ε : ℝ, 0 < ε → l2BracketingNumber P (ENNReal.ofReal ε) {f} ≤ 1 := by
    intro ε hε
    unfold l2BracketingNumber bracketingNumber
    have hsize : l2BracketSize P f f < ENNReal.ofReal ε := by
      simp [l2BracketSize, ENNReal.ofReal_pos.2 hε]
    refine (iInf₂_le 1 ⟨fun _ => (f, f), fun _ => ⟨⟨hfm, hfm, hf2, hf2⟩, le_rfl, hsize⟩,
      fun g hg => ⟨0, by rw [mem_singleton_iff.1 hg], by rw [mem_singleton_iff.1 hg]⟩⟩).trans ?_
    simp
  have h1 : entropyIntegrand (1 : ℕ∞) = 1 := by
    simp [entropyIntegrand]
  calc l2BracketingIntegral P δ {f}
      ≤ ∫⁻ _ in Ioc (0 : ℝ) δ, 1 := by
        unfold l2BracketingIntegral bracketingIntegral
        refine setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_
        rw [← h1]
        exact entropyIntegrand_mono (hN ε hε.1)
    _ = ENNReal.ofReal δ := by simp [Real.volume_Ioc]

/-- **Non-vacuity of Theorem 2.14.16 (hypotheses).** For a measurable `f` with `|f| ≤ 1`, the
third inequality (with `G = 1`, `δ = 1`) applies and gives `E* |𝔾ₙ f| ≤ 195`. This only shows
that the hypotheses can hold: for a single function the bound is weaker than the trivial
`E |𝔾ₙ f| ≤ ‖f‖_{P,2} ≤ 1`. An infinite class with a bound uniform in `n` (the nondecreasing
functions `ℝ → [0, 1]`, via Theorem 2.7.9) is the example
`exists_bound_outerLIntegral_empProcSup_monotoneUnit` in
`EmpiricalProcess.Donsker.PartitionExamples`. -/
example (P : Measure 𝒳) [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hfm : Measurable f)
    (hf : ∀ x, |f x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P {f}) ≤ 195 := by
  have hG2 : eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]
    simp
  have h := outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P {f} measurable_const hn
    one_pos hG2 (fun g hg => by rw [mem_singleton_iff.1 hg]; exact ⟨hfm, hf⟩)
  refine h.trans ?_
  have hJ := l2BracketingIntegral_singleton_le P hfm (memLp_two_of_abs_le P hfm hf) 1
  calc 195 * l2BracketingIntegral P 1 {f} ≤ 195 * ENNReal.ofReal 1 := by gcongr
    _ = 195 := by simp

end EmpiricalProcess
