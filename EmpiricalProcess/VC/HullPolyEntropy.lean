/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.HullEntropyLp

/-!
# Convex hulls of classes with polynomial entropy (Theorem 2.6.13)

van der Vaart and Wellner (2023), Theorem 2.6.13 (pp. 210–211): if
`log N(ε‖F‖_{Q,2}, 𝓕, L₂(Q)) ≤ C (1/ε)^V` for `0 < ε < 1`, then
`log N(ε‖F‖_{Q,2}, sconv 𝓕, L₂(Q))` is at most `K (1/ε)^V` for `V > 2`,
`K (1/ε)² (log 1/ε)²` for `V = 2` and `K (1/ε)² (log 1/ε)^{1−2/V}` for `0 < V < 2`. The book
gives no proof; it cites Carl, Kyrezi and Pajor (1999) for `V ≠ 2` and Gao (2001) for `V = 2`.

## What is proved

The library proves, by chaining with Maurey's lemma (Lemma 2.6.11, any `L_r(Q)`), in every
`L_r(Q)`, `1 < r < ∞`, with `1/r₀ = min(1 − 1/r, 1/2)` (`r₀ = 2` for `r = 2`):

* `sconv_lpPackingNumber_le_of_polyEntropy_large`: **Theorem 2.6.13 for `V > 2`** (more
  generally `V > r₀` in `L_r(Q)`), with the book's exponent `V`.
* `sconv_lpPackingNumber_le_of_polyEntropy_small`: for `0 < V < 2` (more generally `V < r₀`), the
  bound `K (1/ε)^2` (`K (1/ε)^{r₀}`). This is weaker than the book's
  `K (1/ε)² (log 1/ε)^{1−2/V}` by the factor `(log 1/ε)^{2/V − 1}`.

In `L₂(Q)`, the case `V = 2` and the logarithmic improvement for `V < 2` (the book's exponents)
are proved in `VC/HullEntropyBoundary.lean` (`sconv_lpPackingNumber_le_of_polyEntropy_two`,
`sconv_lpPackingNumber_le_of_polyEntropy_small_sharp`) by chaining with a stratified Maurey
lemma. The case `V = r₀` and the improvement for `V < r₀` in `L_r(Q)`, `r ≠ 2`, are not proved.

## Proof

`convexHull_lpPackingNumber_le_of_entropy_nets` is the chain: nets `F_j` at radius `R 2^{−j}` with
`log #F_j ≤ C 2^{jV}`, the increments `F_{j+1} − π_j F_{j+1}` of diameter `≤ 2R 2^{−j}`, Maurey
nets for their convex hulls at radius `η_j` with `k_j` draws, and the count
`log multichoose n k ≤ k (2 + log n)` (`log_multichoose_le_mul_two_add_log`). The budgets are
`η_j ∝ 2^{−J} 2^{−(J−j)b}` for large `V` and `η_j ∝ 2^{−J} 2^{−jb}` for small `V`.

As elsewhere in the library, entropy is stated with packing numbers, `Q` may be any measure, the
members of `𝓕` need only be a.e.-measurable, and `F ∈ L_r(Q)` replaces `QF² < ∞`. Since packing
is at strict separation, `D(ε) ≤ N(ε/2)`, so the book's covering hypothesis
`log N(ε‖F‖, 𝓕) ≤ C ε^{−V}` gives the library's packing hypothesis with constant `2^V C`; the
packing conclusion is the stronger one (packing numbers bound covering numbers).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Pointwise

variable {α : Type*} [MeasurableSpace α] {Q : Measure α}

/-- `log multichoose n k ≤ k (2 + log n)` for `n, k ≥ 1`. -/
theorem log_multichoose_le_mul_two_add_log {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    log (Nat.multichoose n k) ≤ k * (2 + log n) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set m := n + k - 1 with hm
  have hmk : k ≤ m := by omega
  have hmR : (m : ℝ) = n + k - 1 := by
    rw [hm, Nat.cast_sub (by omega : 1 ≤ n + k)]; push_cast; ring
  have hpos : (0 : ℝ) < (m.choose k : ℕ) := by exact_mod_cast Nat.choose_pos hmk
  rw [Nat.multichoose_eq, ← hm]
  have h1 := choose_le_exp_mul_div_pow (m := m) (r := k) (by omega)
  have hle : exp 1 * m / k ≤ exp 1 * (2 * n) := by
    rw [div_le_iff₀ (by linarith)]
    have : (m : ℝ) ≤ 2 * n * k := by rw [hmR]; nlinarith
    have := exp_pos 1
    nlinarith
  have h0 : 0 < exp 1 * m / k := by
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  calc log (m.choose k : ℕ) ≤ log ((exp 1 * m / k) ^ k) := Real.log_le_log hpos h1
    _ = k * log (exp 1 * m / k) := by rw [Real.log_pow]
    _ ≤ k * log (exp 1 * (2 * n)) := by
        gcongr
    _ = k * (1 + log 2 + log n) := by
        rw [Real.log_mul (exp_pos 1).ne' (by positivity), Real.log_exp,
          Real.log_mul two_ne_zero (by positivity)]
        ring
    _ ≤ k * (2 + log n) := by
        have := Real.log_two_lt_d9
        gcongr
        linarith

/-- **The chain with entropy nets (library's).** Let `L_p(Q)` satisfy `HasMaureyNets p Q B a`,
and let `𝓕` be a class of a.e.-measurable functions of `L_p(Q)`-diameter at most `R` that has,
for every `j ≥ 1`, an `R 2^{−j}`-net `F_j ⊆ 𝓕` with `#F_j ≤ exp(C 2^{jV})`, `C ≥ 0`. For draws
`k_j ≥ 1` and radii `η_j` with `B k_j^{−a} (2 R 2^{−j}) ≤ η_j`,
`D(2(R 2^{−J} + ∑_{j<J} η_j), conv 𝓕, L_p(Q)) ≤ M` with
`log M ≤ ∑_{j<J} k_j (2 + C 2^{(j+1)V})`. -/
theorem convexHull_lpPackingNumber_le_of_entropy_nets {p : ℝ≥0∞} (hp : 1 ≤ p) {B a : ℝ}
    (hB : 0 ≤ B) (hM : HasMaureyNets p Q B a) {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {R C V : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hdiam : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) p Q ≤ ENNReal.ofReal R)
    (hnet : ∀ j : ℕ, 1 ≤ j → ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧
      (F.card : ℝ) ≤ exp (C * 2 ^ ((j : ℝ) * V)) ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) p Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ))))
    (J : ℕ) (k : ℕ → ℕ) (hk : ∀ j, 1 ≤ k j) (η : ℕ → ℝ)
    (hηk : ∀ j, B * (k j : ℝ) ^ (-a) * (2 * (R * 2 ^ (-(j : ℝ)))) ≤ η j) :
    ∃ M : ℕ, lpPackingNumber p Q
        (ENNReal.ofReal (2 * (R * 2 ^ (-(J : ℝ)) + ∑ j ∈ Finset.range J, η j)))
        (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ ∑ j ∈ Finset.range J, (k j : ℝ) * (2 + C * 2 ^ (((j : ℝ) + 1) * V)) := by
  classical
  choose! Fs hFs𝓕 hFscard hFsnet using hnet
  -- the root
  set F0 : Finset (α → ℝ) := if h : 𝓕.Nonempty then {h.some} else ∅ with hF0
  have hF0card : F0.card ≤ 1 := by
    rw [hF0]; split_ifs <;> simp
  have hF0sub : (F0 : Set (α → ℝ)) ⊆ 𝓕 := by
    rw [hF0]; split_ifs with h
    · simpa using h.some_mem
    · simp
  have hF0net : ∀ f ∈ 𝓕, ∃ g ∈ F0, eLpNorm (f - g) p Q ≤ ENNReal.ofReal (R * 2 ^ (-(0 : ℝ))) := by
    intro f hf
    have h : 𝓕.Nonempty := ⟨f, hf⟩
    refine ⟨h.some, by simp [hF0, h], ?_⟩
    simpa using hdiam f hf _ h.some_mem
  let F : ℕ → Finset (α → ℝ) := fun j => if j = 0 then F0 else Fs j
  have hFsub : ∀ j, (F j : Set (α → ℝ)) ⊆ 𝓕 := fun j => by
    by_cases hj : j = 0
    · simp only [F, hj, ite_true]; exact hF0sub
    · simp only [F, hj, ite_false]; exact hFs𝓕 j (Nat.one_le_iff_ne_zero.2 hj)
  have hFnet : ∀ j, ∀ f ∈ 𝓕, ∃ g ∈ F j,
      eLpNorm (f - g) p Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ))) := fun j => by
    by_cases hj : j = 0
    · subst hj; simp only [F, ite_true]; exact_mod_cast hF0net
    · simp only [F, hj, ite_false]; exact hFsnet j (Nat.one_le_iff_ne_zero.2 hj)
  have hFcard : ∀ j, ((F (j + 1)).card : ℝ) ≤ exp (C * 2 ^ (((j : ℝ) + 1) * V)) := fun j => by
    simp only [F, Nat.succ_ne_zero, ite_false]
    have := hFscard (j + 1) (by omega)
    push_cast at this
    exact this
  set ρ : ℕ → ℝ := fun j => R * 2 ^ (-(j : ℝ)) with hρ
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by simp only [ρ]; positivity
  have hη0 : ∀ j, 0 ≤ η j := fun j => le_trans (by have := hρ0 j; positivity) (hηk j)
  have hη : ∀ j, ENNReal.ofReal (B * (k j : ℝ) ^ (-a)) * (2 * ENNReal.ofReal (ρ j)) ≤
      ENNReal.ofReal (η j) := by
    intro j
    by_cases hB : B * (k j : ℝ) ^ (-a) ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hB, zero_mul]; exact bot_le
    push Not at hB
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (ρ j) = ENNReal.ofReal (2 * ρ j) by
        rw [ENNReal.ofReal_mul (p := 2) (q := ρ j) (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul hB.le]
    exact ENNReal.ofReal_le_ofReal (hηk j)
  obtain ⟨N, hNcard, hN⟩ := exists_net_convexHull_chain_of_maurey hp hM F
    (fun j f hf => hm f (hFsub j hf))
    (by simp only [F, ite_true]; exact hF0card) (fun j => ENNReal.ofReal (ρ j))
    (fun j f hf => hFnet j f (hFsub (j + 1) hf)) k hk (fun j => ENNReal.ofReal (η j)) hη J
  have hnetF : ∀ h ∈ convexHull ℝ 𝓕, ∃ c ∈ N,
      eLpNorm (h - c) p Q ≤ ENNReal.ofReal (ρ J) + ∑ j ∈ Finset.range J, ENNReal.ofReal (η j) := by
    intro h hh
    obtain ⟨h', hh', hle⟩ := exists_mem_convexHull_eLpNorm_sub_le hp (hFnet J) h hh
    obtain ⟨c, hc, hle'⟩ := hN h' hh'
    refine ⟨c, hc, ?_⟩
    calc eLpNorm (h - c) p Q = eLpNorm ((h - h') + (h' - c)) p Q := by congr 1; abel
      _ ≤ eLpNorm (h - h') p Q + eLpNorm (h' - c) p Q := eLpNorm_add_le hp
      _ ≤ _ := add_le_add hle hle'
  let n' : ℕ → ℕ := fun j => max 1 (F (j + 1)).card
  set M : ℕ := ∏ j ∈ Finset.range J, Nat.multichoose (n' j) (k j) with hMdef
  have hNM : N.card ≤ M := hNcard.trans (Finset.prod_le_prod fun j _ =>
    multichoose_mono_left (le_max_right _ _) _)
  refine ⟨M, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((lpPackingNumber_two_mul_le_card hp hnetF).trans
      (by exact_mod_cast hNM))
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hη0 j, ← ENNReal.ofReal_add (hρ0 J)
      (Finset.sum_nonneg fun j _ => hη0 j), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
  · have hpos : ∀ j, 0 < Nat.multichoose (n' j) (k j) := fun j =>
      multichoose_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    rw [hMdef, Nat.cast_prod, Real.log_prod fun j _ => by exact_mod_cast (hpos j).ne']
    refine Finset.sum_le_sum fun j _ => ?_
    have hn1 : 1 ≤ n' j := le_max_left _ _
    refine (log_multichoose_le_mul_two_add_log hn1 (hk j)).trans ?_
    have hlog : log (n' j) ≤ C * 2 ^ (((j : ℝ) + 1) * V) := by
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hn1)]
      have h1 : (1 : ℝ) ≤ exp (C * 2 ^ (((j : ℝ) + 1) * V)) :=
        Real.one_le_exp (by positivity)
      simp only [n']
      push_cast
      exact max_le h1 (hFcard j)
    gcongr

/-! ### Large `V`: the book's exponent -/

/-- The budget exponent `b = (aV − 1)/2` for `aV > 1` (library's). -/
noncomputable def polyHullBLarge (a V : ℝ) : ℝ := (a * V - 1) / 2

/-- The scale `S = 2 (1 + 1/(1 − 2^{−b}))` (library's). -/
noncomputable def polyHullScale (b : ℝ) : ℝ := 2 * (1 + 1 / (1 - (2 : ℝ) ^ (-b)))

/-- The entropy constant for `aV > 1` (library's). -/
noncomputable def polyHullConstLarge (a V B C : ℝ) : ℝ :=
  ((2 * B) ^ (1 / a) + 1) * (2 + C * 2 ^ V) /
      (1 - (2 : ℝ) ^ (-(V - (1 + polyHullBLarge a V) / a))) *
    (2 * polyHullScale (polyHullBLarge a V)) ^ V

theorem two_rpow_neg_lt_one {b : ℝ} (hb : 0 < b) : (2 : ℝ) ^ (-b) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem one_lt_polyHullScale {b : ℝ} (hb : 0 < b) : 1 < polyHullScale b := by
  have h := two_rpow_neg_lt_one hb
  have : 0 < 1 / (1 - (2 : ℝ) ^ (-b)) := by
    have : 0 < 1 - (2 : ℝ) ^ (-b) := by linarith
    positivity
  unfold polyHullScale; linarith

/-- `∑_{j<J} q^{J−j} ≤ 1/(1 − q)` for `0 ≤ q < 1`. -/
theorem sum_range_pow_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, q ^ (J - j) ≤ 1 / (1 - q) := by
  calc ∑ j ∈ Finset.range J, q ^ (J - j) = ∑ i ∈ Finset.range J, q ^ (i + 1) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        congr 1; omega
    _ ≤ ∑ i ∈ Finset.range J, q ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ i)
    _ ≤ 1 / (1 - q) := sum_range_pow_le hq0 hq1 J

/-- `2^{c(J−j)} = (2^{−c})^{J−j}`-type rewriting for natural `j ≤ J`. -/
theorem two_rpow_mul_sub_eq_pow {c : ℝ} {j J : ℕ} (hj : j ≤ J) :
    (2 : ℝ) ^ (-(c * ((J : ℝ) - j))) = ((2 : ℝ) ^ (-c)) ^ (J - j) := by
  rw [two_rpow_neg_pow, Nat.cast_sub hj]

/-- **Theorem 2.6.13 for large `V`, `ε` form, any Maurey property (library's general form).**
Under the hypotheses of `convexHull_lpPackingNumber_le_of_entropy_nets` with `B > 0`, `a > 0` and
`aV > 1`, for `0 < ε ≤ 1`, `log D(εR, conv 𝓕, L_p(Q)) ≤ K (1/ε)^V` with
`K = polyHullConstLarge a V B C`. -/
theorem convexHull_lpPackingNumber_le_of_entropy_large {p : ℝ≥0∞} (hp : 1 ≤ p) {B a : ℝ}
    (hB : 0 < B) (ha : 0 < a) (hM : HasMaureyNets p Q B a) {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {R C V : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (haV : 1 < a * V)
    (hdiam : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) p Q ≤ ENNReal.ofReal R)
    (hnet : ∀ j : ℕ, 1 ≤ j → ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧
      (F.card : ℝ) ≤ exp (C * 2 ^ ((j : ℝ) * V)) ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) p Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ))))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber p Q (ENNReal.ofReal (ε * R)) (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ polyHullConstLarge a V B C * (1 / ε) ^ V := by
  have hV : 0 < V := by
    by_contra h; push Not at h; nlinarith
  set b := polyHullBLarge a V with hb
  have hb0 : 0 < b := by rw [hb, polyHullBLarge]; linarith
  set γ := (1 + b) / a with hγ
  have hγV : 0 < V - γ := by
    rw [hγ, sub_pos, div_lt_iff₀ ha, hb, polyHullBLarge]; linarith
  set S := polyHullScale b with hS
  have hS1 : 1 < S := one_lt_polyHullScale hb0
  have hy0 : 0 < S / ε := by positivity
  have hy : 1 < S / ε := by rw [lt_div_iff₀ hε]; linarith
  set J := ⌈Real.logb 2 (S / ε)⌉₊ with hJ
  set c := (2 * B) ^ (1 / a) with hc
  let k : ℕ → ℕ := fun j => ⌈c * (2 : ℝ) ^ (γ * ((J : ℝ) - j))⌉₊
  let η : ℕ → ℝ := fun j => R * 2 ^ (-(J : ℝ)) * 2 ^ (-(b * ((J : ℝ) - j)))
  have hx0 : ∀ j, 0 < c * (2 : ℝ) ^ (γ * ((J : ℝ) - j)) := fun j => by positivity
  have hk : ∀ j, 1 ≤ k j := fun j => Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (hx0 j)).ne'
  have hηk : ∀ j, B * (k j : ℝ) ^ (-a) * (2 * (R * 2 ^ (-(j : ℝ)))) ≤ η j := by
    intro j
    have hkx : c * (2 : ℝ) ^ (γ * ((J : ℝ) - j)) ≤ k j := Nat.le_ceil _
    have hpow : (k j : ℝ) ^ (-a) ≤ (c * (2 : ℝ) ^ (γ * ((J : ℝ) - j))) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (hx0 j) hkx (by linarith)
    have hid : (c * (2 : ℝ) ^ (γ * ((J : ℝ) - j))) ^ (-a) =
        (2 * B)⁻¹ * 2 ^ (-(a * (γ * ((J : ℝ) - j)))) := by
      rw [Real.mul_rpow (by positivity) (by positivity), hc, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by norm_num), show 1 / a * -a = -1 by field_simp, Real.rpow_neg_one]
      ring_nf
    have hexp : -(a * (γ * ((J : ℝ) - j))) + -(j : ℝ) = -(J : ℝ) + -(b * ((J : ℝ) - j)) := by
      rw [hγ]; field_simp; ring
    calc B * (k j : ℝ) ^ (-a) * (2 * (R * 2 ^ (-(j : ℝ))))
        ≤ B * ((2 * B)⁻¹ * 2 ^ (-(a * (γ * ((J : ℝ) - j))))) * (2 * (R * 2 ^ (-(j : ℝ)))) := by
          rw [← hid]; gcongr
      _ = R * (2 ^ (-(a * (γ * ((J : ℝ) - j)))) * 2 ^ (-(j : ℝ))) := by field_simp
      _ = η j := by
          simp only [η]
          rw [← Real.rpow_add two_pos, hexp, Real.rpow_add two_pos]
          ring
  obtain ⟨M, hM', hlog⟩ := convexHull_lpPackingNumber_le_of_entropy_nets hp hB.le hM hm hR hC
    hdiam hnet J k hk η hηk
  -- `S 2^{−J} ≤ ε` and `2^J ≤ 2S/ε`
  have hJ1 : Real.logb 2 (S / ε) ≤ J := Nat.le_ceil _
  have h2J : S / ε ≤ 2 ^ (J : ℝ) := by
    calc S / ε = 2 ^ (Real.logb 2 (S / ε)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hy0).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ1
  have h2J' : (2 : ℝ) ^ (J : ℝ) ≤ 2 * (S / ε) := by
    have hlt : (J : ℝ) < Real.logb 2 (S / ε) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hy.le)
    calc (2 : ℝ) ^ (J : ℝ) ≤ 2 ^ (Real.logb 2 (S / ε) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
      _ = 2 * (S / ε) := by
          rw [Real.rpow_add_one two_ne_zero, Real.rpow_logb (by norm_num) (by norm_num) hy0]
          ring
  have hq0 := two_rpow_neg_lt_one hb0
  refine ⟨M, (lpPackingNumber_anti ?_).trans hM', hlog.trans ?_⟩
  · -- the radius
    apply ENNReal.ofReal_le_ofReal
    have hsum : ∑ j ∈ Finset.range J, η j ≤ R * 2 ^ (-(J : ℝ)) * (1 / (1 - 2 ^ (-b))) := by
      calc ∑ j ∈ Finset.range J, η j
          = R * 2 ^ (-(J : ℝ)) * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-b)) ^ (J - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_range] at hj
            simp only [η]
            rw [two_rpow_mul_sub_eq_pow hj.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_range_pow_sub_le (by positivity) hq0 J)
            (by positivity)
    have h2 : S * 2 ^ (-(J : ℝ)) ≤ ε := by
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h2J
      linarith
    calc 2 * (R * 2 ^ (-(J : ℝ)) + ∑ j ∈ Finset.range J, η j)
        ≤ 2 * (R * 2 ^ (-(J : ℝ)) + R * 2 ^ (-(J : ℝ)) * (1 / (1 - 2 ^ (-b)))) := by
          gcongr
      _ = (S * 2 ^ (-(J : ℝ))) * R := by rw [hS, polyHullScale]; ring
      _ ≤ ε * R := mul_le_mul_of_nonneg_right h2 hR
  · -- the entropy
    set q := (2 : ℝ) ^ (-(V - γ)) with hqdef
    have hq1 : q < 1 := two_rpow_neg_lt_one hγV
    have hterm : ∀ j ∈ Finset.range J, (k j : ℝ) * (2 + C * 2 ^ (((j : ℝ) + 1) * V)) ≤
        ((c + 1) * (2 + C * 2 ^ V)) * 2 ^ ((J : ℝ) * V) * q ^ (J - j) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hJj : (0 : ℝ) ≤ (J : ℝ) - j := by
        have : (j : ℝ) ≤ J := by exact_mod_cast hj.le
        linarith
      have hge : (1 : ℝ) ≤ 2 ^ (γ * ((J : ℝ) - j)) :=
        Real.one_le_rpow (by norm_num) (by have : 0 ≤ γ := by positivity
                                           positivity)
      have hkle : (k j : ℝ) ≤ (c + 1) * 2 ^ (γ * ((J : ℝ) - j)) := by
        have := Nat.ceil_lt_add_one (hx0 j).le
        simp only [k]
        nlinarith
      have h2V : (2 + C * 2 ^ (((j : ℝ) + 1) * V)) ≤ (2 + C * 2 ^ V) * 2 ^ ((j : ℝ) * V) := by
        have h1 : (1 : ℝ) ≤ 2 ^ ((j : ℝ) * V) := Real.one_le_rpow (by norm_num) (by positivity)
        have h2 : (2 : ℝ) ^ (((j : ℝ) + 1) * V) = 2 ^ V * 2 ^ ((j : ℝ) * V) := by
          rw [← Real.rpow_add two_pos]; ring_nf
        rw [h2]; nlinarith
      have hc0 : 0 ≤ c := by positivity
      calc (k j : ℝ) * (2 + C * 2 ^ (((j : ℝ) + 1) * V))
          ≤ ((c + 1) * 2 ^ (γ * ((J : ℝ) - j))) * ((2 + C * 2 ^ V) * 2 ^ ((j : ℝ) * V)) := by
            gcongr
      _ = ((c + 1) * (2 + C * 2 ^ V)) * (2 ^ (γ * ((J : ℝ) - j)) * 2 ^ ((j : ℝ) * V)) := by
            ring
      _ = ((c + 1) * (2 + C * 2 ^ V)) * (2 ^ ((J : ℝ) * V) * q ^ (J - j)) := by
            rw [hqdef, ← two_rpow_mul_sub_eq_pow hj.le, ← Real.rpow_add two_pos,
              ← Real.rpow_add two_pos]
            congr 2; ring
      _ = _ := by ring
    have hq0' : 0 ≤ q := by positivity
    calc ∑ j ∈ Finset.range J, (k j : ℝ) * (2 + C * 2 ^ (((j : ℝ) + 1) * V))
        ≤ ∑ j ∈ Finset.range J, ((c + 1) * (2 + C * 2 ^ V)) * 2 ^ ((J : ℝ) * V) * q ^ (J - j) :=
          Finset.sum_le_sum hterm
      _ = ((c + 1) * (2 + C * 2 ^ V)) * 2 ^ ((J : ℝ) * V) *
            ∑ j ∈ Finset.range J, q ^ (J - j) := by rw [Finset.mul_sum]
      _ ≤ ((c + 1) * (2 + C * 2 ^ V)) * 2 ^ ((J : ℝ) * V) * (1 / (1 - q)) := by
          gcongr
          exact sum_range_pow_sub_le hq0' hq1 J
      _ ≤ ((c + 1) * (2 + C * 2 ^ V)) * (2 * S) ^ V * (1 / ε) ^ V * (1 / (1 - q)) := by
          have hJV : (2 : ℝ) ^ ((J : ℝ) * V) ≤ (2 * S) ^ V * (1 / ε) ^ V := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.rpow_le_rpow (by positivity) (h2J'.trans (le_of_eq (by ring))) hV.le
          have h1q : 0 < 1 - q := by linarith
          have hX : 0 ≤ (c + 1) * (2 + C * 2 ^ V) := by positivity
          have h1 : 0 ≤ 1 / (1 - q) := by positivity
          calc ((c + 1) * (2 + C * 2 ^ V)) * 2 ^ ((J : ℝ) * V) * (1 / (1 - q))
              ≤ ((c + 1) * (2 + C * 2 ^ V)) * ((2 * S) ^ V * (1 / ε) ^ V) * (1 / (1 - q)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJV hX) h1
            _ = _ := by ring
      _ = polyHullConstLarge a V B C * (1 / ε) ^ V := by
          rw [polyHullConstLarge, ← hb, ← hS, ← hc]
          rw [show (1 + b) / a = γ from rfl, ← hqdef]
          ring

/-! ### Small `V`: the exponent `1/a` -/

/-- The budget exponent `b = (1 − aV)/2` for `aV < 1` (library's). -/
noncomputable def polyHullBSmall (a V : ℝ) : ℝ := (1 - a * V) / 2

/-- The entropy constant for `aV < 1` (library's). -/
noncomputable def polyHullConstSmall (a V B C : ℝ) : ℝ :=
  ((2 * B) ^ (1 / a) + 1) * (2 + C * 2 ^ V) / (1 - (2 : ℝ) ^ (-((1 - a * V) / (2 * a)))) *
    (2 * polyHullScale (polyHullBSmall a V)) ^ (1 / a)

/-- **Convex hulls for small `V`, `ε` form, any Maurey property (library's general form).**
Under the hypotheses of `convexHull_lpPackingNumber_le_of_entropy_nets` with `B > 0`, `a > 0`,
`V ≥ 0` and `aV < 1`, for `0 < ε ≤ 1`, `log D(εR, conv 𝓕, L_p(Q)) ≤ K (1/ε)^{1/a}` with
`K = polyHullConstSmall a V B C`. For `L₂(Q)` (`a = 1/2`) and `V < 2` this is `K (1/ε)²`, weaker
than the book's Theorem 2.6.13 by the factor `(log 1/ε)^{2/V − 1}`; the book's form is
`convexHull_lpPackingNumber_le_of_entropy_small_sharp`. -/
theorem convexHull_lpPackingNumber_le_of_entropy_small {p : ℝ≥0∞} (hp : 1 ≤ p) {B a : ℝ}
    (hB : 0 < B) (ha : 0 < a) (hM : HasMaureyNets p Q B a) {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {R C V : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (haV : a * V < 1)
    (hdiam : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) p Q ≤ ENNReal.ofReal R)
    (hnet : ∀ j : ℕ, 1 ≤ j → ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧
      (F.card : ℝ) ≤ exp (C * 2 ^ ((j : ℝ) * V)) ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) p Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ))))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber p Q (ENNReal.ofReal (ε * R)) (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ polyHullConstSmall a V B C * (1 / ε) ^ (1 / a) := by
  set b := polyHullBSmall a V with hb
  have hb0 : 0 < b := by rw [hb, polyHullBSmall]; linarith
  have hb1 : b ≤ 1 := by
    rw [hb, polyHullBSmall]; have : 0 ≤ a * V := by positivity
    linarith
  set θ := (1 - a * V) / (2 * a) with hθ
  have hθ0 : 0 < θ := by rw [hθ]; apply div_pos <;> linarith
  set S := polyHullScale b with hS
  have hS1 : 1 < S := one_lt_polyHullScale hb0
  have hy0 : 0 < S / ε := by positivity
  have hy : 1 < S / ε := by rw [lt_div_iff₀ hε]; linarith
  set J := ⌈Real.logb 2 (S / ε)⌉₊ with hJ
  set c := (2 * B) ^ (1 / a) with hc
  let e : ℕ → ℝ := fun j => ((J : ℝ) - j * (1 - b)) / a
  let k : ℕ → ℕ := fun j => ⌈c * (2 : ℝ) ^ e j⌉₊
  let η : ℕ → ℝ := fun j => R * 2 ^ (-(J : ℝ)) * 2 ^ (-(b * j))
  have hx0 : ∀ j, 0 < c * (2 : ℝ) ^ e j := fun j => by positivity
  have hk : ∀ j, 1 ≤ k j := fun j => Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (hx0 j)).ne'
  have hηk : ∀ j, B * (k j : ℝ) ^ (-a) * (2 * (R * 2 ^ (-(j : ℝ)))) ≤ η j := by
    intro j
    have hkx : c * (2 : ℝ) ^ e j ≤ k j := Nat.le_ceil _
    have hpow : (k j : ℝ) ^ (-a) ≤ (c * (2 : ℝ) ^ e j) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (hx0 j) hkx (by linarith)
    have hid : (c * (2 : ℝ) ^ e j) ^ (-a) = (2 * B)⁻¹ * 2 ^ (-(a * e j)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), hc, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by norm_num), show 1 / a * -a = -1 by field_simp, Real.rpow_neg_one]
      ring_nf
    have hexp : -(a * e j) + -(j : ℝ) = -(J : ℝ) + -(b * j) := by
      simp only [e]; field_simp; ring
    calc B * (k j : ℝ) ^ (-a) * (2 * (R * 2 ^ (-(j : ℝ))))
        ≤ B * ((2 * B)⁻¹ * 2 ^ (-(a * e j))) * (2 * (R * 2 ^ (-(j : ℝ)))) := by
          rw [← hid]; gcongr
      _ = R * (2 ^ (-(a * e j)) * 2 ^ (-(j : ℝ))) := by field_simp
      _ = η j := by
          simp only [η]
          rw [← Real.rpow_add two_pos, hexp, Real.rpow_add two_pos]
          ring
  obtain ⟨M, hM', hlog⟩ := convexHull_lpPackingNumber_le_of_entropy_nets hp hB.le hM hm hR hC
    hdiam hnet J k hk η hηk
  have hJ1 : Real.logb 2 (S / ε) ≤ J := Nat.le_ceil _
  have h2J : S / ε ≤ 2 ^ (J : ℝ) := by
    calc S / ε = 2 ^ (Real.logb 2 (S / ε)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hy0).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ1
  have h2J' : (2 : ℝ) ^ (J : ℝ) ≤ 2 * (S / ε) := by
    have hlt : (J : ℝ) < Real.logb 2 (S / ε) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hy.le)
    calc (2 : ℝ) ^ (J : ℝ) ≤ 2 ^ (Real.logb 2 (S / ε) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
      _ = 2 * (S / ε) := by
          rw [Real.rpow_add_one two_ne_zero, Real.rpow_logb (by norm_num) (by norm_num) hy0]
          ring
  have hq0 := two_rpow_neg_lt_one hb0
  refine ⟨M, (lpPackingNumber_anti ?_).trans hM', hlog.trans ?_⟩
  · apply ENNReal.ofReal_le_ofReal
    have hsum : ∑ j ∈ Finset.range J, η j ≤ R * 2 ^ (-(J : ℝ)) * (1 / (1 - 2 ^ (-b))) := by
      calc ∑ j ∈ Finset.range J, η j
          = R * 2 ^ (-(J : ℝ)) * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-b)) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [η]
            rw [two_rpow_neg_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_range_pow_le (by positivity) hq0 J)
            (by positivity)
    have h2 : S * 2 ^ (-(J : ℝ)) ≤ ε := by
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h2J
      linarith
    calc 2 * (R * 2 ^ (-(J : ℝ)) + ∑ j ∈ Finset.range J, η j)
        ≤ 2 * (R * 2 ^ (-(J : ℝ)) + R * 2 ^ (-(J : ℝ)) * (1 / (1 - 2 ^ (-b)))) := by
          gcongr
      _ = (S * 2 ^ (-(J : ℝ))) * R := by rw [hS, polyHullScale]; ring
      _ ≤ ε * R := mul_le_mul_of_nonneg_right h2 hR
  · set q := (2 : ℝ) ^ (-θ) with hqdef
    have hq1 : q < 1 := two_rpow_neg_lt_one hθ0
    have hq0' : 0 ≤ q := by positivity
    have hterm : ∀ j ∈ Finset.range J, (k j : ℝ) * (2 + C * 2 ^ (((j : ℝ) + 1) * V)) ≤
        ((c + 1) * (2 + C * 2 ^ V)) * 2 ^ ((J : ℝ) / a) * q ^ j := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj.le
      have he0 : 0 ≤ e j := by
        simp only [e]
        apply div_nonneg _ ha.le
        have : (j : ℝ) * (1 - b) ≤ j := by
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith
        linarith
      have hge : (1 : ℝ) ≤ 2 ^ e j := Real.one_le_rpow (by norm_num) he0
      have hkle : (k j : ℝ) ≤ (c + 1) * 2 ^ e j := by
        have := Nat.ceil_lt_add_one (hx0 j).le
        simp only [k]
        nlinarith
      have h2V : (2 + C * 2 ^ (((j : ℝ) + 1) * V)) ≤ (2 + C * 2 ^ V) * 2 ^ ((j : ℝ) * V) := by
        have h1 : (1 : ℝ) ≤ 2 ^ ((j : ℝ) * V) := Real.one_le_rpow (by norm_num) (by positivity)
        have h2 : (2 : ℝ) ^ (((j : ℝ) + 1) * V) = 2 ^ V * 2 ^ ((j : ℝ) * V) := by
          rw [← Real.rpow_add two_pos]; ring_nf
        rw [h2]; nlinarith
      have hc0 : 0 ≤ c := by positivity
      calc (k j : ℝ) * (2 + C * 2 ^ (((j : ℝ) + 1) * V))
          ≤ ((c + 1) * 2 ^ e j) * ((2 + C * 2 ^ V) * 2 ^ ((j : ℝ) * V)) := by
            gcongr
      _ = ((c + 1) * (2 + C * 2 ^ V)) * (2 ^ e j * 2 ^ ((j : ℝ) * V)) := by ring
      _ = ((c + 1) * (2 + C * 2 ^ V)) * (2 ^ ((J : ℝ) / a) * q ^ j) := by
            rw [hqdef, two_rpow_neg_pow, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 2
            simp only [e]
            rw [hθ, show b = (1 - a * V) / 2 from rfl]
            field_simp
            ring
      _ = _ := by ring
    calc ∑ j ∈ Finset.range J, (k j : ℝ) * (2 + C * 2 ^ (((j : ℝ) + 1) * V))
        ≤ ∑ j ∈ Finset.range J, ((c + 1) * (2 + C * 2 ^ V)) * 2 ^ ((J : ℝ) / a) * q ^ j :=
          Finset.sum_le_sum hterm
      _ = ((c + 1) * (2 + C * 2 ^ V)) * 2 ^ ((J : ℝ) / a) *
            ∑ j ∈ Finset.range J, q ^ j := by rw [Finset.mul_sum]
      _ ≤ ((c + 1) * (2 + C * 2 ^ V)) * 2 ^ ((J : ℝ) / a) * (1 / (1 - q)) := by
          gcongr
          exact sum_range_pow_le hq0' hq1 J
      _ ≤ ((c + 1) * (2 + C * 2 ^ V)) * ((2 * S) ^ (1 / a) * (1 / ε) ^ (1 / a)) *
            (1 / (1 - q)) := by
          have hJV : (2 : ℝ) ^ ((J : ℝ) / a) ≤ (2 * S) ^ (1 / a) * (1 / ε) ^ (1 / a) := by
            rw [← Real.mul_rpow (by positivity) (by positivity), div_eq_mul_one_div (J : ℝ) a,
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.rpow_le_rpow (by positivity) (h2J'.trans (le_of_eq (by ring)))
              (by positivity)
          have h1q : 0 < 1 - q := by linarith
          have hX : 0 ≤ (c + 1) * (2 + C * 2 ^ V) := by positivity
          have h1 : 0 ≤ 1 / (1 - q) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJV hX) h1
      _ = polyHullConstSmall a V B C * (1 / ε) ^ (1 / a) := by
          rw [polyHullConstSmall, ← hb, ← hS, ← hc, ← hθ, ← hqdef]
          ring

/-! ### The book's form: envelopes and symmetric convex hulls -/

/-- From an envelope `F ∈ L_p(Q)` and the entropy hypothesis
`log D(ε‖F‖_{Q,p}, 𝓕, L_p(Q)) ≤ C ε^{−V}` (`0 < ε < 1`): the class has diameter at most
`2‖F‖_{Q,p}` and, for `j ≥ 1`, `2‖F‖_{Q,p} 2^{−j}`-nets of at most `exp(C 2^{jV})` members. -/
theorem entropyNets_of_envelope {p : ℝ≥0∞} (hp : 1 ≤ p) {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ} (hF : MemLp F p Q)
    (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ}
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ,
      lpPackingNumber p Q (ENNReal.ofReal (ε * (eLpNorm F p Q).toReal)) 𝓕 ≤ N ∧
        log N ≤ C * ε ^ (-V)) :
    (∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) p Q ≤
      ENNReal.ofReal (2 * (eLpNorm F p Q).toReal)) ∧
    ∀ j : ℕ, 1 ≤ j → ∃ G : Finset (α → ℝ), (G : Set (α → ℝ)) ⊆ 𝓕 ∧
      (G.card : ℝ) ≤ exp (C * 2 ^ ((j : ℝ) * V)) ∧
      ∀ f ∈ 𝓕, ∃ g ∈ G, eLpNorm (f - g) p Q ≤
        ENNReal.ofReal (2 * (eLpNorm F p Q).toReal * 2 ^ (-(j : ℝ))) := by
  set L := (eLpNorm F p Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLeq : eLpNorm F p Q = ENNReal.ofReal L := (ENNReal.ofReal_toReal hF.eLpNorm_ne_top).symm
  have hb : ∀ g ∈ 𝓕, eLpNorm g p Q ≤ ENNReal.ofReal L := fun g hg => by
    rw [← hLeq]
    exact eLpNorm_mono_real (hm g hg).aestronglyMeasurable fun x => by
      rw [Real.norm_eq_abs]; exact henv g hg x
  refine ⟨fun f hf g hg => ?_, fun j hj => ?_⟩
  · calc eLpNorm (f - g) p Q = eLpNorm (f + -g) p Q := by rw [sub_eq_add_neg]
      _ ≤ eLpNorm f p Q + eLpNorm (-g) p Q := eLpNorm_add_le hp
      _ ≤ ENNReal.ofReal L + ENNReal.ofReal L := by
          rw [eLpNorm_neg]; exact add_le_add (hb f hf) (hb g hg)
      _ = ENNReal.ofReal (2 * L) := by rw [← ENNReal.ofReal_add hL0 hL0]; ring_nf
  · have hεj : (0 : ℝ) < 2 ^ (-(j : ℝ)) := by positivity
    have hεj1 : (2 : ℝ) ^ (-(j : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        linarith)
    obtain ⟨N, hN, hlogN⟩ := hpack _ hεj hεj1
    obtain ⟨S, hS𝓕, hScard, hSnet⟩ := exists_finset_net_of_lpPackingNumber_le hN
    refine ⟨S, hS𝓕, ?_, fun f hf => ?_⟩
    · have hpow : ((2 : ℝ) ^ (-(j : ℝ))) ^ (-V) = 2 ^ ((j : ℝ) * V) := by
        rw [← Real.rpow_mul (by norm_num)]; ring_nf
      rw [hpow] at hlogN
      have hSN : (S.card : ℝ) ≤ N := by exact_mod_cast hScard
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · rw [h0, Nat.cast_zero] at hSN; exact hSN.trans (exp_pos _).le
      · refine hSN.trans ?_
        rw [← Real.exp_log (by exact_mod_cast hpos : (0 : ℝ) < N)]
        exact Real.exp_le_exp.2 hlogN
    · obtain ⟨g, hg, hle⟩ := hSnet f hf
      refine ⟨g, hg, hle.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      nlinarith

/-- The symmetrized class `𝓕 ∪ −𝓕 ∪ {0}` satisfies the entropy hypothesis with `C + 2` in place
of `C` (`log(2N + 1) ≤ 2 + log N` and `ε^{−V} ≥ 1`). -/
theorem polyEntropy_union_neg_zero {p : ℝ≥0∞} {𝓕 : Set (α → ℝ)} {L C V : ℝ} (hC : 0 ≤ C)
    (hV : 0 ≤ V)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ,
      lpPackingNumber p Q (ENNReal.ofReal (ε * L)) 𝓕 ≤ N ∧ log N ≤ C * ε ^ (-V)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ,
      lpPackingNumber p Q (ENNReal.ofReal (ε * L)) (𝓕 ∪ -𝓕 ∪ {0}) ≤ N ∧
        log N ≤ (C + 2) * ε ^ (-V) := by
  intro ε hε hε1
  obtain ⟨N, hN, hlog⟩ := hpack ε hε hε1
  refine ⟨N + N + 1, ?_, ?_⟩
  · have hU := lpPackingNumber_union_le (lpPackingNumber_union_le hN (lpPackingNumber_neg_le hN))
      (lpPackingNumber_le_one_of_subsingleton (A := ({0} : Set (α → ℝ)))
        Set.subsingleton_singleton)
    exact hU
  · have hεV : 1 ≤ ε ^ (-V) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      simp only [add_zero, zero_add, Nat.cast_one, Real.log_one]
      have : 0 ≤ C * ε ^ (-V) := by positivity
      nlinarith
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hpos
      have h3 : ((N + N + 1 : ℕ) : ℝ) ≤ 3 * N := by push_cast; linarith
      have hlog3 : log ((N + N + 1 : ℕ) : ℝ) ≤ log 3 + log N := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) h3
      have : log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith

/-- `hullRateExp 2 = 1/2` (`r₀ = 2` in `L₂`). -/
theorem hullRateExp_two : hullRateExp 2 = 1 / 2 := by
  unfold hullRateExp; norm_num

/-- **Theorem 2.6.13 for `V > 2`, generalized to `L_r(Q)` (pp. 210–211).** Let `1 < r < ∞` and
`1/r₀ = hullRateExp r = min(1 − 1/r, 1/2)`. Let `𝓕` be a class of a.e.-measurable functions with
envelope `F ∈ L_r(Q)` (`|f| ≤ F`) such that, for `0 < ε < 1`,
`log D(ε‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ C ε^{−V}` (packing numbers; stated as a natural bound `N` with
`log N ≤ C ε^{−V}`), `C ≥ 0`, and `V > r₀`. Then for `0 < ε ≤ 1`,
`log D(ε‖F‖_{Q,r}, sconv 𝓕, L_r(Q)) ≤ K (1/ε)^V` with `K` depending on `r`, `C` and `V` only.
For `r = 2` (`hullRateExp_two`) the condition is `V > 2` and this is the third case of the
book's Theorem 2.6.13, with the book's exponent. The book cites Carl, Kyrezi and Pajor (1999)
without proof; the proof here is the library's (chaining with Maurey's lemma). Packing numbers in
hypothesis and conclusion; `Q` any measure. -/
theorem sconv_lpPackingNumber_le_of_polyEntropy_large {r : ℝ} (hr : 1 < r)
    {𝓕 : Set (α → ℝ)} (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ}
    (hF : MemLp F (ENNReal.ofReal r) Q) (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ}
    (hC : 0 ≤ C) (hV : 1 < hullRateExp r * V)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ,
      lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) 𝓕 ≤ N ∧
        log N ≤ C * ε ^ (-V))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) (sconv 𝓕) ≤ M ∧
      log M ≤ polyHullConstLarge (hullRateExp r) V (maureyConst r ^ (1 / r)) (C + 2) * 2 ^ V *
        (1 / ε) ^ V := by
  classical
  set p := ENNReal.ofReal r
  have hp : (1 : ℝ≥0∞) ≤ p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le
  have ha := hullRateExp_pos hr
  have hV0 : 0 < V := by
    by_contra h; push Not at h; nlinarith
  have hB : 0 < maureyConst r ^ (1 / r) := by
    have := one_le_maureyConst hr.le; positivity
  have hFn : MemLp (fun x => ‖F x‖) p Q := hF.norm
  have hnorm : eLpNorm (fun x => ‖F x‖) p Q = eLpNorm F p Q :=
    eLpNorm_norm F hF.aestronglyMeasurable
  have hm' : ∀ f ∈ 𝓕 ∪ -𝓕 ∪ {0}, AEMeasurable f Q := by
    rintro f ((hf | hf) | hf)
    · exact hm f hf
    · have := (hm _ (Set.mem_neg.1 hf)).neg
      simpa using this
    · rw [Set.mem_singleton_iff.1 hf]; exact aemeasurable_const
  have henv' : ∀ f ∈ 𝓕 ∪ -𝓕 ∪ {0}, ∀ x, |f x| ≤ ‖F x‖ := by
    rintro f ((hf | hf) | hf) x
    · exact (henv f hf x).trans (Real.le_norm_self _)
    · have := henv _ (Set.mem_neg.1 hf) x
      rw [Pi.neg_apply, abs_neg] at this
      exact this.trans (Real.le_norm_self _)
    · rw [Set.mem_singleton_iff.1 hf]; simp
  have hpack' := polyEntropy_union_neg_zero hC hV0.le hpack
  rw [← hnorm] at hpack'
  obtain ⟨hdiam, hnet⟩ := entropyNets_of_envelope hp hm' hFn henv' hpack'
  set L := (eLpNorm F p Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  rw [hnorm] at hdiam hnet
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le_of_entropy_large hp hB ha
    (hasMaureyNets_rpow hr.le) hm' (R := 2 * L) (by positivity) (by linarith) hV hdiam hnet
    (ε := ε / 2) (by positivity) (by linarith)
  refine ⟨M, ?_, hlog.trans (le_of_eq ?_)⟩
  · refine (lpPackingNumber_mono (sconv_subset_convexHull 𝓕)).trans (le_of_eq_of_le ?_ hM)
    congr 2; ring
  · rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp,
      Real.mul_rpow (by norm_num) (by positivity)]
    ring

/-- **Theorem 2.6.13 for `0 < V < 2`, weaker form, generalized to `L_r(Q)`.** Under the
hypotheses of `sconv_lpPackingNumber_le_of_polyEntropy_large` but with `0 ≤ V` and
`hullRateExp r · V < 1` (for `r = 2`: `V < 2`), for `0 < ε ≤ 1`,
`log D(ε‖F‖_{Q,r}, sconv 𝓕, L_r(Q)) ≤ K (1/ε)^{r₀}`, `r₀ = 1/hullRateExp r`. For `r = 2` this is
`K (1/ε)²`, weaker than the book's `K (1/ε)² (log 1/ε)^{1−2/V}` (first case of Theorem 2.6.13,
cited from Carl, Kyrezi and Pajor (1999)) by the factor `(log 1/ε)^{2/V − 1}`. The book's form
for `r = 2` is `sconv_lpPackingNumber_le_of_polyEntropy_small_sharp`. -/
theorem sconv_lpPackingNumber_le_of_polyEntropy_small {r : ℝ} (hr : 1 < r)
    {𝓕 : Set (α → ℝ)} (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ}
    (hF : MemLp F (ENNReal.ofReal r) Q) (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ}
    (hC : 0 ≤ C) (hV0 : 0 ≤ V) (hV : hullRateExp r * V < 1)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ,
      lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) 𝓕 ≤ N ∧
        log N ≤ C * ε ^ (-V))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) (sconv 𝓕) ≤ M ∧
      log M ≤ polyHullConstSmall (hullRateExp r) V (maureyConst r ^ (1 / r)) (C + 2) *
        2 ^ (1 / hullRateExp r) * (1 / ε) ^ (1 / hullRateExp r) := by
  classical
  set p := ENNReal.ofReal r
  have hp : (1 : ℝ≥0∞) ≤ p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le
  have ha := hullRateExp_pos hr
  have hB : 0 < maureyConst r ^ (1 / r) := by
    have := one_le_maureyConst hr.le; positivity
  have hFn : MemLp (fun x => ‖F x‖) p Q := hF.norm
  have hnorm : eLpNorm (fun x => ‖F x‖) p Q = eLpNorm F p Q :=
    eLpNorm_norm F hF.aestronglyMeasurable
  have hm' : ∀ f ∈ 𝓕 ∪ -𝓕 ∪ {0}, AEMeasurable f Q := by
    rintro f ((hf | hf) | hf)
    · exact hm f hf
    · have := (hm _ (Set.mem_neg.1 hf)).neg
      simpa using this
    · rw [Set.mem_singleton_iff.1 hf]; exact aemeasurable_const
  have henv' : ∀ f ∈ 𝓕 ∪ -𝓕 ∪ {0}, ∀ x, |f x| ≤ ‖F x‖ := by
    rintro f ((hf | hf) | hf) x
    · exact (henv f hf x).trans (Real.le_norm_self _)
    · have := henv _ (Set.mem_neg.1 hf) x
      rw [Pi.neg_apply, abs_neg] at this
      exact this.trans (Real.le_norm_self _)
    · rw [Set.mem_singleton_iff.1 hf]; simp
  have hpack' := polyEntropy_union_neg_zero hC hV0 hpack
  rw [← hnorm] at hpack'
  obtain ⟨hdiam, hnet⟩ := entropyNets_of_envelope hp hm' hFn henv' hpack'
  set L := (eLpNorm F p Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  rw [hnorm] at hdiam hnet
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le_of_entropy_small hp hB ha
    (hasMaureyNets_rpow hr.le) hm' (R := 2 * L) (by positivity) (by linarith) hV0 hV hdiam hnet
    (ε := ε / 2) (by positivity) (by linarith)
  refine ⟨M, ?_, hlog.trans (le_of_eq ?_)⟩
  · refine (lpPackingNumber_mono (sconv_subset_convexHull 𝓕)).trans (le_of_eq_of_le ?_ hM)
    congr 2; ring
  · rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp,
      Real.mul_rpow (by norm_num) (by positivity)]
    ring

/-- **Non-vacuity of Theorem 2.6.13 (`V > 2`).** In `L₂(Q)`, `Q` a probability measure, the class
`{0, 1}` of two constants with envelope `1` satisfies the entropy hypothesis with `C = 1` and
`V = 3` (`log 2 ≤ ε^{−3}`), and the conclusion bounds the entropy of the infinite class
`sconv {0, 1}` (the constants in `[−1, 1]`). -/
example [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber (ENNReal.ofReal 2) Q
        (ENNReal.ofReal (ε * (eLpNorm (fun _ : α => (1 : ℝ)) (ENNReal.ofReal 2) Q).toReal))
        (sconv ({0, fun _ => 1} : Set (α → ℝ))) ≤ M ∧
      log M ≤ polyHullConstLarge (hullRateExp 2) 3 (maureyConst 2 ^ (1 / (2 : ℝ))) (1 + 2) *
        2 ^ (3 : ℝ) * (1 / ε) ^ (3 : ℝ) := by
  classical
  refine sconv_lpPackingNumber_le_of_polyEntropy_large (by norm_num) (V := 3) (C := 1)
    (fun f hf => by
      rcases hf with rfl | rfl
      · exact aemeasurable_const
      · exact aemeasurable_const)
    (memLp_const 1) (fun f hf x => by rcases hf with rfl | rfl <;> simp) zero_le_one
    (by rw [hullRateExp_two]; norm_num) (fun ε' hε' hε'1 => ⟨2, ?_, ?_⟩) hε hε1
  · refine iSup_le fun S => iSup_le fun hS => iSup_le fun _ => ?_
    calc S.encard ≤ ({0, fun _ => 1} : Set (α → ℝ)).encard := Set.encard_le_encard hS
      _ ≤ 2 := by
          refine (Set.encard_insert_le _ _).trans ?_
          rw [Set.encard_singleton]; norm_num
      _ = ((2 : ℕ) : ℕ∞) := rfl
  · have h1 : 1 ≤ ε' ^ (-(3 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε' hε'1.le (by norm_num)
    have : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith

/-- **Non-vacuity of the small-`V` bound (`V < 2`).** In `L₂(Q)`, `Q` a probability measure, the
class `{0, 1}` of two constants with envelope `1` satisfies the entropy hypothesis with `C = 1` and
`V = 1` (`log 2 ≤ ε^{−1}`), and the conclusion bounds the entropy of the infinite class
`sconv {0, 1}` (the constants in `[−1, 1]`). -/
example [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber (ENNReal.ofReal 2) Q
        (ENNReal.ofReal (ε * (eLpNorm (fun _ : α => (1 : ℝ)) (ENNReal.ofReal 2) Q).toReal))
        (sconv ({0, fun _ => 1} : Set (α → ℝ))) ≤ M ∧
      log M ≤ polyHullConstSmall (hullRateExp 2) 1 (maureyConst 2 ^ (1 / (2 : ℝ))) (1 + 2) *
        2 ^ (1 / hullRateExp 2) * (1 / ε) ^ (1 / hullRateExp 2) := by
  classical
  refine sconv_lpPackingNumber_le_of_polyEntropy_small (by norm_num) (V := 1) (C := 1)
    (fun f hf => by
      rcases hf with rfl | rfl
      · exact aemeasurable_const
      · exact aemeasurable_const)
    (memLp_const 1) (fun f hf x => by rcases hf with rfl | rfl <;> simp) zero_le_one
    zero_le_one (by rw [hullRateExp_two]; norm_num) (fun ε' hε' hε'1 => ⟨2, ?_, ?_⟩) hε hε1
  · refine iSup_le fun S => iSup_le fun hS => iSup_le fun _ => ?_
    calc S.encard ≤ ({0, fun _ => 1} : Set (α → ℝ)).encard := Set.encard_le_encard hS
      _ ≤ 2 := by
          refine (Set.encard_insert_le _ _).trans ?_
          rw [Set.encard_singleton]; norm_num
      _ = ((2 : ℕ) : ℕ∞) := rfl
  · have h1 : 1 ≤ ε' ^ (-(1 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε' hε'1.le (by norm_num)
    have : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith

end EmpiricalProcess
