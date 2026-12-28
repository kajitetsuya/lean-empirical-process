/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.HullsEntropy
import EmpiricalProcess.VC.MaureyLp

/-!
# Entropy of convex hulls in `L_r(Q)` (Theorem 2.6.9, every `1 < r < ∞`)

van der Vaart and Wellner (2023), Theorem 2.6.9 (pp. 207–209): if
`N(ε‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ C (1/ε)^V` for `0 < ε < 1`, then
`log N(ε‖F‖_{Q,r}, conv 𝓕, L_r(Q)) ≤ K (1/ε)^{rV/((r−1)V + r)}` for `1 < r ≤ 2` and
`≤ K (1/ε)^{2V/(V+2)}` for `2 ≤ r < ∞`, with `K` depending on `r`, `C` and `V` only. Both
exponents are `1/W` with `W = 1/r₀ + 1/V`, `1/r₀ = min(1 − 1/r, 1/2)` (p. 208).

## Proof (library's route)

As for `r = 2` (`VC/HullEntropy.lean`), the book's nested induction is replaced by a direct
chaining over dyadic nets, with Lemma 2.6.11 for every `r` (`VC/MaureyLp.lean`) at each level and
the elementary bounds `log_multichoose_le_left`, `log_multichoose_le_right` in place of the
volumetric argument. The chaining is stated for an abstract Maurey property:

* `HasMaureyNets p Q B a`: the convex hull of every finite set of `L_p(Q)`-diameter `D` has a
  `B k^{−a} D`-net of at most `multichoose n k` points, for every `k ≥ 1`. Lemma 2.6.11 gives it
  for `p = r` with `a = 1/r₀` (`hasMaureyNets_rpow`).
* `convexHull_lpPackingNumber_dyadic_of_maurey`: under `HasMaureyNets p Q B a` and nets of `2^j`
  members of `𝓕` at radius `R 2^{−j/V}`, `log D(S R 2^{−nW}, conv 𝓕, L_p(Q)) ≤ K 2^n`,
  `W = a + 1/V`.

## Main results

* `convexHull_lpPackingNumber_le_of_maurey`: the `ε` form, `log D(εR) ≤ K (1/ε)^{V/(aV+1)}`.
* `convexHull_lpPackingNumber_le_rpow_of_envelope`: **Theorem 2.6.9** for every `1 < r < ∞`, in
  the book's form with an envelope, for packing numbers, with exponent
  `hullEntropyExp r V = V/((1/r₀) V + 1)`; `hullEntropyExp_of_le_two` and
  `hullEntropyExp_of_two_le` identify it with the book's two exponents.
* `sconv_lpPackingNumber_le_rpow_of_envelope`: the same bound for `sconv 𝓕` (p. 209).

## Deviations from the book

* Packing numbers throughout (they bound covering numbers, and `D(ε) ≤ N(ε/2)`).
* The book assumes a measurable square-integrable envelope with `QF^r < ∞`; the library needs
  only `F ∈ L_r(Q)` and a.e.-measurable members, and `Q` may be any measure.
* All constants are the library's own; they are explicit but not optimized.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Pointwise

variable {α : Type*} [MeasurableSpace α] {Q : Measure α}

/-! ### The abstract Maurey property and the chain -/

/-- **Maurey nets** (the conclusion of Lemma 2.6.11, p. 209, in the library's form): for every
finite set `G` of a.e.-measurable functions of `L_p(Q)`-diameter at most `D` and every `k ≥ 1`,
`conv G` has a `B k^{−a} D`-net of at most `multichoose #G k` points. -/
def HasMaureyNets (p : ℝ≥0∞) (Q : Measure α) (B a : ℝ) : Prop :=
  ∀ G : Finset (α → ℝ), (∀ g ∈ G, AEMeasurable g Q) → ∀ D : ℝ≥0∞,
    (∀ f ∈ G, ∀ g ∈ G, eLpNorm (f - g) p Q ≤ D) → ∀ k : ℕ, 1 ≤ k →
      ∃ N : Finset (α → ℝ), N.card ≤ Nat.multichoose G.card k ∧
        ∀ h ∈ convexHull ℝ (G : Set (α → ℝ)), ∃ c ∈ N,
          eLpNorm (h - c) p Q ≤ ENNReal.ofReal (B * (k : ℝ) ^ (-a)) * D

/-- **Lemma 2.6.11** as a Maurey property: `L_r(Q)`, `r ≥ 1`, with `B = A_r^{1/r}` and
`a = 1/r₀ = min(1 − 1/r, 1/2)`. -/
theorem hasMaureyNets_rpow {r : ℝ} (hr : 1 ≤ r) :
    HasMaureyNets (ENNReal.ofReal r) Q (maureyConst r ^ (1 / r)) (hullRateExp r) :=
  fun G hG _ hD _ hk => exists_net_convexHull_card_le_multichoose_rpow G hG hr hD hk

/-- Nets add under Minkowski sums in `L_p(Q)`, `p ≥ 1`: radii add and cardinalities multiply. -/
theorem exists_net_of_subset_add_lp {p : ℝ≥0∞} (hp : 1 ≤ p) {A B C : Set (α → ℝ)}
    (hA : ∀ h ∈ A, ∃ b ∈ B, ∃ c ∈ C, h = b + c) {NB NC : Finset (α → ℝ)} {ηB ηC : ℝ≥0∞}
    (hB : ∀ b ∈ B, ∃ x ∈ NB, eLpNorm (b - x) p Q ≤ ηB)
    (hC : ∀ c ∈ C, ∃ x ∈ NC, eLpNorm (c - x) p Q ≤ ηC) :
    ∃ N : Finset (α → ℝ), N.card ≤ NB.card * NC.card ∧
      ∀ h ∈ A, ∃ x ∈ N, eLpNorm (h - x) p Q ≤ ηB + ηC := by
  classical
  refine ⟨Finset.image₂ (· + ·) NB NC, Finset.card_image₂_le _ _ _, fun h hh => ?_⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := hA h hh
  obtain ⟨xb, hxb, hb'⟩ := hB b hb
  obtain ⟨xc, hxc, hc'⟩ := hC c hc
  refine ⟨xb + xc, Finset.mem_image₂_of_mem hxb hxc, ?_⟩
  calc eLpNorm (b + c - (xb + xc)) p Q = eLpNorm ((b - xb) + (c - xc)) p Q := by
        congr 1; abel
    _ ≤ eLpNorm (b - xb) p Q + eLpNorm (c - xc) p Q := eLpNorm_add_le hp
    _ ≤ ηB + ηC := add_le_add hb' hc'

/-- **The chain (proof of Theorem 2.6.9, p. 208, library's non-inductive form), any Maurey
property.** Let `F j` be finite sets of a.e.-measurable functions with `#F 0 ≤ 1` and every member
of `F (j+1)` within `ρ j` of `F j` in `L_p(Q)`. If `B k_j^{−a} (2ρ_j) ≤ η_j` with `k_j ≥ 1`, then
`conv (F J)` has a `∑_{j<J} η_j`-net of at most `∏_{j<J} multichoose #F(j+1) k_j` points. -/
theorem exists_net_convexHull_chain_of_maurey {p : ℝ≥0∞} (hp : 1 ≤ p) {B a : ℝ}
    (hM : HasMaureyNets p Q B a) (F : ℕ → Finset (α → ℝ))
    (hm : ∀ j, ∀ f ∈ F j, AEMeasurable f Q) (h0 : (F 0).card ≤ 1) (ρ : ℕ → ℝ≥0∞)
    (hnet : ∀ j, ∀ f ∈ F (j + 1), ∃ g ∈ F j, eLpNorm (f - g) p Q ≤ ρ j) (k : ℕ → ℕ)
    (hk : ∀ j, 1 ≤ k j) (η : ℕ → ℝ≥0∞)
    (hη : ∀ j, ENNReal.ofReal (B * (k j : ℝ) ^ (-a)) * (2 * ρ j) ≤ η j) (J : ℕ) :
    ∃ N : Finset (α → ℝ),
      N.card ≤ ∏ j ∈ Finset.range J, Nat.multichoose (F (j + 1)).card (k j) ∧
      ∀ h ∈ convexHull ℝ (F J : Set (α → ℝ)), ∃ c ∈ N,
        eLpNorm (h - c) p Q ≤ ∑ j ∈ Finset.range J, η j := by
  classical
  induction J with
  | zero =>
    refine ⟨F 0, by simpa using h0, fun h hh => ⟨h, ?_, by simp⟩⟩
    have hsub : (F 0 : Set (α → ℝ)).Subsingleton := fun a ha b hb =>
      Finset.card_le_one.1 h0 a ha b hb
    exact convexHull_min subset_rfl hsub.convex hh
  | succ J ih =>
    obtain ⟨N, hNcard, hN⟩ := ih
    choose! pr hprF hpr using hnet J
    set G := (F (J + 1)).image fun f => f - pr f
    have hGm : ∀ g ∈ G, AEMeasurable g Q := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      exact (hm _ f hf).sub (hm _ _ (hprF f hf))
    have hGd : ∀ g ∈ G, ∀ g' ∈ G, eLpNorm (g - g') p Q ≤ 2 * ρ J := by
      intro g hg g' hg'
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hg'
      calc eLpNorm ((f - pr f) - (f' - pr f')) p Q
          = eLpNorm ((f - pr f) + -(f' - pr f')) p Q := by rw [sub_eq_add_neg]
        _ ≤ eLpNorm (f - pr f) p Q + eLpNorm (-(f' - pr f')) p Q := eLpNorm_add_le hp
        _ ≤ ρ J + ρ J := by rw [eLpNorm_neg]; exact add_le_add (hpr f hf) (hpr f' hf')
        _ = 2 * ρ J := (two_mul _).symm
    obtain ⟨M, hMcard, hM'⟩ := hM G hGm _ hGd (k J) (hk J)
    obtain ⟨N', hN'card, hN'⟩ := exists_net_of_subset_add_lp hp
      (fun h hh => exists_add_of_mem_convexHull pr hprF hh) hN
      (fun h hh => by
        obtain ⟨c, hc, hle⟩ := hM' h hh
        exact ⟨c, hc, hle.trans (hη J)⟩)
    refine ⟨N', hN'card.trans ?_, ?_⟩
    · rw [Finset.prod_range_succ]
      exact Nat.mul_le_mul hNcard ((hMcard.trans (multichoose_mono_left
        (Finset.card_image_le) _)))
    · intro h hh
      obtain ⟨c, hc, hle⟩ := hN' h hh
      exact ⟨c, hc, by rwa [Finset.sum_range_succ]⟩

/-! ### Level estimates with a general count constant -/

/-- A coarse level: `N = 2^a` points, `k ≤ c 2^E`, `2^a ≤ 2 · 2^E`. -/
theorem log_multichoose_le_coarse' {N k : ℕ} (hN : 0 < N) {δ a E c : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hNa : (N : ℝ) = 2 ^ a) (hk : (k : ℝ) ≤ c * 2 ^ E)
    (haE : (2 : ℝ) ^ a ≤ 2 * 2 ^ E) :
    log (Nat.multichoose N k) ≤ (1 + 1 / δ) * ((2 + c) * 2 ^ (a * (1 - δ) + E * δ)) := by
  refine (log_multichoose_le_left hN hδ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hNk : ((N + k : ℕ) : ℝ) ≤ (2 + c) * 2 ^ E := by push_cast; nlinarith
  have h2E : (0 : ℝ) < 2 ^ E := by positivity
  calc (N : ℝ) ^ (1 - δ) * ((N + k : ℕ) : ℝ) ^ δ ≤ (N : ℝ) ^ (1 - δ) * ((2 + c) * 2 ^ E) ^ δ := by
        gcongr
    _ = 2 ^ (a * (1 - δ)) * ((2 + c) ^ δ * 2 ^ (E * δ)) := by
        rw [hNa, ← Real.rpow_mul (by norm_num), Real.mul_rpow (by positivity) h2E.le,
          ← Real.rpow_mul (by norm_num)]
    _ ≤ 2 ^ (a * (1 - δ)) * ((2 + c) * 2 ^ (E * δ)) := by
        gcongr
        exact rpow_le_self_of_one_le (by linarith) hδ1
    _ = (2 + c) * 2 ^ (a * (1 - δ) + E * δ) := by rw [Real.rpow_add two_pos]; ring

/-- A fine level: `N = 2^a` points, `1 ≤ k ≤ c 2^E`, `2^E ≤ 2^a`. -/
theorem log_multichoose_le_fine' {N k : ℕ} (hN : 0 < N) (hk0 : 0 < k) {δ a E c : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hc : 1 ≤ c) (hNa : (N : ℝ) = 2 ^ a) (hk : (k : ℝ) ≤ c * 2 ^ E)
    (hEa : (2 : ℝ) ^ E ≤ 2 ^ a) :
    log (Nat.multichoose N k) ≤ (1 + 1 / δ) * ((1 + c) * 2 ^ (E * (1 - δ) + a * δ)) := by
  refine (log_multichoose_le_right hN hk0 hδ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2E : (0 : ℝ) < 2 ^ E := by positivity
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have hNk : ((N + k : ℕ) : ℝ) ≤ (1 + c) * 2 ^ a := by push_cast; nlinarith
  have h1δ : 0 ≤ 1 - δ := by linarith
  calc (k : ℝ) ^ (1 - δ) * ((N + k : ℕ) : ℝ) ^ δ
        ≤ (c * 2 ^ E) ^ (1 - δ) * ((1 + c) * 2 ^ a) ^ δ := by
        gcongr
    _ = (c ^ (1 - δ) * 2 ^ (E * (1 - δ))) * ((1 + c) ^ δ * 2 ^ (a * δ)) := by
        rw [Real.mul_rpow (by linarith) h2E.le, Real.mul_rpow (by linarith) h2a.le,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    _ ≤ ((1 + c) ^ (1 - δ) * 2 ^ (E * (1 - δ))) * ((1 + c) ^ δ * 2 ^ (a * δ)) := by
        gcongr
        linarith
    _ = ((1 + c) ^ (1 - δ) * (1 + c) ^ δ) * (2 ^ (E * (1 - δ)) * 2 ^ (a * δ)) := by ring
    _ = (1 + c) * 2 ^ (E * (1 - δ) + a * δ) := by
        rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one,
          ← Real.rpow_add two_pos]

/-! ### The constants (library's) -/

/-- The exponent `W = a + 1/V` (the book's `W = r₀⁻¹ + 1/V`, p. 208). -/
noncomputable def hullWLp (a V : ℝ) : ℝ := a + 1 / V

/-- Exponent `δ` at the coarse levels (library's). -/
noncomputable def hullDeltaCoarse (a V : ℝ) : ℝ := a * V / (2 * a * V + 3)

/-- Exponent `δ` at the fine levels (library's). -/
noncomputable def hullDeltaFine (a V : ℝ) : ℝ := 1 / (4 * a * V + 2)

/-- Ratio of the fine-level costs (library's). -/
noncomputable def hullQFine (a V : ℝ) : ℝ := (2 : ℝ) ^ (-(1 / (4 * a * V)))

/-- Count constant `c = (2B)^{1/a} + 1` (library's). -/
noncomputable def hullCountConst (a B : ℝ) : ℝ := (2 * B) ^ (1 / a) + 1

/-- Entropy constant of `convexHull_lpPackingNumber_dyadic_of_maurey` (library's). -/
noncomputable def hullCostLp (a V B : ℝ) : ℝ :=
  2 * (1 + 1 / hullDeltaCoarse a V) * (2 + hullCountConst a B) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) +
    2 * (1 + 1 / hullDeltaFine a V) * (1 + hullCountConst a B) / (1 - hullQFine a V)

theorem hullQFine_lt_one {a V : ℝ} (ha : 0 < a) (hV : 0 < V) : hullQFine a V < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : 0 < 1 / (4 * a * V) := by positivity
    linarith)

theorem hullQFine_pos (a V : ℝ) : 0 < hullQFine a V := by unfold hullQFine; positivity

theorem one_le_hullCountConst {a B : ℝ} (hB : 0 ≤ B) : 1 ≤ hullCountConst a B := by
  unfold hullCountConst
  have : 0 ≤ (2 * B) ^ (1 / a) := by positivity
  linarith

theorem hullCostLp_nonneg {a V B : ℝ} (ha : 0 < a) (hV : 0 < V) (hB : 0 ≤ B) :
    0 ≤ hullCostLp a V B := by
  have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 := hullQFine_lt_one ha hV
  have hc := one_le_hullCountConst (a := a) hB
  unfold hullCostLp hullDeltaCoarse hullDeltaFine
  have : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
  have : 0 < 1 - hullQFine a V := by linarith
  have : 0 < 2 + hullCountConst a B := by linarith
  have : 0 < 1 + hullCountConst a B := by linarith
  positivity

/-! ### Theorem 2.6.9, dyadic form, for any Maurey property -/

/-- **Theorem 2.6.9, dyadic form, for any Maurey property (library's general form).** Let
`L_p(Q)`, `p ≥ 1`, satisfy `HasMaureyNets p Q B a` with `B > 0`, `a > 0`, and let `𝓕` be a class
of a.e.-measurable functions that has, for every `j`, an `R 2^{−j/V}`-net of at most `2^j`
members of `𝓕` in `L_p(Q)` (the book's "`𝓕` can be covered by `n` balls of radius `L n^{−1/V}`",
p. 208, at `n = 2^j`). Then for every `n` there is `M` with
`D(hullScale V · R · 2^{−nW}, conv 𝓕, L_p(Q)) ≤ M` and `log M ≤ hullCostLp a V B · 2^n`,
`W = a + 1/V`. For `L_r(Q)` (Lemma 2.6.11), `a = 1/r₀` and this is the book's (2.6.10). -/
theorem convexHull_lpPackingNumber_dyadic_of_maurey {p : ℝ≥0∞} (hp : 1 ≤ p) {B a : ℝ}
    (hB : 0 < B) (ha : 0 < a) (hM : HasMaureyNets p Q B a) {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {V R : ℝ} (hV : 0 < V) (hR : 0 ≤ R)
    (hnet : ∀ j : ℕ, ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧ F.card ≤ 2 ^ j ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) p Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ) / V)))
    (n : ℕ) :
    ∃ M : ℕ, lpPackingNumber p Q (ENNReal.ofReal (hullScale V * R * 2 ^ (-(n : ℝ) * hullWLp a V)))
      (convexHull ℝ 𝓕) ≤ M ∧ log M ≤ hullCostLp a V B * 2 ^ n := by
  classical
  choose F hF𝓕 hFcard hFnet using hnet
  set W := hullWLp a V with hW
  set q := hullQ V with hq
  set q₂ := hullQFine a V with hq₂
  set c := hullCountConst a B with hcdef
  have hc1 : 1 ≤ c := one_le_hullCountConst hB.le
  set J := n + ⌊(n : ℝ) * V * a⌋₊ with hJ
  let m : ℕ → ℕ := fun j => (n - j) + (j - n)
  let ρ : ℕ → ℝ := fun j => R * 2 ^ (-(j : ℝ) / V)
  let e : ℝ := 2 ^ (-(n : ℝ) * W)
  let η : ℕ → ℝ := fun j => R * e * 2 ^ (-(m j : ℝ) / (2 * V))
  let E : ℕ → ℝ := fun j => (1 / a) * (-(j : ℝ) / V + n * W + m j / (2 * V))
  let k : ℕ → ℕ := fun j => ⌈(2 * B) ^ (1 / a) * (2 : ℝ) ^ E j⌉₊
  have he : 0 < e := by simp only [e]; positivity
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by simp only [ρ]; positivity
  have hη0 : ∀ j, 0 ≤ η j := fun j => by simp only [η]; positivity
  have hx0 : ∀ j, 0 < (2 * B) ^ (1 / a) * (2 : ℝ) ^ E j := fun j => by positivity
  have hk1 : ∀ j, 1 ≤ k j := fun j => Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (hx0 j)).ne'
  -- the Maurey radius at level `j` is at most `η j`
  have hηr : ∀ j, B * (k j : ℝ) ^ (-a) * (2 * ρ j) ≤ η j := by
    intro j
    have hkx : (2 * B) ^ (1 / a) * (2 : ℝ) ^ E j ≤ k j := Nat.le_ceil _
    have hpow : (k j : ℝ) ^ (-a) ≤ ((2 * B) ^ (1 / a) * (2 : ℝ) ^ E j) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (hx0 j) hkx (by linarith)
    have hid : ((2 * B) ^ (1 / a) * (2 : ℝ) ^ E j) ^ (-a) = (2 * B)⁻¹ * 2 ^ (-(a * E j)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by norm_num), show 1 / a * -a = -1 by field_simp, Real.rpow_neg_one]
      ring_nf
    have hexp : -(a * E j) + -(j : ℝ) / V = -(n : ℝ) * W + -(m j : ℝ) / (2 * V) := by
      simp only [E]; field_simp; ring
    calc B * (k j : ℝ) ^ (-a) * (2 * ρ j)
        ≤ B * ((2 * B)⁻¹ * 2 ^ (-(a * E j))) * (2 * ρ j) := by
          rw [← hid]; gcongr
      _ = R * (2 ^ (-(a * E j)) * 2 ^ (-(j : ℝ) / V)) := by
          simp only [ρ]; field_simp
      _ = η j := by
          simp only [η, e]
          rw [← Real.rpow_add two_pos, hexp, Real.rpow_add two_pos]
          ring
  have hη : ∀ j, ENNReal.ofReal (B * (k j : ℝ) ^ (-a)) * (2 * ENNReal.ofReal (ρ j)) ≤
      ENNReal.ofReal (η j) := by
    intro j
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (ρ j) = ENNReal.ofReal (2 * ρ j) by
        rw [ENNReal.ofReal_mul (p := 2) (q := ρ j) (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hηr j)
  obtain ⟨N, hNcard, hN⟩ := exists_net_convexHull_chain_of_maurey hp hM F
    (fun j f hf => hm f (hF𝓕 j hf)) (by simpa using hFcard 0)
    (fun j => ENNReal.ofReal (ρ j)) (fun j f hf => hFnet j f (hF𝓕 (j + 1) hf)) k hk1
    (fun j => ENNReal.ofReal (η j)) hη J
  -- the net for `conv 𝓕`
  have hnetF : ∀ h ∈ convexHull ℝ 𝓕, ∃ c ∈ N,
      eLpNorm (h - c) p Q ≤ ENNReal.ofReal (ρ J) + ∑ j ∈ Finset.range J, ENNReal.ofReal (η j) := by
    intro h hh
    obtain ⟨h', hh', hle⟩ := exists_mem_convexHull_eLpNorm_sub_le hp (hFnet J) h hh
    obtain ⟨c, hc, hle'⟩ := hN h' hh'
    refine ⟨c, hc, ?_⟩
    calc eLpNorm (h - c) p Q = eLpNorm ((h - h') + (h' - c)) p Q := by congr 1; abel
      _ ≤ eLpNorm (h - h') p Q + eLpNorm (h' - c) p Q := eLpNorm_add_le hp
      _ ≤ _ := add_le_add hle hle'
  set M : ℕ := ∏ j ∈ Finset.range J, Nat.multichoose (2 ^ (j + 1)) (k j) with hM
  have hNM : N.card ≤ M := hNcard.trans (Finset.prod_le_prod fun j _ =>
    multichoose_mono_left (hFcard (j + 1)) _)
  refine ⟨M, ?_, ?_⟩
  · -- the scale
    refine (lpPackingNumber_anti ?_).trans
      ((lpPackingNumber_two_mul_le_card hp hnetF).trans (by exact_mod_cast hNM))
    have hJV : -(J : ℝ) / V ≤ 1 / V + -(n : ℝ) * W := by
      have hfl : (n : ℝ) * V * a < ⌊(n : ℝ) * V * a⌋₊ + 1 := Nat.lt_floor_add_one _
      have hJr : (J : ℝ) = n + ⌊(n : ℝ) * V * a⌋₊ := by rw [hJ]; push_cast; ring
      rw [hW, hullWLp]
      have hid' : -(J : ℝ) / V - (1 / V + -(n : ℝ) * (a + 1 / V)) =
          (-(J : ℝ) - 1 + n * V * a + n) / V := by
        field_simp; ring
      have hnum : -(J : ℝ) - 1 + n * V * a + n ≤ 0 := by rw [hJr]; linarith
      have := div_nonpos_of_nonpos_of_nonneg hnum hV.le
      linarith
    have hρJ : ρ J ≤ R * 2 ^ (1 / V) * e := by
      simp only [ρ, e]
      rw [mul_assoc, ← Real.rpow_add two_pos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hJV) hR
    have hηsum : ∑ j ∈ Finset.range J, η j ≤ R * e * (2 / (1 - q)) := by
      have hqm : ∀ j, (2 : ℝ) ^ (-(m j : ℝ) / (2 * V)) = q ^ m j := fun j => by
        rw [hq, hullQ, two_rpow_neg_pow]; congr 1; ring
      have hsplit := sum_range_split_le (fun j => q ^ m j) (n := n) (J := J) (A := 1) (B := 1)
        (q := q) (r := q) zero_le_one zero_le_one (hullQ_pos V).le (hullQ_lt_one hV)
        (hullQ_pos V).le (hullQ_lt_one hV)
        (fun j _ hj => by simp only [m]; rw [Nat.sub_eq_zero_of_le hj, add_zero, one_mul])
        (fun j _ hj => by simp only [m]; rw [Nat.sub_eq_zero_of_le hj.le, zero_add, one_mul])
      calc ∑ j ∈ Finset.range J, η j = R * e * ∑ j ∈ Finset.range J, q ^ m j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by simp only [η]; rw [hqm]
        _ ≤ R * e * (1 / (1 - q) + 1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left hsplit (mul_nonneg hR he.le)
        _ = R * e * (2 / (1 - q)) := by ring
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hη0 j, ← ENNReal.ofReal_add (hρ0 J)
      (Finset.sum_nonneg fun j _ => hη0 j), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hullScale]
    rw [← hq]
    have : 2 * (ρ J + ∑ j ∈ Finset.range J, η j) ≤
        2 * (R * 2 ^ (1 / V) * e + R * e * (2 / (1 - q))) := by linarith
    refine this.trans (le_of_eq ?_)
    simp only [e]
    ring
  · -- the entropy
    have hpos : ∀ j, 0 < Nat.multichoose (2 ^ (j + 1)) (k j) := fun j =>
      multichoose_pos (by positivity)
    rw [hM, Nat.cast_prod, Real.log_prod fun j _ => by exact_mod_cast (hpos j).ne']
    have hq1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    set δ₁ := hullDeltaCoarse a V with hδ₁def
    set δ₂ := hullDeltaFine a V with hδ₂def
    have haV : 0 < a * V := by positivity
    have hδ₁ : 0 < δ₁ := by rw [hδ₁def, hullDeltaCoarse]; positivity
    have hδ₁1 : δ₁ ≤ 1 := by
      rw [hδ₁def, hullDeltaCoarse, div_le_one (by positivity)]; linarith
    have hδ₂ : 0 < δ₂ := by rw [hδ₂def, hullDeltaFine]; positivity
    have hδ₂1 : δ₂ ≤ 1 := by
      rw [hδ₂def, hullDeltaFine, div_le_one (by positivity)]; linarith
    -- `k ≤ c · 2^E` when `E ≥ 0`
    have hkE : ∀ j, 0 ≤ E j → (k j : ℝ) ≤ c * 2 ^ E j := by
      intro j hE
      have h1 : (1 : ℝ) ≤ 2 ^ E j := Real.one_le_rpow (by norm_num) hE
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 * B) ^ (1 / a) * 2 ^ E j by positivity)
      simp only [k]
      rw [hcdef, hullCountConst]
      nlinarith
    have hNa : ∀ j : ℕ, ((2 ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((j : ℝ) + 1) := fun j => by
      rw [two_rpow_natCast]; push_cast; ring_nf
    have e2 : (2 : ℝ) * 2 ^ n = 2 ^ ((n : ℝ) + 1) := by
      rw [Real.rpow_add_one two_ne_zero (n : ℝ), Real.rpow_natCast]; ring
    have hcoarse : ∀ j < J, j ≤ n → log (Nat.multichoose (2 ^ (j + 1)) (k j)) ≤
        2 * (1 + 1 / δ₁) * (2 + c) * 2 ^ n * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n - j) := by
      intro j _ hj
      set s : ℝ := ((n - j : ℕ) : ℝ) with hs
      have hjs : (j : ℝ) = n - s := by rw [hs, Nat.cast_sub hj]; ring
      have hEj : E j = n + 3 * s / (2 * a * V) := by
        simp only [E, m]
        rw [Nat.sub_eq_zero_of_le hj, add_zero, ← hs, hjs, hW, hullWLp]
        field_simp
        ring
      have hs0 : 0 ≤ s := by positivity
      have hE0 : 0 ≤ E j := by rw [hEj]; positivity
      have hb := log_multichoose_le_coarse' (N := 2 ^ (j + 1)) (k := k j) (c := c)
        (by positivity) hδ₁ hδ₁1 (by linarith) (hNa j) (hkE j hE0) (by
          rw [show (2 : ℝ) * 2 ^ E j = 2 ^ (E j + 1) by
            rw [Real.rpow_add_one two_ne_zero (E j)]; ring]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [hEj, hjs]
          have : 0 ≤ 3 * s / (2 * a * V) := by positivity
          linarith)
      refine hb.trans ?_
      have hexp : ((j : ℝ) + 1) * (1 - δ₁) + E j * δ₁ ≤ n + 1 - s / 2 := by
        have hd : δ₁ * (1 + 3 / (2 * a * V)) = 1 / 2 := by
          rw [hδ₁def, hullDeltaCoarse]; field_simp
        have : ((j : ℝ) + 1) * (1 - δ₁) + E j * δ₁ = n + 1 - δ₁ - s / 2 := by
          rw [hEj, hjs]
          have : 3 * s / (2 * a * V) * δ₁ = s * (δ₁ * (3 / (2 * a * V))) := by ring
          rw [show (n - s + 1) * (1 - δ₁) + (n + 3 * s / (2 * a * V)) * δ₁ =
            n + 1 - δ₁ - s + s * (δ₁ * (1 + 3 / (2 * a * V))) by ring, hd]
          ring
        rw [this]
        linarith
      have h2 : (2 : ℝ) ^ (((j : ℝ) + 1) * (1 - δ₁) + E j * δ₁) ≤
          2 * 2 ^ n * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n - j) := by
        rw [two_rpow_neg_pow, ← hs, e2, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith
      calc (1 + 1 / δ₁) * ((2 + c) * 2 ^ (((j : ℝ) + 1) * (1 - δ₁) + E j * δ₁))
          ≤ (1 + 1 / δ₁) * ((2 + c) * (2 * 2 ^ n * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n - j))) := by
            gcongr
        _ = _ := by ring
    have hfine : ∀ j < J, n < j → log (Nat.multichoose (2 ^ (j + 1)) (k j)) ≤
        2 * (1 + 1 / δ₂) * (1 + c) * 2 ^ n * q₂ ^ (j - n) := by
      intro j hjJ hj
      set t : ℝ := ((j - n : ℕ) : ℝ) with ht
      have hjt : (j : ℝ) = n + t := by rw [ht, Nat.cast_sub hj.le]; ring
      have htV : t ≤ n * V * a := by
        have : j - n < ⌊(n : ℝ) * V * a⌋₊ := by omega
        have h' : ((j - n : ℕ) : ℝ) < ⌊(n : ℝ) * V * a⌋₊ := by exact_mod_cast this
        have := Nat.floor_le (show (0 : ℝ) ≤ n * V * a by positivity)
        rw [ht]; linarith
      have hEj : E j = n - t / (2 * a * V) := by
        simp only [E, m]
        rw [Nat.sub_eq_zero_of_le hj.le, zero_add, ← ht, hjt, hW, hullWLp]
        field_simp
        ring
      have ht0 : 0 ≤ t := by positivity
      have htV' : t / (2 * a * V) ≤ n := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hE0 : 0 ≤ E j := by rw [hEj]; linarith
      have hEn : E j ≤ n := by
        rw [hEj]; have := div_nonneg ht0 (by positivity : (0 : ℝ) ≤ 2 * a * V); linarith
      have hb := log_multichoose_le_fine' (N := 2 ^ (j + 1)) (k := k j) (c := c)
        (by positivity) (hk1 j) hδ₂ hδ₂1 hc1 (hNa j) (hkE j hE0) (by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [hjt]; linarith)
      refine hb.trans ?_
      have hexp : E j * (1 - δ₂) + ((j : ℝ) + 1) * δ₂ ≤ n + 1 - t / (4 * a * V) := by
        have hd : δ₂ * (1 + 1 / (2 * a * V)) = 1 / (4 * a * V) := by
          rw [hδ₂def, hullDeltaFine]; field_simp; ring
        have : E j * (1 - δ₂) + ((j : ℝ) + 1) * δ₂ = n + δ₂ - t / (4 * a * V) := by
          rw [hEj, hjt]
          rw [show (n - t / (2 * a * V)) * (1 - δ₂) + (n + t + 1) * δ₂ =
            n + δ₂ - t / (2 * a * V) + t * (δ₂ * (1 + 1 / (2 * a * V))) by ring, hd]
          field_simp; ring
        rw [this]
        linarith
      have h2 : (2 : ℝ) ^ (E j * (1 - δ₂) + ((j : ℝ) + 1) * δ₂) ≤ 2 * 2 ^ n * q₂ ^ (j - n) := by
        rw [hq₂, hullQFine, two_rpow_neg_pow, ← ht, e2, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : -(1 / (4 * a * V) * t) = -(t / (4 * a * V)) := by ring
        linarith
      calc (1 + 1 / δ₂) * ((1 + c) * 2 ^ (E j * (1 - δ₂) + ((j : ℝ) + 1) * δ₂))
          ≤ (1 + 1 / δ₂) * ((1 + c) * (2 * 2 ^ n * q₂ ^ (j - n))) := by gcongr
        _ = _ := by ring
    have hsplit := sum_range_split_le
      (fun j => log (Nat.multichoose (2 ^ (j + 1)) (k j))) (n := n) (J := J)
      (A := 2 * (1 + 1 / δ₁) * (2 + c) * 2 ^ n) (B := 2 * (1 + 1 / δ₂) * (1 + c) * 2 ^ n)
      (q := (2 : ℝ) ^ (-(1 / 2 : ℝ))) (r := q₂) (by positivity) (by positivity) (by positivity)
      hq1 (hullQFine_pos a V).le (hullQFine_lt_one ha hV) hcoarse hfine
    refine hsplit.trans (le_of_eq ?_)
    simp only [hullCostLp]
    rw [← hδ₁def, ← hδ₂def, ← hcdef, ← hq₂]
    ring

/-! ### The `ε` form and the book's form -/

/-- The entropy constant of `convexHull_lpPackingNumber_le_of_maurey` (library's). -/
noncomputable def hullEntropyConstLp (a V B : ℝ) : ℝ :=
  2 * hullCostLp a V B * hullScale V ^ (V / (a * V + 1))

/-- **Theorem 2.6.9, `ε` form, any Maurey property (library's general form).** Under the
hypotheses of `convexHull_lpPackingNumber_dyadic_of_maurey`, for `0 < ε ≤ 1`,
`log D(εR, conv 𝓕, L_p(Q)) ≤ K (1/ε)^{V/(aV+1)}` with `K = hullEntropyConstLp a V B`. The
exponent is `1/W`, `W = a + 1/V`. -/
theorem convexHull_lpPackingNumber_le_of_maurey {p : ℝ≥0∞} (hp : 1 ≤ p) {B a : ℝ}
    (hB : 0 < B) (ha : 0 < a) (hM : HasMaureyNets p Q B a) {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {V R : ℝ} (hV : 0 < V) (hR : 0 ≤ R)
    (hnet : ∀ j : ℕ, ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧ F.card ≤ 2 ^ j ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) p Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ) / V)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber p Q (ENNReal.ofReal (ε * R)) (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ hullEntropyConstLp a V B * (1 / ε) ^ (V / (a * V + 1)) := by
  set S := hullScale V with hSdef
  have hS : 1 < S := one_lt_hullScale hV
  set W := hullWLp a V with hWdef
  have hW : 0 < W := by rw [hWdef, hullWLp]; positivity
  have hW' : 1 / W = V / (a * V + 1) := by rw [hWdef, hullWLp]; field_simp
  have hy : 1 < S / ε := by rw [lt_div_iff₀ hε]; linarith
  have hy0 : 0 < S / ε := by linarith
  set n := ⌈Real.logb 2 (S / ε) / W⌉₊ with hn
  obtain ⟨M, hM', hlog⟩ := convexHull_lpPackingNumber_dyadic_of_maurey hp hB ha hM hm hV hR hnet n
  refine ⟨M, (lpPackingNumber_anti ?_).trans hM', hlog.trans ?_⟩
  · apply ENNReal.ofReal_le_ofReal
    have h1 : Real.logb 2 (S / ε) ≤ n * W := by
      have := Nat.le_ceil (Real.logb 2 (S / ε) / W)
      rwa [← hn, div_le_iff₀ hW] at this
    have h2 : S / ε ≤ 2 ^ ((n : ℝ) * W) := by
      calc S / ε = 2 ^ (Real.logb 2 (S / ε)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hy0).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    have h2' : S ≤ 2 ^ ((n : ℝ) * W) * ε := by rwa [div_le_iff₀ hε] at h2
    have h3 : S * 2 ^ (-(n : ℝ) * W) ≤ ε := by
      have hpos : (0 : ℝ) < 2 ^ ((n : ℝ) * W) := by positivity
      rw [neg_mul, Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ hpos]
      linarith
    calc S * R * 2 ^ (-(n : ℝ) * W) = (S * 2 ^ (-(n : ℝ) * W)) * R := by ring
      _ ≤ ε * R := mul_le_mul_of_nonneg_right h3 hR
  · have h1 : (n : ℝ) < Real.logb 2 (S / ε) / W + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.logb_nonneg (by norm_num) hy.le) hW.le)
    have h2 : (2 : ℝ) ^ n ≤ 2 * (S / ε) ^ (1 / W) := by
      calc (2 : ℝ) ^ n = 2 ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
        _ ≤ 2 ^ (Real.logb 2 (S / ε) / W + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
        _ = 2 * (S / ε) ^ (1 / W) := by
            rw [Real.rpow_add_one two_ne_zero, div_eq_mul_one_div (Real.logb 2 (S / ε)) W,
              Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hy0]
            ring
    have h3 : (S / ε) ^ (1 / W) = S ^ (1 / W) * (1 / ε) ^ (1 / W) := by
      rw [div_eq_mul_one_div S ε, Real.mul_rpow (by positivity) (by positivity)]
    calc hullCostLp a V B * 2 ^ n ≤ hullCostLp a V B * (2 * (S / ε) ^ (1 / W)) :=
          mul_le_mul_of_nonneg_left h2 (hullCostLp_nonneg ha hV hB.le)
      _ = hullEntropyConstLp a V B * (1 / ε) ^ (V / (a * V + 1)) := by
          rw [h3, hW', hullEntropyConstLp, ← hSdef]
          ring

/-- **Theorem 2.6.9, envelope form, any Maurey property (library's general form).** Let `𝓕` be
a class of a.e.-measurable functions with envelope `F ∈ L_p(Q)` (`|f| ≤ F`), `p ≥ 1`, and suppose
that for `0 < ε < 1` the packing number `D(ε‖F‖_{Q,p}, 𝓕, L_p(Q))` is at most every natural
number `≥ C ε^{−V}`, `C ≥ 1`, `V > 0`. Under `HasMaureyNets p Q B a`, for `0 < ε ≤ 1`,
`log D(ε‖F‖_{Q,p}, conv 𝓕, L_p(Q)) ≤ K (1/ε)^{V/(aV+1)}`,
`K = hullEntropyConstLp a V B · (2 C^{1/V})^{V/(aV+1)}`. -/
theorem convexHull_lpPackingNumber_le_of_envelope_of_maurey {p : ℝ≥0∞} (hp : 1 ≤ p)
    {B a : ℝ} (hB : 0 < B) (ha : 0 < a) (hM : HasMaureyNets p Q B a) {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ} (hF : MemLp F p Q)
    (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ} (hC : 1 ≤ C) (hV : 0 < V)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, C * ε ^ (-V) ≤ N →
      lpPackingNumber p Q (ENNReal.ofReal (ε * (eLpNorm F p Q).toReal)) 𝓕 ≤ N)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber p Q (ENNReal.ofReal (ε * (eLpNorm F p Q).toReal))
        (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ hullEntropyConstLp a V B * (2 * C ^ (1 / V)) ^ (V / (a * V + 1)) *
        (1 / ε) ^ (V / (a * V + 1)) := by
  classical
  set L := (eLpNorm F p Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLeq : eLpNorm F p Q = ENNReal.ofReal L := (ENNReal.ofReal_toReal hF.eLpNorm_ne_top).symm
  have hC0 : 0 < C := by linarith
  set c := C ^ (1 / V) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow hC (by positivity)
  set R := 2 * L * c with hR
  have hR0 : 0 ≤ R := by positivity
  -- the nets
  have hnet : ∀ j : ℕ, ∃ G : Finset (α → ℝ), (G : Set (α → ℝ)) ⊆ 𝓕 ∧ G.card ≤ 2 ^ j ∧
      ∀ f ∈ 𝓕, ∃ g ∈ G, eLpNorm (f - g) p Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ) / V)) := by
    intro j
    set εj := c * 2 ^ (-(j : ℝ) / V) with hεj
    have hεj0 : 0 < εj := by positivity
    have hRj : R * 2 ^ (-(j : ℝ) / V) = 2 * L * εj := by rw [hR, hεj]; ring
    rw [hRj]
    by_cases hlt : εj < 1
    · have hCε : C * εj ^ (-V) ≤ ((2 ^ j : ℕ) : ℝ) := by
        have : C * εj ^ (-V) = 2 ^ j := by
          rw [hεj, Real.mul_rpow (by positivity) (by positivity), hc,
            ← Real.rpow_mul hC0.le, ← Real.rpow_mul (by norm_num)]
          have e1 : 1 / V * -V = -1 := by field_simp
          have e2 : -(j : ℝ) / V * -V = j := by field_simp
          rw [e1, e2, Real.rpow_neg_one, Real.rpow_natCast]
          field_simp
        rw [this]; push_cast; rfl
      obtain ⟨S, hS𝓕, hScard, hSnet⟩ :=
        exists_finset_net_of_lpPackingNumber_le (hpack εj hεj0 hlt _ hCε)
      refine ⟨S, hS𝓕, hScard, fun f hf => ?_⟩
      obtain ⟨g, hg, hle⟩ := hSnet f hf
      refine ⟨g, hg, hle.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      nlinarith
    · rcases 𝓕.eq_empty_or_nonempty with h𝓕 | ⟨f₀, hf₀⟩
      · exact ⟨∅, by simp, by simp, fun f hf => by simp [h𝓕] at hf⟩
      refine ⟨{f₀}, by simpa using hf₀, by simp [Nat.one_le_two_pow], fun f hf => ⟨f₀, by simp, ?_⟩⟩
      have hb : ∀ g ∈ 𝓕, eLpNorm g p Q ≤ ENNReal.ofReal L := fun g hg => by
        rw [← hLeq]
        exact eLpNorm_mono_real (hm g hg).aestronglyMeasurable fun x => by
          rw [Real.norm_eq_abs]; exact henv g hg x
      calc eLpNorm (f - f₀) p Q = eLpNorm (f + -f₀) p Q := by rw [sub_eq_add_neg]
        _ ≤ eLpNorm f p Q + eLpNorm (-f₀) p Q := eLpNorm_add_le hp
        _ ≤ ENNReal.ofReal L + ENNReal.ofReal L := by
            rw [eLpNorm_neg]; exact add_le_add (hb f hf) (hb f₀ hf₀)
        _ = ENNReal.ofReal (2 * L) := by rw [← ENNReal.ofReal_add hL0 hL0]; ring_nf
        _ ≤ ENNReal.ofReal (2 * L * εj) := by
            refine ENNReal.ofReal_le_ofReal ?_
            push Not at hlt
            nlinarith
  -- apply the `ε` form at `ε / (2c)`
  have h2c : 0 < 2 * c := by positivity
  obtain ⟨M, hM', hlog⟩ := convexHull_lpPackingNumber_le_of_maurey hp hB ha hM hm hV hR0 hnet
    (ε := ε / (2 * c)) (by positivity) (by rw [div_le_one h2c]; linarith)
  refine ⟨M, ?_, hlog.trans (le_of_eq ?_)⟩
  · convert hM' using 3
    rw [hR]; field_simp
  · rw [show 1 / (ε / (2 * c)) = 2 * c * (1 / ε) by field_simp,
      Real.mul_rpow (by positivity) (by positivity)]
    ring

/-! ### Theorem 2.6.9 in `L_r(Q)` -/

/-- The entropy exponent of Theorem 2.6.9: `V/((1/r₀) V + 1)`, `1/r₀ = min(1 − 1/r, 1/2)`. -/
noncomputable def hullEntropyExp (r V : ℝ) : ℝ := V / (hullRateExp r * V + 1)

/-- For `1 < r ≤ 2` the exponent is the book's `rV/((r − 1)V + r)`. -/
theorem hullEntropyExp_of_le_two {r V : ℝ} (hr : 1 < r) (hr2 : r ≤ 2) (hV : 0 < V) :
    hullEntropyExp r V = r * V / ((r - 1) * V + r) := by
  have hr0 : 0 < r := by linarith
  have hmin : hullRateExp r = 1 - 1 / r := by
    unfold hullRateExp
    refine min_eq_left ?_
    have : 1 / 2 ≤ 1 / r := by rw [div_le_div_iff₀ two_pos hr0]; linarith
    linarith
  rw [hullEntropyExp, hmin]
  have h1 : 0 < (r - 1) * V + r := by nlinarith
  field_simp

/-- For `2 ≤ r` the exponent is the book's `2V/(V + 2)`. -/
theorem hullEntropyExp_of_two_le {r V : ℝ} (hr2 : 2 ≤ r) (hV : 0 < V) :
    hullEntropyExp r V = 2 * V / (V + 2) := by
  have hr0 : 0 < r := by linarith
  have hmin : hullRateExp r = 1 / 2 := by
    unfold hullRateExp
    refine min_eq_right ?_
    have : 1 / r ≤ 1 / 2 := by rw [div_le_div_iff₀ hr0 two_pos]; linarith
    linarith
  rw [hullEntropyExp, hmin]
  field_simp

/-- The entropy constant of Theorem 2.6.9 in `L_r(Q)` (library's). -/
noncomputable def hullEntropyConstRpow (r V C : ℝ) : ℝ :=
  hullEntropyConstLp (hullRateExp r) V (maureyConst r ^ (1 / r)) *
    (2 * C ^ (1 / V)) ^ hullEntropyExp r V

/-- **Theorem 2.6.9, every `1 < r < ∞` (p. 207).** Let `𝓕` be a class of a.e.-measurable
functions with envelope `F ∈ L_r(Q)` (`|f| ≤ F`), and suppose that for `0 < ε < 1` the packing
number `D(ε‖F‖_{Q,r}, 𝓕, L_r(Q))` is at most every natural number `≥ C ε^{−V}`, `C ≥ 1`, `V > 0`.
Then for `0 < ε ≤ 1`,
`log D(ε‖F‖_{Q,r}, conv 𝓕, L_r(Q)) ≤ K (1/ε)^{hullEntropyExp r V}`, with
`K = hullEntropyConstRpow r V C` depending on `r`, `C` and `V` only. The exponent is the book's:
`rV/((r−1)V + r)` for `1 < r ≤ 2` (`hullEntropyExp_of_le_two`) and `2V/(V+2)` for `r ≥ 2`
(`hullEntropyExp_of_two_le`).

Deviations from the book: packing numbers in hypothesis and conclusion (the book's covering
hypothesis with constant `C` gives the packing hypothesis with constant `2^V C`, and the packing
conclusion is the stronger one); `Q` is any measure; the book's "measurable square integrable
envelope with `QF^r < ∞`" is replaced by `F ∈ L_r(Q)` (square integrability is not used). The
proof is the library's chaining (see the module docstring), with Lemma 2.6.11 from the library's
moment bound instead of Marcinkiewicz' inequality. -/
theorem convexHull_lpPackingNumber_le_rpow_of_envelope {r : ℝ} (hr : 1 < r)
    {𝓕 : Set (α → ℝ)} (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ}
    (hF : MemLp F (ENNReal.ofReal r) Q) (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ}
    (hC : 1 ≤ C) (hV : 0 < V)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, C * ε ^ (-V) ≤ N →
      lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) 𝓕 ≤ N)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ hullEntropyConstRpow r V C * (1 / ε) ^ hullEntropyExp r V := by
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le
  have hB : 0 < maureyConst r ^ (1 / r) := by
    have := one_le_maureyConst hr.le; positivity
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le_of_envelope_of_maurey hp hB
    (hullRateExp_pos hr) (hasMaureyNets_rpow hr.le) hm hF henv hC hV hpack hε hε1
  exact ⟨M, hM, hlog.trans (le_of_eq (by rw [hullEntropyConstRpow, hullEntropyExp]))⟩

/-- **Theorem 2.6.9, every `1 < r < ∞`, for the symmetric convex hull** (p. 209, the paragraph
after the proof of Theorem 2.6.9). Under the hypotheses of
`convexHull_lpPackingNumber_le_rpow_of_envelope`, for `0 < ε ≤ 1`,
`log D(ε‖F‖_{Q,r}, sconv 𝓕, L_r(Q)) ≤ K (1/ε)^{hullEntropyExp r V}` with
`K = hullEntropyConstRpow r V (5C)`. As in the book, the theorem is applied to `𝓕 ∪ −𝓕 ∪ {0}`,
whose packing numbers are at most `2D + 1 ≤ 5 C ε^{−V}`, with envelope `|F|`. -/
theorem sconv_lpPackingNumber_le_rpow_of_envelope {r : ℝ} (hr : 1 < r)
    {𝓕 : Set (α → ℝ)} (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ}
    (hF : MemLp F (ENNReal.ofReal r) Q) (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ}
    (hC : 1 ≤ C) (hV : 0 < V)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, C * ε ^ (-V) ≤ N →
      lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) 𝓕 ≤ N)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) (sconv 𝓕) ≤ M ∧
      log M ≤ hullEntropyConstRpow r V (5 * C) * (1 / ε) ^ hullEntropyExp r V := by
  classical
  set p := ENNReal.ofReal r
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
  have hpack' : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, 5 * C * ε ^ (-V) ≤ N →
      lpPackingNumber p Q (ENNReal.ofReal (ε * (eLpNorm (fun x => ‖F x‖) p Q).toReal))
        (𝓕 ∪ -𝓕 ∪ {0}) ≤ N := by
    intro ε' hε' hε'1 N hN
    rw [hnorm]
    have hx1 : 1 ≤ C * ε' ^ (-V) := by
      have : 1 ≤ ε' ^ (-V) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε' hε'1.le (by linarith)
      nlinarith
    have hA := hpack ε' hε' hε'1 ⌈C * ε' ^ (-V)⌉₊ (Nat.le_ceil _)
    have hU := lpPackingNumber_union_le (lpPackingNumber_union_le hA (lpPackingNumber_neg_le hA))
      (lpPackingNumber_le_one_of_subsingleton (A := ({0} : Set (α → ℝ)))
        Set.subsingleton_singleton)
    refine hU.trans ?_
    have hc : (⌈C * ε' ^ (-V)⌉₊ : ℝ) < C * ε' ^ (-V) + 1 := Nat.ceil_lt_add_one (by linarith)
    have : ((⌈C * ε' ^ (-V)⌉₊ + ⌈C * ε' ^ (-V)⌉₊ + 1 : ℕ) : ℝ) ≤ N := by
      push_cast; linarith
    exact Nat.cast_le.2 (by exact_mod_cast this)
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le_rpow_of_envelope hr hm' hFn henv'
    (by linarith : 1 ≤ 5 * C) hV hpack' hε hε1
  rw [hnorm] at hM
  exact ⟨M, (lpPackingNumber_mono (sconv_subset_convexHull 𝓕)).trans hM, hlog⟩

/-- **Non-vacuity of Theorem 2.6.9 for `r ≠ 2`.** For every probability measure `Q` and every
`1 < r < ∞`, the two constant functions `0` and `1` (envelope `1`, `C = 2`, any `V > 0`) satisfy
the hypotheses of `convexHull_lpPackingNumber_le_rpow_of_envelope`, whose conclusion then bounds
the packing numbers of the infinite class `conv {0, 1}` of constants in `[0, 1]`. -/
example {r : ℝ} (hr : 1 < r) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm (fun _ : α => (1 : ℝ)) (ENNReal.ofReal r) Q).toReal))
        (convexHull ℝ ({0, fun _ => 1} : Set (α → ℝ))) ≤ M ∧
      log M ≤ hullEntropyConstRpow r 1 2 * (1 / ε) ^ hullEntropyExp r 1 := by
  classical
  refine convexHull_lpPackingNumber_le_rpow_of_envelope hr (V := 1) (C := 2)
    (fun f hf => by
      rcases hf with rfl | rfl
      · exact aemeasurable_const
      · exact aemeasurable_const)
    (memLp_const 1) (fun f hf x => by rcases hf with rfl | rfl <;> simp) (by norm_num)
    one_pos (fun ε' hε' hε'1 N hN => ?_) hε hε1
  have h2 : (2 : ℝ) ≤ N := by
    have : 1 ≤ ε' ^ (-(1 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε' hε'1.le (by norm_num)
    linarith
  have hfin : ({0, fun _ => 1} : Set (α → ℝ)).Finite := Set.toFinite _
  refine (iSup_le fun S => iSup_le fun hS => iSup_le fun _ => ?_ :
    lpPackingNumber (ENNReal.ofReal r) Q _ ({0, fun _ => 1} : Set (α → ℝ)) ≤ 2).trans ?_
  · calc S.encard ≤ ({0, fun _ => 1} : Set (α → ℝ)).encard := Set.encard_le_encard hS
      _ ≤ 2 := by
          refine (Set.encard_insert_le _ _).trans ?_
          rw [Set.encard_singleton]; norm_num
  · exact_mod_cast (show (2 : ℕ) ≤ N by exact_mod_cast h2)

end EmpiricalProcess
