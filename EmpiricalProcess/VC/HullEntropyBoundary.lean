/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.HullPolyEntropy

/-!
# Convex hulls of classes with polynomial entropy: `V ≤ 2` (Theorem 2.6.13)

van der Vaart and Wellner (2023), Theorem 2.6.13 (pp. 210–211): if
`log N(ε‖F‖_{Q,2}, 𝓕, L₂(Q)) ≤ C (1/ε)^V` for `0 < ε < 1`, then
`log N(ε‖F‖_{Q,2}, sconv 𝓕, L₂(Q))` is at most `K (1/ε)² (log 1/ε)^{1−2/V}` for `0 < V < 2` and
`K (1/ε)² (log 1/ε)²` for `V = 2`. The book gives no proof; it cites Carl, Kyrezi and Pajor
(1999) for `V ≠ 2` and Gao (2001) for `V = 2`. The case `V > 2` is
`sconv_lpPackingNumber_le_of_polyEntropy_large` (`VC/HullPolyEntropy.lean`).

## Main results

* `exists_add_sum_sub_lintegral_sq_le`: Maurey's greedy step started from an arbitrary residual.
* `exists_strat_lintegral_sq_le`, `exists_net_sum_convexHull_sq`: **stratified Maurey lemma** in
  `L₂(Q)`. For finite sets `G_j`, `j < J`, of `L₂(Q)`-diameter at most `D_j` and draws `k_j ≥ 1`,
  every sum `∑_j b_j` with `b_j ∈ conv G_j` is within `(∑_j D_j²/k_j)^{1/2}` of one of at most
  `∏_j multichoose #G_j k_j` points. The squared errors of the levels add (they are orthogonal on
  average), whereas the triangle inequality would add the errors themselves.
* `exists_net_convexHull_chain_sq`: the chain of the proof of Theorem 2.6.9 (p. 208) with the
  stratified Maurey lemma in place of a level-by-level application of Lemma 2.6.11.
* `convexHull_lpPackingNumber_le_of_entropy_two`, `sconv_lpPackingNumber_le_of_polyEntropy_two`:
  **Theorem 2.6.13 for `V = 2`** (and every `0 ≤ V ≤ 2`), `K (1/ε)² (log 1/ε)²` for
  `0 < ε ≤ 1/2`, with an explicit `K`.
* `convexHull_lpPackingNumber_le_of_entropy_small_sharp`,
  `sconv_lpPackingNumber_le_of_polyEntropy_small_sharp`: **Theorem 2.6.13 for `0 < V < 2`** with
  the book's exponent, `K (1/ε)² (log 1/ε)^{1−2/V}` for `0 < ε < 1`.

## Proof

With nets `F_j` at radius `R 2^{−j}` and increments of norm at most `R 2^{−j}`, take `T` with
`2^T ≈ 1/ε`.

* `V = 2`: `k_0 = 4^T` draws at the coarsest level and `k_j = T 4^{T−j}` draws at level `j`. The
  squared error is `∑_j 4^{−j}/k_j ≲ 4^{−T}`, and the logarithm of the count is
  `∑_j k_j log #F_{j+1} ≲ ∑_{j<T} T 4^{T−j} 4^j = T² 4^T ≍ ε^{−2} (log 1/ε)²`. Bounding each
  level separately by the triangle inequality, as in
  `convexHull_lpPackingNumber_le_of_entropy_nets`, gives only `ε^{−2} (log 1/ε)³` here.
* `V < 2`: the chain starts at a coarse level `j₀` with `2^{j₀V} ≍ log 1/ε`, whose net of
  `n ≤ e^{C 2^{j₀V}}` points is covered with `4^T` draws at the cost `n log (4^T + 1)`
  (`multichoose n k ≤ (k + 1)^n`); level `j ≥ j₀` gets `≍ 4^{T−j} 2^{β(j−j₀)}` draws,
  `β = 1 − V/2`, and the total is `≲ 4^T 2^{−(2−V) j₀} ≍ ε^{−2} (log 1/ε)^{1−2/V}`
  (`exists_hull_base_level`).

## Deviations from the book

* The book's display gives no range for `ε`; read with the hypothesis' range `0 < ε < 1`, the
  `V = 2` bound fails near `ε = 1` (the intended reading is for small `ε`): `K (1/ε)² (log 1/ε)²`
  tends to `0` as `ε ↑ 1`, whereas
  `N(ε‖F‖_{Q,2}, sconv 𝓕, L₂(Q)) ≥ 2` for `ε < 1` as soon as `𝓕` contains an `f` with
  `‖f‖_{Q,2} = ‖F‖_{Q,2} > 0` (for example `𝓕 = {F}`, `F ≡ 1`, `Q` a probability measure: `f` and
  `−f` lie in `sconv 𝓕` at distance `2‖F‖_{Q,2}`). So that bound cannot hold near `ε = 1` for any
  `K`; it is proved here for `0 < ε ≤ 1/2`. For `V < 2` the book's range `0 < ε < 1` is kept.
* Packing numbers in hypothesis and conclusion, `Q` any measure, members a.e.-measurable,
  `F ∈ L₂(Q)` only. The `V = 2` bound is proved under the weaker hypothesis with any
  `0 ≤ V ≤ 2`. The constant for `V = 2` is explicit; for `V < 2` it is `hullSmallSharpConst`,
  obtained from an existence statement. Neither is sharp.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Pointwise

variable {α : Type*} [MeasurableSpace α] {Q : Measure α}

/-! ### Maurey's lemma with a residual and its stratified form -/

/-- **Maurey's greedy step from a residual (library's; cf. the proof of Lemma 2.6.11, p. 210).**
Let `g = ∑ᵢ wᵢ fᵢ` be a convex combination of finitely many a.e.-measurable functions and
`D = ∑ᵢ wᵢ ∫ (fᵢ − g)² dQ`. For every a.e.-measurable `b₀` and every `k` there are indices
`σ 1, …, σ k` with `∫ (b₀ + ∑ⱼ f_{σ j} − k g)² dQ ≤ ∫ b₀² dQ + k D`. For `b₀ = 0` this is
`exists_sum_sub_lintegral_sq_le`. Any measure `Q`; no integrability is needed. -/
theorem exists_add_sum_sub_lintegral_sq_le {ι : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, AEMeasurable (f i) Q) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {b₀ : α → ℝ} (hb₀ : AEMeasurable b₀ Q) (k : ℕ) :
    ∃ σ : Fin k → ι,
      ∫⁻ x, ENNReal.ofReal ((b₀ x + (∑ j, f (σ j) x - k * ∑ i, w i * f i x)) ^ 2) ∂Q ≤
        ∫⁻ x, ENNReal.ofReal (b₀ x ^ 2) ∂Q + k * ∑ i, ENNReal.ofReal (w i) *
          ∫⁻ x, ENNReal.ofReal ((f i x - ∑ l, w l * f l x) ^ 2) ∂Q := by
  set g : α → ℝ := fun x => ∑ i, w i * f i x with hg
  set D := ∑ i, ENNReal.ofReal (w i) * ∫⁻ x, ENNReal.ofReal ((f i x - g x) ^ 2) ∂Q with hD
  have hgm : AEMeasurable g Q :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hf i).const_mul _
  induction k with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨σ, hσ⟩ := ih
    set b : α → ℝ := fun x => b₀ x + (∑ j, f (σ j) x - k * g x) with hb
    have hbm : AEMeasurable b Q :=
      hb₀.add ((Finset.aemeasurable_fun_sum _ fun j _ => hf (σ j)).sub (hgm.const_mul _))
    have hkey : ∑ i, ENNReal.ofReal (w i) *
        ∫⁻ x, ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q =
        ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂Q + D := by
      have hm : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (w i) *
          ENNReal.ofReal ((b x + (f i x - g x)) ^ 2)) Q := fun i =>
        (((hbm.add ((hf i).sub hgm)).pow_const 2).ennreal_ofReal).const_mul _
      have hm' : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (w i) *
          ENNReal.ofReal ((f i x - g x) ^ 2)) Q := fun i =>
        ((((hf i).sub hgm).pow_const 2).ennreal_ofReal).const_mul _
      calc _ = ∑ i, ∫⁻ x, ENNReal.ofReal (w i) *
              ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ∫⁻ x, ∑ i, ENNReal.ofReal (w i) *
              ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q :=
            (lintegral_finsetSum' _ fun i _ => hm i).symm
        _ = ∫⁻ x, (ENNReal.ofReal (b x ^ 2) + ∑ i, ENNReal.ofReal (w i) *
              ENNReal.ofReal ((f i x - g x) ^ 2)) ∂Q := by
            refine lintegral_congr fun x => ?_
            simp_rw [← ENNReal.ofReal_mul (hw0 _)]
            rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hw0 i; positivity,
              ← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hw0 i; positivity,
              ← ENNReal.ofReal_add (sq_nonneg _)
                (Finset.sum_nonneg fun i _ => by have := hw0 i; positivity)]
            congr 1
            refine sum_mul_add_sq_eq _ w (fun i => f i x - g x) (b x) hw1 ?_
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hg,
              sub_self]
        _ = ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂Q + D := by
            rw [lintegral_add_left' (hbm.pow_const 2).ennreal_ofReal,
              lintegral_finsetSum' _ fun i _ => hm' i]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    set T := ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂Q + D
    have hpos : (Finset.univ.filter fun i => 0 < w i).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i hi =>
        le_antisymm (not_lt.1 (hne hi)) (hw0 i)
      linarith
    have hfilt : ∀ c : ι → ℝ≥0∞, ∑ i ∈ Finset.univ.filter (fun i => 0 < w i),
        ENNReal.ofReal (w i) * c i = ∑ i, ENNReal.ofReal (w i) * c i := fun c =>
      Finset.sum_filter_of_ne fun i _ hne =>
        ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (left_ne_zero_of_mul hne))
    obtain ⟨i, hi, hle⟩ := ENNReal.exists_le_of_sum_le hpos
      (f := fun i => ENNReal.ofReal (w i) * ∫⁻ x, ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q)
      (g := fun i => ENNReal.ofReal (w i) * T) (by
        rw [hfilt, hfilt (fun _ => T), hkey, ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw0 i, hw1, ENNReal.ofReal_one, one_mul])
    have hwi : 0 < w i := (Finset.mem_filter.1 hi).2
    have hle' : ∫⁻ x, ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q ≤ T :=
      (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hwi).ne' ENNReal.ofReal_ne_top).1 hle
    refine ⟨Fin.cons i σ, ?_⟩
    have hfun' : ∀ x, b₀ x + (∑ j, f ((Fin.cons i σ : Fin (k + 1) → ι) j) x -
        ((k + 1 : ℕ) : ℝ) * ∑ l, w l * f l x) = b x + (f i x - g x) := fun x => by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hb, hg]
      push_cast
      ring
    simp_rw [hfun']
    calc _ ≤ T := hle'
      _ ≤ ∫⁻ x, ENNReal.ofReal (b₀ x ^ 2) ∂Q + k * D + D := add_le_add_left hσ _
      _ = _ := by push_cast; ring

/-- **Stratified Maurey lemma in `L₂(Q)`, integral form (library's).** For levels `j < J`, let
`ḡ_j = ∑_{g ∈ G_j} w_j(g) g` be a convex combination of the finite set `G_j` of a.e.-measurable
functions, with weighted variance `D_j = ∑_{g ∈ G_j} w_j(g) ∫ (g − ḡ_j)² dQ`, and let `k_j ≥ 1`.
Then there are `σ_j(l) ∈ G_j`, `l < k_j`, with
`∫ (∑_{j<J} (k_j⁻¹ ∑_l σ_j(l) − ḡ_j))² dQ ≤ ∑_{j<J} D_j / k_j`.
The levels are drawn one after the other by `exists_add_sum_sub_lintegral_sq_le`. -/
theorem exists_strat_lintegral_sq_le (G : ℕ → Finset (α → ℝ))
    (hG : ∀ j, ∀ g ∈ G j, AEMeasurable g Q) (w : ℕ → (α → ℝ) → ℝ) (k : ℕ → ℕ) (J : ℕ)
    (hw0 : ∀ j < J, ∀ g ∈ G j, 0 ≤ w j g) (hw1 : ∀ j < J, ∑ g ∈ G j, w j g = 1)
    (hk : ∀ j < J, 1 ≤ k j) :
    ∃ σ : (j : ℕ) → Fin (k j) → α → ℝ, (∀ j < J, ∀ l, σ j l ∈ G j) ∧
      ∫⁻ x, ENNReal.ofReal ((∑ j ∈ Finset.range J,
          ((k j : ℝ)⁻¹ * ∑ l, σ j l x - ∑ g ∈ G j, w j g * g x)) ^ 2) ∂Q ≤
        ∑ j ∈ Finset.range J, ENNReal.ofReal ((k j : ℝ)⁻¹) * ∑ g ∈ G j, ENNReal.ofReal (w j g) *
          ∫⁻ x, ENNReal.ofReal ((g x - ∑ g' ∈ G j, w j g' * g' x) ^ 2) ∂Q := by
  classical
  induction J with
  | zero => exact ⟨fun _ _ => 0, fun j hj => absurd hj (Nat.not_lt_zero j), by simp⟩
  | succ J ih =>
    obtain ⟨σ, hσG, hσ⟩ := ih (fun j hj => hw0 j (by omega)) (fun j hj => hw1 j (by omega))
      (fun j hj => hk j (by omega))
    set b₀ : α → ℝ := fun x => ∑ j ∈ Finset.range J,
      ((k j : ℝ)⁻¹ * ∑ l, σ j l x - ∑ g ∈ G j, w j g * g x) with hb₀
    have hb₀m : AEMeasurable b₀ Q := by
      refine Finset.aemeasurable_fun_sum _ fun j hj => ?_
      have hj' : j < J := Finset.mem_range.1 hj
      exact ((Finset.aemeasurable_fun_sum _ fun l _ => hG j _ (hσG j hj' l)).const_mul _).sub
        (Finset.aemeasurable_fun_sum _ fun g hg => (hG j g hg).const_mul _)
    set c : ℝ := (k J : ℝ)⁻¹ with hc
    have hkJ : (1 : ℝ) ≤ k J := by exact_mod_cast hk J (by omega)
    have hkc : (k J : ℝ) * c = 1 := by rw [hc]; field_simp
    have hc0 : 0 ≤ c := by positivity
    let f : G J → α → ℝ := fun i x => c * (i : α → ℝ) x
    have hfm : ∀ i, AEMeasurable (f i) Q := fun i => (hG J i i.2).const_mul _
    have hw0' : ∀ i : G J, 0 ≤ w J i := fun i => hw0 J (by omega) i i.2
    have hw1' : ∑ i : G J, w J i = 1 := by
      rw [Finset.sum_coe_sort (G J) (w J)]; exact hw1 J (by omega)
    obtain ⟨τ, hτ⟩ := exists_add_sum_sub_lintegral_sq_le f hfm (fun i => w J i) hw0' hw1'
      hb₀m (k J)
    refine ⟨Function.update σ J (fun l => (τ l : α → ℝ)), fun j hj l => ?_, ?_⟩
    · rcases eq_or_ne j J with rfl | hne
      · rw [Function.update_self]; exact (τ l).2
      · rw [Function.update_of_ne hne]; exact hσG j (by omega) l
    have hsum : ∀ x, ∑ j ∈ Finset.range (J + 1), ((k j : ℝ)⁻¹ *
        ∑ l, Function.update σ J (fun l => (τ l : α → ℝ)) j l x - ∑ g ∈ G j, w j g * g x) =
        b₀ x + (∑ l, f (τ l) x - k J * ∑ i : G J, w J i * f i x) := by
      intro x
      rw [Finset.sum_range_succ, Function.update_self]
      have h1 : ∑ j ∈ Finset.range J, ((k j : ℝ)⁻¹ *
          ∑ l, Function.update σ J (fun l => (τ l : α → ℝ)) j l x -
            ∑ g ∈ G j, w j g * g x) = b₀ x := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]
      rw [h1]
      congr 1
      have h2 : ∑ i : G J, w J i * f i x = c * ∑ g ∈ G J, w J g * g x := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort (G J) (fun g => c * (w J g * g x))]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [f]; ring
      rw [h2, ← mul_assoc, hkc, one_mul, Finset.mul_sum]
    simp_rw [hsum]
    refine hτ.trans ?_
    rw [Finset.sum_range_succ]
    refine add_le_add hσ (le_of_eq ?_)
    -- the variance at level `J`
    have hpt : ∀ i : G J, ∀ x, ENNReal.ofReal ((f i x - ∑ l : G J, w J l * f l x) ^ 2) =
        ENNReal.ofReal (c ^ 2) *
          ENNReal.ofReal (((i : α → ℝ) x - ∑ g' ∈ G J, w J g' * g' x) ^ 2) := by
      intro i x
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      rw [← Finset.sum_coe_sort (G J) (fun g => w J g * g x)]
      simp only [f, ← mul_pow]
      congr 1
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp_rw [hpt]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← Finset.sum_coe_sort (G J) (fun g => ENNReal.ofReal (w J g) *
      ∫⁻ x, ENNReal.ofReal ((g x - ∑ g' ∈ G J, w J g' * g' x) ^ 2) ∂Q)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hkk : (k J : ℝ≥0∞) * ENNReal.ofReal (c ^ 2) = ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [sq, ← mul_assoc, hkc, one_mul]
    calc (k J : ℝ≥0∞) * (ENNReal.ofReal (w J i) * (ENNReal.ofReal (c ^ 2) *
          ∫⁻ x, ENNReal.ofReal (((i : α → ℝ) x - ∑ g' ∈ G J, w J g' * g' x) ^ 2) ∂Q))
        = ((k J : ℝ≥0∞) * ENNReal.ofReal (c ^ 2)) * (ENNReal.ofReal (w J i) *
          ∫⁻ x, ENNReal.ofReal (((i : α → ℝ) x - ∑ g' ∈ G J, w J g' * g' x) ^ 2) ∂Q) := by
          ring
      _ = _ := by rw [hkk]

/-- A convex combination of a set of `L_p(Q)`-diameter at most `D`, `p ≥ 1`, is within `D` of
each member of the set. -/
theorem eLpNorm_sub_sum_smul_le {p : ℝ≥0∞} (hp : 1 ≤ p) {G : Finset (α → ℝ)} {D : ℝ≥0∞}
    (hD : ∀ f ∈ G, ∀ g ∈ G, eLpNorm (f - g) p Q ≤ D) {w : (α → ℝ) → ℝ}
    (hw0 : ∀ g ∈ G, 0 ≤ w g) (hw1 : ∑ g ∈ G, w g = 1) {f : α → ℝ} (hf : f ∈ G) :
    eLpNorm (f - ∑ g ∈ G, w g • g) p Q ≤ D := by
  have hrepr : f - ∑ g ∈ G, w g • g = ∑ g ∈ G, w g • (f - g) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
  rw [hrepr]
  calc eLpNorm (∑ g ∈ G, w g • (f - g)) p Q ≤ ∑ g ∈ G, eLpNorm (w g • (f - g)) p Q :=
        eLpNorm_sum_le hp
    _ ≤ ∑ g ∈ G, ENNReal.ofReal (w g) * D := by
        refine Finset.sum_le_sum fun g hg => ?_
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (hw0 g hg)]
        exact mul_le_mul_right (hD f hf g hg) _
    _ = D := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one,
          one_mul]

/-- **Stratified Maurey lemma in `L₂(Q)`, net form (library's).** Let `G_j`, `j < J`, be finite
sets of a.e.-measurable functions of `L₂(Q)`-diameter at most `D_j`, and `k_j ≥ 1`. There is a
set `N` of at most `∏_{j<J} multichoose #G_j k_j` functions such that for all `b_j ∈ conv G_j`,
`j < J`, some `c ∈ N` has `‖∑_{j<J} b_j − c‖²_{Q,2} ≤ ∑_{j<J} D_j² / k_j`. Applying Lemma 2.6.11
(`r = 2`) to each level and the triangle inequality would give `(∑_j D_j / k_j^{1/2})²` instead.
Any measure `Q`. -/
theorem exists_net_sum_convexHull_sq (G : ℕ → Finset (α → ℝ))
    (hG : ∀ j, ∀ g ∈ G j, AEMeasurable g Q) (D : ℕ → ℝ≥0∞)
    (hD : ∀ j, ∀ f ∈ G j, ∀ g ∈ G j, eLpNorm (f - g) 2 Q ≤ D j) (k : ℕ → ℕ)
    (hk : ∀ j, 1 ≤ k j) (J : ℕ) :
    ∃ N : Finset (α → ℝ), N.card ≤ ∏ j ∈ Finset.range J, Nat.multichoose (G j).card (k j) ∧
      ∀ b : ℕ → α → ℝ, (∀ j < J, b j ∈ convexHull ℝ (G j : Set (α → ℝ))) →
        ∃ c ∈ N, eLpNorm (∑ j ∈ Finset.range J, b j - c) 2 Q ^ 2 ≤
          ∑ j ∈ Finset.range J, ENNReal.ofReal ((k j : ℝ)⁻¹) * D j ^ 2 := by
  classical
  let avg : ((j : Fin J) → Sym (G j) (k j)) → α → ℝ := fun m =>
    ∑ j : Fin J, ((k j : ℝ)⁻¹) • ((m j).1.map Subtype.val).sum
  refine ⟨Finset.univ.image avg, ?_, fun b hb => ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_pi]
    simp_rw [Sym.card_sym_eq_multichoose, Fintype.card_coe]
    exact Fin.prod_univ_eq_prod_range (fun j => Nat.multichoose (G j).card (k j)) J
  have hb' : ∀ j, j < J → ∃ w : (α → ℝ) → ℝ, (∀ g ∈ G j, 0 ≤ w g) ∧ ∑ g ∈ G j, w g = 1 ∧
      ∑ g ∈ G j, w g • g = b j := fun j hj => Finset.mem_convexHull'.1 (hb j hj)
  choose! w hw0 hw1 hwb using hb'
  obtain ⟨σ, hσG, hσ⟩ := exists_strat_lintegral_sq_le G hG w k J hw0 hw1 fun j _ => hk j
  let m : (j : Fin J) → Sym (G j) (k j) := fun j =>
    ⟨Finset.univ.val.map fun l => (⟨σ j l, hσG j j.2 l⟩ : G j), by simp⟩
  refine ⟨avg m, Finset.mem_image_of_mem _ (Finset.mem_univ m), ?_⟩
  have havg : avg m = ∑ j ∈ Finset.range J, ((k j : ℝ)⁻¹) • ∑ l, σ j l := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((k j : ℝ)⁻¹) • ∑ l, σ j l) J]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [m, Multiset.map_map]
    rfl
  have hbsum : ∑ j ∈ Finset.range J, b j = ∑ j ∈ Finset.range J, ∑ g ∈ G j, w j g • g :=
    Finset.sum_congr rfl fun j hj => (hwb j (Finset.mem_range.1 hj)).symm
  have hσm : ∀ j < J, ∀ l, AEMeasurable (σ j l) Q := fun j hj l => hG j _ (hσG j hj l)
  have hmeas : AEMeasurable (∑ j ∈ Finset.range J, b j - avg m) Q := by
    rw [havg, hbsum]
    refine (Finset.aemeasurable_sum _ fun j hj => Finset.aemeasurable_sum _ fun g hg =>
      (hG j g hg).const_smul _).sub (Finset.aemeasurable_sum _ fun j hj =>
        (Finset.aemeasurable_sum _ fun l _ => hσm j (Finset.mem_range.1 hj) l).const_smul _)
  rw [eLpNorm_two_sq_eq_lintegral hmeas.aestronglyMeasurable]
  have hpt : ∀ x, ENNReal.ofReal (((∑ j ∈ Finset.range J, b j - avg m) x) ^ 2) =
      ENNReal.ofReal ((∑ j ∈ Finset.range J,
        ((k j : ℝ)⁻¹ * ∑ l, σ j l x - ∑ g ∈ G j, w j g * g x)) ^ 2) := by
    intro x
    congr 1
    rw [havg, hbsum]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← neg_sq, neg_sub, ← Finset.sum_sub_distrib]
  simp_rw [hpt]
  refine hσ.trans (Finset.sum_le_sum fun j hj => ?_)
  have hj : j < J := Finset.mem_range.1 hj
  refine mul_le_mul_right ?_ _
  have hgbar : ∀ x, ∑ g' ∈ G j, w j g' * g' x = (∑ g' ∈ G j, w j g' • g') x := fun x => by
    simp [Finset.sum_apply]
  have hvar : ∀ g ∈ G j, ∫⁻ x, ENNReal.ofReal ((g x - ∑ g' ∈ G j, w j g' * g' x) ^ 2) ∂Q ≤
      D j ^ 2 := by
    intro g hg
    have hm : AEStronglyMeasurable (g - ∑ g' ∈ G j, w j g' • g') Q :=
      ((hG j g hg).sub (Finset.aemeasurable_sum _ fun g' hg' =>
        (hG j g' hg').const_smul _)).aestronglyMeasurable
    have h := eLpNorm_two_sq_eq_lintegral hm
    simp only [Pi.sub_apply, ← hgbar] at h
    rw [← h]
    exact pow_le_pow_left₀ zero_le
      (eLpNorm_sub_sum_smul_le (by norm_num) (hD j) (hw0 j hj) (hw1 j hj) hg) 2
  calc ∑ g ∈ G j, ENNReal.ofReal (w j g) *
        ∫⁻ x, ENNReal.ofReal ((g x - ∑ g' ∈ G j, w j g' * g' x) ^ 2) ∂Q
      ≤ ∑ g ∈ G j, ENNReal.ofReal (w j g) * D j ^ 2 :=
        Finset.sum_le_sum fun g hg => mul_le_mul_right (hvar g hg) _
    _ = D j ^ 2 := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (hw0 j hj), hw1 j hj,
          ENNReal.ofReal_one, one_mul]

/-! ### The chain with the stratified Maurey lemma -/

omit [MeasurableSpace α] in
/-- **The chain decomposition (p. 208, iterated).** If `pr j` maps `F (j+1)` into `F j`, every
`h ∈ conv F J` is `∑_{j ≤ J} b_j` with `b_0 ∈ conv F 0` and
`b_{j+1} ∈ conv {f − pr j f : f ∈ F (j+1)}`. -/
theorem exists_chain_decomposition [DecidableEq (α → ℝ)] (F : ℕ → Finset (α → ℝ))
    (pr : ℕ → (α → ℝ) → α → ℝ) (hpr : ∀ j, ∀ f ∈ F (j + 1), pr j f ∈ F j) (J : ℕ) {h : α → ℝ}
    (hh : h ∈ convexHull ℝ (F J : Set (α → ℝ))) :
    ∃ b : ℕ → α → ℝ, b 0 ∈ convexHull ℝ (F 0 : Set (α → ℝ)) ∧
      (∀ j < J, b (j + 1) ∈ convexHull ℝ
        (((F (j + 1)).image fun f => f - pr j f : Finset (α → ℝ)) : Set (α → ℝ))) ∧
      h = ∑ j ∈ Finset.range (J + 1), b j := by
  induction J generalizing h with
  | zero => exact ⟨fun _ => h, hh, fun j hj => absurd hj (Nat.not_lt_zero j), by simp⟩
  | succ J ih =>
    obtain ⟨a, ha, c, hc, rfl⟩ := exists_add_of_mem_convexHull (pr J) (hpr J) hh
    obtain ⟨b, hb0, hb, rfl⟩ := ih ha
    refine ⟨Function.update b (J + 1) c, ?_, fun j hj => ?_, ?_⟩
    · rw [Function.update_of_ne (Nat.succ_ne_zero J).symm]; exact hb0
    · rcases eq_or_ne j J with rfl | hne
      · rw [Function.update_self]; exact hc
      · rw [Function.update_of_ne (by omega)]; exact hb j (by omega)
    · rw [Finset.sum_range_succ _ (J + 1), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (by have := Finset.mem_range.1 hj; omega)]

/-- **The chain with the stratified Maurey lemma (library's form of the proof of Theorem 2.6.9,
p. 208, in `L₂(Q)`).** Let `F j` be finite sets of a.e.-measurable functions, `F 0` of
`L₂(Q)`-diameter at most `D₀`, with every member of `F (j+1)` within `ρ_j` of `F j`. For draws
`k_j ≥ 1`, `conv (F J)` has a net `N` of at most `∏_{j ≤ J} multichoose #F_j k_j` points with
`‖h − c‖²_{Q,2} ≤ D₀² / k_0 + ∑_{j<J} (2ρ_j)² / k_{j+1}` for each `h ∈ conv (F J)` and some
`c ∈ N`. -/
theorem exists_net_convexHull_chain_sq (F : ℕ → Finset (α → ℝ))
    (hm : ∀ j, ∀ f ∈ F j, AEMeasurable f Q) {D₀ : ℝ≥0∞}
    (hD₀ : ∀ f ∈ F 0, ∀ g ∈ F 0, eLpNorm (f - g) 2 Q ≤ D₀) (ρ : ℕ → ℝ≥0∞)
    (hnet : ∀ j, ∀ f ∈ F (j + 1), ∃ g ∈ F j, eLpNorm (f - g) 2 Q ≤ ρ j) (k : ℕ → ℕ)
    (hk : ∀ j, 1 ≤ k j) (J : ℕ) :
    ∃ N : Finset (α → ℝ),
      N.card ≤ ∏ j ∈ Finset.range (J + 1), Nat.multichoose (F j).card (k j) ∧
      ∀ h ∈ convexHull ℝ (F J : Set (α → ℝ)), ∃ c ∈ N, eLpNorm (h - c) 2 Q ^ 2 ≤
        ENNReal.ofReal ((k 0 : ℝ)⁻¹) * D₀ ^ 2 +
          ∑ j ∈ Finset.range J, ENNReal.ofReal ((k (j + 1) : ℝ)⁻¹) * (2 * ρ j) ^ 2 := by
  classical
  choose! pr hprF hpr using hnet
  let H : ℕ → Finset (α → ℝ) := fun j =>
    if j = 0 then F 0 else (F j).image fun f => f - pr (j - 1) f
  have hH0 : H 0 = F 0 := by simp [H]
  have hHs : ∀ j, H (j + 1) = (F (j + 1)).image fun f => f - pr j f := fun j => by simp [H]
  let D : ℕ → ℝ≥0∞ := fun j => if j = 0 then D₀ else 2 * ρ (j - 1)
  have hHm : ∀ j, ∀ g ∈ H j, AEMeasurable g Q := by
    intro j g hg
    rcases j with _ | j
    · rw [hH0] at hg; exact hm 0 g hg
    · rw [hHs] at hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      exact (hm _ f hf).sub (hm _ _ (hprF j f hf))
  have hHD : ∀ j, ∀ f ∈ H j, ∀ g ∈ H j, eLpNorm (f - g) 2 Q ≤ D j := by
    intro j g hg g' hg'
    rcases j with _ | j
    · rw [hH0] at hg hg'; simpa [D] using hD₀ g hg g' hg'
    · rw [hHs] at hg hg'
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hg'
      simp only [D, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      calc eLpNorm ((f - pr j f) - (f' - pr j f')) 2 Q
          = eLpNorm ((f - pr j f) + -(f' - pr j f')) 2 Q := by rw [sub_eq_add_neg]
        _ ≤ eLpNorm (f - pr j f) 2 Q + eLpNorm (-(f' - pr j f')) 2 Q :=
            eLpNorm_add_le (by norm_num)
        _ ≤ ρ j + ρ j := by rw [eLpNorm_neg]; exact add_le_add (hpr j f hf) (hpr j f' hf')
        _ = 2 * ρ j := (two_mul _).symm
  obtain ⟨N, hNcard, hN⟩ := exists_net_sum_convexHull_sq H hHm D hHD k hk (J + 1)
  refine ⟨N, hNcard.trans (Finset.prod_le_prod fun j _ => multichoose_mono_left ?_ _),
    fun h hh => ?_⟩
  · rcases j with _ | j
    · rw [hH0]
    · rw [hHs]; exact Finset.card_image_le
  obtain ⟨b, hb0, hb, rfl⟩ := exists_chain_decomposition F pr hprF J hh
  have hbH : ∀ j < J + 1, b j ∈ convexHull ℝ (H j : Set (α → ℝ)) := by
    intro j hj
    rcases j with _ | j
    · rw [hH0]; exact hb0
    · rw [hHs]; exact hb j (by omega)
  obtain ⟨c, hc, hle⟩ := hN b hbH
  refine ⟨c, hc, hle.trans (le_of_eq ?_)⟩
  rw [Finset.sum_range_succ', add_comm]
  simp [D]

/-! ### The case `V = 2` -/

/-- The entropy constant `K = 2^14 (2 + 4C)` of `convexHull_lpPackingNumber_le_of_entropy_two`
(library's; not sharp). -/
noncomputable def hullBoundaryConst (C : ℝ) : ℝ := 16384 * (2 + 4 * C)

/-- `2^{−j} = (2^j)⁻¹` for natural `j`. -/
theorem two_rpow_neg_natCast (j : ℕ) : (2 : ℝ) ^ (-(j : ℝ)) = ((2 : ℝ) ^ j)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- The level error of the `V = 2` chain: with `k = T 4^{T−(i+1)}` draws at level `i + 1 ≤ T`,
`(2R 2^{−(i+1)})² / k = 4R² / (T 4^T)`. -/
theorem chain_two_level_error {R : ℝ} {T i : ℕ} (hT : 1 ≤ T) (hi : i + 1 ≤ T) :
    (((T * 4 ^ (T - (i + 1)) : ℕ) : ℝ))⁻¹ * (2 * (R * 2 ^ (-((i + 1 : ℕ) : ℝ)))) ^ 2 =
      4 * R ^ 2 / (T * 4 ^ T) := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have h4 : (4 : ℝ) ^ (T - (i + 1)) * 4 ^ (i + 1) = 4 ^ T := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have h2 : ((2 : ℝ) ^ (i + 1)) ^ 2 = 4 ^ (i + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [two_rpow_neg_natCast]
  push_cast
  rw [← h4]
  field_simp
  rw [← h2]
  ring

/-- **Theorem 2.6.13 for `V = 2`, `ε` form, nets (library's).** Let `𝓕` be a class of
a.e.-measurable functions of `L₂(Q)`-diameter at most `R` with, for every `j ≥ 1`, an
`R 2^{−j}`-net `F_j ⊆ 𝓕` of at most `exp(C 2^{jV})` members, `C ≥ 0`, `V ≤ 2`. Then for
`0 < ε ≤ 1/2`, `log D(εR, conv 𝓕, L₂(Q)) ≤ K (1/ε)² (log 1/ε)²` with
`K = hullBoundaryConst C = 2^14 (2 + 4C)`. The proof uses the stratified Maurey lemma
(`exists_net_convexHull_chain_sq`) with `k_0 = 4^T` and `k_j = T 4^{T−j}` draws, `2^T ≈ 8/ε`. -/
theorem convexHull_lpPackingNumber_le_of_entropy_two {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {R C V : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hV : V ≤ 2)
    (hdiam : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal R)
    (hnet : ∀ j : ℕ, 1 ≤ j → ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧
      (F.card : ℝ) ≤ exp (C * 2 ^ ((j : ℝ) * V)) ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ))))
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (ε * R)) (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ hullBoundaryConst C * (1 / ε) ^ 2 * log (1 / ε) ^ 2 := by
  classical
  choose! Fs hFs𝓕 hFscard hFsnet using hnet
  -- the number of levels: `2^n ≤ 8/ε < 2^T`, `T = n + 1`
  have h8 : (1 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h8 (by norm_num : (1 : ℝ) < 2)
  set T := n + 1 with hTdef
  have hT1 : 1 ≤ T := by omega
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  let F' : ℕ → Finset (α → ℝ) := fun i => Fs (i + 1)
  let k : ℕ → ℕ := fun i => if i = 0 then 4 ^ T else T * 4 ^ (T - i)
  have hk : ∀ i, 1 ≤ k i := by
    intro i
    by_cases hi : i = 0
    · simp only [k, hi, ite_true]; exact Nat.one_le_pow _ _ (by norm_num)
    · simp only [k, hi, ite_false]
      exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by positivity))
  let ρ : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (R * 2 ^ (-((i + 1 : ℕ) : ℝ)))
  have hm' : ∀ i, ∀ f ∈ F' i, AEMeasurable f Q := fun i f hf =>
    hm f (hFs𝓕 (i + 1) (by omega) hf)
  have hD₀ : ∀ f ∈ F' 0, ∀ g ∈ F' 0, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal R := fun f hf g hg =>
    hdiam f (hFs𝓕 1 le_rfl hf) g (hFs𝓕 1 le_rfl hg)
  have hnet' : ∀ i, ∀ f ∈ F' (i + 1), ∃ g ∈ F' i, eLpNorm (f - g) 2 Q ≤ ρ i := fun i f hf =>
    hFsnet (i + 1) (by omega) f (hFs𝓕 (i + 2) (by omega) hf)
  obtain ⟨N, hNcard, hN⟩ := exists_net_convexHull_chain_sq F' hm' hD₀ ρ hnet' k hk n
  -- the squared error
  set e : ℝ := R * ((2 : ℝ) ^ T)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hS : ENNReal.ofReal ((k 0 : ℝ)⁻¹) * ENNReal.ofReal R ^ 2 +
      ∑ i ∈ Finset.range n, ENNReal.ofReal ((k (i + 1) : ℝ)⁻¹) * (2 * ρ i) ^ 2 ≤
      ENNReal.ofReal (3 * e) ^ 2 := by
    have hterm : ∀ i ∈ Finset.range n, ENNReal.ofReal ((k (i + 1) : ℝ)⁻¹) * (2 * ρ i) ^ 2 =
        ENNReal.ofReal (4 * R ^ 2 / (T * 4 ^ T)) := by
      intro i hi
      have hi' : i + 1 ≤ T := by have := Finset.mem_range.1 hi; omega
      rw [← chain_two_level_error hT1 hi' (R := R)]
      simp only [k, ρ, Nat.succ_ne_zero, ite_false]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [k, ite_true]
    have hnT : (n : ℝ) ≤ T := by rw [hTdef]; push_cast; linarith
    have h4T : (0 : ℝ) < 4 ^ T := by positivity
    have h44 : ((2 : ℝ) ^ T)⁻¹ ^ 2 = ((4 : ℝ) ^ T)⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    calc ((((4 ^ T : ℕ)) : ℝ))⁻¹ * R ^ 2 + n * (4 * R ^ 2 / (T * 4 ^ T))
        ≤ R ^ 2 * ((4 : ℝ) ^ T)⁻¹ + T * (4 * R ^ 2 / (T * 4 ^ T)) := by
          push_cast
          rw [mul_comm]
          gcongr
      _ = 5 * (R ^ 2 * ((4 : ℝ) ^ T)⁻¹) := by field_simp; ring
      _ ≤ 9 * (R ^ 2 * ((4 : ℝ) ^ T)⁻¹) := by gcongr; norm_num
      _ = (3 * e) ^ 2 := by rw [he, mul_pow, mul_pow, h44]; ring
  -- every member of the hull is within `4 e` of `N`
  have hnetF : ∀ h ∈ convexHull ℝ 𝓕, ∃ c ∈ N, eLpNorm (h - c) 2 Q ≤ ENNReal.ofReal (4 * e) := by
    intro h hh
    have hTnet : ∀ f ∈ 𝓕, ∃ g ∈ Fs T, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal e := by
      intro f hf
      obtain ⟨g, hg, hle⟩ := hFsnet T hT1 f hf
      refine ⟨g, hg, hle.trans (le_of_eq ?_)⟩
      rw [two_rpow_neg_natCast]
    obtain ⟨h', hh', hle⟩ := exists_mem_convexHull_eLpNorm_sub_le (by norm_num) hTnet h hh
    obtain ⟨c, hc, hle'⟩ := hN h' hh'
    refine ⟨c, hc, ?_⟩
    have hle'' : eLpNorm (h' - c) 2 Q ≤ ENNReal.ofReal (3 * e) := by
      by_contra hlt
      exact absurd (hle'.trans hS)
        (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero (not_le.1 hlt)))
    calc eLpNorm (h - c) 2 Q = eLpNorm ((h - h') + (h' - c)) 2 Q := by congr 1; abel
      _ ≤ eLpNorm (h - h') 2 Q + eLpNorm (h' - c) 2 Q := eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal e + ENNReal.ofReal (3 * e) := add_le_add hle hle''
      _ = ENNReal.ofReal (4 * e) := by
          rw [← ENNReal.ofReal_add he0 (by positivity)]; ring_nf
  -- the count
  let n' : ℕ → ℕ := fun i => max 1 (F' i).card
  set M : ℕ := ∏ i ∈ Finset.range (n + 1), Nat.multichoose (n' i) (k i) with hMdef
  have hNM : N.card ≤ M := hNcard.trans (Finset.prod_le_prod fun i _ =>
    multichoose_mono_left (le_max_right _ _) _)
  refine ⟨M, ?_, ?_⟩
  · refine (lpPackingNumber_anti ?_).trans ((lpPackingNumber_two_mul_le_card (by norm_num)
      hnetF).trans (by exact_mod_cast hNM))
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2T : 8 / ε < 2 ^ T := hn2
    have h2Tpos : (0 : ℝ) < 2 ^ T := by positivity
    have : 8 * ((2 : ℝ) ^ T)⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ h2Tpos]
      rw [div_lt_iff₀ hε] at h2T
      linarith
    calc 2 * (4 * e) = (8 * ((2 : ℝ) ^ T)⁻¹) * R := by rw [he]; ring
      _ ≤ ε * R := mul_le_mul_of_nonneg_right this hR
  · have hpos : ∀ i, 0 < Nat.multichoose (n' i) (k i) := fun i =>
      multichoose_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    rw [hMdef, Nat.cast_prod, Real.log_prod fun i _ => by exact_mod_cast (hpos i).ne']
    -- each level costs at most `k_i (2 + 4C 4^i)`
    have hlevel : ∀ i, log (Nat.multichoose (n' i) (k i)) ≤ k i * (2 + 4 * C * 4 ^ i) := by
      intro i
      have hn1 : 1 ≤ n' i := le_max_left _ _
      refine (log_multichoose_le_mul_two_add_log hn1 (hk i)).trans ?_
      have hlog : log (n' i) ≤ 4 * C * 4 ^ i := by
        rw [Real.log_le_iff_le_exp (by exact_mod_cast hn1)]
        have h1 : (1 : ℝ) ≤ exp (C * 2 ^ (((i + 1 : ℕ) : ℝ) * V)) :=
          Real.one_le_exp (by positivity)
        have hcard : ((n' i : ℕ) : ℝ) ≤ exp (C * 2 ^ (((i + 1 : ℕ) : ℝ) * V)) := by
          simp only [n']
          push_cast
          have h2 := hFscard (i + 1) (by omega)
          push_cast at h1 h2
          exact max_le h1 h2
        refine hcard.trans (Real.exp_le_exp.2 ?_)
        have hpow : (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * V) ≤ 4 * 4 ^ i := by
          calc (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * V) ≤ 2 ^ (((2 * (i + 1) : ℕ) : ℝ)) := by
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                push_cast
                have : (0 : ℝ) ≤ i + 1 := by positivity
                nlinarith
            _ = 4 * 4 ^ i := by
                rw [Real.rpow_natCast, pow_mul]; norm_num; ring
        calc C * 2 ^ (((i + 1 : ℕ) : ℝ) * V) ≤ C * (4 * 4 ^ i) :=
              mul_le_mul_of_nonneg_left hpow hC
          _ = 4 * C * 4 ^ i := by ring
      gcongr
    refine (Finset.sum_le_sum fun i _ => hlevel i).trans ?_
    rw [Finset.sum_range_succ']
    have hinc : ∀ i ∈ Finset.range n, ((k (i + 1) : ℕ) : ℝ) * (2 + 4 * C * 4 ^ (i + 1)) ≤
        T * ((2 + 4 * C) * 4 ^ T) := by
      intro i hi
      have hi' : i + 1 ≤ T := by have := Finset.mem_range.1 hi; omega
      simp only [k, Nat.succ_ne_zero, ite_false]
      push_cast
      have h4 : (4 : ℝ) ^ (T - (i + 1)) * 4 ^ (i + 1) = 4 ^ T := by
        rw [← pow_add, Nat.sub_add_cancel hi']
      have h1 : (1 : ℝ) ≤ 4 ^ (i + 1) := one_le_pow₀ (by norm_num)
      calc (T : ℝ) * 4 ^ (T - (i + 1)) * (2 + 4 * C * 4 ^ (i + 1))
          ≤ T * 4 ^ (T - (i + 1)) * ((2 + 4 * C) * 4 ^ (i + 1)) := by
            gcongr; nlinarith
        _ = T * ((2 + 4 * C) * (4 ^ (T - (i + 1)) * 4 ^ (i + 1))) := by ring
        _ = T * ((2 + 4 * C) * 4 ^ T) := by rw [h4]
    have hsum := Finset.sum_le_sum hinc
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hk0 : ((k 0 : ℕ) : ℝ) * (2 + 4 * C * 4 ^ 0) = (2 + 4 * C) * 4 ^ T := by
      simp only [k, ite_true]; push_cast; ring
    rw [hk0]
    -- `T² 4^T ≤ 2^14 (1/ε)² (log 1/ε)²`
    have hL2 : log 2 ≤ log (1 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
    have hlog2 : (5 : ℝ) / 8 ≤ log 2 := by have := Real.log_two_gt_d9; linarith
    have hn : (n : ℝ) * log 2 ≤ log (8 / ε) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hn1
    have hlog8 : log (8 / ε) = 3 * log 2 + log (1 / ε) := by
      rw [show (8 : ℝ) / ε = 2 ^ 3 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]; push_cast; ring
    have hTlog : (T : ℝ) ≤ 8 * log (1 / ε) := by
      rw [hTdef]; push_cast
      have : ((n : ℝ) + 1) * log 2 ≤ 5 * log (1 / ε) := by nlinarith
      have hl2 : 0 < log 2 := by linarith
      nlinarith
    have h4T : (4 : ℝ) ^ T ≤ 256 * (1 / ε) ^ 2 := by
      have h2n : (2 : ℝ) ^ T ≤ 16 * (1 / ε) := by
        rw [hTdef, pow_succ]
        calc (2 : ℝ) ^ n * 2 ≤ 8 / ε * 2 := by gcongr
          _ = 16 * (1 / ε) := by ring
      calc (4 : ℝ) ^ T = ((2 : ℝ) ^ T) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (16 * (1 / ε)) ^ 2 := by gcongr
        _ = 256 * (1 / ε) ^ 2 := by ring
    have hT0 : (0 : ℝ) ≤ T := by positivity
    have hC2 : 0 ≤ 2 + 4 * C := by positivity
    have h4T0 : (0 : ℝ) ≤ 4 ^ T := by positivity
    calc ∑ i ∈ Finset.range n, ((k (i + 1) : ℕ) : ℝ) * (2 + 4 * C * 4 ^ (i + 1)) +
          (2 + 4 * C) * 4 ^ T
        ≤ n * (T * ((2 + 4 * C) * 4 ^ T)) + (2 + 4 * C) * 4 ^ T := by linarith
      _ = (2 + 4 * C) * 4 ^ T * (n * T + 1) := by ring
      _ ≤ (2 + 4 * C) * 4 ^ T * (T * T) := by
          gcongr
          rw [hTdef]; push_cast; nlinarith
      _ ≤ (2 + 4 * C) * (256 * (1 / ε) ^ 2) * ((8 * log (1 / ε)) * (8 * log (1 / ε))) := by
          have : (0 : ℝ) ≤ log 2 := by linarith
          gcongr
          linarith
      _ = hullBoundaryConst C * (1 / ε) ^ 2 * log (1 / ε) ^ 2 := by
          rw [hullBoundaryConst]; ring

/-- **Theorem 2.6.13 for `V = 2`** (van der Vaart and Wellner 2023, pp. 210–211; the book cites
Gao (2001) and gives no proof). Let `𝓕` be a class of a.e.-measurable functions with envelope
`F ∈ L₂(Q)` (`|f| ≤ F`) such that, for `0 < ε < 1`,
`log D(ε‖F‖_{Q,2}, 𝓕, L₂(Q)) ≤ C ε^{−V}` (packing numbers; stated as a natural bound `N` with
`log N ≤ C ε^{−V}`), `C ≥ 0`, `0 ≤ V ≤ 2`. Then for `0 < ε ≤ 1/2`,
`log D(ε‖F‖_{Q,2}, sconv 𝓕, L₂(Q)) ≤ K (1/ε)² (log 1/ε)²` with
`K = 16 hullBoundaryConst (C + 2)`, depending on `C` only.

Deviations: the book's display gives no range for `ε`; read with the hypothesis' range
`0 < ε < 1`, the `V = 2` bound fails near `ε = 1` (the intended reading is for small `ε`; see the
module docstring), so it is proved for `ε ≤ 1/2`; packing numbers in hypothesis and conclusion;
`Q` any measure; `F ∈ L₂(Q)` and a.e.-measurable members in place of a measurable envelope with
`QF² < ∞`; every `0 ≤ V ≤ 2` is allowed
(for `V < 2` the book's first case is stronger; it is
`sconv_lpPackingNumber_le_of_polyEntropy_small_sharp`). The proof is the library's (chaining with
the stratified Maurey lemma). -/
theorem sconv_lpPackingNumber_le_of_polyEntropy_two {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ} (hF : MemLp F 2 Q)
    (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ} (hC : 0 ≤ C) (hV0 : 0 ≤ V) (hV : V ≤ 2)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ,
      lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) 𝓕 ≤ N ∧
        log N ≤ C * ε ^ (-V))
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) (sconv 𝓕) ≤ M ∧
      log M ≤ 16 * hullBoundaryConst (C + 2) * (1 / ε) ^ 2 * log (1 / ε) ^ 2 := by
  classical
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hFn : MemLp (fun x => ‖F x‖) 2 Q := hF.norm
  have hnorm : eLpNorm (fun x => ‖F x‖) 2 Q = eLpNorm F 2 Q :=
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
  set L := (eLpNorm F 2 Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  rw [hnorm] at hdiam hnet
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le_of_entropy_two hm' (R := 2 * L)
    (by positivity) (by linarith) hV hdiam hnet (ε := ε / 2) (by positivity) (by linarith)
  refine ⟨M, ?_, hlog.trans ?_⟩
  · refine (lpPackingNumber_mono (sconv_subset_convexHull 𝓕)).trans (le_of_eq_of_le ?_ hM)
    congr 2; ring
  · have hL2 : log 2 ≤ log (1 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
    have hl2 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
    have hK : 0 ≤ hullBoundaryConst (C + 2) := by unfold hullBoundaryConst; positivity
    have h1 : log (1 / (ε / 2)) ≤ 2 * log (1 / ε) := by
      rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp,
        Real.log_mul (by norm_num) (by positivity)]
      linarith
    have h0 : 0 ≤ log (1 / (ε / 2)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp] at h1 h0 ⊢
    calc hullBoundaryConst (C + 2) * (2 * (1 / ε)) ^ 2 * log (2 * (1 / ε)) ^ 2
        ≤ hullBoundaryConst (C + 2) * (2 * (1 / ε)) ^ 2 * (2 * log (1 / ε)) ^ 2 := by
          gcongr
      _ = 16 * hullBoundaryConst (C + 2) * (1 / ε) ^ 2 * log (1 / ε) ^ 2 := by ring

/-- **Non-vacuity of Theorem 2.6.13 (`V = 2`).** In `L₂(Q)`, `Q` a probability measure, the class
`{0, 1}` of two constants with envelope `1` satisfies the entropy hypothesis with `C = 1` and
`V = 2` (`log 2 ≤ ε^{−2}`), and the conclusion bounds the entropy of the infinite class
`sconv {0, 1}` (the constants in `[−1, 1]`). This finite class does not exercise the
polynomial-entropy regime (its entropy is bounded); it only shows that the hypotheses can hold
with a nontrivial conclusion. -/
example [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ M : ℕ, lpPackingNumber 2 Q
        (ENNReal.ofReal (ε * (eLpNorm (fun _ : α => (1 : ℝ)) 2 Q).toReal))
        (sconv ({0, fun _ => 1} : Set (α → ℝ))) ≤ M ∧
      log M ≤ 16 * hullBoundaryConst (1 + 2) * (1 / ε) ^ 2 * log (1 / ε) ^ 2 := by
  classical
  refine sconv_lpPackingNumber_le_of_polyEntropy_two (V := 2) (C := 1)
    (fun f hf => by
      rcases hf with rfl | rfl
      · exact aemeasurable_const
      · exact aemeasurable_const)
    (memLp_const 1) (fun f hf x => by rcases hf with rfl | rfl <;> simp) zero_le_one
    zero_le_two le_rfl (fun ε' hε' hε'1 => ⟨2, ?_, ?_⟩) hε hε2
  · refine iSup_le fun S => iSup_le fun hS => iSup_le fun _ => ?_
    calc S.encard ≤ ({0, fun _ => 1} : Set (α → ℝ)).encard := Set.encard_le_encard hS
      _ ≤ 2 := by
          refine (Set.encard_insert_le _ _).trans ?_
          rw [Set.encard_singleton]; norm_num
      _ = ((2 : ℕ) : ℕ∞) := rfl
  · have h1 : 1 ≤ ε' ^ (-(2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε' hε'1.le (by norm_num)
    have : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith

/-! ### The case `V < 2`: auxiliary estimates -/

/-- `multichoose n k ≤ (k + 1)^n`: a multiset of size `k` on `n` points is determined by its
counts, each in `{0, …, k}`. -/
theorem multichoose_le_succ_pow (n k : ℕ) : Nat.multichoose n k ≤ (k + 1) ^ n := by
  classical
  have hinj : Function.Injective fun s : Sym (Fin n) k =>
      fun a : Fin n => (⟨s.1.count a, Nat.lt_succ_of_le
        ((Multiset.count_le_card a s.1).trans s.2.le)⟩ : Fin (k + 1)) := by
    intro s t hst
    apply Sym.ext
    refine Multiset.ext.2 fun a => ?_
    have := congrFun hst a
    simpa using congrArg Fin.val this
  have := Fintype.card_le_of_injective _ hinj
  rwa [Sym.card_sym_eq_multichoose, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at this

/-- `log multichoose n k ≤ n log (k + 1)`. -/
theorem log_multichoose_le_mul_log_succ (n k : ℕ) :
    log (Nat.multichoose n k) ≤ n * log (k + 1) := by
  rcases Nat.eq_zero_or_pos (Nat.multichoose n k) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  calc log (Nat.multichoose n k) ≤ log (((k + 1) ^ n : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast multichoose_le_succ_pow n k)
    _ = n * log (k + 1) := by push_cast; rw [Real.log_pow]

/-- Powers are dominated by exponentials: for real `p` and `b > 0` there is `P ≥ 0` with
`T^p ≤ P e^{bT}` for all `T ≥ 1`. -/
theorem exists_rpow_le_mul_exp (p : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ T : ℝ, 1 ≤ T → T ^ p ≤ P * exp (b * T) := by
  set n := ⌈p⌉₊
  refine ⟨(n.factorial : ℝ) / b ^ n, by positivity, fun T hT => ?_⟩
  have h1 : T ^ p ≤ T ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (Nat.le_ceil p)
  have h2 := Real.pow_div_factorial_le_exp (x := b * T) (by positivity) n
  rw [Real.rpow_natCast] at h1
  refine h1.trans ?_
  rw [mul_pow, div_le_iff₀ (by positivity)] at h2
  have hbn : 0 < b ^ n := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hbn]
  nlinarith [h2]

/-- **Choice of the base level for `V < 2` (library's).** Let `0 < V < 2`, `q = 2/V − 1`,
`C, c₁, c₂ ≥ 0`. There is `K ≥ 0` such that for every `T ≥ 1` some level `1 ≤ j₀ ≤ T` has
`c₁ e^{C 2^{j₀V}} T + c₂ 4^T 2^{−(2−V) j₀} ≤ K 4^T T^{−q}`: take `2^{j₀V} ≈ T log 2/(C + 1)`. -/
theorem exists_hull_base_level {C V c₁ c₂ : ℝ} (hC : 0 ≤ C) (hV0 : 0 < V) (hV2 : V < 2)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℕ, 1 ≤ T → ∃ j₀ : ℕ, 1 ≤ j₀ ∧ j₀ ≤ T ∧
      c₁ * exp (C * 2 ^ ((j₀ : ℝ) * V)) * T + c₂ * 4 ^ T * 2 ^ (-((2 - V) * j₀)) ≤
        K * 4 ^ T * (T : ℝ) ^ (-(2 / V - 1)) := by
  set q : ℝ := 2 / V - 1 with hq
  have hq0 : 0 < q := by
    rw [hq, sub_pos, lt_div_iff₀ hV0]; linarith
  have hqV : q * V = 2 - V := by rw [hq]; field_simp
  set a : ℝ := log 2 / (C + 1) with ha
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have ha0 : 0 < a := by positivity
  have h2V : 1 < (2 : ℝ) ^ V := Real.one_lt_rpow (by norm_num) hV0
  obtain ⟨P₁, hP₁, hP₁T⟩ := exists_rpow_le_mul_exp (1 + q) hl2
  obtain ⟨P₂, hP₂, hP₂T⟩ := exists_rpow_le_mul_exp q (b := (2 - V) * log 2)
    (by have : 0 < 2 - V := by linarith
        positivity)
  set B : ℝ := (2 : ℝ) ^ V / a with hB
  have hB0 : 0 < B := by positivity
  set K : ℝ := c₁ * P₁ + c₁ * exp (C * 2 ^ V) * B ^ (1 + q) + c₂ * B ^ q + c₂ * P₂ with hK
  refine ⟨K, by positivity, fun T hT => ?_⟩
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have h4 : (1 : ℝ) ≤ 4 ^ T := one_le_pow₀ (by norm_num)
  have hTq : 0 < (T : ℝ) ^ (-q) := Real.rpow_pos_of_pos hT0 _
  have hsplit : (T : ℝ) = T ^ (1 + q) * T ^ (-q) := by
    rw [← Real.rpow_add hT0]; simp
  have hexp2 : ∀ x : ℝ, exp (log 2 * x) = 2 ^ x := fun x => by
    rw [Real.rpow_def_of_pos (by norm_num)]
  have h4T : (4 : ℝ) ^ T = 2 ^ T * 2 ^ T := by
    rw [← mul_pow]; norm_num
  by_cases hcase : (2 : ℝ) ^ V ≤ a * T
  · -- the main case: `2^{nV} ≤ aT < 2^{(n+1)V}`
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (le_trans h2V.le hcase) h2V
    have hn : 1 ≤ n := by
      by_contra h0
      push Not at h0
      interval_cases n
      simp only [zero_add, pow_one] at hn2
      linarith
    refine ⟨min n T, le_min hn hT, min_le_right _ _, ?_⟩
    have hpow : ∀ j : ℕ, (2 : ℝ) ^ ((j : ℝ) * V) = ((2 : ℝ) ^ V) ^ j := fun j => by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    -- the first term
    have hterm1 : c₁ * exp (C * 2 ^ (((min n T : ℕ) : ℝ) * V)) * T ≤
        c₁ * P₁ * 4 ^ T * (T : ℝ) ^ (-q) := by
      have hE : exp (C * 2 ^ (((min n T : ℕ) : ℝ) * V)) ≤ 2 ^ (T : ℝ) := by
        rw [← hexp2 (T : ℝ)]
        refine Real.exp_le_exp.2 ?_
        rw [hpow]
        have hle : ((2 : ℝ) ^ V) ^ (min n T) ≤ ((2 : ℝ) ^ V) ^ n :=
          pow_le_pow_right₀ h2V.le (min_le_left _ _)
        have hpos : 0 ≤ ((2 : ℝ) ^ V) ^ (min n T) := by positivity
        calc C * ((2 : ℝ) ^ V) ^ (min n T) ≤ (C + 1) * ((2 : ℝ) ^ V) ^ n := by nlinarith
          _ ≤ (C + 1) * (a * T) := by gcongr
          _ = log 2 * T := by rw [ha]; field_simp
      have h1 := hP₁T T hTR
      rw [hexp2, Real.rpow_natCast] at h1
      rw [Real.rpow_natCast] at hE
      calc c₁ * exp (C * 2 ^ (((min n T : ℕ) : ℝ) * V)) * T
          ≤ c₁ * 2 ^ T * (T ^ (1 + q) * T ^ (-q)) := by
            rw [← hsplit]; gcongr
        _ ≤ c₁ * 2 ^ T * ((P₁ * 2 ^ T) * T ^ (-q)) := by gcongr
        _ = c₁ * P₁ * 4 ^ T * (T : ℝ) ^ (-q) := by rw [h4T]; ring
    -- the second term
    have hterm2 : c₂ * 4 ^ T * 2 ^ (-((2 - V) * ((min n T : ℕ) : ℝ))) ≤
        (c₂ * B ^ q + c₂ * P₂) * 4 ^ T * (T : ℝ) ^ (-q) := by
      have hle : (2 : ℝ) ^ (-((2 - V) * ((min n T : ℕ) : ℝ))) ≤ (B ^ q + P₂) * T ^ (-q) := by
        rcases le_total n T with hnT | hTn
        · rw [min_eq_left hnT]
          -- `2^{−(2−V)n} = (2^{nV})^{−q} ≤ (aT/2^V)^{−q} = B^q T^{−q}`
          have hlow : a * T / 2 ^ V < (2 : ℝ) ^ ((n : ℝ) * V) := by
            rw [hpow, div_lt_iff₀ (by positivity), ← pow_succ]; exact hn2
          have heq : (2 : ℝ) ^ (-((2 - V) * (n : ℝ))) = ((2 : ℝ) ^ ((n : ℝ) * V)) ^ (-q) := by
            rw [← Real.rpow_mul (by norm_num), ← hqV]; ring_nf
          rw [heq]
          calc ((2 : ℝ) ^ ((n : ℝ) * V)) ^ (-q) ≤ (a * T / 2 ^ V) ^ (-q) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hlow.le (by linarith)
            _ = B ^ q * T ^ (-q) := by
                rw [show a * T / 2 ^ V = B⁻¹ * T by rw [hB]; field_simp,
                  Real.mul_rpow (by positivity) hT0.le, Real.inv_rpow hB0.le,
                  Real.rpow_neg (by positivity), inv_inv]
            _ ≤ (B ^ q + P₂) * T ^ (-q) := by gcongr; linarith
        · rw [min_eq_right hTn]
          -- `T^q ≤ P₂ 2^{(2−V)T}`
          have h2 := hP₂T T hTR
          rw [show (2 - V) * log 2 * (T : ℝ) = log 2 * ((2 - V) * T) by ring, hexp2] at h2
          have hpos : 0 < (2 : ℝ) ^ ((2 - V) * T) := by positivity
          have heq : (2 : ℝ) ^ (-((2 - V) * (T : ℝ))) = ((2 : ℝ) ^ ((2 - V) * T))⁻¹ :=
            Real.rpow_neg (by norm_num) _
          rw [heq]
          have hTq' : (T : ℝ) ^ (-q) = ((T : ℝ) ^ q)⁻¹ := Real.rpow_neg hT0.le _
          rw [hTq']
          have hTqpos : 0 < (T : ℝ) ^ q := by positivity
          calc ((2 : ℝ) ^ ((2 - V) * T))⁻¹ ≤ P₂ * ((T : ℝ) ^ q)⁻¹ := by
                rw [inv_le_iff_one_le_mul₀ hpos]
                calc (1 : ℝ) = (T : ℝ) ^ q * ((T : ℝ) ^ q)⁻¹ := (mul_inv_cancel₀ hTqpos.ne').symm
                  _ ≤ P₂ * 2 ^ ((2 - V) * T) * ((T : ℝ) ^ q)⁻¹ := by gcongr
                  _ = _ := by ring
            _ ≤ (B ^ q + P₂) * ((T : ℝ) ^ q)⁻¹ := by
                gcongr; have : 0 ≤ B ^ q := by positivity
                linarith
      calc c₂ * 4 ^ T * 2 ^ (-((2 - V) * ((min n T : ℕ) : ℝ)))
          ≤ c₂ * 4 ^ T * ((B ^ q + P₂) * T ^ (-q)) := by gcongr
        _ = (c₂ * B ^ q + c₂ * P₂) * 4 ^ T * (T : ℝ) ^ (-q) := by ring
    calc _ ≤ c₁ * P₁ * 4 ^ T * (T : ℝ) ^ (-q) +
          (c₂ * B ^ q + c₂ * P₂) * 4 ^ T * (T : ℝ) ^ (-q) := add_le_add hterm1 hterm2
      _ ≤ K * 4 ^ T * (T : ℝ) ^ (-q) := by
          rw [hK]
          have : 0 ≤ c₁ * exp (C * 2 ^ V) * B ^ (1 + q) * 4 ^ T * (T : ℝ) ^ (-q) := by
            positivity
          nlinarith
  · -- the case `aT < 2^V`: `T < B`, take `j₀ = 1`
    push Not at hcase
    have hTB : (T : ℝ) < B := by rw [hB, lt_div_iff₀ ha0]; linarith
    refine ⟨1, le_rfl, hT, ?_⟩
    simp only [Nat.cast_one, one_mul, mul_one]
    have hterm1 : c₁ * exp (C * 2 ^ V) * T ≤ c₁ * exp (C * 2 ^ V) * B ^ (1 + q) * 4 ^ T *
        (T : ℝ) ^ (-q) := by
      have h1 : (T : ℝ) ^ (1 + q) ≤ B ^ (1 + q) :=
        Real.rpow_le_rpow hT0.le hTB.le (by linarith)
      calc c₁ * exp (C * 2 ^ V) * T = c₁ * exp (C * 2 ^ V) * (T ^ (1 + q) * T ^ (-q)) := by
            rw [← hsplit]
        _ ≤ c₁ * exp (C * 2 ^ V) * (B ^ (1 + q) * T ^ (-q)) := by gcongr
        _ ≤ c₁ * exp (C * 2 ^ V) * (B ^ (1 + q) * (4 ^ T * T ^ (-q))) := by
            gcongr
            calc (T : ℝ) ^ (-q) = 1 * T ^ (-q) := (one_mul _).symm
              _ ≤ 4 ^ T * T ^ (-q) := by gcongr
        _ = _ := by ring
    have hterm2 : c₂ * 4 ^ T * 2 ^ (-(2 - V)) ≤ c₂ * B ^ q * 4 ^ T * (T : ℝ) ^ (-q) := by
      have h1 : (2 : ℝ) ^ (-(2 - V)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have h2 : 1 ≤ B ^ q * (T : ℝ) ^ (-q) := by
        rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hT0.le hTB.le hq0.le
      calc c₂ * 4 ^ T * 2 ^ (-(2 - V)) ≤ c₂ * 4 ^ T * (B ^ q * (T : ℝ) ^ (-q)) := by
            gcongr; linarith
        _ = _ := by ring
    calc _ ≤ c₁ * exp (C * 2 ^ V) * B ^ (1 + q) * 4 ^ T * (T : ℝ) ^ (-q) +
          c₂ * B ^ q * 4 ^ T * (T : ℝ) ^ (-q) := add_le_add hterm1 hterm2
      _ ≤ K * 4 ^ T * (T : ℝ) ^ (-q) := by
          rw [hK]
          have : 0 ≤ c₁ * P₁ * 4 ^ T * (T : ℝ) ^ (-q) := by positivity
          have : 0 ≤ c₂ * P₂ * 4 ^ T * (T : ℝ) ^ (-q) := by positivity
          nlinarith

/-- The constant `c₂ = (2 + C 2^V) ((1 − 2^{−(1−V/2)})^{−2} + (2^V − 1)^{−1})` of the fine levels
for `V < 2` (library's). -/
noncomputable def hullSmallFineConst (C V : ℝ) : ℝ :=
  (2 + C * 2 ^ V) * (1 / (1 - (2 : ℝ) ^ (-(1 - V / 2))) ^ 2 + 1 / ((2 : ℝ) ^ V - 1))

/-- `2^{−2T} = ((2^T)⁻¹)²`. -/
theorem two_rpow_neg_two_mul (T : ℕ) : (2 : ℝ) ^ (-(2 * (T : ℝ))) = (((2 : ℝ) ^ T)⁻¹) ^ 2 := by
  rw [Real.rpow_neg (by norm_num), show 2 * (T : ℝ) = ((2 * T : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm]

/-- **The chain for `V < 2` with a coarse base level (library's).** Under the hypotheses of
`convexHull_lpPackingNumber_le_of_entropy_two` with `0 < V < 2`, for levels `1 ≤ j₀ ≤ T`,
`log D(8R 2^{−T}, conv 𝓕, L₂(Q)) ≤ 3 e^{C 2^{j₀V}} T + c₂ 4^T 2^{−(2−V) j₀}` with
`c₂ = hullSmallFineConst C V`. The base `F_{j₀}` is covered by Maurey's lemma with `4^T` draws
and the count `multichoose n k ≤ (k + 1)^n`, which is cheap at the coarse levels where `n ≪ k`;
level `j₀ + i` gets `k ≈ 4^{T−j₀−i} 2^{βi}/(1 − 2^{−β})` draws, `β = 1 − V/2`. -/
theorem convexHull_lpPackingNumber_le_of_entropy_small_base {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {R C V : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hV0 : 0 < V)
    (hV2 : V < 2)
    (hdiam : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal R)
    (hnet : ∀ j : ℕ, 1 ≤ j → ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧
      (F.card : ℝ) ≤ exp (C * 2 ^ ((j : ℝ) * V)) ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ))))
    {T j₀ : ℕ} (hj₀ : 1 ≤ j₀) (hj₀T : j₀ ≤ T) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (8 * R * ((2 : ℝ) ^ T)⁻¹)) (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ 3 * exp (C * 2 ^ ((j₀ : ℝ) * V)) * T +
        hullSmallFineConst C V * 4 ^ T * 2 ^ (-((2 - V) * j₀)) := by
  classical
  choose! Fs hFs𝓕 hFscard hFsnet using hnet
  set β : ℝ := 1 - V / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  set cβ : ℝ := 1 - (2 : ℝ) ^ (-β) with hcβ
  have hq1 : (2 : ℝ) ^ (-β) < 1 := two_rpow_neg_lt_one hβ0
  have hcβ0 : 0 < cβ := by rw [hcβ]; linarith
  set m := T - j₀ with hmdef
  have hjm : j₀ + m = T := by omega
  have hjmR : (j₀ : ℝ) + m = T := by exact_mod_cast hjm
  let F' : ℕ → Finset (α → ℝ) := fun i => Fs (j₀ + i)
  let x : ℕ → ℝ := fun i => (2 : ℝ) ^ (2 * ((m : ℝ) - i) + β * i) / cβ
  have hx0 : ∀ i, 0 < x i := fun i => by positivity
  let k : ℕ → ℕ := fun i => if i = 0 then 4 ^ T else ⌈x (i - 1)⌉₊
  have hk : ∀ i, 1 ≤ k i := by
    intro i
    by_cases hi : i = 0
    · simp only [k, hi, ite_true]; exact Nat.one_le_pow _ _ (by norm_num)
    · simp only [k, hi, ite_false]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (hx0 _)).ne'
  have hk0 : k 0 = 4 ^ T := by simp [k]
  have hks : ∀ i, k (i + 1) = ⌈x i⌉₊ := fun i => by simp [k]
  let ρ : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (R * 2 ^ (-((j₀ + i : ℕ) : ℝ)))
  have hm' : ∀ i, ∀ f ∈ F' i, AEMeasurable f Q := fun i f hf =>
    hm f (hFs𝓕 (j₀ + i) (by omega) hf)
  have hD₀ : ∀ f ∈ F' 0, ∀ g ∈ F' 0, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal R := fun f hf g hg =>
    hdiam f (hFs𝓕 (j₀ + 0) (by omega) hf) g (hFs𝓕 (j₀ + 0) (by omega) hg)
  have hnet' : ∀ i, ∀ f ∈ F' (i + 1), ∃ g ∈ F' i, eLpNorm (f - g) 2 Q ≤ ρ i := fun i f hf =>
    hFsnet (j₀ + i) (by omega) f (hFs𝓕 (j₀ + (i + 1)) (by omega) hf)
  obtain ⟨N, hNcard, hN⟩ := exists_net_convexHull_chain_sq F' hm' hD₀ ρ hnet' k hk m
  have hFm : F' m = Fs T := by simp only [F']; rw [hjm]
  -- the squared error
  set e : ℝ := R * ((2 : ℝ) ^ T)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hS : ENNReal.ofReal ((k 0 : ℝ)⁻¹) * ENNReal.ofReal R ^ 2 +
      ∑ i ∈ Finset.range m, ENNReal.ofReal ((k (i + 1) : ℝ)⁻¹) * (2 * ρ i) ^ 2 ≤
      ENNReal.ofReal (3 * e) ^ 2 := by
    have hterm : ∀ i ∈ Finset.range m, ENNReal.ofReal ((k (i + 1) : ℝ)⁻¹) * (2 * ρ i) ^ 2 ≤
        ENNReal.ofReal (4 * R ^ 2 * cβ * 2 ^ (-(2 * (T : ℝ))) * ((2 : ℝ) ^ (-β)) ^ i) := by
      intro i hi
      simp only [ρ]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hkx : x i ≤ k (i + 1) := by rw [hks]; exact Nat.le_ceil _
      have hinv : ((k (i + 1) : ℕ) : ℝ)⁻¹ ≤ (x i)⁻¹ := inv_anti₀ (hx0 i) hkx
      have hid : (x i)⁻¹ * (2 * (R * 2 ^ (-((j₀ + i : ℕ) : ℝ)))) ^ 2 =
          4 * R ^ 2 * cβ * 2 ^ (-(2 * (T : ℝ))) * ((2 : ℝ) ^ (-β)) ^ i := by
        have e1 : (2 * (R * (2 : ℝ) ^ (-((j₀ + i : ℕ) : ℝ)))) ^ 2 =
            4 * R ^ 2 * 2 ^ (-(2 * ((j₀ + i : ℕ) : ℝ))) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-((j₀ + i : ℕ) : ℝ))) 2,
            ← Real.rpow_mul (by norm_num)]
          norm_num
          ring_nf
        have hexp : (2 : ℝ) ^ (-(2 * ((m : ℝ) - i) + β * i)) * 2 ^ (-(2 * ((j₀ + i : ℕ) : ℝ))) =
            2 ^ (-(2 * (T : ℝ))) * 2 ^ (-(β * i)) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1
          push_cast
          rw [← hjmR]
          ring
        simp only [x]
        rw [two_rpow_neg_pow, inv_div, e1, div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
        linear_combination (4 * R ^ 2 * cβ) * hexp
      calc (((k (i + 1) : ℕ) : ℝ))⁻¹ * (2 * (R * 2 ^ (-((j₀ + i : ℕ) : ℝ)))) ^ 2
          ≤ (x i)⁻¹ * (2 * (R * 2 ^ (-((j₀ + i : ℕ) : ℝ)))) ^ 2 := by gcongr
        _ = _ := hid
    refine (add_le_add_right (Finset.sum_le_sum hterm) _).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← ENNReal.ofReal_pow hR,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (Finset.sum_nonneg fun i _ => by positivity), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hk0, ← Finset.mul_sum]
    have hgeo := sum_range_pow_le (by positivity) hq1 m
    have hP : (0 : ℝ) ≤ 4 * R ^ 2 * cβ * 2 ^ (-(2 * (T : ℝ))) := by positivity
    have h4 : (((4 ^ T : ℕ) : ℝ))⁻¹ = 2 ^ (-(2 * (T : ℝ))) := by
      rw [two_rpow_neg_two_mul, inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    have hsum : 4 * R ^ 2 * cβ * 2 ^ (-(2 * (T : ℝ))) *
        ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (-β)) ^ i ≤ 4 * R ^ 2 * 2 ^ (-(2 * (T : ℝ))) := by
      calc _ ≤ 4 * R ^ 2 * cβ * 2 ^ (-(2 * (T : ℝ))) * (1 / (1 - (2 : ℝ) ^ (-β))) := by gcongr
        _ = 4 * R ^ 2 * 2 ^ (-(2 * (T : ℝ))) := by rw [← hcβ]; field_simp
    have h2Te : (2 : ℝ) ^ (-(2 * (T : ℝ))) * R ^ 2 = e ^ 2 := by
      rw [two_rpow_neg_two_mul, he]; ring
    nlinarith [sq_nonneg e]
  -- every member of the hull is within `4 e` of `N`
  have hnetF : ∀ h ∈ convexHull ℝ 𝓕, ∃ c ∈ N, eLpNorm (h - c) 2 Q ≤ ENNReal.ofReal (4 * e) := by
    intro h hh
    have hTnet : ∀ f ∈ 𝓕, ∃ g ∈ F' m, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal e := by
      intro f hf
      rw [hFm]
      obtain ⟨g, hg, hle⟩ := hFsnet T (by omega) f hf
      refine ⟨g, hg, hle.trans (le_of_eq ?_)⟩
      rw [two_rpow_neg_natCast]
    obtain ⟨h', hh', hle⟩ := exists_mem_convexHull_eLpNorm_sub_le (by norm_num) hTnet h hh
    obtain ⟨c, hc, hle'⟩ := hN h' hh'
    refine ⟨c, hc, ?_⟩
    have hle'' : eLpNorm (h' - c) 2 Q ≤ ENNReal.ofReal (3 * e) := by
      by_contra hlt
      exact absurd (hle'.trans hS)
        (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero (not_le.1 hlt)))
    calc eLpNorm (h - c) 2 Q = eLpNorm ((h - h') + (h' - c)) 2 Q := by congr 1; abel
      _ ≤ eLpNorm (h - h') 2 Q + eLpNorm (h' - c) 2 Q := eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal e + ENNReal.ofReal (3 * e) := add_le_add hle hle''
      _ = ENNReal.ofReal (4 * e) := by
          rw [← ENNReal.ofReal_add he0 (by positivity)]; ring_nf
  -- the count
  let n' : ℕ → ℕ := fun i => max 1 (F' i).card
  set M : ℕ := ∏ i ∈ Finset.range (m + 1), Nat.multichoose (n' i) (k i) with hMdef
  have hNM : N.card ≤ M := hNcard.trans (Finset.prod_le_prod fun i _ =>
    multichoose_mono_left (le_max_right _ _) _)
  refine ⟨M, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((lpPackingNumber_two_mul_le_card (by norm_num)
      hnetF).trans (by exact_mod_cast hNM))
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), he]
    ring_nf
  have hpos : ∀ i, 0 < Nat.multichoose (n' i) (k i) := fun i =>
    multichoose_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
  rw [hMdef, Nat.cast_prod, Real.log_prod fun i _ => by exact_mod_cast (hpos i).ne',
    Finset.sum_range_succ']
  have hn'card : ∀ i, ((n' i : ℕ) : ℝ) ≤ exp (C * 2 ^ (((j₀ + i : ℕ) : ℝ) * V)) := by
    intro i
    simp only [n']
    push_cast
    have h1 : (1 : ℝ) ≤ exp (C * 2 ^ (((j₀ : ℝ) + i) * V)) := Real.one_le_exp (by positivity)
    have h2 := hFscard (j₀ + i) (by omega)
    push_cast at h2
    exact max_le h1 h2
  -- the base level
  have hbase : log (Nat.multichoose (n' 0) (k 0)) ≤ 3 * exp (C * 2 ^ ((j₀ : ℝ) * V)) * T := by
    refine (log_multichoose_le_mul_log_succ _ _).trans ?_
    have hn0 := hn'card 0
    simp only [add_zero] at hn0
    have hlog : log (((k 0 : ℕ) : ℝ) + 1) ≤ 3 * T := by
      rw [hk0]
      have h8 : (((4 ^ T : ℕ) : ℝ) + 1) ≤ 8 ^ T := by
        push_cast
        have h2 : (2 : ℝ) ≤ 2 ^ T := by
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4 : (1 : ℝ) ≤ 4 ^ T := one_le_pow₀ (by norm_num)
        calc (4 : ℝ) ^ T + 1 ≤ 2 * 4 ^ T := by linarith
          _ ≤ 2 ^ T * 4 ^ T := by gcongr
          _ = 8 ^ T := by rw [← mul_pow]; norm_num
      calc log (((4 ^ T : ℕ) : ℝ) + 1) ≤ log ((8 : ℝ) ^ T) :=
            Real.log_le_log (by positivity) h8
        _ = T * (3 * log 2) := by
            rw [Real.log_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
        _ ≤ 3 * T := by
            have := Real.log_two_lt_d9
            have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
            nlinarith
    have hl0 : 0 ≤ log (((k 0 : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (k 0 : ℕ) := Nat.cast_nonneg _; linarith)
    calc ((n' 0 : ℕ) : ℝ) * log (((k 0 : ℕ) : ℝ) + 1)
        ≤ exp (C * 2 ^ ((j₀ : ℝ) * V)) * (3 * T) := by
          gcongr
      _ = 3 * exp (C * 2 ^ ((j₀ : ℝ) * V)) * T := by ring
  -- the fine levels
  set c0 : ℝ := 2 + C * 2 ^ V with hc0
  have hc00 : 0 ≤ c0 := by positivity
  set A : ℝ := (2 : ℝ) ^ (2 * (T : ℝ)) * 2 ^ (-((2 - V) * j₀)) with hA
  have hfine : ∀ i ∈ Finset.range m, log (Nat.multichoose (n' (i + 1)) (k (i + 1))) ≤
      c0 * (A * (((2 : ℝ) ^ (-β)) ^ i / cβ) + 2 ^ ((j₀ : ℝ) * V) * ((2 : ℝ) ^ V) ^ i) := by
    intro i hi
    have hn1 : 1 ≤ n' (i + 1) := le_max_left _ _
    refine (log_multichoose_le_mul_two_add_log hn1 (hk _)).trans ?_
    have hlogn : log (n' (i + 1)) ≤ C * 2 ^ (((j₀ + (i + 1) : ℕ) : ℝ) * V) := by
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hn1)]
      exact hn'card (i + 1)
    have hpowi : (2 : ℝ) ^ (((j₀ + (i + 1) : ℕ) : ℝ) * V) =
        2 ^ V * 2 ^ (((j₀ + i : ℕ) : ℝ) * V) := by
      rw [← Real.rpow_add (by norm_num)]; push_cast; ring_nf
    have hge1 : (1 : ℝ) ≤ 2 ^ (((j₀ + i : ℕ) : ℝ) * V) := Real.one_le_rpow (by norm_num)
      (by positivity)
    have hcost : 2 + log (n' (i + 1)) ≤ c0 * 2 ^ (((j₀ + i : ℕ) : ℝ) * V) := by
      rw [hc0]
      have : 0 ≤ C * 2 ^ V := by positivity
      nlinarith [hlogn, hpowi]
    have hkx : ((k (i + 1) : ℕ) : ℝ) ≤ x i + 1 := by
      rw [hks]; exact (Nat.ceil_lt_add_one (hx0 i).le).le
    have hxid : x i * 2 ^ (((j₀ + i : ℕ) : ℝ) * V) = A * (((2 : ℝ) ^ (-β)) ^ i / cβ) := by
      simp only [x, hA]
      rw [two_rpow_neg_pow, div_mul_eq_mul_div, ← Real.rpow_add (by norm_num), mul_div_assoc',
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 2
      push_cast
      rw [← hjmR, hβ]
      ring
    have hgeo_id : (2 : ℝ) ^ (((j₀ + i : ℕ) : ℝ) * V) = 2 ^ ((j₀ : ℝ) * V) * ((2 : ℝ) ^ V) ^ i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      push_cast; ring_nf
    have hlog0 : 0 ≤ 2 + log (n' (i + 1)) := by
      have : 0 ≤ log (n' (i + 1)) := Real.log_nonneg (by exact_mod_cast hn1)
      linarith
    calc ((k (i + 1) : ℕ) : ℝ) * (2 + log (n' (i + 1)))
        ≤ (x i + 1) * (c0 * 2 ^ (((j₀ + i : ℕ) : ℝ) * V)) := by gcongr
      _ = c0 * (x i * 2 ^ (((j₀ + i : ℕ) : ℝ) * V) + 2 ^ (((j₀ + i : ℕ) : ℝ) * V)) := by ring
      _ = _ := by rw [hxid, hgeo_id]
  -- summing the fine levels
  have h2V : 1 < (2 : ℝ) ^ V := Real.one_lt_rpow (by norm_num) hV0
  have hgeo1 : ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (-β)) ^ i ≤ 1 / cβ := by
    rw [hcβ]; exact sum_range_pow_le (by positivity) hq1 m
  have hgeo2 : ∑ i ∈ Finset.range m, ((2 : ℝ) ^ V) ^ i ≤ ((2 : ℝ) ^ V) ^ m / ((2 : ℝ) ^ V - 1) := by
    rw [geom_sum_eq h2V.ne' m]
    gcongr
    linarith
  have hTV : 2 ^ ((j₀ : ℝ) * V) * ((2 : ℝ) ^ V) ^ m ≤ A := by
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hj : (j₀ : ℝ) ≤ T := by exact_mod_cast hj₀T
    rw [← hjmR]
    nlinarith
  have hA0 : 0 ≤ A := by positivity
  have h4A : A = 4 ^ T * 2 ^ (-((2 - V) * j₀)) := by
    rw [hA, show 2 * (T : ℝ) = ((2 * T : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul]; norm_num
  have hsumfine : ∑ i ∈ Finset.range m,
      c0 * (A * (((2 : ℝ) ^ (-β)) ^ i / cβ) + 2 ^ ((j₀ : ℝ) * V) * ((2 : ℝ) ^ V) ^ i) ≤
      hullSmallFineConst C V * 4 ^ T * 2 ^ (-((2 - V) * j₀)) := by
    calc ∑ i ∈ Finset.range m,
          c0 * (A * (((2 : ℝ) ^ (-β)) ^ i / cβ) + 2 ^ ((j₀ : ℝ) * V) * ((2 : ℝ) ^ V) ^ i)
        = c0 * (A / cβ * ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (-β)) ^ i +
            2 ^ ((j₀ : ℝ) * V) * ∑ i ∈ Finset.range m, ((2 : ℝ) ^ V) ^ i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ c0 * (A / cβ * (1 / cβ) +
            2 ^ ((j₀ : ℝ) * V) * (((2 : ℝ) ^ V) ^ m / ((2 : ℝ) ^ V - 1))) := by
          gcongr
      _ ≤ c0 * (A / cβ * (1 / cβ) + A / ((2 : ℝ) ^ V - 1)) := by
          gcongr
          rw [← mul_div_assoc]
          gcongr
      _ = hullSmallFineConst C V * 4 ^ T * 2 ^ (-((2 - V) * j₀)) := by
          rw [hullSmallFineConst, ← hc0, ← hβ, ← hcβ, h4A]
          field_simp
  calc ∑ i ∈ Finset.range m, log (Nat.multichoose (n' (i + 1)) (k (i + 1))) +
        log (Nat.multichoose (n' 0) (k 0))
      ≤ ∑ i ∈ Finset.range m,
          c0 * (A * (((2 : ℝ) ^ (-β)) ^ i / cβ) + 2 ^ ((j₀ : ℝ) * V) * ((2 : ℝ) ^ V) ^ i) +
        3 * exp (C * 2 ^ ((j₀ : ℝ) * V)) * T := add_le_add (Finset.sum_le_sum hfine) hbase
    _ ≤ hullSmallFineConst C V * 4 ^ T * 2 ^ (-((2 - V) * j₀)) +
        3 * exp (C * 2 ^ ((j₀ : ℝ) * V)) * T := add_le_add hsumfine le_rfl
    _ = _ := by ring

/-- The fine-level constant `hullSmallFineConst C V` is nonnegative for `C ≥ 0` and `V > 0`. -/
theorem hullSmallFineConst_nonneg {C V : ℝ} (hC : 0 ≤ C) (hV0 : 0 < V) :
    0 ≤ hullSmallFineConst C V := by
  have h2V : 1 < (2 : ℝ) ^ V := Real.one_lt_rpow (by norm_num) hV0
  have h1 : 0 ≤ 1 / ((2 : ℝ) ^ V - 1) := by
    have : 0 < (2 : ℝ) ^ V - 1 := by linarith
    positivity
  unfold hullSmallFineConst
  positivity

/-- The entropy constant `K` of Theorem 2.6.13 for `0 < V < 2` in the library's nets form
(`convexHull_lpPackingNumber_le_of_entropy_small_sharp`): a constant depending on `C` and `V`
only, chosen by `exists_hull_base_level` (it is not explicit, because the base level trades an
exponential against a power of `log 1/ε`). It is `0` outside `C ≥ 0`, `0 < V < 2`. -/
noncomputable def hullSmallSharpConst (C V : ℝ) : ℝ :=
  if h : 0 ≤ C ∧ 0 < V ∧ V < 2 then
    Classical.choose (exists_hull_base_level (c₁ := 3) (c₂ := hullSmallFineConst C V) h.1 h.2.1
      h.2.2 (by norm_num) (hullSmallFineConst_nonneg h.1 h.2.1))
  else 0

/-- The defining property of `hullSmallSharpConst C V` (for `C ≥ 0`, `0 < V < 2`): it is
nonnegative, and for every `T ≥ 1` some base level `1 ≤ j₀ ≤ T` has
`3 e^{C 2^{j₀V}} T + c₂ 4^T 2^{−(2−V) j₀} ≤ K 4^T T^{1−2/V}`, `c₂ = hullSmallFineConst C V`, which
bounds the cost in `convexHull_lpPackingNumber_le_of_entropy_small_base`. -/
theorem hullSmallSharpConst_spec {C V : ℝ} (hC : 0 ≤ C) (hV0 : 0 < V) (hV2 : V < 2) :
    0 ≤ hullSmallSharpConst C V ∧ ∀ T : ℕ, 1 ≤ T → ∃ j₀ : ℕ, 1 ≤ j₀ ∧ j₀ ≤ T ∧
      3 * exp (C * 2 ^ ((j₀ : ℝ) * V)) * T +
          hullSmallFineConst C V * 4 ^ T * 2 ^ (-((2 - V) * j₀)) ≤
        hullSmallSharpConst C V * 4 ^ T * (T : ℝ) ^ (-(2 / V - 1)) := by
  have h : 0 ≤ C ∧ 0 < V ∧ V < 2 := ⟨hC, hV0, hV2⟩
  rw [hullSmallSharpConst, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec (exists_hull_base_level (c₁ := 3) (c₂ := hullSmallFineConst C V)
    h.1 h.2.1 h.2.2 (by norm_num) (hullSmallFineConst_nonneg h.1 h.2.1))

/-- **Theorem 2.6.13 for `0 < V < 2`, `ε` form, nets (library's).** Under the hypotheses of
`convexHull_lpPackingNumber_le_of_entropy_two` with `0 < V < 2`, for `0 < ε ≤ 1/2`,
`log D(εR, conv 𝓕, L₂(Q)) ≤ K (1/ε)² (log 1/ε)^{1−2/V}` with `K = 256 hullSmallSharpConst C V`,
depending on `C` and `V` only. -/
theorem convexHull_lpPackingNumber_le_of_entropy_small_sharp {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {R C V : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hV0 : 0 < V)
    (hV2 : V < 2)
    (hdiam : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal R)
    (hnet : ∀ j : ℕ, 1 ≤ j → ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧
      (F.card : ℝ) ≤ exp (C * 2 ^ ((j : ℝ) * V)) ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ))))
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (ε * R)) (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ 256 * hullSmallSharpConst C V * (1 / ε) ^ 2 * log (1 / ε) ^ (1 - 2 / V) := by
  have h8 : (1 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h8 (by norm_num : (1 : ℝ) < 2)
  set T := n + 1 with hTdef
  have hT1 : 1 ≤ T := by omega
  obtain ⟨hK0, hK⟩ := hullSmallSharpConst_spec hC hV0 hV2
  obtain ⟨j₀, hj₀, hj₀T, hcost⟩ := hK T hT1
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le_of_entropy_small_base hm hR hC hV0 hV2
    hdiam hnet hj₀ hj₀T
  refine ⟨M, (lpPackingNumber_anti (ENNReal.ofReal_le_ofReal ?_)).trans hM,
    hlog.trans (hcost.trans ?_)⟩
  · have h2T : 8 / ε < 2 ^ T := hn2
    have h2Tpos : (0 : ℝ) < 2 ^ T := by positivity
    have : 8 * ((2 : ℝ) ^ T)⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ h2Tpos]
      rw [div_lt_iff₀ hε] at h2T
      linarith
    calc 8 * R * ((2 : ℝ) ^ T)⁻¹ = (8 * ((2 : ℝ) ^ T)⁻¹) * R := by ring
      _ ≤ ε * R := mul_le_mul_of_nonneg_right this hR
  · -- `4^T ≤ 256 (1/ε)²` and `T ≥ log (1/ε)`
    have h4T : (4 : ℝ) ^ T ≤ 256 * (1 / ε) ^ 2 := by
      have h2n : (2 : ℝ) ^ T ≤ 16 * (1 / ε) := by
        rw [hTdef, pow_succ]
        calc (2 : ℝ) ^ n * 2 ≤ 8 / ε * 2 := by gcongr
          _ = 16 * (1 / ε) := by ring
      calc (4 : ℝ) ^ T = ((2 : ℝ) ^ T) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (16 * (1 / ε)) ^ 2 := by gcongr
        _ = 256 * (1 / ε) ^ 2 := by ring
    have hL2 : log 2 ≤ log (1 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
    have hL0 : 0 < log (1 / ε) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL2
    have hTL : log (1 / ε) ≤ T := by
      have h1 : log (8 / ε) < T * log 2 := by
        rw [← Real.log_pow]
        exact Real.log_lt_log (by positivity) (by exact_mod_cast hn2)
      have h2 : log (1 / ε) ≤ log (8 / ε) :=
        Real.log_le_log (by positivity) (by gcongr; norm_num)
      have h3 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      nlinarith
    have hTq : (T : ℝ) ^ (-(2 / V - 1)) ≤ log (1 / ε) ^ (1 - 2 / V) := by
      rw [show (1 : ℝ) - 2 / V = -(2 / V - 1) by ring]
      refine Real.rpow_le_rpow_of_nonpos hL0 hTL ?_
      have : 1 ≤ 2 / V := by rw [le_div_iff₀ hV0]; linarith
      linarith
    have hpos : 0 ≤ (T : ℝ) ^ (-(2 / V - 1)) := by positivity
    calc hullSmallSharpConst C V * 4 ^ T * (T : ℝ) ^ (-(2 / V - 1))
        ≤ hullSmallSharpConst C V * (256 * (1 / ε) ^ 2) * log (1 / ε) ^ (1 - 2 / V) := by
          gcongr
      _ = _ := by ring

/-- Theorem 2.6.13 for `0 < V < 2` for `0 < ε ≤ 1/2`, with `K = 1024 hullSmallSharpConst (C + 2) V`
(see `sconv_lpPackingNumber_le_of_polyEntropy_small_sharp` for all `0 < ε < 1`). -/
theorem sconv_lpPackingNumber_le_of_polyEntropy_small_sharp_of_le_half {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ} (hF : MemLp F 2 Q)
    (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ} (hC : 0 ≤ C) (hV0 : 0 < V) (hV2 : V < 2)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ,
      lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) 𝓕 ≤ N ∧
        log N ≤ C * ε ^ (-V))
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) (sconv 𝓕) ≤ M ∧
      log M ≤ 1024 * hullSmallSharpConst (C + 2) V * (1 / ε) ^ 2 * log (1 / ε) ^ (1 - 2 / V) := by
  classical
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hFn : MemLp (fun x => ‖F x‖) 2 Q := hF.norm
  have hnorm : eLpNorm (fun x => ‖F x‖) 2 Q = eLpNorm F 2 Q :=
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
  set L := (eLpNorm F 2 Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  rw [hnorm] at hdiam hnet
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le_of_entropy_small_sharp hm' (R := 2 * L)
    (by positivity) (by linarith) hV0 hV2 hdiam hnet (ε := ε / 2) (by positivity) (by linarith)
  refine ⟨M, ?_, hlog.trans ?_⟩
  · refine (lpPackingNumber_mono (sconv_subset_convexHull 𝓕)).trans (le_of_eq_of_le ?_ hM)
    congr 2; ring
  · have hK : 0 ≤ hullSmallSharpConst (C + 2) V := (hullSmallSharpConst_spec (by linarith)
      hV0 hV2).1
    have hL2 : log 2 ≤ log (1 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
    have hL0' : 0 < log (1 / ε) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL2
    have h1 : log (1 / ε) ≤ log (1 / (ε / 2)) :=
      Real.log_le_log (by positivity) (by
        rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp]
        have : 0 < 1 / ε := by positivity
        linarith)
    have hexp : 1 - 2 / V ≤ 0 := by
      have : 1 ≤ 2 / V := by rw [le_div_iff₀ hV0]; linarith
      linarith
    have hpow : log (1 / (ε / 2)) ^ (1 - 2 / V) ≤ log (1 / ε) ^ (1 - 2 / V) :=
      Real.rpow_le_rpow_of_nonpos hL0' h1 hexp
    rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp] at hpow ⊢
    have hpos : 0 ≤ log (2 * (1 / ε)) ^ (1 - 2 / V) := by
      have : 0 ≤ log (2 * (1 / ε)) := by
        rw [← show 1 / (ε / 2) = 2 * (1 / ε) by field_simp]; linarith
      positivity
    calc 256 * hullSmallSharpConst (C + 2) V * (2 * (1 / ε)) ^ 2 * log (2 * (1 / ε)) ^ (1 - 2 / V)
        ≤ 256 * hullSmallSharpConst (C + 2) V * (2 * (1 / ε)) ^ 2 * log (1 / ε) ^ (1 - 2 / V) := by
          gcongr
      _ = 1024 * hullSmallSharpConst (C + 2) V * (1 / ε) ^ 2 * log (1 / ε) ^ (1 - 2 / V) := by
          ring

/-- **Theorem 2.6.13 for `0 < V < 2`** (van der Vaart and Wellner 2023, pp. 210–211, first case;
the book cites Carl, Kyrezi and Pajor (1999) and gives no proof). Let `𝓕` be a class of
a.e.-measurable functions with envelope `F ∈ L₂(Q)` (`|f| ≤ F`) such that, for `0 < ε < 1`,
`log D(ε‖F‖_{Q,2}, 𝓕, L₂(Q)) ≤ C ε^{−V}` (packing numbers; stated as a natural bound `N` with
`log N ≤ C ε^{−V}`), `C ≥ 0`, `0 < V < 2`. Then for `0 < ε < 1`,
`log D(ε‖F‖_{Q,2}, sconv 𝓕, L₂(Q)) ≤ K (1/ε)² (log 1/ε)^{1−2/V}` with
`K = 4096 hullSmallSharpConst (C + 2) V`, depending on `C` and `V` only: the book's statement
with its exponents.

Deviations: packing numbers in hypothesis and conclusion; `Q` any measure; `F ∈ L₂(Q)` and
a.e.-measurable members in place of a measurable envelope with `QF² < ∞`; `K` is not explicit
(`hullSmallSharpConst`). The proof is the library's: chaining with the stratified Maurey lemma
from a coarse base level `j₀` with `2^{j₀V} ≍ log 1/ε`
(`convexHull_lpPackingNumber_le_of_entropy_small_base`). -/
theorem sconv_lpPackingNumber_le_of_polyEntropy_small_sharp {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ} (hF : MemLp F 2 Q)
    (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ} (hC : 0 ≤ C) (hV0 : 0 < V) (hV2 : V < 2)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ,
      lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) 𝓕 ≤ N ∧
        log N ≤ C * ε ^ (-V))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) (sconv 𝓕) ≤ M ∧
      log M ≤ 4096 * hullSmallSharpConst (C + 2) V * (1 / ε) ^ 2 * log (1 / ε) ^ (1 - 2 / V) := by
  have hK : 0 ≤ hullSmallSharpConst (C + 2) V :=
    (hullSmallSharpConst_spec (by linarith) hV0 hV2).1
  have hexp : 1 - 2 / V ≤ 0 := by
    have : 1 ≤ 2 / V := by rw [le_div_iff₀ hV0]; linarith
    linarith
  have hL0 : 0 < log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  rcases le_or_gt ε (1 / 2) with h | h
  · obtain ⟨M, hM, hlog⟩ := sconv_lpPackingNumber_le_of_polyEntropy_small_sharp_of_le_half hm hF
      henv hC hV0 hV2 hpack hε h
    refine ⟨M, hM, hlog.trans ?_⟩
    have : 0 ≤ hullSmallSharpConst (C + 2) V * (1 / ε) ^ 2 * log (1 / ε) ^ (1 - 2 / V) := by
      positivity
    nlinarith
  · obtain ⟨M, hM, hlog⟩ := sconv_lpPackingNumber_le_of_polyEntropy_small_sharp_of_le_half hm hF
      henv hC hV0 hV2 hpack (ε := 1 / 2) (by norm_num) le_rfl
    refine ⟨M, (lpPackingNumber_anti (ENNReal.ofReal_le_ofReal ?_)).trans hM, hlog.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right h.le ENNReal.toReal_nonneg
    · have hle : log (1 / ε) ≤ log (1 / (1 / 2)) :=
        Real.log_le_log (by positivity) (by
          rw [div_le_div_iff₀ hε (by norm_num)]; linarith)
      have hpow : log (1 / (1 / 2)) ^ (1 - 2 / V) ≤ log (1 / ε) ^ (1 - 2 / V) :=
        Real.rpow_le_rpow_of_nonpos hL0 hle hexp
      have hε2 : (1 : ℝ) ≤ (1 / ε) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ hε]; linarith)
      have hp0 : 0 ≤ log (1 / (1 / 2) : ℝ) ^ (1 - 2 / V) := by
        have : 0 ≤ log (1 / (1 / 2) : ℝ) := Real.log_nonneg (by norm_num)
        positivity
      calc 1024 * hullSmallSharpConst (C + 2) V * (1 / (1 / 2)) ^ 2 *
            log (1 / (1 / 2)) ^ (1 - 2 / V)
          = 4096 * hullSmallSharpConst (C + 2) V * (1 * log (1 / (1 / 2)) ^ (1 - 2 / V)) := by
            rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]; ring
        _ ≤ 4096 * hullSmallSharpConst (C + 2) V * ((1 / ε) ^ 2 * log (1 / ε) ^ (1 - 2 / V)) := by
            gcongr
        _ = _ := by ring

/-- **Non-vacuity of Theorem 2.6.13 (`0 < V < 2`, book's exponent).** In `L₂(Q)`, `Q` a
probability measure, the class `{0, 1}` of two constants with envelope `1` satisfies the entropy
hypothesis with `C = 1` and `V = 1` (`log 2 ≤ ε^{−1}`), and the conclusion bounds the entropy of
the infinite class `sconv {0, 1}` (the constants in `[−1, 1]`). This finite class does not
exercise the polynomial-entropy regime (its entropy is bounded); it only shows that the
hypotheses can hold with a nontrivial conclusion. -/
example [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ M : ℕ, lpPackingNumber 2 Q
        (ENNReal.ofReal (ε * (eLpNorm (fun _ : α => (1 : ℝ)) 2 Q).toReal))
        (sconv ({0, fun _ => 1} : Set (α → ℝ))) ≤ M ∧
      log M ≤ 4096 * hullSmallSharpConst (1 + 2) 1 * (1 / ε) ^ 2 *
        log (1 / ε) ^ (1 - 2 / 1 : ℝ) := by
  classical
  refine sconv_lpPackingNumber_le_of_polyEntropy_small_sharp (V := 1) (C := 1)
    (fun f hf => by
      rcases hf with rfl | rfl
      · exact aemeasurable_const
      · exact aemeasurable_const)
    (memLp_const 1) (fun f hf x => by rcases hf with rfl | rfl <;> simp) zero_le_one
    one_pos (by norm_num) (fun ε' hε' hε'1 => ⟨2, ?_, ?_⟩) hε hε1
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
