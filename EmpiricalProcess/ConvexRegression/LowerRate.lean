/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.LowerBound
import EmpiricalProcess.ConvexRegression.Parallelepiped

/-!
# Kur, Gao, Guntuboyina and Sen (2024): Theorem 3.4 in rate form, given (48)

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, Theorem 3.4 (p. 2801,
display (22)): for `d ≥ 5`, a convex body `Ω` satisfying (3) and the grid design of Section 2.2,
every unrestricted convex least squares estimator has
`sup_{f ∈ C^L_L(Ω)} E_f ℓ²_{Pₙ}(f̂ₙ(C(Ω)), f) ≥ c_d σ L n^{−2/d} (log n)^{−4(d+1)/d}` for
`n ≥ C_{d,σ/L}`. The paper derives it from Theorem 3.6 (p. 2802) at `k ≍ √n σ^{−d/4}`; the
lower bound of Theorem 3.6 combines the entropy bound (48) (p. 2807) with Lemma 4.9.

This file carries out the bookkeeping from the non-asymptotic lower bound
(`ofReal_le_fixedDesignRisk_of_hasLocalEntropy` with the slope of Lemma 4.9) to the rate
form (22), with every constant and the threshold explicit. The entropy bound (48) at the
piecewise affine functions `f̃ₘ = gridTangentMax d m` (a form of Lemma 3.2) is the only
hypothesis.

## Main results

* `pow_div_le_card_of_isGridDesign`: if `Ω ⊇ r B_d` then the grid design `δℤ^d ∩ Ω` has at least
  `(r/(√d δ))^d` points: the lower half of the volumetric bound (16) (p. 2799), for every
  `δ > 0` (no smallness condition).
* `HasLocalEntropy.const_mul_convexClass`, `lowerSlope_mul_le_expectedLocalSup_const_mul`: the
  entropy bound and Lemma 4.9 transported to `c f` (`c > 0`), with the same slope.
* `ofReal_le_sup_fixedDesignRisk_of_localEntropy`: **the rate form of Theorem 3.4 given (48)**: for
  `d ≥ 5`, convex `Ω` with `r B_d ⊆ Ω ⊆ B_d`, any `δ > 0`, any least squares selection, and
  `n ≥ affineLowerThreshold d r (σ/L)`, if for every `m ≥ 1`
  `log N(ε, {f ∈ C(Ω) : ℓ_{Pₙ}(f, f̃ₘ) ≤ t}, ℓ_{Pₙ}) ≤ C₀ (2m+1)^d (log n)^h (t/ε)^{d/2}`
  (`0 < ε ≤ t`), then
  `sup_{f ∈ C^L_L(Ω)} E_f ℓ²_{Pₙ}(f̂, f) ≥ c σ L n^{−2/d} (log n)^{−4h/d}` with the explicit
  `c = affineLowerConst d r C₀ > 0`.
* `riskLowerBoundAffine_of_localEntropy`: the statement `RiskLowerBoundAffine` of
  `ConvexRegression/Basic.lean` follows from such an entropy bound with `h = d + 1` for `n ≥ 3`,
  uniform over the domains of Theorem 3.4.
* Non-vacuity: the cube `[−1/3, 1/3]^5` with `2201^5` grid points, the crude entropy bound
  `hasLocalEntropy_of_pos` and a least squares selection discharge every hypothesis, and the
  conclusion is a strictly positive lower bound on the supremum risk. The crude constant
  `C₀ = n (1 + log(√n + 2))` grows with `n`, so with it the bound decays like `n^{−6/d}`, not at
  the rate of (22): the example checks the consistency of the hypotheses only.

## Relation to the paper, and deviations

* **The function.** The paper's `f̃ₖ` (Lemma 3.2) interpolates `‖·‖²` on a triangulation; here
  `f̃ₘ = gridTangentMax d m` (maximum of the tangent planes of `‖·‖²` at the points of
  `m⁻¹ℤ^d ∩ [−1, 1]^d`, `gridTangentMax_spec`), rescaled by `L/(1 + d)` to lie in `C^L_L(Ω)`.
  The choice `m ≍ (L/σ)^{1/4} n^{1/(2d)}` is the paper's `k ≍ √n (σ/L)^{−d/4}`.
* **The hypothesis.** The entropy bound (48) at `f̃ₘ` is not proved. The pieces of `f̃ₘ` are the
  cubes of side `1/m` intersected with `Ω`; for `Ω` of the form (14) with `F` slabs, each is an
  intersection of `d + F` slabs, so the paper's (48) (as stated, with `h = d + F`) would give
  the hypothesis with exponent `h = d + F` and `C₀ = max(1, c_d^{d+F})` (this membership of
  `f̃ₘ` in `𝔆_{k,d+F}(Ω)` is not formalized), hence the conclusion `(log n)^{−4(d+F)/d}`; the
  paper's exponent `4(d + 1)/d` corresponds to simplicial pieces (`h = d + 1`). A normalized
  body (3) of the form (14) has `F ≥ d` (a slab domain with `F < d` slabs contains a line,
  `not_isNormalizedBody_of_isSlabDomain`), so here `h = d + F ≥ 2d`. The paper derives (48)
  (Supplement Section C.6) from Theorem 4.11, whose proof (Section C.7, p. 38) has a gap at the
  boundary step for irrational facet normals (recorded in
  `ConvexRegression/IrrationalFacet.lean`), so (48) is not entered as a cited fact.
  `riskLowerBoundAffine_of_localEntropy` is an implication only.
* **The grid spacing.** Only the lower count of (16) is used (`δ ≥ (r/√d) n^{−1/d}`); no upper
  bound `δ ≤ κ_d` on the spacing and no slab form (14) is needed; `Ω` need not be closed.
* **The constant.** `c` depends on `d`, `r` and the entropy constant `C₀` only; the threshold
  depends on `d`, `r` and `σ/L` only, as in (22).
-/

namespace EmpiricalProcess.ConvexRegression

open Set Real

/-! ### Scaling -/

section Scaling

variable {𝒳 : Type*} {n : ℕ}

/-- `ℓ_{Pₙ}(c f, c g) = |c| ℓ_{Pₙ}(f, g)`. -/
theorem empNorm_const_mul (x : Fin n → 𝒳) (c : ℝ) (f g : 𝒳 → ℝ) :
    empNorm x (fun y => c * f y) (fun y => c * g y) = |c| * empNorm x f g := by
  unfold empNorm empSq
  rw [show ∑ i, (c * f (x i) - c * g (x i)) ^ 2 = c ^ 2 * ∑ i, (f (x i) - g (x i)) ^ 2 by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring, mul_left_comm,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `HasLocalEntropy` is monotone in the constant `A`. -/
theorem HasLocalEntropy.of_le_const {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ : 𝒳 → ℝ}
    {t s A A' α : ℝ} (h : HasLocalEntropy F x f₀ t s A α) (hAA' : A ≤ A') (hs : 0 ≤ s) :
    HasLocalEntropy F x f₀ t s A' α := by
  intro ε hε hεs
  obtain ⟨S, hS, hcard⟩ := h ε hε hεs
  exact ⟨S, hS, hcard.trans (mul_le_mul_of_nonneg_right hAA'
    (Real.rpow_nonneg (div_nonneg hs hε.le) _))⟩

end Scaling

section ConeScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E} {n : ℕ}
  {x : Fin n → E} {f : E → ℝ}

private theorem const_mul_mem_convexClass {g : E → ℝ} (hg : g ∈ convexClass Ω) {c : ℝ}
    (hc : 0 ≤ c) : (fun y => c * g y) ∈ convexClass Ω :=
  (hg.smul hc : ConvexOn ℝ Ω (c • g))

/-- **(48) for a positive multiple**: since `C(Ω)` is a cone, a local entropy bound at `f` with
`s = t` transfers to `c f` (`c > 0`) at radius `c t`, with the same constant. -/
theorem HasLocalEntropy.const_mul_convexClass {t A α c : ℝ}
    (h : HasLocalEntropy (convexClass Ω) x f t t A α) (hc : 0 < c) :
    HasLocalEntropy (convexClass Ω) x (fun y => c * f y) (c * t) (c * t) A α := by
  classical
  intro ε hε hεs
  obtain ⟨S, hS, hcard⟩ := h (ε / c) (div_pos hε hc)
    ((div_le_iff₀ hc).2 (by linarith [mul_comm c t]))
  refine ⟨S.image fun g y => c * g y, fun g hg hgt => ?_, ?_⟩
  · have hg' : (fun y => c⁻¹ * g y) ∈ convexClass Ω :=
      const_mul_mem_convexClass hg (inv_nonneg.2 hc.le)
    have hgc : g = fun y => c * (c⁻¹ * g y) := funext fun y => by field_simp
    have h1 : empNorm x (fun y => c⁻¹ * g y) f ≤ t := by
      rw [hgc, empNorm_const_mul, abs_of_pos hc] at hgt
      nlinarith [empNorm_nonneg x (fun y => c⁻¹ * g y) f]
    obtain ⟨c', hc', hgc'⟩ := hS _ hg' h1
    refine ⟨fun y => c * c' y, Finset.mem_image_of_mem _ hc', ?_⟩
    rw [hgc, empNorm_const_mul, abs_of_pos hc]
    rw [le_div_iff₀ hc] at hgc'
    linarith
  · rw [Finset.card_image_of_injective _ fun g g' hgg' => funext fun y =>
      mul_left_cancel₀ hc.ne' (congrFun hgg' y)]
    refine hcard.trans_eq ?_
    congr 2
    field_simp

/-- **Lemma 4.9 for a positive multiple** (Kur, Gao, Guntuboyina and Sen (2024), p. 2808,
display (50)): with the hypotheses of `mul_le_expectedLocalSup_convexClass` and `c > 0`,
`G_{c f}(t, C(Ω)) ≥ b t` for `0 ≤ t ≤ c (ρ + a)`, with the same slope
`b = a σ √(2/π)/(2(ρ + a))` (`lowerSlope σ a ρ`). -/
theorem lowerSlope_mul_le_expectedLocalSup_const_mul (hΩ : Convex ℝ Ω) (hn : 0 < n)
    {σ a ρ : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2)
    (hf : f ∈ convexClass Ω) (hρ : empNorm x f (fun y => ‖y‖ ^ 2) ≤ ρ) {c : ℝ} (hc : 0 < c)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ c * (ρ + a)) :
    lowerSlope σ a ρ * t ≤ expectedLocalSup (convexClass Ω) x (fun y => c * f y) σ t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hρ0 : 0 ≤ ρ := (empNorm_nonneg _ _ _).trans hρ
  have hT : 0 < c * (ρ + a) := by positivity
  have hcf := const_mul_mem_convexClass hf hc.le
  have hG : c * a * (σ * √(2 / π)) / 2 ≤
      expectedLocalSup (convexClass Ω) x (fun y => c * f y) σ (c * (ρ + a)) := by
    refine mul_le_expectedLocalSup_of_signFlips hcf hn hσ (q := fun y => c * ‖y‖ ^ 2) hT.le
      fun θ => ⟨fun y => c * tangentMax x (fun i => a * (if θ i then 1 else 0)) y,
        const_mul_mem_convexClass (tangentMax_mem_convexClass hΩ x _) hc.le, ?_, fun i => ?_⟩
    · rw [empNorm_const_mul, abs_of_pos hc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      refine (empNorm_le_add x _ (fun y => ‖y‖ ^ 2) f).trans ?_
      rw [add_comm ρ a, empNorm_comm x (fun y => ‖y‖ ^ 2) f]
      refine add_le_add (empNorm_le_of_forall_abs_le ha.le fun i => ?_) hρ
      rw [tangentMax_signFlip_apply ha.le hsep θ i]
      split_ifs <;> simp [abs_of_pos ha, ha.le]
    · simp only
      rw [tangentMax_signFlip_apply ha.le hsep θ i]
      ring
  have h := div_mul_le_expectedLocalSup (x := x) (σ := σ) (convex_convexClass Ω) hcf ht htT
  refine le_trans ?_ h
  rw [lowerSlope]
  calc a * (σ * √(2 / π)) / (2 * (ρ + a)) * t
        = t / (c * (ρ + a)) * (c * a * (σ * √(2 / π)) / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (div_nonneg ht hT.le)

end ConeScaling

/-! ### The lower half of the volumetric bound (16) -/

section GridCount

/-- **The lower count of (16)** (Kur, Gao, Guntuboyina and Sen (2024), p. 2799; Supplement,
Lemma C.2, p. 32, which assumes `δ ≤ r/(10 d^{3/2})`; no such condition here): if
`Ω ⊇ r B_d` (`r ≥ 0`) and `x` enumerates `δℤ^d ∩ Ω` (`δ > 0`), then `n ≥ (r/(√d δ))^d`.
(The points `(k₁δ, …, k_dδ)` with `0 ≤ kᵢ ≤ ⌊r/(√d δ)⌋` lie in `r B_d`.) -/
theorem pow_div_le_card_of_isGridDesign {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hrΩ : Metric.closedBall 0 r ⊆ Ω)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign Ω δ x) :
    (r / (√d * δ)) ^ d ≤ n := by
  classical
  set K := ⌊r / (√d * δ)⌋₊ with hK
  set φ : (Fin d → Fin (K + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun k => WithLp.toLp 2 fun i => ((k i : ℕ) : ℝ) * δ with hφ
  have hKδ : √d * ((K : ℝ) * δ) ≤ r := by
    rcases (Real.sqrt_nonneg (d : ℝ)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact hr
    · have := Nat.floor_le (div_nonneg hr (mul_pos hpos hδ).le)
      rw [← hK, le_div_iff₀ (mul_pos hpos hδ)] at this
      linarith
  have hmem : ∀ k, φ k ∈ gridSet d δ ∩ Ω := by
    intro k
    refine ⟨fun i => ⟨((k i : ℕ) : ℤ), by simp [φ]⟩, hrΩ (mem_closedBall_zero_iff.2 ?_)⟩
    rw [EuclideanSpace.norm_eq]
    calc √(∑ i, ‖φ k i‖ ^ 2) ≤ √(∑ _i : Fin d, ((K : ℝ) * δ) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
          rw [Real.norm_eq_abs, sq_abs]
          have hki : ((k i : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 (k i).isLt
          exact pow_le_pow_left₀ (by simp [φ]; positivity)
            (by simpa [φ] using mul_le_mul_of_nonneg_right hki hδ.le) 2
      _ = √d * ((K : ℝ) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ r := hKδ
  have hφinj : Function.Injective φ := by
    intro k k' h
    funext i
    have := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h
    simp only [φ] at this
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hδ.ne' this)
  have hpre : ∀ k, ∃ i, x i = φ k := fun k => by
    rw [← Set.mem_range, hx.2]
    exact hmem k
  choose g hg using hpre
  have hginj : Function.Injective g := fun k k' h => hφinj (by rw [← hg k, ← hg k', h])
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  calc (r / (√d * δ)) ^ d ≤ ((K : ℝ) + 1) ^ d :=
        pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le d
    _ ≤ n := by exact_mod_cast hcard

end GridCount

/-! ### Theorem 3.4 in rate form -/

section Theorem34Rate

/-- The constant `c₂ = min(1/32, r²/(2d²))` of the lower bound `B ≥ c₂ √(σL) n^{−1/d}` on the
local supremum used for Theorem 3.4. -/
noncomputable def gridLowerConst (d : ℕ) (r : ℝ) : ℝ := min (1 / 32) (r ^ 2 / (2 * d ^ 2))

theorem gridLowerConst_pos {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    0 < gridLowerConst d r :=
  lt_min (by norm_num) (by positivity)

/-- The constant of the rate form of Theorem 3.4:
`c = c₂⁴/(128 · 72² · c_{d/2}² · (C₀^{2/d})²)`, `c₂ = gridLowerConst d r`, `c_{d/2}` the
chaining constant `entropyRateConst (d/2)`, `C₀` the constant of the entropy bound. -/
noncomputable def affineLowerConst (d : ℕ) (r C₀ : ℝ) : ℝ :=
  gridLowerConst d r ^ 4 /
    (128 * 72 ^ 2 * entropyRateConst (d / 2) ^ 2 * (C₀ ^ (2 / d : ℝ)) ^ 2)

theorem affineLowerConst_pos {d : ℕ} (hd : 5 ≤ d) {r : ℝ} (hr : 0 < r) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    0 < affineLowerConst d r C₀ := by
  have h1 := gridLowerConst_pos (by omega : 0 < d) hr
  have h5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 < entropyRateConst (d / 2) := entropyRateConst_pos (by linarith)
  have h3 : 0 < C₀ ^ (2 / d : ℝ) := Real.rpow_pos_of_pos hC₀ _
  unfold affineLowerConst
  positivity

/-- The threshold `C_{d,σ/L}` of Theorem 3.4, as a function of `τ = σ/L`:
`⌈max(3, (τ + 1)^d, (τ⁻¹ + 1)^d, (960 τ/c₂²)²)⌉`. -/
noncomputable def affineLowerThreshold (d : ℕ) (r τ : ℝ) : ℕ :=
  ⌈max 3 (max ((τ + 1) ^ d) (max ((τ⁻¹ + 1) ^ d) ((960 * τ / gridLowerConst d r ^ 2) ^ 2)))⌉₊

/-- `L/(1 + d) · f̃ₘ ∈ C^L_L(Ω)` for convex `Ω ⊆ B_d` and `L ≥ 0`. -/
theorem const_mul_gridTangentMax_mem {d m : ℕ} (hm : 0 < m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω) (hΩ1 : Ω ⊆ Metric.closedBall 0 1)
    {L : ℝ} (hL : 0 ≤ L) :
    (fun y => L / (1 + d) * gridTangentMax d m y) ∈ boundedLipschitzConvexClass Ω L L := by
  obtain ⟨⟨⟨hconv, hbd⟩, ⟨-, hlip⟩⟩, -⟩ := gridTangentMax_spec hm hΩ hΩ1
  have hd1 : (0 : ℝ) < 1 + d := by positivity
  have hlam : 0 ≤ L / (1 + d) := div_nonneg hL hd1.le
  have h2 : 2 * √(d : ℝ) ≤ 1 + d := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d), sq_nonneg (√(d : ℝ) - 1)]
  refine ⟨⟨const_mul_mem_convexClass hconv hlam, fun z hz => ?_⟩,
    ⟨const_mul_mem_convexClass hconv hlam, fun y hy z hz => ?_⟩⟩
  · rw [abs_mul, abs_of_nonneg hlam]
    calc L / (1 + d) * |gridTangentMax d m z| ≤ L / (1 + d) * (1 + d) :=
          mul_le_mul_of_nonneg_left (hbd z hz) hlam
      _ = L := by field_simp
  · rw [← mul_sub, abs_mul, abs_of_nonneg hlam]
    calc L / (1 + d) * |gridTangentMax d m y - gridTangentMax d m z|
        ≤ L / (1 + d) * (2 * √d * dist y z) := mul_le_mul_of_nonneg_left (hlip y hy z hz) hlam
      _ ≤ L / (1 + d) * ((1 + d) * dist y z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 dist_nonneg) hlam
      _ = L * dist y z := by field_simp

private theorem log_ge_one_of_three_le {n : ℕ} (hn : (3 : ℝ) ≤ n) : 1 ≤ Real.log n := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

/-- The number of pieces: for `0 < s ≤ p` some `m ≥ 1` has `p ≤ s m² ≤ 4p`. -/
private theorem exists_nat_sq_between {p s : ℝ} (hs : 0 < s) (hsp : s ≤ p) :
    ∃ m : ℕ, 0 < m ∧ p ≤ s * (m : ℝ) ^ 2 ∧ s * (m : ℝ) ^ 2 ≤ 4 * p := by
  set w := √(p / s) with hw
  have hw2 : w ^ 2 = p / s := Real.sq_sqrt (div_nonneg (hs.le.trans hsp) hs.le)
  have hw1 : 1 ≤ w := Real.one_le_sqrt.2 ((one_le_div hs).2 hsp)
  have hmw : w ≤ ⌈w⌉₊ := Nat.le_ceil w
  have hmw' : (⌈w⌉₊ : ℝ) ≤ 2 * w := by
    linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ w)]
  refine ⟨⌈w⌉₊, Nat.ceil_pos.2 (by linarith), ?_, ?_⟩
  · have : p / s ≤ (⌈w⌉₊ : ℝ) ^ 2 := hw2 ▸ pow_le_pow_left₀ (by linarith) hmw 2
    rwa [div_le_iff₀ hs, mul_comm] at this
  · have h4 : (⌈w⌉₊ : ℝ) ^ 2 ≤ 4 * w ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hmw' 2
      linarith [show (2 * w) ^ 2 = 4 * w ^ 2 by ring]
    rw [hw2] at h4
    have := mul_le_mul_of_nonneg_left h4 hs.le
    rwa [mul_left_comm, mul_div_cancel₀ _ hs.ne'] at this

/-- The scale `β = c₂ v/p` lies below both `L/(1 + d) · ρ` and the slope of Lemma 4.9. -/
private theorem beta_le_of_bounds {d r c₂ s p v σ L ρ δ : ℝ} (hd : 1 ≤ d)
    (hc₂0 : 0 < c₂) (hc₂1 : c₂ ≤ 1 / 32) (hc₂r : c₂ * (2 * d ^ 2) ≤ r ^ 2)
    (hp0 : 0 < p) (hv0 : 0 < v) (hL : 0 < L) (hσ : 0 < σ) (hLs : L * s = v) (hvs : v * s = σ)
    (hsp1 : 1 ≤ s * p) (hρ0 : 0 < ρ) (hR1 : ρ * (4 * p) ≤ d * s)
    (hR2 : d * s ≤ ρ * (16 * p)) (hδ : 0 < δ) (hδ2 : r ^ 2 ≤ d * δ ^ 2 * p ^ 2) :
    c₂ * v / p ≤ L / (1 + d) * ρ ∧ c₂ * v / p ≤ lowerSlope σ (δ ^ 2) ρ := by
  have hd0 : 0 < d := by linarith
  constructor
  · have h1 : d * v ≤ 16 * (L * (ρ * p)) := by
      have := mul_le_mul_of_nonneg_left hR2 hL.le
      rw [← mul_assoc, mul_comm L d, mul_assoc, hLs] at this
      linarith
    have key : c₂ * v * (1 + d) ≤ L * (ρ * p) := by
      have := mul_le_mul_of_nonneg_right hc₂1 (by positivity : (0 : ℝ) ≤ v * (1 + d))
      nlinarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp0 (by positivity)]
    have := mul_le_mul_of_nonneg_right key hp0.le
    linarith [show L * ρ * p = L * (ρ * p) by ring]
  · have hσp : v ≤ σ * p := by
      have := mul_le_mul_of_nonneg_left hsp1 hv0.le
      rw [← hvs]
      linarith [show v * (s * p) = v * s * p by ring]
    have hβσ : c₂ * v / p ≤ σ / 32 := by
      rw [div_le_iff₀ hp0]
      have := mul_le_mul_of_nonneg_right hc₂1 hv0.le
      linarith
    have hβρ : c₂ * v / p * ρ ≤ δ ^ 2 * σ / 8 := by
      have e1 : c₂ * v / p * ρ * p ^ 2 = c₂ * v * (ρ * p) := by field_simp
      have e2 : c₂ * v * (ρ * p) ≤ c₂ * d * σ / 4 := by
        have h1 : ρ * p ≤ d * s / 4 := by linarith
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c₂ * v)
        have e : c₂ * v * (d * s / 4) = c₂ * d * (v * s) / 4 := by ring
        rw [e, hvs] at this
        exact this
      have e3 : c₂ * d * σ / 4 ≤ δ ^ 2 * σ / 8 * p ^ 2 := by
        have h2 : 2 * c₂ * d ≤ δ ^ 2 * p ^ 2 := by
          have : d * (2 * c₂ * d) ≤ d * (δ ^ 2 * p ^ 2) := by nlinarith
          exact le_of_mul_le_mul_left this hd0
        have := mul_le_mul_of_nonneg_left h2 hσ.le
        nlinarith
      have hp2 : 0 < p ^ 2 := by positivity
      exact le_of_mul_le_mul_right (by linarith) hp2
    have hsq : (1 : ℝ) / 2 ≤ √(2 / π) := by
      rw [Real.le_sqrt' (by norm_num), le_div_iff₀ pi_pos]
      nlinarith [pi_lt_d2]
    rw [lowerSlope, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hβσ (sq_nonneg δ)
    have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ δ ^ 2 * σ)
    nlinarith

/-- The bound `(A/n)^{2/d} ≤ C₀^{2/d} (log n)^{2h/d} · 36/(s p)` for
`A = C₀ (2m + 1)^d (log n)^h`, `n = p^d` and `s m² ≤ 4 p`. -/
private theorem rpow_div_le_of_pieces {d m n : ℕ} (hd : 0 < d) (hm : 0 < m) {p s C₀ h : ℝ}
    (hp0 : 0 < p) (hs0 : 0 < s) (hpn : p ^ d = n) (hm2hi : s * (m : ℝ) ^ 2 ≤ 4 * p)
    (hC₀ : 0 < C₀) (hlog : 0 < Real.log n) :
    ((C₀ * (2 * (m : ℝ) + 1) ^ d * Real.log n ^ h) / n) ^ (1 / ((d : ℝ) / 2)) ≤
      C₀ ^ (2 / d : ℝ) * Real.log n ^ (2 * h / d) * (36 / (s * p)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hAn : (C₀ * (2 * (m : ℝ) + 1) ^ d * Real.log n ^ h) / n =
      (C₀ * Real.log n ^ h) * ((2 * m + 1) / p) ^ d := by
    rw [div_pow, hpn]
    ring
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hAn, one_div_div, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_natCast ((2 * m + 1) / p) d,
    ← Real.rpow_mul hlog.le, ← Real.rpow_mul (by positivity),
    show h * (2 / d) = 2 * h / d by ring,
    show (d : ℝ) * (2 / d) = ((2 : ℕ) : ℝ) by field_simp; norm_num, Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h9 : (2 * (m : ℝ) + 1) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right h9 (by positivity : (0 : ℝ) ≤ s * p)
  have h2 := mul_le_mul_of_nonneg_right hm2hi (by positivity : (0 : ℝ) ≤ 9 * p)
  nlinarith

/-- The exponential factor: if `n/p² ≥ 960 τ/c₂²`, `β = c₂ v/p`, `v² = σL`, `τ = σ/L`, then
`1 − 4 exp(−n β²/(32 π² σ²)) ≥ 1/2`. -/
private theorem half_le_one_sub_exp {n c₂ v p σ L τ : ℝ} (hc₂ : 0 < c₂)
    (hσ : 0 < σ) (hL : 0 < L) (hv2 : v ^ 2 = σ * L) (hτ : τ = σ / L)
    (hnp : 960 * τ / c₂ ^ 2 ≤ n / p ^ 2) :
    1 / 2 ≤ 1 - 4 * Real.exp (-(n * (c₂ * v / p) ^ 2 / (32 * π ^ 2 * σ ^ 2))) := by
  have hX : 3 ≤ n * (c₂ * v / p) ^ 2 / (32 * π ^ 2 * σ ^ 2) := by
    have hπ : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
    rw [le_div_iff₀ (by positivity)]
    have e : n * (c₂ * v / p) ^ 2 = c₂ ^ 2 * (σ * L) * (n / p ^ 2) := by
      rw [div_pow, mul_pow, hv2]
      ring
    have h1 : c₂ ^ 2 * (σ * L) * (960 * τ / c₂ ^ 2) = 960 * σ ^ 2 := by
      rw [hτ]
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hnp (by positivity : 0 ≤ c₂ ^ 2 * (σ * L))
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hπ.le (sq_nonneg σ)]
  have h3 : Real.exp (-(n * (c₂ * v / p) ^ 2 / (32 * π ^ 2 * σ ^ 2))) ≤ Real.exp (-3) :=
    Real.exp_le_exp.2 (by linarith)
  have h8 : 8 ≤ Real.exp 3 := by
    have := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have h1 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [e]
    norm_num at h1
    linarith
  have h38 : Real.exp (-3) ≤ 1 / 8 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h8
  linarith

/-- The final comparison of the rate form of Theorem 3.4. -/
private theorem affineLowerConst_mul_le {d n : ℕ} (hd : 0 < d) {r C₀ h c₂ cα ℓ p v σ L M β : ℝ}
    (hc₂ : gridLowerConst d r = c₂) (hcα : entropyRateConst ((d : ℝ) / 2) = cα)
    (hℓ : Real.log n ^ (2 * h / d) = ℓ) (hnR : (0 : ℝ) < n) (hlog : 0 < Real.log n)
    (hp : (n : ℝ) ^ ((d : ℝ)⁻¹) = p) (hp0 : 0 < p) (hv2 : v ^ 2 = σ * L)
    (hc₂0 : 0 < c₂) (hcα0 : 0 < cα) (hC2 : 0 < C₀ ^ (2 / d : ℝ)) (hv0 : 0 < v) (hM0 : 0 < M)
    (hMle : M ≤ 72 * cα * C₀ ^ (2 / d : ℝ) * ℓ * v / p) (hβ : β = c₂ * v / p) {E : ℝ}
    (hE : 1 / 2 ≤ E) :
    affineLowerConst d r C₀ * σ * L * ((n : ℝ) ^ (-(2 / d : ℝ)) * Real.log n ^ (-(4 * h / d)))
      ≤ (β ^ 2 / (8 * M)) ^ 2 * E := by
  have hℓ0 : 0 < ℓ := hℓ ▸ Real.rpow_pos_of_pos hlog _
  set K := 72 * cα * C₀ ^ (2 / d : ℝ) * ℓ with hK
  have hK0 : 0 < K := by positivity
  have hQ : c₂ ^ 2 * v / (8 * K * p) ≤ β ^ 2 / (8 * M) := by
    calc c₂ ^ 2 * v / (8 * K * p) = β ^ 2 / (8 * (K * v / p)) := by
          rw [hβ]
          field_simp
      _ ≤ β ^ 2 / (8 * M) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have e1 : (n : ℝ) ^ (-(2 / d : ℝ)) = (p ^ 2)⁻¹ := by
    rw [← hp, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le, ← Real.rpow_neg hnR.le]
    congr 1
    push_cast
    field_simp
  have e2 : Real.log n ^ (-(4 * h / d)) = (ℓ ^ 2)⁻¹ := by
    rw [← hℓ, ← Real.rpow_natCast, ← Real.rpow_mul hlog.le, ← Real.rpow_neg hlog.le]
    congr 1
    push_cast
    ring
  have hrate : affineLowerConst d r C₀ * σ * L *
      ((n : ℝ) ^ (-(2 / d : ℝ)) * Real.log n ^ (-(4 * h / d))) =
        (c₂ ^ 2 * v / (8 * K * p)) ^ 2 / 2 := by
    rw [e1, e2, affineLowerConst, hc₂, hcα, hK, div_pow, mul_pow, mul_pow, hv2]
    field_simp
    ring
  rw [hrate]
  calc (c₂ ^ 2 * v / (8 * K * p)) ^ 2 / 2 ≤ (β ^ 2 / (8 * M)) ^ 2 * (1 / 2) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQ 2) (by norm_num)
    _ ≤ (β ^ 2 / (8 * M)) ^ 2 * E := mul_le_mul_of_nonneg_left hE (sq_nonneg _)

/-- **Theorem 3.4 in rate form, given (48)** (Kur, Gao, Guntuboyina and Sen (2024), p. 2801,
display (22); Supplement, Section C.3, p. 26). Let `d ≥ 5`, `r > 0`, `Ω ⊆ ℝ^d` convex with
`r B_d ⊆ Ω ⊆ B_d`, `δ > 0`, `x` an enumeration of the grid `δℤ^d ∩ Ω` (`IsGridDesign`),
`L, σ > 0`, `n ≥ affineLowerThreshold d r (σ/L)`, and `est` any least squares selection over
`C(Ω)`. Suppose that for some `C₀ ≥ 1`, `h ≥ 0` the entropy bound (48) holds at every
`f̃ₘ = gridTangentMax d m` (`m ≥ 1`, at most `(2m + 1)^d` affine pieces):
`log N(ε, {f ∈ C(Ω) : ℓ_{Pₙ}(f, f̃ₘ) ≤ t}, ℓ_{Pₙ}) ≤ C₀ (2m + 1)^d (log n)^h (t/ε)^{d/2}` for
`0 < ε ≤ t`. Then
`sup_{f ∈ C^L_L(Ω)} E_f ℓ²_{Pₙ}(f̂, f) ≥ c σ L n^{−2/d} (log n)^{−4h/d}`,
`c = affineLowerConst d r C₀ > 0`, attained at `f = L/(1 + d) · f̃ₘ` for an `m` with
`m² ≍ (L/σ)^{1/2} n^{1/d}`. With `h = d + 1` this is the bound (22).

The proof: Lemma 4.9 at `L/(1 + d) · f̃ₘ` (`lowerSlope_mul_le_expectedLocalSup_const_mul`), the
lower count of (16) (`pow_div_le_card_of_isGridDesign`, giving `δ ≥ (r/√d) n^{−1/d}`), and the
lower bound `ofReal_le_fixedDesignRisk_of_hasLocalEntropy` with `b = t₁ = c₂ √(σL) n^{−1/d}`
(`c₂ = gridLowerConst d r`); the threshold makes `m ≥ 1` and the exponential term at most
`1/2`. -/
theorem ofReal_le_sup_fixedDesignRisk_of_localEntropy {d : ℕ} (hd : 5 ≤ d) {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω) (hrΩ : Metric.closedBall 0 r ⊆ Ω)
    (hΩ1 : Ω ⊆ Metric.closedBall 0 1) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign Ω δ x) {L σ : ℝ} (hL : 0 < L)
    (hσ : 0 < σ) (hN : affineLowerThreshold d r (σ / L) ≤ n)
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) {C₀ h : ℝ} (hC₀ : 1 ≤ C₀) (hh : 0 ≤ h)
    (h48 : ∀ m : ℕ, 0 < m → ∀ t : ℝ, 0 < t →
      HasLocalEntropy (convexClass Ω) x (gridTangentMax d m) t t
        (C₀ * (2 * m + 1) ^ d * Real.log n ^ h) (d / 2)) :
    ENNReal.ofReal (affineLowerConst d r C₀ * σ * L *
        ((n : ℝ) ^ (-(2 / d : ℝ)) * Real.log n ^ (-(4 * h / d))))
      ≤ ⨆ f ∈ boundedLipschitzConvexClass Ω L L, fixedDesignRisk x σ est f := by
  classical
  have hd0 : 0 < d := by omega
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  -- the threshold
  set τ := σ / L with hτ
  have hτ0 : 0 < τ := div_pos hσ hL
  set c₂ := gridLowerConst d r with hc₂def
  have hc₂0 : 0 < c₂ := gridLowerConst_pos hd0 hr
  have hc₂1 : c₂ ≤ 1 / 32 := min_le_left _ _
  have hc₂r : c₂ * (2 * d ^ 2) ≤ r ^ 2 := by
    have : c₂ ≤ r ^ 2 / (2 * d ^ 2) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hNle : ∀ X : ℝ, X ≤ max 3 (max ((τ + 1) ^ d) (max ((τ⁻¹ + 1) ^ d)
      ((960 * τ / c₂ ^ 2) ^ 2))) → X ≤ n := fun X hX =>
    hX.trans ((Nat.le_ceil _).trans (by exact_mod_cast hN))
  have hn3 : (3 : ℝ) ≤ n := hNle _ (le_max_left _ _)
  have hnR : (0 : ℝ) < n := by linarith
  have hn : 0 < n := Nat.cast_pos.1 hnR
  -- the `d`-th root `p` of `n`
  set p : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hnR _
  have hpn : p ^ d = n := Real.rpow_inv_natCast_pow hnR.le hd0.ne'
  have hroot : ∀ y : ℝ, 0 ≤ y → y ^ d ≤ n → y ≤ p := fun y hy hyn =>
    (pow_le_pow_iff_left₀ hy hp0.le hd0.ne').1 (hpn ▸ hyn)
  have hpτ : τ + 1 ≤ p :=
    hroot _ (by positivity) (hNle _ (le_max_of_le_right (le_max_left _ _)))
  have hpτ' : τ⁻¹ + 1 ≤ p := hroot _ (by positivity)
    (hNle _ (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  have hp1 : 1 ≤ p := by linarith
  set s := √τ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hτ0
  have hs2 : s ^ 2 = τ := Real.sq_sqrt hτ0.le
  have hsp : s ≤ p := by nlinarith [sq_nonneg (s - 1)]
  have hsp1 : 1 ≤ s * p := by
    have hinv : s * τ⁻¹ = s⁻¹ := by rw [← hs2]; field_simp
    have h1 : s * (τ⁻¹ + 1) ≤ s * p := mul_le_mul_of_nonneg_left hpτ' hs0.le
    have h2 : 1 ≤ s⁻¹ + s := by
      rcases le_total s 1 with h | h
      · have := (one_le_inv₀ hs0).2 h
        linarith
      · have := inv_pos.2 hs0
        linarith
    linarith [show s * (τ⁻¹ + 1) = s * τ⁻¹ + s by ring]
  -- `v = √(σL)`
  set v := √(σ * L) with hv
  have hv0 : 0 < v := Real.sqrt_pos.2 (mul_pos hσ hL)
  have hv2 : v ^ 2 = σ * L := Real.sq_sqrt (by positivity)
  have hLs : L * s = v := by
    have : (L * s) ^ 2 = σ * L := by rw [mul_pow, hs2, hτ]; field_simp
    rw [hv, ← this, Real.sqrt_sq (by positivity)]
  have hvs : v * s = σ := by
    rw [← hLs, mul_assoc, ← sq, hs2, hτ]
    field_simp
  -- the number of pieces and the approximation radius `ρ` of `f̃ₘ`
  obtain ⟨m, hm0, hm2lo, hm2hi⟩ := exists_nat_sq_between hs0 hsp
  set ρ : ℝ := d / (4 * (m : ℝ) ^ 2) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρm : ρ * (4 * (m : ℝ) ^ 2) = d := div_mul_cancel₀ _ (by positivity)
  have hρs : 4 * ρ * (s * (m : ℝ) ^ 2) = d * s := by
    rw [show 4 * ρ * (s * (m : ℝ) ^ 2) = s * (ρ * (4 * (m : ℝ) ^ 2)) by ring, hρm]
    ring
  have hR1 : ρ * (4 * p) ≤ d * s := by
    have := mul_le_mul_of_nonneg_left hm2lo (by positivity : (0 : ℝ) ≤ 4 * ρ)
    linarith
  have hR2 : d * s ≤ ρ * (16 * p) := by
    have := mul_le_mul_of_nonneg_left hm2hi (by positivity : (0 : ℝ) ≤ 4 * ρ)
    linarith
  -- the spacing
  have hcount := pow_div_le_card_of_isGridDesign hr.le hδ hrΩ hx
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdpos
  have hδp : r ≤ √d * δ * p := by
    have := hroot _ (by positivity) hcount
    rw [div_le_iff₀ (by positivity)] at this
    linarith [show p * (√d * δ) = √d * δ * p by ring]
  have hδ2 : r ^ 2 ≤ d * δ ^ 2 * p ^ 2 := by
    have := pow_le_pow_left₀ hr.le hδp 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt hdpos.le] at this
  -- the scale `β` of the linear lower bound
  set lam := L / (1 + d) with hlam
  have hlam0 : 0 < lam := by positivity
  set β := c₂ * v / p with hβ
  have hβ0 : 0 < β := by positivity
  obtain ⟨hβlam, hβslope⟩ := beta_le_of_bounds (by linarith) hc₂0 hc₂1 hc₂r hp0 hv0 hL hσ
    hLs hvs hsp1 hρ0 hR1 hR2 hδ hδ2
  -- the function `f₀ = L/(1 + d) · f̃ₘ`
  obtain ⟨hmemB, happrox⟩ := gridTangentMax_spec hm0 hΩ hΩ1
  have hf₀LL := const_mul_gridTangentMax_mem hm0 hΩ hΩ1 hL.le
  have hxΩ : ∀ i, x i ∈ Ω := fun i => (hx.2 ▸ mem_range_self i : x i ∈ gridSet d δ ∩ Ω).2
  have hρemp : empNorm x (gridTangentMax d m) (fun y => ‖y‖ ^ 2) ≤ ρ :=
    empNorm_le_of_forall_abs_le hρ0.le fun i => by
      rw [abs_sub_comm]
      exact happrox (x i) (hxΩ i)
  have hlog : 1 ≤ Real.log n := log_ge_one_of_three_le hn3
  have hlogpos : 0 < Real.log n := by linarith
  have hA1 : 1 ≤ C₀ * (2 * (m : ℝ) + 1) ^ d * Real.log n ^ h := by
    have h1 : 1 ≤ (2 * (m : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have h2 : 1 ≤ Real.log n ^ h := Real.one_le_rpow hlog hh
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₀ h1) h2
  have hent : ∀ t, 0 < t → HasLocalEntropy (convexClass Ω) x
      (fun y => lam * gridTangentMax d m y) t t (C₀ * (2 * (m : ℝ) + 1) ^ d * Real.log n ^ h)
        (d / 2) := fun t ht => by
    have := (h48 m hm0 (t / lam) (div_pos ht hlam0)).const_mul_convexClass hlam0
    rwa [mul_div_cancel₀ _ hlam0.ne'] at this
  have hlow : ∀ t, 0 < t → t ≤ β → β * t ≤
      expectedLocalSup (convexClass Ω) x (fun y => lam * gridTangentMax d m y) σ t :=
    fun t ht htβ => by
      have hsep : ∀ i j, i ≠ j → δ ^ 2 ≤ ‖x i - x j‖ ^ 2 := fun i j hij =>
        sq_le_norm_sub_of_isGridDesign hx hij
      have htT : t ≤ lam * (ρ + δ ^ 2) := by
        have : lam * ρ ≤ lam * (ρ + δ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg δ]) hlam0.le
        linarith
      exact (mul_le_mul_of_nonneg_right hβslope ht.le).trans
        (lowerSlope_mul_le_expectedLocalSup_const_mul hΩ hn hσ.le (by positivity) hsep
          hmemB.1.1 hρemp hlam0 ht.le htT)
  have hα : 2 < (d : ℝ) / 2 := by linarith
  have hmain := ofReal_le_fixedDesignRisk_of_hasLocalEntropy
    (const_mul_mem_convexClass hmemB.1.1 hlam0.le) hlse hσ hn hA1 hα hent hβ0 hβ0 hlow
  rw [min_self] at hmain
  refine le_trans ?_ (hmain.trans (le_iSup₂ (f := fun f _ => fixedDesignRisk x σ est f) _ hf₀LL))
  apply ENNReal.ofReal_le_ofReal
  -- the arithmetic
  have hcα : 0 < entropyRateConst ((d : ℝ) / 2) := entropyRateConst_pos hα
  have hC2 : 0 < C₀ ^ (2 / d : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hM := rpow_div_le_of_pieces (C₀ := C₀) (h := h) hd0 hm0 hp0 hs0 hpn hm2hi (by linarith)
    hlogpos
  have hM0 : 0 < 2 * entropyRateConst ((d : ℝ) / 2) * σ *
      ((C₀ * (2 * (m : ℝ) + 1) ^ d * Real.log n ^ h) / n) ^ (1 / ((d : ℝ) / 2)) := by
    have : 0 < (C₀ * (2 * (m : ℝ) + 1) ^ d * Real.log n ^ h) / n := by positivity
    positivity
  have hMle : 2 * entropyRateConst ((d : ℝ) / 2) * σ *
      ((C₀ * (2 * (m : ℝ) + 1) ^ d * Real.log n ^ h) / n) ^ (1 / ((d : ℝ) / 2)) ≤
        72 * entropyRateConst ((d : ℝ) / 2) * C₀ ^ (2 / d : ℝ) * Real.log n ^ (2 * h / d) *
          v / p := by
    calc _ ≤ 2 * entropyRateConst ((d : ℝ) / 2) * σ *
          (C₀ ^ (2 / d : ℝ) * Real.log n ^ (2 * h / d) * (36 / (s * p))) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by
          rw [← hvs]
          field_simp
          ring
  have hnp : 960 * τ / c₂ ^ 2 ≤ n / p ^ 2 := by
    have h1 : (960 * τ / c₂ ^ 2) ^ 2 ≤ n :=
      hNle _ (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    have h2 : (n : ℝ) ≤ (n / p ^ 2) ^ 2 := by
      have hd4 : p ^ 4 ≤ p ^ d := pow_le_pow_right₀ hp1 (by omega)
      rw [div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
      calc (n : ℝ) * p ^ (2 * 2) = n * p ^ 4 := by norm_num
        _ ≤ n * p ^ d := mul_le_mul_of_nonneg_left hd4 hnR.le
        _ = n ^ 2 := by rw [hpn]; ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (h1.trans h2)
  exact affineLowerConst_mul_le hd0 hc₂def.symm rfl rfl hnR hlogpos hp.symm hp0 hv2 hc₂0 hcα hC2
    hv0 hM0 hMle hβ (half_le_one_sub_exp hc₂0 hσ hL hv2 hτ hnp)

/-- **`RiskLowerBoundAffine` given (48) at the grid tangent maxima** (Kur, Gao, Guntuboyina and Sen
(2024), Theorem 3.4, p. 2801, display (22)): if for each `d ≥ 5`, `r > 0` and `F_max` there is
`C₀ ≥ 1` such that, on every domain of Theorem 3.4 (normalized as in (3), of the form (14) with
`1 ≤ F ≤ F_max` slabs) and every grid design `δℤ^d ∩ Ω` with `n ≥ 3` points,
`log N(ε, {f ∈ C(Ω) : ℓ_{Pₙ}(f, f̃ₘ) ≤ t}) ≤ C₀ (2m + 1)^d (log n)^{d+1} (t/ε)^{d/2}`
for `m ≥ 1`, `0 < ε ≤ t`, then the statement `RiskLowerBoundAffine` holds, with `κ = 1`,
`c = affineLowerConst d r C₀` and threshold `affineLowerThreshold d r` (which forces `n ≥ 3`; for
`n ≤ 2` the bound can fail, e.g. `n = 1`, where `log n = 0`). The hypothesis is the entropy
bound (48) with `h = d + 1` at `f̃ₘ`; it is not proved here. Even granting Theorem 4.11, the
paper's (48) applied to `f̃ₘ` (pieces: cubes intersected with `Ω`) gives only the exponent
`h = d + F ≥ 2d`, so the hypothesis with `h = d + 1` is unverified and stronger than what (48)
supplies (see the module docstring). -/
theorem riskLowerBoundAffine_of_localEntropy
    (H : ∀ d : ℕ, 5 ≤ d → ∀ r : ℝ, 0 < r → ∀ Fmax : ℕ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ F : ℕ, 1 ≤ F → F ≤ Fmax → ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
      IsNormalizedBody r Ω → IsSlabDomain F Ω → ∀ δ : ℝ, 0 < δ →
      ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)), IsGridDesign Ω δ x → 3 ≤ n →
      ∀ m : ℕ, 0 < m → ∀ t : ℝ, 0 < t →
        HasLocalEntropy (convexClass Ω) x (gridTangentMax d m) t t
          (C₀ * (2 * m + 1) ^ d * Real.log n ^ ((d : ℝ) + 1)) (d / 2)) :
    RiskLowerBoundAffine := by
  intro d hd r hr Fmax
  obtain ⟨C₀, hC₀, hH⟩ := H d hd r hr Fmax
  refine ⟨1, one_pos, affineLowerConst d r C₀, affineLowerConst_pos hd hr (by linarith),
    affineLowerThreshold d r, ?_⟩
  intro L σ hL hσ F hF1 hFm Ω hΩ hslab δ hδ _ n x hx hN est hlse
  have h3 : 3 ≤ n := by
    have h := (le_max_left _ _).trans (Nat.le_ceil _) |>.trans (Nat.cast_le.2 hN)
    exact_mod_cast h
  have := ofReal_le_sup_fixedDesignRisk_of_localEntropy hd hr hΩ.1 hΩ.2.2.1 hΩ.2.2.2 hδ hx hL hσ
    hN hlse hC₀ (by positivity) (hH F hF1 hFm Ω hΩ hslab δ hδ n x hx h3)
  unfold lowerRate
  exact this

end Theorem34Rate

/-! ### Non-vacuity -/

section Example

/-- The lattice map `z ↦ (z − 1100)/3300` of `ℝ⁵`, carrying `[0, 2200]⁵` onto `[−1/3, 1/3]⁵`. -/
private noncomputable def cubeMap : EuclideanSpace ℝ (Fin 5) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  latticeAffineEquiv (mul_one (1 : Matrix (Fin 5) (Fin 5) ℤ)) (fun _ => -1100)
    (by norm_num : (1 / 3300 : ℝ) ≠ 0)

private theorem cubeMap_apply (w : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    cubeMap w i = (w i - 1100) / 3300 := by
  rw [cubeMap, latticeAffineEquiv_apply]
  simp [Matrix.one_apply]
  ring

private theorem closedBall_subset_cube :
    Metric.closedBall 0 (1 / 3) ⊆ parallelepipedDomain (fun _ : Fin 5 => 2200) cubeMap := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 / 3 := mem_closedBall_zero_iff.1 hz
  refine ⟨WithLp.toLp 2 fun i => 3300 * z i + 1100, fun k => ?_, ?_⟩
  · have hk : |z k| ≤ 1 / 3 := by
      have := PiLp.norm_apply_le z k
      rw [Real.norm_eq_abs] at this
      linarith
    rw [abs_le] at hk
    refine ⟨?_, ?_⟩ <;> simp <;> linarith
  · ext i
    rw [cubeMap_apply]
    simp

private theorem cube_subset_closedBall :
    parallelepipedDomain (fun _ : Fin 5 => 2200) cubeMap ⊆ Metric.closedBall 0 1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
  have hk : ∀ k, ‖cubeMap w k‖ ^ 2 ≤ 1 / 9 := by
    intro k
    have hwk : w k ∈ Icc (0 : ℝ) 2200 := by simpa using hw k
    rw [Real.norm_eq_abs, sq_abs, cubeMap_apply]
    nlinarith [hwk.1, hwk.2]
  calc ∑ k, ‖cubeMap w k‖ ^ 2 ≤ ∑ _k : Fin 5, (1 / 9 : ℝ) := Finset.sum_le_sum fun k _ => hk k
    _ ≤ 1 := by norm_num

/-- **Non-vacuity of `ofReal_le_sup_fixedDesignRisk_of_localEntropy`**: the cube
`Ω = [−1/3, 1/3]⁵` (`r = 1/3`, `Ω ⊆ B₅`) with the grid `δℤ⁵ ∩ Ω`, `δ = 1/3300`
(`n = 2201⁵` points), `σ = L = 1`, a least squares selection over `C(Ω)`, and the entropy
hypothesis discharged by the crude bound `hasLocalEntropy_of_pos` with `h = 0` and
`C₀ = n (1 + log(√n + 2))`: every hypothesis holds and the supremum risk over `C^1_1(Ω)` has a
strictly positive lower bound. Since this `C₀` grows with `n`, the resulting bound decays like
`n^{−6/d}` rather than at the rate of (22); the example checks consistency only. -/
example : ∃ est : (Fin (rectGridPoints (fun _ : Fin 5 => 2200)).card → ℝ) →
      EuclideanSpace ℝ (Fin 5) → ℝ,
    (∀ Y, IsLSE (convexClass (parallelepipedDomain (fun _ : Fin 5 => 2200) cubeMap))
      (parallelepipedEnum (fun _ : Fin 5 => 2200) cubeMap) Y (est Y)) ∧
    0 < ⨆ f ∈ boundedLipschitzConvexClass
        (parallelepipedDomain (fun _ : Fin 5 => 2200) cubeMap) 1 1,
      fixedDesignRisk (parallelepipedEnum (fun _ : Fin 5 => 2200) cubeMap) 1 est f := by
  have hx := isGridDesign_parallelepipedEnum (N := fun _ : Fin 5 => 2200)
    (isGridEquiv_latticeAffineEquiv (mul_one (1 : Matrix (Fin 5) (Fin 5) ℤ)) (fun _ => -1100)
      (by norm_num : (1 / 3300 : ℝ) ≠ 0))
  change IsGridDesign _ (1 / 3300) (parallelepipedEnum _ cubeMap) at hx
  obtain ⟨est, hest⟩ := exists_isLSE_selection_parallelepiped hx
  have hcard : (rectGridPoints (fun _ : Fin 5 => 2200)).card = 2201 ^ 5 := by
    rw [card_rectGridPoints, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnR : ((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ) = 2201 ^ 5 := by
    rw [hcard]
    norm_num
  have hn0 : 0 < (rectGridPoints (fun _ : Fin 5 => 2200)).card := by
    rw [hcard]
    norm_num
  have hsq := Real.sqrt_nonneg ((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ)
  have hlog0 : 0 ≤ Real.log (√((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ) + 2) :=
    Real.log_nonneg (by linarith)
  have hC₀ : 1 ≤ ((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ) *
      (1 + Real.log (√((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ) + 2)) := by
    refine one_le_mul_of_one_le_of_one_le ?_ (by linarith)
    rw [hnR]
    norm_num
  have hc : gridLowerConst 5 (1 / 3) = 1 / 450 := by
    rw [gridLowerConst, min_eq_right (by norm_num)]
    norm_num
  have hN : affineLowerThreshold 5 (1 / 3) (1 / 1) ≤
      (rectGridPoints (fun _ : Fin 5 => 2200)).card :=
    by
    rw [affineLowerThreshold, Nat.ceil_le, hc, hnR]
    norm_num
  refine ⟨est, hest, lt_of_lt_of_le ?_ (ofReal_le_sup_fixedDesignRisk_of_localEntropy (d := 5)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (convex_parallelepipedDomain _ _)
    closedBall_subset_cube cube_subset_closedBall (by norm_num) hx one_pos one_pos hN hest hC₀
    le_rfl fun m _ t ht => ?_)⟩
  · have hlogn : 0 < Real.log ((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ) :=
      Real.log_pos (by rw [hnR]; norm_num)
    have := affineLowerConst_pos (le_refl 5) (by norm_num : (0 : ℝ) < 1 / 3)
        (by linarith : (0 : ℝ) <
      ((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ) *
        (1 + Real.log (√((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ) + 2)))
    refine ENNReal.ofReal_pos.2 ?_
    have h1 : 0 < ((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ) ^ (-(2 / (5 : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < Real.log ((rectGridPoints (fun _ : Fin 5 => 2200)).card : ℝ) ^
        (-(4 * 0 / (5 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hlogn _
    positivity
  · refine (hasLocalEntropy_of_pos _ _ _ hn0 ht.le le_rfl (by norm_num)).of_le_const ?_ ht.le
    rw [Real.rpow_zero, mul_one]
    have : (1 : ℝ) ≤ (2 * m + 1) ^ 5 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact le_mul_of_one_le_right (by positivity) this

end Example

end EmpiricalProcess.ConvexRegression
