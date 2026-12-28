/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.BoxCover

/-!
# Kur, Gao, Guntuboyina and Sen (2024): Theorem 3.3 for `d = 1` in rate form

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, Theorem 3.3 (p. 2800,
display (21), first case) for `d = 1`, in the form in which the paper states it: a constant `C`,
a threshold `N_{σ/𝔏}`, the supremum over the class `𝓕^𝔏(Ω)` of display (9), and the rate
`C 𝔏^{2/5} (σ² (log n)^F/n)^{4/5}`.

* `isGridDesign_one_eq`: for `d = 1`, the grid design `δℤ ∩ Ω` of **any** convex `Ω` with at
  least one grid point is the image of `{0, 1, …, N}` (`N = n − 1`) under the lattice map
  `z ↦ δ(z + k₀)`, and the segment between its end points lies in `Ω` (no normalization, no
  slab form and no smallness condition on `δ > 0` is needed).
* `hasLocalEntropy_intervalGrid`: (46) on such a design, with
  `A = intervalEntropyConst n ≍ (log n)²`.
* `fixedDesignRisk_intervalGrid_le`: the risk bound for every least squares selection.
* `fixedDesignRisk_intervalGrid_le_rate`: **the rate form**
  `E ℓ²_{Pₙ}(f̂, f₀) ≤ C₁ 𝔏^{2/5} (σ² (log n)²/n)^{4/5}` for `n ≥ 3` and
  `σ² (log n)²/n ≤ 𝔏²`, with an explicit absolute constant `C₁ = intervalRateConst`.
* `sup_fixedDesignRisk_affineBallClass_le_intervalGrid`: the same uniformly over
  `𝓕^𝔏(Ω)` (the infimum over affine functions in (9) is approached within a factor `2`).
* `sup_fixedDesignRisk_affineBallClass_le_affineRiskRate_one`: **the statement
  `RiskUpperBoundAffine` of `ConvexRegression/Basic.lean` restricted to `d = 1` and `F ≥ 2` slabs**,
  proved, with `κ = 1`, `C = 2 C₁` and an explicit threshold `intervalThreshold`.

## Deviations

* The restriction `F ≥ 2`. The constant of (46) here is `A ≍ (log n)²` (two logarithms: the
  number `≍ log n` of pieces of the dyadic decomposition times the `log n` of the count of level
  vectors, see `not_forall_log_choose_le_const`), whereas the paper has `(log n)^F` with `F = 1`
  for an interval. For `F = 1` the theorems below give the paper's bound with `(log n)²` in place
  of `log n`; for `F ≥ 2` they give the paper's bound exactly, since `(log n)² ≤ (log n)^F`.
  Every interval is also a slab domain with any `F ≥ 1` slabs (repeat a slab), so the
  restriction is on the bound, not on the domains.
* The normalization (3) and the slab form (14) are not used: the bound holds for every convex
  `Ω ⊆ ℝ` and every spacing `δ > 0`.
* The threshold `N_{σ/𝔏}` is the least-explicit part: `intervalThreshold s` is some `n₀ ≥ 3`
  beyond which `(log n)²/n ≤ 1/(s² + 1)`; any such `n₀` works.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Filter Topology

local notation "𝔼₁" => EuclideanSpace ℝ (Fin 1)

/-! ### Affine functions are concave -/

theorem concaveOn_inner_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) (a : E) (c : ℝ) :
    ConcaveOn ℝ Ω fun z => inner ℝ a z + c := by
  refine ⟨hΩ, fun y _ z _ s t _ _ hst => ?_⟩
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
  exact le_of_eq (by linear_combination c * hst)

/-- An element of `𝓕^𝔏(Ω)` (display (9), p. 2796) is within `ℓ_{Pₙ}`-distance `2𝔏` of an
affine function, for `𝔏 > 0`. -/
theorem exists_affine_empNorm_lt_of_affineDist_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {x : Fin n → E} {f : E → ℝ} {𝔏 : ℝ} (h𝔏 : 0 < 𝔏)
    (hf : affineDist x f ≤ 𝔏) :
    ∃ (a : E) (c : ℝ), empNorm x f (fun z => inner ℝ a z + c) < 2 * 𝔏 := by
  have h1 : affineDist x f < 2 * 𝔏 := by linarith
  obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt h1
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt ha
  exact ⟨a, c, hc⟩

/-! ### The grid of a convex subset of the line -/

section IntervalGrid

/-- The lattice map `z ↦ δ(z + k₀)` of `ℝ¹`. -/
noncomputable def intervalGridMap (k₀ : ℤ) {δ : ℝ} (hδ : δ ≠ 0) : 𝔼₁ ≃ᵃ[ℝ] 𝔼₁ :=
  latticeAffineEquiv (mul_one (1 : Matrix (Fin 1) (Fin 1) ℤ)) ![k₀] hδ

theorem intervalGridMap_apply (k₀ : ℤ) {δ : ℝ} (hδ : δ ≠ 0) (z : 𝔼₁) :
    intervalGridMap k₀ hδ z 0 = δ * (z 0 + k₀) := by
  simp [intervalGridMap, latticeAffineEquiv_apply]

private theorem eq_of_apply_zero_eq {v w : 𝔼₁} (h : v 0 = w 0) : v = w := by
  ext i
  fin_cases i
  exact h

/-- **The grid design of a convex subset of the line** (`d = 1`): if `Ω ⊆ ℝ` is convex, `δ > 0`
and `x` is a grid design of `Ω` with `n ≥ 1` points, then for some `k₀ ∈ ℤ` and `N = n − 1`
the points of `x` are `δ(k₀ + j)`, `j = 0, …, N` (the image of `{0, …, N}` under
`intervalGridMap k₀`), and the segment `δ(k₀ + [0, N])` lies in `Ω`. -/
theorem isGridDesign_one_eq {Ω : Set 𝔼₁} (hΩ : Convex ℝ Ω) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    {x : Fin n → 𝔼₁} (hx : IsGridDesign Ω δ x) (hn : 0 < n) :
    ∃ (k₀ : ℤ) (N : ℕ), N + 1 = n ∧
      Finset.univ.image x = parallelepipedPoints ![N] (intervalGridMap k₀ hδ.ne') ∧
      parallelepipedDomain ![N] (intervalGridMap k₀ hδ.ne') ⊆ Ω := by
  classical
  have hmem : ∀ i, x i ∈ gridSet 1 δ ∩ Ω := fun i => hx.2 ▸ mem_range_self i
  have hk : ∀ i, ∃ k : ℤ, x i 0 = k * δ := fun i => (hmem i).1 0
  choose κ hκ using hk
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set k₀ := Finset.univ.inf' hne κ with hk₀
  set k₁ := Finset.univ.sup' hne κ with hk₁
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne κ
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' hne κ
  rw [← hk₀] at hi₀
  rw [← hk₁] at hi₁
  have hle : ∀ i, k₀ ≤ κ i ∧ κ i ≤ k₁ := fun i =>
    ⟨Finset.inf'_le _ (Finset.mem_univ i), Finset.le_sup' _ (Finset.mem_univ i)⟩
  have h01 : k₀ ≤ k₁ := (hle i₀).1.trans (hle i₀).2
  set N : ℕ := (k₁ - k₀).toNat with hN
  have hNz : (N : ℤ) = k₁ - k₀ := Int.toNat_of_nonneg (by omega)
  have hNr : (N : ℝ) = (k₁ : ℝ) - k₀ := by
    have : ((N : ℤ) : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) := by rw [hNz]
    push_cast at this
    exact this
  set T := intervalGridMap k₀ hδ.ne' with hT
  have hT0 : ∀ z : 𝔼₁, T z 0 = δ * (z 0 + k₀) := fun z => intervalGridMap_apply k₀ hδ.ne' z
  -- the segment lies in `Ω`
  have hdom : parallelepipedDomain ![N] T ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z 0 ∈ Icc (0 : ℝ) N := by simpa using hz 0
    by_cases hN0 : N = 0
    · have : z 0 = 0 := by
        rw [hN0, Nat.cast_zero] at hz0
        exact le_antisymm hz0.2 hz0.1
      have heq : T z = x i₀ := eq_of_apply_zero_eq (by rw [hT0, hκ, ← hi₀, this]; ring)
      rw [heq]
      exact (hmem i₀).2
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      set θ := z 0 / N with hθ
      have hθ0 : 0 ≤ θ := div_nonneg hz0.1 hNpos.le
      have hθ1 : θ ≤ 1 := (div_le_one hNpos).2 hz0.2
      have heq : T z = (1 - θ) • x i₀ + θ • x i₁ := by
        apply eq_of_apply_zero_eq
        rw [hT0, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
          hκ, hκ, ← hi₀, ← hi₁]
        have : z 0 = θ * N := by rw [hθ]; field_simp
        rw [this, hNr]
        ring
      rw [heq]
      exact hΩ (hmem i₀).2 (hmem i₁).2 (by linarith) hθ0 (by ring)
  have himage : Finset.univ.image x = parallelepipedPoints ![N] T := by
    ext w
    rw [Finset.mem_image, mem_parallelepipedPoints_iff]
    constructor
    · rintro ⟨i, -, rfl⟩
      refine ⟨WithLp.toLp 2 ![((κ i - k₀ : ℤ) : ℝ)], mem_rectGridPoints_iff.2 ⟨fun j => ?_,
        fun j => ?_⟩, ?_⟩
      · fin_cases j
        exact ⟨κ i - k₀, by simp⟩
      · fin_cases j
        have h1 := hle i
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        refine ⟨?_, ?_⟩
        · show (0 : ℝ) ≤ ((κ i - k₀ : ℤ) : ℝ)
          exact_mod_cast (by omega : (0 : ℤ) ≤ κ i - k₀)
        · show ((κ i - k₀ : ℤ) : ℝ) ≤ N
          rw [hNr]
          have : ((κ i - k₀ : ℤ) : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast (by omega)
          push_cast at this ⊢
          linarith
      · apply eq_of_apply_zero_eq
        rw [hT0, hκ]
        simp only [Matrix.cons_val_zero]
        push_cast
        ring
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨hm1, hm2⟩ := mem_rectGridPoints_iff.1 hm
      have hTm : T m ∈ range x := by
        rw [hx.2]
        refine ⟨fun j => ?_, hdom ⟨m, hm2, rfl⟩⟩
        obtain ⟨a, ha⟩ := hm1 j
        fin_cases j
        refine ⟨a + k₀, ?_⟩
        simp only [Fin.zero_eta, Fin.isValue] at ha ⊢
        rw [hT0, ha]
        push_cast
        ring
      obtain ⟨i, hi⟩ := hTm
      exact ⟨i, Finset.mem_univ _, hi⟩
  refine ⟨k₀, N, ?_, himage, hdom⟩
  have hc := card_parallelepipedPoints (N := ![N]) (T := T)
  rw [← himage, Finset.card_image_of_injective _ hx.1, Finset.card_univ, Fintype.card_fin] at hc
  simp at hc
  omega

/-- The constant of (46) on the grid design of a convex subset of the line with `n` points:
`(2 ⌊log₂ n⌋ + 10)(log(12 n + 1) + flatEntropyConst 1 (1/16) 72 11)`, of order `(log n)²`. -/
noncomputable def intervalEntropyConst (n : ℕ) : ℝ :=
  boxCoverEntropyConst 1 (2 * Nat.log 2 n + 10) 11 n

/-- **The entropy bound (46) on the grid design of a convex subset of the line, with no
premise** (Kur, Gao, Guntuboyina and Sen (2024), p. 2807, display (46), `d = 1`): for every
convex `Ω ⊆ ℝ`, every `δ > 0`, every grid design `x` of `Ω` with `n ≥ 1` points, every `f₀`,
every concave (e.g. affine) `a₀` on `Ω` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏` and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{1/2}` for
`0 < ε ≤ t + 𝔏`, with `A = intervalEntropyConst n ≍ (log n)²` (the paper: `C (log n)^F`,
`F = 1` for an interval). -/
theorem hasLocalEntropy_intervalGrid {Ω : Set 𝔼₁} (hΩ : Convex ℝ Ω) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} {x : Fin n → 𝔼₁} (hx : IsGridDesign Ω δ x) (hn : 0 < n) {f₀ a₀ : 𝔼₁ → ℝ}
    (ha₀ : ConcaveOn ℝ Ω a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass Ω) x f₀ t (t + 𝔏) (intervalEntropyConst n) (1 / 2) := by
  classical
  obtain ⟨k₀, N, hNn, himage, hdom⟩ := isGridDesign_one_eq hΩ hδ hx hn
  have hP : Finset.univ.image x =
      boxCoverPoints (fun _ : Unit => ![N]) (fun _ => intervalGridMap k₀ hδ.ne') := by
    rw [himage]
    ext w
    simp [Finset.mem_biUnion]
  have hM : ∀ y ∈ boxCoverPoints (fun _ : Unit => ![N]) (fun _ => intervalGridMap k₀ hδ.ne'),
      (10 + 1) ^ 1 * Nat.card {k : Unit //
        y ∈ parallelepipedPoints ((fun _ : Unit => ![N]) k)
          ((fun _ : Unit => intervalGridMap k₀ hδ.ne') k)} ≤ 11 := by
    intro y _
    have := Finite.card_subtype_le (α := Unit) fun k =>
      y ∈ parallelepipedPoints ((fun _ : Unit => ![N]) k)
        ((fun _ : Unit => intervalGridMap k₀ hδ.ne') k)
    have h1 : Nat.card Unit = 1 := Nat.card_unique
    omega
  have h := hasLocalEntropy_boxCover (fun _ : Unit => ![N]) (fun _ => intervalGridMap k₀ hδ.ne')
    le_rfl (fun _ => hdom) hM hx.1 hP ha₀ h𝔏 ht
  have hα : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [hα] at h
  refine h.mono_const (boxCoverEntropyConst_mono ?_ _ _)
  have h1 : Nat.log 2 N ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  have h2 : (Nat.log 2 N : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h1
  simp
  linarith

open Real in
/-- **Theorem 3.3 for `d = 1` on the grid design of a convex subset of the line, with no
entropy premise** (Kur, Gao, Guntuboyina and Sen (2024), p. 2800, display (21), first case,
`d = 1`). For every convex `Ω ⊆ ℝ`, `δ > 0`, every grid design `x` of `Ω` with `n ≥ 1`
points, every `f₀` convex on `Ω`, every concave (e.g. affine) `a₀` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`,
`σ > 0` and every least squares selection over `C(Ω)`: with `A = max(1, intervalEntropyConst n)`
and `c = c'_{1/2} σ √A/√n`, `E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c² + (8 c 𝔏^{1/4})^{8/5} + 16 π² σ²/n`. -/
theorem fixedDesignRisk_intervalGrid_le {Ω : Set 𝔼₁} (hΩ : Convex ℝ Ω) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} {x : Fin n → 𝔼₁} (hx : IsGridDesign Ω δ x) (hn : 0 < n) {f₀ a₀ : 𝔼₁ → ℝ}
    (hf₀ : f₀ ∈ convexClass Ω) (ha₀ : ConcaveOn ℝ Ω a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin n → ℝ) → 𝔼₁ → ℝ} (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y))
    (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo (1 / 2) * σ * √(max 1 (intervalEntropyConst n)) / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo (1 / 2) * σ * √(max 1 (intervalEntropyConst n)) / √n) *
          𝔏 ^ ((1 / 2 : ℝ) / 2)) ^ (4 / (2 + (1 / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n) :=
  fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass _) hf₀ hlse hσ hn
    (le_max_left _ _) (by norm_num) (by norm_num) ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => (hasLocalEntropy_intervalGrid hΩ hδ hx hn ha₀ h𝔏 ht).mono_const
      (le_max_right _ _)

end IntervalGrid

/-! ### Rate arithmetic -/

section Rate

/-- The constant `K₀ = 14 (14 + flatEntropyConst 1 (1/16) 72 11)` with
`max(1, intervalEntropyConst n) ≤ K₀ (log n)²` for `n ≥ 3`. -/
noncomputable def intervalLogConst : ℝ :=
  14 * (14 + flatEntropyConst 1 ((1 / 16) ^ 1) (2 * (1 + 2 / (1 / 4)) * ((1 : ℕ) * 3 + 1))
    ((11 : ℕ) : ℝ))

theorem one_le_intervalLogConst : 1 ≤ intervalLogConst := by
  have := flatEntropyConst_nonneg 1 ((1 / 16) ^ 1) (2 * (1 + 2 / (1 / 4)) * ((1 : ℕ) * 3 + 1))
    ((11 : ℕ) : ℝ)
  unfold intervalLogConst
  nlinarith

theorem intervalGrid_one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem max_one_intervalEntropyConst_le {n : ℕ} (hn : 3 ≤ n) :
    max 1 (intervalEntropyConst n) ≤ intervalLogConst * Real.log n ^ 2 := by
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := intervalGrid_one_le_log hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set cf := flatEntropyConst 1 ((1 / 16) ^ 1) (2 * (1 + 2 / (1 / 4)) * ((1 : ℕ) * 3 + 1))
    ((11 : ℕ) : ℝ) with hcf_def
  have hcf : 0 ≤ cf := flatEntropyConst_nonneg _ _ _ _
  -- the number of pieces
  have hk : (Nat.log 2 n : ℝ) ≤ 2 * L := by
    have hpow : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have h2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith
  have hK : (2 * Nat.log 2 n + 10 : ℝ) ≤ 14 * L := by linarith
  -- the logarithm of the count
  have hlog : Real.log ((((11 : ℕ) : ℝ) + 1) * n + 1) ≤ 14 * L := by
    have h1 : (((11 : ℕ) : ℝ) + 1) * n + 1 ≤ 13 * n := by push_cast; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hn0.ne'] at h2
    have h3 : Real.log 13 ≤ 13 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hA : intervalEntropyConst n ≤ intervalLogConst * L ^ 2 := by
    have hpos : 0 ≤ Real.log ((((11 : ℕ) : ℝ) + 1) * n + 1) + cf :=
      add_nonneg (Real.log_nonneg (by push_cast; nlinarith)) hcf
    have key : (2 * Nat.log 2 n + 10 : ℝ) * (Real.log ((((11 : ℕ) : ℝ) + 1) * n + 1) + cf) ≤
        14 * (14 + cf) * L ^ 2 :=
      calc (2 * Nat.log 2 n + 10 : ℝ) * (Real.log ((((11 : ℕ) : ℝ) + 1) * n + 1) + cf)
          ≤ 14 * L * (14 * L + cf * L) :=
            mul_le_mul hK (by nlinarith) hpos (by positivity)
        _ = 14 * (14 + cf) * L ^ 2 := by ring
    exact key
  refine max_le ?_ hA
  have : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have := one_le_intervalLogConst
  nlinarith

open Real in
/-- The absolute constant `C₁ = 64 c'² K₀ + 8^{8/5} (c'² K₀)^{4/5} + 16 π²` of the rate form,
`c' = entropyRateConstOfLtTwo (1/2)`, `K₀ = intervalLogConst`. -/
noncomputable def intervalRateConst : ℝ :=
  64 * entropyRateConstOfLtTwo (1 / 2) ^ 2 * intervalLogConst +
    (8 : ℝ) ^ (8 / 5 : ℝ) * (entropyRateConstOfLtTwo (1 / 2) ^ 2 * intervalLogConst) ^ (4 / 5 : ℝ) +
    16 * π ^ 2

theorem intervalRateConst_pos : 0 < intervalRateConst := by
  unfold intervalRateConst
  have := one_le_intervalLogConst
  have := entropyRateConstOfLtTwo_pos (α := 1 / 2) (by norm_num)
  positivity

open Real in
/-- The arithmetic of the rate form: with `A ≤ K (log n)²`-type control and
`u = σ² L²/n ≤ 𝔏²`, the bound of `fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two` for
`α = 1/2` is at most `(64 c'² K + 8^{8/5} (c'² K)^{4/5} + 16 π²) 𝔏^{2/5} u^{4/5}`. -/
theorem rate_le_of_entropy_le {c' K σ 𝔏 L A n : ℝ} (hc' : 0 ≤ c') (hK : 0 ≤ K)
    (hσ : 0 < σ) (h𝔏 : 0 ≤ 𝔏) (hn : 0 < n) (hL : 1 ≤ L) (hA0 : 0 ≤ A) (hA : A ≤ K * L ^ 2)
    (hu : σ ^ 2 * L ^ 2 / n ≤ 𝔏 ^ 2) :
    64 * (c' * σ * √A / √n) ^ 2 + (8 * (c' * σ * √A / √n) * 𝔏 ^ ((1 / 2 : ℝ) / 2)) ^
        (4 / (2 + (1 / 2 : ℝ))) + 16 * π ^ 2 * σ ^ 2 / n ≤
      (64 * c' ^ 2 * K + (8 : ℝ) ^ (8 / 5 : ℝ) * (c' ^ 2 * K) ^ (4 / 5 : ℝ) + 16 * π ^ 2) *
        𝔏 ^ (2 / 5 : ℝ) * (σ ^ 2 * L ^ 2 / n) ^ (4 / 5 : ℝ) := by
  set u := σ ^ 2 * L ^ 2 / n with hu_def
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hu0 : 0 < u := by positivity
  set c := c' * σ * √A / √n with hc_def
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = c' ^ 2 * σ ^ 2 * A / n := by
    rw [hc_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hn.le]
  have hc2le : c ^ 2 ≤ c' ^ 2 * K * u := by
    rw [hc2, hu_def]
    have : c' ^ 2 * σ ^ 2 * A ≤ c' ^ 2 * σ ^ 2 * (K * L ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    calc c' ^ 2 * σ ^ 2 * A / n ≤ c' ^ 2 * σ ^ 2 * (K * L ^ 2) / n :=
          div_le_div_of_nonneg_right this hn.le
      _ = c' ^ 2 * K * (σ ^ 2 * L ^ 2 / n) := by ring
  -- `u ≤ 𝔏^{2/5} u^{4/5}`
  have hP : 0 ≤ 𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ) := by positivity
  have hukey : u ≤ 𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ) := by
    have h1 : u ^ (1 / 5 : ℝ) ≤ (𝔏 ^ 2) ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow hu0.le hu (by norm_num)
    have h2 : (𝔏 ^ 2) ^ (1 / 5 : ℝ) = 𝔏 ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔏]
      norm_num
    have h3 : u = u ^ (1 / 5 : ℝ) * u ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add hu0]
      norm_num
    calc u = u ^ (1 / 5 : ℝ) * u ^ (4 / 5 : ℝ) := h3
      _ ≤ 𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
  -- the three terms
  have t1 : 64 * c ^ 2 ≤ 64 * c' ^ 2 * K * (𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ)) := by
    have : c' ^ 2 * K * u ≤ c' ^ 2 * K * (𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hukey (by positivity)
    nlinarith
  have t3 : 16 * π ^ 2 * σ ^ 2 / n ≤ 16 * π ^ 2 * (𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ)) := by
    have h1 : σ ^ 2 / n ≤ u := by
      rw [hu_def]
      apply div_le_div_of_nonneg_right _ hn.le
      nlinarith [sq_nonneg σ]
    have h2 : σ ^ 2 / n ≤ 𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ) := h1.trans hukey
    have : 16 * π ^ 2 * σ ^ 2 / n = 16 * π ^ 2 * (σ ^ 2 / n) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have t2 : (8 * c * 𝔏 ^ ((1 / 2 : ℝ) / 2)) ^ (4 / (2 + (1 / 2 : ℝ))) ≤
      (8 : ℝ) ^ (8 / 5 : ℝ) * (c' ^ 2 * K) ^ (4 / 5 : ℝ) * (𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ)) := by
    have he1 : (4 / (2 + (1 / 2 : ℝ))) = 8 / 5 := by norm_num
    have he2 : ((1 / 2 : ℝ) / 2) = 1 / 4 := by norm_num
    rw [he1, he2, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hc0, ← Real.rpow_mul h𝔏]
    have hc85 : c ^ (8 / 5 : ℝ) = (c ^ 2) ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0]
      norm_num
    have hcle : (c ^ 2) ^ (4 / 5 : ℝ) ≤ (c' ^ 2 * K) ^ (4 / 5 : ℝ) * u ^ (4 / 5 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hu0.le]
      exact Real.rpow_le_rpow (by positivity) hc2le (by norm_num)
    have he3 : (1 / 4 : ℝ) * (8 / 5) = 2 / 5 := by norm_num
    rw [hc85, he3]
    have h8 : (0 : ℝ) ≤ (8 : ℝ) ^ (8 / 5 : ℝ) := by positivity
    have hL25 : (0 : ℝ) ≤ 𝔏 ^ (2 / 5 : ℝ) := by positivity
    calc (8 : ℝ) ^ (8 / 5 : ℝ) * (c ^ 2) ^ (4 / 5 : ℝ) * 𝔏 ^ (2 / 5 : ℝ)
        ≤ (8 : ℝ) ^ (8 / 5 : ℝ) * ((c' ^ 2 * K) ^ (4 / 5 : ℝ) * u ^ (4 / 5 : ℝ)) *
            𝔏 ^ (2 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle h8) hL25
      _ = _ := by ring
  calc 64 * c ^ 2 + (8 * c * 𝔏 ^ ((1 / 2 : ℝ) / 2)) ^ (4 / (2 + (1 / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n
      ≤ 64 * c' ^ 2 * K * (𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ)) +
        (8 : ℝ) ^ (8 / 5 : ℝ) * (c' ^ 2 * K) ^ (4 / 5 : ℝ) *
          (𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ)) +
        16 * π ^ 2 * (𝔏 ^ (2 / 5 : ℝ) * u ^ (4 / 5 : ℝ)) := by linarith
    _ = _ := by ring

open Real in
/-- **Theorem 3.3 for `d = 1` in rate form** (Kur, Gao, Guntuboyina and Sen (2024), p. 2800,
display (21), first case, `d = 1`). For every convex `Ω ⊆ ℝ`, `δ > 0`, every grid design `x`
of `Ω` with `n ≥ 3` points, every `f₀` convex on `Ω`, every concave (e.g. affine) `a₀` with
`ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`, `σ > 0` with `σ² (log n)²/n ≤ 𝔏²`, and every least squares selection
over `C(Ω)`: `E ℓ²_{Pₙ}(f̂, f₀) ≤ C₁ 𝔏^{2/5} (σ² (log n)²/n)^{4/5}`, `C₁ = intervalRateConst`
an absolute constant. The paper's bound for an interval (`F = 1`) has `log n` in place of
`(log n)²`; the condition `σ² (log n)²/n ≤ 𝔏²` plays the role of `n ≥ N_{d,σ/𝔏}`. -/
theorem fixedDesignRisk_intervalGrid_le_rate {Ω : Set 𝔼₁} (hΩ : Convex ℝ Ω) {δ : ℝ}
    (hδ : 0 < δ) {n : ℕ} {x : Fin n → 𝔼₁} (hx : IsGridDesign Ω δ x) (hn : 3 ≤ n)
    {f₀ a₀ : 𝔼₁ → ℝ} (hf₀ : f₀ ∈ convexClass Ω) (ha₀ : ConcaveOn ℝ Ω a₀) {𝔏 : ℝ}
    (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {σ : ℝ} {est : (Fin n → ℝ) → 𝔼₁ → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ)
    (hu : σ ^ 2 * Real.log n ^ 2 / n ≤ 𝔏 ^ 2) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (intervalRateConst * 𝔏 ^ (2 / 5 : ℝ) * (σ ^ 2 * Real.log n ^ 2 / n) ^ (4 / 5 : ℝ)) := by
  have hn0 : 0 < n := by omega
  refine (fixedDesignRisk_intervalGrid_le hΩ hδ hx hn0 hf₀ ha₀ h𝔏 hlse hσ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h𝔏0 : 0 ≤ 𝔏 := (empNorm_nonneg x f₀ a₀).trans h𝔏
  exact rate_le_of_entropy_le (entropyRateConstOfLtTwo_pos (by norm_num)).le
    (by linarith [one_le_intervalLogConst]) hσ h𝔏0 (by exact_mod_cast hn0)
    (intervalGrid_one_le_log hn) (by positivity) (max_one_intervalEntropyConst_le hn) hu

open Real in
/-- **Theorem 3.3 for `d = 1`, uniformly over `𝓕^𝔏(Ω)`** (Kur, Gao, Guntuboyina and Sen (2024),
p. 2800, display (21), first case, `d = 1`, with the class `𝓕^𝔏(Ω)` of display (9)): for every
convex `Ω ⊆ ℝ`, `δ > 0`, every grid design `x` of `Ω` with `n ≥ 3` points, `𝔏, σ > 0` with
`σ² (log n)²/n ≤ 𝔏²` and every least squares selection over `C(Ω)`,
`sup_{f ∈ 𝓕^𝔏(Ω)} E_f ℓ²_{Pₙ}(f̂, f) ≤ 2 C₁ 𝔏^{2/5} (σ² (log n)²/n)^{4/5}`. -/
theorem sup_fixedDesignRisk_affineBallClass_le_intervalGrid {Ω : Set 𝔼₁} (hΩ : Convex ℝ Ω)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {x : Fin n → 𝔼₁} (hx : IsGridDesign Ω δ x) (hn : 3 ≤ n)
    {𝔏 σ : ℝ} (h𝔏 : 0 < 𝔏) (hσ : 0 < σ) {est : (Fin n → ℝ) → 𝔼₁ → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y))
    (hu : σ ^ 2 * Real.log n ^ 2 / n ≤ 𝔏 ^ 2) :
    ⨆ f ∈ affineBallClass Ω x 𝔏, fixedDesignRisk x σ est f ≤ ENNReal.ofReal
      (2 * intervalRateConst * 𝔏 ^ (2 / 5 : ℝ) * (σ ^ 2 * Real.log n ^ 2 / n) ^ (4 / 5 : ℝ)) := by
  refine iSup₂_le fun f hf => ?_
  obtain ⟨a, c, hac⟩ := exists_affine_empNorm_lt_of_affineDist_le h𝔏 hf.2
  have hu' : σ ^ 2 * Real.log n ^ 2 / n ≤ (2 * 𝔏) ^ 2 := hu.trans (by nlinarith)
  refine (fixedDesignRisk_intervalGrid_le_rate hΩ hδ hx hn hf.1
    (concaveOn_inner_add_const hΩ a c) hac.le hlse hσ hu').trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : (2 * 𝔏) ^ (2 / 5 : ℝ) ≤ 2 * 𝔏 ^ (2 / 5 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) h𝔏.le]
    have : (2 : ℝ) ^ (2 / 5 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 5 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hC := intervalRateConst_pos
  have hU : 0 ≤ (σ ^ 2 * Real.log n ^ 2 / n) ^ (4 / 5 : ℝ) := by positivity
  calc intervalRateConst * (2 * 𝔏) ^ (2 / 5 : ℝ) * (σ ^ 2 * Real.log n ^ 2 / n) ^ (4 / 5 : ℝ)
      ≤ intervalRateConst * (2 * 𝔏 ^ (2 / 5 : ℝ)) *
          (σ ^ 2 * Real.log n ^ 2 / n) ^ (4 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le) hU
    _ = _ := by ring

end Rate

/-! ### The statement `RiskUpperBoundAffine` for `d = 1` and `F ≥ 2` -/

section Theorem33One

theorem eventually_log_sq_div_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ 2 / n ≤ ε := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (ge_mem_nhds hε)] with n hn
  simpa using hn

/-- The threshold `N_{σ/𝔏}` of the rate form: some `n₀ ≥ 3` with `(log n)²/n ≤ 1/(s² + 1)` for
all `n ≥ n₀` (chosen; any such `n₀` would do). -/
noncomputable def intervalThreshold (s : ℝ) : ℕ :=
  Classical.choose (eventually_atTop.1
    ((eventually_log_sq_div_le (ε := 1 / (s ^ 2 + 1)) (by positivity)).and
      (eventually_ge_atTop 3)))

theorem intervalThreshold_spec (s : ℝ) {n : ℕ} (hn : intervalThreshold s ≤ n) :
    Real.log n ^ 2 / n ≤ 1 / (s ^ 2 + 1) ∧ 3 ≤ n :=
  Classical.choose_spec (eventually_atTop.1
    ((eventually_log_sq_div_le (ε := 1 / (s ^ 2 + 1)) (by positivity)).and
      (eventually_ge_atTop 3))) n hn

theorem sq_mul_log_sq_div_le_of_intervalThreshold_le {𝔏 σ : ℝ} (h𝔏 : 0 < 𝔏) (hσ : 0 < σ)
    {n : ℕ} (hn : intervalThreshold (σ / 𝔏) ≤ n) :
    σ ^ 2 * Real.log n ^ 2 / n ≤ 𝔏 ^ 2 := by
  have h := (intervalThreshold_spec (σ / 𝔏) hn).1
  have h1 : 1 / ((σ / 𝔏) ^ 2 + 1) ≤ 𝔏 ^ 2 / σ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_pow]
    have : (σ ^ 2 / 𝔏 ^ 2) * 𝔏 ^ 2 = σ ^ 2 := by field_simp
    nlinarith [sq_nonneg 𝔏, sq_nonneg σ, mul_pos (pow_pos h𝔏 2) (pow_pos h𝔏 2)]
  have h2 : Real.log n ^ 2 / n ≤ 𝔏 ^ 2 / σ ^ 2 := h.trans h1
  rw [mul_div_assoc]
  calc σ ^ 2 * (Real.log n ^ 2 / n) ≤ σ ^ 2 * (𝔏 ^ 2 / σ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 𝔏 ^ 2 := by field_simp

/-- **The statement `RiskUpperBoundAffine` (Theorem 3.3, p. 2800, display (21)) for `d = 1` and
`F ≥ 2` slabs, proved** (Kur, Gao, Guntuboyina and Sen (2024)): this is the body of
`RiskUpperBoundAffine` of `ConvexRegression/Basic.lean` at `d = 1`, with the range `1 ≤ F ≤ Fmax`
narrowed to `2 ≤ F ≤ Fmax`. For every `r > 0` and `Fmax` there are `κ > 0` (here `κ = 1`), `C > 0`
(here `C = 2 intervalRateConst`, absolute) and `N_{σ/𝔏}` (here `intervalThreshold`) such that for
all `𝔏, σ > 0`, every `F ∈ [2, Fmax]`, every `Ω ⊆ ℝ` satisfying (3) and of the form (14) with
`F` slabs, every `δ ∈ (0, κ]`, the grid design of `Ω` with `n ≥ N_{σ/𝔏}` points and every
least squares selection over `C(Ω)`, `sup_{f ∈ 𝓕^𝔏(Ω)} E_f ℓ²_{Pₙ}(f̂, f) ≤ (21)`. The
normalization, the slab form and `δ ≤ κ` are not used (see
`sup_fixedDesignRisk_affineBallClass_le_intervalGrid`). The case `F = 1` is not covered: the
bound proved has `(log n)²` where the paper has `(log n)^F = log n`. -/
theorem sup_fixedDesignRisk_affineBallClass_le_affineRiskRate_one :
    ∀ r : ℝ, 0 < r → ∀ Fmax : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧
      ∃ N : ℝ → ℕ, ∀ 𝔏 σ : ℝ, 0 < 𝔏 → 0 < σ → ∀ F : ℕ, 2 ≤ F → F ≤ Fmax →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin 1)), IsNormalizedBody r Ω → IsSlabDomain F Ω →
      ∀ δ : ℝ, 0 < δ → δ ≤ κ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 1)),
        IsGridDesign Ω δ x → N (σ / 𝔏) ≤ n →
      ∀ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ Y, IsLSE (convexClass Ω) x Y (est Y)) →
        ⨆ f ∈ affineBallClass Ω x 𝔏, fixedDesignRisk x σ est f ≤
          ENNReal.ofReal (affineRiskRate 1 C 𝔏 σ n F) := by
  intro r _ Fmax
  refine ⟨1, one_pos, 2 * intervalRateConst, by linarith [intervalRateConst_pos],
    intervalThreshold, ?_⟩
  intro 𝔏 σ h𝔏 hσ F hF _ Ω hΩ _ δ hδ _ n x hx hN est hlse
  have hn3 := (intervalThreshold_spec (σ / 𝔏) hN).2
  have hu := sq_mul_log_sq_div_le_of_intervalThreshold_le h𝔏 hσ hN
  refine (sup_fixedDesignRisk_affineBallClass_le_intervalGrid hΩ.1 hδ hx hn3 h𝔏 hσ hlse
    hu).trans (ENNReal.ofReal_le_ofReal ?_)
  have hL1 := intervalGrid_one_le_log hn3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrate : affineRiskRate 1 (2 * intervalRateConst) 𝔏 σ n F = 2 * intervalRateConst *
      𝔏 ^ (2 / 5 : ℝ) * (σ ^ 2 / n * Real.log n ^ F) ^ (4 / 5 : ℝ) := by
    unfold affineRiskRate
    norm_num
  rw [hrate]
  have hLF : Real.log n ^ 2 ≤ Real.log n ^ F := pow_le_pow_right₀ hL1 hF
  have hmono : (σ ^ 2 * Real.log n ^ 2 / n) ^ (4 / 5 : ℝ) ≤
      (σ ^ 2 / n * Real.log n ^ F) ^ (4 / 5 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLF (by positivity)) hn0.le
  have hC := intervalRateConst_pos
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

end Theorem33One

/-! ### Non-vacuity -/

/-- The lattice map `z ↦ z/10` of `ℝ¹`. -/
noncomputable abbrev tenthGridMap : 𝔼₁ ≃ᵃ[ℝ] 𝔼₁ :=
  intervalGridMap 0 (by norm_num : (1 / 10 : ℝ) ≠ 0)

/-- **Non-vacuity** of `fixedDesignRisk_intervalGrid_le`: on the grid `{0, 1/10, …, 1}` of
`Ω = [0, 1]` (the image of `{0, …, 10}` under `z ↦ z/10`, `n = 11` points), for `f₀ = 1`
against `a₀ = 0` (`𝔏 = 1`), some least squares selection exists and obeys the bound. -/
example (σ : ℝ) (hσ : 0 < σ) :
    (parallelepipedPoints ![10] tenthGridMap).card = 11 ∧
    ∃ est : (Fin (parallelepipedPoints ![10] tenthGridMap).card → ℝ) → 𝔼₁ → ℝ,
      (∀ Y, IsLSE (convexClass (parallelepipedDomain ![10] tenthGridMap))
        (finsetEnum (parallelepipedPoints ![10] tenthGridMap)) Y (est Y)) ∧
      fixedDesignRisk (finsetEnum (parallelepipedPoints ![10] tenthGridMap)) σ est
          (fun _ => 1) ≤ ENNReal.ofReal
        (64 * (entropyRateConstOfLtTwo (1 / 2) * σ *
            √(max 1 (intervalEntropyConst (parallelepipedPoints ![10] tenthGridMap).card)) /
              √((parallelepipedPoints ![10] tenthGridMap).card : ℝ)) ^ 2 +
          (8 * (entropyRateConstOfLtTwo (1 / 2) * σ *
            √(max 1 (intervalEntropyConst (parallelepipedPoints ![10] tenthGridMap).card)) /
              √((parallelepipedPoints ![10] tenthGridMap).card : ℝ)) *
              (1 : ℝ) ^ ((1 / 2 : ℝ) / 2)) ^ (4 / (2 + (1 / 2 : ℝ))) +
          16 * Real.pi ^ 2 * σ ^ 2 / (parallelepipedPoints ![10] tenthGridMap).card) := by
  have hT : IsGridEquiv tenthGridMap (1 / 10) := isGridEquiv_latticeAffineEquiv _ _ _
  have hs : ((parallelepipedPoints ![10] tenthGridMap : Finset 𝔼₁) : Set 𝔼₁) =
      gridSet 1 (1 / 10) ∩ parallelepipedDomain ![10] tenthGridMap := by
    rw [parallelepipedDomain, hT.gridSet_inter_image, gridSet_one_inter_rectGridDomain,
      parallelepipedPoints, Finset.coe_map]
    rfl
  have hx := isGridDesign_finsetEnum hs
  have hconv := convex_parallelepipedDomain ![10] tenthGridMap
  have hcard : (parallelepipedPoints ![10] tenthGridMap).card = 11 := by
    rw [card_parallelepipedPoints]
    simp
  obtain ⟨est, hest⟩ := exists_isLSE_selection_convexClass hconv fun i => by
    have : finsetEnum (parallelepipedPoints ![10] tenthGridMap) i ∈ range (finsetEnum _) :=
      mem_range_self i
    rw [hx.2] at this
    exact this.2
  have hn : 0 < (parallelepipedPoints ![10] tenthGridMap).card := by rw [hcard]; norm_num
  have hn' : ((parallelepipedPoints ![10] tenthGridMap).card : ℝ) ≠ 0 := by
    exact_mod_cast hn.ne'
  have hL : empNorm (finsetEnum (parallelepipedPoints ![10] tenthGridMap)) (fun _ => 1) 0 = 1 := by
    simp [empNorm, empSq, hn']
  exact ⟨hcard, est, hest, fixedDesignRisk_intervalGrid_le hconv (by norm_num) hx hn
    (convexOn_const 1 hconv) (concaveOn_const 0 hconv) hL.le hest hσ⟩

end EmpiricalProcess.ConvexRegression
