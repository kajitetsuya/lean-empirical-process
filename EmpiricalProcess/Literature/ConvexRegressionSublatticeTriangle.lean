/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegressionBoxCover

/-!
# Kur, Gao, Guntuboyina and Sen (2024): lattice triangles whose edges span a sublattice

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815: the entropy bound (46)
(p. 2807) and Theorem 3.3 (p. 2800, display (21), first case, `d = 2`) for the grid design
`δℤ² ∩ Ω` of Section 2.2 (display (15)) on every **lattice triangle**
`Ω = T({z : z₀, z₁ ≥ 0, z₀ + z₁ ≤ N})`, `T` an affine equivalence carrying `ℤ²` **into** (not
necessarily onto) `δℤ²` (`IsSublatticeMap`). This removes the restriction of
`hasLocalEntropy_triangle` (`ConvexRegressionBoxCover.lean`) to maps onto `δℤ²`, that is to
triangles whose edge vectors (divided by `N`) span all of `δℤ²`.

Every nondegenerate triangle with vertices `δp, δq, δs ∈ δℤ²` is of this form: with `N = 1`,
`B` the integer matrix with columns `q − p` and `s − p` and `T = intMatrixAffineEquiv` (the map
`z ↦ δ(Bz + p)`), and more generally with `N` any common divisor of the coordinates of the two
edge vectors; `T` is a sublattice map with `D = |det B|`
(`isSublatticeMap_intMatrixAffineEquiv`).

## Construction

`L = T⁻¹(δℤ²)` is a lattice between `ℤ²` and `(1/D)ℤ²`, the disjoint union of the cosets
`r + ℤ²` over the representatives `r ∈ [0, 1)²` (`cosetReps`). For such `r`, with
`c(r) = ⌈r₀ + r₁⌉ ∈ {0, 1, 2}` (`triangleDrop`), the points of `r + ℤ²` in the triangle of size
`N` are exactly `r + m` with `m` an integer point of the triangle of size `N − c(r)`
(`triangleDrop_le_and_mem`, `add_mem_triangleDomain`); the shifted triangle lies in the
original one. Each such integer grid is covered by the three vertex parallelograms of
`exists_triangleMap_eq`, so the grid of `Ω` is covered by the `3 · #{r}` parallelogram grids
`T(r + triangleMap (N − c(r)) k ({0, …, ⌊(N − c(r))/2⌋}²))` (`coe_triangleCosetPoints`), each
inside `Ω` (`parallelepipedDomain_triangleCoset_subset`). Grids of distinct cosets are
disjoint (`cosetReps_eq_of_add_eq`), so a point lies in at most three of them and the overlap
constant is `3 · 11²`, as for unimodular triangles (`triangleCoset_overlap`).

## Main results

* `IsSublatticeMap.exists_cosetReps_add_eq`, `cosetReps_eq_of_add_eq`: the coset decomposition
  of `T⁻¹(δℤᵈ)` (any `d`).
* `coe_triangleCosetPoints`: the grid of `Ω` is the union of the `3 · #{r}` parallelogram grids.
* `hasLocalEntropy_sublatticeTriangle`: **(46) on the grid of every lattice triangle**, with
  `A = sublatticeTriangleEntropyConst N c n ≍ c (log N)² log n`, `c` the number of coset
  representatives.
* `fixedDesignRisk_sublatticeTriangle_le`: **Theorem 3.3 (`d = 2`) there**, for every least
  squares selection over `C(Ω)`, with no entropy premise.
* `hasLocalEntropy_intMatrixTriangle`, `fixedDesignRisk_intMatrixTriangle_le`: the same for
  `T(z) = δ(Bz + p)`, `B ∈ ℤ^{2×2}`, `det B ≠ 0`, with `c` replaced by `|det B|`.
* Non-vacuity: the triangle `diamondEquiv({z₀, z₁ ≥ 0, z₀ + z₁ ≤ 4})` with vertices `0`,
  `(4, −4)`, `(4, 4)` and spacing `δ = 1`, whose edge vectors span the index-2 sublattice
  `{w : w₀ + w₁ even}` (two coset representatives), with `𝔏 = 1`.

## Deviations

* As for sublattice parallelepipeds (`hasLocalEntropy_sublattice`), the constant grows linearly
  in the number `c ≤ |det B|` of coset representatives, so the bound is uniform over lattice
  triangles with a bounded coset count, not over all triangles of the form (14) as the paper's
  `C_d (log n)^F`, `F = 3`. For `c = 1` it is `triangleEntropyConst N n` of
  `hasLocalEntropy_triangle`. In `N`, `A ≍ (log N)² log n ≍ (log n)³ = (log n)^F`.
* The decomposition is not the paper's (Supplement, Lemma C.7 and the boundary step of the
  proof of Theorem 4.11, pp. 37–38); no lattice-point count in general convex cells is used.
* The normalization (3) is not imposed, `δ` is arbitrary, and there is no threshold `n ≥ N_{d,σ/L}`.
-/

namespace EmpiricalProcess.ConvexRegression

open Set

/-! ### The coset decomposition of `T⁻¹(δℤᵈ)` -/

section CosetDecomposition

variable {d : ℕ} {T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)} {δ : ℝ} {D : ℕ}

/-- **Every point of `T⁻¹(δℤᵈ)` is a coset representative plus an integer vector**: if `T`
carries `ℤᵈ` into `δℤᵈ` with `T⁻¹(δℤᵈ) ⊆ (1/D)ℤᵈ` and `T z ∈ δℤᵈ`, then `z = r + m` with
`r ∈ cosetReps T δ D` (so `r ∈ [0, 1)ᵈ`) and `m ∈ ℤᵈ`. -/
theorem IsSublatticeMap.exists_cosetReps_add_eq (hT : IsSublatticeMap T δ D)
    {z : EuclideanSpace ℝ (Fin d)} (hz : T z ∈ gridSet d δ) :
    ∃ r ∈ cosetReps T δ D, ∃ m ∈ gridSet d 1, r + m = z := by
  choose a ha using hT.preimage_subset z hz
  set r : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k => Int.fract (z k) with hr_def
  set m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k => ((⌊z k⌋ : ℤ) : ℝ) with hm_def
  have hrm : r + m = z := by
    ext k
    simp [r, m, Int.fract_add_floor]
  have hm1 : m ∈ gridSet d 1 := fun k => ⟨⌊z k⌋, by simp [m]⟩
  have hTr : T r ∈ gridSet d δ := by
    rw [← hT.add_mem_iff r hm1, hrm]
    exact hz
  refine ⟨r, mem_cosetReps.2 ⟨⟨fun k => ⟨(a k % (D : ℤ)).toNat,
      (fract_intCast_mul_one_div (a k) hT.pos).2⟩, ?_⟩, hTr⟩, m, hm1, hrm⟩
  ext k
  have hf := (fract_intCast_mul_one_div (a k) hT.pos).1
  rw [← ha k] at hf
  simp [r, hf]

/-- **Coset representatives are unique**: `r + m = r' + m'` with `r, r'` coset representatives
(in `[0, 1)ᵈ`) and `m, m' ∈ ℤᵈ` forces `r = r'`. -/
theorem cosetReps_eq_of_add_eq {r r' m m' : EuclideanSpace ℝ (Fin d)}
    (hr : r ∈ cosetReps T δ D) (hr' : r' ∈ cosetReps T δ D) (hm : m ∈ gridSet d 1)
    (hm' : m' ∈ gridSet d 1) (h : r + m = r' + m') : r = r' := by
  refine PiLp.ext fun k => ?_
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) => Int.fract (v k)) h
  obtain ⟨a, ha⟩ := hm k
  obtain ⟨b, hb⟩ := hm' k
  simp only [PiLp.add_apply, ha, hb, mul_one, Int.fract_add_intCast] at hk
  rwa [Int.fract_eq_self.2 (cosetReps_bounds hr k),
    Int.fract_eq_self.2 (cosetReps_bounds hr' k)] at hk

theorem zero_mem_cosetReps (hT : IsSublatticeMap T δ D) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ cosetReps T δ D := by
  refine mem_cosetReps.2 ⟨⟨fun _ => ⟨0, hT.pos⟩, ?_⟩, hT.map_int 0 (zero_mem_gridSet 1)⟩
  ext k
  simp

end CosetDecomposition

/-! ### Shifted lattice triangles -/

section TriangleShift

/-- The drop `c(r) = ⌈r₀ + r₁⌉` (as a natural number; `c(r) ∈ {0, 1, 2}` for `r ∈ [0, 1)²`): the
points of `r + ℤ²` in the triangle of size `N` are `r` plus the integer points of the triangle
of size `N − c(r)`. -/
noncomputable def triangleDrop (r : EuclideanSpace ℝ (Fin 2)) : ℕ := (⌈r 0 + r 1⌉).toNat

theorem le_triangleDrop (r : EuclideanSpace ℝ (Fin 2)) : r 0 + r 1 ≤ triangleDrop r := by
  unfold triangleDrop
  have h1 := Int.le_ceil (r 0 + r 1)
  have h2 : (⌈r 0 + r 1⌉ : ℤ) ≤ ((⌈r 0 + r 1⌉).toNat : ℤ) := Int.self_le_toNat _
  have h3 : ((⌈r 0 + r 1⌉ : ℤ) : ℝ) ≤ (((⌈r 0 + r 1⌉).toNat : ℤ) : ℝ) := by exact_mod_cast h2
  rw [Int.cast_natCast] at h3
  linarith

/-- The triangle of size `N − c(r)` shifted by `r ≥ 0` lies in the triangle of size `N`. -/
theorem add_mem_triangleDomain {N : ℕ} {r z : EuclideanSpace ℝ (Fin 2)} (hr0 : 0 ≤ r 0)
    (hr1 : 0 ≤ r 1) (hN : triangleDrop r ≤ N) (hz : z ∈ triangleDomain (N - triangleDrop r)) :
    r + z ∈ triangleDomain N := by
  obtain ⟨h0, h1, h2⟩ := hz
  have hc := le_triangleDrop r
  rw [Nat.cast_sub hN] at h2
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply] <;> linarith

/-- **The points of a coset in the triangle**: if `r ∈ [0, 1)²`, `m ∈ ℤ²` and `r + m` lies in the
triangle of size `N`, then `c(r) ≤ N` and `m` lies in the triangle of size `N − c(r)`. -/
theorem triangleDrop_le_and_mem {N : ℕ} {r m : EuclideanSpace ℝ (Fin 2)}
    (hr : ∀ k, 0 ≤ r k ∧ r k < 1) (hm : m ∈ gridSet 2 1) (hz : r + m ∈ triangleDomain N) :
    triangleDrop r ≤ N ∧ m ∈ triangleDomain (N - triangleDrop r) := by
  obtain ⟨a, ha⟩ := hm 0
  obtain ⟨b, hb⟩ := hm 1
  rw [mul_one] at ha hb
  obtain ⟨t0, t1, t2⟩ := hz
  simp only [PiLp.add_apply, ha, hb] at t0 t1 t2
  obtain ⟨r0, r0'⟩ := hr 0
  obtain ⟨r1, r1'⟩ := hr 1
  have ia : 0 ≤ a := by
    have : ((-1 : ℤ) : ℝ) < a := by push_cast; linarith
    have : (-1 : ℤ) < a := by exact_mod_cast this
    omega
  have ib : 0 ≤ b := by
    have : ((-1 : ℤ) : ℝ) < b := by push_cast; linarith
    have : (-1 : ℤ) < b := by exact_mod_cast this
    omega
  have hceil : ⌈r 0 + r 1⌉ ≤ (N : ℤ) - a - b := by
    rw [Int.ceil_le]
    push_cast
    linarith
  have hc0 : 0 ≤ ⌈r 0 + r 1⌉ := Int.ceil_nonneg (by linarith)
  have hdrop : (triangleDrop r : ℤ) = ⌈r 0 + r 1⌉ := Int.toNat_of_nonneg hc0
  have hle : triangleDrop r ≤ N := by omega
  refine ⟨hle, ?_, ?_, ?_⟩
  · rw [ha]
    simpa using (Int.cast_nonneg ia : (0 : ℝ) ≤ a)
  · rw [hb]
    simpa using (Int.cast_nonneg ib : (0 : ℝ) ≤ b)
  · rw [ha, hb, Nat.cast_sub hle]
    have h1 : a + b ≤ (N : ℤ) - triangleDrop r := by omega
    have h2 : ((a + b : ℤ) : ℝ) ≤ (((N : ℤ) - triangleDrop r : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith

end TriangleShift

/-! ### The cover of the grid of a lattice triangle -/

section SublatticeTriangle

variable {N : ℕ} {T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {δ : ℝ} {D : ℕ}

variable (N T δ D) in
/-- The coset representatives `r` whose coset meets the triangle of size `N`: `c(r) ≤ N`. -/
noncomputable def triangleReps : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact (cosetReps T δ D).filter fun r => triangleDrop r ≤ N

variable (N T δ D) in
/-- The index type of the parallelogram grids: a coset representative and a vertex. -/
abbrev TriangleCosetIndex := {r // r ∈ triangleReps N T δ D} × Fin 3

variable (N T) in
/-- The piece map `z ↦ T(r + triangleMap (N − c(r)) k z)`. -/
noncomputable def triangleCosetMap (r : EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (triangleMap (N - triangleDrop r) k).trans (sublatticePieceMap T r)

theorem triangleCosetMap_apply (r : EuclideanSpace ℝ (Fin 2)) (k : Fin 3)
    (z : EuclideanSpace ℝ (Fin 2)) :
    triangleCosetMap N T r k z = T (r + triangleMap (N - triangleDrop r) k z) := by
  rw [triangleCosetMap, AffineEquiv.trans_apply, sublatticePieceMap_apply]

variable (N) in
/-- The sides `⌊(N − c(r))/2⌋` of the square carried onto the vertex parallelograms. -/
noncomputable abbrev triangleCosetSides (r : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℕ :=
  ![(N - triangleDrop r) / 2, (N - triangleDrop r) / 2]

variable (N T δ D) in
/-- The union of the `3 · #{r}` parallelogram grids
`T(r + triangleMap (N − c(r)) k ({0, …, ⌊(N − c(r))/2⌋}²))`. -/
noncomputable abbrev triangleCosetPoints : Finset (EuclideanSpace ℝ (Fin 2)) :=
  boxCoverPoints (fun i : TriangleCosetIndex N T δ D => triangleCosetSides N i.1.1)
    (fun i => triangleCosetMap N T i.1.1 i.2)

theorem triangleMap_mem_gridSet (M : ℕ) (k : Fin 3) {m : EuclideanSpace ℝ (Fin 2)}
    (hm : m ∈ rectGridPoints ![M / 2, M / 2]) : triangleMap M k m ∈ gridSet 2 1 :=
  (isGridEquiv_latticeAffineEquiv _ _ _ m).2 (mem_rectGridPoints_iff.1 hm).1

theorem triangleMap_mem_triangleDomain (M : ℕ) (k : Fin 3) {m : EuclideanSpace ℝ (Fin 2)}
    (hm : m ∈ rectGridDomain ![M / 2, M / 2]) : triangleMap M k m ∈ triangleDomain M :=
  image_triangleMap_subset M k ⟨m, hm, rfl⟩

/-- **The grid of a lattice triangle is a union of parallelogram grids**:
`δℤ² ∩ T(triangle of size N) = ⋃_{r, k} T(r + triangleMap (N − c(r)) k ({0, …,
⌊(N − c(r))/2⌋}²))`, for every `T` carrying `ℤ²` into `δℤ²` (`IsSublatticeMap`). -/
theorem coe_triangleCosetPoints (hT : IsSublatticeMap T δ D) :
    (triangleCosetPoints N T δ D : Set (EuclideanSpace ℝ (Fin 2))) =
      gridSet 2 δ ∩ T '' triangleDomain N := by
  ext w
  rw [Finset.mem_coe, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨r, hr⟩, k⟩, hw⟩
    obtain ⟨m, hm, rfl⟩ := mem_parallelepipedPoints_iff.1 hw
    obtain ⟨hrc, hrN⟩ := Finset.mem_filter.1 hr
    have hg := triangleMap_mem_gridSet (N - triangleDrop r) k hm
    have ht := triangleMap_mem_triangleDomain (N - triangleDrop r) k
      (mem_rectGridPoints_iff.1 hm).2
    rw [triangleCosetMap_apply]
    refine ⟨?_, r + triangleMap (N - triangleDrop r) k m,
      add_mem_triangleDomain (cosetReps_bounds hrc 0).1 (cosetReps_bounds hrc 1).1 hrN ht, rfl⟩
    rw [hT.add_mem_iff r hg]
    exact (mem_cosetReps.1 hrc).2
  · rintro ⟨hw, z, hz, rfl⟩
    obtain ⟨r, hrc, m, hm, rfl⟩ := hT.exists_cosetReps_add_eq hw
    obtain ⟨hrN, hmt⟩ := triangleDrop_le_and_mem (cosetReps_bounds hrc) hm hz
    obtain ⟨k, m', hm', hkm⟩ := exists_triangleMap_eq hm hmt
    exact ⟨⟨⟨r, Finset.mem_filter.2 ⟨hrc, hrN⟩⟩, k⟩,
      mem_parallelepipedPoints_iff.2 ⟨m', hm', by rw [triangleCosetMap_apply, hkm]⟩⟩

/-- Each parallelogram lies in the triangle. -/
theorem parallelepipedDomain_triangleCoset_subset (i : TriangleCosetIndex N T δ D) :
    parallelepipedDomain (triangleCosetSides N i.1.1) (triangleCosetMap N T i.1.1 i.2) ⊆
      T '' triangleDomain N := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hrc, hrN⟩ := Finset.mem_filter.1 i.1.2
  exact ⟨_, add_mem_triangleDomain (cosetReps_bounds hrc 0).1 (cosetReps_bounds hrc 1).1 hrN
    (triangleMap_mem_triangleDomain _ i.2 hz), (triangleCosetMap_apply _ _ _).symm⟩

/-- A grid point lies in at most three of the parallelogram grids (the coset is determined). -/
theorem triangleCoset_overlap (x : EuclideanSpace ℝ (Fin 2)) :
    (10 + 1) ^ 2 * Nat.card {i : TriangleCosetIndex N T δ D //
      x ∈ parallelepipedPoints (triangleCosetSides N i.1.1) (triangleCosetMap N T i.1.1 i.2)} ≤
      3 * 11 ^ 2 := by
  have hinj : Function.Injective (fun i : {i : TriangleCosetIndex N T δ D //
      x ∈ parallelepipedPoints (triangleCosetSides N i.1.1) (triangleCosetMap N T i.1.1 i.2)} =>
        i.1.2) := by
    rintro ⟨⟨⟨r, hr⟩, k⟩, hx⟩ ⟨⟨⟨r', hr'⟩, k'⟩, hx'⟩ hk
    simp only at hk
    subst hk
    obtain ⟨m, hm, hmx⟩ := mem_parallelepipedPoints_iff.1 hx
    obtain ⟨m', hm2, hmx'⟩ := mem_parallelepipedPoints_iff.1 hx'
    rw [triangleCosetMap_apply] at hmx hmx'
    have hrr := cosetReps_eq_of_add_eq (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr').1
      (triangleMap_mem_gridSet _ k hm) (triangleMap_mem_gridSet _ k hm2)
      (T.injective (hmx.trans hmx'.symm))
    subst hrr
    rfl
  have h := Nat.card_le_card_of_injective _ hinj
  have h3 : Nat.card (Fin 3) = 3 := Nat.card_eq_fintype_card.trans (Fintype.card_fin 3)
  rw [h3] at h
  calc (10 + 1) ^ 2 * _ ≤ (10 + 1) ^ 2 * 3 := Nat.mul_le_mul_left _ h
    _ = 3 * 11 ^ 2 := by norm_num

theorem sum_prod_triangleCosetSides_le :
    ∑ i : TriangleCosetIndex N T δ D,
        ∏ j, (2 * Nat.log 2 (triangleCosetSides N i.1.1 j) + 10 : ℝ) ≤
      3 * (cosetReps T δ D).card * (2 * Nat.log 2 (N / 2) + 10 : ℝ) ^ 2 := by
  classical
  calc ∑ i : TriangleCosetIndex N T δ D,
        ∏ j, (2 * Nat.log 2 (triangleCosetSides N i.1.1 j) + 10 : ℝ)
      ≤ ∑ _i : TriangleCosetIndex N T δ D, (2 * Nat.log 2 (N / 2) + 10 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Fin.prod_univ_two]
        have h1 : Nat.log 2 ((N - triangleDrop i.1.1) / 2) ≤ Nat.log 2 (N / 2) :=
          Nat.log_mono_right (Nat.div_le_div_right (Nat.sub_le _ _))
        have h2 : (Nat.log 2 ((N - triangleDrop i.1.1) / 2) : ℝ) ≤ Nat.log 2 (N / 2) := by
          exact_mod_cast h1
        simp only [triangleCosetSides, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = (Fintype.card (TriangleCosetIndex N T δ D) : ℝ) *
          (2 * Nat.log 2 (N / 2) + 10 : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 3 * (cosetReps T δ D).card * (2 * Nat.log 2 (N / 2) + 10 : ℝ) ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
        have hc : (triangleReps N T δ D).card ≤ (cosetReps T δ D).card :=
          Finset.card_filter_le _ _
        have hc' : ((triangleReps N T δ D).card : ℝ) ≤ (cosetReps T δ D).card := by
          exact_mod_cast hc
        push_cast
        have hp : (0 : ℝ) ≤ (2 * Nat.log 2 (N / 2) + 10 : ℝ) ^ 2 := by positivity
        nlinarith

variable (N) in
/-- The constant of (46) on the grid of a lattice triangle of size `N` with `c` coset
representatives and `n` points: `boxCoverEntropyConst` with `3c (2 ⌊log₂ ⌊N/2⌋⌋ + 10)²` pieces
and overlap constant `3 · 11²`, that is
`3c (2 ⌊log₂ ⌊N/2⌋⌋ + 10)² (log((3 · 11² + 1) n + 1) + flatEntropyConst 2 16⁻² 126 (3 · 11²))`.
For `c = 1` it is `triangleEntropyConst N n`. -/
noncomputable def sublatticeTriangleEntropyConst (c n : ℕ) : ℝ :=
  boxCoverEntropyConst 2 (3 * c * (2 * Nat.log 2 (N / 2) + 10 : ℝ) ^ 2) (3 * 11 ^ 2) n

theorem sublatticeTriangleEntropyConst_one (n : ℕ) :
    sublatticeTriangleEntropyConst N 1 n = triangleEntropyConst N n := by
  simp [sublatticeTriangleEntropyConst, triangleEntropyConst]

theorem sublatticeTriangleEntropyConst_mono {c c' : ℕ} (h : c ≤ c') (n : ℕ) :
    sublatticeTriangleEntropyConst N c n ≤ sublatticeTriangleEntropyConst N c' n := by
  refine boxCoverEntropyConst_mono ?_ _ _
  have : (c : ℝ) ≤ c' := by exact_mod_cast h
  have hp : (0 : ℝ) ≤ (2 * Nat.log 2 (N / 2) + 10 : ℝ) ^ 2 := by positivity
  nlinarith

theorem pos_of_isGridDesign_sublatticeTriangle (hT : IsSublatticeMap T δ D) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : IsGridDesign (T '' triangleDomain N) δ x) :
    0 < n := by
  have h : T 0 ∈ range x := by
    rw [hx.2]
    exact ⟨hT.map_int 0 (zero_mem_gridSet 1), 0, ⟨by simp, by simp, by simp⟩, rfl⟩
  obtain ⟨i, -⟩ := h
  exact Fin.pos i

/-- **The entropy bound (46) on the grid of a lattice triangle, with no premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2807, display (46), for `d = 2`, the triangle
`Ω = T({z : z₀, z₁ ≥ 0, z₀ + z₁ ≤ N})` with `T` carrying `ℤ²` into `δℤ²` and
`T⁻¹(δℤ²) ⊆ (1/D)ℤ²` (`IsSublatticeMap`), a polytope of the form (14) with `F = 3`
(`isSlabDomain_image_triangleDomain`), and its grid design with spacing `δ`): for every `f₀`,
every concave (e.g. affine) `a₀` on `Ω` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏` and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{d/2}` for
`0 < ε ≤ t + 𝔏`, with `A = sublatticeTriangleEntropyConst N c n ≍ c (log N)² log n`, `c` the
number of coset representatives of `T⁻¹(δℤ²)/ℤ²` (`c ≤ D²`, and `c ≤ |det B|` for
`z ↦ δ(Bz + p)`). The paper has `C_d (log n)^F = C (log n)³`, uniform over all such `Ω`; here
the constant grows linearly in `c`. -/
theorem hasLocalEntropy_sublatticeTriangle (hT : IsSublatticeMap T δ D) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : IsGridDesign (T '' triangleDomain N) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (ha₀ : ConcaveOn ℝ (T '' triangleDomain N) a₀)
    {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass (T '' triangleDomain N)) x f₀ t (t + 𝔏)
      (sublatticeTriangleEntropyConst N (cosetReps T δ D).card n) ((2 : ℕ) / 2) := by
  have : Nonempty (TriangleCosetIndex N T δ D) :=
    ⟨(⟨0, Finset.mem_filter.2 ⟨zero_mem_cosetReps hT, by simp [triangleDrop]⟩⟩, 0)⟩
  have hP : Finset.univ.image x = triangleCosetPoints N T δ D := by
    rw [← Finset.coe_inj, coe_triangleCosetPoints hT, Finset.coe_image, Finset.coe_univ,
      image_univ, hx.2]
  have h := hasLocalEntropy_boxCover
    (fun i : TriangleCosetIndex N T δ D => triangleCosetSides N i.1.1)
    (fun i => triangleCosetMap N T i.1.1 i.2) (by norm_num)
    (fun i => parallelepipedDomain_triangleCoset_subset i) (M' := 3 * 11 ^ 2)
    (fun x _ => triangleCoset_overlap x) hx.1 hP ha₀ h𝔏 ht
  exact h.mono_const (boxCoverEntropyConst_mono sum_prod_triangleCosetSides_le _ _)

open Real in
/-- **Theorem 3.3 (`d = 2`) on the grid of a lattice triangle, with no entropy premise** (Kur,
Gao, Guntuboyina and Sen (2024), p. 2800, display (21), first case; `x` the grid design with
spacing `δ` of `Ω = T({z : z₀, z₁ ≥ 0, z₀ + z₁ ≤ N})`, `T` carrying `ℤ²` into `δℤ²` with
`T⁻¹(δℤ²) ⊆ (1/D)ℤ²`). For every `f₀` convex on `Ω`, every concave (e.g. affine) `a₀` with
`ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`, `σ > 0` and every least squares selection over `C(Ω)`: with
`A = max(1, sublatticeTriangleEntropyConst N c n)`, `c` the number of coset representatives,
and `c' = c'₁ σ √A/√n`, `E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c'² + (8 c' 𝔏^{1/2})^{4/3} + 16 π² σ²/n`. The
case `a₀` affine with `ℓ_{Pₙ}(f₀, a₀) ≤ L` is `f₀ ∈ 𝓕^L(Ω)` up to the infimum in (9); the
bound holds for every `N` and `δ`, with no threshold `n ≥ N_{d,σ/L}`. -/
theorem fixedDesignRisk_sublatticeTriangle_le (hT : IsSublatticeMap T δ D) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : IsGridDesign (T '' triangleDomain N) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₀ : f₀ ∈ convexClass (T '' triangleDomain N))
    (ha₀ : ConcaveOn ℝ (T '' triangleDomain N) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (T '' triangleDomain N)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
          √(max 1 (sublatticeTriangleEntropyConst N (cosetReps T δ D).card n)) / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
          √(max 1 (sublatticeTriangleEntropyConst N (cosetReps T δ D).card n)) / √n) *
          𝔏 ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n) :=
  fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass _) hf₀ hlse hσ
    (pos_of_isGridDesign_sublatticeTriangle hT hx) (le_max_left _ _) (by norm_num)
    (by norm_num) ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => (hasLocalEntropy_sublatticeTriangle hT hx ha₀ h𝔏 ht).mono_const
      (le_max_right _ _)

/-- **(46) on the grid of an integer-matrix triangle** `δ(B {z₀, z₁ ≥ 0, z₀ + z₁ ≤ N} + p)`,
`B ∈ ℤ^{2×2}` with `det B ≠ 0`, `p ∈ ℤ²`, `δ ≠ 0` (Kur, Gao, Guntuboyina and Sen (2024),
p. 2807, display (46), `d = 2`): `hasLocalEntropy_sublatticeTriangle` with the coset count
replaced by `|det B|` (`card_cosetReps_intMatrixAffineEquiv_le`). With `N = 1` this covers every
nondegenerate triangle with vertices in `δℤ²`. -/
theorem hasLocalEntropy_intMatrixTriangle {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.det ≠ 0)
    (p : Fin 2 → ℤ) (hδ : δ ≠ 0) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGridDesign (intMatrixAffineEquiv hB p hδ '' triangleDomain N) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ha₀ : ConcaveOn ℝ (intMatrixAffineEquiv hB p hδ '' triangleDomain N) a₀)
    {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass (intMatrixAffineEquiv hB p hδ '' triangleDomain N)) x f₀ t
      (t + 𝔏) (sublatticeTriangleEntropyConst N B.det.natAbs n) ((2 : ℕ) / 2) :=
  (hasLocalEntropy_sublatticeTriangle (isSublatticeMap_intMatrixAffineEquiv hB p hδ) hx ha₀ h𝔏
    ht).mono_const (sublatticeTriangleEntropyConst_mono
      (card_cosetReps_intMatrixAffineEquiv_le hB p hδ) n)

open Real in
/-- **Theorem 3.3 (`d = 2`) on the grid of an integer-matrix triangle**
`δ(B {z₀, z₁ ≥ 0, z₀ + z₁ ≤ N} + p)` (Kur, Gao, Guntuboyina and Sen (2024), p. 2800,
display (21), first case): `fixedDesignRisk_sublatticeTriangle_le` with
`A = max(1, sublatticeTriangleEntropyConst N |det B| n)`. -/
theorem fixedDesignRisk_intMatrixTriangle_le {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.det ≠ 0)
    (p : Fin 2 → ℤ) (hδ : δ ≠ 0) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGridDesign (intMatrixAffineEquiv hB p hδ '' triangleDomain N) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : f₀ ∈ convexClass (intMatrixAffineEquiv hB p hδ '' triangleDomain N))
    (ha₀ : ConcaveOn ℝ (intMatrixAffineEquiv hB p hδ '' triangleDomain N) a₀) {𝔏 : ℝ}
    (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {σ : ℝ} {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (intMatrixAffineEquiv hB p hδ '' triangleDomain N)) x Y
      (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
          √(max 1 (sublatticeTriangleEntropyConst N B.det.natAbs n)) / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
          √(max 1 (sublatticeTriangleEntropyConst N B.det.natAbs n)) / √n) *
          𝔏 ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n) :=
  fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass _) hf₀ hlse hσ
    (pos_of_isGridDesign_sublatticeTriangle (isSublatticeMap_intMatrixAffineEquiv hB p hδ) hx)
    (le_max_left _ _) (by norm_num) (by norm_num) ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => (hasLocalEntropy_intMatrixTriangle hB p hδ hx ha₀ h𝔏 ht).mono_const
      (le_max_right _ _)

end SublatticeTriangle

/-! ### Non-vacuity: a triangle whose edges span an index-2 sublattice -/

section SublatticeTriangleExample

/-- The grid of the triangle `diamondEquiv({z₀, z₁ ≥ 0, z₀ + z₁ ≤ 4})`, with vertices `0`,
`(4, −4)` and `(4, 4)`. -/
noncomputable abbrev diamondTrianglePoints : Finset (EuclideanSpace ℝ (Fin 2)) :=
  triangleCosetPoints 4 diamondEquiv 1 diamondMatrix.det.natAbs

/-- The vertices of `diamondEquiv({z₀, z₁ ≥ 0, z₀ + z₁ ≤ 4})`: the edge vectors `(4, −4)` and
`(4, 4)` are `4` times the columns of `diamondMatrix`, which span the index-2 sublattice
`{w : w₀ + w₁ even}` of `ℤ²`. -/
example : diamondEquiv (WithLp.toLp 2 ![4, 0]) = WithLp.toLp 2 ![4, -4] ∧
    diamondEquiv (WithLp.toLp 2 ![0, 4]) = WithLp.toLp 2 ![4, 4] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [diamondEquiv, intMatrixAffineEquiv_apply, diamondMatrix, Fin.sum_univ_two]

/-- **Non-vacuity**: on the grid of the triangle `diamondEquiv({z₀, z₁ ≥ 0, z₀ + z₁ ≤ 4})`
(spacing `δ = 1`; its edge vectors span a sublattice of index `2`, so the triangle is not the
image of the standard triangle under a map onto `ℤ²` and `fixedDesignRisk_triangle_le` does not
apply), a polytope of the form (14) with `F = 3`, with exactly two coset representatives, for
the affine `f₀ = 1` against `a₀ = 0` (`𝔏 = 1`), some least squares selection exists and obeys
the bound of `fixedDesignRisk_sublatticeTriangle_le`. -/
example (σ : ℝ) (hσ : 0 < σ) :
    IsSlabDomain 3 (diamondEquiv '' triangleDomain 4) ∧
    (cosetReps diamondEquiv 1 diamondMatrix.det.natAbs).card = 2 ∧
    ∃ est : (Fin diamondTrianglePoints.card → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ Y, IsLSE (convexClass (diamondEquiv '' triangleDomain 4))
        (finsetEnum diamondTrianglePoints) Y (est Y)) ∧
      empNorm (finsetEnum diamondTrianglePoints) (fun _ => 1) 0 = 1 ∧
      fixedDesignRisk (finsetEnum diamondTrianglePoints) σ est (fun _ => 1) ≤ ENNReal.ofReal
        (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (sublatticeTriangleEntropyConst 4 2 diamondTrianglePoints.card)) /
              √(diamondTrianglePoints.card : ℝ)) ^ 2 +
          (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (sublatticeTriangleEntropyConst 4 2 diamondTrianglePoints.card)) /
              √(diamondTrianglePoints.card : ℝ)) *
            (1 : ℝ) ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
          16 * Real.pi ^ 2 * σ ^ 2 / diamondTrianglePoints.card) := by
  have hx : IsGridDesign (diamondEquiv '' triangleDomain 4) 1
      (finsetEnum diamondTrianglePoints) :=
    isGridDesign_finsetEnum (coe_triangleCosetPoints isSublatticeMap_diamondEquiv)
  obtain ⟨est, hest⟩ := exists_isLSE_selection_triangle hx
  have hconv : Convex ℝ (diamondEquiv '' triangleDomain 4) :=
    (convex_triangleDomain 4).affine_image diamondEquiv.toAffineMap
  have hn := pos_of_isGridDesign_sublatticeTriangle isSublatticeMap_diamondEquiv hx
  have hn' : (diamondTrianglePoints.card : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL : empNorm (finsetEnum diamondTrianglePoints) (fun _ => 1) 0 = 1 := by
    simp [empNorm, empSq, hn']
  have hc := card_cosetReps_diamondEquiv
  refine ⟨isSlabDomain_image_triangleDomain 4 diamondEquiv, hc, est, hest, hL, ?_⟩
  have h := fixedDesignRisk_sublatticeTriangle_le isSublatticeMap_diamondEquiv hx
    (convexOn_const 1 hconv) (concaveOn_const 0 hconv) hL.le hest hσ
  rwa [hc] at h

end SublatticeTriangleExample

end EmpiricalProcess.ConvexRegression
