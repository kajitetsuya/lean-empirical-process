/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.Discrete
import EmpiricalProcess.ConvexRegression.Bronstein
import EmpiricalProcess.ConvexRegression.LowerBound

/-!
# Kur, Gao, Guntuboyina and Sen (2024), Theorem 4.11 on all of `Ω`

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, Theorem 4.11 (p. 2809,
display (52)) and the entropy bounds (46) and (48) (p. 2807) derived from it; Supplement,
Appendix C.6–C.7, pp. 31–38. The library proves (52) on a user-chosen interior core
(`ConvexRegression/Discrete.lean`); this file treats the whole of `Ω`, including the boundary
layer, and derives (46) and (48), hence the risk bounds of Theorems 3.3, 3.5 and the lower bound
of Theorem 3.6, given a `FlatDecomposition` of the design in place of the entropy premise. The
bounds are only as good as the number of pieces `Δ.card`: the trivial decomposition (no flat
pieces, every point exceptional) always exists and gives `A ≍ n log n`; the paper's rates need
`Δ.card ≍ (log n)^F`.

## Main results

* `exists_flatPieceNet`: the piece net of Proposition C.1 for a piece lying in a
  `k`-dimensional affine flat (`1 ≤ k ≤ d`), with the sharp (log-free) form of Bronštein's
  bound; `exists_pointPieceNet`: single points.
* `exists_discreteNet_of_flatPieces`, `FlatDecomposition`, `FlatDecomposition.exists_discreteNet`:
  **Theorem 4.11 on all of `Ω`** for any finite design that admits a decomposition into flat
  pieces with the two counting properties and finitely many exceptional points:
  `log N ≤ m (log((M + 1) n + 1) + flatPieceBound …)`, in the full metric `ℓ_S(·, Ω, p)`.
* `flatPieceBound_two_le`: for `p = 2` the piece bound is `≤ flatEntropyConst · (t/ε)^{d/2}`.
* `FlatDecomposition.hasLocalEntropy`, `hasLocalEntropyBound_add`, `hasLocalEntropyBound`: (46) and
  (48) from a decomposition, with `A = Δ.entropyConst ≍ m log n`.
* `FlatDecomposition.fixedDesignRisk_le_of_five_le` (`d ≥ 5`), `fixedDesignRisk_le_of_eq_four`
  (`d = 4`), `fixedDesignRisk_le_of_le_three` (`d ≤ 3`), `fixedDesignRisk_le_of_eqOn_concaveOn`
  (`d ≥ 5`) and `ofReal_le_fixedDesignRisk` (the lower bound (25), `d ≥ 5`): the risk bounds with
  the decomposition in place of the entropy premise.
* `exists_finset_int_of_mem_slab`: the grid points of a slab with an integer normal lie on
  at most `w/δ + 1` lattice hyperplanes (the rational case of the boundary step).
* **The equispaced design on an interval** (`d = 1`): `gridOneDecomposition` (a dyadic
  decomposition with `2 ⌊log₂ N⌋ + 2` pieces and at most `8` exceptional points),
  `hasLocalEntropy_gridOne` ((46) with `A ≍ (log n)²`) and `fixedDesignRisk_gridOne_le`
  (Theorem 3.3 for `d = 1`, for every least squares selection; one exists by
  `exists_isLSE_selection_convexClass` in `ConvexRegression/Existence.lean`).
* Non-vacuity: `threePointDecomposition` and the examples (`d = 1`, the design `{0, 2, 4}` in
  `[0, 4]`), and `gridOneDecomposition` for every `N`.

## The boundary step

The paper's proof of Theorem 4.11 ends (p. 38) by covering the grid points of `Ω \ Ω₀` by `c F`
hyperplanes, citing Khinchine's flatness theorem, and inducting on the dimension. Here the
boundary is handled by the decomposition: the boundary layers are covered by flat pieces of
lower dimension (each treated in its own coordinates, `f ∘ ψ` being convex on the slice, with
the normalization by the full `n` kept by the allocation of Proposition C.6) and by single
points. The covering theorem itself no longer inducts on the dimension; building a
decomposition for `d ≥ 2` still does (the slices have boundaries of their own, and the
lower-dimensional pieces need the counts of Lemmas C.2 and C.4 in their flats). For rational
polytopes the slices exist
(`exists_finset_int_of_mem_slab`); for an irrational facet normal the covering by a bounded
number of hyperplanes fails (see `exists_finset_int_of_mem_slab` and
`ConvexRegression/Discrete.lean`), and a decomposition of the boundary layer must use other
pieces. For `d = 1` the decomposition is constructed explicitly (`gridOneDecomposition`).

## Deviations

* The constant is `A ≍ m log n` with `m` the number of pieces (`≍ (log n)^F` in the paper's
  decomposition), against the paper's `C_d (log n)^F`: the term `m log((M + 1) n + 1)` from the
  count of level vectors cannot be absorbed (`not_forall_log_choose_le_const`).
* The nets are external (their centres need not be convex), which suffices for Dudley's bound.
* (46) is derived for any concave reference function `a₀` (in the paper an affine
  approximation of `f₀`), and (48) for any `f₀` agreeing with concave functions on the piece
  domains.

## Not covered

* For `d ≥ 2`, the construction of a decomposition of the grid `δℤ^d ∩ Ω` of a general
  polytope with `≍ (log(1/δ))^F` pieces (for the cube, a product of one-dimensional
  decompositions is constructed in `ConvexRegression/Decomposition.lean`): this needs the
  lattice counts of the paper's Lemmas C.2 and C.4 for the slabs of Lemma C.7 (which the paper
  proves only for `Ω` itself, see `ConvexRegression/Discrete.lean`), and, near an irrational
  facet, a replacement of the hyperplane covering. Hence the statements
  `RiskUpperBoundAffine`–`RiskUpperBoundPiecewiseAffine` of `ConvexRegression/Basic.lean` (all `d`,
  all polytopes) are not derived.
* The Gao–Wellner bracketing bound used for Theorem 4.5 (`ConvexRegression/Localized.lean`) is
  not discharged here; it is not needed for (46) and (48) on a decomposable design.
* The risk bounds take a least squares selection as a hypothesis; that one exists is proved in
  `ConvexRegression/Existence.lean`.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric Filter Topology

/-! ### Piece nets on flat pieces and on single points -/

section FlatPiece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sharp piece-net bound in dimension `k` at ratio `s = a/e`:
`bronsteinConst k · √(max (4 D (s/c₀)^{1/p}) 1)^k`, of order `(s/c₀)^{k/(2p)}` for fixed `k`,
`p` and `D` (no logarithmic factor). -/
noncomputable def sharpPieceBound (k : ℕ) (p c₀ D s : ℝ) : ℝ :=
  sharpBronsteinBound (bronsteinConst k) k (max (4 * D * (s / c₀) ^ p⁻¹) 1)

theorem sharpPieceBound_nonneg (k : ℕ) (p c₀ D s : ℝ) : 0 ≤ sharpPieceBound k p c₀ D s :=
  sharpBronsteinBound_nonneg (bronsteinConst_nonneg k) k _

open Classical in
/-- **Piece net on a flat piece, sharp form** (Kur, Gao, Guntuboyina and Sen (2024),
Supplement, Proposition C.1, p. 32, and its proof, p. 35, in a shape-free form, for a piece
lying in a `k`-dimensional affine flat of `E`). Let `ψ : ℝ^k → E` be an injective affine map,
`Ω ⊆ E`, `G ⊆ ℝ^k` finite with `ψ(G) ⊆ Ω`, `S ⊆ G`, and `D' ⊆ ℝ^k` convex and compact, with
`D' ⊆ B̄(0, R)` and `D' ⊆ int(ψ⁻¹ Ω)` (interior in `ℝ^k`), such that every `x ∈ D'`

* has half-space depth at least `c₀ #G` in `G` (`c₀ > 0`), and
* sees at least `c₀ #G` points `y ∈ G` with `2y − x ∈ D'`,

and every `y ∈ S` is at distance more than `η > 0` from `D'ᶜ`. Then for `p, a, e > 0` there are
at most `exp(sharpPieceBound k p c₀ D (a/e))`, `D = 2(1 + 2/η)(R + 1)`, functions on `E` such
that every `f` convex on `Ω` with `(1/#G) ∑_{y ∈ G} |f(ψ y)|^p ≤ a` is within `e^{1/p}` of one
of them at every point `ψ y`, `y ∈ S`.

With `k = d` and `ψ` an affine bijection this is `exists_pieceNet_of_hasHalfspaceDepth` without
its logarithmic factor (Bronštein's bound in its sharp form, `exists_innerLayerNet_sharp`); with
`k < d` it treats the grid points of a lower-dimensional slice of `Ω`, as in the boundary step
of the proof of Theorem 4.11 (p. 38), where `f ∘ ψ` is convex on the slice `ψ⁻¹ Ω`.
Deviations: the counting properties (the paper's Lemmas C.2 and C.4) are hypotheses; any affine
normalization of the piece may be used (absorbed into `ψ`). -/
theorem exists_flatPieceNet {Ω : Set E} {k : ℕ} (hk : 1 ≤ k)
    (ψ : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] E) (hψ : Function.Injective ψ)
    {G S : Finset (EuclideanSpace ℝ (Fin k))} (hSG : S ⊆ G) (hGΩ : ∀ y ∈ G, ψ y ∈ Ω)
    {D' : Set (EuclideanSpace ℝ (Fin k))} (hD'c : Convex ℝ D') (hD'Ω : D' ⊆ interior (ψ ⁻¹' Ω))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdepth : ∀ x ∈ D', HasHalfspaceDepth G (c₀ * G.card) x)
    (hmid : ∀ x ∈ D', c₀ * G.card ≤ ((G.filter fun y => (2 : ℝ) • y - x ∈ D').card : ℝ))
    (hD'k : IsCompact D') {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (hD'R : D' ⊆ closedBall 0 R)
    (hS : ∀ y ∈ S, η < infDist y D'ᶜ) {p : ℝ} (hp : 0 < p) {a e : ℝ} (ha : 0 < a)
    (he : 0 < e) :
    ∃ N : Finset (E → ℝ),
      Real.log N.card ≤ sharpPieceBound k p c₀ (2 * (1 + 2 / η) * (R + 1)) (a / e) ∧
      ∀ f, ConvexOn ℝ Ω f → ∑ y ∈ G, |f (ψ y)| ^ p ≤ G.card * a →
        ∃ g ∈ N, ∀ y ∈ S, |f (ψ y) - g (ψ y)| ^ p ≤ e := by
  rcases G.eq_empty_or_nonempty with hG0 | hGne
  · refine ⟨{0}, ?_, fun f _ _ => ⟨0, Finset.mem_singleton_self _, fun y hy => ?_⟩⟩
    · rw [Finset.card_singleton, Nat.cast_one, Real.log_one]
      exact sharpPieceBound_nonneg _ _ _ _ _
    · rw [hG0] at hSG
      exact absurd (hSG hy) (Finset.notMem_empty y)
  have hpinv : 0 < p⁻¹ := inv_pos.2 hp
  set Γ₀ := 4 * (a / c₀) ^ p⁻¹ with hΓ₀
  have hΓ₀pos : 0 < Γ₀ := by
    rw [hΓ₀]; have := Real.rpow_pos_of_pos (div_pos ha hc₀) p⁻¹; positivity
  -- the local bound on `D'`, in the coordinates of the flat
  have hbound : ∀ f, ConvexOn ℝ Ω f → ∑ y ∈ G, |f (ψ y)| ^ p ≤ G.card * a →
      ∀ x ∈ D', |f (ψ x)| ≤ Γ₀ := by
    intro f hf hfa x hx
    have hf' : ConvexOn ℝ (ψ ⁻¹' Ω) (f ∘ ψ) := hf.comp_affineMap ψ
    have hloc := abs_rpow_mul_le_sum_of_hasHalfspaceDepth hf' (fun y hy => hGΩ y hy)
      (hD'Ω hx) (hdepth x hx) (U := {u | (2 : ℝ) • u - x ∈ D'})
      (fun u hu => ⟨hD'Ω hu, hdepth _ hu⟩) (hmid x hx) hp
    simp only [Function.comp] at hloc
    have hGpos : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
    have h1 : |f (ψ x)| ^ p * (c₀ * G.card) ≤ (4 ^ p * (a / c₀)) * (c₀ * G.card) := by
      calc |f (ψ x)| ^ p * (c₀ * G.card) ≤ 4 ^ p * ∑ y ∈ G, |f (ψ y)| ^ p := hloc
        _ ≤ 4 ^ p * (G.card * a) :=
            mul_le_mul_of_nonneg_left hfa (Real.rpow_nonneg (by norm_num) p)
        _ = (4 ^ p * (a / c₀)) * (c₀ * G.card) := by field_simp
    have h2 : |f (ψ x)| ^ p ≤ 4 ^ p * (a / c₀) := le_of_mul_le_mul_right h1 (by positivity)
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) h2 hpinv.le
    rwa [Real.rpow_rpow_inv (abs_nonneg _) hp.ne',
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) p) (div_pos ha hc₀).le,
      Real.rpow_rpow_inv (by norm_num) hp.ne'] at h3
  -- Bronštein's bound (sharp form) on `D'` for `(f ∘ ψ) / Γ₀`
  set ε' := e ^ p⁻¹ / Γ₀ with hε'
  have hε'0 : 0 < ε' := div_pos (Real.rpow_pos_of_pos he _) hΓ₀pos
  obtain ⟨Snet, -, hnet, hcard⟩ := exists_innerLayerNet_sharp hk hD'k hD'R hR zero_le_one hη hε'0
  let ψinv : E → EuclideanSpace ℝ (Fin k) := Function.invFun ψ
  have hψinv : ∀ y, ψinv (ψ y) = y := fun y => Function.leftInverse_invFun hψ y
  let lift : (D' → ℝ) → E → ℝ := fun g x =>
    if hx : ψinv x ∈ D' then Γ₀ * g ⟨ψinv x, hx⟩ else 0
  refine ⟨Snet.image lift, ?_, ?_⟩
  · have hD : max (2 * (1 + 2 * 1 / η) * (R + 1)) ε' / ε' =
        max (4 * (2 * (1 + 2 / η) * (R + 1)) * (a / e / c₀) ^ p⁻¹) 1 := by
      rw [← max_div_div_right hε'0.le, div_self hε'0.ne', hε', mul_one]
      congr 1
      have : (a / e / c₀) ^ p⁻¹ = (a / c₀) ^ p⁻¹ / e ^ p⁻¹ := by
        rw [show a / e / c₀ = (a / c₀) / e by ring,
          Real.div_rpow (div_pos ha hc₀).le he.le]
      rw [this, hΓ₀]
      have : 0 < e ^ p⁻¹ := Real.rpow_pos_of_pos he _
      field_simp
    rw [hD] at hcard
    refine le_trans ?_ hcard
    rcases Nat.eq_zero_or_pos (Snet.image lift).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Finset.card_image_le)
  · intro f hf hfa
    have hfD : ConvexOn ℝ D' (fun z => Γ₀⁻¹ * f (ψ z)) := by
      have h1 : ConvexOn ℝ (ψ ⁻¹' Ω) (f ∘ ψ) := hf.comp_affineMap ψ
      have h2 := (h1.subset (hD'Ω.trans interior_subset) hD'c).smul (inv_pos.2 hΓ₀pos).le
      convert h2 using 1
      ext z
      simp [smul_eq_mul]
    have hmem : (fun z => Γ₀⁻¹ * f (ψ z)) ∈ boundedConvexClass D' 1 := by
      refine ⟨hfD, fun z hz => ?_⟩
      rw [abs_mul, abs_of_pos (inv_pos.2 hΓ₀pos)]
      calc Γ₀⁻¹ * |f (ψ z)| ≤ Γ₀⁻¹ * Γ₀ :=
            mul_le_mul_of_nonneg_left (hbound f hf hfa _ hz) (inv_pos.2 hΓ₀pos).le
        _ = 1 := inv_mul_cancel₀ hΓ₀pos.ne'
    obtain ⟨g, hg, hfg⟩ := hnet _ hmem
    refine ⟨lift g, Finset.mem_image_of_mem _ hg, fun y hy => ?_⟩
    have hyD : y ∈ D' := mem_of_lt_infDist_compl hη.le (hS y hy)
    have herr := hfg ⟨y, hyD⟩ (hS y hy)
    have hyD' : ψinv (ψ y) ∈ D' := by rw [hψinv]; exact hyD
    have heq : f (ψ y) - lift g (ψ y) = Γ₀ * (Γ₀⁻¹ * f (ψ y) - g ⟨y, hyD⟩) := by
      simp only [lift, dite_eq_left hyD']
      have : (⟨ψinv (ψ y), hyD'⟩ : D') = ⟨y, hyD⟩ := Subtype.ext (hψinv y)
      rw [this]
      field_simp
    have h1 : |f (ψ y) - lift g (ψ y)| ≤ e ^ p⁻¹ := by
      rw [heq, abs_mul, abs_of_pos hΓ₀pos]
      calc Γ₀ * |Γ₀⁻¹ * f (ψ y) - g ⟨y, hyD⟩| ≤ Γ₀ * ε' :=
            mul_le_mul_of_nonneg_left herr hΓ₀pos.le
        _ = e ^ p⁻¹ := by rw [hε']; field_simp
    have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hp.le
    rwa [Real.rpow_inv_rpow he.le hp.ne'] at h2

end FlatPiece

section PointPiece

variable {α : Type*}

/-- **Piece net at a single point.** For `p, a, e > 0` and a point `x₀`, there are at most
`2 (a/e)^{1/p} + 3` constant functions such that every `f` with `|f(x₀)|^p ≤ a` is within
`e^{1/p}` of one of them at `x₀`. This treats the grid points of `Ω` that lie on no flat piece
of positive dimension with the required depth (for instance the vertices of `Ω`), with no
convexity used. -/
theorem exists_pointPieceNet (x₀ : α) {p a e : ℝ} (hp : 0 < p) (ha : 0 < a) (he : 0 < e) :
    ∃ N : Finset (α → ℝ), Real.log N.card ≤ Real.log (2 * (a / e) ^ p⁻¹ + 3) ∧
      ∀ f : α → ℝ, |f x₀| ^ p ≤ a → ∃ g ∈ N, |f x₀ - g x₀| ^ p ≤ e := by
  classical
  set h := e ^ p⁻¹ with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos he _
  set r := (a / e) ^ p⁻¹ with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (div_pos ha he).le _
  set J : ℕ := ⌈r⌉₊ with hJ
  let N : Finset (α → ℝ) :=
    (Finset.Icc (-(J : ℤ)) J).image fun j : ℤ => fun _ => (j : ℝ) * h
  refine ⟨N, ?_, fun f hf => ?_⟩
  · have hcard : (N.card : ℝ) ≤ 2 * r + 3 := by
      have h1 : N.card ≤ (Finset.Icc (-(J : ℤ)) J).card := Finset.card_image_le
      rw [Int.card_Icc] at h1
      have h2 : ((J : ℤ) + 1 - -(J : ℤ)).toNat = 2 * J + 1 := by omega
      rw [h2] at h1
      have h3 : (J : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
      have : (N.card : ℝ) ≤ 2 * J + 1 := by exact_mod_cast h1
      linarith
    rcases Nat.eq_zero_or_pos N.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (by exact_mod_cast hpos) hcard
  · -- `|f x₀| ≤ a^{1/p} = r h`
    have hfx : |f x₀| ≤ r * h := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hf (inv_pos.2 hp).le
      have e1 : r * h = a ^ p⁻¹ := by
        rw [hr, hh, ← Real.mul_rpow (div_pos ha he).le he.le, div_mul_cancel₀ _ he.ne']
      rwa [Real.rpow_rpow_inv (abs_nonneg _) hp.ne', ← e1] at h1
    set q := f x₀ / h with hq
    have hqJ : |q| ≤ J := by
      rw [hq, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
      exact hfx.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil r) hh0.le)
    set j := ⌊q⌋ with hj
    have hj1 : (j : ℝ) ≤ q := Int.floor_le q
    have hj2 : q < j + 1 := Int.lt_floor_add_one q
    have hjmem : j ∈ Finset.Icc (-(J : ℤ)) J := by
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]; push_cast; linarith [neg_abs_le q]
      · have : (j : ℝ) ≤ J := hj1.trans ((le_abs_self q).trans hqJ)
        exact_mod_cast this
    refine ⟨fun _ => (j : ℝ) * h, Finset.mem_image_of_mem _ hjmem, ?_⟩
    have hdiff : |f x₀ - j * h| ≤ h := by
      have e1 : f x₀ = q * h := by rw [hq]; field_simp
      rw [e1, ← sub_mul, abs_mul, abs_of_pos hh0]
      have : |q - j| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith
    have h2 := Real.rpow_le_rpow (abs_nonneg _) hdiff hp.le
    rwa [hh, Real.rpow_inv_rpow he.le hp.ne'] at h2

end PointPiece

/-! ### Theorem 4.11 on all of `Ω`: assembly over flat pieces and points -/

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The per-piece bound used in the assembly: the sum of the sharp piece bounds in the
dimensions `1, …, d` and the single-point bound,
`∑_{j=1}^{d} sharpPieceBound j p c₀ D s + log(2 s^{1/p} + 3)`. It dominates the bound of every
flat piece of dimension at most `d` and of every point piece. -/
noncomputable def flatPieceBound (d : ℕ) (p c₀ D s : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 d, sharpPieceBound j p c₀ D s + Real.log (2 * s ^ p⁻¹ + 3)

theorem sharpPieceBound_le_flatPieceBound {d j : ℕ} (hj : 1 ≤ j ∧ j ≤ d) {p c₀ D s : ℝ}
    (hs : 0 ≤ s) : sharpPieceBound j p c₀ D s ≤ flatPieceBound d p c₀ D s := by
  have h1 : sharpPieceBound j p c₀ D s ≤ ∑ j ∈ Finset.Icc 1 d, sharpPieceBound j p c₀ D s :=
    Finset.single_le_sum (fun j _ => sharpPieceBound_nonneg j p c₀ D s)
      (Finset.mem_Icc.2 hj)
  have h2 : 0 ≤ Real.log (2 * s ^ p⁻¹ + 3) :=
    Real.log_nonneg (by have := Real.rpow_nonneg hs p⁻¹; linarith)
  unfold flatPieceBound
  linarith

theorem log_le_flatPieceBound (d : ℕ) {p c₀ D s : ℝ} :
    Real.log (2 * s ^ p⁻¹ + 3) ≤ flatPieceBound d p c₀ D s := by
  unfold flatPieceBound
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.Icc 1 d) => sharpPieceBound_nonneg j p c₀ D s
  linarith

open Classical in
/-- **Theorem 4.11 of Kur, Gao, Guntuboyina and Sen (2024) on all of `Ω`, given a
decomposition of the design into flat pieces and single points** (Ann. Statist. 52, p. 2809,
display (52); Supplement, Appendix C.7, Propositions C.1 and C.6 and the proof of Theorem 4.11,
p. 38, including the boundary step). Let `P ⊆ E` be a finite set of `n` design points (the
paper's grid points `S ∩ Ω`). Let pieces `i ∈ ι` carry

* a dimension `1 ≤ kᵢ ≤ d`, an injective affine map `ψᵢ : ℝ^{kᵢ} → E` and a set `Ωᵢ ⊆ E`
  (in the paper `Ωᵢ = Ω`);
* finite sets `Sᵢ ⊆ Gᵢ ⊆ ℝ^{kᵢ}` with `ψᵢ(Gᵢ) ⊆ P ∩ Ωᵢ`, and a convex compact core
  `D'ᵢ ⊆ B̄(0, R) ∩ int(ψᵢ⁻¹ Ωᵢ)` with the two counting properties of `exists_flatPieceNet`
  (constant `c₀`), the targets `Sᵢ` at depth more than `η` in `D'ᵢ`;

and let `V ⊆ P` be a set of exceptional points (for instance the vertices of `Ω`). Assume that
the targets `ψᵢ(Sᵢ)` and the points of `V` partition `P`, and that every point of `P` lies in at
most `M` of the sets `ψᵢ(Gᵢ)`. Then for `p, t, ε > 0` there are `N` functions with

  `log N ≤ (#ι + #V) (log((M + 1) n + 1) + flatPieceBound d p c₀ D (2 (M + 1) t^p/ε^p))`,

`D = 2(1 + 2/η)(R + 1)`, such that every `f` convex on every `Ωᵢ` with
`(1/n) ∑_P |f|^p ≤ t^p` is within `ε` of one of them in the full discrete metric
`ℓ_S(·, Ω, p)` ((51)): `(1/n) ∑_P |f − g|^p ≤ ε^p`. For fixed `d, p, c₀, R, η, M` the bound is
`≲ (#ι + #V)(log n + (1 + t/ε)^{d/2})` for every `p` (from the definition of
`flatPieceBound`; for `p = 2` with explicit constants in `flatPieceBound_two_le`).

The decomposition replaces the paper's boundary step. The paper covers the grid points of
`Ω \ Ω₀` by `c F` hyperplanes (by Khinchine's flatness theorem) and argues by induction on the
dimension; here a boundary piece is any lower-dimensional flat piece (`kᵢ < d`) carrying the
same two counting properties within its flat, and the points with no such piece are single
points (`V`). Each flat piece is handled directly in its own coordinates (`f ∘ ψᵢ` is convex on
`ψᵢ⁻¹ Ωᵢ`), so this theorem needs no induction and no renormalization of the slices (the
construction of a decomposition for `d ≥ 2` does need an induction over the slices), and the
normalization by the full `n` is kept by the allocation of Proposition C.6
(`exists_discreteNet_of_pieceNets`). For a rational polytope the grid points of a slab along a
facet lie on a bounded number of lattice hyperplanes (`exists_finset_int_of_mem_slab`), each of
which can carry flat pieces; for an irrational facet normal they do not, and the decomposition
must use other pieces or points.

Deviations: the decomposition and its counting properties are hypotheses (the paper's
Lemmas C.2, C.4 and C.7 and the boundary step); the term `log((M + 1) n + 1)` from the count of
level vectors is kept (`not_forall_log_choose_le_const`); the class may be convex on different
sets `Ωᵢ` on different pieces, which also gives the localized form (48) (see
`FlatDecomposition.hasLocalEntropy`); the centres of the net need not be convex. -/
theorem exists_discreteNet_of_flatPieces {d : ℕ} (P : Finset E) {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ d)
    (ψ : ∀ i, EuclideanSpace ℝ (Fin (k i)) →ᵃ[ℝ] E) (hψ : ∀ i, Function.Injective (ψ i))
    (Ω : ι → Set E) (G S : ∀ i, Finset (EuclideanSpace ℝ (Fin (k i))))
    (D' : ∀ i, Set (EuclideanSpace ℝ (Fin (k i)))) (V : Finset E) (hVP : V ⊆ P)
    (hGP : ∀ i, ∀ y ∈ G i, ψ i y ∈ P) (hGΩ : ∀ i, ∀ y ∈ G i, ψ i y ∈ Ω i)
    (hSG : ∀ i, S i ⊆ G i)
    (hcover : ∀ x ∈ P, x ∈ V ∨ ∃ i, ∃ y ∈ S i, ψ i y = x)
    (hSdisj : Pairwise fun i j => Disjoint ((S i).image (ψ i)) ((S j).image (ψ j)))
    (hVdisj : ∀ i, Disjoint V ((S i).image (ψ i))) {M : ℕ}
    (hover : ∀ x ∈ P, (Finset.univ.filter fun i => x ∈ (G i).image (ψ i)).card ≤ M)
    (hD'c : ∀ i, Convex ℝ (D' i)) (hD'Ω : ∀ i, D' i ⊆ interior (ψ i ⁻¹' Ω i)) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hdepth : ∀ i, ∀ x ∈ D' i, HasHalfspaceDepth (G i) (c₀ * (G i).card) x)
    (hmid : ∀ i, ∀ x ∈ D' i,
      c₀ * (G i).card ≤ (((G i).filter fun y => (2 : ℝ) • y - x ∈ D' i).card : ℝ))
    (hD'k : ∀ i, IsCompact (D' i)) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hD'R : ∀ i, D' i ⊆ closedBall 0 R) (hS : ∀ i, ∀ y ∈ S i, η < infDist y (D' i)ᶜ)
    {p t ε : ℝ} (hp : 0 < p) (ht : 0 < t) (hε : 0 < ε) :
    ∃ N : Finset (E → ℝ), Real.log N.card ≤ (Fintype.card ι + V.card) *
        (Real.log (((M : ℝ) + 1) * P.card + 1) +
          flatPieceBound d p c₀ (2 * (1 + 2 / η) * (R + 1))
            (2 * ((M : ℝ) + 1) * t ^ p / ε ^ p)) ∧
      ∀ f, (∀ i, ConvexOn ℝ (Ω i) f) → ∑ x ∈ P, |f x| ^ p ≤ P.card * t ^ p →
        ∃ g ∈ N, ∑ x ∈ P, |f x - g x| ^ p ≤ P.card * ε ^ p := by
  -- the pieces in `E`, indexed by `ι ⊕ V`
  let GE : ι ⊕ V → Finset E := fun j => Sum.elim (fun i => (G i).image (ψ i))
    (fun v : V => {(v : E)}) j
  let SE : ι ⊕ V → Finset E := fun j => Sum.elim (fun i => (S i).image (ψ i))
    (fun v : V => {(v : E)}) j
  have hGEP : ∀ j, GE j ⊆ P := by
    rintro (i | v) x hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact hGP i y hy
    · rw [show x = v from Finset.mem_singleton.1 hx]
      exact hVP v.2
  have hSEG : ∀ j, SE j ⊆ GE j := by
    rintro (i | v)
    · exact Finset.image_subset_image (hSG i)
    · exact subset_rfl
  have hSEdisj : Pairwise fun j j' => Disjoint (SE j) (SE j') := by
    rintro (i | v) (i' | v') hne
    · exact hSdisj (fun h => hne (by rw [h]))
    · exact Finset.disjoint_singleton_right.2 fun h =>
        Finset.disjoint_left.1 (hVdisj i) v'.2 h
    · exact Finset.disjoint_singleton_left.2 fun h =>
        Finset.disjoint_left.1 (hVdisj i') v.2 h
    · refine Finset.disjoint_singleton.2 fun h => hne ?_
      exact congrArg Sum.inr (Subtype.ext h)
  have hoverE : ∀ x ∈ P, (Finset.univ.filter fun j => x ∈ GE j).card ≤ M + 1 := by
    intro x hx
    rw [Finset.card_filter, Fintype.sum_sum_type]
    have h1 : ∑ i : ι, (if x ∈ GE (Sum.inl i) then 1 else 0) ≤ M := by
      rw [← Finset.card_filter]
      exact hover x hx
    have h2 : ∑ v : V, (if x ∈ GE (Sum.inr v) then 1 else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      have ha' := Finset.mem_singleton.1 (Finset.mem_filter.1 ha).2
      have hb' := Finset.mem_singleton.1 (Finset.mem_filter.1 hb).2
      exact Subtype.ext (ha'.symm.trans hb')
    omega
  have hcovE : Finset.univ.biUnion SE = P := by
    refine Finset.Subset.antisymm (Finset.biUnion_subset.2 fun j _ =>
      (hSEG j).trans (hGEP j)) fun x hx => ?_
    rw [Finset.mem_biUnion]
    rcases hcover x hx with hv | ⟨i, y, hy, rfl⟩
    · exact ⟨Sum.inr ⟨x, hv⟩, Finset.mem_univ _, Finset.mem_singleton_self _⟩
    · exact ⟨Sum.inl i, Finset.mem_univ _, Finset.mem_image_of_mem _ hy⟩
  set D := 2 * (1 + 2 / η) * (R + 1)
  obtain ⟨N, hN, hcov⟩ := exists_discreteNet_of_pieceNets P GE SE hGEP hSEG hSEdisj
    (M := M + 1) (Nat.succ_pos M) hoverE
    (F := {f | (∀ i, ConvexOn ℝ (Ω i) f) ∧ ∑ x ∈ P, |f x| ^ p ≤ P.card * t ^ p}) ht hε
    (fun f hf => hf.2) (flatPieceBound d p c₀ D) (by
      rintro (i | v) a e ha he
      · obtain ⟨N, hN, hnet⟩ := exists_flatPieceNet (hk i).1 (ψ i) (hψ i) (hSG i) (hGΩ i)
          (hD'c i) (hD'Ω i) hc₀ (hdepth i) (hmid i) (hD'k i) hR hη (hD'R i) (hS i) hp ha he
        refine ⟨N, hN.trans (sharpPieceBound_le_flatPieceBound (hk i)
          (div_pos ha he).le), fun f hf hfa => ?_⟩
        have hinj : Set.InjOn (ψ i) (G i) := (hψ i).injOn
        simp only [GE, Sum.elim_inl, Finset.sum_image hinj,
          Finset.card_image_of_injective _ (hψ i)] at hfa
        obtain ⟨g, hg, hfg⟩ := hnet f (hf.1 i) hfa
        refine ⟨g, hg, fun x hx => ?_⟩
        simp only [SE, Sum.elim_inl] at hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact hfg y hy
      · obtain ⟨N, hN, hnet⟩ := exists_pointPieceNet (v : E) hp ha he
        refine ⟨N, hN.trans (log_le_flatPieceBound d), fun f _ hfa => ?_⟩
        simp only [GE, Sum.elim_inr, Finset.sum_singleton, Finset.card_singleton,
          Nat.cast_one, one_mul] at hfa
        obtain ⟨g, hg, hfg⟩ := hnet f hfa
        refine ⟨g, hg, fun x hx => ?_⟩
        simp only [SE, Sum.elim_inr] at hx
        rw [Finset.mem_singleton.1 hx]
        exact hfg)
  refine ⟨N, ?_, fun f hf hft => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_coe] at hN
    push_cast at hN
    exact hN
  · obtain ⟨g, hg, hfg⟩ := hcov f ⟨hf, hft⟩
    rw [hcovE] at hfg
    exact ⟨g, hg, hfg⟩

end Assembly

/-! ### The entropy exponent `d/2` -/

section Constant

/-- The constant of the entropy bound for `p = 2` (`flatPieceBound_two_le`):
`∑_{j=1}^{d} bronsteinConst j · √B^j + log(2 √(2(M + 1)) + 3) + 2`,
`B = max(4 D √(2(M + 1)/c₀), 1)`. -/
noncomputable def flatEntropyConst (d : ℕ) (c₀ D M : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 d,
      bronsteinConst j * √(max (4 * D * √(2 * (M + 1) / c₀)) 1) ^ j +
    Real.log (2 * √(2 * (M + 1)) + 3) + 2

theorem flatEntropyConst_nonneg (d : ℕ) (c₀ D M : ℝ) :
    0 ≤ flatEntropyConst d c₀ D M := by
  unfold flatEntropyConst
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (bronsteinConst_nonneg j)
    (pow_nonneg (Real.sqrt_nonneg _) j)) ?_) (by norm_num)
  exact Real.log_nonneg (by have := Real.sqrt_nonneg (2 * (M + 1)); linarith)

private theorem sqrt_pow_le_rpow_half {u : ℝ} (hu : 1 ≤ u) {j d : ℕ} (hjd : j ≤ d) :
    √u ^ j ≤ u ^ (d / 2 : ℝ) := by
  have h1 : 1 ≤ √u := Real.one_le_sqrt.2 hu
  calc √u ^ j ≤ √u ^ d := pow_le_pow_right₀ h1 hjd
    _ = u ^ (d / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      ring

/-- **The piece bound is of order `(t/ε)^{d/2}`** (for `p = 2`, the case of (46) and (48)):
for `d ≥ 1`, `c₀ > 0`, `M ≥ 0`, any `D` and `u ≥ 1`,
`flatPieceBound d 2 c₀ D (2 (M + 1) u²) ≤ flatEntropyConst d c₀ D M · u^{d/2}`. With the sharp
form of Bronštein's bound the exponent is exactly `d/2`, as in the paper's (52). -/
theorem flatPieceBound_two_le {d : ℕ} (hd : 1 ≤ d) {c₀ D M u : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hu : 1 ≤ u) :
    flatPieceBound d 2 c₀ D (2 * (M + 1) * u ^ 2) ≤
      flatEntropyConst d c₀ D M * u ^ (d / 2 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have hU : 1 ≤ u ^ (d / 2 : ℝ) := Real.one_le_rpow hu (by positivity)
  have hhalf : ∀ z : ℝ, 0 ≤ z → z ^ (2 : ℝ)⁻¹ = √z := fun z _ => by
    rw [Real.sqrt_eq_rpow]; norm_num
  set B := max (4 * D * √(2 * (M + 1) / c₀)) 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  -- the Bronštein terms
  have hterm : ∀ j ∈ Finset.Icc 1 d, sharpPieceBound j 2 c₀ D (2 * (M + 1) * u ^ 2) ≤
      bronsteinConst j * √B ^ j * u ^ (d / 2 : ℝ) := by
    intro j hj
    have hjd : j ≤ d := (Finset.mem_Icc.1 hj).2
    unfold sharpPieceBound sharpBronsteinBound
    have e1 : (2 * (M + 1) * u ^ 2 / c₀) ^ (2 : ℝ)⁻¹ = √(2 * (M + 1) / c₀) * u := by
      rw [hhalf _ (by positivity), show 2 * (M + 1) * u ^ 2 / c₀ = 2 * (M + 1) / c₀ * u ^ 2 by
        ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
    rw [e1]
    have hmax : max (4 * D * (√(2 * (M + 1) / c₀) * u)) 1 ≤ B * u := by
      refine max_le ?_ ?_
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu0.le
      · nlinarith
    have h1 : √(max (4 * D * (√(2 * (M + 1) / c₀) * u)) 1) ^ j ≤ √B ^ j * √u ^ j := by
      rw [← mul_pow, ← Real.sqrt_mul (by linarith)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hmax) j
    have h2 : √u ^ j ≤ u ^ (d / 2 : ℝ) := sqrt_pow_le_rpow_half hu hjd
    have hc := bronsteinConst_nonneg j
    calc bronsteinConst j * √(max (4 * D * (√(2 * (M + 1) / c₀) * u)) 1) ^ j
        ≤ bronsteinConst j * (√B ^ j * √u ^ j) := mul_le_mul_of_nonneg_left h1 hc
      _ ≤ bronsteinConst j * (√B ^ j * u ^ (d / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hc
      _ = bronsteinConst j * √B ^ j * u ^ (d / 2 : ℝ) := by ring
  -- the point term
  have hlog : Real.log (2 * (2 * (M + 1) * u ^ 2) ^ (2 : ℝ)⁻¹ + 3) ≤
      (Real.log (2 * √(2 * (M + 1)) + 3) + 2) * u ^ (d / 2 : ℝ) := by
    rw [hhalf _ (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
    set C := 2 * √(2 * (M + 1)) + 3 with hC
    have hC3 : 3 ≤ C := by have := Real.sqrt_nonneg (2 * (M + 1)); linarith
    have h1 : 2 * (√(2 * (M + 1)) * u) + 3 ≤ C * u := by
      have := Real.sqrt_nonneg (2 * (M + 1)); nlinarith
    have h2 : Real.log (2 * (√(2 * (M + 1)) * u) + 3) ≤ Real.log C + Real.log u := by
      rw [← Real.log_mul (by linarith) hu0.ne']
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log u ≤ 2 * u ^ (d / 2 : ℝ) := by
      have hsu : 0 < √u := Real.sqrt_pos.2 hu0
      have : Real.log u = 2 * Real.log √u := by
        rw [← Real.log_rpow hsu, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.sq_sqrt hu0.le]
      rw [this]
      have h4 := Real.log_le_sub_one_of_pos hsu
      have h5 : √u ≤ u ^ (d / 2 : ℝ) := by
        simpa using sqrt_pow_le_rpow_half hu (j := 1) hd
      linarith
    have hlC : 0 ≤ Real.log C := Real.log_nonneg (by linarith)
    have h6 : Real.log C ≤ Real.log C * u ^ (d / 2 : ℝ) := le_mul_of_one_le_right hlC hU
    nlinarith
  unfold flatPieceBound flatEntropyConst
  rw [← hB]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  nlinarith

end Constant

/-! ### Decompositions of the design, (46) and (48) -/

section Decomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- **A decomposition of a finite design `P ⊆ Ω` into flat pieces and single points**, the
geometric input of Theorem 4.11 on all of `Ω` (`exists_discreteNet_of_flatPieces`; Kur, Gao,
Guntuboyina and Sen (2024), Supplement, Lemmas C.2, C.4, C.7 and the boundary step on p. 38).
Each piece `i` is a `kᵢ`-dimensional flat piece (`1 ≤ kᵢ ≤ d`), given by an injective affine
map `ψᵢ : ℝ^{kᵢ} → E`, a convex domain `domᵢ ⊆ Ω` (on which the functions are assumed convex),
point sets `Sᵢ ⊆ Gᵢ` with `ψᵢ(Gᵢ) ⊆ P ∩ domᵢ`, and a convex compact core
`coreᵢ ⊆ B̄(0, R) ∩ int(ψᵢ⁻¹ domᵢ)` in which every point has half-space depth at least
`c₀ #Gᵢ` in `Gᵢ` and sees at least `c₀ #Gᵢ` points `y ∈ Gᵢ` with `2y − x ∈ coreᵢ`; the targets
`Sᵢ` lie at depth more than `η` in the core. The targets `ψᵢ(Sᵢ)` and the exceptional points
`V` partition `P`, and every point of `P` lies in at most `M` of the `ψᵢ(Gᵢ)`. -/
structure FlatDecomposition (P : Finset E) (Ω : Set E) (d : ℕ) (c₀ R η : ℝ) (M : ℕ) where
  /-- The index type of the flat pieces. -/
  ι : Type
  [instFintype : Fintype ι]
  /-- The dimension of each piece. -/
  dim : ι → ℕ
  dim_mem : ∀ i, 1 ≤ dim i ∧ dim i ≤ d
  /-- The affine parametrization of each piece. -/
  ψ : ∀ i, EuclideanSpace ℝ (Fin (dim i)) →ᵃ[ℝ] E
  ψ_injective : ∀ i, Function.Injective (ψ i)
  /-- The convex domain of each piece. -/
  dom : ι → Set E
  dom_subset : ∀ i, dom i ⊆ Ω
  dom_convex : ∀ i, Convex ℝ (dom i)
  /-- The points of each piece, in its coordinates. -/
  G : ∀ i, Finset (EuclideanSpace ℝ (Fin (dim i)))
  /-- The target points of each piece, in its coordinates. -/
  S : ∀ i, Finset (EuclideanSpace ℝ (Fin (dim i)))
  /-- The core of each piece, in its coordinates. -/
  core : ∀ i, Set (EuclideanSpace ℝ (Fin (dim i)))
  /-- The exceptional points, treated one by one. -/
  V : Finset E
  c₀_pos : 0 < c₀
  R_nonneg : 0 ≤ R
  η_pos : 0 < η
  V_subset : V ⊆ P
  G_mem : ∀ i, ∀ y ∈ G i, ψ i y ∈ P ∧ ψ i y ∈ dom i
  S_subset : ∀ i, S i ⊆ G i
  cover : ∀ x ∈ P, x ∈ V ∨ ∃ i, ∃ y ∈ S i, ψ i y = x
  S_disjoint : ∀ i j, ∀ y ∈ S i, ∀ y' ∈ S j, ψ i y = ψ j y' → i = j
  V_disjoint : ∀ i, ∀ y ∈ S i, ψ i y ∉ V
  overlap : ∀ x ∈ P, (Finset.univ.filter fun i => x ∈ (G i).image (ψ i)).card ≤ M
  core_convex : ∀ i, Convex ℝ (core i)
  core_compact : ∀ i, IsCompact (core i)
  core_subset_ball : ∀ i, core i ⊆ closedBall 0 R
  core_subset_interior : ∀ i, core i ⊆ interior (ψ i ⁻¹' dom i)
  depth : ∀ i, ∀ x ∈ core i, HasHalfspaceDepth (G i) (c₀ * (G i).card) x
  mid : ∀ i, ∀ x ∈ core i,
    c₀ * (G i).card ≤ (((G i).filter fun y => (2 : ℝ) • y - x ∈ core i).card : ℝ)
  target_depth : ∀ i, ∀ y ∈ S i, η < infDist y (core i)ᶜ

attribute [instance] FlatDecomposition.instFintype

namespace FlatDecomposition

variable {P : Finset E} {Ω : Set E} {d : ℕ} {c₀ R η : ℝ} {M : ℕ}

/-- The number of pieces, flat pieces and exceptional points together. -/
def card (Δ : FlatDecomposition P Ω d c₀ R η M) : ℕ := Fintype.card Δ.ι + Δ.V.card

/-- The constant `A` of the entropy bounds (46) and (48) delivered by a decomposition:
`(#pieces) (log((M + 1) n + 1) + flatEntropyConst d c₀ D M)`, `D = 2(1 + 2/η)(R + 1)`,
`n = #P`. For a decomposition with `≍ (log n)^F` pieces and fixed `d, c₀, R, η, M` this is
`≍ (log n)^{F + 1}`, against the paper's `C_d (log n)^F`. -/
noncomputable def entropyConst (_Δ : FlatDecomposition P Ω d c₀ R η M) : ℝ :=
  _Δ.card * (Real.log (((M : ℝ) + 1) * P.card + 1) +
    flatEntropyConst d c₀ (2 * (1 + 2 / η) * (R + 1)) M)

open Classical in
/-- **Theorem 4.11 on all of `Ω` for a decomposition** (bundled form of
`exists_discreteNet_of_flatPieces`): every `f` convex on every piece domain with
`(1/n) ∑_P |f|^p ≤ t^p` is within `ε` in `ℓ_S(·, Ω, p)` of one of `N` functions,
`log N ≤ (#pieces)(log((M + 1) n + 1) + flatPieceBound d p c₀ D (2 (M + 1) t^p/ε^p))`. -/
theorem exists_discreteNet (Δ : FlatDecomposition P Ω d c₀ R η M) {p t ε : ℝ} (hp : 0 < p)
    (ht : 0 < t) (hε : 0 < ε) :
    ∃ N : Finset (E → ℝ), Real.log N.card ≤ Δ.card *
        (Real.log (((M : ℝ) + 1) * P.card + 1) +
          flatPieceBound d p c₀ (2 * (1 + 2 / η) * (R + 1))
            (2 * ((M : ℝ) + 1) * t ^ p / ε ^ p)) ∧
      ∀ f, (∀ i, ConvexOn ℝ (Δ.dom i) f) → ∑ x ∈ P, |f x| ^ p ≤ P.card * t ^ p →
        ∃ g ∈ N, ∑ x ∈ P, |f x - g x| ^ p ≤ P.card * ε ^ p := by
  have h := exists_discreteNet_of_flatPieces P Δ.dim Δ.dim_mem Δ.ψ Δ.ψ_injective Δ.dom Δ.G Δ.S
    Δ.core Δ.V Δ.V_subset (fun i y hy => (Δ.G_mem i y hy).1) (fun i y hy => (Δ.G_mem i y hy).2)
    Δ.S_subset Δ.cover (fun i j hij => by
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', hy', he⟩ := Finset.mem_image.1 hx'
      exact hij (Δ.S_disjoint i j y hy y' hy' he.symm))
    (fun i => by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      exact Δ.V_disjoint i y hy hx)
    Δ.overlap Δ.core_convex Δ.core_subset_interior Δ.c₀_pos Δ.depth Δ.mid Δ.core_compact
    Δ.R_nonneg Δ.η_pos Δ.core_subset_ball Δ.target_depth hp ht hε
  simpa only [card, Nat.cast_add] using h

end FlatDecomposition

section Design

variable {𝒳 : Type*} {n : ℕ}

theorem sum_sq_eq_mul_empSq (x : Fin n → 𝒳) (f g : 𝒳 → ℝ) :
    ∑ i, (f (x i) - g (x i)) ^ 2 = n * empSq x f g := by
  unfold empSq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mul_inv_cancel_left₀ (Nat.cast_pos.2 hn).ne']

theorem empNorm_le_of_sum_sq_le {x : Fin n → 𝒳} {f g : 𝒳 → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∑ i, (f (x i) - g (x i)) ^ 2 ≤ n * ε ^ 2) : empNorm x f g ≤ ε := by
  rw [empNorm, ← Real.sqrt_sq hε]
  refine Real.sqrt_le_sqrt ?_
  rw [sum_sq_eq_mul_empSq] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empSq]; positivity
  · exact le_of_mul_le_mul_left h (Nat.cast_pos.2 hn)

theorem sum_image_abs_rpow_two {x : Fin n → 𝒳} (hx : Function.Injective x) (φ : 𝒳 → ℝ)
    [DecidableEq 𝒳] :
    ∑ y ∈ Finset.univ.image x, |φ y| ^ (2 : ℝ) = ∑ i, φ (x i) ^ 2 := by
  rw [Finset.sum_image hx.injOn]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.rpow_two, sq_abs]

end Design

/-- Enlarging the constant preserves a local entropy bound. -/
theorem HasLocalEntropy.mono_const {𝒳 : Type*} {n : ℕ} {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳}
    {f₀ : 𝒳 → ℝ} {t s A A' α : ℝ} (h : HasLocalEntropy F x f₀ t s A α) (hAA' : A ≤ A') :
    HasLocalEntropy F x f₀ t s A' α := by
  intro ε hε hεs
  obtain ⟨S, hS, hcard⟩ := h ε hε hεs
  refine ⟨S, hS, hcard.trans (mul_le_mul_of_nonneg_right hAA' ?_)⟩
  exact Real.rpow_nonneg (div_nonneg (hε.le.trans hεs) hε.le) α

namespace FlatDecomposition

variable {P : Finset E} {Ω : Set E} {d : ℕ} {c₀ R η : ℝ} {M : ℕ}

theorem entropyConst_nonneg (Δ : FlatDecomposition P Ω d c₀ R η M) : 0 ≤ Δ.entropyConst := by
  unfold entropyConst flatEntropyConst
  have h1 : 0 ≤ Real.log (((M : ℝ) + 1) * P.card + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ ((M : ℝ) + 1) * P.card := by positivity
    linarith)
  have h2 : 0 ≤ Real.log (2 * √(2 * ((M : ℝ) + 1)) + 3) := Real.log_nonneg (by
    have := Real.sqrt_nonneg (2 * ((M : ℝ) + 1)); linarith)
  have h3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Icc 1 d) =>
    mul_nonneg (bronsteinConst_nonneg j) (pow_nonneg (Real.sqrt_nonneg
      (max (4 * (2 * (1 + 2 / η) * (R + 1)) * √(2 * ((M : ℝ) + 1) / c₀)) 1)) j)
  positivity

/-- **The local entropy bound from a decomposition** (Kur, Gao, Guntuboyina and Sen (2024),
p. 2807, the derivation of (46) and (48) from Theorem 4.11, Supplement, Section C.6). Let
`x : Fin n → E` be an injective design, `Δ` a decomposition of its points (`d ≥ 1`), `F` a class
and `a₀` a reference function such that `g − a₀` is convex on every piece domain for every
`g ∈ F`, and `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`. Then for every `t > 0`,
`log N(ε, {g ∈ F : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{d/2}` for `0 < ε ≤ t + 𝔏`,
with `A = Δ.entropyConst`.

Method: `g − a₀` lies in the `(t + 𝔏)`-ball of the functions convex on the pieces, so
Theorem 4.11 on all of `Ω` (`exists_discreteNet`) at `p = 2` applies; `flatPieceBound_two_le`
turns the piece bound into `(t/ε)^{d/2}`. -/
theorem hasLocalEntropy [DecidableEq E] {n : ℕ} {x : Fin n → E} (hx : Function.Injective x)
    (Δ : FlatDecomposition (Finset.univ.image x) Ω d c₀ R η M) (hd : 1 ≤ d)
    {F : Set (E → ℝ)} {f₀ a₀ : E → ℝ}
    (hF : ∀ g ∈ F, ∀ i, ConvexOn ℝ (Δ.dom i) (fun z => g z - a₀ z)) {𝔏 : ℝ}
    (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy F x f₀ t (t + 𝔏) Δ.entropyConst (d / 2) := by
  classical
  have h𝔏0 : 0 ≤ 𝔏 := (empNorm_nonneg x f₀ a₀).trans h𝔏
  set s := t + 𝔏 with hs
  have hs0 : 0 < s := by linarith
  have hPcard : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  intro ε hε hεs
  obtain ⟨N, hN, hnet⟩ := Δ.exists_discreteNet (p := 2) two_pos hs0 hε
  refine ⟨N.image fun c z => c z + a₀ z, fun g hg hgt => ?_, ?_⟩
  · have hsum : ∑ y ∈ Finset.univ.image x, |g y - a₀ y| ^ (2 : ℝ) ≤
        ((Finset.univ.image x).card : ℝ) * s ^ (2 : ℝ) := by
      rw [sum_image_abs_rpow_two hx (fun y => g y - a₀ y), hPcard, Real.rpow_two,
        sum_sq_eq_mul_empSq, ← sq_empNorm]
      have h1 : empNorm x g a₀ ≤ s :=
        (empNorm_le_add x g f₀ a₀).trans (by rw [hs]; linarith)
      have h2 : empNorm x g a₀ ^ 2 ≤ s ^ 2 :=
        pow_le_pow_left₀ (empNorm_nonneg _ _ _) h1 2
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    obtain ⟨c, hc, hcg⟩ := hnet (fun z => g z - a₀ z) (hF g hg) hsum
    refine ⟨fun z => c z + a₀ z, Finset.mem_image_of_mem _ hc, ?_⟩
    rw [sum_image_abs_rpow_two hx (fun y => g y - a₀ y - c y), hPcard, Real.rpow_two] at hcg
    refine empNorm_le_of_sum_sq_le hε.le (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hcg)
    ring
  · have hu : 1 ≤ s / ε := (one_le_div hε).2 hεs
    have hpb := flatPieceBound_two_le (D := 2 * (1 + 2 / η) * (R + 1)) hd Δ.c₀_pos
      (Nat.cast_nonneg M) hu
    have e1 : 2 * ((M : ℝ) + 1) * s ^ (2 : ℝ) / ε ^ (2 : ℝ) = 2 * ((M : ℝ) + 1) * (s / ε) ^ 2 := by
      rw [Real.rpow_two, Real.rpow_two, div_pow]; ring
    rw [e1] at hN
    have hU : 1 ≤ (s / ε) ^ (d / 2 : ℝ) := Real.one_le_rpow hu (by positivity)
    have hL : 0 ≤ Real.log (((M : ℝ) + 1) * (Finset.univ.image x).card + 1) :=
      Real.log_nonneg (by
        have : (0 : ℝ) ≤ ((M : ℝ) + 1) * (Finset.univ.image x).card := by positivity
        linarith)
    have hcard0 : (0 : ℝ) ≤ Δ.card := Nat.cast_nonneg _
    have himg : Real.log (N.image fun c z => c z + a₀ z).card ≤ Real.log N.card := by
      rcases Nat.eq_zero_or_pos (N.image fun c z => c z + a₀ z).card with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Finset.card_image_le)
    refine himg.trans (hN.trans ?_)
    unfold entropyConst
    have hLL := le_mul_of_one_le_right hL hU
    have := mul_le_mul_of_nonneg_left (add_le_add hLL hpb) hcard0
    refine this.trans_eq ?_
    ring

/-- **The entropy bound (46) from a decomposition** (Kur, Gao, Guntuboyina and Sen (2024),
p. 2807): for `f₀` and a concave (e.g. affine) `a₀` on `Ω` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`, the class
`C(Ω)` satisfies `HasLocalEntropy (C(Ω)) x f₀ t (t + 𝔏) A (d/2)` for every `t > 0`, with
`A = Δ.entropyConst`. In the paper `𝔏 ≥ inf_{a affine} ℓ_{Pₙ}(f₀, a)` and
`A = C_d (log n)^F`. -/
theorem hasLocalEntropyBound_add [DecidableEq E] {n : ℕ} {x : Fin n → E} (hx : Function.Injective x)
    (Δ : FlatDecomposition (Finset.univ.image x) Ω d c₀ R η M) (hd : 1 ≤ d) {f₀ a₀ : E → ℝ}
    (ha₀ : ConcaveOn ℝ Ω a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass Ω) x f₀ t (t + 𝔏) Δ.entropyConst (d / 2) :=
  Δ.hasLocalEntropy hx hd (fun g hg i =>
    ((show ConvexOn ℝ Ω g from hg).sub ha₀).subset (Δ.dom_subset i) (Δ.dom_convex i)) h𝔏 ht

/-- **The entropy bound (48) from a decomposition** (Kur, Gao, Guntuboyina and Sen (2024),
p. 2807, for `f₀ ∈ 𝔆_{k,h}(Ω)`): if on every piece domain `f₀` agrees with a concave (e.g.
affine) function, then `HasLocalEntropy (C(Ω)) x f₀ t t A (d/2)` for every `t > 0`, with
`A = Δ.entropyConst`. For a piecewise affine `f₀` with `k` affine pieces, each a polytope with
at most `h` facets, the decomposition is taken piece by piece of `f₀`; the paper has
`A = k (c_d log n)^h`. -/
theorem hasLocalEntropyBound [DecidableEq E] {n : ℕ} {x : Fin n → E} (hx : Function.Injective x)
    (Δ : FlatDecomposition (Finset.univ.image x) Ω d c₀ R η M) (hd : 1 ≤ d) {f₀ : E → ℝ}
    (hf₀ : ∀ i, ∃ a : E → ℝ, ConcaveOn ℝ (Δ.dom i) a ∧ EqOn f₀ a (Δ.dom i)) {t : ℝ}
    (ht : 0 < t) :
    HasLocalEntropy (convexClass Ω) x f₀ t t Δ.entropyConst (d / 2) := by
  have h := Δ.hasLocalEntropy hx hd (F := convexClass Ω) (a₀ := f₀) (fun g hg i => by
      obtain ⟨a, ha, hfa⟩ := hf₀ i
      refine (((show ConvexOn ℝ Ω g from hg).subset (Δ.dom_subset i)
        (Δ.dom_convex i)).sub ha).congr fun z hz => ?_
      simp only [Pi.sub_apply, hfa hz])
    (empNorm_self x f₀).le ht
  simpa using h

end FlatDecomposition

end Decomposition

/-! ### Risk bounds given a decomposition

No example is given for the risk theorems of this section or for `fixedDesignRisk_gridOne_le`:
their hypotheses are satisfiable, since a least squares selection over `C(Ω)` exists for a
convex `Ω` containing the design (`exists_isLSE_selection_convexClass` in
`ConvexRegression/Existence.lean`; an example combining both is in
`ConvexRegression/Decomposition.lean`). Each bound is
only as good as `Δ.card`; the trivial decomposition (all points exceptional) gives
`A ≍ n log n`. -/

section Rates

open MeasureTheory Real

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : Fin n → EuclideanSpace ℝ (Fin d)}
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {σ : ℝ}
  {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {c₀ R η : ℝ} {M : ℕ}

namespace FlatDecomposition

/-- **Theorem 3.3 (`d ≥ 5`) given a `FlatDecomposition`** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), via (46)). For an injective design `x` in
`Ω ⊆ ℝ^d` whose points admit a decomposition `Δ` (`FlatDecomposition`), `f₀` convex on `Ω`, a
concave (e.g. affine) `a₀` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`, and any least squares selection over
`C(Ω)`: with `A = max(1, Δ.entropyConst)` and `M' = 2 c_{d/2} σ (A/n)^{2/d}`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`.
The paper's hypothesis that `x` is the grid `δℤ^d ∩ Ω` of a polytope with `F` slabs is replaced
by the existence of the decomposition (for which the paper's Lemmas C.2, C.4, C.7 and the
boundary step would supply `≍ (log n)^F` pieces). -/
theorem fixedDesignRisk_le_of_five_le (hd : 5 ≤ d) (hx : Function.Injective x)
    (Δ : FlatDecomposition (Finset.univ.image x) Ω d c₀ R η M) (hf₀ : f₀ ∈ convexClass Ω)
    {a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (ha₀ : ConcaveOn ℝ Ω a₀) {𝔏 : ℝ}
    (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ)
    (hn : 0 < n) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 Δ.entropyConst / n) ^ (2 / d : ℝ)) ^ 2 +
        8 * (2 * entropyRateConst (d / 2) * σ * (max 1 Δ.entropyConst / n) ^ (2 / d : ℝ)) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) :=
  fixedDesignRisk_convexClass_le_of_localEntropy_add hd hf₀ hlse hσ hn (le_max_left _ _)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏) fun _t ht =>
      (Δ.hasLocalEntropyBound_add hx (by omega) ha₀ h𝔏 ht).mono_const (le_max_right _ _)

/-- **Theorem 3.5 (`d ≥ 5`) given a `FlatDecomposition`** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2801, display (23), via (48)): if `f₀` is convex on `Ω` and
agrees with a concave (e.g. affine) function on every piece domain of the decomposition `Δ`,
then with `A = max(1, Δ.entropyConst)`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 (2 c_{d/2} σ (A/n)^{2/d})² + 16 π² σ²/n`. -/
theorem fixedDesignRisk_le_of_eqOn_concaveOn (hd : 5 ≤ d) (hx : Function.Injective x)
    (Δ : FlatDecomposition (Finset.univ.image x) Ω d c₀ R η M) (hf₀ : f₀ ∈ convexClass Ω)
    (hf₀Δ : ∀ i, ∃ a : EuclideanSpace ℝ (Fin d) → ℝ, ConcaveOn ℝ (Δ.dom i) a ∧
      EqOn f₀ a (Δ.dom i))
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 Δ.entropyConst / n) ^ (2 / d : ℝ)) ^ 2 +
        16 * π ^ 2 * σ ^ 2 / n) :=
  fixedDesignRisk_convexClass_le_of_localEntropy hd hf₀ hlse hσ hn (le_max_left _ _) fun _t ht =>
    (Δ.hasLocalEntropyBound hx (by omega) hf₀Δ ht).mono_const (le_max_right _ _)

/-- **Theorem 3.3 (`d ≤ 3`) given a `FlatDecomposition`** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), first case, via (46)): for `1 ≤ d ≤ 3`, with
`A = max(1, Δ.entropyConst)` and `c = c'_{d/2} σ √A/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c² + (8 c 𝔏^{d/4})^{4/(2 + d/2)} + 16 π² σ²/n`, the middle term being
`≍ 𝔏^{2d/(d+4)} (σ² A/n)^{4/(d+4)}`. -/
theorem fixedDesignRisk_le_of_le_three (hd1 : 1 ≤ d) (hd : d ≤ 3) (hx : Function.Injective x)
    (Δ : FlatDecomposition (Finset.univ.image x) Ω d c₀ R η M) (hf₀ : f₀ ∈ convexClass Ω)
    {a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (ha₀ : ConcaveOn ℝ Ω a₀) {𝔏 : ℝ}
    (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ)
    (hn : 0 < n) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo (d / 2) * σ * √(max 1 Δ.entropyConst) / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo (d / 2) * σ * √(max 1 Δ.entropyConst) / √n) *
          𝔏 ^ ((d / 2 : ℝ) / 2)) ^ (4 / (2 + (d / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have hd' : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  exact fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass Ω) hf₀ hlse hσ hn
    (le_max_left _ _) (by positivity) (by linarith) ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => (Δ.hasLocalEntropyBound_add hx hd1 ha₀ h𝔏 ht).mono_const (le_max_right _ _)

/-- **Theorem 3.3 (`d = 4`) given a `FlatDecomposition`** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), second case, via (46)): with
`A = max(1, Δ.entropyConst)` and `M' = σ (6√A + 9√(2A)(⌊log₂ n⌋ + 1) + 1)/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`. -/
theorem fixedDesignRisk_le_of_eq_four (hd : d = 4) (hx : Function.Injective x)
    (Δ : FlatDecomposition (Finset.univ.image x) Ω d c₀ R η M) (hf₀ : f₀ ∈ convexClass Ω)
    {a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (ha₀ : ConcaveOn ℝ Ω a₀) {𝔏 : ℝ}
    (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ)
    (hn : 0 < n) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (σ * (6 * √(max 1 Δ.entropyConst) + 9 * √(2 * max 1 Δ.entropyConst) *
          (Nat.log 2 n + 1) + 1) / √n) ^ 2 +
        8 * (σ * (6 * √(max 1 Δ.entropyConst) + 9 * √(2 * max 1 Δ.entropyConst) *
          (Nat.log 2 n + 1) + 1) / √n) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have h2 : (d / 2 : ℝ) = 2 := by rw [hd]; norm_num
  exact fixedDesignRisk_le_of_hasLocalEntropy_two ((convex_convexClass Ω).starConvex hf₀) hlse
    hσ hn (le_max_left _ _) ((empNorm_nonneg x f₀ a₀).trans h𝔏) fun _t ht => by
      have h := (Δ.hasLocalEntropyBound_add hx (by omega) ha₀ h𝔏 ht).mono_const
        (le_max_right 1 Δ.entropyConst)
      rwa [h2] at h

/-- **The lower bound of Theorem 3.6 (`d ≥ 5`) given a `FlatDecomposition`** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2802, display (25), via (48) and (50)).
Let `Ω` be convex, `x` injective with `‖xᵢ − x_j‖² ≥ a > 0` for `i ≠ j`, `f ∈ C(Ω)` with
`ℓ_{Pₙ}(f, ‖·‖²) ≤ ρ`, agreeing with a concave (e.g. affine) function on every piece domain of
the decomposition `Δ`. Then with `A = max(1, Δ.entropyConst)`, `B = min(ρ + a, b)`,
`b = a σ √(2/π)/(2(ρ + a))` and `M' = 2 c_{d/2} σ (A/n)^{2/d}`,
`E ℓ²_{Pₙ}(f̂, f) ≥ (B²/(8M'))² (1 − 4 exp(−n B²/(32 π² σ²)))`. -/
theorem ofReal_le_fixedDesignRisk (hd : 5 ≤ d) (hΩ : Convex ℝ Ω) (hx : Function.Injective x)
    (Δ : FlatDecomposition (Finset.univ.image x) Ω d c₀ R η M)
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {a ρ : ℝ}
    (ha : 0 < a) (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2) (hf : f₀ ∈ convexClass Ω)
    (hρ : empNorm x f₀ (fun y => ‖y‖ ^ 2) ≤ ρ)
    (hf₀Δ : ∀ i, ∃ a : EuclideanSpace ℝ (Fin d) → ℝ, ConcaveOn ℝ (Δ.dom i) a ∧
      EqOn f₀ a (Δ.dom i)) :
    ENNReal.ofReal
        ((min (ρ + a) (lowerSlope σ a ρ) ^ 2 /
            (8 * (2 * entropyRateConst (d / 2) * σ * (max 1 Δ.entropyConst / n) ^
              (1 / (d / 2 : ℝ))))) ^ 2 *
          (1 - 4 * Real.exp (-(n * min (ρ + a) (lowerSlope σ a ρ) ^ 2 /
            (32 * π ^ 2 * σ ^ 2)))))
      ≤ fixedDesignRisk x σ est f₀ := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  exact ofReal_le_fixedDesignRisk_convexClass_of_sep hΩ hlse hσ hn ha hsep hf hρ
    (le_max_left _ _) (by linarith) fun _t ht =>
      (Δ.hasLocalEntropyBound hx (by omega) hf₀Δ ht).mono_const (le_max_right _ _)

end FlatDecomposition

end Rates

/-! ### The boundary layer of a rational polytope -/

section Slab

/-- **The grid points of a rational slab lie on few lattice hyperplanes** (the rational case of
the boundary step of Kur, Gao, Guntuboyina and Sen (2024), Supplement, proof of Theorem 4.11,
p. 38). Let `v ∈ ℤ^d`, `δ > 0`, `a ∈ ℝ` and `w ≥ 0`. There is a set `J` of at most `w/δ + 1`
integers such that every `z ∈ ℤ^d` with `a ≤ δ ⟨v, z⟩ ≤ a + w` has `⟨v, z⟩ ∈ J`: the grid points
`δz` of the slab `{a ≤ ⟨v, y⟩ ≤ a + w}` lie on the `#J` hyperplanes `{⟨v, y⟩ = δ j}`, `j ∈ J`.
For a facet with integer normal `v` and a layer of width `w = κ δ`, this is `κ + 1`
hyperplanes, independently of `δ`, so the grid points near the facets of a rational polytope
lie on boundedly many hyperplanes, which can carry flat pieces (`FlatDecomposition`); the
pieces on each hyperplane still need the counting properties within it, so this lemma alone
does not produce a decomposition.

The paper asserts the same conclusion for every facet normal, by Khinchine's flatness theorem.
For an irrational normal it fails: in `d = 2`, for the strip `0 ≤ y − φ x ≤ w` with `φ` the
golden ratio, `w` of order one and `0 ≤ x ≤ m`, a line through two lattice points with
primitive direction `(q, p)`, `q ≥ 1`, meets the strip in at most
`min(w/|p − qφ|, m/q) + 1 ≤ C √m` lattice points (since `|p − qφ| ≥ c/q`); a vertical line
(`q = 0`) meets it in at most `w + 1`, and a line through only one lattice point in one; while
the strip contains `≍ wm` lattice points, so no bounded number of lines covers them as
`m → ∞`. This counting argument is not formalized. -/
theorem exists_finset_int_of_mem_slab {d : ℕ} (v : Fin d → ℤ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ)
    {w : ℝ} (hw : 0 ≤ w) :
    ∃ J : Finset ℤ, (J.card : ℝ) ≤ w / δ + 1 ∧ ∀ z : Fin d → ℤ,
      a ≤ δ * ((∑ k, v k * z k : ℤ) : ℝ) → δ * ((∑ k, v k * z k : ℤ) : ℝ) ≤ a + w →
        ∑ k, v k * z k ∈ J := by
  refine ⟨Finset.Icc ⌈a / δ⌉ ⌊(a + w) / δ⌋, ?_, fun z h1 h2 => ?_⟩
  · rw [Int.card_Icc]
    have hc : (⌈a / δ⌉ : ℝ) ≥ a / δ := Int.le_ceil _
    have hf : (⌊(a + w) / δ⌋ : ℝ) ≤ (a + w) / δ := Int.floor_le _
    have he : (a + w) / δ - a / δ = w / δ := by ring
    have hwδ : 0 ≤ w / δ := div_nonneg hw hδ.le
    rcases le_or_gt 0 (⌊(a + w) / δ⌋ + 1 - ⌈a / δ⌉) with h | h
    · have : (((⌊(a + w) / δ⌋ + 1 - ⌈a / δ⌉).toNat : ℤ) : ℝ) =
          ((⌊(a + w) / δ⌋ + 1 - ⌈a / δ⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h]
      rw [show (((⌊(a + w) / δ⌋ + 1 - ⌈a / δ⌉).toNat : ℕ) : ℝ) =
        (((⌊(a + w) / δ⌋ + 1 - ⌈a / δ⌉).toNat : ℤ) : ℝ) by norm_cast, this]
      push_cast
      linarith
    · rw [Int.toNat_of_nonpos h.le]
      push_cast
      linarith
  · rw [Finset.mem_Icc]
    constructor
    · rw [Int.ceil_le, div_le_iff₀ hδ]
      linarith
    · rw [Int.le_floor, le_div_iff₀ hδ]
      linarith

end Slab

/-! ### Non-vacuity -/

section Example

theorem norm_smul_unitVecOne (a : ℝ) : ‖a • unitVecOne‖ = |a| := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

theorem smul_unitVecOne_injective : Function.Injective fun a : ℝ => a • unitVecOne := by
  intro a b h
  have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
  simpa using this

/-- The interval `[0, 4]` in `ℝ¹`, as the closed ball about `2` of radius `2`. -/
noncomputable abbrev intervalZeroFour : Set (EuclideanSpace ℝ (Fin 1)) :=
  closedBall ((2 : ℝ) • unitVecOne) 2

open Classical in
/-- **A decomposition of the design `{0, 2, 4}` in `Ω = [0, 4]`** (`FlatDecomposition`, with
`d = 1`, `c₀ = 1/3`, `R = 3`, `η = 1/2`, `M = 1`): one one-dimensional piece with core
`[1, 3]` whose target is the interior point `2`, and the two boundary points `0` and `4` as
exceptional points. The core lies in the interior of `Ω`, while the boundary points of `Ω` are
covered by the exceptional points. -/
noncomputable def threePointDecomposition :
    FlatDecomposition threePointDesign intervalZeroFour 1 (1 / 3) 3 (1 / 2) 1 where
  ι := Unit
  dim := fun _ => 1
  dim_mem := fun _ => ⟨le_rfl, le_rfl⟩
  ψ := fun _ => AffineMap.id ℝ _
  ψ_injective := fun _ => Function.injective_id
  dom := fun _ => intervalZeroFour
  dom_subset := fun _ => subset_rfl
  dom_convex := fun _ => convex_closedBall _ _
  G := fun _ => threePointDesign
  S := fun _ => {(2 : ℝ) • unitVecOne}
  core := fun _ => closedBall ((2 : ℝ) • unitVecOne) 1
  V := {0, (4 : ℝ) • unitVecOne}
  c₀_pos := by norm_num
  R_nonneg := by norm_num
  η_pos := by norm_num
  V_subset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [threePointDesign]
  G_mem := by
    intro _ y hy
    refine ⟨hy, ?_⟩
    simp only [threePointDesign, Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [AffineMap.coe_id, id_eq, mem_closedBall, dist_eq_norm]
    rcases hy with rfl | rfl | rfl
    · rw [zero_sub, norm_neg, norm_smul_unitVecOne]; norm_num
    · simp
    · rw [← sub_smul, norm_smul_unitVecOne]; norm_num
  S_subset := fun _ => by simp [threePointDesign]
  cover := by
    intro z hz
    simp only [threePointDesign, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨(), _, Finset.mem_singleton_self _, rfl⟩
    · exact Or.inl (by simp)
  S_disjoint := fun _ _ _ _ _ _ _ => rfl
  V_disjoint := by
    intro _ y hy hyV
    rw [Finset.mem_singleton] at hy
    subst hy
    simp only [AffineMap.coe_id, id_eq, Finset.mem_insert, Finset.mem_singleton] at hyV
    rcases hyV with h | h
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
      norm_num at this
    · have := smul_unitVecOne_injective h
      norm_num at this
  overlap := fun _ _ => (Finset.card_le_univ _).trans (by simp)
  core_convex := fun _ => convex_closedBall _ _
  core_compact := fun _ => isCompact_closedBall _ _
  core_subset_ball := by
    intro _ z hz
    rw [mem_closedBall, dist_zero_right]
    calc ‖z‖ ≤ ‖z - (2 : ℝ) • unitVecOne‖ + ‖(2 : ℝ) • unitVecOne‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + 2 := by
        rw [norm_smul_unitVecOne, ← dist_eq_norm]
        have := mem_closedBall.1 hz
        norm_num
        linarith
      _ = 3 := by norm_num
  core_subset_interior := by
    intro _ z hz
    simp only [AffineMap.coe_id, preimage_id]
    exact interior_mono subset_rfl (by
      rw [interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) (by norm_num)))
  depth := by
    intro _ z hz φ
    have hcard : (1 / 3 : ℝ) * (threePointDesign.card : ℝ) ≤ 1 := by
      have : threePointDesign.card ≤ 3 := Finset.card_le_three
      have : (threePointDesign.card : ℝ) ≤ 3 := by exact_mod_cast this
      linarith
    refine hcard.trans ?_
    have hz' := abs_apply_sub_le_of_mem_closedBall hz
    have h2 : ((2 : ℝ) • unitVecOne) 0 = 2 := by simp
    rw [h2] at hz'
    obtain ⟨h1, h3⟩ := abs_le.1 hz'
    have hφz : φ z = z 0 * φ unitVecOne := by
      conv_lhs => rw [eq_smul_unitVecOne z]
      rw [map_smul, smul_eq_mul]
    rcases le_total 0 (φ unitVecOne) with hφ | hφ
    · have hmem : (4 : ℝ) • unitVecOne ∈ threePointDesign.filter fun y => φ z ≤ φ y := by
        rw [Finset.mem_filter, map_smul, smul_eq_mul, hφz]
        exact ⟨by simp [threePointDesign], by nlinarith⟩
      exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
    · have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ threePointDesign.filter
          fun y => φ z ≤ φ y := by
        rw [Finset.mem_filter, map_zero, hφz]
        exact ⟨by simp [threePointDesign], by nlinarith⟩
      exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  mid := by
    intro _ z hz
    have hcard : (1 / 3 : ℝ) * (threePointDesign.card : ℝ) ≤ 1 := by
      have : threePointDesign.card ≤ 3 := Finset.card_le_three
      have : (threePointDesign.card : ℝ) ≤ 3 := by exact_mod_cast this
      linarith
    refine hcard.trans ?_
    have hmem : (2 : ℝ) • unitVecOne ∈ threePointDesign.filter
        fun y => (2 : ℝ) • y - z ∈ closedBall ((2 : ℝ) • unitVecOne) 1 := by
      rw [Finset.mem_filter]
      refine ⟨by simp [threePointDesign], ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      rw [show (2 : ℝ) • ((2 : ℝ) • unitVecOne) - z - (2 : ℝ) • unitVecOne =
        -(z - (2 : ℝ) • unitVecOne) by module, norm_neg]
      exact hz
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  target_depth := by
    intro _ y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    have hne : (closedBall ((2 : ℝ) • unitVecOne) 1)ᶜ.Nonempty :=
      ⟨(4 : ℝ) • unitVecOne, by
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, ← sub_smul, norm_smul_unitVecOne]
        norm_num⟩
    have : (1 : ℝ) ≤ infDist ((2 : ℝ) • unitVecOne) (closedBall ((2 : ℝ) • unitVecOne) 1)ᶜ := by
      rw [le_infDist hne]
      intro y hy
      rw [mem_compl_iff, mem_closedBall, not_le, dist_comm] at hy
      exact hy.le
    linarith

/-- **Non-vacuity of Theorem 4.11 on all of `Ω`** (`FlatDecomposition.exists_discreteNet`):
for the design `{0, 2, 4}` in `Ω = [0, 4]` (`threePointDecomposition`), every convex function on
`[0, 4]` with `(1/3) ∑ f² ≤ 1` is within `1` of one of at most
`exp(3 (log 7 + flatPieceBound 1 2 (1/3) 40 4))` functions in the full metric
`(1/3) ∑ (f − g)²`, including the two boundary points of `Ω`. -/
example : ∃ N : Finset (EuclideanSpace ℝ (Fin 1) → ℝ),
    Real.log N.card ≤ 3 * (Real.log 7 + flatPieceBound 1 2 (1 / 3) 40 4) ∧
      ∀ f, ConvexOn ℝ intervalZeroFour f →
        ∑ z ∈ threePointDesign, |f z| ^ (2 : ℝ) ≤ (threePointDesign.card : ℝ) →
        ∃ g ∈ N, ∑ z ∈ threePointDesign, |f z - g z| ^ (2 : ℝ) ≤
          (threePointDesign.card : ℝ) := by
  classical
  obtain ⟨N, hN, hnet⟩ := threePointDecomposition.exists_discreteNet (p := 2) two_pos one_pos
    one_pos
  have hP : threePointDesign.card = 3 := by
    have h1 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ (2 : ℝ) • unitVecOne := fun h => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h; norm_num at this
    have h2 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ (4 : ℝ) • unitVecOne := fun h => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h; norm_num at this
    have h3 : (2 : ℝ) • unitVecOne ≠ (4 : ℝ) • unitVecOne := fun h => by
      have := smul_unitVecOne_injective h; norm_num at this
    simp [threePointDesign, Finset.card_insert_of_notMem, h1, h2, h3]
  have hcard : threePointDecomposition.card = 3 := by
    have hV : ({0, (4 : ℝ) • unitVecOne} : Finset (EuclideanSpace ℝ (Fin 1))).card = 2 := by
      refine Finset.card_pair fun h => ?_
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h; norm_num at this
    simp only [FlatDecomposition.card]
    rw [show threePointDecomposition.V = {0, (4 : ℝ) • unitVecOne} from rfl, hV]
    rfl
  refine ⟨N, ?_, fun f hf hft => ?_⟩
  · rw [hcard, hP] at hN
    convert hN using 3 <;> norm_num
  · obtain ⟨g, hg, hfg⟩ := hnet f (fun _ => hf) (by simpa using hft)
    exact ⟨g, hg, by simpa using hfg⟩

end Example

section Example2

/-- The design `x = (0, 2, 4)` in `ℝ¹`. -/
noncomputable def threePointMap (i : Fin 3) : EuclideanSpace ℝ (Fin 1) :=
  (2 * (i : ℝ)) • unitVecOne

theorem threePointMap_injective : Function.Injective threePointMap := by
  intro i j h
  have := smul_unitVecOne_injective h
  have : (i : ℝ) = j := by linarith
  exact Fin.ext (by exact_mod_cast this)

theorem image_threePointMap : Finset.univ.image threePointMap = threePointDesign := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, threePointDesign, Finset.mem_insert,
    Finset.mem_singleton, threePointMap]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩

/-- **Non-vacuity of `FlatDecomposition.hasLocalEntropyBound` (and `hasLocalEntropyBound_add`)**:
for the design `x = (0, 2, 4)` in `Ω = [0, 4]` and `f₀ = 0`, the entropy bound (48) holds for every
`t > 0` with the constant of the decomposition `threePointDecomposition`, with no entropy
premise. -/
example : ∃ A : ℝ, ∀ t, 0 < t →
    HasLocalEntropy (convexClass intervalZeroFour) threePointMap 0 t t A ((1 : ℕ) / 2 : ℝ) := by
  let Δ : FlatDecomposition (Finset.univ.image threePointMap) intervalZeroFour 1 (1 / 3) 3
      (1 / 2) 1 := image_threePointMap.symm ▸ threePointDecomposition
  exact ⟨Δ.entropyConst, fun t ht => Δ.hasLocalEntropyBound threePointMap_injective le_rfl
    (fun i => ⟨fun _ => 0, concaveOn_const 0 (Δ.dom_convex i), fun _ _ => rfl⟩) ht⟩

end Example2

/-! ### The equispaced design on an interval (`d = 1`) -/

section GridOne

theorem unitVecOne_apply_zero : unitVecOne 0 = 1 := by simp

theorem smul_unitVecOne_apply_zero (a : ℝ) : (a • unitVecOne) 0 = a := by simp

theorem norm_eq_abs_apply_zero (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  conv_lhs => rw [eq_smul_unitVecOne u]
  exact norm_smul_unitVecOne _

theorem mem_closedBall_smul_unitVecOne_iff {u : EuclideanSpace ℝ (Fin 1)} {c ρ : ℝ} :
    u ∈ closedBall (c • unitVecOne) ρ ↔ |u 0 - c| ≤ ρ := by
  rw [mem_closedBall, dist_eq_norm, norm_eq_abs_apply_zero]
  simp

theorem mem_ball_smul_unitVecOne_iff {u : EuclideanSpace ℝ (Fin 1)} {c ρ : ℝ} :
    u ∈ ball (c • unitVecOne) ρ ↔ |u 0 - c| < ρ := by
  rw [mem_ball, dist_eq_norm, norm_eq_abs_apply_zero]
  simp

/-- **Half-space depth in `ℝ¹`**: if at least `c` points of `G` lie on each side of `x`, then
`x` has half-space depth at least `c` in `G`. -/
theorem hasHalfspaceDepth_of_one_dim {G : Finset (EuclideanSpace ℝ (Fin 1))} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hle : c ≤ ((G.filter fun y => y 0 ≤ x 0).card : ℝ))
    (hge : c ≤ ((G.filter fun y => x 0 ≤ y 0).card : ℝ)) : HasHalfspaceDepth G c x := by
  intro φ
  have hφ : ∀ z : EuclideanSpace ℝ (Fin 1), φ z = z 0 * φ unitVecOne := fun z => by
    conv_lhs => rw [eq_smul_unitVecOne z]
    rw [map_smul, smul_eq_mul]
  rcases le_total 0 (φ unitVecOne) with h | h
  · have hsub : G.filter (fun y => x 0 ≤ y 0) ⊆ G.filter (fun y => φ x ≤ φ y) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      rw [hφ x, hφ y]
      exact mul_le_mul_of_nonneg_right hy.2 h
    exact hge.trans (by exact_mod_cast Finset.card_le_card hsub)
  · have hsub : G.filter (fun y => y 0 ≤ x 0) ⊆ G.filter (fun y => φ x ≤ φ y) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      rw [hφ x, hφ y]
      exact mul_le_mul_of_nonpos_right hy.2 h
    exact hle.trans (by exact_mod_cast Finset.card_le_card hsub)

/-- **Integers in an interval**: if `lo ≤ α ≤ β ≤ hi`, at least `⌊β⌋₊ + 1 − ⌈α⌉₊` integers
of `[lo, hi]` lie in `[α, β]`. -/
theorem le_card_filter_Icc {lo hi : ℕ} {α β : ℝ} (hα : (lo : ℝ) ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ hi) :
    ⌊β⌋₊ + 1 - ⌈α⌉₊ ≤ ((Finset.Icc lo hi).filter fun j : ℕ => α ≤ j ∧ (j : ℝ) ≤ β).card := by
  have hα0 : 0 ≤ α := (Nat.cast_nonneg lo).trans hα
  calc ⌊β⌋₊ + 1 - ⌈α⌉₊ = (Finset.Icc ⌈α⌉₊ ⌊β⌋₊).card := by rw [Nat.card_Icc]
    _ ≤ _ := Finset.card_le_card fun j hj => by
      rw [Finset.mem_Icc] at hj
      have h1 : α ≤ j := (Nat.ceil_le.1 hj.1)
      have h2 : (j : ℝ) ≤ β := (Nat.le_floor_iff (hα0.trans hαβ)).1 hj.2
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, h1, h2⟩
      · exact_mod_cast hα.trans h1
      · exact_mod_cast h2.trans hβ

end GridOne

section GridOneDecomposition

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

variable (N : ℕ)

/-- The equispaced design `x_j = j`, `j = 0, …, N`, in `ℝ¹` (the paper's grid design of
Section 2.2 for `d = 1`, `Ω = [0, N]`, `δ = 1`; any other spacing and interval are an affine
image). -/
noncomputable def gridOneMap (j : Fin (N + 1)) : ℝ¹ := ((j : ℕ) : ℝ) • unitVecOne

/-- The interval `Ω = [0, N]`. -/
noncomputable abbrev gridOneDomain : Set ℝ¹ := closedBall (((N : ℝ) / 2) • unitVecOne) ((N : ℝ) / 2)

/-- The largest distance from the end `s` covered by the targets on that side: `⌊N/2⌋` from the
left end (`s = true`), `⌊(N − 1)/2⌋` from the right end. -/
def gridOneHalf (s : Bool) : ℕ := if s then N / 2 else (N - 1) / 2

/-- The position of the point at distance `a` from the end `s`. -/
noncomputable def gridOnePos (s : Bool) (a : ℝ) : ℝ := if s then a else N - a

/-- The affine parametrization of the pieces at scale `2^{r+2}` on the side `s`:
`u ↦ pos_s(2^{r+2} u)`. -/
noncomputable def gridOnePsi (r : ℕ) (s : Bool) : ℝ¹ →ᵃ[ℝ] ℝ¹ where
  toFun u := (if s then (0 : ℝ) else N) • unitVecOne +
    (if s then (2 : ℝ) ^ (r + 2) else -(2 : ℝ) ^ (r + 2)) • u
  linear := (if s then (2 : ℝ) ^ (r + 2) else -(2 : ℝ) ^ (r + 2)) • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]
    abel

theorem gridOnePsi_apply_zero (r : ℕ) (s : Bool) (u : ℝ¹) :
    (gridOnePsi N r s u) 0 = gridOnePos N s ((2 : ℝ) ^ (r + 2) * u 0) := by
  simp only [gridOnePsi, AffineMap.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    gridOnePos]
  cases s <;> simp [sub_eq_add_neg]

theorem gridOnePsi_smul (r : ℕ) (s : Bool) (a : ℝ) :
    gridOnePsi N r s ((a / (2 : ℝ) ^ (r + 2)) • unitVecOne) = gridOnePos N s a • unitVecOne := by
  rw [eq_smul_unitVecOne (gridOnePsi N r s _), gridOnePsi_apply_zero,
    smul_unitVecOne_apply_zero]
  congr 2
  field_simp

theorem gridOnePsi_injective (r : ℕ) (s : Bool) : Function.Injective (gridOnePsi N r s) := by
  intro u v h
  have h0 := congrArg (fun z : ℝ¹ => z 0) h
  simp only [gridOnePsi_apply_zero, gridOnePos] at h0
  have hS : (2 : ℝ) ^ (r + 2) ≠ 0 := by positivity
  have : u 0 = v 0 := by cases s <;> simpa [hS] using h0
  rw [eq_smul_unitVecOne u, eq_smul_unitVecOne v, this]

/-- The largest target distance of the piece `(r, s)`: `min(2^{r+3} − 1, half_s)`. -/
def gridOneJmax (r : ℕ) (s : Bool) : ℕ := min (2 ^ (r + 3) - 1) (gridOneHalf N s)

/-- The points of the piece at scale `2^{r+2}`, in its coordinates: `j/2^{r+2}` for
`2^r ≤ j ≤ min(2^{r+4}, N)` (distances from the end). -/
noncomputable def gridOneG (r : ℕ) : Finset ℝ¹ :=
  (Finset.Icc (2 ^ r) (min (2 ^ (r + 4)) N)).image fun j : ℕ => ((j : ℝ) / 2 ^ (r + 2)) • unitVecOne

/-- The targets of the piece `(r, s)`: the distances `2^{r+2} ≤ j ≤ jmax`. -/
noncomputable def gridOneS (r : ℕ) (s : Bool) : Finset ℝ¹ :=
  (Finset.Icc (2 ^ (r + 2)) (gridOneJmax N r s)).image
    fun j : ℕ => ((j : ℝ) / 2 ^ (r + 2)) • unitVecOne

/-- The core of the piece `(r, s)`: `[1/2, jmax/2^{r+2} + 1/2]` if the piece has targets, else
empty. -/
noncomputable def gridOneCore (r : ℕ) (s : Bool) : Set ℝ¹ :=
  if 2 ^ (r + 2) ≤ gridOneJmax N r s then
    closedBall ((((gridOneJmax N r s : ℝ) / 2 ^ (r + 2) + 1) / 2) • unitVecOne)
      ((gridOneJmax N r s : ℝ) / 2 ^ (r + 2) / 2)
  else ∅

theorem mem_gridOneCore {r : ℕ} {s : Bool} {u : ℝ¹} :
    u ∈ gridOneCore N r s ↔ 2 ^ (r + 2) ≤ gridOneJmax N r s ∧
      (2 : ℝ) ^ (r + 1) ≤ 2 ^ (r + 2) * u 0 ∧
        (2 : ℝ) ^ (r + 2) * u 0 ≤ gridOneJmax N r s + 2 ^ (r + 1) := by
  unfold gridOneCore
  split_ifs with h
  · rw [mem_closedBall_smul_unitVecOne_iff, abs_le]
    have hS : (0 : ℝ) < 2 ^ (r + 2) := by positivity
    have e1 : (2 : ℝ) ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h, ?_, ?_⟩
      · have : (1 : ℝ) / 2 ≤ u 0 := by linarith
        rw [e1]; nlinarith
      · have : u 0 ≤ (gridOneJmax N r s : ℝ) / 2 ^ (r + 2) + 1 / 2 := by linarith
        have h3 := mul_le_mul_of_nonneg_left this hS.le
        rw [mul_add, mul_div_cancel₀ _ hS.ne'] at h3
        rw [e1] at h3 ⊢; linarith
    · rintro ⟨-, h1, h2⟩
      have h1' : (1 : ℝ) / 2 ≤ u 0 := by
        rw [e1] at h1
        have : (0 : ℝ) < 2 ^ (r + 1) := by positivity
        nlinarith
      have h2' : u 0 ≤ (gridOneJmax N r s : ℝ) / 2 ^ (r + 2) + 1 / 2 := by
        rw [div_add' _ _ _ hS.ne', le_div_iff₀ hS]
        rw [e1] at h2 ⊢; linarith
      constructor <;> linarith
  · simp only [mem_empty_iff_false, false_iff, not_and]
    exact fun h' => absurd h' h

/-- The exceptional points: the design points within distance `3` of an end of `[0, N]`. -/
noncomputable def gridOneV : Finset ℝ¹ :=
  (Finset.univ.image (gridOneMap N)).filter fun z => z 0 < 4 ∨ (N : ℝ) - 4 < z 0

end GridOneDecomposition

section GridOneFields

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

variable (N : ℕ)

private theorem pow_facts (r : ℕ) : 2 ^ (r + 1) = 2 * 2 ^ r ∧ 2 ^ (r + 2) = 4 * 2 ^ r ∧
    2 ^ (r + 3) = 8 * 2 ^ r ∧ 2 ^ (r + 4) = 16 * 2 ^ r ∧ 1 ≤ 2 ^ r :=
  ⟨by ring, by ring, by ring, by ring, Nat.one_le_two_pow⟩

private theorem pow_facts_real (r : ℕ) : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r ∧
    (2 : ℝ) ^ (r + 2) = 4 * 2 ^ r ∧ (1 : ℝ) ≤ 2 ^ r :=
  ⟨by ring, by ring, one_le_pow₀ (by norm_num)⟩

theorem gridOneHalf_mul_two_le (s : Bool) : 2 * gridOneHalf N s ≤ N := by
  unfold gridOneHalf; cases s <;> simp <;> omega

theorem gridOneJmax_le (r : ℕ) (s : Bool) :
    gridOneJmax N r s ≤ 2 ^ (r + 3) - 1 ∧ gridOneJmax N r s ≤ gridOneHalf N s :=
  ⟨min_le_left _ _, min_le_right _ _⟩

theorem gridOnePos_natCast (s : Bool) {a : ℕ} (ha : a ≤ N) :
    gridOnePos N s a = ((if s then a else N - a : ℕ) : ℝ) := by
  cases s <;> simp [gridOnePos, Nat.cast_sub ha]

theorem natCast_smul_mem_image_gridOneMap {k : ℕ} (hk : k ≤ N) :
    ((k : ℝ) • unitVecOne) ∈ Finset.univ.image (gridOneMap N) :=
  Finset.mem_image.2 ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩

theorem gridOne_scale_injective (r : ℕ) :
    Function.Injective fun j : ℕ => ((j : ℝ) / 2 ^ (r + 2)) • unitVecOne := by
  intro i j h
  have := smul_unitVecOne_injective h
  have hS : (2 : ℝ) ^ (r + 2) ≠ 0 := by positivity
  simp only [div_left_inj₀ hS, Nat.cast_inj] at this
  exact this

theorem card_filter_gridOneG (r : ℕ) (p : ℝ¹ → Prop) [DecidablePred p] :
    ((gridOneG N r).filter p).card = ((Finset.Icc (2 ^ r) (min (2 ^ (r + 4)) N)).filter
      fun j : ℕ => p (((j : ℝ) / 2 ^ (r + 2)) • unitVecOne)).card := by
  rw [gridOneG, Finset.filter_image, Finset.card_image_of_injective _ (gridOne_scale_injective r)]

theorem card_gridOneG_le (r : ℕ) : (gridOneG N r).card ≤ 2 ^ (r + 4) := by
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Icc]
  obtain ⟨-, -, -, h4, h0⟩ := pow_facts r
  omega

theorem gridOne_g_mem (r : ℕ) (s : Bool) :
    ∀ y ∈ gridOneG N r, gridOnePsi N r s y ∈ Finset.univ.image (gridOneMap N) ∧
      gridOnePsi N r s y ∈ gridOneDomain N := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_Icc] at hj
  have hjN : j ≤ N := hj.2.trans (min_le_right _ _)
  rw [gridOnePsi_smul, gridOnePos_natCast N s hjN]
  set k : ℕ := if s then j else N - j with hk
  have hkN : k ≤ N := by rw [hk]; split_ifs <;> omega
  refine ⟨natCast_smul_mem_image_gridOneMap N hkN, ?_⟩
  rw [mem_closedBall_smul_unitVecOne_iff, smul_unitVecOne_apply_zero, abs_le]
  have : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor <;> linarith

theorem gridOneS_subset (r : ℕ) (s : Bool) : gridOneS N r s ⊆ gridOneG N r := by
  refine Finset.image_subset_image (Finset.Icc_subset_Icc ?_ ?_)
  · obtain ⟨-, h2, -, -, -⟩ := pow_facts r; omega
  · obtain ⟨h1, h2⟩ := gridOneJmax_le N r s
    have h3 := gridOneHalf_mul_two_le N s
    obtain ⟨-, -, h8, h16, -⟩ := pow_facts r
    refine le_min ?_ ?_ <;> omega

/-- Every target of the piece `(r, s)` is a point `pos_s(a)` with `2^{r+2} ≤ a ≤ jmax`. -/
theorem gridOne_target (r : ℕ) (s : Bool) {y : ℝ¹} (hy : y ∈ gridOneS N r s) :
    ∃ a : ℕ, 2 ^ (r + 2) ≤ a ∧ a ≤ gridOneJmax N r s ∧
      y = ((a : ℝ) / 2 ^ (r + 2)) • unitVecOne ∧
      gridOnePsi N r s y = gridOnePos N s a • unitVecOne := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_Icc] at ha
  exact ⟨a, ha.1, ha.2, rfl, gridOnePsi_smul N r s a⟩

theorem gridOne_cover :
    ∀ x ∈ Finset.univ.image (gridOneMap N), x ∈ gridOneV N ∨
      ∃ i : Fin (Nat.log 2 N + 1) × Bool, ∃ y ∈ gridOneS N i.1 i.2,
        gridOnePsi N i.1 i.2 y = x := by
  intro x hx
  by_cases hV : x 0 < 4 ∨ (N : ℝ) - 4 < x 0
  · exact Or.inl (Finset.mem_filter.2 ⟨hx, hV⟩)
  right
  obtain ⟨⟨p, hpN⟩, -, rfl⟩ := Finset.mem_image.1 hx
  simp only [gridOneMap, smul_unitVecOne_apply_zero, not_or, not_lt] at hV
  have hp4 : 4 ≤ p := by exact_mod_cast hV.1
  have hpN4 : p + 4 ≤ N := by
    have : ((p + 4 : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  -- the side and the distance from that end
  obtain ⟨s, a, ha4, hah, hpos⟩ : ∃ s : Bool, ∃ a : ℕ, 4 ≤ a ∧ a ≤ gridOneHalf N s ∧
      gridOnePos N s a = p := by
    by_cases hs : p ≤ N / 2
    · exact ⟨true, p, hp4, by simp [gridOneHalf, hs], by simp [gridOnePos]⟩
    · refine ⟨false, N - p, by omega, by simp [gridOneHalf]; omega, ?_⟩
      simp only [gridOnePos, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.cast_sub (by omega)]
      ring
  have haN : a ≤ N := by have := gridOneHalf_mul_two_le N s; omega
  set r := Nat.log 2 a - 2 with hr
  have hlog2 : 2 ≤ Nat.log 2 a := Nat.le_log_of_pow_le one_lt_two (by norm_num; omega)
  have hr2 : r + 2 = Nat.log 2 a := by omega
  have h1 : 2 ^ (r + 2) ≤ a := by rw [hr2]; exact Nat.pow_log_le_self 2 (by omega)
  have h2 : a < 2 ^ (r + 3) := by
    rw [show r + 3 = (Nat.log 2 a).succ by omega]
    exact Nat.lt_pow_succ_log_self one_lt_two a
  have hrK : r < Nat.log 2 N + 1 := by
    have := Nat.log_mono_right (b := 2) haN
    omega
  refine ⟨(⟨r, hrK⟩, s), ((a : ℝ) / 2 ^ (r + 2)) • unitVecOne, ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨h1, ?_⟩, rfl⟩
    show a ≤ gridOneJmax N r s
    exact le_min (by omega) hah
  · simp only
    rw [gridOnePsi_smul, hpos]
    rfl

theorem gridOne_s_disjoint (i j : Fin (Nat.log 2 N + 1) × Bool) :
    ∀ y ∈ gridOneS N i.1 i.2, ∀ y' ∈ gridOneS N j.1 j.2,
      gridOnePsi N i.1 i.2 y = gridOnePsi N j.1 j.2 y' → i = j := by
  intro y hy y' hy' he
  obtain ⟨a, ha1, ha2, -, hψ⟩ := gridOne_target N _ _ hy
  obtain ⟨a', ha1', ha2', -, hψ'⟩ := gridOne_target N _ _ hy'
  rw [hψ, hψ'] at he
  have he0 := smul_unitVecOne_injective he
  obtain ⟨hj1, hj2⟩ := gridOneJmax_le N i.1 i.2
  obtain ⟨hj1', hj2'⟩ := gridOneJmax_le N j.1 j.2
  have hh := gridOneHalf_mul_two_le N i.2
  have hh' := gridOneHalf_mul_two_le N j.2
  obtain ⟨-, h4, h8, -, h0⟩ := pow_facts i.1
  obtain ⟨-, h4', h8', -, h0'⟩ := pow_facts j.1
  -- same side and same distance
  have key : i.2 = j.2 ∧ a = a' := by
    rcases i with ⟨r, s⟩
    rcases j with ⟨r', s'⟩
    simp only at *
    cases s <;> cases s' <;> simp only [gridOnePos, gridOneHalf, Bool.false_eq_true,
      ↓reduceIte] at he0 hh hh' hj2 hj2' ⊢
    · have : (a : ℝ) = a' := by linarith
      exact ⟨trivial, by exact_mod_cast this⟩
    · exfalso
      have : ((a + a' : ℕ) : ℝ) = N := by push_cast; linarith
      have : a + a' = N := by exact_mod_cast this
      omega
    · exfalso
      have : ((a + a' : ℕ) : ℝ) = N := by push_cast; linarith
      have : a + a' = N := by exact_mod_cast this
      omega
    · exact ⟨trivial, by exact_mod_cast he0⟩
  obtain ⟨hs, rfl⟩ := key
  have hr : i.1.val = j.1.val := by
    have e1 : Nat.log 2 a = i.1 + 2 :=
      Nat.log_eq_of_pow_le_of_lt_pow ha1 (by rw [show i.1.val + 2 + 1 = i.1 + 3 by ring]; omega)
    have e2 : Nat.log 2 a = j.1 + 2 :=
      Nat.log_eq_of_pow_le_of_lt_pow ha1' (by rw [show j.1.val + 2 + 1 = j.1 + 3 by ring]; omega)
    omega
  exact Prod.ext (Fin.ext hr) hs

theorem gridOne_v_disjoint (i : Fin (Nat.log 2 N + 1) × Bool) :
    ∀ y ∈ gridOneS N i.1 i.2, gridOnePsi N i.1 i.2 y ∉ gridOneV N := by
  intro y hy hV
  obtain ⟨a, ha1, ha2, -, hψ⟩ := gridOne_target N _ _ hy
  rw [hψ, gridOneV, Finset.mem_filter, smul_unitVecOne_apply_zero] at hV
  obtain ⟨hj1, hj2⟩ := gridOneJmax_le N i.1 i.2
  have hh := gridOneHalf_mul_two_le N i.2
  obtain ⟨-, h4, -, -, h0⟩ := pow_facts i.1
  rcases i with ⟨r, s⟩
  simp only at *
  cases s <;> simp only [gridOnePos, gridOneHalf, Bool.false_eq_true, ↓reduceIte] at hV hh hj2
  · rcases hV.2 with h | h
    · have : (N : ℝ) < a + 4 := by linarith
      have : N < a + 4 := by exact_mod_cast this
      omega
    · have : (a : ℝ) < 4 := by linarith
      have : a < 4 := by exact_mod_cast this
      omega
  · rcases hV.2 with h | h
    · have : a < 4 := by exact_mod_cast h
      omega
    · have : (N : ℝ) < a + 4 := by linarith
      have : N < a + 4 := by exact_mod_cast this
      omega

end GridOneFields

section GridOneFields2

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

variable (N : ℕ)

theorem gridOne_overlap :
    ∀ x ∈ Finset.univ.image (gridOneMap N),
      (Finset.univ.filter fun i : Fin (Nat.log 2 N + 1) × Bool =>
        x ∈ (gridOneG N i.1).image (gridOnePsi N i.1 i.2)).card ≤ 10 := by
  intro x hx
  obtain ⟨⟨p, hpN⟩, -, rfl⟩ := Finset.mem_image.1 hx
  have hpN' : p ≤ N := by omega
  set T : Finset (ℕ × Bool) :=
    (Finset.Icc (Nat.log 2 p - 4) (Nat.log 2 p) ×ˢ {true}) ∪
      (Finset.Icc (Nat.log 2 (N - p) - 4) (Nat.log 2 (N - p)) ×ˢ {false}) with hT
  have hTcard : T.card ≤ 10 := by
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Finset.card_product, Finset.card_singleton, mul_one, Nat.card_Icc]
    omega
  refine le_trans (Finset.card_le_card_of_injOn (fun i => (i.1.val, i.2)) ?_ ?_) hTcard
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_Icc] at hj
    have hjN : j ≤ N := hj.2.trans (min_le_right _ _)
    have hj0 : j ≠ 0 := by have := Nat.one_le_two_pow (n := i.1.val); omega
    rw [gridOnePsi_smul] at he
    have he0 := smul_unitVecOne_injective he
    have hlo : i.1.val ≤ Nat.log 2 j := Nat.le_log_of_pow_le one_lt_two hj.1
    have hhi : Nat.log 2 j < i.1.val + 5 := Nat.log_lt_of_lt_pow hj0 (by
      have := hj.2.trans (min_le_left _ _)
      have : 2 ^ (i.1.val + 4) < 2 ^ (i.1.val + 5) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega)
    simp only [Finset.coe_union, Finset.coe_product, Finset.coe_Icc, Finset.coe_singleton,
      Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff, hT]
    rcases i with ⟨r, s⟩
    cases s
    · right
      simp only [gridOnePos, Bool.false_eq_true, ↓reduceIte] at he0
      have : ((j + p : ℕ) : ℝ) = N := by push_cast; linarith
      have hjp : j = N - p := by have : j + p = N := by exact_mod_cast this
                                 omega
      subst hjp
      exact ⟨⟨by omega, by omega⟩, rfl⟩
    · left
      simp only [gridOnePos, ↓reduceIte] at he0
      have hjp : j = p := by exact_mod_cast he0
      subst hjp
      exact ⟨⟨by omega, by omega⟩, rfl⟩
  · intro i _ j _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2

theorem gridOne_core_convex (r : ℕ) (s : Bool) : Convex ℝ (gridOneCore N r s) := by
  unfold gridOneCore; split_ifs
  · exact convex_closedBall _ _
  · exact convex_empty

theorem gridOne_core_compact (r : ℕ) (s : Bool) : IsCompact (gridOneCore N r s) := by
  unfold gridOneCore; split_ifs
  · exact isCompact_closedBall _ _
  · exact isCompact_empty

/-- The facts about a point of a core, in the coordinate `X = 2^{r+2} u`. -/
theorem gridOne_core_facts {r : ℕ} {s : Bool} {u : ℝ¹} (hu : u ∈ gridOneCore N r s) :
    4 * 2 ^ r ≤ gridOneJmax N r s ∧ gridOneJmax N r s ≤ 8 * 2 ^ r - 1 ∧
      2 * gridOneJmax N r s ≤ N ∧
      2 * (2 : ℝ) ^ r ≤ 4 * 2 ^ r * u 0 ∧
        4 * (2 : ℝ) ^ r * u 0 ≤ gridOneJmax N r s + 2 * 2 ^ r := by
  rw [mem_gridOneCore] at hu
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨e1, e2, -⟩ := pow_facts_real r
  obtain ⟨-, n2, n3, -, -⟩ := pow_facts r
  obtain ⟨j1, j2⟩ := gridOneJmax_le N r s
  have hh := gridOneHalf_mul_two_le N s
  rw [n2] at h1
  rw [n3] at j1
  refine ⟨by omega, by omega, by omega, by rw [e1, e2] at h2; exact h2,
    by rw [e1, e2] at h3; exact h3⟩

theorem gridOne_core_subset_ball (r : ℕ) (s : Bool) : gridOneCore N r s ⊆ closedBall 0 3 := by
  intro u hu
  obtain ⟨-, h2, -, h4, h5⟩ := gridOne_core_facts N hu
  have ha : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h2' : (gridOneJmax N r s : ℝ) ≤ 8 * 2 ^ r := by
    have : gridOneJmax N r s ≤ 8 * 2 ^ r := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < 4 * 2 ^ r := by positivity
  have hu0 : 0 ≤ u 0 := by
    refine le_of_mul_le_mul_left ?_ hpos
    rw [mul_zero]; linarith
  have hu3 : u 0 ≤ 3 := by
    refine le_of_mul_le_mul_left ?_ hpos
    linarith
  rw [mem_closedBall, dist_zero_right, norm_eq_abs_apply_zero, abs_le]
  constructor <;> linarith

theorem gridOne_core_subset_interior (r : ℕ) (s : Bool) :
    gridOneCore N r s ⊆ interior (gridOnePsi N r s ⁻¹' gridOneDomain N) := by
  intro u hu
  obtain ⟨h1, -, h3, h4, h5⟩ := gridOne_core_facts N hu
  have ha : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h1' : 4 * (2 : ℝ) ^ r ≤ gridOneJmax N r s := by exact_mod_cast h1
  have h3' : 2 * (gridOneJmax N r s : ℝ) ≤ N := by exact_mod_cast h3
  have hN : (0 : ℝ) < N := by linarith
  refine preimage_interior_subset_interior_preimage
    (AffineMap.continuous_of_finiteDimensional _) ?_
  rw [mem_preimage, interior_closedBall _ (by positivity), mem_ball_smul_unitVecOne_iff,
    gridOnePsi_apply_zero, abs_lt]
  have e : (2 : ℝ) ^ (r + 2) = 4 * 2 ^ r := by ring
  rw [e]
  have hX0 : 0 < 4 * 2 ^ r * u 0 := by linarith
  have hXN : 4 * 2 ^ r * u 0 < N := by linarith
  cases s <;> simp only [gridOnePos, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith

theorem gridOne_depth (r : ℕ) (s : Bool) :
    ∀ x ∈ gridOneCore N r s, HasHalfspaceDepth (gridOneG N r) (1 / 16 * (gridOneG N r).card) x := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridOne_core_facts N hx
  obtain ⟨-, n2, -, n4, n0⟩ := pow_facts r
  set a := 2 ^ r with ha
  have haR : ((a : ℕ) : ℝ) = (2 : ℝ) ^ r := by rw [ha]; push_cast; ring
  rw [← haR] at h4 h5
  have hG : (1 / 16 : ℝ) * (gridOneG N r).card ≤ a := by
    have := card_gridOneG_le N r
    rw [n4] at this
    have : ((gridOneG N r).card : ℝ) ≤ 16 * a := by exact_mod_cast this
    linarith
  have hS : (0 : ℝ) < 2 ^ (r + 2) := by positivity
  have eS : (2 : ℝ) ^ (r + 2) = 4 * a := by rw [haR]; ring
  set X := 4 * (a : ℝ) * x 0 with hX
  set hi := min (2 ^ (r + 4)) N with hhi
  have hhi1 : 4 * a + gridOneJmax N r s ≤ hi := le_min (by omega) (by omega)
  refine hasHalfspaceDepth_of_one_dim (hG.trans ?_) (hG.trans ?_)
  · -- points to the left of `x`
    rw [card_filter_gridOneG]
    have hcnt := le_card_filter_Icc (lo := 2 ^ r) (hi := hi) (α := (a : ℝ))
      (β := ((2 * a : ℕ) : ℝ)) le_rfl (by push_cast; linarith)
      (by have : 2 * a ≤ hi := by omega
          exact_mod_cast this)
    rw [Nat.floor_natCast, Nat.ceil_natCast] at hcnt
    have hsub := Finset.card_le_card (s := (Finset.Icc (2 ^ r) hi).filter
      fun j : ℕ => (a : ℝ) ≤ j ∧ (j : ℝ) ≤ ((2 * a : ℕ) : ℝ))
      (t := (Finset.Icc (2 ^ r) hi).filter
      fun j : ℕ => (((j : ℝ) / 2 ^ (r + 2)) • unitVecOne) 0 ≤ x 0) (by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, ?_⟩
        rw [smul_unitVecOne_apply_zero, div_le_iff₀ hS, eS]
        push_cast at hj
        linarith [hj.2.2])
    have : a ≤ ((Finset.Icc (2 ^ r) hi).filter
        fun j : ℕ => (((j : ℝ) / 2 ^ (r + 2)) • unitVecOne) 0 ≤ x 0).card := by omega
    exact_mod_cast this
  · -- points to the right of `x`
    rw [card_filter_gridOneG]
    have hXhi : X ≤ hi := by
      have : ((4 * a + gridOneJmax N r s : ℕ) : ℝ) ≤ hi := by exact_mod_cast hhi1
      push_cast at this
      linarith
    have hcnt := le_card_filter_Icc (lo := 2 ^ r) (hi := hi) (α := X) (β := (hi : ℝ))
      (show ((a : ℕ) : ℝ) ≤ X by have := Nat.cast_nonneg (α := ℝ) a; linarith) hXhi le_rfl
    rw [Nat.floor_natCast] at hcnt
    have hceil : ⌈X⌉₊ ≤ gridOneJmax N r s + 2 * a := Nat.ceil_le.2 (by push_cast; linarith)
    have hsub := Finset.card_le_card (s := (Finset.Icc (2 ^ r) hi).filter
      fun j : ℕ => X ≤ j ∧ (j : ℝ) ≤ hi)
      (t := (Finset.Icc (2 ^ r) hi).filter
      fun j : ℕ => x 0 ≤ (((j : ℝ) / 2 ^ (r + 2)) • unitVecOne) 0) (by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, ?_⟩
        rw [smul_unitVecOne_apply_zero, le_div_iff₀ hS, eS]
        linarith [hj.2.1])
    have : a ≤ ((Finset.Icc (2 ^ r) hi).filter
        fun j : ℕ => x 0 ≤ (((j : ℝ) / 2 ^ (r + 2)) • unitVecOne) 0).card := by omega
    exact_mod_cast this

end GridOneFields2

section GridOneFields3

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

variable (N : ℕ)

open Classical in
theorem gridOne_mid (r : ℕ) (s : Bool) :
    ∀ x ∈ gridOneCore N r s, 1 / 16 * ((gridOneG N r).card : ℝ) ≤
      (((gridOneG N r).filter fun y => (2 : ℝ) • y - x ∈ gridOneCore N r s).card : ℝ) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridOne_core_facts N hx
  obtain ⟨-, n2, -, n4, n0⟩ := pow_facts r
  set a := 2 ^ r with ha
  have haR : ((a : ℕ) : ℝ) = (2 : ℝ) ^ r := by rw [ha]; push_cast; ring
  rw [← haR] at h4 h5
  have hG : (1 / 16 : ℝ) * (gridOneG N r).card ≤ a := by
    have := card_gridOneG_le N r
    rw [n4] at this
    have : ((gridOneG N r).card : ℝ) ≤ 16 * a := by exact_mod_cast this
    linarith
  refine hG.trans ?_
  rw [card_filter_gridOneG]
  have hS : (0 : ℝ) < 2 ^ (r + 2) := by positivity
  have eS : (2 : ℝ) ^ (r + 2) = 4 * a := by rw [haR]; ring
  set J := gridOneJmax N r s with hJ
  set X := 4 * (a : ℝ) * x 0 with hX
  set hi := min (2 ^ (r + 4)) N with hhi
  have hhi1 : 4 * a + J ≤ hi := le_min (by omega) (by omega)
  have hhi1' : (4 * a + J : ℝ) ≤ hi := by exact_mod_cast hhi1
  have h1' : (4 * a : ℝ) ≤ J := by exact_mod_cast h1
  set α := (X + 2 * a) / 2 with hα
  set β := (X + J + 2 * a) / 2 with hβ
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast n0
  have hcnt := le_card_filter_Icc (lo := 2 ^ r) (hi := hi) (α := α) (β := β)
    (show ((a : ℕ) : ℝ) ≤ α by linarith) (by linarith) (by linarith)
  have hfl : β - 1 < ⌊β⌋₊ := Nat.sub_one_lt_floor β
  have hcl : (⌈α⌉₊ : ℝ) < α + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnat : ⌈α⌉₊ + 2 * a < ⌊β⌋₊ + 2 := by
    have : ((⌈α⌉₊ + 2 * a : ℕ) : ℝ) < ((⌊β⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hsub := Finset.card_le_card (s := (Finset.Icc (2 ^ r) hi).filter
      fun j : ℕ => α ≤ j ∧ (j : ℝ) ≤ β)
      (t := (Finset.Icc (2 ^ r) hi).filter
      fun j : ℕ => (2 : ℝ) • (((j : ℝ) / 2 ^ (r + 2)) • unitVecOne) - x ∈ gridOneCore N r s) (by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, ?_⟩
        rw [mem_gridOneCore]
        have hval : ((2 : ℝ) • (((j : ℝ) / 2 ^ (r + 2)) • unitVecOne) - x) 0 =
            2 * ((j : ℝ) / 2 ^ (r + 2)) - x 0 := by simp
        have key : (2 : ℝ) ^ (r + 2) * (2 * ((j : ℝ) / 2 ^ (r + 2)) - x 0) = 2 * j - X := by
          rw [hX, ← eS]; field_simp
        rw [hval, key, show (2 : ℝ) ^ (r + 1) = 2 * a by rw [haR]; ring]
        refine ⟨by rw [n2]; exact h1, ?_, ?_⟩ <;> linarith [hj.2.1, hj.2.2])
  have : a ≤ ((Finset.Icc (2 ^ r) hi).filter
      fun j : ℕ => (2 : ℝ) • (((j : ℝ) / 2 ^ (r + 2)) • unitVecOne) - x ∈
        gridOneCore N r s).card := by omega
  exact_mod_cast this

theorem gridOne_target_depth (r : ℕ) (s : Bool) :
    ∀ y ∈ gridOneS N r s, (1 / 4 : ℝ) < infDist y (gridOneCore N r s)ᶜ := by
  intro y hy
  obtain ⟨b, hb1, hb2, rfl, -⟩ := gridOne_target N r s hy
  have hcond : 2 ^ (r + 2) ≤ gridOneJmax N r s := hb1.trans hb2
  set J := gridOneJmax N r s with hJ
  have hS : (0 : ℝ) < 2 ^ (r + 2) := by positivity
  set c := ((J : ℝ) / 2 ^ (r + 2) + 1) / 2 with hc
  set ρ := (J : ℝ) / 2 ^ (r + 2) / 2 with hρ
  have hcore : gridOneCore N r s = closedBall (c • unitVecOne) ρ := by
    unfold gridOneCore
    split_ifs with h
    · rfl
    · exact absurd hcond h
  rw [hcore]
  have hb1' : (1 : ℝ) ≤ (b : ℝ) / 2 ^ (r + 2) := by
    rw [le_div_iff₀ hS, one_mul]; exact_mod_cast hb1
  have hb2' : (b : ℝ) / 2 ^ (r + 2) ≤ (J : ℝ) / 2 ^ (r + 2) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb2) hS.le
  have hρ0 : 0 ≤ ρ := by positivity
  have hne : (closedBall (c • unitVecOne) ρ)ᶜ.Nonempty :=
    ⟨(c + ρ + 1) • unitVecOne, by
      rw [mem_compl_iff, mem_closedBall_smul_unitVecOne_iff, smul_unitVecOne_apply_zero,
        not_le, show c + ρ + 1 - c = ρ + 1 by ring, abs_of_pos (by linarith)]
      linarith⟩
  have hhalf : (1 / 2 : ℝ) ≤ infDist (((b : ℝ) / 2 ^ (r + 2)) • unitVecOne)
      (closedBall (c • unitVecOne) ρ)ᶜ := by
    rw [le_infDist hne]
    intro z hz
    rw [mem_compl_iff, mem_closedBall_smul_unitVecOne_iff, not_le] at hz
    rw [dist_eq_norm, norm_eq_abs_apply_zero]
    simp only [PiLp.sub_apply, smul_unitVecOne_apply_zero]
    have hyc : |(b : ℝ) / 2 ^ (r + 2) - c| ≤ ρ - 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    have := abs_sub_abs_le_abs_sub (z 0 - c) ((b : ℝ) / 2 ^ (r + 2) - c)
    rw [abs_sub_comm ((b : ℝ) / 2 ^ (r + 2)) (z 0)]
    have e : z 0 - c - ((b : ℝ) / 2 ^ (r + 2) - c) = z 0 - (b : ℝ) / 2 ^ (r + 2) := by ring
    rw [e] at this
    linarith
  linarith

open Classical in
/-- **A decomposition of the equispaced design `{0, 1, …, N}` of `Ω = [0, N]`**
(`FlatDecomposition` with `d = 1`, `c₀ = 1/16`, `R = 3`, `η = 1/4`, `M = 10`). The pieces are
indexed by a scale `r < ⌊log₂ N⌋ + 1` and a side `s` (the left end for `s = true`): the piece
`(r, s)` has the points at distance `2^r, …, min(2^{r+4}, N)` from the end `s`, its targets are
the points at distance `2^{r+2}, …, jmax` (`jmax = min(2^{r+3} − 1, half_s)`), and its core is
the interval of distances `[2^{r+1}, jmax + 2^{r+1}]`, normalized by `2^{r+2}`. The points within
distance `3` of an end are exceptional points. This is the dyadic decomposition towards the
boundary of the paper's Lemma C.7 for `d = 1`, carried all the way to the boundary: the layers
nearest the ends are single points. -/
noncomputable def gridOneDecomposition :
    FlatDecomposition (Finset.univ.image (gridOneMap N)) (gridOneDomain N) 1 (1 / 16) 3 (1 / 4)
      10 where
  ι := Fin (Nat.log 2 N + 1) × Bool
  dim := fun _ => 1
  dim_mem := fun _ => ⟨le_rfl, le_rfl⟩
  ψ := fun i => gridOnePsi N i.1 i.2
  ψ_injective := fun i => gridOnePsi_injective N i.1 i.2
  dom := fun _ => gridOneDomain N
  dom_subset := fun _ => subset_rfl
  dom_convex := fun _ => convex_closedBall _ _
  G := fun i => gridOneG N i.1
  S := fun i => gridOneS N i.1 i.2
  core := fun i => gridOneCore N i.1 i.2
  V := gridOneV N
  c₀_pos := by norm_num
  R_nonneg := by norm_num
  η_pos := by norm_num
  V_subset := Finset.filter_subset _ _
  G_mem := fun i => gridOne_g_mem N i.1 i.2
  S_subset := fun i => gridOneS_subset N i.1 i.2
  cover := gridOne_cover N
  S_disjoint := gridOne_s_disjoint N
  V_disjoint := gridOne_v_disjoint N
  overlap := fun x hx => by convert gridOne_overlap N x hx
  core_convex := fun i => gridOne_core_convex N i.1 i.2
  core_compact := fun i => gridOne_core_compact N i.1 i.2
  core_subset_ball := fun i => gridOne_core_subset_ball N i.1 i.2
  core_subset_interior := fun i => gridOne_core_subset_interior N i.1 i.2
  depth := fun i => gridOne_depth N i.1 i.2
  mid := fun i => gridOne_mid N i.1 i.2
  target_depth := fun i => gridOne_target_depth N i.1 i.2

theorem card_gridOneV_le : (gridOneV N).card ≤ 8 := by
  have hsub : gridOneV N ⊆ ((Finset.range 4).image fun k : ℕ => (k : ℝ) • unitVecOne) ∪
      ((Finset.range 4).image fun k : ℕ => ((N - k : ℕ) : ℝ) • unitVecOne) := by
    intro z hz
    rw [gridOneV, Finset.mem_filter] at hz
    obtain ⟨hz, hV⟩ := hz
    obtain ⟨⟨p, hpN⟩, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [gridOneMap, smul_unitVecOne_apply_zero] at hV
    rw [Finset.mem_union]
    rcases hV with h | h
    · left
      have : p < 4 := by exact_mod_cast h
      exact Finset.mem_image.2 ⟨p, Finset.mem_range.2 this, rfl⟩
    · right
      have : N < p + 4 := by
        have : (N : ℝ) < p + 4 := by linarith
        exact_mod_cast this
      refine Finset.mem_image.2 ⟨N - p, Finset.mem_range.2 (by omega), ?_⟩
      simp only [gridOneMap]
      congr 2
      omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := Finset.range 4) (f := fun k : ℕ => (k : ℝ) • unitVecOne)
  have h2 := Finset.card_image_le (s := Finset.range 4)
    (f := fun k : ℕ => ((N - k : ℕ) : ℝ) • unitVecOne)
  rw [Finset.card_range] at h1 h2
  omega

theorem card_gridOneDecomposition_le : (gridOneDecomposition N).card ≤ 2 * Nat.log 2 N + 10 := by
  have h := card_gridOneV_le N
  simp only [FlatDecomposition.card]
  change Fintype.card (Fin (Nat.log 2 N + 1) × Bool) + (gridOneV N).card ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- The constant of the entropy bound (46) for the equispaced design `{0, …, N}`:
`(2 ⌊log₂ N⌋ + 10)(log(11 (N + 1) + 1) + flatEntropyConst 1 (1/16) 72 10)`, of order
`(log n)²`, `n = N + 1`. -/
noncomputable def gridOneEntropyConst : ℝ :=
  (2 * Nat.log 2 N + 10) * (Real.log (11 * ((N : ℝ) + 1) + 1) + flatEntropyConst 1 (1 / 16) 72 10)

theorem entropyConst_gridOneDecomposition_le :
    (gridOneDecomposition N).entropyConst ≤ gridOneEntropyConst N := by
  unfold FlatDecomposition.entropyConst gridOneEntropyConst
  have hP : (Finset.univ.image (gridOneMap N)).card = N + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      have := smul_unitVecOne_injective h
      exact Fin.ext (by exact_mod_cast this)
  rw [hP]
  have hD : (2 * (1 + 2 / (1 / 4)) * (3 + 1) : ℝ) = 72 := by norm_num
  rw [hD]
  have hcard : ((gridOneDecomposition N).card : ℝ) ≤ 2 * Nat.log 2 N + 10 := by
    exact_mod_cast card_gridOneDecomposition_le N
  have hnn : 0 ≤ Real.log ((((10 : ℕ) : ℝ) + 1) * ((N + 1 : ℕ) : ℝ) + 1) +
      flatEntropyConst 1 (1 / 16) 72 ((10 : ℕ) : ℝ) :=
    add_nonneg (Real.log_nonneg (by push_cast; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
      (flatEntropyConst_nonneg 1 _ _ _)
  have e : (((10 : ℕ) : ℝ) + 1) * ((N + 1 : ℕ) : ℝ) + 1 = 11 * ((N : ℝ) + 1) + 1 := by
    push_cast; ring
  rw [e] at hnn ⊢
  push_cast at hnn ⊢
  exact mul_le_mul_of_nonneg_right hcard hnn

/-- **The entropy bound (46) for the equispaced design on an interval, with no premise**
(Kur, Gao, Guntuboyina and Sen (2024), p. 2807, display (46), for `d = 1`, `Ω = [0, N]`, the
design `0, 1, …, N`, `n = N + 1`). For every `f₀`, every concave (e.g. affine) `a₀` on `Ω`
with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏` and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{1/2}` for
`0 < ε ≤ t + 𝔏`, with `A = gridOneEntropyConst N ≍ (log n)²` (the paper has
`C_1 (log n)^F` with `F = 1`; the extra logarithm is the count of level vectors in the
allocation, `not_forall_log_choose_le_const`). -/
theorem hasLocalEntropy_gridOne {f₀ a₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (ha₀ : ConcaveOn ℝ (gridOneDomain N) a₀) {𝔏 : ℝ} (h𝔏 : empNorm (gridOneMap N) f₀ a₀ ≤ 𝔏)
    {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass (gridOneDomain N)) (gridOneMap N) f₀ t (t + 𝔏)
      (gridOneEntropyConst N) (1 / 2) := by
  have hinj : Function.Injective (gridOneMap N) := by
    intro i j h
    have := smul_unitVecOne_injective h
    exact Fin.ext (by exact_mod_cast this)
  have h := ((gridOneDecomposition N).hasLocalEntropyBound_add hinj le_rfl ha₀ h𝔏 ht).mono_const
    (entropyConst_gridOneDecomposition_le N)
  simpa using h

/-- **Theorem 3.3 for `d = 1` on the equispaced design, with no entropy premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), first case, `d = 1`; the interval is a
polytope with `F = 1` slab). For the design `0, 1, …, N` of `Ω = [0, N]` (`n = N + 1`), every
`f₀` convex on `Ω`, every concave (e.g. affine) `a₀` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`, `σ > 0`, and
every least squares selection over `C(Ω)`: with `A = max(1, gridOneEntropyConst N) ≍ (log n)²`
and `c = c'_{1/2} σ √A/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c² + (8 c 𝔏^{1/4})^{8/5} + 16 π² σ²/n`.
The middle term is `≍ 𝔏^{2/5} (σ² (log n)²/n)^{4/5}`, the paper's
`𝔏^{2/5} (σ² (log n)^F/n)^{4/5}` with `F = 1` up to one logarithm. -/
theorem fixedDesignRisk_gridOne_le {f₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf₀ : f₀ ∈ convexClass (gridOneDomain N)) {a₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (ha₀ : ConcaveOn ℝ (gridOneDomain N) a₀) {𝔏 : ℝ} (h𝔏 : empNorm (gridOneMap N) f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin (N + 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (gridOneDomain N)) (gridOneMap N) Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk (gridOneMap N) σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo (1 / 2) * σ * √(max 1 (gridOneEntropyConst N)) /
          √((N + 1 : ℕ) : ℝ)) ^ 2 +
        (8 * (entropyRateConstOfLtTwo (1 / 2) * σ * √(max 1 (gridOneEntropyConst N)) /
          √((N + 1 : ℕ) : ℝ)) * 𝔏 ^ ((1 / 2 : ℝ) / 2)) ^ (4 / (2 + (1 / 2 : ℝ))) +
        16 * Real.pi ^ 2 * σ ^ 2 / ((N + 1 : ℕ) : ℝ)) :=
  fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass _) hf₀ hlse hσ
    (Nat.succ_pos N) (le_max_left _ _) (by norm_num) (by norm_num)
    ((empNorm_nonneg _ f₀ a₀).trans h𝔏)
    fun _t ht => (hasLocalEntropy_gridOne N ha₀ h𝔏 ht).mono_const (le_max_right _ _)

/-- **Non-vacuity of `hasLocalEntropy_gridOne`**: for the equispaced design `0, 1, …, 1000` of
`[0, 1000]` and `f₀ = 0`, the bound (46) holds with `𝔏 = 0` at every `t > 0`. -/
example (t : ℝ) (ht : 0 < t) :
    HasLocalEntropy (convexClass (gridOneDomain 1000)) (gridOneMap 1000) 0 t (t + 0)
      (gridOneEntropyConst 1000) (1 / 2) :=
  hasLocalEntropy_gridOne 1000 (a₀ := 0) (concaveOn_const 0 (convex_closedBall _ _))
    (by rw [empNorm_self]) ht

end GridOneFields3

end EmpiricalProcess.ConvexRegression
