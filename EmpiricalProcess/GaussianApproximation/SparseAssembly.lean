/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLTConvexTrunc

/-!
# Propositions 3.2 and 4.2 of [CCK17] over the whole class of sparsely convex sets

Continuation of `EmpiricalProcess.GaussianApproximation.SparseThin` (first cases of Step 2, the
existence part of Lemma D.1 from cited results) and
`EmpiricalProcess.GaussianApproximation.CLTConvexTrunc` (§3 under (E.2) for `q ≥ 2`). Sources:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.
* [Bar] A. Barvinok (2014), Thrifty approximations of convex bodies by polytopes, *Int. Math.
  Res. Not. IMRN* 2014(16), 4341–4356 ([CCK17]'s reference [4]); Corollary 1.5(2), checked
  against the preprint arXiv:1206.3993v2, p. 4.

Locators checked against a local copy of [CCK17]: Definition 3.1 and the remark `Q ≤ C^p_s`
after it, p. 2316; Example 3.1, p. 2317; the class `A^{sp}(s)`, (M.1''), Proposition 3.2,
(12)–(13), p. 2317; Remark 4.2, pp. 2319–2320; Proposition 4.2, (14)–(15), p. 2321; proof of
Proposition 3.2 (truncation `R = pn^{5/2}`, (34)), pp. 2335–2336; Lemma D.1, p. 2336; Step 1,
pp. 2336–2337; Step 2, pp. 2337–2338; proof of Lemma D.1, pp. 2338–2339; proof of
Proposition 4.2, pp. 2345–2347.

## Main results

1. **Definition 3.1** (`IsSparselyConvex s A`) and the merging of components with equal main
   components (`IsSparselyConvex.exists_merged`, at most `(s + 1)pˢ` components,
   `card_filter_card_le`).
2. **Lemma D.1 for one component** (`component_sandwich`): a convex component depending on the
   coordinates in `J`, bounded on them and containing a Euclidean ball of radius `ε`, has a
   polytope sandwich `{v w ≤ c} ⊆ K ⊆ {v w ≤ c + 3tρ}` with unit normals supported in `J` and
   `m ≤ (√((ρ/ε + 1)/t) log(1/t))^{card(J)²}` facets. The component need not be closed.
3. **The case selection** (`sparse_dichotomy`, and at [CCK17]'s scales `sparse_cases`): after
   truncation to a cube, either some component (cut to the cube) has no ball of radius `1/n`, or
   the truncated set has an `s`-sparse polytope sandwich of precision `1/n` with
   `m ≤ (pn)^{d(s)}` facets, `d(s) = sparseFacetExponent s`.
4. **Truncation under (M.2) alone** (`abs_sub_le_cube_of_thirdMoment`): error `2(2 + Bₙ)/n²` for the
   cube `{‖w‖ ≤ pn³}`; no (E.1) or (E.2) condition. This is the (E.2) counterpart of
   `HighDimFacetBootstrap.abs_sub_le_cube_of_expMoment`.
5. **Proposition 3.2 for every `A ∈ A^{sp}(s)`**: (12) `sparseConvex_sub_le_of_expMoment`; (13)
   `sparseConvex_sub_le_of_polyMoment_of_two_le` (`q ≥ 2`) and `sparseConvex_sub_le_of_polyMoment`
   (`q > 0`).
6. **Proposition 4.2, (14), for every `A ∈ A^{sp}(s)`**
   (`multiplierBootstrap_sparseConvex_of_expMoment`), on one measurable event of probability
   `≥ 1 − α`, with the conditional-law truncation, and its
   **Remark 4.2** almost-sure form (`multiplierBootstrap_sparseConvex_ae_of_expMoment`). This covers
   both cases of [CCK17]'s proof of Proposition 4.2.
7. **Non-vacuity**: `isSparselyConvex_box` (rectangles are `1`-sparsely convex),
   `isSparselyConvex_disc` (a disc cylinder is `2`-sparsely convex), and Rademacher-design
   instances `radGaussCopy_sparseConvex_of_expMoment`,
   `radGaussCopy_sparseConvex_of_polyMoment_of_two_le`,
   `radGaussCopy_sparseConvex_disc_of_expMoment` (`s = 2`, a disc cylinder),
   `radGaussCopy_multiplierBootstrap_sparseConvex_of_expMoment` in which every hypothesis except the
   two cited literature inputs is discharged.

## Literature inputs (explicit hypotheses)

* `BarvinokAt 1 ε₀`: the conclusion of [Bar], Corollary 1.5(2), for `γ = 1 > e/8` at a threshold
  `ε₀ > 0` (`exists_barvinokAt` derives it from `HighDimSparseThin.BarvinokApprox`). `ε₀` is a
  universal constant; the constants here depend on `b`, `s` and `ε₀` only, as [CCK17]'s depend
  on `b` and `s` (and `q`).
* `HighDimSparseThin.PolytopeFacetCount`: a full-dimensional polytope `conv V ⊆ ℝ^d` is the
  intersection of at most `card(V)^d` half-spaces with unit normals (the count (37) of [CCK17],
  p. 2338). It is stated as a hypothesis here; the `card(V)^d` bound is proved in
  `HighDimSparseFacets.polytopeFacetCount` (the sharper count `C(card V, d)` by facets is not
  formalized), and `EmpiricalProcess.GaussianApproximation.SparseFacets` restates the main results
  without it.
* `EmpiricalProcess.GaussianApproximation.SparseGrid` restates the main results with neither
  `BarvinokAt 1 ε₀` nor `PolytopeFacetCount` (a grid polytope approximation in place of [Bar]).

## Route and deviations

* **Componentwise sandwich instead of [CCK17]'s three cases.** [CCK17] apply Lemma D.1 to the
  whole set `A − w_A` when `A` contains a ball of radius `1/n` (Step 1), and otherwise treat a
  component without such a ball (Step 2, first case) or approximate every component and use the
  emptiness of `⋂_q A_q^{m,−1/n}` (Step 2, second case). Here every component of the truncated
  set is approximated around the centre of its own ball, which gives
  `⋂_q P_q ⊆ A' ⊆ ⋂_q P_q^{1/n}` whether or not `A'` contains a ball; Step 2's second case is
  not needed. The first case is `GaussianApproximation.SparseThin`'s slab argument.
* **Compact components.** [CCK17] (Step 1, p. 2336; Step 2, p. 2337; proof of Proposition 4.2,
  p. 2347) apply Barvinok's corollary, through Lemma D.1, to the components of a sparse
  representation, which may be unbounded (a half-space component of a bounded `A`), while
  Barvinok's corollary holds for convex bodies (compact). Here each component is cut to the box
  `{|wⱼ| ≤ R, j ∈ J_q}`, which leaves `A ∩ {‖w‖ ≤ R}` unchanged; Barvinok is applied to the
  closure of the base, and the polytope is shrunk by `(1 + t)⁻¹` to lie in the (possibly
  non-closed) component.
* **Cube** `{‖w‖ ≤ pn³}` in the sup norm (in place of `pn^{5/2}`), Barvinok precision
  `t = 1/(6spn⁴)`; when `t ≥ ε₀`, `1/n ≥ ε₀` and the bound is trivial with the term `ε₀⁻¹` of
  the constant.
* **Hypotheses** of the case results are kept: (M.1'') for unit vectors with at most `s ≥ 1`
  nonzero entries, the `k = 1` part of (M.2) for Proposition 3.2 and the `k = 2` part for
  Proposition 4.2, `Bₙ ≥ 1`, `log p ≥ 1` (so `p ≥ 3`, [CCK17]'s standing assumption); under
  (E.2) `E‖Xᵢ‖³ < ∞` is explicit and only independence within `(Xᵢ)` and within `(Yᵢ)` is used.
  `A` need not be Borel.
* **Proposition 4.2, conditional-law truncation** ([CCK17], p. 2346: the conditional Gaussian
  maximal inequality on the covariance event). Here it follows from Proposition 4.1 on the same
  event, applied to the cube as a polytope with `2p` one-sparse facets, together with Chebyshev's
  inequality for `Bη` (`gaussPi_norm_mulVec_gt_le`).
* **Constants** (`sparseCLTConstExp`, `sparseCLTConstPoly`, `sparseBootConstExp`) are the library's
  own; the (E.2) constant does not depend on `q`.

## Not formalized

* Proposition 4.2, (15) (case (E.2)) over all of `A^{sp}(s)` and its almost-sure form are not in
  this file; they are in `EmpiricalProcess.GaussianApproximation.SparseBootstrap`.
* A proof of `BarvinokApprox` (it enters as a hypothesis; Mathlib has no theory of polytope
  approximation). `PolytopeFacetCount` is a hypothesis here and is proved in
  `HighDimSparseFacets.polytopeFacetCount`. `GaussianApproximation.SparseGrid` restates the main
  results with neither `BarvinokAt 1 ε₀` nor `PolytopeFacetCount`.
* (E.2) with `0 < q < 2` and `Bₙ < 1` (outside [CCK17]'s assumption `Bₙ ≥ 1`).
-/

namespace EmpiricalProcess
namespace HighDimSparseAssembly

open Set Finset HighDimSparseThin HighDimCLTConvex HighDimFacetBootstrap
open scoped Pointwise Matrix

/-! ### Barvinok's approximation at a fixed threshold -/

section Barvinok

/-- The conclusion of `HighDimSparseThin.BarvinokApprox` for one `γ` and one threshold `ε₀`. -/
def BarvinokAt (γ ε₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (ι : Type) [Fintype ι] (C : Set (ι → ℝ)) (μ : ℝ), 1 ≤ μ → IsCompact C → Convex ℝ C →
      (0 : ι → ℝ) ∈ interior C → -C ⊆ μ • C →
      ∃ V : Finset (ι → ℝ),
        (V.card : ℝ) ≤ (γ * √((μ + 1) / ε) * Real.log (1 / ε)) ^ Fintype.card ι ∧
        convexHull ℝ (V : Set (ι → ℝ)) ⊆ C ∧ C ⊆ (1 + ε) • convexHull ℝ (V : Set (ι → ℝ))

lemma exists_barvinokAt (hBar : BarvinokApprox) {γ : ℝ} (hγ : Real.exp 1 / 8 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ BarvinokAt γ ε₀ :=
  hBar γ hγ

variable {p : ℕ}

/-- The restriction `z ↦ (zⱼ)_{j ∈ J}`. -/
def resJ (J : Finset (Fin p)) : (Fin p → ℝ) →ₗ[ℝ] (J → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val

/-- Extension by zero of `z' ∈ ℝ^J`. -/
def extJ (J : Finset (Fin p)) (z' : J → ℝ) : Fin p → ℝ :=
  fun j => if h : j ∈ J then z' ⟨j, h⟩ else 0

lemma resJ_apply (J : Finset (Fin p)) (z : Fin p → ℝ) (j : J) : resJ J z j = z j := rfl

lemma resJ_extJ (J : Finset (Fin p)) (z' : J → ℝ) : resJ J (extJ J z') = z' := by
  funext j; simp [resJ_apply, extJ, j.2]

lemma sum_extJ_sq (J : Finset (Fin p)) (z' : J → ℝ) :
    ∑ j, extJ J z' j ^ 2 = ∑ j : J, z' j ^ 2 := by
  rw [← sum_dite_mem_eq J (fun j => z' j ^ 2)]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [extJ, h]

/-- **[CCK17], Lemma D.1, existence of the component approximations, at a fixed threshold.**
The argument of `HighDimSparseThin.exists_component_approx` with Barvinok's threshold `ε₀`
given in advance (so that it does not depend on `p`). -/
theorem exists_component_approx_at {γ ε₀ : ℝ} (hB : BarvinokAt γ ε₀)
    (hFac : PolytopeFacetCount) {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε < ε₀)
    (J : Finset (Fin p)) (Aq : Set (Fin p → ℝ)) (μ : ℝ) (hμ : 1 ≤ μ) (hconv : Convex ℝ Aq)
    (hcyl : IsCylinder J Aq) (hcpt : IsCompact ((fun z (j : J) => z j) '' Aq))
    (h0 : (0 : J → ℝ) ∈ interior ((fun z (j : J) => z j) '' Aq))
    (hsym : -((fun z (j : J) => z j) '' Aq) ⊆ μ • ((fun z (j : J) => z j) '' Aq)) :
    ∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ),
      (m : ℝ) ≤ (γ * √((μ + 1) / ε) * Real.log (1 / ε)) ^ (J.card * J.card) ∧
      (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k j, j ∉ J → v k j = 0) ∧
      polySet v c ⊆ Aq ∧ Aq ⊆ (1 + ε) • polySet v c := by
  let res : (Fin p → ℝ) →ₗ[ℝ] (J → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hres : ∀ z j, res z j = z j := fun _ _ => rfl
  set C := (fun z (j : J) => z j) '' Aq with hC
  have hCres : C = res '' Aq := rfl
  have hCconv : Convex ℝ C := by rw [hCres]; exact hconv.linear_image res
  obtain ⟨V, hVcard, hVsub, hVsup⟩ := hB ε hε hεε₀ J C μ hμ hcpt hCconv h0 hsym
  have hε1' : (1 + ε) ≠ 0 := by positivity
  have hint : (interior (convexHull ℝ (V : Set (J → ℝ)))).Nonempty := by
    have h1 : interior C ⊆ (1 + ε) • interior (convexHull ℝ (V : Set (J → ℝ))) := by
      rw [← interior_smul₀ hε1']; exact interior_mono hVsup
    obtain ⟨y, hy, -⟩ := h1 h0
    exact ⟨y, hy⟩
  obtain ⟨m, v', c, hm, hv'1, hhull⟩ := hFac J V hint
  let v : Matrix (Fin m) (Fin p) ℝ := fun k j => if h : j ∈ J then v' k ⟨j, h⟩ else 0
  have hv : ∀ z k, (v *ᵥ z) k = (v' *ᵥ res z) k := fun z k => by
    simp only [Matrix.mulVec, dotProduct, hres]
    rw [← sum_dite_mem_eq J (fun j => v' k j * z j)]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [v, h]
  have hpoly : ∀ z, z ∈ polySet v c ↔ res z ∈ convexHull ℝ (V : Set (J → ℝ)) :=
    fun z => by
      rw [hhull]
      simp only [polySet, mem_ofPred_eq, hv]
  refine ⟨m, v, c, ?_, fun k => ?_, fun k j hj => by simp [v, hj], fun z hz => ?_,
    fun z hz => ?_⟩
  · have hcardJ : Fintype.card J = J.card := Fintype.card_coe J
    rw [hcardJ] at hm hVcard
    calc (m : ℝ) ≤ (V.card : ℝ) ^ J.card := by exact_mod_cast hm
      _ ≤ ((γ * √((μ + 1) / ε) * Real.log (1 / ε)) ^ J.card) ^ J.card :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hVcard _
      _ = _ := (pow_mul _ _ _).symm
  · rw [← hv'1 k, ← sum_dite_mem_eq J (fun j => v' k j ^ 2)]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [v, h]
  · obtain ⟨x, hx, hxz⟩ := hVsub ((hpoly z).1 hz)
    exact hcyl x hx z fun j hj => (congrFun hxz ⟨j, hj⟩).symm
  · obtain ⟨h, hh, hhz⟩ := hVsup (show res z ∈ C from ⟨z, hz, rfl⟩)
    refine ⟨(1 + ε)⁻¹ • z, (hpoly _).2 ?_, smul_inv_smul₀ hε1' z⟩
    have : res ((1 + ε)⁻¹ • z) = h := by
      rw [map_smul, ← hhz]; exact inv_smul_smul₀ hε1' h
    rw [this]; exact hh

end Barvinok

/-! ### One component -/

section Component

variable {p : ℕ}

/-- `v w` for a matrix whose rows vanish off `J` depends only on `(wⱼ)_{j ∈ J}`. -/
lemma mulVec_eq_extJ {m : ℕ} (v : Matrix (Fin m) (Fin p) ℝ) {J : Finset (Fin p)}
    (hv0 : ∀ k j, j ∉ J → v k j = 0) (w : Fin p → ℝ) (k : Fin m) :
    (v *ᵥ w) k = (v *ᵥ extJ J (resJ J w)) k := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ J
  · simp [extJ, h, resJ_apply]
  · simp [hv0 k j h]

/-- **[CCK17], Lemma D.1, for one component containing a ball.** Let `K ⊆ ℝᵖ` be convex,
depend only on the coordinates in `J`, satisfy `|zⱼ| ≤ R` for `z ∈ K`, `j ∈ J`, and contain the
closed Euclidean ball of radius `ε > 0` centered at `y`. Given Barvinok's approximation at the
threshold `ε₀` (with `γ = 1`) and the facet count, for `0 < t < min(ε₀, 1)` and `ρ ≥ ε` with
`4 card(J) R² ≤ ρ²` there is a polytope `{v w ≤ c}` with
`m ≤ (√((ρ/ε + 1)/t) log(1/t))^{card(J)²}` unit normals supported in `J` such that
`{v w ≤ c} ⊆ K ⊆ {v w ≤ c + 3tρ}`. `K` need not be closed.

The proof applies Barvinok's corollary to the closure of the base of `K − y` (compact, with
`−C ⊆ (ρ/ε) C`), shrinks the polytope by `(1 + t)⁻¹` to bring it inside `K − y`, and converts
the dilation `(1 + t)²` into the additive enlargement `3tρ` (the base lies in the Euclidean ball
of radius `ρ`), as at the end of [CCK17]'s proof of Lemma D.1, p. 2339. -/
theorem component_sandwich {ε₀ : ℝ} (hB : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount)
    {K : Set (Fin p → ℝ)} (hK : Convex ℝ K) {J : Finset (Fin p)} (hcyl : IsCylinder J K)
    {R : ℝ} (hbox : ∀ z ∈ K, ∀ j ∈ J, |z j| ≤ R) {ε ρ t : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ)
    (hρ : 4 * J.card * R ^ 2 ≤ ρ ^ 2) (ht : 0 < t) (htε₀ : t < ε₀) (ht1 : t < 1)
    {y : Fin p → ℝ} (hball : euclidBall y ε ⊆ K) :
    ∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ),
      (m : ℝ) ≤ (1 * √((ρ / ε + 1) / t) * Real.log (1 / t)) ^ (J.card * J.card) ∧
      (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k j, j ∉ J → v k j = 0) ∧
      polySet v c ⊆ K ∧ K ⊆ polySet v (fun k => c k + 3 * t * ρ) := by
  have hρ0 : 0 < ρ := hε.trans_le hερ
  set μ := ρ / ε with hμdef
  have hμ : 1 ≤ μ := by rw [hμdef, le_div_iff₀ hε]; linarith
  have hμ0 : μ ≠ 0 := by positivity
  set K' : Set (Fin p → ℝ) := (fun x => y + x) ⁻¹' K with hK'
  have hK'c : Convex ℝ K' := hK.translate_preimage_right y
  have hK'cyl : IsCylinder J K' := fun x hx z hz => by
    show y + z ∈ K
    exact hcyl (y + x) hx (y + z) fun j hj => by simp [hz j hj]
  have hyK : y ∈ K := hball (by simp only [euclidBall, mem_ofPred_eq, sub_self]; simp; positivity)
  set C : Set (J → ℝ) := resJ J '' K' with hCdef
  have hCconv : Convex ℝ C := hK'c.linear_image _
  have hballC : ∀ z' : J → ℝ, ∑ j, z' j ^ 2 ≤ ε ^ 2 → z' ∈ C := fun z' hz' =>
    ⟨extJ J z', hball (by
      simp only [euclidBall, mem_ofPred_eq, Pi.add_apply, add_sub_cancel_left]
      rw [sum_extJ_sq]; exact hz'), resJ_extJ J z'⟩
  have hboundC : ∀ z' ∈ C, ∑ j, z' j ^ 2 ≤ ρ ^ 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have hj : ∀ j : J, (resJ J z j) ^ 2 ≤ 4 * R ^ 2 := fun j => by
      rw [resJ_apply]
      have h1 := hbox (y + z) hz j j.2
      have h2 := hbox y hyK j j.2
      have h3 : |z j| ≤ 2 * R := by
        have e : z j = (y + z) j - y j := by simp
        rw [e]
        calc |(y + z) j - y j| ≤ |(y + z) j| + |y j| := abs_sub _ _
          _ ≤ 2 * R := by linarith
      nlinarith [abs_nonneg (z j), sq_abs (z j)]
    calc ∑ j, resJ J z j ^ 2 ≤ ∑ _j : J, 4 * R ^ 2 := Finset.sum_le_sum fun j _ => hj j
      _ = J.card * (4 * R ^ 2) := by simp
      _ ≤ ρ ^ 2 := by linarith [hρ]
  have h0C : (0 : J → ℝ) ∈ interior C := by
    set r := ε / (J.card + 1) with hr
    have hr0 : 0 < r := by positivity
    refine mem_interior.2 ⟨Metric.ball 0 r, fun z' hz' => hballC z' ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr0⟩
    rw [Metric.mem_ball, dist_zero_right] at hz'
    have hj : ∀ j : J, z' j ^ 2 ≤ r ^ 2 := fun j => by
      have := (norm_le_pi_norm z' j).trans hz'.le
      rw [Real.norm_eq_abs] at this
      nlinarith [abs_nonneg (z' j), sq_abs (z' j)]
    have hrc : r * (J.card + 1) = ε := by rw [hr]; field_simp
    calc ∑ j, z' j ^ 2 ≤ ∑ _j : J, r ^ 2 := Finset.sum_le_sum fun j _ => hj j
      _ = J.card * r ^ 2 := by simp
      _ ≤ (J.card + 1) ^ 2 * r ^ 2 := by
          have : (J.card : ℝ) ≤ (J.card + 1) ^ 2 := by nlinarith
          nlinarith [sq_nonneg r]
      _ = ε ^ 2 := by rw [← hrc]; ring
  set D := closure C with hDdef
  have hDbound : ∀ z' ∈ D, ∑ j, z' j ^ 2 ≤ ρ ^ 2 :=
    closure_minimal (show C ⊆ {z | ∑ j, z j ^ 2 ≤ ρ ^ 2} from hboundC)
      (isClosed_le (continuous_finsetSum Finset.univ fun j _ =>
      (continuous_apply j).pow 2) continuous_const)
  have hDcpt : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((Metric.isBounded_closedBall (x := (0 : J → ℝ)) (r := ρ)).subset fun z' hz' => ?_)
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hρ0.le).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (hb := hρ0.le) ((Finset.single_le_sum (f := fun j => z' j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans (hDbound z' hz'))
  have hDsym : -D ⊆ μ • D := by
    intro w hw
    have hw' : -w ∈ D := hw
    refine Set.mem_smul_set.2 ⟨μ⁻¹ • w, subset_closure (hballC _ ?_), smul_inv_smul₀ hμ0 w⟩
    have h1 := hDbound _ hw'
    have e : ∑ j, (μ⁻¹ • w) j ^ 2 = μ⁻¹ ^ 2 * ∑ j, (-w) j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp; ring
    have e2 : μ⁻¹ * ρ = ε := by rw [hμdef]; field_simp
    rw [e]
    calc μ⁻¹ ^ 2 * ∑ j, (-w) j ^ 2 ≤ μ⁻¹ ^ 2 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ε ^ 2 := by rw [← e2]; ring
  have h0D : (0 : J → ℝ) ∈ interior D := interior_mono subset_closure h0C
  set Kb : Set (Fin p → ℝ) := resJ J ⁻¹' D with hKb
  have hKbc : Convex ℝ Kb := hCconv.closure.linear_preimage _
  have hKbcyl : IsCylinder J Kb := fun x hx z hz => by
    have : resJ J z = resJ J x := funext fun j => by rw [resJ_apply, resJ_apply, hz j j.2]
    show resJ J z ∈ D
    rw [this]; exact hx
  have hbase : (fun z (j : J) => z j) '' Kb = D := by
    ext z'
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hz'
      exact ⟨extJ J z', show resJ J (extJ J z') ∈ D by rw [resJ_extJ]; exact hz',
        resJ_extJ J z'⟩
  obtain ⟨m, v, c, hm, hv1, hv0, hPsub, hPsup⟩ := exists_component_approx_at hB hFac
    ht htε₀ J Kb μ hμ hKbc hKbcyl (by rw [hbase]; exact hDcpt) (by rw [hbase]; exact h0D)
    (by rw [hbase]; exact hDsym)
  have ht0 : (1 + t) ≠ 0 := by positivity
  set c' : Fin m → ℝ := fun k => (1 + t)⁻¹ * c k with hc'
  have hhom : D ⊆ (1 + t) • interior C := by
    have h := hCconv.closure_subset_image_homothety_interior_of_one_lt h0C (1 + t)
      (by linarith)
    intro z hz
    obtain ⟨w, hw, hwz⟩ := h hz
    refine ⟨w, hw, ?_⟩
    rw [← hwz, AffineMap.homothety_apply]
    simp
  have hin : polySet v c' ⊆ K' := by
    intro z hz
    have h1 : (1 + t) • z ∈ polySet v c := fun k => by
      have := hz k
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have h2 : (1 + t) * ((1 + t)⁻¹ * c k) = c k := by field_simp
      calc (1 + t) * (v *ᵥ z) k ≤ (1 + t) * ((1 + t)⁻¹ * c k) :=
            mul_le_mul_of_nonneg_left this (by linarith)
        _ = c k := h2
    have h2 : resJ J ((1 + t) • z) ∈ D := hPsub h1
    obtain ⟨w, hw, hwz⟩ := hhom h2
    have hwz' : w = resJ J z := by
      rw [map_smul] at hwz
      exact smul_right_injective _ ht0 hwz
    obtain ⟨x, hx, hxz⟩ := interior_subset hw
    exact hK'cyl x hx z fun j hj => by
      have := congrFun (hxz.trans hwz') ⟨j, hj⟩
      simpa [resJ_apply] using this.symm
  have hout : K' ⊆ polySet v (fun k => c' k + 3 * t * ρ) := by
    intro z hz
    have hzb : z ∈ Kb := subset_closure (⟨z, hz, rfl⟩ : resJ J z ∈ C)
    obtain ⟨u, hu, rfl⟩ := hPsup hzb
    set u'' := (1 + t)⁻¹ • u with hu''
    have hu''P : u'' ∈ polySet v c' := by
      rw [hu'', hc', ← smul_polySet v c (inv_pos.2 (by linarith : (0 : ℝ) < 1 + t))]
      exact Set.smul_mem_smul_set hu
    have hu''K : u'' ∈ K' := hin hu''P
    intro k
    have hle : (v *ᵥ u'') k ≤ ρ := by
      rw [mulVec_eq_extJ v hv0]
      exact mulVec_le_of_sq_le v k (hv1 k) hρ0.le
        (by rw [sum_extJ_sq]; exact hboundC _ ⟨u'', hu''K, rfl⟩)
    have hvu : (v *ᵥ u) k = (1 + t) * (v *ᵥ u'') k := by
      rw [hu'', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; field_simp
    show (v *ᵥ ((1 + t) • u)) k ≤ c' k + 3 * t * ρ
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hvu, ← mul_assoc]
    have h1 := hu''P k
    have e : (1 + t) * (1 + t) * (v *ᵥ u'') k
        = (v *ᵥ u'') k + (2 * t + t ^ 2) * (v *ᵥ u'') k := by ring
    rw [e]
    have : (2 * t + t ^ 2) * (v *ᵥ u'') k ≤ (2 * t + t ^ 2) * ρ :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h3 : (2 * t + t ^ 2) * ρ ≤ 3 * t * ρ := by
      have : t ^ 2 ≤ t := by nlinarith
      nlinarith
    linarith
  refine ⟨m, v, fun k => c' k + (v *ᵥ y) k, hm, hv1, hv0, fun w hw => ?_, fun w hw k => ?_⟩
  · have h : w - y ∈ polySet v c' := fun k => by
      rw [Matrix.mulVec_sub, Pi.sub_apply]; linarith [hw k]
    have h2 : y + (w - y) ∈ K := hin h
    simpa using h2
  · have h : w - y ∈ K' := by show y + (w - y) ∈ K; simpa using hw
    have := hout h k
    rw [Matrix.mulVec_sub, Pi.sub_apply] at this
    linarith

end Component

/-! ### Sparsely convex sets and the case selection -/

section Dichotomy

variable {p : ℕ}

/-- **[CCK17], Definition 3.1, p. 2316 (sparsely convex sets).** `A ⊆ ℝᵖ` is `s`-sparsely
convex if `A = ⋂_{q ≤ Q} A_q` for some `Q > 0` and convex sets `A_q` whose indicator functions
depend on at most `s` coordinates (`IsCylinder J_q A_q` with `card J_q ≤ s`, the main components
of `A_q`). -/
def IsSparselyConvex (s : ℕ) (A : Set (Fin p → ℝ)) : Prop :=
  ∃ (Q : ℕ) (K : Fin Q → Set (Fin p → ℝ)) (J : Fin Q → Finset (Fin p)), 0 < Q ∧
    (∀ q, Convex ℝ (K q) ∧ IsCylinder (J q) (K q) ∧ (J q).card ≤ s) ∧ A = ⋂ q, K q

/-- At most `(s + 1) pˢ` subsets of `{1, …, p}` have at most `s` elements (`p ≥ 1`). -/
lemma card_filter_card_le (hp : 1 ≤ p) (s : ℕ) :
    ((Finset.univ : Finset (Finset (Fin p))).filter (fun S => S.card ≤ s)).card
      ≤ (s + 1) * p ^ s := by
  classical
  have hsub : (Finset.univ : Finset (Finset (Fin p))).filter (fun S => S.card ≤ s) ⊆
      (Finset.range (s + 1)).biUnion (fun k => Finset.powersetCard k Finset.univ) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨S.card, by omega, Finset.subset_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ k ∈ Finset.range (s + 1), (Finset.powersetCard k (Finset.univ : Finset (Fin p))).card
      ≤ ∑ _k ∈ Finset.range (s + 1), p ^ s := Finset.sum_le_sum fun k hk => by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow p k).trans
          (Nat.pow_le_pow_right hp (by simpa [Nat.lt_succ_iff] using hk))
    _ = (s + 1) * p ^ s := by simp

/-- **Merging components with the same main components** ([CCK17], p. 2316, after
Definition 3.1): an `s`-sparsely convex set has a sparse representation indexed by a family `T`
of distinct sets of main components, so `card T ≤ (s + 1) pˢ` (`card_filter_card_le`). -/
theorem IsSparselyConvex.exists_merged {s : ℕ} {A : Set (Fin p → ℝ)}
    (hA : IsSparselyConvex s A) :
    ∃ (T : Finset (Finset (Fin p))) (K : Finset (Fin p) → Set (Fin p → ℝ)),
      (∀ S ∈ T, S.card ≤ s) ∧ (∀ S, Convex ℝ (K S) ∧ IsCylinder S (K S)) ∧
      A = ⋂ S : T, K S := by
  classical
  obtain ⟨Q, K, J, -, hK, rfl⟩ := hA
  refine ⟨Finset.univ.image J, fun S => ⋂ q, ⋂ (_ : J q = S), K q, ?_, fun S => ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hS
    exact (hK q).2.2
  · exact convex_iInter fun q => convex_iInter fun _ => (hK q).1
  · intro x hx z hz
    simp only [mem_iInter] at hx ⊢
    intro q hq
    subst hq
    exact (hK q).2.1 x (hx q rfl) z hz
  · ext w
    simp only [mem_iInter]
    constructor
    · intro h S q _
      exact h q
    · intro h q
      exact h ⟨J q, Finset.mem_image_of_mem J (Finset.mem_univ q)⟩ q rfl

lemma convex_box (J : Finset (Fin p)) (R : ℝ) :
    Convex ℝ {z : Fin p → ℝ | ∀ j ∈ J, |z j| ≤ R} := by
  intro x hx y hy a b ha hb hab j hj
  have h1 := hx j hj
  have h2 := hy j hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := by gcongr
    _ = R := by rw [← add_mul, hab, one_mul]

/-- The sign `+1` / `−1` of the two cube facets in direction `j`. -/
def cubeSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

lemma cubeSign_sq (b : Fin 2) : cubeSign b ^ 2 = 1 := by
  unfold cubeSign; split_ifs <;> norm_num

lemma cubeSign_mul_le_abs (b : Fin 2) (x : ℝ) : cubeSign b * x ≤ |x| := by
  unfold cubeSign; split_ifs
  · rw [one_mul]; exact le_abs_self x
  · rw [neg_one_mul]; exact neg_le_abs x

/-- **The case selection of [CCK17]'s proof of Proposition 3.2 (pp. 2336–2338), deterministic
part.** Let `A = ⋂ᵢ Kᵢ` with `Kᵢ` convex, depending only on the coordinates in `Jᵢ`,
`card Jᵢ ≤ s` (`s ≥ 1`), and let `A' = A ∩ {‖w‖ ≤ R}` (sup norm). Given Barvinok's approximation
at the threshold `ε₀` (`γ = 1`) and the facet count, for `0 < t < min(ε₀, 1)`, `ε ≤ ρ` and
`4sR² ≤ ρ²`, one of the following holds:

1. (*a thin component*) `A' ⊆ K'` for a convex `K'` depending only on the coordinates in a
   nonempty `J'`, `card J' ≤ s`, that contains no closed Euclidean ball of radius `ε`;
2. (*a sparse polytope sandwich*) `{v w ≤ c} ⊆ A' ⊆ {v w ≤ c + 3tρ}` for a polytope with
   `1 ≤ m ≤ card(ι) max(1, √((ρ/ε + 1)/t) log(1/t))^{s²} + 2p` unit facet normals with at most
   `s` nonzero entries.

In case 2 every component `Kᵢ ∩ {|wⱼ| ≤ R, j ∈ Jᵢ}` contains a ball of radius `ε` and is
approximated separately (`component_sandwich`); the facets of the cube are added. This replaces
[CCK17]'s three cases (Step 1: `A` contains a ball; Step 2: some component does not, or every
component does but `A` does not): the componentwise sandwich `⋂ᵢ Pᵢ ⊆ A' ⊆ ⋂ᵢ Pᵢ^{3tρ}` does not
need a ball in `A`. -/
theorem sparse_dichotomy {ε₀ : ℝ} (hB : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount)
    (hp : 0 < p) {s : ℕ} (hs : 1 ≤ s) {ι : Type*} [Fintype ι] (K : ι → Set (Fin p → ℝ))
    (J : ι → Finset (Fin p)) (hK : ∀ i, Convex ℝ (K i)) (hcyl : ∀ i, IsCylinder (J i) (K i))
    (hJs : ∀ i, (J i).card ≤ s) {R ε ρ t : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (hρ : 4 * s * R ^ 2 ≤ ρ ^ 2) (ht : 0 < t) (htε₀ : t < ε₀) (ht1 : t < 1) :
    (∃ K' : Set (Fin p → ℝ), Convex ℝ K' ∧ ∃ J' : Finset (Fin p), J'.Nonempty ∧
      J'.card ≤ s ∧ IsCylinder J' K' ∧ (∀ y, ¬ euclidBall y ε ⊆ K') ∧
      (⋂ i, K i) ∩ {w | ‖w‖ ≤ R} ⊆ K') ∨
    (∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ), 0 < m ∧
      (m : ℝ) ≤ Fintype.card ι * max 1 (√((ρ / ε + 1) / t) * Real.log (1 / t)) ^ (s * s)
        + 2 * p ∧
      (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k, (rowSupp v k).card ≤ s) ∧
      polySet v c ⊆ (⋂ i, K i) ∩ {w | ‖w‖ ≤ R} ∧
      (⋂ i, K i) ∩ {w | ‖w‖ ≤ R} ⊆ polySet v (fun k => c k + 3 * t * ρ)) := by
  classical
  set box : ι → Set (Fin p → ℝ) := fun i => {z | ∀ j ∈ J i, |z j| ≤ R} with hbox
  set K'' : ι → Set (Fin p → ℝ) := fun i => K i ∩ box i with hK''
  have hK''c : ∀ i, Convex ℝ (K'' i) := fun i => (hK i).inter (convex_box _ _)
  have hK''cyl : ∀ i, IsCylinder (J i) (K'' i) := fun i x hx z hz =>
    ⟨hcyl i x hx.1 z hz, fun j hj => by rw [hz j hj]; exact hx.2 j hj⟩
  have hcoord : ∀ w : Fin p → ℝ, ‖w‖ ≤ R → ∀ j, |w j| ≤ R := fun w hw j =>
    (Real.norm_eq_abs (w j) ▸ norm_le_pi_norm w j).trans hw
  have hA'K'' : ∀ i, (⋂ i, K i) ∩ {w | ‖w‖ ≤ R} ⊆ K'' i := fun i w hw =>
    ⟨mem_iInter.1 hw.1 i, fun j _ => hcoord w hw.2 j⟩
  by_cases hall : ∀ i, ∃ y, euclidBall y ε ⊆ K'' i
  · right
    choose y hy using hall
    have hρ' : ∀ i, 4 * ((J i).card : ℝ) * R ^ 2 ≤ ρ ^ 2 := fun i => by
      have : ((J i).card : ℝ) ≤ s := by exact_mod_cast hJs i
      nlinarith [sq_nonneg R]
    choose m v c hm hv1 hv0 hsub hsup using fun i =>
      component_sandwich hB hFac (hK''c i) (hK''cyl i) (fun z hz j hj => hz.2 j hj) hε hερ
        (hρ' i) ht htε₀ ht1 (hy i)
    let T := (Σ i, Fin (m i)) ⊕ (Fin p × Fin 2)
    let V : T → Fin p → ℝ := fun τ => match τ with
      | Sum.inl ⟨i, k⟩ => v i k
      | Sum.inr (j, b) => fun j' => if j' = j then cubeSign b else 0
    let Cv : T → ℝ := fun τ => match τ with
      | Sum.inl ⟨i, k⟩ => c i k
      | Sum.inr _ => R
    let e := Fintype.equivFin T
    let vf : Matrix (Fin (Fintype.card T)) (Fin p) ℝ := Matrix.of fun r j => V (e.symm r) j
    have hcube : ∀ (j : Fin p) (b : Fin 2) (w : Fin p → ℝ),
        V (Sum.inr (j, b)) ⬝ᵥ w = cubeSign b * w j := fun j b w => by
      simp [V, dotProduct]
    have hvf : ∀ (w : Fin p → ℝ) r, (vf *ᵥ w) r = V (e.symm r) ⬝ᵥ w := fun _ _ => rfl
    have hmem : ∀ (δ : ℝ) (w : Fin p → ℝ),
        w ∈ polySet vf (fun r => Cv (e.symm r) + δ) ↔ ∀ τ, V τ ⬝ᵥ w ≤ Cv τ + δ := by
      intro δ w
      constructor
      · intro h τ
        have := h (e τ)
        simp only [hvf, Equiv.symm_apply_apply] at this
        exact this
      · intro h r
        exact h (e.symm r)
    refine ⟨Fintype.card T, vf, fun r => Cv (e.symm r), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 0 < Fintype.card (Fin p × Fin 2) := by simp; omega
      simp only [T, Fintype.card_sum]; omega
    · have hbase0 : 0 ≤ √((ρ / ε + 1) / t) * Real.log (1 / t) := by
        have : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
        positivity
      have hmi : ∀ i, (m i : ℝ) ≤ max 1 (√((ρ / ε + 1) / t) * Real.log (1 / t)) ^ (s * s) :=
        fun i => by
          refine (hm i).trans ?_
          rw [one_mul]
          exact (pow_le_pow_left₀ hbase0 (le_max_right _ _) _).trans
            (pow_le_pow_right₀ (le_max_left _ _) (Nat.mul_le_mul (hJs i) (hJs i)))
      simp only [T, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod]
      push_cast
      have : ∑ i, (m i : ℝ) ≤ ∑ _i : ι, max 1 (√((ρ / ε + 1) / t) * Real.log (1 / t))
          ^ (s * s) := Finset.sum_le_sum fun i _ => hmi i
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith
    · intro r
      show ∑ j, V (e.symm r) j ^ 2 = 1
      rcases e.symm r with ⟨i, k⟩ | ⟨j, b⟩
      · exact hv1 i k
      · simp [V, cubeSign_sq]
    · intro r
      show (Finset.univ.filter fun j => V (e.symm r) j ≠ 0).card ≤ s
      rcases e.symm r with ⟨i, k⟩ | ⟨j, b⟩
      · refine (Finset.card_le_card fun j hj => ?_).trans (hJs i)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_contra h
        exact hj (hv0 i k j h)
      · refine (Finset.card_le_card (t := {j}) fun j' hj' => ?_).trans (by simpa using hs)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hj'
        simp only [Finset.mem_singleton]
        by_contra h
        exact hj' (by simp [h])
    · intro w hw
      have hw' := (hmem 0 w).1 (by simpa using hw)
      refine ⟨mem_iInter.2 fun i => (hsub i (fun k => ?_)).1, ?_⟩
      · have := hw' (Sum.inl ⟨i, k⟩)
        rw [add_zero] at this
        exact this
      · refine (pi_norm_le_iff_of_nonneg hR).2 fun j => ?_
        have h0 := hw' (Sum.inr (j, 0))
        have h1 := hw' (Sum.inr (j, 1))
        rw [hcube] at h0 h1
        simp only [cubeSign, Cv, add_zero] at h0 h1
        norm_num at h0 h1
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    · intro w hw
      refine (hmem (3 * t * ρ) w).2 fun τ => ?_
      have hδ : 0 ≤ 3 * t * ρ := by have := hε.trans_le hερ; positivity
      rcases τ with ⟨i, k⟩ | ⟨j, b⟩
      · exact hsup i (hA'K'' i hw) k
      · rw [hcube]
        have := (cubeSign_mul_le_abs b (w j)).trans (hcoord w hw.2 j)
        simp only [Cv]
        linarith
  · left
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    by_cases hJ : (J i).Nonempty
    · exact ⟨K'' i, hK''c i, J i, hJ, hJs i, hK''cyl i, hi, hA'K'' i⟩
    · have hJ0 : J i = ∅ := Finset.not_nonempty_iff_eq_empty.1 hJ
      have hA'e : (⋂ i, K i) ∩ {w | ‖w‖ ≤ R} ⊆ ∅ := by
        intro w hw
        exact hi 0 fun z _ => hK''cyl i w (hA'K'' i hw) z (fun j hj => by simp [hJ0] at hj)
      refine ⟨∅, convex_empty, {⟨0, hp⟩}, Finset.singleton_nonempty _, by simpa using hs,
        fun x hx => hx.elim, fun y hy => ?_, hA'e⟩
      exact hy (show y ∈ euclidBall y ε by simp [euclidBall]; positivity)

end Dichotomy

/-! ### Truncation to a cube under (M.2) alone -/

section Truncation

open MeasureTheory ProbabilityTheory Real HighDimCLTRate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {X Y : Fin n → Ω → Fin p → ℝ}

lemma abs_le_one_add_abs_pow_three (x : ℝ) : |x| ≤ 1 + |x| ^ 3 := by
  rcases le_total |x| 1 with h | h
  · nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have := le_self_pow₀ h (by norm_num : (3 : ℕ) ≠ 0)
    linarith

lemma mul_self_le_one_add_abs_pow_three (x : ℝ) : x * x ≤ 1 + |x| ^ 3 := by
  have e : x * x = |x| ^ 2 := by rw [sq_abs, sq]
  rw [e]
  rcases le_total |x| 1 with h | h
  · nlinarith [pow_nonneg (abs_nonneg x) 3, abs_nonneg x]
  · have := pow_le_pow_right₀ h (by norm_num : 2 ≤ 3)
    linarith

lemma abs_le_one_add_mul_self (x : ℝ) : |x| ≤ 1 + x * x := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]

/-- **Truncation to the cube `‖w‖ ≤ pn³` under (M.2) alone ([CCK17], proof of Proposition 3.2,
p. 2335, for both (E.1) and (E.2)).** Let `E‖Xᵢ‖³ < ∞`, `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ Bₙ` (the `k = 1` part
of (M.2)) and let `Yᵢ` be Gaussian with `E Yᵢⱼ² = E Xᵢⱼ²`. Then for every set `A`,
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ |P(S^X ∈ A ∩ K) − P(S^Y ∈ A ∩ K)| + 2(2 + Bₙ)/n²`,
`K = {‖w‖ ≤ pn³}`. Markov's inequality for `‖Sₙ‖` with `E|Xᵢⱼ| ≤ 1 + E|Xᵢⱼ|³` and
`E|Yᵢⱼ| ≤ 1 + E Xᵢⱼ² ≤ 2 + E|Xᵢⱼ|³`; no exponential or `q`-th moment is used, so this is the
(E.2) version of `HighDimFacetBootstrap.abs_sub_le_cube_of_expMoment` (with the cube `pn³` in place
of `pn^{5/2}`). -/
theorem abs_sub_le_cube_of_thirdMoment (hn : 0 < n) (hp : 0 < p) (hX : ∀ i, Measurable (X i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hYY : ∀ i j, ∫ ω, Y i ω j * Y i ω j ∂P = ∫ ω, X i ω j * X i ω j ∂P)
    {B : ℝ} (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B) (A : Set (Fin p → ℝ)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ |P.real {ω | normSum X ω ∈ A ∩ {w | ‖w‖ ≤ p * n ^ 3}}
          - P.real {ω | normSum Y ω ∈ A ∩ {w | ‖w‖ ≤ p * n ^ 3}}|
        + 2 * (2 + B) / n ^ 2 := by
  set R : ℝ := p * n ^ 3 with hRdef
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hR : 0 < R := by positivity
  have hmX : ∀ i j, Measurable fun ω => X i ω j := fun i j => (measurable_pi_apply j).comp (hX i)
  have hX3j : ∀ i j, Integrable (fun ω => |X i ω j| ^ 3) P := fun i j =>
    (hX3 i).mono' ((continuous_abs.measurable.comp (hmX i j)).pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((Real.norm_eq_abs (X i ω j)) ▸ norm_le_pi_norm (X i ω) j) 3)
  have hdom : ∀ i j, Integrable (fun ω => 1 + |X i ω j| ^ 3) P := fun i j =>
    (integrable_const 1).add (hX3j i j)
  have hX1i : ∀ i j, Integrable (fun ω => X i ω j) P := fun i j =>
    (hdom i j).mono' (hmX i j).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_le_one_add_abs_pow_three _)
  have hXabs : ∀ i j, ∫ ω, |X i ω j| ∂P ≤ 1 + ∫ ω, |X i ω j| ^ 3 ∂P := fun i j => by
    have h := integral_mono (hX1i i j).abs (hdom i j)
      fun ω => abs_le_one_add_abs_pow_three (X i ω j)
    rwa [integral_add (integrable_const _) (hX3j i j), integral_const, probReal_univ,
      one_smul] at h
  have hXsq : ∀ i j, ∫ ω, X i ω j * X i ω j ∂P ≤ 1 + ∫ ω, |X i ω j| ^ 3 ∂P := fun i j => by
    have hi : Integrable (fun ω => X i ω j * X i ω j) P :=
      (hdom i j).mono' ((hmX i j).mul (hmX i j)).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)]
        exact mul_self_le_one_add_abs_pow_three _)
    have h := integral_mono hi (hdom i j) fun ω => mul_self_le_one_add_abs_pow_three (X i ω j)
    rwa [integral_add (integrable_const _) (hX3j i j), integral_const, probReal_univ,
      one_smul] at h
  have hY2 : ∀ i j, MemLp (fun ω => Y i ω j) 2 P := fun i j =>
    ((hG i).map_fun (ContinuousLinearMap.proj j)).memLp_two
  have hYi : ∀ i j, Integrable (fun ω => Y i ω j) P := fun i j => (hY2 i j).integrable one_le_two
  have hYabs : ∀ i j, ∫ ω, |Y i ω j| ∂P ≤ 2 + ∫ ω, |X i ω j| ^ 3 ∂P := fun i j => by
    have hsqi : Integrable (fun ω => Y i ω j * Y i ω j) P := (hY2 i j).integrable_mul (hY2 i j)
    have hint : Integrable (fun ω => 1 + Y i ω j * Y i ω j) P := (integrable_const 1).add hsqi
    have h := integral_mono (hYi i j).abs hint
      fun ω => abs_le_one_add_mul_self (Y i ω j)
    rw [integral_add (integrable_const _) hsqi, integral_const, probReal_univ, one_smul,
      hYY i j] at h
    linarith [hXsq i j]
  have hsum3 : ∀ j, ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ n * B := fun j => by
    have := hM2 j
    rwa [inv_mul_le_iff₀ hn0] at this
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hbound : ∀ Z : Fin n → Ω → Fin p → ℝ, (∀ i j, Integrable (fun ω => Z i ω j) P) →
      (∀ i j, ∫ ω, |Z i ω j| ∂P ≤ 2 + ∫ ω, |X i ω j| ^ 3 ∂P) →
      P.real {ω | normSum Z ω ∉ {w : Fin p → ℝ | ‖w‖ ≤ R}} ≤ (2 + B) / n ^ 2 := by
    intro Z hZi hZabs
    have hM := measureReal_norm_normSum_gt_le hZi hR
    have hset : {ω | normSum Z ω ∉ {w : Fin p → ℝ | ‖w‖ ≤ R}} = {ω | R < ‖normSum Z ω‖} := by
      ext ω; simp
    rw [hset]
    refine hM.trans ?_
    have hsum : ∑ i, ∑ j, ∫ ω, |Z i ω j| ∂P ≤ p * (n * (2 + B)) := by
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, ∫ ω, |Z i ω j| ∂P ≤ ∑ _j : Fin p, n * (2 + B) :=
            Finset.sum_le_sum fun j _ => by
              calc ∑ i, ∫ ω, |Z i ω j| ∂P ≤ ∑ i, (2 + ∫ ω, |X i ω j| ^ 3 ∂P) :=
                    Finset.sum_le_sum fun i _ => hZabs i j
                _ = 2 * n + ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, nsmul_eq_mul]; ring
                _ ≤ n * (2 + B) := by linarith [hsum3 j]
        _ = p * (n * (2 + B)) := by simp
    have hs0 : 0 ≤ ∑ i, ∑ j, ∫ ω, |Z i ω j| ∂P :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        integral_nonneg fun _ => abs_nonneg _
    calc (√(n : ℝ))⁻¹ * (∑ i, ∑ j, ∫ ω, |Z i ω j| ∂P) / R
        ≤ 1 * (p * (n * (2 + B))) / R := by
          refine div_le_div_of_nonneg_right ?_ hR.le
          exact mul_le_mul (inv_le_one_of_one_le₀ hsn) hsum hs0 zero_le_one
      _ = (2 + B) / n ^ 2 := by rw [hRdef]; field_simp
  have hXo := hbound X hX1i (fun i j => (hXabs i j).trans (by linarith))
  have hYo := hbound Y hYi hYabs
  have h := abs_measureReal_sub_le_inter (P := P) (Q := P) (S := normSum X) (T := normSum Y) A
    {w : Fin p → ℝ | ‖w‖ ≤ R}
  refine h.trans ?_
  rw [add_assoc]
  gcongr
  have e : 2 * (2 + B) / (n : ℝ) ^ 2 = (2 + B) / n ^ 2 + (2 + B) / n ^ 2 := by ring
  rw [e]
  exact add_le_add hXo hYo

end Truncation

/-! ### Arithmetic of the facet count and of the rate -/

section Arith

/-- The exponent `d(s) = 2s + (2s + 14)s² + 1` of the facet bound `m ≤ (pn)^{d(s)}` (the
library's own). -/
def sparseFacetExponent (s : ℕ) : ℕ := 2 * s + (2 * s + 14) * (s * s) + 1

lemma succ_le_three_pow (s : ℕ) : s + 1 ≤ 3 ^ s := by
  induction s with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

lemma three_le_of_one_le_log {p : ℕ} (hp : 1 ≤ Real.log p) : 3 ≤ p := by
  by_contra h
  push Not at h
  have hp2 : (p : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 h
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0; simp at hp; linarith
  have := Real.log_le_log (by exact_mod_cast h0) hp2
  linarith [Real.log_two_lt_d9]

/-- `√((ρn + 1)·3ρn) · log(3ρn) ≤ (3ρn)²` for `ρn ≥ 1`, written with `ε = 1/n` and
`t = 1/(3ρn)`. -/
lemma barvinok_base_le {ρ n : ℝ} (hn : 0 < n) (hρn : 1 ≤ ρ * n) :
    √((ρ / (1 / n) + 1) / (1 / (3 * ρ * n))) * Real.log (1 / (1 / (3 * ρ * n)))
      ≤ (3 * ρ * n) ^ 2 := by
  have hρ : 0 < ρ := by
    by_contra h; push Not at h; nlinarith
  have e1 : ρ / (1 / n) = ρ * n := by field_simp
  have e2 : 1 / (1 / (3 * ρ * n)) = 3 * ρ * n := by field_simp
  rw [e1, div_eq_mul_one_div _ (1 / (3 * ρ * n)), e2]
  have h3 : 0 ≤ 3 * ρ * n := by positivity
  have hs : √((ρ * n + 1) * (3 * ρ * n)) ≤ 3 * ρ * n := by
    rw [Real.sqrt_le_left h3]
    nlinarith
  have hl : Real.log (3 * ρ * n) ≤ 3 * ρ * n := Real.log_le_self h3
  have hl0 : 0 ≤ Real.log (3 * ρ * n) := Real.log_nonneg (by nlinarith)
  calc √((ρ * n + 1) * (3 * ρ * n)) * Real.log (3 * ρ * n)
      ≤ (3 * ρ * n) * (3 * ρ * n) := mul_le_mul hs hl hl0 h3
    _ = (3 * ρ * n) ^ 2 := by ring

/-- **The facet count.** For `p ≥ 3`, `n ≥ 1`, `s ≥ 1`, `N ≤ (s + 1)pˢ` components and a base
`≤ 36 s² p² n⁸`, `N max(1, base)^{s²} + 2p ≤ (pn)^{d(s)}`. -/
lemma facet_count_le {p n s N : ℕ} (hp : 3 ≤ p) (hn : 0 < n) (hs : 1 ≤ s)
    (hN : N ≤ (s + 1) * p ^ s) {base m : ℝ}
    (hbase : base ≤ 36 * (s : ℝ) ^ 2 * (p : ℝ) ^ 2 * (n : ℝ) ^ 8)
    (hm : m ≤ N * max 1 base ^ (s * s) + 2 * p) :
    m ≤ ((p : ℝ) * n) ^ (sparseFacetExponent s : ℝ) := by
  set X : ℝ := (p : ℝ) * n with hX
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpX : (p : ℝ) ≤ X := by rw [hX]; nlinarith
  have hnX : (n : ℝ) ≤ X := by rw [hX]; nlinarith
  have hX3 : 3 ≤ X := hp3.trans hpX
  have hX1 : 1 ≤ X := by linarith
  have h36 : (36 : ℝ) ≤ X ^ 4 := by
    have : (3 : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX3 4
    norm_num at this; linarith
  have h3s : (3 : ℝ) ^ s ≤ X ^ s := pow_le_pow_left₀ (by norm_num) hX3 s
  have hsX : (s : ℝ) + 1 ≤ X ^ s := by
    have : ((s + 1 : ℕ) : ℝ) ≤ ((3 ^ s : ℕ) : ℝ) := by exact_mod_cast succ_le_three_pow s
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hssX : (s : ℝ) ^ 2 ≤ X ^ (2 * s) := by
    rw [pow_mul']
    exact pow_le_pow_left₀ hs0 (by linarith) 2
  have hpn : (p : ℝ) ^ 2 * (n : ℝ) ^ 8 ≤ X ^ 10 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p) hpX 2
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnX 8
    calc (p : ℝ) ^ 2 * (n : ℝ) ^ 8 ≤ X ^ 2 * X ^ 8 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = X ^ 10 := by ring
  have hb : max 1 base ≤ X ^ (2 * s + 14) := by
    refine max_le (one_le_pow₀ hX1) (hbase.trans ?_)
    calc 36 * (s : ℝ) ^ 2 * (p : ℝ) ^ 2 * (n : ℝ) ^ 8
        = 36 * (s : ℝ) ^ 2 * ((p : ℝ) ^ 2 * (n : ℝ) ^ 8) := by ring
      _ ≤ X ^ 4 * X ^ (2 * s) * X ^ 10 := by
          gcongr
      _ = X ^ (2 * s + 14) := by rw [← pow_add, ← pow_add]; ring_nf
  have hbp : max 1 base ^ (s * s) ≤ X ^ ((2 * s + 14) * (s * s)) := by
    calc max 1 base ^ (s * s) ≤ (X ^ (2 * s + 14)) ^ (s * s) :=
          pow_le_pow_left₀ (by positivity) hb _
      _ = X ^ ((2 * s + 14) * (s * s)) := (pow_mul _ _ _).symm
  have hNX : (N : ℝ) ≤ X ^ (2 * s) := by
    have : (N : ℝ) ≤ ((s : ℝ) + 1) * (p : ℝ) ^ s := by exact_mod_cast hN
    refine this.trans ?_
    rw [two_mul, pow_add]
    exact mul_le_mul hsX (pow_le_pow_left₀ (Nat.cast_nonneg p) hpX s) (by positivity)
      (by positivity)
  have h2p : 2 * (p : ℝ) ≤ X ^ (2 * s + (2 * s + 14) * (s * s)) := by
    have : 2 * (p : ℝ) ≤ X ^ 2 := by nlinarith
    exact this.trans (pow_le_pow_right₀ hX1 (by nlinarith))
  have hmain : (N : ℝ) * max 1 base ^ (s * s)
      ≤ X ^ (2 * s + (2 * s + 14) * (s * s)) := by
    rw [pow_add]
    exact mul_le_mul hNX hbp (by positivity) (by positivity)
  rw [show (sparseFacetExponent s : ℝ) = ((2 * s + (2 * s + 14) * (s * s) + 1 : ℕ) : ℝ) from rfl,
    Real.rpow_natCast, pow_succ]
  nlinarith

/-- `Bₙ/n² ≤ (Bₙ² L⁷/n)^{1/6}` when `Bₙ² ≤ n`, `Bₙ ≥ 1`, `L ≥ 1`. -/
lemma div_sq_le_rate {B L : ℝ} {n : ℕ} (hn : 0 < n) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hBn : B ^ 2 ≤ n) : B / (n : ℝ) ^ 2 ≤ (B ^ 2 * L ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ B / (n : ℝ) ^ 2 := by positivity
  have e : B / (n : ℝ) ^ 2 = ((B / (n : ℝ) ^ 2) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
    rw [show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast h0 (by norm_num)]
  rw [e]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) hn0]
  have hL7 : 1 ≤ L ^ 7 := one_le_pow₀ hL
  have hB4 : B ^ 4 ≤ (n : ℝ) ^ 11 := by
    calc B ^ 4 = (B ^ 2) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hBn 2
      _ ≤ (n : ℝ) ^ 11 := pow_le_pow_right₀ hn1 (by norm_num)
  have : B ^ 6 * n ≤ B ^ 2 * n ^ 12 := by
    have := mul_le_mul_of_nonneg_left hB4 (by positivity : (0 : ℝ) ≤ B ^ 2 * n)
    nlinarith
  calc B ^ 6 * (n : ℝ) ≤ B ^ 2 * n ^ 12 := this
    _ ≤ B ^ 2 * L ^ 7 * n ^ (2 * 6) := by
        rw [show (2 * 6 : ℕ) = 12 by norm_num]
        nlinarith [mul_le_mul_of_nonneg_left hL7 (by positivity : (0 : ℝ) ≤ B ^ 2 * (n : ℝ) ^ 12)]

/-- Barvinok's precision `1/(6spn⁴)` is at most `1/n`. -/
lemma barvinok_t_le {p n s : ℕ} (hn : 0 < n) (hp : 0 < p) (hs : 1 ≤ s) :
    1 / (3 * (2 * s * (p * n ^ 3)) * n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  apply one_div_le_one_div_of_le hn0
  have h6 : (1 : ℝ) ≤ 3 * (2 * s * (p * n ^ 3)) := by
    have := mul_le_mul hs1 (one_le_mul_of_one_le_of_one_le hp1 hn3) zero_le_one (by positivity)
    nlinarith
  calc (n : ℝ) = 1 * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h6 hn0.le

end Arith

/-! ### The two cases for one sparsely convex set at [CCK17]'s scales -/

section Cases

variable {p n : ℕ}

/-- **The case selection at the scales of the proof.** For `p ≥ 3`, `n ≥ 1`, `s ≥ 1` and an
`s`-sparsely convex `A`, let `A' = A ∩ {‖w‖ ≤ pn³}`, `ε = 1/n`, `ρ = 2s pn³` and Barvinok's
precision `t = 1/(3ρn)` (below the threshold `ε₀`). Then either `A' ⊆ K'` for a convex `K'`
depending on at most `s` coordinates (a nonempty set of them) and containing no Euclidean ball of
radius `1/n` (the first case of Step 2 of [CCK17], p. 2337), or
`{v w ≤ c} ⊆ A' ⊆ {v w ≤ c + 1/n}` for a polytope with `1 ≤ m ≤ (pn)^{d(s)}` unit facet normals
with at most `s` nonzero entries (condition (C) with `a = 1` and the sparsity (35), the input of
Step 1). -/
theorem sparse_cases {ε₀ : ℝ} (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) (hp : 3 ≤ p)
    (hn : 0 < n) {s : ℕ} (hs : 1 ≤ s) {A : Set (Fin p → ℝ)} (hA : IsSparselyConvex s A)
    (ht : 1 / (3 * (2 * s * (p * n ^ 3)) * n) < ε₀) :
    (∃ K' : Set (Fin p → ℝ), Convex ℝ K' ∧ ∃ J' : Finset (Fin p), J'.Nonempty ∧
      J'.card ≤ s ∧ IsCylinder J' K' ∧ (∀ y, ¬ euclidBall y (1 / n) ⊆ K') ∧
      A ∩ {w | ‖w‖ ≤ p * n ^ 3} ⊆ K') ∨
    (∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ), 0 < m ∧
      (m : ℝ) ≤ ((p : ℝ) * n) ^ (sparseFacetExponent s : ℝ) ∧
      (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k, (rowSupp v k).card ≤ s) ∧
      polySet v c ⊆ A ∩ {w | ‖w‖ ≤ p * n ^ 3} ∧
      A ∩ {w | ‖w‖ ≤ p * n ^ 3} ⊆ polySet v (fun k => c k + 1 / n)) := by
  classical
  obtain ⟨T, K, hTs, hK, rfl⟩ := hA.exists_merged
  have hp0 : 0 < p := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set R : ℝ := p * n ^ 3 with hR
  set ρ : ℝ := 2 * s * R with hρ
  have hR1 : 3 ≤ R := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    rw [hR]; nlinarith
  have hρ1 : 1 ≤ ρ := by rw [hρ]; nlinarith
  have hρn : 1 ≤ ρ * n := by nlinarith
  have hcard : Fintype.card T ≤ (s + 1) * p ^ s := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_card fun S hS => ?_).trans (card_filter_card_le (by omega) s)
    simpa using hTs S hS
  have ht0 : 0 < 1 / (3 * ρ * n) := by positivity
  have ht1 : 1 / (3 * ρ * n) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  have hερ : 1 / (n : ℝ) ≤ ρ := (div_le_one hn0 |>.2 hn1).trans hρ1
  have hρ2 : 4 * s * R ^ 2 ≤ ρ ^ 2 := by
    rw [hρ]; nlinarith [sq_nonneg R, mul_nonneg (sq_nonneg R) (by linarith : (0 : ℝ) ≤ s - 1)]
  have ht' : 1 / (3 * ρ * n) < ε₀ := ht
  rcases sparse_dichotomy hBar hFac hp0 hs (fun S : T => K S) (fun S : T => (S : Finset (Fin p)))
    (fun S => (hK S).1) (fun S => (hK S).2) (fun S => hTs S S.2) (by positivity)
    (by positivity : (0 : ℝ) < 1 / n) hερ hρ2 ht0 ht' ht1 with h | h
  · left; exact h
  · right
    obtain ⟨m, v, c, hm0, hm, hv1, hsupp, hlow, hup⟩ := h
    have hδ : 3 * (1 / (3 * ρ * n)) * ρ = 1 / n := by field_simp
    refine ⟨m, v, c, hm0, facet_count_le hp hn hs hcard ?_ hm, hv1, hsupp, hlow, ?_⟩
    · refine (barvinok_base_le hn0 hρn).trans (le_of_eq ?_)
      rw [hρ, hR]; ring
    · simpa only [hδ] using hup

end Cases

/-! ### Proposition 3.2 of [CCK17] over the whole class `A^{sp}(s)` -/

section Prop32

open MeasureTheory ProbabilityTheory Real HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

lemma simpleConvexConstExp_nonneg {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ simpleConvexConstExp a b d := by
  unfold simpleConvexConstExp
  have := rectCLTConstExp_nonneg b
  have : 0 ≤ ((d + 3) ^ 7) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have : 0 ≤ a / √b * (√(2 * (d + 2)) + 2) := by positivity
  positivity

omit [IsProbabilityMeasure P] in
/-- (M.1'') with `b > 0`, `s ≥ 1` and `p ≥ 1` forces `n ≥ 1` (take a coordinate vector). -/
lemma pos_of_le_secondMoment_dotProduct_of_one_le (hp : 0 < p) {b : ℝ} (hb : 0 < b) {s : ℕ}
    (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P) : 0 < n := by
  classical
  set j₀ : Fin p := ⟨0, hp⟩
  refine pos_of_le_secondMoment_dotProduct (u := fun j => if j = j₀ then 1 else 0) ?_ (by simp) hb
      hM1
  refine (Finset.card_le_card (t := {j₀}) fun j hj => ?_).trans (by simpa using hs)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not] at hj
  simp [hj]

/-- The constant of (12) (the library's own; depends only on `b`, `s` and Barvinok's threshold
`ε₀`, a universal constant). -/
noncomputable def sparseCLTConstExp (b : ℝ) (s : ℕ) (ε₀ : ℝ) : ℝ :=
  simpleConvexConstExp 0 b 1 * s + 8 * s / √b * (√(2 * Real.log 2) + 2)
    + simpleConvexConstExp 1 b (sparseFacetExponent s) * s + ε₀⁻¹ + 6

lemma one_le_log_mul {p n : ℕ} (hp : 1 ≤ Real.log p) (hn : 0 < n) : 1 ≤ Real.log (p * n) := by
  have hp0 : (1 : ℝ) ≤ p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp at hp; linarith
    · exact_mod_cast h0
  exact hp.trans (Real.log_le_log (by linarith)
    (le_mul_of_one_le_right (by linarith) (by exact_mod_cast hn)))

/-- **[CCK17], Proposition 3.2, (12), p. 2317, over the whole class `A^{sp}(s)`.** Let
`X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ` with (E.1) `E e^{|Xᵢⱼ|/Bₙ} ≤ 2` and the
`k = 1` part of (M.2) `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ Bₙ`, `Bₙ ≥ 1`, `log p ≥ 1`; let `Yᵢ` be Gaussian with
the covariances of `Xᵢ` and `Wᵢ` an independent copy; assume (M.1'')
`n⁻¹ ∑ᵢ E (uᵀXᵢ)² ≥ b > 0` for unit `u` with at most `s ≥ 1` nonzero entries. Assume Barvinok's
approximation at a threshold `ε₀ > 0` (`γ = 1`; `exists_barvinokAt` from
`HighDimSparseThin.BarvinokApprox`) and `HighDimSparseThin.PolytopeFacetCount`. Then every
`s`-sparsely convex `A ⊆ ℝᵖ` (`IsSparselyConvex`, Definition 3.1; `A` need not be Borel) satisfies
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(b, s, ε₀) D_n^{(1)}`, `D_n^{(1)} = (Bₙ² log⁷(pn)/n)^{1/6}`,
`C = sparseCLTConstExp`; that is, `ρ_n(A^{sp}(s)) ≤ C D_n^{(1)}`.

**Proof.** Truncation to `{‖w‖ ≤ pn³}` (`abs_sub_le_cube_of_thirdMoment`, error `2(2 + Bₙ)/n²`) and
the case selection `sparse_cases`: a component without a ball of radius `1/n`
(`HighDimSparseThin.sparseConvex_noBall_sub_le_of_expMoment_inv`) or a sparse polytope sandwich with
`a = 1` (`HighDimCLTConvex.sparsePolytope_sub_le_of_expMoment`). When Barvinok's precision
`t = 1/(6spn⁴)` is not below `ε₀`, `1/n ≥ ε₀` and the bound is trivial; when `Bₙ² > n`,
`D_n^{(1)} ≥ 1`. -/
theorem sparseConvex_sub_le_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀)
    (hFac : PolytopeFacetCount) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} (hA : IsSparselyConvex s A) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ sparseCLTConstExp b s ε₀ * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have hp3 := three_le_of_one_le_log hp
  have hp0 : 0 < p := by omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL := one_le_log_mul hp hn
  set D := (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) with hD
  have hD0 : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  have hDn : 1 / (n : ℝ) ≤ D := inv_le_rate_sixth hn hB hL
  have hB0 : 0 < B := by linarith
  have : NeZero p := ⟨by omega⟩
  have hX3 := fun i => integrable_norm_pow_three_of_exp (hX i) hB0 (hE1i i)
  have hT := abs_sub_le_cube_of_thirdMoment hn hp0 hX hX3 hG (fun i j => hYY i j j) hM2 A
  set A' := A ∩ {w : Fin p → ℝ | ‖w‖ ≤ p * n ^ 3} with hA'
  have hbdd : ∀ z ∈ A', ∀ j, |z j| ≤ p * n ^ 3 := fun z hz j =>
    (Real.norm_eq_abs (z j) ▸ norm_le_pi_norm z j).trans hz.2
  set c0 := simpleConvexConstExp 0 b 1 * s + 8 * s / √b * (√(2 * Real.log 2) + 2) with hc0
  set c1 := simpleConvexConstExp 1 b (sparseFacetExponent s) * s with hc1
  have hc00 : 0 ≤ c0 := by
    have := simpleConvexConstExp_nonneg (b := b) le_rfl zero_le_one; positivity
  have hc10 : 0 ≤ c1 := by
    have := simpleConvexConstExp_nonneg (b := b) zero_le_one
        (Nat.cast_nonneg (sparseFacetExponent s))
    positivity
  have hε₀' : 0 ≤ ε₀⁻¹ := inv_nonneg.2 hε₀.le
  have hA'b : |P.real {ω | normSum X ω ∈ A'} - P.real {ω | normSum Y ω ∈ A'}|
      ≤ (c0 + c1 + ε₀⁻¹) * D := by
    by_cases ht : 1 / (3 * (2 * s * (p * n ^ 3)) * n) < ε₀
    · rcases sparse_cases hBar hFac hp3 hn hs hA ht with
        ⟨K', hK', J', hJ', hJ's, hcyl', hball', hsub'⟩ |
        ⟨m, v, c, hm0, hmd, hv1, hsupp, hlow, hup⟩
      · have h :=
          sparseConvex_noBall_sub_le_of_expMoment_inv hp hn hX hY hW hind hG hlawW hX1 hY1 hYY
          hb hM1 hB hM2 hE1i hE1 hK' hJ' hJ's hcyl' hball' hsub' hbdd
        refine h.trans ?_
        have : 0 ≤ (c1 + ε₀⁻¹) * D := by positivity
        nlinarith
      · have hva : ∀ k j, |v k j| ≤ 1 := fun k j => abs_le_of_sq_le_sq (hb := zero_le_one) (by
          rw [one_pow, ← hv1 k]
          exact Finset.single_le_sum (f := fun j => v k j ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j))
        have h :=
            sparsePolytope_sub_le_of_expMoment (a := 1) zero_le_one v hm0 hmd hp hsupp hva hX hY hW
          hind hG hlawW hX1 hY1 hYY hb (fun k => hM1 (v k) (hsupp k) (hv1 k)) hB hM2 hE1i hE1
          hlow hup
        refine h.trans ?_
        have : 0 ≤ (c0 + ε₀⁻¹) * D := by positivity
        nlinarith
    · push Not at ht
      have htn := barvinok_t_le hn hp0 hs
      have h1 : 1 ≤ ε₀⁻¹ * D := by
        rw [← inv_mul_cancel₀ hε₀.ne']
        exact mul_le_mul_of_nonneg_left (ht.trans (htn.trans hDn)) hε₀'
      refine (abs_measureReal_sub_le_one _ _).trans (h1.trans ?_)
      nlinarith
  have hC : sparseCLTConstExp b s ε₀ = c0 + c1 + ε₀⁻¹ + 6 := by
    rw [sparseCLTConstExp, hc0, hc1]
  rw [hC]
  by_cases hBn : B ^ 2 ≤ n
  · have h6 : 2 * (2 + B) / (n : ℝ) ^ 2 ≤ 6 * D := by
      have := div_sq_le_rate hn hB hL hBn
      have e : 2 * (2 + B) / (n : ℝ) ^ 2 ≤ 6 * (B / (n : ℝ) ^ 2) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    refine hT.trans ?_
    nlinarith
  · push Not at hBn
    have hD1 : 1 ≤ D := by
      rw [hD]
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [le_div_iff₀ hn0, one_mul]
      have := one_le_pow₀ (n := 7) hL
      nlinarith
    have hc : 0 ≤ c0 + c1 + ε₀⁻¹ := by positivity
    calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
      _ ≤ (c0 + c1 + ε₀⁻¹ + 6) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hD1 (by linarith)

end Prop32

section Prop32E2

open MeasureTheory ProbabilityTheory Real HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimCLTConvexTrunc

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {X Y : Fin n → Ω → Fin p → ℝ}

/-- The constant of (13) (the library's own; depends only on `b`, `s` and Barvinok's threshold
`ε₀`; not on `q`). -/
noncomputable def sparseCLTConstPoly (b : ℝ) (s : ℕ) (ε₀ : ℝ) : ℝ :=
  simpleConvexTruncConst 0 b 1 * (s : ℝ) ^ 2 + 8 * s / √b * (√(2 * Real.log 2) + 2)
    + simpleConvexTruncConst 1 b (sparseFacetExponent s) * (s : ℝ) ^ 2 + ε₀⁻¹ + 6

/-- **[CCK17], Proposition 3.2, (13), p. 2317, over the whole class `A^{sp}(s)`, for `q ≥ 2`.**
As `sparseConvex_sub_le_of_expMoment`, under (E.2) `E (‖Xᵢ‖/Bₙ)^q ≤ 2` with `q ≥ 2` in place of
(E.1), `E‖Xᵢ‖³ < ∞` explicit (the finiteness implicit in (M.2)), and independence only within `(Xᵢ)`
and within `(Yᵢ)`: every `s`-sparsely convex `A` satisfies
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(b, s, ε₀) (D_n^{(1)} + D_{n,q}^{(2)})`,
`D_{n,q}^{(2)} = (Bₙ² log³(pn)/n^{1−2/q})^{1/3}`, `C = sparseCLTConstPoly`. The truncation is
`abs_sub_le_cube_of_thirdMoment` (it needs no (E.2)); the two cases are
`HighDimCLTConvexTrunc.sparseConvex_noBall_sub_le_of_polyMoment_of_two_le` and
`HighDimCLTConvexTrunc.sparsePolytope_sub_le_of_polyMoment_of_two_le`. -/
theorem sparseConvex_sub_le_of_polyMoment_of_two_le {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀)
    (hFac : PolytopeFacetCount) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} (hA : IsSparselyConvex s A) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ sparseCLTConstPoly b s ε₀ * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  have hp3 := three_le_of_one_le_log hp
  have hp0 : 0 < p := by omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL := one_le_log_mul hp hn
  set D1 := (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) with hD1def
  set D2 := (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) with hD2def
  have hD10 : 0 ≤ D1 := Real.rpow_nonneg (by positivity) _
  have hD20 : 0 ≤ D2 := Real.rpow_nonneg (by positivity) _
  set D := D1 + D2 with hD
  have hDn : 1 / (n : ℝ) ≤ D := (inv_le_rate_sixth hn hB hL).trans (by linarith)
  have hT := abs_sub_le_cube_of_thirdMoment hn hp0 hX hX3 hG (fun i j => hYY i j j) hM2 A
  set A' := A ∩ {w : Fin p → ℝ | ‖w‖ ≤ p * n ^ 3} with hA'
  have hbdd : ∀ z ∈ A', ∀ j, |z j| ≤ p * n ^ 3 := fun z hz j =>
    (Real.norm_eq_abs (z j) ▸ norm_le_pi_norm z j).trans hz.2
  set k0 := 8 * s / √b * (√(2 * Real.log 2) + 2) with hk0
  set c0 := simpleConvexTruncConst 0 b 1 * (s : ℝ) ^ 2 + k0 with hc0
  set c1 := simpleConvexTruncConst 1 b (sparseFacetExponent s) * (s : ℝ) ^ 2 with hc1
  have hk00 : 0 ≤ k0 := by positivity
  have hc00 : 0 ≤ c0 := by
    have := one_le_simpleConvexTruncConst le_rfl hb zero_le_one; positivity
  have hc10 : 0 ≤ c1 := by
    have := one_le_simpleConvexTruncConst zero_le_one hb (Nat.cast_nonneg (sparseFacetExponent s))
    positivity
  have hε₀' : 0 ≤ ε₀⁻¹ := inv_nonneg.2 hε₀.le
  have hA'b : |P.real {ω | normSum X ω ∈ A'} - P.real {ω | normSum Y ω ∈ A'}|
      ≤ (c0 + c1 + ε₀⁻¹) * D := by
    by_cases ht : 1 / (3 * (2 * s * (p * n ^ 3)) * n) < ε₀
    · rcases sparse_cases hBar hFac hp3 hn hs hA ht with
        ⟨K', hK', J', hJ', hJ's, hcyl', hball', hsub'⟩ |
        ⟨m, v, c, hm0, hmd, hv1, hsupp, hlow, hup⟩
      · have h :=
          sparseConvex_noBall_sub_le_of_polyMoment_of_two_le hp hX hY hindX hindY hG hX1 hY1 hYY
          hb hM1 hB hX3 hM2 hq hE2i hE2 hK' hJ' hJ's hcyl' (by positivity) hball' hsub' hbdd
        refine h.trans ?_
        have e : 8 * (s : ℝ) * (1 / n) / √b * (√(2 * Real.log 2) + 2) = k0 * (1 / n) := by
          rw [hk0]; ring
        rw [e]
        have : 0 ≤ (c1 + ε₀⁻¹) * D := by positivity
        have : k0 * (1 / n) ≤ k0 * D := mul_le_mul_of_nonneg_left hDn hk00
        nlinarith
      · have hva : ∀ k j, |v k j| ≤ 1 := fun k j => abs_le_of_sq_le_sq (hb := zero_le_one) (by
          rw [one_pow, ← hv1 k]
          exact Finset.single_le_sum (f := fun j => v k j ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j))
        have h :=
            sparsePolytope_sub_le_of_polyMoment_of_two_le (a := 1) zero_le_one v hm0 hmd hp hsupp
              hva
          hX hY hindX hindY hG hX1 hY1 hYY hb (fun k => hM1 (v k) (hsupp k) (hv1 k)) hB hX3 hM2
          hq hE2i hE2 hlow hup
        refine h.trans ?_
        have : 0 ≤ (c0 + ε₀⁻¹) * D := by positivity
        nlinarith
    · push Not at ht
      have htn := barvinok_t_le hn hp0 hs
      have h1 : 1 ≤ ε₀⁻¹ * D := by
        rw [← inv_mul_cancel₀ hε₀.ne']
        exact mul_le_mul_of_nonneg_left (ht.trans (htn.trans hDn)) hε₀'
      refine (abs_measureReal_sub_le_one _ _).trans (h1.trans ?_)
      nlinarith
  have hC : sparseCLTConstPoly b s ε₀ = c0 + c1 + ε₀⁻¹ + 6 := by
    rw [sparseCLTConstPoly, hc0, hc1, hk0]
  rw [hC]
  by_cases hBn : B ^ 2 ≤ n
  · have h6 : 2 * (2 + B) / (n : ℝ) ^ 2 ≤ 6 * D := by
      have := div_sq_le_rate hn hB hL hBn
      have e : 2 * (2 + B) / (n : ℝ) ^ 2 ≤ 6 * (B / (n : ℝ) ^ 2) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    refine hT.trans ?_
    nlinarith
  · push Not at hBn
    have hD1 : 1 ≤ D := by
      have : 1 ≤ D1 := by
        rw [hD1def]
        refine Real.one_le_rpow ?_ (by norm_num)
        rw [le_div_iff₀ hn0, one_mul]
        have := one_le_pow₀ (n := 7) hL
        nlinarith
      linarith
    have hc : 0 ≤ c0 + c1 + ε₀⁻¹ := by positivity
    calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
      _ ≤ (c0 + c1 + ε₀⁻¹ + 6) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hD1 (by linarith)

/-- **[CCK17], Proposition 3.2, (13), in the paper's range `q > 0`** (with `Bₙ ≥ 1`): as
`sparseConvex_sub_le_of_polyMoment_of_two_le`; for `q < 2`, `D_{n,q}^{(2)} ≥ 1` and the bound is
trivial. -/
theorem sparseConvex_sub_le_of_polyMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀)
    (hFac : PolytopeFacetCount) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 0 < q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} (hA : IsSparselyConvex s A) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ sparseCLTConstPoly b s ε₀ * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  rcases le_or_gt 2 q with hq2 | hq2
  · exact sparseConvex_sub_le_of_polyMoment_of_two_le hε₀ hBar hFac hp hX hY hindX hindY hG hX1 hY1
      hYY
      hb hs hM1 hB hX3 hM2 hq2 hE2i hE2 hA
  have hp0 : 0 < p := by have := three_le_of_one_le_log hp; omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hL := one_le_log_mul hp hn
  have hδ := one_le_rpow_third_of_lt_two hB hq hq2 hn hL
  have hD₁ : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  have hC : 1 ≤ sparseCLTConstPoly b s ε₀ := by
    unfold sparseCLTConstPoly
    have h1 := one_le_simpleConvexTruncConst le_rfl hb zero_le_one
    have h2 :=
        one_le_simpleConvexTruncConst zero_le_one hb (Nat.cast_nonneg (sparseFacetExponent s))
    have h3 : 0 ≤ simpleConvexTruncConst 0 b 1 * (s : ℝ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h4 : 0 ≤ simpleConvexTruncConst 1 b (sparseFacetExponent s) * (s : ℝ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have : 0 ≤ ε₀⁻¹ := inv_nonneg.2 hε₀.le
    have : 0 ≤ 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) := by positivity
    linarith
  exact (abs_measureReal_sub_le_one _ _).trans
    (one_le_mul_of_one_le_of_one_le hC (by linarith))

end Prop32E2

/-! ### Proposition 4.2 of [CCK17] over the whole class `A^{sp}(s)` -/

section Prop42

open MeasureTheory ProbabilityTheory Real HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimBootstrapConvex
  GaussianComparison GaussianComparisonMax

variable {p : ℕ}

/-- The `2p` facets `±eⱼ` of the cube `{‖w‖ ≤ R}` (rows indexed by `Fin p × Fin 2`). -/
def cubeMat (p : ℕ) : Matrix (Fin (p * 2)) (Fin p) ℝ :=
  Matrix.of fun r j =>
    if j = (finProdFinEquiv.symm r).1 then cubeSign (finProdFinEquiv.symm r).2 else 0

lemma cubeMat_mulVec (w : Fin p → ℝ) (r : Fin (p * 2)) :
    (cubeMat p *ᵥ w) r = cubeSign (finProdFinEquiv.symm r).2 * w (finProdFinEquiv.symm r).1 := by
  simp [cubeMat, Matrix.mulVec, dotProduct]

lemma polySet_cubeMat {R : ℝ} (hR : 0 ≤ R) :
    polySet (cubeMat p) (fun _ => R) = {w | ‖w‖ ≤ R} := by
  ext w
  simp only [polySet, mem_ofPred_eq, cubeMat_mulVec]
  constructor
  · intro h
    refine (pi_norm_le_iff_of_nonneg hR).2 fun j => ?_
    have h0 := h (finProdFinEquiv (j, 0))
    have h1 := h (finProdFinEquiv (j, 1))
    simp only [Equiv.symm_apply_apply, cubeSign] at h0 h1
    norm_num at h0 h1
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · intro h r
    exact (cubeSign_mul_le_abs _ _).trans
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm w _).trans h)

lemma cubeMat_sq (r : Fin (p * 2)) : ∑ j, cubeMat p r j ^ 2 = 1 := by
  simp [cubeMat, cubeSign_sq]

lemma cubeMat_rowSupp (r : Fin (p * 2)) : (rowSupp (cubeMat p) r).card ≤ 1 := by
  classical
  refine (Finset.card_le_card (t := {(finProdFinEquiv.symm r).1}) fun j hj => ?_).trans
    (by simp)
  simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and, cubeMat, Matrix.of_apply,
    ne_eq, ite_eq_right_iff, not_forall] at hj
  obtain ⟨h, -⟩ := hj
  simp [h]

lemma abs_le_one_of_sum_sq {m : ℕ} {v : Matrix (Fin m) (Fin p) ℝ} (hv : ∀ k, ∑ j, v k j ^ 2 = 1)
    (k : Fin m) (j : Fin p) : |v k j| ≤ 1 :=
  abs_le_of_sq_le_sq (hb := zero_le_one) (by
    rw [one_pow, ← hv k]
    exact Finset.single_le_sum (f := fun j => v k j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j))

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- **Chebyshev and a union bound for `Bη`**: `P(‖Bη‖ > R) ≤ ∑ⱼ (∑ₗ Bⱼₗ²)/R²`. -/
lemma gaussPi_norm_mulVec_gt_le (B : Matrix (Fin p) κ ℝ) {R : ℝ} (hR : 0 < R) :
    (gaussPi κ).real {y | B *ᵥ y ∉ {w : Fin p → ℝ | ‖w‖ ≤ R}}
      ≤ ∑ j, (∑ l, B j l ^ 2) / R ^ 2 := by
  have hGB : HasGaussianLaw (fun y : κ → ℝ => B *ᵥ y) (gaussPi κ) :=
    ⟨(continuous_mulVec B).measurable.aemeasurable, isGaussian_map_mulVec B⟩
  have hsub : {y | B *ᵥ y ∉ {w : Fin p → ℝ | ‖w‖ ≤ R}} ⊆
      ⋃ j, {y | R ≤ |(B *ᵥ y) j - ∫ x, (B *ᵥ x) j ∂gaussPi κ|} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy
    simp only [mem_iUnion, mem_ofPred_eq, integral_mulVec_apply_eq_zero, sub_zero]
    by_contra h
    push Not at h
    exact hy ((pi_norm_le_iff_of_nonneg hR.le).2 fun j => by
      rw [Real.norm_eq_abs]; exact (h j).le)
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  have hm : MemLp (fun y => (B *ᵥ y) j) 2 (gaussPi κ) :=
    (hGB.map_fun (ContinuousLinearMap.proj j)).memLp_two
  have h := meas_ge_le_variance_div_sq hm hR
  rw [variance_mulVec_apply] at h
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

omit [DecidableEq κ] in
/-- The difference of two probabilities under two probability measures is at most `1`. -/
lemma abs_measureReal_sub_measureReal_le_one {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s : Set α) (t : Set β) :
    |μ.real s - ν.real t| ≤ 1 := by
  have h1 : 0 ≤ μ.real s := measureReal_nonneg
  have h2 : 0 ≤ ν.real t := measureReal_nonneg
  have h3 : μ.real s ≤ 1 := measureReal_le_one
  have h4 : ν.real t ≤ 1 := measureReal_le_one
  rw [abs_le]; constructor <;> linarith

omit [DecidableEq κ] in
/-- `P(‖Bη‖ > pn³) ≤ 2Bₙ²/n` when `BBᵀ = Σ`, under (E.1) (for integrability) and the `k = 2`
part of (M.2). -/
lemma gaussPi_cube_tail_le (hp0 : 0 < p) (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k) {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2) :
    (gaussPi κ).real {y | B *ᵥ y ∉ {w : Fin p → ℝ | ‖w‖ ≤ p * n ^ 3}} ≤ 2 * (Bn ^ 2 / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hBn0 : 0 < Bn := by linarith
  set R : ℝ := p * n ^ 3 with hR
  have hR0 : 0 < R := by positivity
  have hpop : ∀ j, ∑ l, B j l ^ 2 ≤ 1 + Bn ^ 2 := fun j => by
    have e : ∑ l, B j l ^ 2 = popCov P X j j := by
      rw [← hB j j, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [Matrix.transpose_apply, sq]
    rw [e, popCov]
    have hmX : ∀ i, Measurable fun ω => X i ω j := fun i =>
      (measurable_pi_apply j).comp (hX i)
    have h4 : ∀ i, Integrable (fun ω => X i ω j ^ 4) P := fun i =>
      (integrable_abs_pow_of_exp (hmX i) hBn0 (hE1i i j) 4).congr (ae_of_all _ fun ω => by
        simp only
        rw [← abs_pow, abs_of_nonneg (by positivity)])
    have h2 : ∀ i, ∫ ω, X i ω j * X i ω j ∂P ≤ 1 + ∫ ω, X i ω j ^ 4 ∂P := fun i => by
      have hi : Integrable (fun ω => X i ω j * X i ω j) P :=
        ((integrable_abs_pow_of_exp (hmX i) hBn0 (hE1i i j) 2)).congr
          (ae_of_all _ fun ω => by simp only; rw [sq_abs, sq])
      have hint : Integrable (fun ω => 1 + X i ω j ^ 4) P := (integrable_const 1).add (h4 i)
      have h := integral_mono hi hint
        fun ω => show X i ω j * X i ω j ≤ 1 + X i ω j ^ 4 by
          nlinarith [sq_nonneg (X i ω j ^ 2 - 1), sq_nonneg (X i ω j)]
      rwa [integral_add (integrable_const _) (h4 i), integral_const, probReal_univ,
        one_smul] at h
    have := hM22 j
    calc (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j * X i ω j ∂P
        ≤ (n : ℝ)⁻¹ * ∑ i, (1 + ∫ ω, X i ω j ^ 4 ∂P) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 i) (by positivity)
      _ = 1 + (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P := by
          rw [Finset.sum_add_distrib, mul_add]; simp; field_simp
      _ ≤ 1 + Bn ^ 2 := by linarith
  show (gaussPi κ).real {y | B *ᵥ y ∉ {w : Fin p → ℝ | ‖w‖ ≤ R}} ≤ 2 * (Bn ^ 2 / n)
  refine (gaussPi_norm_mulVec_gt_le B hR0).trans ?_
  calc ∑ j, (∑ l, B j l ^ 2) / R ^ 2 ≤ ∑ _j : Fin p, (1 + Bn ^ 2) / R ^ 2 :=
        Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hpop j) (by positivity)
    _ = p * ((1 + Bn ^ 2) / R ^ 2) := by simp
    _ ≤ 2 * (Bn ^ 2 / n) := by
        rw [hR]
        have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn1 (by norm_num)
        rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div,
          le_div_iff₀ hn0]
        have hpp : (p : ℝ) ≤ (p : ℝ) ^ 2 := le_self_pow₀ hp1 (by norm_num)
        have : 1 + Bn ^ 2 ≤ 2 * Bn ^ 2 := by nlinarith
        have h6 : (p : ℝ) * (1 + Bn ^ 2) * n ≤ 2 * Bn ^ 2 * ((p : ℝ) ^ 2 * (n : ℝ) ^ 6) := by
          have := mul_le_mul (mul_le_mul hpp this (by positivity) (by positivity)) hn3
            (by positivity) (by positivity)
          nlinarith
        nlinarith [h6]

/-- The constant of (14) (the library's own; depends only on `b`, `s` and Barvinok's threshold
`ε₀`). -/
noncomputable def sparseBootConstExp (b : ℝ) (s : ℕ) (ε₀ : ℝ) : ℝ :=
  bootSimpleConvexConstExp 0 b 1 s + 8 * s / √b * (√(2 * Real.log 2) + 2)
    + bootSimpleConvexConstExp 1 b (sparseFacetExponent s) s + ε₀⁻¹ +
      bootSimpleConvexConstExp 0 b 2 1 + 4

/-- `x ≤ (x y)^{1/6}` for `0 ≤ x ≤ 1 ≤ y`. -/
lemma le_rpow_sixth {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 1 ≤ y) :
    x ≤ (x * y) ^ (1 / 6 : ℝ) := by
  rcases hx.eq_or_lt with rfl | hx0
  · rw [zero_mul, Real.zero_rpow (by norm_num)]
  calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
    _ ≤ (x * y) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow hx (le_mul_of_one_le_right hx hy) (by norm_num)

private lemma one_div_le_sixth {x y Bn D : ℝ} (hx : 0 < x) (hx1 : 1 ≤ x)
    (hBn : 1 ≤ Bn) (hDy : 1 ≤ y) (hDe : D = (Bn ^ 2 / x * y) ^ (1 / 6 : ℝ)) :
    1 / x ≤ D := by
  have h1 : 1 / x ≤ 1 := by rw [div_le_one hx]; exact hx1
  have hle : 1 / x * y ≤ Bn ^ 2 / x * y :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) hx.le)
      (zero_le_one.trans hDy)
  rw [hDe]
  exact (le_rpow_sixth (by positivity) h1 hDy).trans
    (Real.rpow_le_rpow (by positivity) hle (by norm_num))

private lemma transfer_sparse_truncation {U V Z : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure U) (Q : Measure V) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S : U → Z) (T : V → Z) (A K : Set Z) {c d x y D : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 1 ≤ y) (hD : D = (x * y) ^ (1 / 6 : ℝ))
    (hS : MeasurableSet {u | S u ∈ K}) (hT : MeasurableSet {v | T v ∈ K})
    (htail : Q.real {v | T v ∉ K} ≤ 2 * x)
    (hK : |P.real {u | S u ∈ K} - Q.real {v | T v ∈ K}| ≤ d * D)
    (hA : |P.real {u | S u ∈ A ∩ K} - Q.real {v | T v ∈ A ∩ K}| ≤ c * D) :
    |P.real {u | S u ∈ A} - Q.real {v | T v ∈ A}| ≤ (c + d + 4) * D := by
  rcases le_total x 1 with h | h
  · have hxD : x ≤ D := hD ▸ le_rpow_sixth hx h hy
    have hcS : P.real {u | S u ∉ K} = 1 - P.real {u | S u ∈ K} := by
      rw [← probReal_compl_eq_one_sub hS]; rfl
    have hcT : Q.real {v | T v ∉ K} = 1 - Q.real {v | T v ∈ K} := by
      rw [← probReal_compl_eq_one_sub hT]; rfl
    refine (abs_measureReal_sub_le_inter (P := P) (Q := Q) (S := S) (T := T) A K).trans ?_
    linarith only [hcS, hcT, (abs_le.mp hK).1, htail, hxD, hA]
  · have hD1 : 1 ≤ D := by
      rw [hD]
      exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le h hy) (by norm_num)
    exact (abs_measureReal_sub_measureReal_le_one _ _ _ _).trans
      (one_le_mul_of_one_le_of_one_le (by linarith) hD1)

omit [IsProbabilityMeasure P] in
private theorem sparseConvex_truncated_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀)
    (hFac : PolytopeFacetCount) (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i))
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {α : ℝ} (ω : Ω) (A : Set (Fin p → ℝ)) (hA : IsSparselyConvex s A)
    (hG : ∀ (a b d : ℝ) (m s : ℕ)
      (v : Matrix (Fin m) (Fin p) ℝ), 0 ≤ a → 0 < b → 0 < m → (m : ℝ) ≤ ((p : ℝ) * n) ^ d →
      (∀ k, (rowSupp v k).card ≤ s) → (∀ k j, |v k j| ≤ 1) →
      (∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', HighDimCLTConvex.linData v X i ω' k ^ 2 ∂P) →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin m → ℝ),
      polySet v c ⊆ A → A ⊆ polySet v (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstExp a b d s * bootRateExp n p Bn α)
    (hDn : 1 / (n : ℝ) ≤ bootRateExp n p Bn α) :
    let K := {w : Fin p → ℝ | ‖w‖ ≤ (p : ℝ) * n ^ 3}
    let c0 := bootSimpleConvexConstExp 0 b 1 s + 8 * s / √b * (√(2 * Real.log 2) + 2)
    let c1 := bootSimpleConvexConstExp 1 b (sparseFacetExponent s) s
    |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A ∩ K}
      - (gaussPi κ).real {y | B *ᵥ y ∈ A ∩ K}| ≤
        (c0 + c1 + ε₀⁻¹) * bootRateExp n p Bn α := by
  dsimp only
  have hp3 := three_le_of_one_le_log hp
  have hp0 : 0 < p := by omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hBn0 : 0 < Bn := by linarith
  set D := bootRateExp n p Bn α with hD
  have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ 1 / n).trans hDn
  set x : Fin n → Fin p → ℝ := fun i => X i ω with hx
  set R : ℝ := p * n ^ 3 with hR
  have hR0 : 0 < R := by positivity
  set cube : Set (Fin p → ℝ) := {w | ‖w‖ ≤ R} with hcube
  -- Proposition 4.1 on the cube
  have hM1v : ∀ {m : ℕ} (v : Matrix (Fin m) (Fin p) ℝ), (∀ k, (rowSupp v k).card ≤ s) →
      (∀ k, ∑ j, v k j ^ 2 = 1) →
      ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', HighDimCLTConvex.linData v X i ω' k ^ 2 ∂P :=
    fun v hsupp hv1 k => hM1 (v k) (hsupp k) (hv1 k)
  set A' := A ∩ cube with hA'
  set c0 := bootSimpleConvexConstExp 0 b 1 s + 8 * s / √b * (√(2 * Real.log 2) + 2) with hc0
  set c1 := bootSimpleConvexConstExp 1 b (sparseFacetExponent s) s with hc1
  have hk0 : 0 ≤ 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) := by positivity
  have hc00 : 0 ≤ c0 := by
    have := le_max_left 1 ((stepC₂ / 2 + stepC₁ + 2) * (43200 * ((1 : ℝ) + 3) ^ 2 * (s : ℝ) ^ 2
      / b) ^ (1 / 3 : ℝ) + 0 / √b * (√(2 * ((1 : ℝ) + 2)) + 2))
    rw [hc0, bootSimpleConvexConstExp]; linarith
  have hc10 : 0 ≤ c1 := by
    rw [hc1, bootSimpleConvexConstExp]; exact zero_le_one.trans (le_max_left _ _)
  have hε₀' : 0 ≤ ε₀⁻¹ := inv_nonneg.2 hε₀.le
  have hA'b : |(gaussPi (Fin n)).real {e | multStat x e ∈ A'}
      - (gaussPi κ).real {y | B *ᵥ y ∈ A'}| ≤ (c0 + c1 + ε₀⁻¹) * D := by
    by_cases ht : 1 / (3 * (2 * s * (p * n ^ 3)) * n) < ε₀
    · rcases sparse_cases hBar hFac hp3 hn hs hA ht with
        ⟨K', hK', J', hJ', hJ's, hcyl', hball', hsub'⟩ |
        ⟨m, v, c, hm0, hmd, hv1, hsupp, hlow, hup⟩
      · have hbdd : ∀ z ∈ A', ∀ j, |z j| ≤ R := fun z hz j =>
          (Real.norm_eq_abs (z j) ▸ norm_le_pi_norm z j).trans hz.2
        have hε : (0 : ℝ) < 1 / n := by positivity
        obtain ⟨u, hu0, hu1, c, hc⟩ :=
          exists_sparse_slab_of_subset hK' hJ' hcyl' hbdd hε hball' hsub'
        have hsJ : (J'.card : ℝ) ≤ s := by exact_mod_cast hJ's
        have hJ0 : (0 : ℝ) < J'.card := by exact_mod_cast hJ'.card_pos
        have hw : 0 < 8 * (s : ℝ) * (1 / n) := by
          have : (0 : ℝ) < s := hJ0.trans_le hsJ
          positivity
        obtain ⟨hus, hsupp, hv1, hslab, hempty⟩ := sparseSlab_facts hu0 hu1 hJ's c hw
        have hup : A' ⊆ polySet (sparseSlabMat u) ![c + 8 * s * (1 / n), -c] := fun z hz =>
          hslab ⟨(hc z hz).1, (hc z hz).2.trans (by gcongr)⟩
        have hM1s := le_secondMoment_linData_sparseSlabMat hus hu1 hM1
        have hU := hG 0 b 1 2 s (sparseSlabMat u) le_rfl hb two_pos (two_le_rpow_one hp hn)
          hsupp hv1 hM1s _ ![c + 8 * s * (1 / n), -c] subset_rfl
          (fun w hw k => by simpa using hw k)
        have hX2 := memLp_two_of_expMoment hX hBn0 hE1i
        have hvar : ∀ k, b ≤ ∑ l, (sparseSlabMat u * B) k l ^ 2 := fun k =>
          (hM1s k).trans_eq (sum_mul_sq_eq_linData B hB hX2 (sparseSlabMat u) k).symm
        have hN := gaussPi_mulVec_mem_polySet_le B (sparseSlabMat u) hb hvar hw.le hempty
        simp only [Nat.cast_ofNat] at hN
        have h := (HighDimFacetBootstrap.abs_measureReal_sub_le_of_subset hup).trans
          (add_le_add hU hN)
        refine h.trans ?_
        have e : 8 * (s : ℝ) * (1 / n) / √b * (√(2 * Real.log 2) + 2)
            = 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) * (1 / n) := by ring
        rw [e]
        have h3 := mul_le_mul_of_nonneg_left hDn hk0
        have h4 : 0 ≤ (c1 + ε₀⁻¹) * D := by positivity
        have e2 : (c0 + c1 + ε₀⁻¹) * D = bootSimpleConvexConstExp 0 b 1 s * D
            + 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) * D + (c1 + ε₀⁻¹) * D := by
          rw [hc0]; ring
        rw [e2]
        linarith
      · have h := hG 1 b (sparseFacetExponent s) m s v zero_le_one hb hm0 hmd hsupp
          (abs_le_one_of_sum_sq hv1) (hM1v v hsupp hv1) A' c hlow hup
        refine h.trans ?_
        have h4 : 0 ≤ (c0 + ε₀⁻¹) * D := by positivity
        have e2 : (c0 + c1 + ε₀⁻¹) * D = c1 * D + (c0 + ε₀⁻¹) * D := by ring
        rw [e2]
        linarith
    · push Not at ht
      have htn := barvinok_t_le hn hp0 hs
      have h1 : 1 ≤ ε₀⁻¹ * D := by
        rw [← inv_mul_cancel₀ hε₀.ne']
        exact mul_le_mul_of_nonneg_left (ht.trans (htn.trans hDn)) hε₀'
      refine (abs_measureReal_sub_measureReal_le_one _ _ _ _).trans (h1.trans ?_)
      have : 0 ≤ (c0 + c1) * D := by positivity
      linarith [show (c0 + c1 + ε₀⁻¹) * D = (c0 + c1) * D + ε₀⁻¹ * D by ring]
  exact hA'b

omit [DecidableEq κ] [IsProbabilityMeasure P] in
private theorem sparse_cube_comparison (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (B : Matrix (Fin p) κ ℝ)
    {Bn α : ℝ} (ω : Ω)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    (hG : ∀ (a b d : ℝ) (m s : ℕ)
      (v : Matrix (Fin m) (Fin p) ℝ), 0 ≤ a → 0 < b → 0 < m → (m : ℝ) ≤ ((p : ℝ) * n) ^ d →
      (∀ k, (rowSupp v k).card ≤ s) → (∀ k j, |v k j| ≤ 1) →
      (∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', HighDimCLTConvex.linData v X i ω' k ^ 2 ∂P) →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin m → ℝ),
      polySet v c ⊆ A → A ⊆ polySet v (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstExp a b d s * bootRateExp n p Bn α)
    {R : ℝ} (hR0 : 0 < R) :
    let cube := {w : Fin p → ℝ | ‖w‖ ≤ R}
    |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ cube}
        - (gaussPi κ).real {y | B *ᵥ y ∈ cube}| ≤
      bootSimpleConvexConstExp 0 b 2 1 * bootRateExp n p Bn α := by
  intro cube
  have hp3 := three_le_of_one_le_log hp
  have hp0 : 0 < p := by omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- Proposition 4.1 on the cube
  have hM1v : ∀ {m : ℕ} (v : Matrix (Fin m) (Fin p) ℝ), (∀ k, (rowSupp v k).card ≤ s) →
      (∀ k, ∑ j, v k j ^ 2 = 1) →
      ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', HighDimCLTConvex.linData v X i ω' k ^ 2 ∂P :=
    fun v hsupp hv1 k => hM1 (v k) (hsupp k) (hv1 k)
  have hmd2 : ((p * 2 : ℕ) : ℝ) ≤ ((p : ℝ) * n) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ p) hn1
    nlinarith [mul_le_mul h h (by positivity) (by positivity)]
  have hcubeb := hG 0 b 2 (p * 2) 1 (cubeMat p) le_rfl hb (by omega) hmd2 cubeMat_rowSupp
    (abs_le_one_of_sum_sq cubeMat_sq)
    (hM1v (cubeMat p) (fun r => (cubeMat_rowSupp r).trans hs) cubeMat_sq) cube (fun _ => R)
    (polySet_cubeMat hR0.le).subset (fun w hw r => by
      have := ((polySet_cubeMat (p := p) hR0.le).symm.subset hw) r
      simpa using this)
  rw [Nat.cast_one] at hcubeb
  exact hcubeb

private lemma sparseBoot_constants {ε₀ b : ℝ} (hε₀ : 0 < ε₀) (hb : 0 < b) (s : ℕ) :
    let c0 := bootSimpleConvexConstExp 0 b 1 s + 8 * s / √b * (√(2 * Real.log 2) + 2)
    let c1 := bootSimpleConvexConstExp 1 b (sparseFacetExponent s) s
    let c2 := bootSimpleConvexConstExp 0 b 2 1
    0 ≤ c0 + c1 + ε₀⁻¹ ∧ 0 ≤ c2 ∧ sparseBootConstExp b s ε₀ = c0 + c1 + ε₀⁻¹ + c2 + 4 := by
  dsimp only
  set c0 := bootSimpleConvexConstExp 0 b 1 s + 8 * s / √b * (√(2 * Real.log 2) + 2) with hc0
  set c1 := bootSimpleConvexConstExp 1 b (sparseFacetExponent s) s with hc1
  set c2 := bootSimpleConvexConstExp 0 b 2 1 with hc2
  have hk0 : 0 ≤ 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) := by positivity
  have hc00 : 0 ≤ c0 := by
    rw [hc0, bootSimpleConvexConstExp]
    exact add_nonneg (zero_le_one.trans (le_max_left _ _)) hk0
  have hc10 : 0 ≤ c1 := by
    rw [hc1, bootSimpleConvexConstExp]; exact zero_le_one.trans (le_max_left _ _)
  have hc20 : 0 ≤ c2 := by
    rw [hc2, bootSimpleConvexConstExp]; exact zero_le_one.trans (le_max_left _ _)
  have hε₀' : 0 ≤ ε₀⁻¹ := inv_nonneg.2 hε₀.le
  have hC : sparseBootConstExp b s ε₀ = c0 + c1 + ε₀⁻¹ + c2 + 4 := by
    rw [sparseBootConstExp, hc0, hc1, hc2]
  exact ⟨add_nonneg (add_nonneg hc00 hc10) hε₀', hc20, hC⟩

omit [DecidableEq κ] in
private lemma measurable_truncation_events (x : Fin n → Fin p → ℝ)
    (B : Matrix (Fin p) κ ℝ) (R : ℝ) :
    MeasurableSet {e : Fin n → ℝ | multStat x e ∈ {w : Fin p → ℝ | ‖w‖ ≤ R}} ∧
    MeasurableSet {y : κ → ℝ | B *ᵥ y ∈ {w : Fin p → ℝ | ‖w‖ ≤ R}} := by
  set cube : Set (Fin p → ℝ) := {w | ‖w‖ ≤ R} with hcube
  -- measurability
  have hSc : Continuous fun e : Fin n → ℝ => multStat x e :=
    by unfold multStat; fun_prop
  have hcl : IsClosed cube := isClosed_le continuous_norm continuous_const
  have hmS : MeasurableSet {e : Fin n → ℝ | multStat x e ∈ cube} :=
    (hcl.preimage hSc).measurableSet
  have hmT : MeasurableSet {y : κ → ℝ | B *ᵥ y ∈ cube} :=
    (hcl.preimage (continuous_mulVec B)).measurableSet
  exact ⟨hmS, hmT⟩

omit [DecidableEq κ] in
private theorem sparseBoot_transfer {ε₀ b : ℝ} (hε₀ : 0 < ε₀) (hb : 0 < b) (s : ℕ)
    {Bn α : ℝ} {D : ℝ} (hDy : 1 ≤ Real.log (p * (n : ℝ)) ^ 5 * Real.log (1 / α) ^ 2)
    (hDe : D = (Bn ^ 2 / n * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2)) ^ (1 / 6 : ℝ))
    (x : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ) (A : Set (Fin p → ℝ)) {R : ℝ}
    (htail : (gaussPi κ).real {y | B *ᵥ y ∉ {w : Fin p → ℝ | ‖w‖ ≤ R}} ≤ 2 * (Bn ^ 2 / n))
    (hcmp : |(gaussPi (Fin n)).real {e | multStat x e ∈ {w : Fin p → ℝ | ‖w‖ ≤ R}}
        - (gaussPi κ).real {y | B *ᵥ y ∈ {w : Fin p → ℝ | ‖w‖ ≤ R}}| ≤
          bootSimpleConvexConstExp 0 b 2 1 * D)
    (hcut : let K := {w : Fin p → ℝ | ‖w‖ ≤ R}
            let c0 := bootSimpleConvexConstExp 0 b 1 s + 8 * s / √b * (√(2 * Real.log 2) + 2)
            let c1 := bootSimpleConvexConstExp 1 b (sparseFacetExponent s) s
            |(gaussPi (Fin n)).real {e | multStat x e ∈ A ∩ K}
              - (gaussPi κ).real {y | B *ᵥ y ∈ A ∩ K}| ≤ (c0 + c1 + ε₀⁻¹) * D) :
    |(gaussPi (Fin n)).real {e | multStat x e ∈ A}
      - (gaussPi κ).real {y | B *ᵥ y ∈ A}| ≤ sparseBootConstExp b s ε₀ * D := by
  let cube := {w : Fin p → ℝ | ‖w‖ ≤ R}
  obtain ⟨hmS, hmT⟩ := measurable_truncation_events x B R
  set c0 := bootSimpleConvexConstExp 0 b 1 s + 8 * s / √b * (√(2 * Real.log 2) + 2) with hc0
  set c1 := bootSimpleConvexConstExp 1 b (sparseFacetExponent s) s with hc1
  set c2 := bootSimpleConvexConstExp 0 b 2 1 with hc2
  obtain ⟨hpos, hc20, hC⟩ := sparseBoot_constants hε₀ hb s
  rw [hC]
  exact transfer_sparse_truncation (gaussPi (Fin n)) (gaussPi κ) (multStat x)
    (fun y => B *ᵥ y) A cube (c := c0 + c1 + ε₀⁻¹) (d := c2)
    (x := Bn ^ 2 / n) (y := Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2) (D := D)
    hpos hc20 (by positivity) hDy hDe hmS hmT htail hcmp hcut

/-- **[CCK17], Proposition 4.2, (14), p. 2321, over the whole class `A^{sp}(s)`** (multiplier
bootstrap, case (E.1)). Let `X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ` with (E.1)
`E e^{|Xᵢⱼ|/Bₙ} ≤ 2`, the `k = 2` part of (M.2) `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²`, `Bₙ ≥ 1`, `log p ≥ 1`,
(M.1'') with `b > 0` and `s ≥ 1`, and `BBᵀ = Σ`. Assume Barvinok's approximation at the threshold
`ε₀ > 0` and `PolytopeFacetCount`. For `α ∈ (0, e⁻¹)` there is a measurable event `G` with
`P(G) ≥ 1 − α` (the event of `HighDimBootstrapConvex.multiplierBootstrap_simpleConvex_of_expMoment`)
on which, for every `s`-sparsely convex `A`,
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C(b, s, ε₀) D_n^{(1)}(α)`, `C = sparseBootConstExp`.

**The conditional-law truncation** ([CCK17], p. 2346, by the conditional Gaussian maximal
inequality on the covariance event) is obtained here from Proposition 4.1 itself: the cube
`{‖w‖ ≤ pn³}` is a polytope with `2p` one-sparse facets, so on `G`,
`P_e(S^{eX} ∉ cube) ≤ P(Bη ∉ cube) + C D_n^{(1)}(α)`, and `P(Bη ∉ cube) ≤ 2Bₙ²/n` by Chebyshev's
inequality (`gaussPi_norm_mulVec_gt_le`). The two cases of `sparse_cases` are Proposition 4.1 for
the thin sparse slab plus Lemma A.1 (as in
`HighDimSparseThin.multiplierBootstrap_noBall_of_expMoment`) and Proposition 4.1 for the sparse
polytope sandwich. -/
theorem multiplierBootstrap_sparseConvex_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀)
    (hFac : PolytopeFacetCount) (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ A : Set (Fin p → ℝ),
      IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ sparseBootConstExp b s ε₀ * bootRateExp n p Bn α := by
  obtain ⟨G, hGm, hPG, hG⟩ :=
    multiplierBootstrap_simpleConvex_of_expMoment hp hX hind h0 B hB hBn hE1i hE1 hM22 hα hαe
  refine ⟨G, hGm, hPG, fun ω hω A hA => ?_⟩
  have hp3 := three_le_of_one_le_log hp
  have hp0 : 0 < p := by omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hL := one_le_log_mul hp hn
  have hℓ := HighDimFacetBootstrap.one_le_log_inv_of_lt hα hαe
  have hBn0 : 0 < Bn := by linarith
  set D := bootRateExp n p Bn α with hD
  have hDy : 1 ≤ Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hℓ)
  have hDe : D = (Bn ^ 2 / n * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2)) ^ (1 / 6 : ℝ) := by
    rw [hD, bootRateExp]; congr 1; ring
  have hD0 : 0 ≤ D := by rw [hD, bootRateExp]; exact Real.rpow_nonneg (by positivity) _
  have hDn : 1 / (n : ℝ) ≤ D := one_div_le_sixth hn0 hn1 hBn hDy hDe
  set x : Fin n → Fin p → ℝ := fun i => X i ω with hx
  set R : ℝ := p * n ^ 3 with hR
  have hR0 : 0 < R := by positivity
  set cube : Set (Fin p → ℝ) := {w | ‖w‖ ≤ R} with hcube
  have htail : (gaussPi κ).real {y | B *ᵥ y ∉ cube} ≤ 2 * (Bn ^ 2 / n) :=
    gaussPi_cube_tail_le hp0 hn hX B hB hBn hE1i hM22
  have hA'b := sparseConvex_truncated_of_expMoment hε₀ hBar hFac hp hX B hB hBn hE1i hb hs hM1
    (α := α) ω A hA (hG ω hω) hDn
  exact sparseBoot_transfer hε₀ hb s hDy hDe x B A (R := R) htail
    (sparse_cube_comparison hp B ω hb hs hM1 (α := α) (Bn := Bn) (hG ω hω) hR0) hA'b

end Prop42

/-! ### Remark 4.2 for Proposition 4.2 -/

section Remark42

open MeasureTheory ProbabilityTheory Real Filter HighDimBootstrap HighDimBootstrapMaximal
  GaussianComparison

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- **[CCK17], Remark 4.2, pp. 2319–2320, for Proposition 4.2 under (E.1), over all of
`A^{sp}(s)`.** On one probability space, let `X^{(n)}₁, …, X^{(n)}ₙ` satisfy, for all large `n`,
the hypotheses of `multiplierBootstrap_sparseConvex_of_expMoment` (fixed `b`, `s`, Barvinok
threshold `ε₀`) with summable levels `αₙ ∈ (0, e⁻¹)` (for instance
`HighDimFacetBootstrap.bootstrapLevel`). Then almost surely, for all large `n`, simultaneously for
every `s`-sparsely convex `A`, `|P_e(S^{eX} ∈ A) − P(B^{(n)}η ∈ A)| ≤ C(b, s, ε₀) D_n^{(1)}(αₙ)`.
This covers both cases of [CCK17]'s proof of Proposition 4.2. -/
theorem multiplierBootstrap_sparseConvex_ae_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀)
    (hFac : PolytopeFacetCount) {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s) {p : ℕ → ℕ}
    (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ) (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ)
    (Bn α : ℕ → ℝ) (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧ 1 ≤ Bn n ∧
      (∀ i j, Integrable (fun ω => rexp (|X n i ω j| / Bn n)) P) ∧
      (∀ i j, ∫ ω, rexp (|X n i ω j| / Bn n) ∂P ≤ 2) ∧
      (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 4 ∂P ≤ Bn n ^ 2) ∧
      (∀ u : Fin (p n) → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
        ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X n i ω) ^ 2 ∂P) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ A : Set (Fin (p n) → ℝ), IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ sparseBootConstExp b s ε₀ * bootRateExp n (p n) (Bn n) (α n) :=
  HighDimFacetBootstrap.ae_eventually_of_summable hsum (h.mono fun _ ⟨hp, hX, hind, h0, hB, hBn,
    hE1i, hE1, hM22, hM1, hα, hαe⟩ =>
      multiplierBootstrap_sparseConvex_of_expMoment hε₀ hBar hFac hp hX hind h0 _ hB hBn hE1i hE1
        hM22 hb
        hs hM1 hα hαe)

end Remark42

/-! ### Non-vacuity -/

section Examples

open MeasureTheory ProbabilityTheory Real HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimCLTConvexTrunc
  GaussianComparison

/-- **A sparsely convex set.** The rectangle `{z : |zⱼ| ≤ cⱼ for all j}` is `1`-sparsely convex
(components `{|zⱼ| ≤ cⱼ}`, `Q = p`). -/
lemma isSparselyConvex_box {p : ℕ} (hp : 0 < p) (c : Fin p → ℝ) :
    IsSparselyConvex 1 {z : Fin p → ℝ | ∀ j, |z j| ≤ c j} := by
  refine ⟨p, fun j => {z | |z j| ≤ c j}, fun j => {j}, hp, fun j => ⟨?_, ?_, by simp⟩, ?_⟩
  · have := convex_box (p := p) {j} (c j)
    simpa using this
  · intro x hx z hz
    show |z j| ≤ c j
    rw [hz j (Finset.mem_singleton_self j)]; exact hx
  · ext z; simp

/-- **A `2`-sparsely convex set that is not a polytope**: the disc cylinder
`{z : z_{j₀}² + z_{j₁}² ≤ r²}` ([CCK17], Example 3.1). -/
lemma isSparselyConvex_disc {p : ℕ} (j₀ j₁ : Fin p) (r : ℝ) :
    IsSparselyConvex 2 {z : Fin p → ℝ | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2} := by
  refine ⟨1, fun _ => {z | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}, fun _ => {j₀, j₁}, one_pos,
    fun _ => ⟨?_, ?_, Finset.card_le_two⟩, by ext z; simp⟩
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    obtain rfl : b = 1 - a := by linarith
    have key : ∀ u v : ℝ, (a * u + (1 - a) * v) ^ 2 ≤ a * u ^ 2 + (1 - a) * v ^ 2 :=
      fun u v => by nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
    have := key (x j₀) (y j₀)
    have := key (x j₁) (y j₁)
    nlinarith
  · intro x hx z hz
    show z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2
    rw [hz j₀ (by simp), hz j₁ (by simp)]; exact hx

end Examples

section RadExamples

open MeasureTheory ProbabilityTheory Real HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimCLTConvexTrunc
  GaussianComparison

variable (n p : ℕ) [NeZero p]

/-- **Non-vacuity of `sparseConvex_sub_le_of_expMoment`.** Rademacher `Xᵢ` against standard Gaussian
`Yᵢ`, `Wᵢ` (`b = 1`, `Bₙ = 2`, `s = 1`) and the rectangle `A = {z : |zⱼ| ≤ cⱼ}`; all hypotheses
except the two cited literature inputs are discharged. -/
theorem radGaussCopy_sparseConvex_of_expMoment (hn : 0 < n) (hp : 1 ≤ Real.log p) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) (c : Fin p → ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 0) ω ∈ {z | ∀ j, |z j| ≤ c j}}
      - (radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 1) ω ∈ {z | ∀ j, |z j| ≤ c j}}|
      ≤ sparseCLTConstExp 1 1 ε₀ * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  exact sparseConvex_sub_le_of_expMoment hε₀ hBar hFac hp hX hY hW hind hG hlawW hX1 hY1 hYY one_pos
      le_rfl
    (le_secondMoment_dotProduct_of_card_le_one hM1) (by norm_num)
      (fun j => (hL j).trans (by norm_num)) hE1i hE1
    (isSparselyConvex_box (Nat.pos_of_ne_zero (NeZero.ne p)) c)

/-- **Non-vacuity of `sparseConvex_sub_le_of_polyMoment_of_two_le`** with `q = 5/2`: the design of
`radGaussCopy_sparseConvex_of_expMoment`. -/
theorem radGaussCopy_sparseConvex_of_polyMoment_of_two_le (hn : 0 < n) (hp : 1 ≤ Real.log p)
    {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) (c : Fin p → ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 0) ω ∈ {z | ∀ j, |z j| ≤ c j}}
      - (radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 1) ω ∈ {z | ∀ j, |z j| ≤ c j}}|
      ≤ sparseCLTConstPoly 1 1 ε₀ * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (5 / 2 : ℝ))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hX, hY, -, -, hG, -, hX3, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hindX, hindY⟩ := radGaussCopy_iIndepFun_XY (p := p) hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_five_halves n p
  exact sparseConvex_sub_le_of_polyMoment_of_two_le hε₀ hBar hFac hp hX hY hindX hindY hG hX1 hY1
      hYY
    one_pos le_rfl (le_secondMoment_dotProduct_of_card_le_one hM1) (by norm_num) hX3
    (fun j => (hL j).trans (by norm_num)) (by norm_num) hE2i hE2
    (isSparselyConvex_box (Nat.pos_of_ne_zero (NeZero.ne p)) c)

omit [NeZero p] in
/-- **Non-vacuity of `multiplierBootstrap_sparseConvex_of_expMoment`.** Rademacher data
(`Σ = B = I`, `b = 1`, `Bₙ = 2`, `s = 1`): on a measurable event of probability at least `1 − α`,
every `1`-sparsely convex set (for instance every rectangle, `isSparselyConvex_box`) satisfies the
bound. -/
theorem radGaussCopy_multiplierBootstrap_sparseConvex_of_expMoment (hn : 0 < n)
    (hp : 1 ≤ Real.log p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) {α : ℝ}
    (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ A : Set (Fin p → ℝ), IsSparselyConvex 1 A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈ A}|
        ≤ sparseBootConstExp 1 1 ε₀ * bootRateExp n p 2 α := by
  obtain ⟨hX, hind, hX1, hB, hM1, -, -, hM22⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  exact multiplierBootstrap_sparseConvex_of_expMoment hε₀ hBar hFac hp hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (1 : ℝ) ≤ 2) hE1i hE1 hM22 one_pos le_rfl
    (le_secondMoment_dotProduct_of_card_le_one hM1) hα hαe

omit [NeZero p] in
/-- **(M.1'') for the Rademacher design, for every `s`.** The coordinates are uncorrelated with
unit variance (`popCov = I`), so `n⁻¹ ∑ᵢ E (uᵀXᵢ)² = ∑ⱼ uⱼ² = 1` for every unit `u`. -/
lemma one_le_secondMoment_dotProduct_radGaussCopyVec (hn : 0 < n) (s : ℕ) :
    ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s → ∑ j, u j ^ 2 = 1 →
      1 ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ radGaussCopyVec n p 0 i ω) ^ 2
        ∂radGaussCopyMeasure n p := by
  intro u _ hu
  obtain ⟨-, -, -, hB, -⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hX2, -, -⟩ := radGaussCopy_extra n p
  have h := HighDimBootstrapConvex.sum_mul_sq_eq_linData (1 : Matrix (Fin p) (Fin p) ℝ) hB hX2
    (Matrix.of fun (_ : Fin 1) j => u j) 0
  have e1 : ∑ l, ((Matrix.of fun (_ : Fin 1) j => u j) * (1 : Matrix (Fin p) (Fin p) ℝ)) 0 l ^ 2
      = ∑ l, u l ^ 2 := by simp
  rw [e1, hu] at h
  exact le_of_eq h

omit [NeZero p] in
/-- **Non-vacuity of `sparseConvex_sub_le_of_expMoment` with `s = 2`.** The Rademacher design of
`radGaussCopy_sparseConvex_of_expMoment` (`b = 1`, `Bₙ = 2`), (M.1'') for `s = 2`
(`one_le_secondMoment_dotProduct_radGaussCopyVec`), and the `2`-sparsely convex disc cylinder
`A = {z : z_{j₀}² + z_{j₁}² ≤ r²}` (`isSparselyConvex_disc`), which is not a polytope. -/
theorem radGaussCopy_sparseConvex_disc_of_expMoment (hn : 0 < n) (hp : 1 ≤ Real.log p) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) (hFac : PolytopeFacetCount) (j₀ j₁ : Fin p)
    (r : ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 0) ω ∈ {z | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}
      - (radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 1) ω ∈ {z | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}|
      ≤ sparseCLTConstExp 1 2 ε₀ * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, -, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  exact sparseConvex_sub_le_of_expMoment hε₀ hBar hFac hp hX hY hW hind hG hlawW hX1 hY1 hYY one_pos
    (by norm_num) (one_le_secondMoment_dotProduct_radGaussCopyVec n p hn 2) (by norm_num)
    (fun j => (hL j).trans (by norm_num)) hE1i hE1 (isSparselyConvex_disc j₀ j₁ r)

end RadExamples

end HighDimSparseAssembly
end EmpiricalProcess
