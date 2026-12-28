/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.SparseFacets

/-!
# Propositions 3.2 and 4.2 of [CCK17] without Barvinok's polytope approximation

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.
* [Bar] A. Barvinok (2014), Thrifty approximations of convex bodies by polytopes, *Int. Math.
  Res. Not. IMRN* 2014(16), 4341–4356 ([CCK17]'s reference [4]).

The proof of Lemma D.1 of [CCK17] (pp. 2338–2339) approximates each component `A_q` of a sparse
representation by a polytope through [Bar], Corollary 1.5(2): `P ⊆ C ⊆ (1 + ε)P` with at most
`(γ √((μ + 1)/ε) log(1/ε))^d` vertices for a convex body `C ⊆ ℝ^d` with `−C ⊆ μC`. In the library
that corollary is the hypothesis `HighDimSparseThin.BarvinokApprox` (used through
`HighDimSparseAssembly.BarvinokAt 1 ε₀`). Only the polynomial size of the facet number matters
for the rates: [CCK17] need `log m ≲ s² log(pn)`, and the library's assembly uses the bound
`m ≤ (pn)^{d(s)}`, `d(s) = HighDimSparseAssembly.sparseFacetExponent s`. That bound already follows
from an elementary grid approximation, which is proved here; the results of
`GaussianApproximation.SparseAssembly` and `HighDimSparseBootstrap` are then restated with no
literature hypothesis.

## Main results

1. **Grid polytope approximation** (`exists_finset_subset_smul_convexHull`): if a convex
   `D ⊆ ℝ^d` contains the Euclidean ball of radius `r > 0` about the origin and lies in the cube
   `{|zⱼ| ≤ R}`, then for every `t > 0` there is a finite `V ⊆ D` with
   `card V ≤ (2R(1 + t)(d + 1)/(tr) + 3)^d` and `D ⊆ (1 + t) conv V` (so `conv V ⊆ D`). `D` need
   not be closed. `V` is the set of points of the lattice `hℤ^d`, `h = tr/((1 + t)(d + 1))`,
   lying in `D`: for `x ∈ D` every corner `c` of the lattice cell containing `x/(1 + t)` is the
   convex combination `c = x/(1 + t) + (t/(1 + t)) e` with `‖e‖₂ ≤ r`, so it lies in `D`.
2. **[CCK17], Lemma D.1, for one component containing a ball** (`component_sandwich_grid`), the
   counterpart of `HighDimSparseAssembly.component_sandwich`: `{v w ≤ c} ⊆ K ⊆ {v w ≤ c + tρ}`
   with `m ≤ (2ρ(1 + t)(card J + 1)/(tε) + 3)^{card(J)²}` unit normals supported in `J`
   (facets from `HighDimSparseFacets.polytopeFacetCount`).
3. **The case selection** (`sparse_dichotomy_grid`, and at [CCK17]'s scales `sparse_cases_grid`),
   the counterparts of `HighDimSparseAssembly.sparse_dichotomy` and `sparse_cases` with the same
   facet bound `m ≤ (pn)^{d(s)}` and no threshold on the precision.
4. **Proposition 3.2**: (12) `sparseConvex_sub_le_of_expMoment`; (13)
   `sparseConvex_sub_le_of_polyMoment_of_two_le` and `sparseConvex_sub_le_of_polyMoment`.
   **Proposition 4.2**: (14) `multiplierBootstrap_sparseConvex_of_expMoment`; (15)
   `multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le` and
   `multiplierBootstrap_sparseConvex_of_polyMoment`.
   **Remark 4.2**: `multiplierBootstrap_sparseConvex_ae_of_expMoment`,
   `multiplierBootstrap_sparseConvex_ae_of_polyMoment`. Each is the theorem of the same name in
   `GaussianApproximation.SparseAssembly` or `HighDimSparseBootstrap` without the hypotheses
   `BarvinokAt 1 ε₀` and `PolytopeFacetCount`, for every `ε₀ > 0`, with the same constant
   (`sparseCLTConstExp b s ε₀` and so on); its proof is that theorem's with the case selection
   `sparse_cases_grid`. Letting `ε₀ → ∞` gives (12) with the `ε₀`-free constant
   `sparseCLTConstExpGrid b s` (`sparseConvex_sub_le_grid_of_expMoment`).
5. **Non-vacuity** (every hypothesis discharged): `cube_exists_finset_subset_smul_convexHull`;
   Rademacher designs `radGaussCopy_sparseConvex_of_expMoment` (rectangles, `s = 1`),
   `radGaussCopy_sparseConvex_disc_of_expMoment` (disc cylinders, `s = 2`, not polytopes) and
   `radGaussCopy_multiplierBootstrap_sparseConvex_of_polyMoment` (`s = 1`, `q = 4`).

## Deviations from [CCK17]

* **Grid in place of [Bar], Corollary 1.5(2).** The grid uses the inradius `ε` and the
  circumradius `ρ` of the component (both available after the truncation and the ball selection
  of the library's assembly) instead of the affine invariant `μ`, and has order `(ρ/(tε))^d`
  vertices instead of order `(√(μ/t) log(1/t))^d`. At [CCK17]'s scales the facet count still
  satisfies `m ≤ (pn)^{d(s)}` with the same `d(s)` (the base is at most `108 s³p²n⁸` instead of
  `36 s²p²n⁸`).
* **Constants.** The constants `sparseCLTConstExp b s ε₀` and the others contain the term `ε₀⁻¹`
  from the threshold of [Bar]; here `ε₀ > 0` is arbitrary, so the bounds hold for every `ε₀ > 0`.
* Other hypotheses and deviations (truncation, compact components, (M.1''), `Bₙ ≥ 1`,
  `log p ≥ 1`) are those of `GaussianApproximation.SparseAssembly` and `HighDimSparseBootstrap`.

## Not formalized

* [Bar], Corollary 1.5(2) itself (`HighDimSparseThin.BarvinokApprox`) is not proved: the grid
  bound depends on `ρ/ε`, not on the affine invariant `μ`, and its order in `1/t` is `t^{−d}`
  rather than `t^{−d/2}` up to logarithms. `HighDimSparseThin.exists_component_approx` assumes
  `BarvinokApprox` and `PolytopeFacetCount`, and `HighDimSparseFacets.exists_component_approx`
  assumes `BarvinokApprox` alone; the existence part of Lemma D.1 in a form depending on the
  component only through `μ` (facet bound of order `(s²μ/ε)^{s²}`), with no literature
  hypothesis, is `HighDimSparseLinearGrid.exists_component_approx`.
-/

namespace EmpiricalProcess
namespace HighDimSparseGrid

open Set Finset
open scoped Pointwise

section Grid

variable {ι : Type*} [Fintype ι]

/-- **Grid polytope approximation.** Let `D ⊆ ℝ^ι` (`card ι = d`) be convex, contain the
closed Euclidean ball `{∑ⱼ zⱼ² ≤ r²}`, `r > 0`, and satisfy `|zⱼ| ≤ R` on `D`. For every `t > 0`
there is a finite `V ⊆ D` with `card V ≤ (2R(1 + t)(d + 1)/(tr) + 3)^d` and
`D ⊆ (1 + t) conv V`. `V` is the set of points of the grid `hℤ^ι`, `h = tr/((1 + t)(d + 1))`,
lying in `D`. -/
theorem exists_finset_subset_smul_convexHull {D : Set (ι → ℝ)} (hD : Convex ℝ D)
    {r R t : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (ht : 0 < t)
    (hball : ∀ z : ι → ℝ, ∑ j, z j ^ 2 ≤ r ^ 2 → z ∈ D)
    (hbound : ∀ z ∈ D, ∀ j, |z j| ≤ R) :
    ∃ V : Finset (ι → ℝ),
      (V.card : ℝ) ≤ (2 * R * (1 + t) * (Fintype.card ι + 1) / (t * r) + 3) ^ Fintype.card ι ∧
      (V : Set (ι → ℝ)) ⊆ D ∧ D ⊆ (1 + t) • convexHull ℝ (V : Set (ι → ℝ)) := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set h : ℝ := t * r / ((1 + t) * (d + 1)) with hh
  have hh0 : 0 < h := by positivity
  set N : ℕ := ⌈R / h⌉₊ with hN
  set S : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N with hS
  set V : Finset (ι → ℝ) :=
    (S.filter fun k => (fun j => h * (k j : ℝ)) ∈ D).image fun k j => h * (k j : ℝ) with hV
  refine ⟨V, ?_, ?_, ?_⟩
  · -- the count
    have h1 : V.card ≤ S.card := (Finset.card_image_le).trans (Finset.card_filter_le _ _)
    have h2 : S.card = (2 * N + 1) ^ Fintype.card ι := by
      rw [hS, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
      congr 1
      omega
    have h3 : ((2 * N + 1 : ℕ) : ℝ) ≤ 2 * R * (1 + t) * (d + 1) / (t * r) + 3 := by
      have hc : (N : ℝ) < R / h + 1 := Nat.ceil_lt_add_one (by positivity)
      have e : R / h = R * (1 + t) * (d + 1) / (t * r) := by
        rw [hh]; field_simp
      push_cast
      have : 2 * R * (1 + t) * (d + 1) / (t * r) = 2 * (R / h) := by
        rw [e]; ring
      rw [this]; linarith
    calc (V.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h1
      _ = ((2 * N + 1 : ℕ) : ℝ) ^ Fintype.card ι := by rw [h2]; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hk).2
  · intro x hx
    have ht1 : (0 : ℝ) < 1 + t := by linarith
    set y : ι → ℝ := (1 + t)⁻¹ • x with hy
    set k : ι → ℤ := fun j => ⌊y j / h⌋ with hk
    set T : Set (ι → ℝ) := Set.pi univ fun j => {h * (k j : ℝ), h * ((k j : ℝ) + 1)} with hT
    -- every corner lies in `D`
    have hcorner : ∀ c ∈ T, c ∈ D := by
      intro c hc
      have hcy : ∀ j, |c j - y j| ≤ h := by
        intro j
        have hfl1 : (k j : ℝ) ≤ y j / h := Int.floor_le _
        have hfl2 : y j / h < k j + 1 := Int.lt_floor_add_one _
        have e1 : h * (k j : ℝ) ≤ y j := by
          have := mul_le_mul_of_nonneg_left hfl1 hh0.le
          rwa [mul_div_cancel₀ _ hh0.ne'] at this
        have e2 : y j ≤ h * ((k j : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left hfl2.le hh0.le
          rwa [mul_div_cancel₀ _ hh0.ne'] at this
        rcases hc j (Set.mem_univ j) with h' | h'
        · rw [h', abs_le]; constructor <;> nlinarith
        · rw [h', abs_le]; constructor <;> nlinarith
      set e : ι → ℝ := ((1 + t) / t) • (c - y) with he
      have heD : e ∈ D := by
        refine hball e ?_
        have hej : ∀ j, e j ^ 2 ≤ (r / (d + 1)) ^ 2 := by
          intro j
          have : |e j| ≤ r / (d + 1) := by
            rw [he, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
            calc (1 + t) / t * |(c - y) j| ≤ (1 + t) / t * h :=
                  mul_le_mul_of_nonneg_left (hcy j) (by positivity)
              _ = r / (d + 1) := by rw [hh]; field_simp
          have h0 : 0 ≤ r / (d + 1) := by positivity
          nlinarith [abs_nonneg (e j), sq_abs (e j)]
        calc ∑ j, e j ^ 2 ≤ ∑ _j : ι, (r / (d + 1)) ^ 2 := Finset.sum_le_sum fun j _ => hej j
          _ = d * (r / (d + 1)) ^ 2 := by simp [hd]
          _ ≤ r ^ 2 := by
              rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
              nlinarith [sq_nonneg r, sq_nonneg d]
      have hc' : c = (1 + t)⁻¹ • x + (t / (1 + t)) • e := by
        rw [he, smul_smul, hy]
        have : t / (1 + t) * ((1 + t) / t) = 1 := by field_simp
        rw [this, one_smul]; abel
      rw [hc']
      refine hD hx heD (by positivity) (by positivity) ?_
      field_simp
    -- corners are grid points of `V`
    have hTV : T ⊆ (V : Set (ι → ℝ)) := by
      intro c hc
      have hcD := hcorner c hc
      set m : ι → ℤ := fun j => if c j = h * (k j : ℝ) then k j else k j + 1 with hm
      have hmc : (fun j => h * (m j : ℝ)) = c := by
        funext j
        simp only [hm]
        split_ifs with h'
        · exact h'.symm
        · rcases hc j (Set.mem_univ j) with h'' | h''
          · exact absurd h'' h'
          · rw [h'']; push_cast; ring
      have hmS : m ∈ S := by
        rw [hS, Fintype.mem_piFinset]
        intro j
        have hcj : |h * (m j : ℝ)| ≤ R := by
          have := hbound c hcD j
          rwa [← hmc] at this
        have hmj : |(m j : ℝ)| ≤ N := by
          rw [abs_mul, abs_of_pos hh0] at hcj
          calc |(m j : ℝ)| ≤ R / h := by rw [le_div_iff₀ hh0]; linarith
            _ ≤ N := Nat.le_ceil _
        rw [Finset.mem_Icc]
        have := abs_le.1 hmj
        constructor
        · have : (-(N : ℝ)) ≤ (m j : ℝ) := this.1
          exact_mod_cast this
        · exact_mod_cast this.2
      rw [Finset.mem_coe, hV, Finset.mem_image]
      exact ⟨m, Finset.mem_filter.2 ⟨hmS, by rw [hmc]; exact hcD⟩, hmc⟩
    have hyT : y ∈ convexHull ℝ T := by
      rw [hT, convexHull_pi]
      intro j _
      show y j ∈ convexHull ℝ {h * (k j : ℝ), h * ((k j : ℝ) + 1)}
      rw [convexHull_pair, segment_eq_Icc (by nlinarith)]
      have hfl1 : (k j : ℝ) ≤ y j / h := Int.floor_le _
      have hfl2 : y j / h < k j + 1 := Int.lt_floor_add_one _
      constructor
      · have := mul_le_mul_of_nonneg_left hfl1 hh0.le
        rwa [mul_div_cancel₀ _ hh0.ne'] at this
      · have := mul_le_mul_of_nonneg_left hfl2.le hh0.le
        rwa [mul_div_cancel₀ _ hh0.ne'] at this
    refine ⟨y, convexHull_mono hTV hyT, ?_⟩
    show (1 + t) • ((1 + t)⁻¹ • x) = x
    exact smul_inv_smul₀ ht1.ne' x

end Grid

open HighDimSparseThin HighDimCLTConvex HighDimFacetBootstrap HighDimSparseAssembly
open scoped Matrix

section Component

variable {p : ℕ}

/-- **[CCK17], Lemma D.1, for one component containing a ball, with a grid polytope.** Let
`K ⊆ ℝᵖ` be convex, depend only on the coordinates in `J`, satisfy `|zⱼ| ≤ R` for `z ∈ K`,
`j ∈ J`, and contain the closed Euclidean ball of radius `ε > 0` centered at `y`. For `t > 0` and
`ρ ≥ ε` with `4 card(J) R² ≤ ρ²` there is a polytope `{v w ≤ c}` with
`m ≤ (2ρ(1 + t)(card J + 1)/(tε) + 3)^{card(J)²}` unit normals supported in `J` such that
`{v w ≤ c} ⊆ K ⊆ {v w ≤ c + tρ}`. `K` need not be closed. The counterpart of
`HighDimSparseAssembly.component_sandwich`, with `exists_finset_subset_smul_convexHull` in place
of [Bar], Corollary 1.5(2). -/
theorem component_sandwich_grid {K : Set (Fin p → ℝ)} (hK : Convex ℝ K) {J : Finset (Fin p)}
    (hcyl : IsCylinder J K) {R : ℝ} (hbox : ∀ z ∈ K, ∀ j ∈ J, |z j| ≤ R) {ε ρ t : ℝ}
    (hε : 0 < ε) (hερ : ε ≤ ρ) (hρ : 4 * J.card * R ^ 2 ≤ ρ ^ 2) (ht : 0 < t)
    {y : Fin p → ℝ} (hball : euclidBall y ε ⊆ K) :
    ∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ),
      (m : ℝ) ≤ (2 * ρ * (1 + t) * (J.card + 1) / (t * ε) + 3) ^ (J.card * J.card) ∧
      (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k j, j ∉ J → v k j = 0) ∧
      polySet v c ⊆ K ∧ K ⊆ polySet v (fun k => c k + t * ρ) := by
  have hρ0 : 0 < ρ := hε.trans_le hερ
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
  have hCabs : ∀ z' ∈ C, ∀ j, |z' j| ≤ ρ := fun z' hz' j =>
    abs_le_of_sq_le_sq (hb := hρ0.le) ((Finset.single_le_sum (f := fun j => z' j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans (hboundC z' hz'))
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
  have hcardJ : Fintype.card J = J.card := Fintype.card_coe J
  obtain ⟨V, hVcard, hVC, hCV⟩ := exists_finset_subset_smul_convexHull hCconv hε hρ0.le ht
    hballC hCabs
  rw [hcardJ] at hVcard
  have hconvV : convexHull ℝ (V : Set (J → ℝ)) ⊆ C := convexHull_min hVC hCconv
  have ht1 : (1 + t) ≠ 0 := by positivity
  have hint : (interior (convexHull ℝ (V : Set (J → ℝ)))).Nonempty := by
    have h1 : interior C ⊆ (1 + t) • interior (convexHull ℝ (V : Set (J → ℝ))) := by
      rw [← interior_smul₀ ht1]; exact interior_mono hCV
    obtain ⟨z, hz, -⟩ := h1 h0C
    exact ⟨z, hz⟩
  obtain ⟨m, v', c, hm, hv'1, hhull⟩ := HighDimSparseFacets.polytopeFacetCount J V hint
  let v : Matrix (Fin m) (Fin p) ℝ := fun k j => if h : j ∈ J then v' k ⟨j, h⟩ else 0
  have hv : ∀ z k, (v *ᵥ z) k = (v' *ᵥ resJ J z) k := fun z k => by
    simp only [Matrix.mulVec, dotProduct, resJ_apply]
    rw [← sum_dite_mem_eq J (fun j => v' k j * z j)]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [v, h]
  have hv0 : ∀ k j, j ∉ J → v k j = 0 := fun k j hj => by simp [v, hj]
  have hv1 : ∀ k, ∑ j, v k j ^ 2 = 1 := fun k => by
    rw [← hv'1 k, ← sum_dite_mem_eq J (fun j => v' k j ^ 2)]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [v, h]
  have hpoly : ∀ z, z ∈ polySet v c ↔ resJ J z ∈ convexHull ℝ (V : Set (J → ℝ)) :=
    fun z => by
      rw [hhull]
      simp only [polySet, mem_ofPred_eq, hv]
  refine ⟨m, v, fun k => c k + (v *ᵥ y) k, ?_, hv1, hv0, fun w hw => ?_, fun w hw k => ?_⟩
  · rw [Fintype.card_coe] at hm
    calc (m : ℝ) ≤ (V.card : ℝ) ^ J.card := by exact_mod_cast hm
      _ ≤ ((2 * ρ * (1 + t) * (J.card + 1) / (t * ε) + 3) ^ J.card) ^ J.card :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hVcard _
      _ = _ := (pow_mul _ _ _).symm
  · have h : w - y ∈ polySet v c := fun k => by
      rw [Matrix.mulVec_sub, Pi.sub_apply]; linarith [hw k]
    obtain ⟨x, hx, hxz⟩ := hconvV ((hpoly _).1 h)
    have h2 : w - y ∈ K' := hK'cyl x hx (w - y) fun j hj => by
      have := congrFun hxz ⟨j, hj⟩
      simpa [resJ_apply] using this.symm
    have h3 : y + (w - y) ∈ K := h2
    simpa using h3
  · have hz : w - y ∈ K' := by show y + (w - y) ∈ K; simpa using hw
    obtain ⟨u, hu, hzu⟩ := hCV (show resJ J (w - y) ∈ C from ⟨w - y, hz, rfl⟩)
    have hu' : extJ J u ∈ polySet v c := (hpoly _).2 (by rw [resJ_extJ]; exact hu)
    have hle1 : (v *ᵥ extJ J u) k ≤ c k := hu' k
    have hle2 : (v *ᵥ extJ J u) k ≤ ρ :=
      mulVec_le_of_sq_le v k (hv1 k) hρ0.le
        (by rw [sum_extJ_sq]; exact hboundC u (hconvV hu))
    have hvz : (v *ᵥ (w - y)) k = (1 + t) * (v *ᵥ extJ J u) k := by
      rw [hv, hv, resJ_extJ, ← hzu]
      show (v' *ᵥ ((1 + t) • u)) k = _
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have : (v *ᵥ (w - y)) k ≤ c k + t * ρ := by
      rw [hvz]; nlinarith
    rw [Matrix.mulVec_sub, Pi.sub_apply] at this
    linarith

end Component

/-! ### The case selection -/

section Dichotomy

variable {p : ℕ}

/-- **The case selection of [CCK17]'s proof of Proposition 3.2, with grid polytopes.**
`HighDimSparseAssembly.sparse_dichotomy` without its literature hypotheses and threshold: for
`A = ⋂ᵢ Kᵢ` (`Kᵢ` convex, depending on the coordinates in `Jᵢ`, `card Jᵢ ≤ s`, `s ≥ 1`),
`A' = A ∩ {‖w‖ ≤ R}`, `t > 0`, `ε ≤ ρ` and `4sR² ≤ ρ²`, either `A'` lies in a convex `K'`
depending on at most `s` coordinates and containing no Euclidean ball of radius `ε`, or
`{v w ≤ c} ⊆ A' ⊆ {v w ≤ c + 3tρ}` for a polytope with
`1 ≤ m ≤ card(ι) (2ρ(1 + t)(s + 1)/(tε) + 3)^{s²} + 2p` unit normals with at most `s` nonzero
entries. -/
theorem sparse_dichotomy_grid (hp : 0 < p) {s : ℕ} (hs : 1 ≤ s) {ι : Type*} [Fintype ι]
    (K : ι → Set (Fin p → ℝ))
    (J : ι → Finset (Fin p)) (hK : ∀ i, Convex ℝ (K i)) (hcyl : ∀ i, IsCylinder (J i) (K i))
    (hJs : ∀ i, (J i).card ≤ s) {R ε ρ t : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (hρ : 4 * s * R ^ 2 ≤ ρ ^ 2) (ht : 0 < t) :
    (∃ K' : Set (Fin p → ℝ), Convex ℝ K' ∧ ∃ J' : Finset (Fin p), J'.Nonempty ∧
      J'.card ≤ s ∧ IsCylinder J' K' ∧ (∀ y, ¬ euclidBall y ε ⊆ K') ∧
      (⋂ i, K i) ∩ {w | ‖w‖ ≤ R} ⊆ K') ∨
    (∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ), 0 < m ∧
      (m : ℝ) ≤ Fintype.card ι * (2 * ρ * (1 + t) * (s + 1) / (t * ε) + 3) ^ (s * s)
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
      component_sandwich_grid (hK''c i) (hK''cyl i) (fun z hz j hj => hz.2 j hj) hε hερ
        (hρ' i) ht (hy i)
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
    · have hρ0 : 0 < ρ := hε.trans_le hερ
      have hbase1 : (1 : ℝ) ≤ 2 * ρ * (1 + t) * (s + 1) / (t * ε) + 3 := by
        have : 0 ≤ 2 * ρ * (1 + t) * (s + 1) / (t * ε) := by positivity
        linarith
      have hmi : ∀ i, (m i : ℝ) ≤ (2 * ρ * (1 + t) * (s + 1) / (t * ε) + 3) ^ (s * s) :=
        fun i => by
          refine (hm i).trans ?_
          have hJi : ((J i).card : ℝ) ≤ s := by exact_mod_cast hJs i
          have hb : 2 * ρ * (1 + t) * ((J i).card + 1) / (t * ε) + 3
              ≤ 2 * ρ * (1 + t) * (s + 1) / (t * ε) + 3 := by
            gcongr
          exact (pow_le_pow_left₀ (by positivity) hb _).trans
            (pow_le_pow_right₀ hbase1 (Nat.mul_le_mul (hJs i) (hJs i)))
      simp only [T, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod]
      push_cast
      have : ∑ i, (m i : ℝ) ≤ ∑ _i : ι, (2 * ρ * (1 + t) * (s + 1) / (t * ε) + 3)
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
      · have h1 := hsup i (hA'K'' i hw) k
        have h2 : 0 ≤ t * ρ := by have := hε.trans_le hερ; positivity
        have h3 : (v i *ᵥ w) k = v i k ⬝ᵥ w := rfl
        simp only [Cv, V] at h1 ⊢
        linarith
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

section Cases

variable {p n : ℕ}

/-- `108 s³ ≤ 9^{s + 2}` for `s ≥ 1`. -/
private lemma grid_const_le (s : ℕ) (hs : 1 ≤ s) : 108 * s ^ 3 ≤ 9 ^ (s + 2) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (2 * k) ^ 3 = 8 * k ^ 3 := by ring
    calc 108 * (k + 1) ^ 3 ≤ 108 * (8 * k ^ 3) := Nat.mul_le_mul_left _ (h2 ▸ h1)
      _ = 8 * (108 * k ^ 3) := by ring
      _ ≤ 8 * 9 ^ (k + 2) := Nat.mul_le_mul_left _ ih
      _ ≤ 9 * 9 ^ (k + 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 9 ^ (k + 1 + 2) := by ring

/-- `2ρ(1 + t)(s + 1)/(tε) + 3 ≤ 27 s (ρn)²` at `ε = 1/n`, `t = 1/(3ρn)`, `ρn ≥ 1`, `s ≥ 1`. -/
private lemma grid_base_le {ρ n s : ℝ} (hn : 0 < n) (hρn : 1 ≤ ρ * n) (hs : 1 ≤ s) :
    2 * ρ * (1 + 1 / (3 * ρ * n)) * (s + 1) / (1 / (3 * ρ * n) * (1 / n)) + 3
      ≤ 27 * s * (ρ * n) ^ 2 := by
  have hρ : 0 < ρ := by
    by_contra h; push Not at h; nlinarith
  have e : 2 * ρ * (1 + 1 / (3 * ρ * n)) * (s + 1) / (1 / (3 * ρ * n) * (1 / n))
      = 6 * (ρ * n) ^ 2 * (s + 1) + 2 * (ρ * n) * (s + 1) := by
    field_simp; ring
  rw [e]
  set X := ρ * n with hX
  have hX2 : X ≤ X ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ X ^ 2),
    mul_le_mul_of_nonneg_left hX2 (by linarith : (0 : ℝ) ≤ s + 1)]

/-- **The facet count for grid polytopes.** As `HighDimSparseAssembly.facet_count_le`, for a base
`≤ 108 s³ p² n⁸`. -/
lemma facet_count_le_grid {p n s N : ℕ} (hp : 3 ≤ p) (hn : 0 < n) (hs : 1 ≤ s)
    (hN : N ≤ (s + 1) * p ^ s) {base m : ℝ}
    (hbase : base ≤ 108 * (s : ℝ) ^ 3 * (p : ℝ) ^ 2 * (n : ℝ) ^ 8)
    (hm : m ≤ N * max 1 base ^ (s * s) + 2 * p) :
    m ≤ ((p : ℝ) * n) ^ (sparseFacetExponent s : ℝ) := by
  set X : ℝ := (p : ℝ) * n with hX
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpX : (p : ℝ) ≤ X := by rw [hX]; nlinarith
  have hnX : (n : ℝ) ≤ X := by rw [hX]; nlinarith
  have hX3 : 3 ≤ X := hp3.trans hpX
  have hX1 : 1 ≤ X := by linarith
  have h3s : (3 : ℝ) ^ s ≤ X ^ s := pow_le_pow_left₀ (by norm_num) hX3 s
  have hsX : (s : ℝ) + 1 ≤ X ^ s := by
    have : ((s + 1 : ℕ) : ℝ) ≤ ((3 ^ s : ℕ) : ℝ) := by exact_mod_cast succ_le_three_pow s
    push_cast at this; linarith
  have hpn : (p : ℝ) ^ 2 * (n : ℝ) ^ 8 ≤ X ^ 10 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p) hpX 2
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnX 8
    calc (p : ℝ) ^ 2 * (n : ℝ) ^ 8 ≤ X ^ 2 * X ^ 8 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = X ^ 10 := by ring
  have hb : max 1 base ≤ X ^ (2 * s + 14) := by
    refine max_le (one_le_pow₀ hX1) (hbase.trans ?_)
    have h108 : 108 * (s : ℝ) ^ 3 ≤ X ^ (2 * s + 4) := by
      have h1 : ((108 * s ^ 3 : ℕ) : ℝ) ≤ ((9 ^ (s + 2) : ℕ) : ℝ) := by
        exact_mod_cast grid_const_le s hs
      have h2 : (9 : ℝ) ^ (s + 2) = 3 ^ (2 * s + 4) := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]; ring_nf
      push_cast at h1
      rw [h2] at h1
      exact h1.trans (pow_le_pow_left₀ (by norm_num) hX3 _)
    calc 108 * (s : ℝ) ^ 3 * (p : ℝ) ^ 2 * (n : ℝ) ^ 8
        = (108 * (s : ℝ) ^ 3) * ((p : ℝ) ^ 2 * (n : ℝ) ^ 8) := by ring
      _ ≤ X ^ (2 * s + 4) * X ^ 10 := mul_le_mul h108 hpn (by positivity) (by positivity)
      _ = X ^ (2 * s + 14) := by rw [← pow_add]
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


/-- **The case selection at the scales of the proof, with grid polytopes.**
`HighDimSparseAssembly.sparse_cases` without its literature hypotheses and threshold: for
`p ≥ 3`, `n ≥ 1`, `s ≥ 1` and an `s`-sparsely convex `A`, either `A ∩ {‖w‖ ≤ pn³}` lies in a
convex `K'` depending on at most `s` coordinates and containing no Euclidean ball of radius
`1/n`, or `{v w ≤ c} ⊆ A ∩ {‖w‖ ≤ pn³} ⊆ {v w ≤ c + 1/n}` for a polytope with
`1 ≤ m ≤ (pn)^{d(s)}` unit normals with at most `s` nonzero entries, `d(s) = sparseFacetExponent s`.
-/
theorem sparse_cases_grid (hp : 3 ≤ p) (hn : 0 < n) {s : ℕ} (hs : 1 ≤ s)
    {A : Set (Fin p → ℝ)} (hA : IsSparselyConvex s A) :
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
  have hερ : 1 / (n : ℝ) ≤ ρ := (div_le_one hn0 |>.2 hn1).trans hρ1
  have hρ2 : 4 * s * R ^ 2 ≤ ρ ^ 2 := by
    rw [hρ]; nlinarith [sq_nonneg R, mul_nonneg (sq_nonneg R) (by linarith : (0 : ℝ) ≤ s - 1)]
  rcases sparse_dichotomy_grid hp0 hs (fun S : T => K S) (fun S : T => (S : Finset (Fin p)))
    (fun S => (hK S).1) (fun S => (hK S).2) (fun S => hTs S S.2) (by positivity)
    (by positivity : (0 : ℝ) < 1 / n) hερ hρ2 ht0 with h | h
  · left; exact h
  · right
    obtain ⟨m, v, c, hm0, hm, hv1, hsupp, hlow, hup⟩ := h
    have hδ : 3 * (1 / (3 * ρ * n)) * ρ = 1 / n := by field_simp
    have hb1 : (1 : ℝ) ≤ 2 * ρ * (1 + 1 / (3 * ρ * n)) * (s + 1) / (1 / (3 * ρ * n) * (1 / n))
        + 3 := by
      have : 0 ≤ 2 * ρ * (1 + 1 / (3 * ρ * n)) * (s + 1) / (1 / (3 * ρ * n) * (1 / n)) := by
        positivity
      linarith
    rw [← max_eq_right hb1] at hm
    refine ⟨m, v, c, hm0, facet_count_le_grid hp hn hs hcard ?_ hm, hv1, hsupp, hlow, ?_⟩
    · refine (grid_base_le hn0 hρn hs1).trans (le_of_eq ?_)
      rw [hρ, hR]; ring
    · simpa only [hδ] using hup


end Cases

/-! ### Proposition 3.2 of [CCK17] without the literature inputs -/

section Prop32

open MeasureTheory ProbabilityTheory Real HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimCLTConvexTrunc

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

/-- **[CCK17], Proposition 3.2, (12), for every `A ∈ A^{sp}(s)`, with no literature
input.** `HighDimSparseAssembly.sparseConvex_sub_le_of_expMoment` without `BarvinokAt 1 ε₀` and
`PolytopeFacetCount`, for every `ε₀ > 0` (the constant `sparseCLTConstExp b s ε₀`); the proof is
that theorem's with the case selection `sparse_cases_grid`. -/
theorem sparseConvex_sub_le_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hp : 1 ≤ Real.log p)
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
    · rcases sparse_cases_grid hp3 hn hs hA with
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

/-- **[CCK17], Proposition 3.2, (13), for `q ≥ 2` and every
`A ∈ A^{sp}(s)`, with no literature input.**
`HighDimSparseAssembly.sparseConvex_sub_le_of_polyMoment_of_two_le`
without `BarvinokAt 1 ε₀` and `PolytopeFacetCount`, for every `ε₀ > 0`. -/
theorem sparseConvex_sub_le_of_polyMoment_of_two_le {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hp : 1 ≤ Real.log p)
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
    · rcases sparse_cases_grid hp3 hn hs hA with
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

/-- **[CCK17], Proposition 3.2, (13), for `q > 0` and every `A ∈ A^{sp}(s)`, with no
literature input.** `HighDimSparseAssembly.sparseConvex_sub_le_of_polyMoment` without
`BarvinokAt 1 ε₀` and `PolytopeFacetCount`, for every `ε₀ > 0`. -/
theorem sparseConvex_sub_le_of_polyMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hp : 1 ≤ Real.log p)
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
  · exact HighDimSparseGrid.sparseConvex_sub_le_of_polyMoment_of_two_le hε₀ hp hX hY hindX hindY hG
      hX1 hY1 hYY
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

/-- The constant of (12) without Barvinok's threshold: `sparseCLTConstExp b s ε₀ − ε₀⁻¹`. -/
noncomputable def sparseCLTConstExpGrid (b : ℝ) (s : ℕ) : ℝ :=
  simpleConvexConstExp 0 b 1 * s + 8 * s / √b * (√(2 * Real.log 2) + 2)
    + simpleConvexConstExp 1 b (sparseFacetExponent s) * s + 6

lemma sparseCLTConstExp_eq_grid (b : ℝ) (s : ℕ) (ε₀ : ℝ) :
    sparseCLTConstExp b s ε₀ = sparseCLTConstExpGrid b s + ε₀⁻¹ := by
  unfold sparseCLTConstExp sparseCLTConstExpGrid; ring

/-- **[CCK17], Proposition 3.2, (12), with a constant free of `ε₀`.** Under the hypotheses of
`sparseConvex_sub_le_of_expMoment`,
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ sparseCLTConstExpGrid b s · D_n^{(1)}`: the bound of
`sparseConvex_sub_le_of_expMoment` holds for every `ε₀ > 0`, and `ε₀ → ∞` removes the term
`ε₀⁻¹ D_n^{(1)}`. -/
theorem sparseConvex_sub_le_grid_of_expMoment (hp : 1 ≤ Real.log p)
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
      ≤ sparseCLTConstExpGrid b s * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  set D := (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) with hD
  have hL : 0 ≤ Real.log (p * n) := by
    have := Real.log_natCast_nonneg (p * n)
    push_cast at this
    exact this
  have hD0 : 0 ≤ D := Real.rpow_nonneg
    (div_nonneg (mul_nonneg (sq_nonneg B) (pow_nonneg hL 7)) (Nat.cast_nonneg n)) _
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hε : 0 < (D + 1) / δ := by positivity
  have h :=
      HighDimSparseGrid.sparseConvex_sub_le_of_expMoment hε hp hX hY hW hind hG hlawW hX1 hY1 hYY
    hb hs hM1 hB hM2 hE1i hE1 hA
  rw [sparseCLTConstExp_eq_grid, inv_div, add_mul] at h
  have : δ / (D + 1) * D ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Prop32

/-! ### Proposition 4.2 of [CCK17] without the literature inputs -/

section Prop42

open MeasureTheory ProbabilityTheory Real HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimBootstrapConvex
  GaussianComparison GaussianComparisonMax HighDimSparseBootstrap
open scoped ENNReal

variable {p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

/-- **[CCK17], Proposition 4.2, (14), for every `A ∈ A^{sp}(s)`, with
no literature input.** `HighDimSparseAssembly.multiplierBootstrap_sparseConvex_of_expMoment` without
`BarvinokAt 1 ε₀` and `PolytopeFacetCount`, for every `ε₀ > 0`. -/
theorem multiplierBootstrap_sparseConvex_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hp : 1 ≤ Real.log p)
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
  have hDn : 1 / (n : ℝ) ≤ D := by
    have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hn1
    have hle : 1 / (n : ℝ) * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2)
        ≤ Bn ^ 2 / n * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) hn0.le)
        (by positivity)
    rw [hDe]
    exact (le_rpow_sixth (by positivity) h1 hDy).trans
      (Real.rpow_le_rpow (by positivity) hle (by norm_num))
  set x : Fin n → Fin p → ℝ := fun i => X i ω with hx
  set R : ℝ := p * n ^ 3 with hR
  have hR0 : 0 < R := by positivity
  set cube : Set (Fin p → ℝ) := {w | ‖w‖ ≤ R} with hcube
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
  have hcubeb := hG ω hω 0 b 2 (p * 2) 1 (cubeMat p) le_rfl hb (by omega) hmd2 cubeMat_rowSupp
    (abs_le_one_of_sum_sq cubeMat_sq)
    (hM1v (cubeMat p) (fun r => (cubeMat_rowSupp r).trans hs) cubeMat_sq) cube (fun _ => R)
    (polySet_cubeMat hR0.le).subset (fun w hw r => by
      have := ((polySet_cubeMat (p := p) hR0.le).symm.subset hw) r
      simpa using this)
  -- measurability
  have hSc : Continuous fun e : Fin n → ℝ => multStat x e :=
    by unfold multStat; fun_prop
  have hcl : IsClosed cube := isClosed_le continuous_norm continuous_const
  have hmS : MeasurableSet {e : Fin n → ℝ | multStat x e ∈ cube} :=
    (hcl.preimage hSc).measurableSet
  have hmT : MeasurableSet {y : κ → ℝ | B *ᵥ y ∈ cube} :=
    (hcl.preimage (continuous_mulVec B)).measurableSet
  have hcS : (gaussPi (Fin n)).real {e | multStat x e ∉ cube}
      = 1 - (gaussPi (Fin n)).real {e | multStat x e ∈ cube} := by
    rw [← probReal_compl_eq_one_sub hmS]; rfl
  have hcT : (gaussPi κ).real {y | B *ᵥ y ∉ cube}
      = 1 - (gaussPi κ).real {y | B *ᵥ y ∈ cube} := by
    rw [← probReal_compl_eq_one_sub hmT]; rfl
  have htail : (gaussPi κ).real {y | B *ᵥ y ∉ cube} ≤ 2 * (Bn ^ 2 / n) :=
    gaussPi_cube_tail_le hp0 hn hX B hB hBn hE1i hM22
  -- the truncated set
  set A' := A ∩ cube with hA'
  set c0 := bootSimpleConvexConstExp 0 b 1 s + 8 * s / √b * (√(2 * Real.log 2) + 2) with hc0
  set c1 := bootSimpleConvexConstExp 1 b (sparseFacetExponent s) s with hc1
  set c2 := bootSimpleConvexConstExp 0 b 2 1 with hc2
  have hk0 : 0 ≤ 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) := by positivity
  have hc00 : 0 ≤ c0 := by
    have := le_max_left 1 ((stepC₂ / 2 + stepC₁ + 2) * (43200 * ((1 : ℝ) + 3) ^ 2 * (s : ℝ) ^ 2
      / b) ^ (1 / 3 : ℝ) + 0 / √b * (√(2 * ((1 : ℝ) + 2)) + 2))
    rw [hc0, bootSimpleConvexConstExp]; linarith
  have hc10 : 0 ≤ c1 := by
    rw [hc1, bootSimpleConvexConstExp]; exact zero_le_one.trans (le_max_left _ _)
  have hc20 : 0 ≤ c2 := by
    rw [hc2, bootSimpleConvexConstExp]; exact zero_le_one.trans (le_max_left _ _)
  have hε₀' : 0 ≤ ε₀⁻¹ := inv_nonneg.2 hε₀.le
  have hA'b : |(gaussPi (Fin n)).real {e | multStat x e ∈ A'}
      - (gaussPi κ).real {y | B *ᵥ y ∈ A'}| ≤ (c0 + c1 + ε₀⁻¹) * D := by
    by_cases ht : 1 / (3 * (2 * s * (p * n ^ 3)) * n) < ε₀
    · rcases sparse_cases_grid hp3 hn hs hA with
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
        have hU := hG ω hω 0 b 1 2 s (sparseSlabMat u) le_rfl hb two_pos (two_le_rpow_one hp hn)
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
      · have h := hG ω hω 1 b (sparseFacetExponent s) m s v zero_le_one hb hm0 hmd hsupp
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
      refine (HighDimSparseAssembly.abs_measureReal_sub_measureReal_le_one _ _ _ _).trans
        (h1.trans ?_)
      have : 0 ≤ (c0 + c1) * D := by positivity
      linarith [show (c0 + c1 + ε₀⁻¹) * D = (c0 + c1) * D + ε₀⁻¹ * D by ring]
  have hC : sparseBootConstExp b s ε₀ = c0 + c1 + ε₀⁻¹ + c2 + 4 := by
    rw [sparseBootConstExp, hc0, hc1, hc2]
  rw [hC]
  by_cases hBn2 : Bn ^ 2 ≤ n
  · have hx1 : Bn ^ 2 / n ≤ 1 := by rw [div_le_one hn0]; exact hBn2
    have hxD : Bn ^ 2 / n ≤ D := hDe ▸ le_rpow_sixth (by positivity) hx1 hDy
    have hT := abs_measureReal_sub_le_inter (P := gaussPi (Fin n)) (Q := gaussPi κ)
      (S := multStat x) (T := fun y => B *ᵥ y) A cube
    have hcubeb' : |(gaussPi (Fin n)).real {e | multStat x e ∈ cube}
        - (gaussPi κ).real {y | B *ᵥ y ∈ cube}| ≤ c2 * D := by
      have := hcubeb; rw [Nat.cast_one] at this; exact this
    rw [abs_le] at hcubeb'
    refine hT.trans ?_
    have e3 : (c0 + c1 + ε₀⁻¹ + c2 + 4) * D = (c0 + c1 + ε₀⁻¹) * D + c2 * D + 4 * D := by ring
    rw [e3]
    linarith [hcS, hcT, hcubeb'.1, htail, hxD, hA'b]
  · push Not at hBn2
    have hD1 : 1 ≤ D := by
      rw [hDe]
      refine Real.one_le_rpow ?_ (by norm_num)
      have : 1 ≤ Bn ^ 2 / n := by rw [le_div_iff₀ hn0, one_mul]; exact hBn2.le
      nlinarith
    have hc : 0 ≤ c0 + c1 + ε₀⁻¹ + c2 := by positivity
    calc _ ≤ 1 := HighDimSparseAssembly.abs_measureReal_sub_measureReal_le_one _ _ _ _
      _ ≤ (c0 + c1 + ε₀⁻¹ + c2 + 4) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hD1 (by linarith)

/-- **[CCK17], Proposition 4.2, (15), for `q ≥ 2` and every
`A ∈ A^{sp}(s)`, with no literature input.**
`HighDimSparseBootstrap.multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le` without
`BarvinokAt 1 ε₀` and `PolytopeFacetCount`, for every `ε₀ > 0`. -/
theorem multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq : 2 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ A : Set (Fin p → ℝ),
      IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly b s q ε₀ * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) := by
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_simpleConvex_of_polyMoment hp hX hind h0 B hB hBn
    (by linarith) hE2i hE2 hM22 hα hαe
  refine ⟨G, hGm, hPG, fun ω hω A hA => ?_⟩
  have hp3 := three_le_of_one_le_log hp
  have hp0 : 0 < p := by omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL := one_le_log_mul hp hn
  have hℓ := HighDimFacetBootstrap.one_le_log_inv_of_lt hα hαe
  have hBn0 : 0 < Bn := by linarith
  set D := bootRateExp n p Bn α with hD
  set E := D + bootRatePoly n p Bn q α with hE
  have hD2 : 0 ≤ bootRatePoly n p Bn q α := bootRatePoly_nonneg hn hα (zero_le_one.trans hL)
  have hDE : D ≤ E := by rw [hE]; linarith
  have hDy : 1 ≤ Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hℓ)
  have hDe : D = (Bn ^ 2 / n * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2)) ^ (1 / 6 : ℝ) := by
    rw [hD, bootRateExp]; congr 1; ring
  have hD0 : 0 ≤ D := by rw [hD, bootRateExp]; exact Real.rpow_nonneg (by positivity) _
  have hE0 : 0 ≤ E := hD0.trans hDE
  have hDn : 1 / (n : ℝ) ≤ D := by
    have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hn1
    have hle : 1 / (n : ℝ) * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2)
        ≤ Bn ^ 2 / n * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) hn0.le)
        (by positivity)
    rw [hDe]
    exact (le_rpow_sixth (by positivity) h1 hDy).trans
      (Real.rpow_le_rpow (by positivity) hle (by norm_num))
  have hEn : 1 / (n : ℝ) ≤ E := hDn.trans hDE
  set x : Fin n → Fin p → ℝ := fun i => X i ω with hx
  set R : ℝ := p * n ^ 3 with hR
  have hR0 : 0 < R := by positivity
  set cube : Set (Fin p → ℝ) := {w | ‖w‖ ≤ R} with hcube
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
  have hcubeb := hG ω hω 0 b 2 (p * 2) 1 (cubeMat p) le_rfl hb (by omega) hmd2 cubeMat_rowSupp
    (abs_le_one_of_sum_sq cubeMat_sq)
    (hM1v (cubeMat p) (fun r => (cubeMat_rowSupp r).trans hs) cubeMat_sq) cube (fun _ => R)
    (polySet_cubeMat hR0.le).subset (fun w hw r => by
      have := ((polySet_cubeMat (p := p) hR0.le).symm.subset hw) r
      simpa using this)
  -- measurability
  have hSc : Continuous fun e : Fin n → ℝ => multStat x e :=
    by unfold multStat; fun_prop
  have hcl : IsClosed cube := isClosed_le continuous_norm continuous_const
  have hmS : MeasurableSet {e : Fin n → ℝ | multStat x e ∈ cube} :=
    (hcl.preimage hSc).measurableSet
  have hmT : MeasurableSet {y : κ → ℝ | B *ᵥ y ∈ cube} :=
    (hcl.preimage (continuous_mulVec B)).measurableSet
  have hcS : (gaussPi (Fin n)).real {e | multStat x e ∉ cube}
      = 1 - (gaussPi (Fin n)).real {e | multStat x e ∈ cube} := by
    rw [← probReal_compl_eq_one_sub hmS]; rfl
  have hcT : (gaussPi κ).real {y | B *ᵥ y ∉ cube}
      = 1 - (gaussPi κ).real {y | B *ᵥ y ∈ cube} := by
    rw [← probReal_compl_eq_one_sub hmT]; rfl
  have htail : (gaussPi κ).real {y | B *ᵥ y ∉ cube} ≤ 3 * (Bn ^ 2 / n) :=
    gaussPi_cube_tail_le_of_polyMoment hp0 hn B hB hBn hq hE2i hE2
  -- the truncated set
  set A' := A ∩ cube with hA'
  set c0 := bootSimpleConvexConstPoly 0 b 1 s q + 8 * s / √b * (√(2 * Real.log 2) + 2) with hc0
  set c1 := bootSimpleConvexConstPoly 1 b (sparseFacetExponent s) s q with hc1
  set c2 := bootSimpleConvexConstPoly 0 b 2 1 q with hc2
  have hk0 : 0 ≤ 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) := by positivity
  have hb00 : 0 ≤ bootSimpleConvexConstPoly 0 b 1 s q := zero_le_one.trans (le_max_left _ _)
  have hc00 : 0 ≤ c0 := by rw [hc0]; linarith
  have hc10 : 0 ≤ c1 := by rw [hc1]; exact zero_le_one.trans (le_max_left _ _)
  have hc20 : 0 ≤ c2 := by rw [hc2]; exact zero_le_one.trans (le_max_left _ _)
  have hε₀' : 0 ≤ ε₀⁻¹ := inv_nonneg.2 hε₀.le
  have hA'b : |(gaussPi (Fin n)).real {e | multStat x e ∈ A'}
      - (gaussPi κ).real {y | B *ᵥ y ∈ A'}| ≤ (c0 + c1 + ε₀⁻¹) * E := by
    by_cases ht : 1 / (3 * (2 * s * (p * n ^ 3)) * n) < ε₀
    · rcases sparse_cases_grid hp3 hn hs hA with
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
        have hU := hG ω hω 0 b 1 2 s (sparseSlabMat u) le_rfl hb two_pos (two_le_rpow_one hp hn)
          hsupp hv1 hM1s _ ![c + 8 * s * (1 / n), -c] subset_rfl
          (fun w hw k => by simpa using hw k)
        have hX2 := memLp_two_of_polyMoment hX hBn0 hq hE2i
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
        have h3 := mul_le_mul_of_nonneg_left hEn hk0
        have h4 : 0 ≤ (c1 + ε₀⁻¹) * E := by positivity
        have e2 : (c0 + c1 + ε₀⁻¹) * E = bootSimpleConvexConstPoly 0 b 1 s q * E
            + 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) * E + (c1 + ε₀⁻¹) * E := by
          rw [hc0]; ring
        rw [e2]
        linarith
      · have h := hG ω hω 1 b (sparseFacetExponent s) m s v zero_le_one hb hm0 hmd hsupp
          (abs_le_one_of_sum_sq hv1) (hM1v v hsupp hv1) A' c hlow hup
        refine h.trans ?_
        have h4 : 0 ≤ (c0 + ε₀⁻¹) * E := by positivity
        have e2 : (c0 + c1 + ε₀⁻¹) * E = c1 * E + (c0 + ε₀⁻¹) * E := by ring
        rw [e2]
        linarith
    · push Not at ht
      have htn := barvinok_t_le hn hp0 hs
      have h1 : 1 ≤ ε₀⁻¹ * E := by
        rw [← inv_mul_cancel₀ hε₀.ne']
        exact mul_le_mul_of_nonneg_left (ht.trans (htn.trans hEn)) hε₀'
      refine (HighDimSparseAssembly.abs_measureReal_sub_measureReal_le_one _ _ _ _).trans
        (h1.trans ?_)
      have : 0 ≤ (c0 + c1) * E := by positivity
      linarith [show (c0 + c1 + ε₀⁻¹) * E = (c0 + c1) * E + ε₀⁻¹ * E by ring]
  have hC : sparseBootConstPoly b s q ε₀ = c0 + c1 + ε₀⁻¹ + c2 + 6 := by
    rw [sparseBootConstPoly, hc0, hc1, hc2]
  rw [hC]
  by_cases hBn2 : Bn ^ 2 ≤ n
  · have hx1 : Bn ^ 2 / n ≤ 1 := by rw [div_le_one hn0]; exact hBn2
    have hxD : Bn ^ 2 / n ≤ D := hDe ▸ le_rpow_sixth (by positivity) hx1 hDy
    have hT := abs_measureReal_sub_le_inter (P := gaussPi (Fin n)) (Q := gaussPi κ)
      (S := multStat x) (T := fun y => B *ᵥ y) A cube
    have hcubeb' : |(gaussPi (Fin n)).real {e | multStat x e ∈ cube}
        - (gaussPi κ).real {y | B *ᵥ y ∈ cube}| ≤ c2 * E := by
      have := hcubeb; rw [Nat.cast_one] at this; exact this
    rw [abs_le] at hcubeb'
    refine hT.trans ?_
    have e3 : (c0 + c1 + ε₀⁻¹ + c2 + 6) * E = (c0 + c1 + ε₀⁻¹) * E + c2 * E + 6 * E := by ring
    rw [e3]
    linarith [hcS, hcT, hcubeb'.1, htail, hxD, hA'b]
  · push Not at hBn2
    have hD1 : 1 ≤ D := by
      rw [hDe]
      refine Real.one_le_rpow ?_ (by norm_num)
      have : 1 ≤ Bn ^ 2 / n := by rw [le_div_iff₀ hn0, one_mul]; exact hBn2.le
      nlinarith
    have hc : 0 ≤ c0 + c1 + ε₀⁻¹ + c2 := by positivity
    calc _ ≤ 1 := HighDimSparseAssembly.abs_measureReal_sub_measureReal_le_one _ _ _ _
      _ ≤ (c0 + c1 + ε₀⁻¹ + c2 + 6) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD1.trans hDE) (by linarith)

/-- **[CCK17], Proposition 4.2, (15), for `q > 0` and every `A ∈ A^{sp}(s)`,
with no literature input.** `HighDimSparseBootstrap.multiplierBootstrap_sparseConvex_of_polyMoment`
without `BarvinokAt 1 ε₀` and `PolytopeFacetCount`, for every `ε₀ > 0`. -/
theorem multiplierBootstrap_sparseConvex_of_polyMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq : 0 < q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ A : Set (Fin p → ℝ),
      IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly b s q ε₀ * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) := by
  rcases le_or_gt 2 q with hq2 | hq2
  · exact HighDimSparseGrid.multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le hε₀ hp hX hind
      h0 B hB
      hBn hq2
      hE2i hE2 hM22 hb hs hM1 hα hαe
  have hp0 : 0 < p := by have := three_le_of_one_le_log hp; omega
  have hn := pos_of_le_secondMoment_dotProduct_of_one_le hp0 hb hs hM1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL := one_le_log_mul hp hn
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hD2 := one_le_bootRatePoly_of_lt_two hn hBn hq hq2 hα hα1 hL
  have hD1 : 0 ≤ bootRateExp n p Bn α := by
    rw [bootRateExp]; exact Real.rpow_nonneg (by positivity) _
  have hC := one_le_sparseBootConstPoly hb s q hε₀
  refine ⟨univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun ω _ A _ => ?_⟩
  exact (HighDimSparseAssembly.abs_measureReal_sub_measureReal_le_one _ _ _ _).trans
    (one_le_mul_of_one_le_of_one_le hC (by linarith))

end Prop42

/-! ### Remark 4.2 of [CCK17] without the literature inputs -/

section Remark42

open MeasureTheory ProbabilityTheory Real Filter HighDimBootstrap HighDimBootstrapMaximal
  GaussianComparison HighDimSparseBootstrap
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- **[CCK17], Remark 4.2, for Proposition 4.2, (14), with no literature
input.** `HighDimSparseAssembly.multiplierBootstrap_sparseConvex_ae_of_expMoment` without
`BarvinokAt 1 ε₀` and `PolytopeFacetCount`, for every `ε₀ > 0`. -/
theorem multiplierBootstrap_sparseConvex_ae_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s) {p : ℕ → ℕ}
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
      HighDimSparseGrid.multiplierBootstrap_sparseConvex_of_expMoment hε₀ hp hX hind h0 _ hB hBn
        hE1i hE1 hM22
        hb
        hs hM1 hα hαe)

/-- **[CCK17], Remark 4.2, for Proposition 4.2, (15), with no literature
input.** `HighDimSparseBootstrap.multiplierBootstrap_sparseConvex_ae_of_polyMoment` without
`BarvinokAt 1 ε₀` and `PolytopeFacetCount`, for every `ε₀ > 0`. -/
theorem multiplierBootstrap_sparseConvex_ae_of_polyMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : 0 < q)
    {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ) (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ)
    (Bn α : ℕ → ℝ) (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧ 1 ≤ Bn n ∧
      (∀ i, Integrable (fun ω => (‖X n i ω‖ / Bn n) ^ q) P) ∧
      (∀ i, ∫ ω, (‖X n i ω‖ / Bn n) ^ q ∂P ≤ 2) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X n i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn n ^ 2)) ∧
      (∀ u : Fin (p n) → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
        ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X n i ω) ^ 2 ∂P) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ A : Set (Fin (p n) → ℝ), IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly b s q ε₀ *
          (bootRateExp n (p n) (Bn n) (α n) + bootRatePoly n (p n) (Bn n) q (α n)) :=
  HighDimFacetBootstrap.ae_eventually_of_summable hsum (h.mono fun _ ⟨hp, hX, hind, h0, hB, hBn,
    hE2i, hE2, hM22, hM1, hα, hαe⟩ =>
      HighDimSparseGrid.multiplierBootstrap_sparseConvex_of_polyMoment hε₀ hp hX hind h0 _ hB hBn hq
        hE2i hE2
        hM22
        hb hs hM1 hα hαe)

end Remark42

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `exists_finset_subset_smul_convexHull`.** The cube `D = {z : |zⱼ| ≤ 1}` in
`ℝ^ι` contains the Euclidean unit ball and lies in the sup-norm ball of radius `1`; with
`r = R = t = 1` there are at most `(4(d + 1) + 3)^d` points of `D`, `d = card ι`, whose convex
hull `P` satisfies `P ⊆ D ⊆ 2P`. -/
theorem cube_exists_finset_subset_smul_convexHull (ι : Type*) [Fintype ι] :
    ∃ V : Finset (ι → ℝ),
      (V.card : ℝ) ≤ (2 * 1 * (1 + 1) * (Fintype.card ι + 1) / (1 * 1) + 3) ^ Fintype.card ι ∧
      (V : Set (ι → ℝ)) ⊆ {z | ∀ j, |z j| ≤ 1} ∧
      {z : ι → ℝ | ∀ j, |z j| ≤ 1} ⊆ (1 + 1 : ℝ) • convexHull ℝ (V : Set (ι → ℝ)) := by
  refine exists_finset_subset_smul_convexHull (D := {z : ι → ℝ | ∀ j, |z j| ≤ 1}) ?_ one_pos
    zero_le_one one_pos ?_ (fun z hz j => hz j)
  · intro x hx y hy a b ha hb hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hx j; exact hy j]
      _ = 1 := by rw [mul_one, mul_one, hab]
  · intro z hz j
    have h1 : z j ^ 2 ≤ 1 ^ 2 := (Finset.single_le_sum (f := fun j => z j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans hz
    exact abs_le_of_sq_le_sq h1 zero_le_one

open MeasureTheory ProbabilityTheory Real HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimBootstrapConvex
  GaussianComparison GaussianComparisonMax HighDimSparseBootstrap

variable (n p : ℕ)

/-- **Non-vacuity of `sparseConvex_sub_le_of_expMoment` (`s = 1`).** Rademacher `Xᵢ` against
standard Gaussian `Yᵢ`, `Wᵢ` (`b = 1`, `Bₙ = 2`) and the rectangle `A = {z : |zⱼ| ≤ cⱼ}`; every
hypothesis is discharged. -/
theorem radGaussCopy_sparseConvex_of_expMoment [NeZero p] (hn : 0 < n) (hp : 1 ≤ Real.log p)
    {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (c : Fin p → ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 0) ω ∈ {z | ∀ j, |z j| ≤ c j}}
      - (radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 1) ω ∈ {z | ∀ j, |z j| ≤ c j}}|
      ≤ sparseCLTConstExp 1 1 ε₀ * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  exact HighDimSparseGrid.sparseConvex_sub_le_of_expMoment hε₀ hp hX hY hW hind hG hlawW hX1 hY1 hYY
    one_pos le_rfl (le_secondMoment_dotProduct_of_card_le_one hM1) (by norm_num)
    (fun j => (hL j).trans (by norm_num)) hE1i hE1
    (isSparselyConvex_box (Nat.pos_of_ne_zero (NeZero.ne p)) c)

/-- **Non-vacuity of `sparseConvex_sub_le_of_expMoment` with `s = 2` and a set that is not a
polytope.** The design of `radGaussCopy_sparseConvex_of_expMoment`, (M.1'') for `s = 2` and the
`2`-sparsely convex disc cylinder `A = {z : z_{j₀}² + z_{j₁}² ≤ r²}`; every hypothesis is
discharged. -/
theorem radGaussCopy_sparseConvex_disc_of_expMoment (hn : 0 < n) (hp : 1 ≤ Real.log p) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (j₀ j₁ : Fin p) (r : ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 0) ω ∈ {z | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}
      - (radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 1) ω ∈ {z | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}|
      ≤ sparseCLTConstExp 1 2 ε₀ * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, -, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  exact HighDimSparseGrid.sparseConvex_sub_le_of_expMoment hε₀ hp hX hY hW hind hG hlawW hX1 hY1 hYY
    one_pos (by norm_num) (one_le_secondMoment_dotProduct_radGaussCopyVec n p hn 2) (by norm_num)
    (fun j => (hL j).trans (by norm_num)) hE1i hE1 (isSparselyConvex_disc j₀ j₁ r)

/-- **Non-vacuity of `multiplierBootstrap_sparseConvex_of_polyMoment` (`s = 1`, `q = 4`).**
Rademacher data (`Σ = B = I`, `b = 1`, `Bₙ = 2`): on a measurable event of probability at least
`1 − α`, every `1`-sparsely convex set satisfies the bound; every hypothesis is discharged. -/
theorem radGaussCopy_multiplierBootstrap_sparseConvex_of_polyMoment (hn : 0 < n)
    (hp : 1 ≤ Real.log p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ A : Set (Fin p → ℝ), IsSparselyConvex 1 A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly 1 1 4 ε₀ * (bootRateExp n p 2 α + bootRatePoly n p 2 4 α) := by
  obtain ⟨hX, hind, hX1, hB, -, -, hi4, hM22⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_four n p
  exact HighDimSparseGrid.multiplierBootstrap_sparseConvex_of_polyMoment hε₀ hp hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 4)
    hE2i hE2 (lintegral_fourth_le_of_integral hi4 hM22) one_pos le_rfl
    (one_le_secondMoment_dotProduct_radGaussCopyVec n p hn 1) hα hαe

end Examples

end HighDimSparseGrid
end EmpiricalProcess
