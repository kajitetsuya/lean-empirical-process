/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.BallHilbertCriteria
import EmpiricalProcess.Weak.ConvexProcesses

/-!
# Hilbert spaces with an orthonormal basis: Lemma 1.8.1 and Theorem 1.8.4 in the basis form

van der Vaart and Wellner (2023), §1.8 (pp. 49–51): the book's coordinate form of asymptotic
finite-dimensionality for a complete orthonormal system `(e_j)`, Lemma 1.8.1 and Theorem 1.8.4
in that form, and an existence form of Theorem 1.8.4.

## Main declarations

* `infDist_span_orthonormal_sq`, `infDist_span_hilbertBasis_sq`: the square distance of `x` to
  `lin(e_i : i ∈ I)` is `∑_{j ∉ I} ⟨x, e_j⟩²` (p. 49); `hilbertTail b I x` is this tail sum,
  `tsum_inner_sq` is Parseval's identity.
* `AsymptoticallyFiniteDimBasis`: asymptotic finite-dimensionality as defined on p. 49 (the
  coordinate form); `AsymptoticallyFiniteDimBasis.asymptoticallyFiniteDim`: it implies the
  library's basis-free `AsymptoticallyFiniteDim`;
  `asymptoticallyFiniteDimBasis_iff_of_asymptoticallyTight_norm`: the two agree for nets with
  asymptotically tight norms.
* `AsymptoticallyTight.asymptoticallyFiniteDimBasis`,
  `asymptoticallyTight_iff_asymptoticallyFiniteDimBasis`: **Lemma 1.8.1** (p. 49) as stated in the
  book (coordinate form, with asymptotic tightness of the coordinates `⟨Xα, e_j⟩`).
* `AsymptoticallyFiniteDim.asymptoticallyTight_norm`,
  `AsymptoticallyFiniteDimBasis.asymptoticallyTight_norm`: asymptotic finite-dimensionality plus
  tight one-dimensional marginals (or coordinates) gives tight norms.
* `weakConv_iff_asymptoticallyFiniteDimBasis_inner`: **Theorem 1.8.4** (p. 50) as stated in the
  book (coordinate form, one-dimensional marginals).
* `exists_weakConv_of_asymptoticallyFiniteDim_inner`,
  `exists_weakConv_of_asymptoticallyFiniteDimBasis_inner`: an existence form of Theorem 1.8.4
  (the limit is produced, not assumed), used for Example 1.8.5.

## Conventions and deviations

* The basis is a Mathlib `HilbertBasis J ℝ H` with an arbitrary index type; completeness of `H`
  follows from its existence (`completeSpace_of_hilbertBasis`). The book's "complete orthonormal
  system" in a Hilbert space is such a basis.
* Outer probabilities are the values of the measures on arbitrary sets (library convention). The
  book's strict inequality `limsup P*(…) < ε` is kept in `AsymptoticallyFiniteDimBasis`.
* The existence form is stronger than the book's Theorem 1.8.4: it does not presuppose the limit
  `X`, which is produced by Prohorov's theorem along an ultrafilter
  (`exists_weakConv_of_ultrafilter`) and identified by Lemma 1.8.3 (`eq_of_map_inner_eq`).
* Non-vacuity: Example 1.8.5 in `EmpiricalProcess.Weak.HilbertCLT` instantiates
  `AsymptoticallyFiniteDimBasis` (`asymptoticallyFiniteDimBasis_inv_sqrt_smul_sum`) and
  `exists_weakConv_of_asymptoticallyFiniteDimBasis_inner`
  (`exists_weakConv_inv_sqrt_smul_sum_of_hilbertBasis`), with concrete instances in `H = ℝ` and
  in `H = ℓ²` (`exists_weakConv_clampSeriesL2`). Lemma 1.8.1, the equivalence of the two forms
  and Theorem 1.8.4 have no separate examples here; their hypotheses are of the same kind.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace

/-! ### Distance to the span of a finite orthonormal family -/

section Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The residual `x − ∑ₖ ⟨v_k, x⟩ v_k` of a finite orthonormal family is orthogonal to its
span. -/
theorem inner_sub_sum_inner_smul_eq_zero {κ : Type*} [Fintype κ] {v : κ → H}
    (hv : Orthonormal ℝ v) (x : H) {w : H} (hw : w ∈ Submodule.span ℝ (range v)) :
    ⟪x - ∑ k, ⟪v k, x⟫ • v k, w⟫ = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    rw [inner_sub_left, hv.inner_left_fintype, real_inner_comm]
    simp
  | zero => exact inner_zero_right _
  | add w₁ w₂ _ _ h₁ h₂ => rw [inner_add_right, h₁, h₂, add_zero]
  | smul a w _ h => rw [real_inner_smul_right, h, mul_zero]

/-- **The square distance to the span of a finite orthonormal family** (§1.8, p. 49):
`d(x, lin(v_k))² = ‖x‖² − ∑ₖ ⟨v_k, x⟩²`. -/
theorem infDist_span_orthonormal_sq {κ : Type*} [Fintype κ] {v : κ → H} (hv : Orthonormal ℝ v)
    (x : H) :
    infDist x (Submodule.span ℝ (range v) : Set H) ^ 2 = ‖x‖ ^ 2 - ∑ k, ⟪v k, x⟫ ^ 2 := by
  set V := Submodule.span ℝ (range v)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range v)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  set p := ∑ k, ⟪v k, x⟫ • v k with hpdef
  have hp : p ∈ V := Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have horth : ∀ w ∈ V, ⟪x - p, w⟫ = 0 := fun w hw => inner_sub_sum_inner_smul_eq_zero hv x hw
  have hP : V.starProjection x = p := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp horth
  rw [← V.dist_starProjection_eq_infDist x, hP, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  have h1 : ⟪x - p, x - p⟫ = ⟪x - p, x⟫ := by
    rw [inner_sub_right (x - p) x p, horth p hp, sub_zero]
  have h2 : ⟪p, x⟫ = ∑ k, ⟪v k, x⟫ ^ 2 := by
    rw [hpdef, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, sq]
  rw [h1, inner_sub_left, h2]

/-- The distance to the span of a finite orthonormal family is attained at
`∑ₖ ⟨v_k, x⟩ v_k`. -/
theorem dist_sum_inner_smul_eq_infDist {κ : Type*} [Fintype κ] {v : κ → H}
    (hv : Orthonormal ℝ v) (x : H) :
    dist x (∑ k, ⟪v k, x⟫ • v k) = infDist x (Submodule.span ℝ (range v) : Set H) := by
  set V := Submodule.span ℝ (range v)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range v)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hp : ∑ k, ⟪v k, x⟫ • v k ∈ V := Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [← V.dist_starProjection_eq_infDist x, Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp
    fun w hw => inner_sub_sum_inner_smul_eq_zero hv x hw]

/-- `‖x‖ ≤ d(x, lin(v_k)) + ∑ₖ |⟨v_k, x⟩|` for a finite orthonormal family. -/
theorem norm_le_infDist_span_add_sum {κ : Type*} [Fintype κ] {v : κ → H}
    (hv : Orthonormal ℝ v) (x : H) :
    ‖x‖ ≤ infDist x (Submodule.span ℝ (range v) : Set H) + ∑ k, |⟪v k, x⟫| := by
  rw [← dist_sum_inner_smul_eq_infDist hv x]
  have h1 : ‖∑ k, ⟪v k, x⟫ • v k‖ ≤ ∑ k, |⟪v k, x⟫| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, hv.1 k, mul_one, Real.norm_eq_abs]
  have h2 := norm_le_norm_add_norm_sub' x (∑ k, ⟪v k, x⟫ • v k)
  rw [← dist_eq_norm] at h2
  linarith

end Geometry

/-! ### The coordinate tail of a Hilbert basis -/

section Tail

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The tail `∑_{j ∉ I} ⟨x, e_j⟩²` of the coordinates of `x` in a Hilbert basis `(e_j)` outside a
finite set `I` of indices (§1.8, p. 49). -/
noncomputable def hilbertTail (b : HilbertBasis J ℝ H) (I : Finset J) (x : H) : ℝ :=
  ∑' j : {j // j ∉ I}, ⟪x, b j⟫ ^ 2

theorem summable_inner_sq (b : HilbertBasis J ℝ H) (x : H) :
    Summable fun j => ⟪x, b j⟫ ^ 2 := by
  convert b.summable_inner_mul_inner x x using 2 with j
  rw [sq, real_inner_comm (b j) x]

/-- Parseval's identity `‖x‖² = ∑ⱼ ⟨x, e_j⟩²` (§1.8, p. 49). -/
theorem tsum_inner_sq (b : HilbertBasis J ℝ H) (x : H) : ∑' j, ⟪x, b j⟫ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner x x]
  congr 1
  ext j
  rw [sq, real_inner_comm (b j) x]

theorem hilbertTail_eq (b : HilbertBasis J ℝ H) (I : Finset J) (x : H) :
    hilbertTail b I x = ‖x‖ ^ 2 - ∑ i ∈ I, ⟪x, b i⟫ ^ 2 := by
  have h := (summable_inner_sq b x).sum_add_tsum_subtype_compl I
  rw [tsum_inner_sq] at h
  unfold hilbertTail
  linarith

theorem hilbertTail_nonneg (b : HilbertBasis J ℝ H) (I : Finset J) (x : H) :
    0 ≤ hilbertTail b I x :=
  tsum_nonneg fun _ => sq_nonneg _

theorem orthonormal_hilbertBasis_restrict (b : HilbertBasis J ℝ H) (I : Finset J) :
    Orthonormal ℝ fun i : I => b i :=
  b.orthonormal.comp _ Subtype.val_injective

theorem range_hilbertBasis_restrict (b : HilbertBasis J ℝ H) (I : Finset J) :
    range (fun i : I => b i) = b '' (I : Set J) := by
  ext x
  simp

/-- **The square distance to `lin(e_i : i ∈ I)`** (§1.8, p. 49): it equals
`∑_{j ∉ I} ⟨x, e_j⟩²`. -/
theorem infDist_span_hilbertBasis_sq (b : HilbertBasis J ℝ H) (I : Finset J) (x : H) :
    infDist x (Submodule.span ℝ (b '' (I : Set J)) : Set H) ^ 2 = hilbertTail b I x := by
  rw [← range_hilbertBasis_restrict, infDist_span_orthonormal_sq
    (orthonormal_hilbertBasis_restrict b I), hilbertTail_eq, Finset.sum_coe_sort I
    (fun i => ⟪b i, x⟫ ^ 2)]
  simp only [real_inner_comm x]

/-- A Hilbert space with a Hilbert basis is complete (it is isometric to `ℓ²`). -/
theorem completeSpace_of_hilbertBasis (b : HilbertBasis J ℝ H) : CompleteSpace H :=
  (b.repr.toIsometryEquiv.completeSpace_iff).2 inferInstance

end Tail

/-! ### Asymptotic finite-dimensionality in the basis form -/

section Basis

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {X : ∀ i, Ω i → H}

/-- **Asymptotic finite-dimensionality** (§1.8, p. 49), the book's coordinate form: for a Hilbert
basis `(e_j)` and all `ε, δ > 0` there is a finite set `I` of indices with
`limsup_α P*(∑_{j ∉ I} ⟨Xα, e_j⟩² > δ) < ε`. Outer probabilities are the values of the measures
on arbitrary sets. -/
def AsymptoticallyFiniteDimBasis (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → H) (l : Filter ι)
    (b : HilbertBasis J ℝ H) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ I : Finset J,
    limsup (fun i => μ i {ω | δ < hilbertTail b I (X i ω)}) l < ENNReal.ofReal ε

/-- The book's coordinate form of asymptotic finite-dimensionality implies the library's
basis-free form (`AsymptoticallyFiniteDim`), with `V = lin(e_i : i ∈ I)`, since
`d(x, V)² = ∑_{j ∉ I} ⟨x, e_j⟩²` (p. 49). -/
theorem AsymptoticallyFiniteDimBasis.asymptoticallyFiniteDim {b : HilbertBasis J ℝ H}
    (h : AsymptoticallyFiniteDimBasis μ X l b) : AsymptoticallyFiniteDim μ X l := by
  intro ε δ hε hδ
  obtain ⟨I, hI⟩ := h ε (δ ^ 2) hε (by positivity)
  refine ⟨Submodule.span ℝ (b '' (I : Set J)),
    FiniteDimensional.span_of_finite ℝ (I.finite_toSet.image b), ?_⟩
  refine (limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_).trans hI.le
  simp only [mem_ofPred_eq] at hω ⊢
  rw [← infDist_span_hilbertBasis_sq]
  exact pow_lt_pow_left₀ hω hδ.le two_ne_zero

/-- **Lemma 1.8.1, necessity, in the book's coordinate form** (p. 49; proof p. 50): an
asymptotically tight net in a real inner product space with a Hilbert basis is asymptotically
finite-dimensional in the coordinate sense. As in the book, a compact `K` with
`limsup P*(Xα ∉ K^s) < ε` lies in `lin(e_i : i ∈ I)^s` for a finite `I` (Problem 1.8.1), and
`Xα ∈ K^s` forces `∑_{j ∉ I} ⟨Xα, e_j⟩² < 4 s²`. -/
theorem AsymptoticallyTight.asymptoticallyFiniteDimBasis (b : HilbertBasis J ℝ H)
    (h : AsymptoticallyTight μ X l) : AsymptoticallyFiniteDimBasis μ X l b := by
  intro ε δ hε hδ
  obtain ⟨K, hK, hKl⟩ := h (ε / 2) (half_pos hε)
  set s := √δ / 2 with hsdef
  have hs : 0 < s := by positivity
  obtain ⟨I, hI⟩ := exists_finset_subset_thickening_span_hilbertBasis b hK hs
  refine ⟨I, lt_of_le_of_lt ((limsup_mono_ennreal fun i => measure_mono ?_).trans (hKl s hs))
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))⟩
  intro ω hω hmem
  simp only [mem_ofPred_eq] at hω
  obtain ⟨k, hk, hd⟩ := mem_thickening_iff.1 hmem
  have hk' := (mem_thickening_iff_infDist_lt ⟨0, Submodule.zero_mem _⟩).1 (hI hk)
  have h1 := infDist_le_infDist_add_dist (x := X i ω) (y := k)
    (s := (Submodule.span ℝ (b '' (I : Set J)) : Set H))
  have h2 : infDist (X i ω) (Submodule.span ℝ (b '' (I : Set J)) : Set H) < 2 * s := by
    linarith
  have h3 : hilbertTail b I (X i ω) < δ := by
    rw [← infDist_span_hilbertBasis_sq]
    calc _ < (2 * s) ^ 2 := pow_lt_pow_left₀ h2 infDist_nonneg two_ne_zero
      _ = δ := by rw [hsdef, mul_div_cancel₀ _ two_ne_zero, Real.sq_sqrt hδ.le]
  linarith

/-- Asymptotic tightness of the norms from finite orthonormal families that nearly contain the
net and whose coordinates are asymptotically tight (the library's own lemma behind Lemma 1.8.1
and Theorem 1.8.4). -/
theorem asymptoticallyTight_norm_of_forall_exists_orthonormal
    (h : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (v : Fin n → H), Orthonormal ℝ v ∧
      (∀ k, AsymptoticallyTight μ (fun i ω => ⟪X i ω, v k⟫) l) ∧
      limsup (fun i => μ i {ω | 1 < infDist (X i ω) (Submodule.span ℝ (range v) : Set H)}) l ≤
        ENNReal.ofReal ε) :
    AsymptoticallyTight μ (fun i ω => ‖X i ω‖) l := by
  refine asymptoticallyTight_of_forall_limsup_lt_abs_le fun ε hε => ?_
  obtain ⟨n, v, hv, hct, hVl⟩ := h (ε / 2) (half_pos hε)
  have hk := fun k => (hct k).exists_limsup_lt_abs_le (η := ε / (2 * (n + 1))) (by positivity)
  choose M hM using hk
  refine ⟨1 + ∑ k, M k, ?_⟩
  have hsub : ∀ i, {ω | 1 + ∑ k, M k < |‖X i ω‖|} ⊆
      {ω | 1 < infDist (X i ω) (Submodule.span ℝ (range v) : Set H)} ∪
        ⋃ k ∈ (Finset.univ : Finset (Fin n)), {ω | M k < |⟪X i ω, v k⟫|} := by
    intro i ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_lt,
      Finset.mem_univ, forall_const] at hcon
    obtain ⟨h1, h2⟩ := hcon
    refine (not_lt.2 ?_) (show 1 + ∑ k, M k < |‖X i ω‖| from hω)
    rw [abs_of_nonneg (norm_nonneg _)]
    have h3 := norm_le_infDist_span_add_sum hv (X i ω)
    have h4 : ∑ k, |⟪v k, X i ω⟫| ≤ ∑ k, M k := Finset.sum_le_sum fun k _ => by
      rw [real_inner_comm]; exact h2 k
    linarith
  calc limsup (fun i => μ i {ω | 1 + ∑ k, M k < |‖X i ω‖|}) l
      ≤ limsup (fun i => μ i {ω | 1 < infDist (X i ω) (Submodule.span ℝ (range v) : Set H)} +
          ∑ k, μ i {ω | M k < |⟪X i ω, v k⟫|}) l :=
        limsup_mono_ennreal fun i => (measure_mono (hsub i)).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ limsup (fun i => μ i {ω | 1 < infDist (X i ω) (Submodule.span ℝ (range v) : Set H)})
          l + limsup (fun i => ∑ k, μ i {ω | M k < |⟪X i ω, v k⟫|}) l :=
        limsup_add_le_ennreal _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ∑ k : Fin n, ENNReal.ofReal (ε / (2 * (n + 1))) :=
        add_le_add hVl ((limsup_finset_sum_le_ennreal _ _).trans
          (Finset.sum_le_sum fun k _ => hM k))
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (n : ℝ) * (ε / (2 * (n + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

/-- Asymptotic tightness of the norms in the basis-free setting: an asymptotically
finite-dimensional net whose one-dimensional marginals `⟨Xα, h⟩` are asymptotically tight has
asymptotically tight norms. -/
theorem AsymptoticallyFiniteDim.asymptoticallyTight_norm (hfd : AsymptoticallyFiniteDim μ X l)
    (hct : ∀ h : H, AsymptoticallyTight μ (fun i ω => ⟪X i ω, h⟫) l) :
    AsymptoticallyTight μ (fun i ω => ‖X i ω‖) l := by
  refine asymptoticallyTight_norm_of_forall_exists_orthonormal fun ε hε => ?_
  obtain ⟨V, hV, hVl⟩ := hfd ε 1 hε one_pos
  let e := stdOrthonormalBasis ℝ V
  refine ⟨Module.finrank ℝ V, fun k => (e k : H), ?_, fun k => hct _, ?_⟩
  · exact e.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  · have hspan : Submodule.span ℝ (range fun k => (e k : H)) = V := by
      rw [show (fun k => (e k : H)) = V.subtype ∘ e from rfl, range_comp,
        Submodule.span_image, show range ⇑e = range ⇑e.toBasis by rw [e.coe_toBasis],
        e.toBasis.span_eq, Submodule.map_subtype_top]
    rw [hspan]
    exact hVl

/-- Asymptotic tightness of the norms in the book's coordinate setting: an asymptotically
finite-dimensional net (coordinate form) whose coordinates `⟨Xα, e_j⟩` are asymptotically tight
has asymptotically tight norms. -/
theorem AsymptoticallyFiniteDimBasis.asymptoticallyTight_norm {b : HilbertBasis J ℝ H}
    (hfd : AsymptoticallyFiniteDimBasis μ X l b)
    (hct : ∀ j : J, AsymptoticallyTight μ (fun i ω => ⟪X i ω, b j⟫) l) :
    AsymptoticallyTight μ (fun i ω => ‖X i ω‖) l := by
  refine asymptoticallyTight_norm_of_forall_exists_orthonormal fun ε hε => ?_
  obtain ⟨I, hI⟩ := hfd ε 1 hε one_pos
  let e := I.equivFin
  refine ⟨I.card, fun k => b (e.symm k), ?_, fun k => hct _, ?_⟩
  · exact (orthonormal_hilbertBasis_restrict b I).comp _ e.symm.injective
  · have hr : range (fun k => b (e.symm k)) = b '' (I : Set J) := by
      rw [← range_hilbertBasis_restrict]
      exact e.symm.surjective.range_comp (fun i : I => b i)
    rw [hr]
    refine (limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_).trans hI.le
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← infDist_span_hilbertBasis_sq]
    nlinarith

/-- **Lemma 1.8.1** (p. 49), the book's form: a net in a real inner product space with a Hilbert
basis `(e_j)` is asymptotically tight if and only if it is asymptotically finite-dimensional (in
the coordinate sense) and the coordinates `⟨Xα, e_j⟩` are asymptotically tight for every `j`.
Completeness follows from the existence of the basis. -/
theorem asymptoticallyTight_iff_asymptoticallyFiniteDimBasis (b : HilbertBasis J ℝ H) :
    AsymptoticallyTight μ X l ↔ AsymptoticallyFiniteDimBasis μ X l b ∧
      ∀ j : J, AsymptoticallyTight μ (fun i ω => ⟪X i ω, b j⟫) l := by
  have := completeSpace_of_hilbertBasis b
  refine ⟨fun h => ⟨h.asymptoticallyFiniteDimBasis b, fun j =>
    h.comp_continuous (g := fun x : H => ⟪x, b j⟫) (continuous_id.inner continuous_const)⟩,
    fun h => ?_⟩
  exact asymptoticallyTight_of_asymptoticallyFiniteDim h.1.asymptoticallyFiniteDim
    (h.1.asymptoticallyTight_norm h.2)

/-- **The two forms of asymptotic finite-dimensionality agree for nets with asymptotically tight
norms** (in particular for nets bounded in probability): the basis-free form
`AsymptoticallyFiniteDim` and the book's coordinate form are then equivalent. Without such a
condition the coordinate form is strictly stronger (see `AsymptoticallyFiniteDim`). -/
theorem asymptoticallyFiniteDimBasis_iff_of_asymptoticallyTight_norm (b : HilbertBasis J ℝ H)
    (hnorm : AsymptoticallyTight μ (fun i ω => ‖X i ω‖) l) :
    AsymptoticallyFiniteDimBasis μ X l b ↔ AsymptoticallyFiniteDim μ X l := by
  have := completeSpace_of_hilbertBasis b
  exact ⟨fun h => h.asymptoticallyFiniteDim, fun h =>
    (asymptoticallyTight_of_asymptoticallyFiniteDim h hnorm).asymptoticallyFiniteDimBasis b⟩

end Basis

/-! ### Theorem 1.8.4 -/

section Theorem184

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {H J : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] {X : ∀ i, Ω i → H}

/-- **Theorem 1.8.4** (p. 50), the book's form: in a real inner product space with a Hilbert
basis `(e_j)` (hence a Hilbert space), a net converges weakly to a tight Borel probability measure
`L` if and only if it is asymptotically finite-dimensional in the coordinate sense and
`⟨Xα, h⟩ ⇝ ⟨X, h⟩` for every `h ∈ H`, where `X` has law `L`. -/
theorem weakConv_iff_asymptoticallyFiniteDimBasis_inner [l.NeBot] (b : HilbertBasis J ℝ H)
    {L : Measure H} [IsProbabilityMeasure L]
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    WeakConv μ X l L ↔ AsymptoticallyFiniteDimBasis μ X l b ∧
      ∀ h : H, WeakConv μ (fun i ω => ⟪X i ω, h⟫) l (L.map fun x => ⟪x, h⟫) := by
  have := completeSpace_of_hilbertBasis b
  constructor
  · intro hw
    exact ⟨(hw.asymptoticallyTight_of_isTight hLt).asymptoticallyFiniteDimBasis b,
      ((weakConv_iff_asymptoticallyFiniteDim_inner hLt).1 hw).2⟩
  · rintro ⟨hfd, hmarg⟩
    exact (weakConv_iff_asymptoticallyFiniteDim_inner hLt).2 ⟨hfd.asymptoticallyFiniteDim, hmarg⟩

/-- **Theorem 1.8.4, existence form** (the library's strengthening of p. 50; the form used in
Example 1.8.5, p. 50): in a Hilbert space, if a net is asymptotically finite-dimensional
(basis-free form) and each marginal `⟨Xα, h⟩` converges weakly to some Borel probability measure
`Q_h` on `ℝ`, then the net converges weakly to a tight Borel probability measure `L` with
marginals `L ∘ ⟨·, h⟩⁻¹ = Q_h`. The book's theorem presupposes the limit `X`; here it is
produced by Prohorov's theorem (along an ultrafilter) and identified by Lemma 1.8.3. -/
theorem exists_weakConv_of_asymptoticallyFiniteDim_inner [CompleteSpace H] [l.NeBot]
    (hfd : AsymptoticallyFiniteDim μ X l) {Q : H → Measure ℝ}
    [∀ h, IsProbabilityMeasure (Q h)]
    (hmarg : ∀ h : H, WeakConv μ (fun i ω => ⟪X i ω, h⟫) l (Q h)) :
    ∃ L : Measure H, IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv μ X l L ∧ ∀ h : H, L.map (fun x => ⟪x, h⟫) = Q h := by
  have hci : ∀ h : H, Continuous fun x : H => ⟪x, h⟫ := fun h =>
    continuous_id.inner continuous_const
  have hct : ∀ h : H, AsymptoticallyTight μ (fun i ω => ⟪X i ω, h⟫) l := fun h =>
    (hmarg h).asymptoticallyTight_of_isTight (isTight_of_polishSpace _)
  have htight := asymptoticallyTight_of_asymptoticallyFiniteDim hfd
    (hfd.asymptoticallyTight_norm hct)
  have hmeas : AsymptoticallyMeasurable μ X l :=
    htight.asymptoticallyMeasurable_iff_inner.2 fun h => (hmarg h).asymptoticallyMeasurable
  -- every limit point along an ultrafilter has the marginals `Q h`
  have hlim : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ ν : Measure H, IsProbabilityMeasure ν →
      WeakConv μ X U ν → ∀ h : H, ν.map (fun x => ⟪x, h⟫) = Q h := by
    intro U hU ν hν hwU h
    have : IsProbabilityMeasure (ν.map fun x => ⟪x, h⟫) :=
      (Measure.isProbabilityMeasure_map_iff (hci h).measurable.aemeasurable).2 inferInstance
    exact WeakConv.unique (hwU.map (g := fun x : H => ⟪x, h⟫) (hci h))
      fun f => (hmarg h f).mono_left hU
  obtain ⟨ν, hν, hνt, hwU⟩ := exists_weakConv_of_ultrafilter htight hmeas (Ultrafilter.of l)
    (Ultrafilter.of_le l)
  have hνm := hlim _ (Ultrafilter.of_le l) ν hν hwU
  refine ⟨ν, hν, hνt, weakConv_of_forall_ultrafilter_eq htight hmeas
    fun U hU ν' hν' hν't hwU' => ?_, hνm⟩
  exact eq_of_map_inner_eq hν't hνt fun h => (hlim U hU ν' hν' hwU' h).trans (hνm h).symm

/-- **Theorem 1.8.4, existence form, with the book's coordinate condition**: as
`exists_weakConv_of_asymptoticallyFiniteDim_inner`, for a Hilbert basis `(e_j)` and asymptotic
finite-dimensionality in the coordinate sense. -/
theorem exists_weakConv_of_asymptoticallyFiniteDimBasis_inner [l.NeBot] (b : HilbertBasis J ℝ H)
    (hfd : AsymptoticallyFiniteDimBasis μ X l b) {Q : H → Measure ℝ}
    [∀ h, IsProbabilityMeasure (Q h)]
    (hmarg : ∀ h : H, WeakConv μ (fun i ω => ⟪X i ω, h⟫) l (Q h)) :
    ∃ L : Measure H, IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      WeakConv μ X l L ∧ ∀ h : H, L.map (fun x => ⟪x, h⟫) = Q h := by
  have := completeSpace_of_hilbertBasis b
  exact exists_weakConv_of_asymptoticallyFiniteDim_inner hfd.asymptoticallyFiniteDim hmarg

end Theorem184

end EmpiricalProcess
