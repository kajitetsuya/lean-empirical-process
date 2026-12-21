/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.IntroductionMore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sparse nets, sparse quadratic forms and the Lasso: deterministic tools

Deterministic tools for Sections 4.2–4.4 of

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Vectors are `θ : Fin p → ℝ`, with `‖θ‖₂² = θ ⬝ᵥ θ`, `‖θ‖₁ = ∑ⱼ |θ j|` and
`‖θ‖₀ = #{j : θ j ≠ 0}`; quadratic forms are `θ ⬝ᵥ M *ᵥ θ`. The paper's sparse unit ball is
`Θ_k = {θ : ‖θ‖₀ ≤ k, ‖θ‖₂ ≤ 1}`.

## Main results

* `exists_isSparseNet`, `exists_isSparseNet_quarter`: sparse `ε`-nets of `Θ_k` with at most
  `C(p, k) ((2 + ε) / ε) ^ k` points, and the bound `(36 p / k) ^ k` for `ε = 1 / 4` used in the
  proof of Theorem 4.3 (p. 1446), where the paper cites Lemma 3.3 of Plan and Vershynin (2013).
* `abs_dotProduct_mulVec_le_of_isSparseNet`: the net reduction
  `|θᵀ M θ| ≤ (1 - 2ε)⁻¹ max_{x ∈ N} |xᵀ M x| ‖θ‖₂²` for `‖θ‖₀ ≤ k` (factor `2` for
  `ε = 1 / 4`), where the paper cites Proposition 2.2 of Vershynin (2012).
* `abs_dotProduct_mulVec_le_of_sparse`: if `|wᵀ M w| ≤ δ ‖w‖₂²` whenever `‖w‖₀ ≤ 2r`, then
  `|vᵀ M v| ≤ 2 δ (‖v‖₂² + ‖v‖₁² / r)` for every `v`. It replaces Lemma 12 of Loh and Wainwright
  (2012), constant `27`, in the proof of Theorem 4.4; `dotProduct_mulVec_ge_of_sparse` is the
  resulting restricted strong convexity bound.
* `lasso_error_le_of_restrictedEigenvalue`: Lemma E.1 (p. 1447), quoted in the paper from
  Theorem 11.1 of Hastie, Tibshirani and Wainwright (2015); `lasso_error_le_of_rsc` combines it
  with restricted strong convexity as in the proof of Theorem 4.5.

## Implementation notes

* The results the paper cites for these steps are proved here, not assumed.
* The peeling argument sorts the coordinates of `v` by absolute value (`Tuple.sort`) and cuts
  them into consecutive blocks of `r`; the `ℓ₂` norm of each block after the first is at most
  the `ℓ₁` norm of the previous block divided by `√r`.
* The nets come from maximal separated subsets of the unit balls of the coordinate subspaces and
  the volume bound for separated sets (Problem 2.1.7 of van der Vaart and Wellner).
-/

namespace EmpiricalProcess

open Matrix Finset

section Polarization

variable {p : ℕ}

/-- For a symmetric matrix, `vᵀ M u = uᵀ M v`. -/
theorem dotProduct_mulVec_comm_of_isSymm {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    (u v : Fin p → ℝ) : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ v := by
  have h : v ᵥ* M = M *ᵥ v := by
    rw [← vecMul_transpose, hM]
  rw [dotProduct_mulVec, h, dotProduct_comm]

theorem dotProduct_self_nonneg_real (v : Fin p → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)

/-- **Polarization.** If `M` is symmetric and `|wᵀ M w| ≤ R ‖w‖₂²` for the two vectors
`w = c u ± v` (`c > 0`), then `|uᵀ M v| ≤ (R / 2) (c ‖u‖₂² + ‖v‖₂² / c)`. -/
theorem abs_dotProduct_mulVec_le_of_quad {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    {P : (Fin p → ℝ) → Prop} {R : ℝ} (hR : ∀ w, P w → |w ⬝ᵥ M *ᵥ w| ≤ R * (w ⬝ᵥ w))
    {u v : Fin p → ℝ} {c : ℝ} (hc : 0 < c) (hp : P (c • u + v)) (hm : P (c • u - v)) :
    |u ⬝ᵥ M *ᵥ v| ≤ R / 2 * (c * (u ⬝ᵥ u) + (v ⬝ᵥ v) / c) := by
  have hs := dotProduct_mulVec_comm_of_isSymm hM u v
  have e1 : (c • u + v) ⬝ᵥ M *ᵥ (c • u + v) - (c • u - v) ⬝ᵥ M *ᵥ (c • u - v) =
      4 * c * (u ⬝ᵥ M *ᵥ v) := by
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, mulVec_add,
      mulVec_sub, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hs]
    ring
  have e2 : (c • u + v) ⬝ᵥ (c • u + v) + (c • u - v) ⬝ᵥ (c • u - v) =
      2 * (c ^ 2 * (u ⬝ᵥ u) + v ⬝ᵥ v) := by
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v u]
    ring
  have h4 : 4 * c * |u ⬝ᵥ M *ᵥ v| ≤ R * (2 * (c ^ 2 * (u ⬝ᵥ u) + v ⬝ᵥ v)) := by
    rw [← e2, mul_add]
    calc 4 * c * |u ⬝ᵥ M *ᵥ v| = |4 * c * (u ⬝ᵥ M *ᵥ v)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * c)]
      _ = |(c • u + v) ⬝ᵥ M *ᵥ (c • u + v) - (c • u - v) ⬝ᵥ M *ᵥ (c • u - v)| := by
          rw [e1]
      _ ≤ |(c • u + v) ⬝ᵥ M *ᵥ (c • u + v)| + |(c • u - v) ⬝ᵥ M *ᵥ (c • u - v)| :=
          abs_sub _ _
      _ ≤ _ := add_le_add (hR _ hp) (hR _ hm)
  have e3 : R / 2 * (c * (u ⬝ᵥ u) + (v ⬝ᵥ v) / c) =
      R * (2 * (c ^ 2 * (u ⬝ᵥ u) + v ⬝ᵥ v)) / (4 * c) := by
    field_simp
    ring
  rw [e3, le_div_iff₀ (by positivity)]
  linarith

end Polarization

section Net

variable {p : ℕ}

/-- `N` is a **sparse `ε`-net** at sparsity level `k`: every `θ ∈ ℝ^p` with `‖θ‖₀ ≤ k` and
`‖θ‖₂ ≤ 1` has a point `x ∈ N` with `‖x‖₂ ≤ 1` and `‖θ - x‖₂ ≤ ε`, both supported in one set of
at most `k` coordinates (the net of the proof of Theorem 4.3, p. 1445). -/
def IsSparseNet (N : Finset (Fin p → ℝ)) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ θ : Fin p → ℝ, (univ.filter fun j => θ j ≠ 0).card ≤ k → θ ⬝ᵥ θ ≤ 1 →
    ∃ x ∈ N, ∃ S : Finset (Fin p), S.card ≤ k ∧ (∀ j ∉ S, θ j = 0) ∧ (∀ j ∉ S, x j = 0) ∧
      x ⬝ᵥ x ≤ 1 ∧ (θ - x) ⬝ᵥ (θ - x) ≤ ε ^ 2

theorem card_filter_ne_zero_le_of_vanish {w : Fin p → ℝ} {S : Finset (Fin p)}
    (hw : ∀ j ∉ S, w j = 0) : (univ.filter fun j => w j ≠ 0).card ≤ S.card := by
  refine card_le_card fun j hj => ?_
  by_contra h
  exact (mem_filter.1 hj).2 (hw j h)

/-- `|θᵀ M θ| ≤ ∑_{j,l} |M(j, l)|` when `‖θ‖₂ ≤ 1`. -/
theorem abs_dotProduct_mulVec_le_sum_abs (M : Matrix (Fin p) (Fin p) ℝ) {θ : Fin p → ℝ}
    (hθ : θ ⬝ᵥ θ ≤ 1) : |θ ⬝ᵥ M *ᵥ θ| ≤ ∑ j, ∑ l, |M j l| := by
  have h1 : ∀ j, |θ j| ≤ 1 := by
    intro j
    have : θ j * θ j ≤ θ ⬝ᵥ θ :=
      single_le_sum (f := fun j => θ j * θ j) (fun j _ => mul_self_nonneg _) (mem_univ j)
    rw [← abs_mul_abs_self] at this
    nlinarith [abs_nonneg (θ j)]
  simp only [dotProduct, mulVec]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  calc |θ j| * |∑ l, M j l * θ l| ≤ 1 * ∑ l, |M j l| := by
        refine mul_le_mul (h1 j) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_))
          (abs_nonneg _) zero_le_one
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (h1 l)
    _ = _ := one_mul _

/-- **Net reduction** (the step of the proof of Theorem 4.3, p. 1446, that the paper attributes
to Proposition 2.2 of Vershynin, as cited there): for a symmetric `M` and a sparse `ε`-net `N`
(`0 < ε < 1 / 2`), if `|xᵀ M x| ≤ Λ` for every `x ∈ N`, then `|θᵀ M θ| ≤ Λ ‖θ‖₂² / (1 - 2ε)` for
every `θ` with `‖θ‖₀ ≤ k`. With `ε = 1 / 4` this is the paper's `RIPₙ(k) ≤ 2 Λₙ(k)`. -/
theorem abs_dotProduct_mulVec_le_of_isSparseNet {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) {N : Finset (Fin p → ℝ)} {k : ℕ} {ε Λ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hN : IsSparseNet N k ε) (hΛ : ∀ x ∈ N, |x ⬝ᵥ M *ᵥ x| ≤ Λ) {θ : Fin p → ℝ}
    (hθ : (univ.filter fun j => θ j ≠ 0).card ≤ k) :
    |θ ⬝ᵥ M *ᵥ θ| ≤ Λ / (1 - 2 * ε) * (θ ⬝ᵥ θ) := by
  classical
  set A : Set ℝ := {r | ∃ θ : Fin p → ℝ, (univ.filter fun j => θ j ≠ 0).card ≤ k ∧
    θ ⬝ᵥ θ ≤ 1 ∧ r = |θ ⬝ᵥ M *ᵥ θ|} with hA
  have hbdd : BddAbove A := ⟨∑ j, ∑ l, |M j l|, by
    rintro r ⟨θ, -, hθ1, rfl⟩
    exact abs_dotProduct_mulVec_le_sum_abs M hθ1⟩
  have h0A : (0 : ℝ) ∈ A := ⟨0, by simp, by simp, by simp⟩
  set R := sSup A with hR
  have hR0 : 0 ≤ R := le_csSup hbdd h0A
  -- homogeneity
  have hom : ∀ (w : Fin p → ℝ) (S : Finset (Fin p)), S.card ≤ k → (∀ j ∉ S, w j = 0) →
      |w ⬝ᵥ M *ᵥ w| ≤ R * (w ⬝ᵥ w) := by
    intro w S hS hw
    by_cases hw0 : w ⬝ᵥ w = 0
    · rw [dotProduct_self_eq_zero.1 hw0]
      simp
    have hpos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (dotProduct_self_nonneg_real w) (Ne.symm hw0)
    set a := √(w ⬝ᵥ w) with ha
    have ha0 : 0 < a := Real.sqrt_pos.2 hpos
    have ha2 : a ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hpos.le
    set u := a⁻¹ • w with hu
    have huu : u ⬝ᵥ u = 1 := by
      rw [hu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← ha2]
      field_simp
    have husupp : (univ.filter fun j => u j ≠ 0).card ≤ k :=
      (card_filter_ne_zero_le_of_vanish (S := S) fun j hj => by simp [hu, hw j hj]).trans hS
    have huA : |u ⬝ᵥ M *ᵥ u| ≤ R := le_csSup hbdd ⟨u, husupp, huu.le, rfl⟩
    have e : w ⬝ᵥ M *ᵥ w = a ^ 2 * (u ⬝ᵥ M *ᵥ u) := by
      rw [hu, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg a), ← ha2, mul_comm R]
    exact mul_le_mul_of_nonneg_left huA (sq_nonneg a)
  -- the key bound on the unit sparse ball
  have key : ∀ θ : Fin p → ℝ, (univ.filter fun j => θ j ≠ 0).card ≤ k → θ ⬝ᵥ θ ≤ 1 →
      |θ ⬝ᵥ M *ᵥ θ| ≤ Λ + 2 * ε * R := by
    intro θ hθk hθ1
    obtain ⟨x, hxN, S, hS, hθS, hxS, hxx, hz⟩ := hN θ hθk hθ1
    set z := θ - x with hzdef
    set y := θ + x with hydef
    have e : θ ⬝ᵥ M *ᵥ θ - x ⬝ᵥ M *ᵥ x = z ⬝ᵥ M *ᵥ y := by
      have hs := dotProduct_mulVec_comm_of_isSymm hM θ x
      simp only [hzdef, hydef, sub_dotProduct, mulVec_add, dotProduct_add]
      rw [hs]
      ring
    have hc : (0 : ℝ) < 2 / ε := by positivity
    have hP : ∀ w : Fin p → ℝ, (∀ j ∉ S, w j = 0) → |w ⬝ᵥ M *ᵥ w| ≤ R * (w ⬝ᵥ w) :=
      fun w hw => hom w S hS hw
    have hpol := abs_dotProduct_mulVec_le_of_quad hM (P := fun w => ∀ j ∉ S, w j = 0) hP
      (u := z) (v := y) hc
      (fun j hj => by simp [hzdef, hydef, hθS j hj, hxS j hj])
      (fun j hj => by simp [hzdef, hydef, hθS j hj, hxS j hj])
    have hyz : y ⬝ᵥ y + z ⬝ᵥ z = 2 * (θ ⬝ᵥ θ) + 2 * (x ⬝ᵥ x) := by
      simp only [hzdef, hydef, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub]
      rw [dotProduct_comm x θ]
      ring
    have hyy : y ⬝ᵥ y ≤ 4 := by
      have := dotProduct_self_nonneg_real z
      linarith
    have hzy : |z ⬝ᵥ M *ᵥ y| ≤ 2 * ε * R := by
      refine hpol.trans ?_
      have h1 : 2 / ε * (z ⬝ᵥ z) ≤ 2 / ε * ε ^ 2 := by gcongr
      have h2 : y ⬝ᵥ y / (2 / ε) ≤ 4 / (2 / ε) := by gcongr
      have h3 : 2 / ε * ε ^ 2 + 4 / (2 / ε) = 4 * ε := by
        field_simp
        ring
      calc R / 2 * (2 / ε * (z ⬝ᵥ z) + y ⬝ᵥ y / (2 / ε))
          ≤ R / 2 * (2 / ε * ε ^ 2 + 4 / (2 / ε)) := by gcongr
        _ = 2 * ε * R := by rw [h3]; ring
    have hx := hΛ x hxN
    calc |θ ⬝ᵥ M *ᵥ θ| = |x ⬝ᵥ M *ᵥ x + z ⬝ᵥ M *ᵥ y| := by rw [← e]; ring_nf
      _ ≤ |x ⬝ᵥ M *ᵥ x| + |z ⬝ᵥ M *ᵥ y| := abs_add_le _ _
      _ ≤ Λ + 2 * ε * R := add_le_add hx hzy
  have hRle : R ≤ Λ + 2 * ε * R := by
    refine csSup_le ⟨0, h0A⟩ ?_
    rintro r ⟨θ, hθk, hθ1, rfl⟩
    exact key θ hθk hθ1
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hRΛ : R ≤ Λ / (1 - 2 * ε) := by
    rw [le_div_iff₀ h12]
    linarith
  calc |θ ⬝ᵥ M *ᵥ θ| ≤ R * (θ ⬝ᵥ θ) :=
        hom θ _ hθ fun j hj => by simpa using hj
    _ ≤ Λ / (1 - 2 * ε) * (θ ⬝ᵥ θ) :=
        mul_le_mul_of_nonneg_right hRΛ (dotProduct_self_nonneg_real θ)

/-- Extension by zero from the coordinates in `S`. -/
private noncomputable def extendByZero (S : Finset (Fin p)) (y : EuclideanSpace ℝ S) :
    Fin p → ℝ :=
  fun j => if h : j ∈ S then y ⟨j, h⟩ else 0

private theorem sum_eq_sum_coe_of_vanish (S : Finset (Fin p)) (f : Fin p → ℝ)
    (hf : ∀ j ∉ S, f j = 0) : ∑ j, f j = ∑ j : S, f j := by
  rw [Finset.sum_coe_sort]
  exact (Finset.sum_subset (subset_univ S) fun j _ hj => hf j hj).symm

/-- **Sparse nets** (the cardinality bound the paper takes from Lemma 3.3 of Plan and
Vershynin, as cited in the proof of Theorem 4.3, p. 1446), for any `0 < ε`: there is a sparse
`ε`-net with at most `C(p, k) ((2 + ε) / ε) ^ k` points. Proof: a maximal `ε`-separated subset of
the unit ball of each `k`-coordinate subspace (volume bound, Problem 2.1.7 of van der Vaart and
Wellner). -/
theorem exists_isSparseNet {k : ℕ} (hkp : k ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (Fin p → ℝ), (N.card : ℝ) ≤ p.choose k * ((2 + ε) / ε) ^ k ∧
      IsSparseNet N k ε := by
  classical
  set ε' : NNReal := ⟨ε, hε.le⟩ with hε'
  have hε'0 : 0 < ε' := by
    rw [← NNReal.coe_pos]
    exact hε
  set T : ∀ S : Finset (Fin p), Set (EuclideanSpace ℝ S) := fun S =>
    Metric.maximalSeparatedSet ε' (Metric.closedBall (0 : EuclideanSpace ℝ S) 1) with hT
  have hpack : ∀ S : Finset (Fin p),
      (Metric.packingNumber ε' (Metric.closedBall (0 : EuclideanSpace ℝ S) 1) : ENNReal) ≤
        ENNReal.ofReal (((2 + ε) / ε) ^ S.card) := by
    intro S
    have h := packingNumber_closedBall_le (E := EuclideanSpace ℝ S) hε'0 0 zero_le_one
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [finrank_euclideanSpace, Fintype.card_coe, mul_one]
    rfl
  have hfin : ∀ S : Finset (Fin p),
      Metric.packingNumber ε' (Metric.closedBall (0 : EuclideanSpace ℝ S) 1) ≠ ⊤ := by
    intro S h
    have := hpack S
    rw [h] at this
    simp at this
  have hTfin : ∀ S, (T S).Finite := fun S =>
    Set.encard_ne_top_iff.1 (by rw [hT, Metric.encard_maximalSeparatedSet (hfin S)]; exact hfin S)
  have hTcard : ∀ S, (((hTfin S).toFinset.card : ℕ) : ℝ) ≤ ((2 + ε) / ε) ^ S.card := by
    intro S
    have h1 : ((hTfin S).toFinset.card : ENNReal) =
        (Metric.packingNumber ε' (Metric.closedBall (0 : EuclideanSpace ℝ S) 1) : ENNReal) := by
      rw [← Metric.encard_maximalSeparatedSet (hfin S), (hTfin S).encard_eq_coe_toFinset_card]
      rfl
    have h2 := (hpack S)
    rw [← h1, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    exact h2
  set N : Finset (Fin p → ℝ) := (powersetCard k univ).biUnion fun S =>
    (hTfin S).toFinset.image (extendByZero S) with hN
  refine ⟨N, ?_, ?_⟩
  · have hc : N.card ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin p)),
        ((hTfin S).toFinset.image (extendByZero S)).card := card_biUnion_le
    calc (N.card : ℝ) ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin p)),
          (((hTfin S).toFinset.image (extendByZero S)).card : ℝ) := by exact_mod_cast hc
      _ ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin p)), ((2 + ε) / ε) ^ k := by
          refine sum_le_sum fun S hS => ?_
          rw [(mem_powersetCard.1 hS).2.symm]
          exact (Nat.cast_le.2 card_image_le).trans (hTcard S)
      _ = p.choose k * ((2 + ε) / ε) ^ k := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro θ hθk hθ1
    obtain ⟨S, hsub, -, hSk⟩ := exists_subsuperset_card_eq (subset_univ _) hθk
      (by simpa using hkp)
    have hθS : ∀ j ∉ S, θ j = 0 := by
      intro j hj
      by_contra h
      exact hj (hsub (mem_filter.2 ⟨mem_univ j, h⟩))
    set y : EuclideanSpace ℝ S := WithLp.toLp 2 (fun j : S => θ j) with hy
    have hyn : ‖y‖ ^ 2 = θ ⬝ᵥ θ := by
      rw [EuclideanSpace.real_norm_sq_eq, dotProduct,
        sum_eq_sum_coe_of_vanish S _ fun j hj => by simp [hθS j hj]]
      simp [hy, sq]
    have hyB : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ S) 1 := by
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg y]
    obtain ⟨z, hzT, hyz⟩ := Metric.isCover_maximalSeparatedSet (hfin S) hyB
    have hzB : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ S) 1 :=
      Metric.maximalSeparatedSet_subset hzT
    have hdist : dist y z ≤ ε := dist_le_coe.2 (edist_le_coe.1 hyz)
    set x := extendByZero S z with hx
    have hxS : ∀ j ∉ S, x j = 0 := fun j hj => by simp [hx, extendByZero, hj]
    have hxapp : ∀ j : S, x j = z j := fun j => by simp [hx, extendByZero]
    refine ⟨x, ?_, S, hSk.le, hθS, hxS, ?_, ?_⟩
    · exact mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hSk⟩,
        mem_image.2 ⟨z, (hTfin S).mem_toFinset.2 hzT, rfl⟩⟩
    · have : x ⬝ᵥ x = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, dotProduct,
          sum_eq_sum_coe_of_vanish S _ fun j hj => by simp [hxS j hj]]
        simp [hxapp, sq]
      rw [this]
      have := mem_closedBall_zero_iff.1 hzB
      nlinarith [norm_nonneg z]
    · have : (θ - x) ⬝ᵥ (θ - x) = ‖y - z‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, dotProduct,
          sum_eq_sum_coe_of_vanish S _ fun j hj => by simp [hxS j hj, hθS j hj]]
        simp [hxapp, hy, sq]
      rw [this, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg hdist 2

/-- **Sparse `1/4`-nets** with the paper's cardinality bound (proof of Theorem 4.3, p. 1446):
for `1 ≤ k ≤ p` there is a sparse `1/4`-net with at most `(36 p / k) ^ k` points. Here
`C(p, k) 9 ^ k ≤ (9 e p / k) ^ k ≤ (36 p / k) ^ k`. -/
theorem exists_isSparseNet_quarter {k : ℕ} (hk : 0 < k) (hkp : k ≤ p) :
    ∃ N : Finset (Fin p → ℝ), (N.card : ℝ) ≤ (36 * p / k) ^ k ∧ IsSparseNet N k (1 / 4) := by
  obtain ⟨N, hN, hnet⟩ := exists_isSparseNet hkp (ε := 1 / 4) (by norm_num)
  refine ⟨N, hN.trans ?_, hnet⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h9 : (2 + 1 / 4 : ℝ) / (1 / 4) = 9 := by norm_num
  rw [h9]
  have hch : (p.choose k : ℝ) ≤ (p : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k p
  have hfac : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hinv : 1 / (k.factorial : ℝ) ≤ Real.exp 1 ^ k / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hkf hkk, one_mul]
    rw [div_le_iff₀ hkf] at hfac
    linarith
  have he : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  calc (p.choose k : ℝ) * 9 ^ k ≤ (p : ℝ) ^ k / k.factorial * 9 ^ k := by gcongr
    _ = (p : ℝ) ^ k * (1 / k.factorial) * 9 ^ k := by ring
    _ ≤ (p : ℝ) ^ k * (Real.exp 1 ^ k / (k : ℝ) ^ k) * 9 ^ k := by gcongr
    _ = (9 * Real.exp 1 * p / k) ^ k := by
        rw [div_pow, mul_pow, mul_pow]
        ring
    _ ≤ (36 * p / k) ^ k := by
        gcongr
        nlinarith [Real.exp_pos 1]

end Net

section Peeling

variable {p : ℕ}

/-- The part of `v` on the block `{a : a / r = l}` of `r` consecutive coordinates. -/
private noncomputable def blockPart (r l : ℕ) (v : Fin p → ℝ) : Fin p → ℝ :=
  fun a => if (a : ℕ) / r = l then v a else 0

private theorem card_block_le {r : ℕ} (hr : 0 < r) (l : ℕ) :
    (univ.filter fun a : Fin p => (a : ℕ) / r = l).card ≤ r := by
  calc (univ.filter fun a : Fin p => (a : ℕ) / r = l).card
      ≤ (Finset.Ico (l * r) (l * r + r)).card := by
        refine card_le_card_of_injOn (fun a => (a : ℕ)) ?_ (fun a _ b _ h => Fin.ext h)
        intro a ha
        have h := (mem_filter.1 ha).2
        have h1 := Nat.div_mul_le_self (a : ℕ) r
        have h2 := Nat.lt_div_mul_add (a := (a : ℕ)) hr
        rw [h] at h1 h2
        simp only [coe_Ico, Set.mem_Ico]
        exact ⟨h1, h2⟩
    _ = r := by simp

private theorem le_card_block {r : ℕ} (l : ℕ) {b : Fin p} (hb : (b : ℕ) / r = l + 1) :
    r ≤ (univ.filter fun a : Fin p => (a : ℕ) / r = l).card := by
  have hb1 := Nat.div_mul_le_self (b : ℕ) r
  rw [hb, add_mul, one_mul] at hb1
  have hlt : ∀ i ∈ Finset.Ico (l * r) (l * r + r), i < p := fun i hi => by
    have := (mem_Ico.1 hi).2
    have := b.2
    omega
  calc r = (Finset.Ico (l * r) (l * r + r)).card := by simp
    _ ≤ _ := by
        refine card_le_card_of_injOn (fun i => if h : i < p then (⟨i, h⟩ : Fin p) else b)
          ?_ ?_
        · intro i hi
          have hip := hlt i hi
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hip, ↓reduceDIte]
          have h1 := (mem_Ico.1 hi).1
          have h2 := (mem_Ico.1 hi).2
          exact Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)
        · intro i hi j hj hij
          simp only [hlt i hi, hlt j hj, ↓reduceDIte, Fin.mk.injEq] at hij
          exact hij

/-- The peeling bound for vectors with decreasing absolute coordinates. -/
private theorem abs_dotProduct_mulVec_le_of_antitone {r : ℕ} (hr : 0 < r)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ w : Fin p → ℝ, (univ.filter fun j => w j ≠ 0).card ≤ 2 * r →
      |w ⬝ᵥ M *ᵥ w| ≤ δ * (w ⬝ᵥ w))
    {v : Fin p → ℝ} (hv : Antitone fun a => |v a|) :
    |v ⬝ᵥ M *ᵥ v| ≤ 2 * δ * (v ⬝ᵥ v + (∑ j, |v j|) ^ 2 / r) := by
  classical
  set L := p / r + 1 with hL
  set w : ℕ → Fin p → ℝ := fun l => blockPart r l v with hw
  set B : ℕ → Finset (Fin p) := fun l => univ.filter fun a : Fin p => (a : ℕ) / r = l with hB
  have hwB : ∀ l, ∀ j ∉ B l, w l j = 0 := fun l j hj => by
    simp only [hB, mem_filter, mem_univ, true_and] at hj
    simp [hw, blockPart, hj]
  have hsum : ∑ l ∈ range L, w l = v := by
    funext a
    rw [Finset.sum_apply]
    simp only [hw, blockPart]
    rw [Finset.sum_ite_eq]
    have : (a : ℕ) / r < L := by
      have := Nat.div_le_div_right (c := r) a.2.le
      omega
    simp [this]
  set a : ℕ → ℝ := fun l => √(w l ⬝ᵥ w l) with ha
  have ha0 : ∀ l, 0 ≤ a l := fun l => Real.sqrt_nonneg _
  have hsq : ∀ l, a l ^ 2 = w l ⬝ᵥ w l := fun l => Real.sq_sqrt (dotProduct_self_nonneg_real _)
  -- pairwise bound
  have hpair : ∀ l m, |w l ⬝ᵥ M *ᵥ w m| ≤ δ * a l * a m := by
    intro l m
    by_cases hl : a l = 0
    · have : w l = 0 := dotProduct_self_eq_zero.1 (by rw [← hsq, hl]; ring)
      simp [this, hl]
    by_cases hm : a m = 0
    · have : w m = 0 := dotProduct_self_eq_zero.1 (by rw [← hsq, hm]; ring)
      simp [this, hm]
    have hl0 : 0 < a l := lt_of_le_of_ne (ha0 l) (Ne.symm hl)
    have hm0 : 0 < a m := lt_of_le_of_ne (ha0 m) (Ne.symm hm)
    have hP : ∀ c : ℝ, (univ.filter fun j => (c • w l + w m) j ≠ 0).card ≤ 2 * r ∧
        (univ.filter fun j => (c • w l - w m) j ≠ 0).card ≤ 2 * r := by
      intro c
      have hbl := card_block_le (p := p) hr l
      have hbm := card_block_le (p := p) hr m
      have hcard : (B l ∪ B m).card ≤ 2 * r :=
        (card_union_le _ _).trans (by simp only [hB]; omega)
      constructor
      · refine (card_filter_ne_zero_le_of_vanish fun j hj => ?_).trans hcard
        rw [mem_union, not_or] at hj
        simp [hwB l j hj.1, hwB m j hj.2]
      · refine (card_filter_ne_zero_le_of_vanish fun j hj => ?_).trans hcard
        rw [mem_union, not_or] at hj
        simp [hwB l j hj.1, hwB m j hj.2]
    have hc : 0 < a m / a l := div_pos hm0 hl0
    have h := abs_dotProduct_mulVec_le_of_quad hM
      (P := fun w => (univ.filter fun j => w j ≠ 0).card ≤ 2 * r) hδ hc
      (hP (a m / a l)).1 (hP (a m / a l)).2
    refine h.trans (le_of_eq ?_)
    rw [← hsq l, ← hsq m]
    field_simp
    ring
  -- the quadratic form as a double sum
  have hexp : v ⬝ᵥ M *ᵥ v = ∑ l ∈ range L, ∑ m ∈ range L, w l ⬝ᵥ M *ᵥ w m := by
    conv_lhs => rw [← hsum]
    rw [mulVec_sum, sum_dotProduct]
    exact sum_congr rfl fun l _ => dotProduct_sum _ _ _
  have hquad : |v ⬝ᵥ M *ᵥ v| ≤ δ * (∑ l ∈ range L, a l) ^ 2 := by
    rw [hexp, sq, sum_mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
    rw [← mul_assoc]
    exact hpair l m
  -- the first block
  have ha0v : a 0 ≤ √(v ⬝ᵥ v) := by
    refine Real.sqrt_le_sqrt (sum_le_sum fun j _ => ?_)
    simp only [hw, blockPart]
    split_ifs
    · exact le_rfl
    · simp [mul_self_nonneg]
  -- later blocks
  set Sb : ℕ → ℝ := fun l => ∑ j ∈ B l, |v j| with hSb
  have hSb0 : ∀ l, 0 ≤ Sb l := fun l => sum_nonneg fun j _ => abs_nonneg _
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hnext : ∀ l, a (l + 1) ≤ Sb l / √r := by
    intro l
    have hww : w (l + 1) ⬝ᵥ w (l + 1) ≤ Sb l ^ 2 / r := by
      by_cases hne : (B (l + 1)).Nonempty
      · obtain ⟨b, hb⟩ := hne
        have hb' : (b : ℕ) / r = l + 1 := (mem_filter.1 hb).2
        have hcardl : (r : ℝ) ≤ (B l).card := by exact_mod_cast le_card_block l hb'
        have hpt : ∀ j ∈ B (l + 1), (r : ℝ) * |v j| ≤ Sb l := by
          intro j hj
          have hj' : (j : ℕ) / r = l + 1 := (mem_filter.1 hj).2
          have hj1 := Nat.div_mul_le_self (j : ℕ) r
          rw [hj', add_mul, one_mul] at hj1
          calc (r : ℝ) * |v j| ≤ (B l).card * |v j| := by gcongr
            _ = ∑ i ∈ B l, |v j| := by rw [sum_const, nsmul_eq_mul]
            _ ≤ Sb l := by
                refine sum_le_sum fun i hi => hv ?_
                have hi' : (i : ℕ) / r = l := (mem_filter.1 hi).2
                have hi2 := Nat.lt_div_mul_add (a := (i : ℕ)) hr
                rw [hi'] at hi2
                exact Fin.le_iff_val_le_val.2 (by omega)
        have e : w (l + 1) ⬝ᵥ w (l + 1) = ∑ j ∈ B (l + 1), v j ^ 2 := by
          rw [dotProduct, ← sum_subset (subset_univ (B (l + 1))) fun j _ hj => by
            simp [hwB (l + 1) j hj]]
          refine sum_congr rfl fun j hj => ?_
          have hj' : (j : ℕ) / r = l + 1 := (mem_filter.1 hj).2
          simp [hw, blockPart, hj', sq]
        rw [e]
        calc ∑ j ∈ B (l + 1), v j ^ 2 ≤ ∑ j ∈ B (l + 1), (Sb l / r) ^ 2 := by
              refine sum_le_sum fun j hj => ?_
              have h1 := hpt j hj
              have h2 : |v j| ≤ Sb l / r := by rw [le_div_iff₀ hr0]; linarith
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = (B (l + 1)).card * (Sb l / r) ^ 2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ r * (Sb l / r) ^ 2 := by
              gcongr
              exact_mod_cast card_block_le hr (l + 1)
          _ = Sb l ^ 2 / r := by field_simp
      · rw [not_nonempty_iff_eq_empty] at hne
        have : w (l + 1) = 0 := funext fun j => hwB (l + 1) j (by simp [hne])
        rw [this, zero_dotProduct]
        positivity
    calc a (l + 1) ≤ √(Sb l ^ 2 / r) := Real.sqrt_le_sqrt hww
      _ = Sb l / √r := by rw [Real.sqrt_div' _ hr0.le, Real.sqrt_sq (hSb0 l)]
  have htot : ∑ l ∈ range L, Sb l = ∑ j, |v j| := by
    rw [hSb]
    refine sum_fiberwise_of_maps_to (g := fun a : Fin p => (a : ℕ) / r) (fun j _ => ?_) _
    have := Nat.div_le_div_right (c := r) j.2.le
    simp only [mem_range]
    omega
  have hsumA : ∑ l ∈ range L, a l ≤ √(v ⬝ᵥ v) + (∑ j, |v j|) / √r := by
    rw [hL, sum_range_succ']
    have h1 : ∑ l ∈ range (p / r), a (l + 1) ≤ ∑ l ∈ range (p / r), Sb l / √r :=
      sum_le_sum fun l _ => hnext l
    have h2 : ∑ l ∈ range (p / r), Sb l ≤ ∑ j, |v j| := by
      rw [← htot, hL, sum_range_succ]
      linarith [hSb0 (p / r)]
    rw [← sum_div] at h1
    have h3 : (∑ l ∈ range (p / r), Sb l) / √r ≤ (∑ j, |v j|) / √r :=
      div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)
    linarith
  have hA0 : 0 ≤ ∑ l ∈ range L, a l := sum_nonneg fun l _ => ha0 l
  have hsr : √(r : ℝ) ^ 2 = r := Real.sq_sqrt hr0.le
  have hvv : √(v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dotProduct_self_nonneg_real v)
  have hsq2 : (∑ l ∈ range L, a l) ^ 2 ≤ 2 * (v ⬝ᵥ v + (∑ j, |v j|) ^ 2 / r) := by
    calc (∑ l ∈ range L, a l) ^ 2 ≤ (√(v ⬝ᵥ v) + (∑ j, |v j|) / √r) ^ 2 :=
          pow_le_pow_left₀ hA0 hsumA 2
      _ ≤ 2 * (√(v ⬝ᵥ v) ^ 2 + ((∑ j, |v j|) / √r) ^ 2) := by
          nlinarith [sq_nonneg (√(v ⬝ᵥ v) - (∑ j, |v j|) / √r)]
      _ = 2 * (v ⬝ᵥ v + (∑ j, |v j|) ^ 2 / r) := by rw [hvv, div_pow, hsr]
  calc |v ⬝ᵥ M *ᵥ v| ≤ δ * (∑ l ∈ range L, a l) ^ 2 := hquad
    _ ≤ δ * (2 * (v ⬝ᵥ v + (∑ j, |v j|) ^ 2 / r)) := mul_le_mul_of_nonneg_left hsq2 hδ0
    _ = _ := by ring

/-- **Sparse quadratic forms control all quadratic forms** (the deterministic step of the proof
of Theorem 4.4, Appendix E.3, p. 1446, where the paper uses Lemma 12 of Loh and Wainwright
(2012) with the constant `27`). If `M` is symmetric and `|wᵀ M w| ≤ δ ‖w‖₂²` for every `w` with
`‖w‖₀ ≤ 2r` (`r ≥ 1`, `δ ≥ 0`), then `|vᵀ M v| ≤ 2 δ (‖v‖₂² + ‖v‖₁² / r)` for every `v ∈ ℝ^p`.
The proof splits `v` into blocks of `r` coordinates of decreasing absolute value. -/
theorem abs_dotProduct_mulVec_le_of_sparse {r : ℕ} (hr : 0 < r)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ w : Fin p → ℝ, (univ.filter fun j => w j ≠ 0).card ≤ 2 * r →
      |w ⬝ᵥ M *ᵥ w| ≤ δ * (w ⬝ᵥ w))
    (v : Fin p → ℝ) :
    |v ⬝ᵥ M *ᵥ v| ≤ 2 * δ * (v ⬝ᵥ v + (∑ j, |v j|) ^ 2 / r) := by
  classical
  set σ := Tuple.sort fun a => OrderDual.toDual |v a| with hσ
  have hmono := Tuple.monotone_sort fun a => OrderDual.toDual |v a|
  have hanti : Antitone fun a => |(v ∘ σ) a| := by
    have : Monotone (OrderDual.toDual ∘ fun a => |(v ∘ σ) a|) := hmono
    exact monotone_toDual_comp_iff.1 this
  set M' := M.submatrix σ σ with hM'
  have hquad : ∀ u : Fin p → ℝ, (u ∘ σ) ⬝ᵥ M' *ᵥ (u ∘ σ) = u ⬝ᵥ M *ᵥ u := by
    intro u
    rw [hM', submatrix_mulVec_equiv]
    have : (u ∘ σ) ∘ σ.symm = u := by
      funext j
      simp
    rw [this]
    exact comp_equiv_dotProduct_comp_equiv _ _ _
  have hdot : ∀ u : Fin p → ℝ, (u ∘ σ) ⬝ᵥ (u ∘ σ) = u ⬝ᵥ u := fun u =>
    comp_equiv_dotProduct_comp_equiv _ _ _
  have hδ' : ∀ w : Fin p → ℝ, (univ.filter fun j => w j ≠ 0).card ≤ 2 * r →
      |w ⬝ᵥ M' *ᵥ w| ≤ δ * (w ⬝ᵥ w) := by
    intro w hw
    set u : Fin p → ℝ := w ∘ σ.symm with hu
    have hwu : w = u ∘ σ := by
      funext j
      simp [hu]
    have hcard : (univ.filter fun j => u j ≠ 0).card ≤ 2 * r := by
      refine le_trans (card_le_card_of_injOn σ.symm ?_ ?_) hw
      · intro j hj
        simpa [hu] using hj
      · intro i _ j _ h
        exact σ.symm.injective h
    rw [hwu, hquad, hdot]
    exact hδ u hcard
  have h := abs_dotProduct_mulVec_le_of_antitone hr (hM.submatrix σ) hδ0 hδ' hanti
  rw [hquad, hdot] at h
  have hl1 : ∑ j, |(v ∘ σ) j| = ∑ j, |v j| := Equiv.sum_comp σ fun j => |v j|
  rwa [hl1] at h

/-- **Restricted strong convexity from sparse deviations** (the deterministic form of
Theorem 4.4, p. 1412): if `Σ̂ - Σ` is symmetric and `|wᵀ (Σ̂ - Σ) w| ≤ δ ‖w‖₂²` for every `w`
with `‖w‖₀ ≤ 2r` (`r ≥ 1`, `δ ≥ 0`), then for every `θ`,
`θᵀ Σ̂ θ ≥ θᵀ Σ θ - 2 δ ‖θ‖₂² - 2 δ ‖θ‖₁² / r`. -/
theorem dotProduct_mulVec_ge_of_sparse {r : ℕ} (hr : 0 < r)
    {Sh Sg : Matrix (Fin p) (Fin p) ℝ} (hM : (Sh - Sg).IsSymm) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ w : Fin p → ℝ, (univ.filter fun j => w j ≠ 0).card ≤ 2 * r →
      |w ⬝ᵥ (Sh - Sg) *ᵥ w| ≤ δ * (w ⬝ᵥ w))
    (θ : Fin p → ℝ) :
    θ ⬝ᵥ Sg *ᵥ θ - 2 * δ * (θ ⬝ᵥ θ) - 2 * δ * (∑ j, |θ j|) ^ 2 / r ≤ θ ⬝ᵥ Sh *ᵥ θ := by
  have h := abs_dotProduct_mulVec_le_of_sparse hr hM hδ0 hδ θ
  rw [sub_mulVec, dotProduct_sub] at h
  have := neg_abs_le (θ ⬝ᵥ Sh *ᵥ θ - θ ⬝ᵥ Sg *ᵥ θ)
  have e : 2 * δ * (θ ⬝ᵥ θ + (∑ j, |θ j|) ^ 2 / r) =
      2 * δ * (θ ⬝ᵥ θ) + 2 * δ * (∑ j, |θ j|) ^ 2 / r := by ring
  linarith

end Peeling

section Lasso

variable {n p : ℕ}

/-- The **Lasso objective** (4.29): `(2n)⁻¹ ∑ᵢ (Yᵢ - Xᵢᵀ β)² + λ ‖β‖₁`. -/
noncomputable def lassoObjective (X : Fin n → Fin p → ℝ) (Y : Fin n → ℝ) (lam : ℝ)
    (β : Fin p → ℝ) : ℝ :=
  (∑ i, (Y i - X i ⬝ᵥ β) ^ 2) / (2 * n) + lam * ∑ j, |β j|

/-- **Lasso oracle inequality** (Lemma E.1, p. 1447, which the paper quotes from Theorem 11.1 of
Hastie, Tibshirani and Wainwright (2015)). Let `β₀` vanish outside `S`, let
`λ ≥ 2 ‖n⁻¹ ∑ᵢ Xᵢ (Yᵢ - Xᵢᵀ β₀)‖_∞` with `λ > 0`, and suppose the restricted eigenvalue
condition `n⁻¹ ∑ᵢ (Xᵢᵀ θ)² ≥ γ ‖θ‖₂²` holds on the cone `‖θ_{Sᶜ}‖₁ ≤ 3 ‖θ_S‖₁` (`γ > 0`). Then
every `β̂` whose Lasso objective is at most that of `β₀` (in particular every Lasso minimizer)
satisfies `‖β̂ - β₀‖₂ ≤ 3 √|S| λ / γ`. The paper states the restricted eigenvalue condition for
all `|S| ≤ k`; only the support of `β₀` is used. -/
theorem lasso_error_le_of_restrictedEigenvalue (hn : 0 < n) (X : Fin n → Fin p → ℝ)
    (Y : Fin n → ℝ) {β₀ β : Fin p → ℝ} {lam γ : ℝ} (S : Finset (Fin p))
    (hβ₀ : ∀ j ∉ S, β₀ j = 0) (hlam : 0 < lam) (hγ : 0 < γ)
    (hgrad : ∀ j, 2 * |(∑ i, X i j * (Y i - X i ⬝ᵥ β₀)) / n| ≤ lam)
    (hRE : ∀ θ : Fin p → ℝ, ∑ j ∈ Sᶜ, |θ j| ≤ 3 * ∑ j ∈ S, |θ j| →
      γ * (θ ⬝ᵥ θ) ≤ (∑ i, (X i ⬝ᵥ θ) ^ 2) / n)
    (hmin : lassoObjective X Y lam β ≤ lassoObjective X Y lam β₀) :
    √((β - β₀) ⬝ᵥ (β - β₀)) ≤ 3 * √S.card * lam / γ := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Δ := β - β₀ with hΔ
  set e : Fin n → ℝ := fun i => Y i - X i ⬝ᵥ β₀ with he
  set g : Fin p → ℝ := fun j => (∑ i, X i j * e i) / n with hg
  set Q := (∑ i, (X i ⬝ᵥ Δ) ^ 2) / n with hQ
  have hQ0 : 0 ≤ Q := div_nonneg (sum_nonneg fun i _ => sq_nonneg _) hn0.le
  set A := ∑ j ∈ S, |Δ j| with hA
  set Bc := ∑ j ∈ Sᶜ, |Δ j| with hBc
  -- the basic inequality
  have hres : ∀ i, Y i - X i ⬝ᵥ β = e i - X i ⬝ᵥ Δ := fun i => by
    simp only [he, hΔ, dotProduct_sub]
    ring
  have hcross : (∑ i, e i * (X i ⬝ᵥ Δ)) / n = ∑ j, g j * Δ j := by
    simp only [hg, dotProduct, mul_sum, sum_div, div_mul_eq_mul_div, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring
  have hobj : Q / 2 ≤ ∑ j, g j * Δ j + lam * (∑ j, |β₀ j| - ∑ j, |β j|) := by
    unfold lassoObjective at hmin
    simp only [hres] at hmin
    have e2 : ∑ i, (e i - X i ⬝ᵥ Δ) ^ 2 =
        ∑ i, e i ^ 2 - 2 * ∑ i, e i * (X i ⬝ᵥ Δ) + ∑ i, (X i ⬝ᵥ Δ) ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e2] at hmin
    have hcross' : ∑ i, e i * (X i ⬝ᵥ Δ) = n * ∑ j, g j * Δ j := by
      rw [← hcross]
      field_simp
    rw [hcross'] at hmin
    have : (∑ i, e i ^ 2 - 2 * (n * ∑ j, g j * Δ j) + ∑ i, (X i ⬝ᵥ Δ) ^ 2) / (2 * n) =
        (∑ i, e i ^ 2) / (2 * n) - ∑ j, g j * Δ j + Q / 2 := by
      rw [hQ]
      field_simp
    rw [this] at hmin
    simp only [he] at hmin
    linarith
  -- the gradient term
  have hgΔ : ∑ j, g j * Δ j ≤ lam / 2 * (A + Bc) := by
    rw [hA, hBc, sum_add_sum_compl, mul_sum]
    refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [abs_mul]
    have := hgrad j
    have hgj : |g j| ≤ lam / 2 := by simp only [hg, he]; linarith
    exact mul_le_mul_of_nonneg_right hgj (abs_nonneg _)
  -- the penalty term
  have hpen : ∑ j, |β₀ j| - ∑ j, |β j| ≤ A - Bc := by
    rw [← sum_add_sum_compl S fun j => |β₀ j|, ← sum_add_sum_compl S fun j => |β j|]
    have h1 : ∑ j ∈ S, |β₀ j| - ∑ j ∈ S, |β j| ≤ A := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      have := abs_sub_abs_le_abs_sub (β₀ j) (β j)
      rw [abs_sub_comm] at this
      simpa [hΔ] using this
    have h2 : ∑ j ∈ Sᶜ, |β j| = Bc := by
      refine sum_congr rfl fun j hj => ?_
      simp [hΔ, hβ₀ j (mem_compl.1 hj)]
    have h3 : ∑ j ∈ Sᶜ, |β₀ j| = 0 :=
      sum_eq_zero fun j hj => by simp [hβ₀ j (mem_compl.1 hj)]
    linarith
  have hmain : Q / 2 ≤ 3 * lam / 2 * A - lam / 2 * Bc := by
    have := mul_le_mul_of_nonneg_left hpen hlam.le
    nlinarith
  have hcone : Bc ≤ 3 * A := by
    have : lam / 2 * Bc ≤ 3 * lam / 2 * A := by linarith
    nlinarith
  have hRE' := hRE Δ hcone
  have hBc0 : 0 ≤ Bc := sum_nonneg fun j _ => abs_nonneg _
  have hQA : Q ≤ 3 * lam * A := by nlinarith
  -- Cauchy-Schwarz on `S`
  have hAS : A ≤ √S.card * √(Δ ⬝ᵥ Δ) := by
    have hcs : A ^ 2 ≤ S.card * ∑ j ∈ S, Δ j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => |Δ j|)
      simpa only [sq_abs] using this
    have hsub : ∑ j ∈ S, Δ j ^ 2 ≤ Δ ⬝ᵥ Δ := by
      rw [dotProduct]
      simp only [← sq]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.le_sqrt_of_sq_le (hcs.trans ?_)
    gcongr
  have hvv := dotProduct_self_nonneg_real Δ
  set D := √(Δ ⬝ᵥ Δ) with hD
  have hD2 : D ^ 2 = Δ ⬝ᵥ Δ := Real.sq_sqrt hvv
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have key : γ * D * D ≤ 3 * √S.card * lam * D := by
    have : γ * (Δ ⬝ᵥ Δ) ≤ 3 * lam * (√S.card * D) :=
      hRE'.trans (hQA.trans (by gcongr))
    rw [← hD2] at this
    nlinarith
  rcases hD0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  rw [le_div_iff₀ hγ]
  have := le_of_mul_le_mul_right key hpos
  linarith

/-- **From restricted strong convexity to the Lasso bound** (the combination used in the proof
of Theorem 4.5, p. 1447): if `n⁻¹ ∑ᵢ (Xᵢᵀ θ)² ≥ κ ‖θ‖₂² - τ ‖θ‖₁²` for all `θ` (`τ ≥ 0`) and
`γ = κ - 16 |S| τ > 0`, then the conclusion of `lasso_error_le_of_restrictedEigenvalue` holds
with this `γ`, since `‖θ‖₁ ≤ 4 √|S| ‖θ‖₂` on the cone `‖θ_{Sᶜ}‖₁ ≤ 3 ‖θ_S‖₁` (Section 4.3.1,
p. 1413). -/
theorem lasso_error_le_of_rsc (hn : 0 < n) (X : Fin n → Fin p → ℝ)
    (Y : Fin n → ℝ) {β₀ β : Fin p → ℝ} {lam κ τ : ℝ} (S : Finset (Fin p))
    (hβ₀ : ∀ j ∉ S, β₀ j = 0) (hlam : 0 < lam) (hτ : 0 ≤ τ) (hγ : 0 < κ - 16 * S.card * τ)
    (hgrad : ∀ j, 2 * |(∑ i, X i j * (Y i - X i ⬝ᵥ β₀)) / n| ≤ lam)
    (hRSC : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) - τ * (∑ j, |θ j|) ^ 2 ≤
      (∑ i, (X i ⬝ᵥ θ) ^ 2) / n)
    (hmin : lassoObjective X Y lam β ≤ lassoObjective X Y lam β₀) :
    √((β - β₀) ⬝ᵥ (β - β₀)) ≤ 3 * √S.card * lam / (κ - 16 * S.card * τ) := by
  refine lasso_error_le_of_restrictedEigenvalue hn X Y S hβ₀ hlam hγ hgrad (fun θ hθ => ?_) hmin
  have hl1 : ∑ j, |θ j| ≤ 4 * ∑ j ∈ S, |θ j| := by
    rw [← sum_add_sum_compl S fun j => |θ j|]
    linarith
  have hcs : (∑ j ∈ S, |θ j|) ^ 2 ≤ S.card * (θ ⬝ᵥ θ) := by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => |θ j|)
    simp only [sq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [dotProduct]
    simp only [← sq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _
  have h0 : 0 ≤ ∑ j, |θ j| := sum_nonneg fun j _ => abs_nonneg _
  have hsq : (∑ j, |θ j|) ^ 2 ≤ 16 * S.card * (θ ⬝ᵥ θ) := by
    calc (∑ j, |θ j|) ^ 2 ≤ (4 * ∑ j ∈ S, |θ j|) ^ 2 := pow_le_pow_left₀ h0 hl1 2
      _ = 16 * (∑ j ∈ S, |θ j|) ^ 2 := by ring
      _ ≤ 16 * (S.card * (θ ⬝ᵥ θ)) := by gcongr
      _ = _ := by ring
  have := hRSC θ
  nlinarith [mul_le_mul_of_nonneg_left hsq hτ]

end Lasso

/-! ### Non-vacuity -/

/-- A sparse `1/4`-net of `{θ ∈ ℝ³ : ‖θ‖₀ ≤ 2, ‖θ‖₂ ≤ 1}` with at most `54²` points. -/
example := exists_isSparseNet_quarter (p := 3) (k := 2) two_pos (by norm_num)

/-- The peeling bound for the identity matrix (`δ = 1`, `r = 1`): `‖v‖₂² ≤ 2 (‖v‖₂² + ‖v‖₁²)`. -/
example (v : Fin 3 → ℝ) :=
  abs_dotProduct_mulVec_le_of_sparse (M := (1 : Matrix (Fin 3) (Fin 3) ℝ)) (r := 1) one_pos
    Matrix.isSymm_one zero_le_one
    (fun w _ => by rw [one_mulVec, one_mul, abs_of_nonneg (dotProduct_self_nonneg_real w)]) v

/-- The Lasso oracle inequality for `n = p = 1`, `Xᵢ = Yᵢ = 1`, `β₀ = 1`, `λ = γ = 1`: every `β`
whose objective is at most that of `β₀` satisfies `|β - 1| ≤ 3`. -/
example (β : Fin 1 → ℝ)
    (hmin : lassoObjective (fun _ _ => (1 : ℝ)) (fun _ => 1) 1 β ≤
      lassoObjective (fun _ _ => (1 : ℝ)) (fun _ => 1) 1 (fun _ => 1)) :=
  lasso_error_le_of_restrictedEigenvalue (n := 1) one_pos _ _ (β₀ := fun _ => 1) univ
    (by simp) one_pos one_pos (fun j => by simp [dotProduct])
    (fun θ _ => le_of_eq (by simp [dotProduct, sq])) hmin

end EmpiricalProcess
