/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ParkPhamFullFamily

/-!
# Park and Pham (2024): infinite index classes, Theorem 3.3 and Remark 3.2

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321. Notation and the
predicates `SelectorMeanBound`, `SelectorConjectureBound`, `PositiveEmpiricalCoverBound`,
`MultisetSelectorCoverBound` and `MultisetFamilyCoverBound` are those of the companion files on
this paper.

## Main results

* Theorem 1.2 as stated, for arbitrary collections `Λ` (p. 1294), with `0 < E < ∞` added:
  `isPSmall_largeSupFamilySet_of_selectorMeanBound` (Theorem 1.4 with `L'` gives Theorem 1.2 with
  every `L > L'`, the paper's Section 2.1 derivation) and `isPSmall_largeSupFamilySet` (every
  `L > 1024`). Suprema are taken in `[0, ∞]` (`supSumSet`, `expSupSet`) and need not be attained;
  the hypothesis is `0 < E sup < ∞`. For finite `Λ` this gives `SelectorConjectureBound L` for
  every `L > 1024` (`selectorConjectureBound_of_lt`).
* Theorem 3.3 (p. 1312), with a cost multiplier `A` in place of `e` (`MultisetMeanBound`): it
  holds with the constant `1/4` whenever `128 A ≤ K` (`multisetMeanBound_quarter`); the paper's
  form with `K = 348` (`multisetMeanBound_exp_348`, `multisetMeanBound_exp_348_paper`).
* The paper's derivation of Theorem 3.1 from Theorem 3.3 (pp. 1312–1313, displays (48)–(51)) for
  the full family (34): `multisetFamilyCoverCostBound_of_multisetMeanBound` (every
  `L > K / c₀`); consequences `multisetFamilyCoverCostBound_of_lt` (any cost multiplier),
  `multisetFamilyCoverBound_of_lt` (Theorem 3.1 with every `L > 1392`) and
  `positiveEmpiricalCoverBound_of_lt` (Theorem 1.3 with every `L > 1393`; every `L > 1392` is
  `positiveEmpiricalCoverBound_of_1392_lt` in the module
  `EmpiricalProcess.Literature.ParkPhamDiscretization`).
* Theorem 1.3 for totally bounded classes (remark on p. 1295):
  `positiveEmpiricalCover_of_hasUniformNets` (a finite-class bound with `L₀` gives the bound for
  every `L > L₀`) and `positiveEmpiricalCover_hasUniformNets_of_lt` (every `L > 1393`; every
  `L > 1392` by `positiveEmpiricalCover_hasUniformNets_of_1392_lt` in the module
  `EmpiricalProcess.Literature.ParkPhamDiscretization`), for any measurable sample space. Total
  boundedness is for the everywhere-sup distance, through finite nets inside the class
  (`HasUniformNets`); this is stronger than total boundedness in the paper's `L^∞(T)` with its
  `ν`-essential-sup norm (a deviation; the essential-sup form for countable classes is
  `positiveEmpiricalCover_of_hasEssNets` in the module
  `EmpiricalProcess.Literature.ParkPhamInfiniteClasses`). `sup_{f ∈ F} Z_f` is then measurable
  (`measurable_empSupSet`).
* Remark 3.2 (pp. 1311–1312) for every `c > 0`: `symmetricSubsampleCover` (explicit
  `L = 8 (⌈128/c⌉ + 1) + 1`) and `exists_symmetricSubsampleCover`.

Supporting results: the discretization of Section 3.2 as a standalone statement
(`exists_discretization`, `sampleSupMean_discretization_bounds`); subsamples realizing a
sub-multiset (`exists_strictMono_sampleCount`); `multinomialWeight_le_mul_multisetCost`.

## Method

Theorem 3.3 is proved by the multiset Key Lemma of W. Bednorz, R. Martynek and R. Meller
(arXiv:2212.14636v3, 2026, Section 5, Theorem 5.11), already formalized in the companion file,
not by the paper's Propositions 3.6–3.9 and Lemma 3.10. From Theorem 3.3 onwards the paper's own
route is followed: (48)–(51) give Theorem 3.1, Section 3.2 gives Theorem 1.3, and Remark 3.2 is
read off the cover of Theorem 3.1. Infinite classes are reduced to finite ones: for Theorem 1.2,
by choosing for each `S` in the family a `λ ∈ Λ` nearly attaining the supremum; for Theorem 1.3,
by a finite uniform `δ`-net with `δ` proportional to `E`.

## Findings on the source

* Remark 3.2, as printed, quantifies "for each `k ≥ 1`" before "there exists `i_1 < ⋯ < i_k`";
  read literally it fails for `k > N`. The paper's construction `V_k = ⋃_{|G| = k} V_k(G)` gives
  the reading formalized here: some `k ≥ 1` and a subsample of length `k` in `V_k`.
* Remark 3.2 says Theorem 3.1 "directly implies" the statement "for any `c > 0`". The direct
  derivation (`P(V_k) ≤ k! (e N)^{-k} / 2 ≤ (k / (e N))^k / 2`) gives only `c ≥ 1/e`. For
  `c < 1/e` one needs Theorem 3.1 with the cost `∏_x (N μ(x)/c)^{G(x)} / G(x)!`, which its proof
  gives with a larger `L` (`MultisetFamilyCoverCostBound`).
* Remark 3.2, like Theorem 1.3, needs `E sup_f Z_f > 0`: with `T` a point, `N = 1` and
  `F = {0}`, the large-supremum event is everything and `V_1` must be all of `T`, so the bound
  fails for `c < 2`.
* Theorem 1.2 for infinite `Λ` needs `E sup < ∞`: for `Λ = {n 1_X : n ∈ ℕ}` the family is every
  nonempty set, which is not `p`-small when `|X| p > 1/2`.

## Related modules

The paper's own proof of Theorem 3.3 (the processing steps, Definitions 3.4–3.5,
Propositions 3.6–3.9 and Lemma 3.10) is in the module
`EmpiricalProcess.Literature.ParkPhamFragments`, with explicit but much larger constants than
the route used here. Remark 3.2 for totally bounded classes is in
`EmpiricalProcess.Literature.ParkPhamSubsampleNets`.

## Not formalized

Whether the constants `L₀` (finite classes) of Theorem 1.3 carry over to general totally bounded
classes without the arbitrarily small loss is not settled here. The module
`EmpiricalProcess.Literature.ParkPhamInfiniteClasses` shows that they do for Theorem 1.2 (every
collection `Λ` with `0 < E < ∞`), for Theorem 1.3 on classes through a finite partition and for
finite classes of `ν`-essentially bounded functions (`positiveEmpiricalCover_of_aeBounded`), and
gives Theorem 1.3 for countable classes totally bounded in the essential-sup norm. The module
`EmpiricalProcess.Literature.ParkPhamDiscretization` runs Section 3.2 on infinite classes:
Theorem 3.1 with constant `L` gives Theorem 1.3 with every `L' > L` for finite and infinite
(uniform-net or countable essential-sup-net) classes alike, hence every `L > 1392` in all these
cases.
-/

open Finset

namespace EmpiricalProcess.ParkPham

open scoped NNReal ENNReal

/-! ### Theorem 1.2 for arbitrary collections `Λ` -/

section SelectorSet

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `sup_{λ ∈ Λ} ∑_{i ∈ A} λ_i` in `[0, ∞]` for an arbitrary collection `Λ` of nonnegative
weight sequences (Park–Pham 2024, display (3), p. 1296). The empty supremum is `0`. -/
noncomputable def supSumSet (Λ : Set (X → ℝ≥0)) (A : Finset X) : ℝ≥0∞ :=
  ⨆ l ∈ Λ, ((∑ i ∈ A, l i : ℝ≥0) : ℝ≥0∞)

/-- `E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i` in `[0, ∞]`, as the finite sum `∑_A μ_p(A) supSumSet Λ A`. -/
noncomputable def expSupSet (p : ℝ) (Λ : Set (X → ℝ≥0)) : ℝ≥0∞ :=
  ∑ A : Finset X, ENNReal.ofReal (muP p A) * supSumSet Λ A

/-- The family `{S ⊆ X : sup_{λ ∈ Λ} ∑_{i ∈ S} λ_i ≥ L E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i}` of
Theorem 1.2 (Park–Pham 2024, p. 1294) for an arbitrary collection `Λ`. -/
noncomputable def largeSupFamilySet (p L : ℝ) (Λ : Set (X → ℝ≥0)) : Finset (Finset X) :=
  univ.filter fun S => ENNReal.ofReal L * expSupSet p Λ ≤ supSumSet Λ S

omit [Fintype X] [DecidableEq X] in
lemma coe_sum_le_supSumSet {Λ : Set (X → ℝ≥0)} {l : X → ℝ≥0} (hl : l ∈ Λ) (A : Finset X) :
    ((∑ i ∈ A, l i : ℝ≥0) : ℝ≥0∞) ≤ supSumSet Λ A :=
  le_iSup₂ (f := fun l (_ : l ∈ Λ) => ((∑ i ∈ A, l i : ℝ≥0) : ℝ≥0∞)) l hl

/-- If the expectation is finite and `0 < p < 1`, every supremum is finite. -/
lemma supSumSet_ne_top {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Λ : Set (X → ℝ≥0)}
    (hE : expSupSet p Λ ≠ ⊤) (A : Finset X) : supSumSet Λ A ≠ ⊤ := by
  intro htop
  have hμ : ENNReal.ofReal (muP p A) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact muP_pos hp0 hp1 A
  have h1 : ENNReal.ofReal (muP p A) * supSumSet Λ A ≤ expSupSet p Λ :=
    single_le_sum (f := fun A : Finset X => ENNReal.ofReal (muP p A) * supSumSet Λ A)
      (fun _ _ => zero_le) (mem_univ A)
  rw [htop, ENNReal.mul_top hμ] at h1
  exact hE (top_le_iff.1 h1)

lemma toReal_expSupSet {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Λ : Set (X → ℝ≥0)}
    (hE : expSupSet p Λ ≠ ⊤) :
    (expSupSet p Λ).toReal = ∑ A : Finset X, muP p A * (supSumSet Λ A).toReal := by
  rw [expSupSet, ENNReal.toReal_sum fun A _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (supSumSet_ne_top hp0 hp1 hE A)]
  refine sum_congr rfl fun A _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (muP_nonneg hp0.le hp1.le A)]

omit [Fintype X] [DecidableEq X] in
/-- For a finite collection, `supSumSet` is the finite supremum `supSum`. -/
lemma supSumSet_coe (Λ : Finset (X → ℝ≥0)) (A : Finset X) :
    supSumSet (Λ : Set (X → ℝ≥0)) A = (supSum Λ A : ℝ≥0∞) := by
  rw [supSumSet, supSum, ENNReal.coe_finset_sup, Finset.sup_eq_iSup]
  rfl

lemma expSupSet_coe {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Λ : Finset (X → ℝ≥0)) :
    expSupSet p (Λ : Set (X → ℝ≥0)) = ENNReal.ofReal (expSup p Λ) := by
  rw [expSupSet, expSup, ENNReal.ofReal_sum_of_nonneg (s := univ)
    (f := fun A => muP p A * (supSum Λ A : ℝ)) fun A _ =>
    mul_nonneg (muP_nonneg hp0 hp1 A) (supSum Λ A).2]
  refine sum_congr rfl fun A _ => ?_
  rw [supSumSet_coe, ENNReal.ofReal_mul (muP_nonneg hp0 hp1 A), ENNReal.ofReal_coe_nnreal]

end SelectorSet

/-- **Theorem 1.4 implies Theorem 1.2 for arbitrary collections `Λ`** (Park–Pham 2024,
Section 2.1, pp. 1299–1300), with any `L > L'`, as in the paper. For `0 < p < 1` and any
collection `Λ` (finite or not) of nonnegative weight sequences on a finite set `X` with
`0 < E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i < ∞`, the family
`{S : sup_{λ ∈ Λ} ∑_{i ∈ S} λ_i ≥ L E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i}` is `p`-small.

The suprema need not be attained: in place of the paper's maximizer `τ^S` in (9), each `S` in
the family gets some `λ ∈ Λ` with `∑_{i ∈ S} λ_i > L'' E` for a fixed `L' < L'' < L`. No
topology or total boundedness of `Λ` is needed; finiteness of the expectation is what is used
(it forces every supremum to be finite). Positivity of the expectation is needed as in the
finite case (`selector_bound_fails_of_expSup_zero`), and finiteness cannot be dropped: for
`Λ = {n 1_X : n ∈ ℕ}` the family is every nonempty set, which is not `p`-small when
`|X| p > 1/2` (a remark, not formalized). -/
theorem isPSmall_largeSupFamilySet_of_selectorMeanBound {L' L : ℝ} (hL' : 0 < L') (hL : L' < L)
    (h : SelectorMeanBound L') {X : Type} [Fintype X] [DecidableEq X] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {Λ : Set (X → ℝ≥0)} (hE0 : 0 < expSupSet p Λ)
    (hEtop : expSupSet p Λ ≠ ⊤) : IsPSmall p (largeSupFamilySet p L Λ) := by
  classical
  by_contra hns
  set E := (expSupSet p Λ).toReal with hEdef
  have hEpos : 0 < E := ENNReal.toReal_pos hE0.ne' hEtop
  set L₂ := (L' + L) / 2 with hL₂
  have hL₂0 : 0 < L₂ := by rw [hL₂]; linarith
  set Fam := largeSupFamilySet p L Λ with hFam
  -- a nearly maximizing `λ` for each member of the family
  have hwit : ∀ S ∈ Fam, ∃ l ∈ Λ, L₂ * E < ((∑ i ∈ S, l i : ℝ≥0) : ℝ) := by
    intro S hS
    have hS' : ENNReal.ofReal L * expSupSet p Λ ≤ supSumSet Λ S := (mem_filter.1 hS).2
    have hlt : ENNReal.ofReal (L₂ * E) < supSumSet Λ S := by
      refine lt_of_lt_of_le ?_ hS'
      rw [← ENNReal.ofReal_toReal hEtop, ← ENNReal.ofReal_mul (by linarith), ← hEdef]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) hEpos)).2
        (mul_lt_mul_of_pos_right (by rw [hL₂]; linarith) hEpos)
    obtain ⟨l, hl, hlt'⟩ := lt_biSup_iff.1 hlt
    refine ⟨l, hl, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal] at hlt'
    exact ((ENNReal.ofReal_lt_ofReal_iff').1 hlt').1
  choose! τ hτmem hτlt using hwit
  have hcpos : 0 < L₂ * E := by positivity
  set c : ℝ≥0 := ⟨L₂ * E, hcpos.le⟩ with hc
  have hc' : (c : ℝ) = L₂ * E := rfl
  set lam : Finset X → X → ℝ≥0 := fun S i => τ S i * c⁻¹ with hlam
  have hlamF : ∀ S ∈ Fam, 1 ≤ ∑ i ∈ S, lam S i := by
    intro S hS
    rw [← NNReal.coe_le_coe, NNReal.coe_one, ← sum_mul, NNReal.coe_mul, NNReal.coe_inv, hc',
      ← div_eq_mul_inv, le_div_iff₀ hcpos, one_mul]
    exact (hτlt S hS).le
  have hpt : ∀ A : Finset X, (famSup Fam lam A : ℝ) ≤ (supSumSet Λ A).toReal * (c : ℝ)⁻¹ := by
    intro A
    have hb : famSup Fam lam A ≤ (supSumSet Λ A).toNNReal * c⁻¹ := by
      refine Finset.sup_le fun S hS => ?_
      rw [← sum_mul]
      gcongr
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (supSumSet_ne_top hp0 hp1 hEtop A)]
      exact coe_sum_le_supSumSet (hτmem S hS) A
    have := NNReal.coe_le_coe.2 hb
    push_cast at this
    exact this
  have h14 := h X p hp0 hp1 Fam lam hlamF hns
  have hle : ∑ A : Finset X, muP p A * (famSup Fam lam A : ℝ) ≤ E * (c : ℝ)⁻¹ := by
    calc ∑ A : Finset X, muP p A * (famSup Fam lam A : ℝ)
        ≤ ∑ A : Finset X, muP p A * ((supSumSet Λ A).toReal * (c : ℝ)⁻¹) :=
          sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hpt A) (muP_nonneg hp0.le hp1.le A)
      _ = E * (c : ℝ)⁻¹ := by
          rw [hEdef, toReal_expSupSet hp0 hp1 hEtop, sum_mul]
          exact sum_congr rfl fun A _ => by ring
  have hfin : E * (c : ℝ)⁻¹ = 1 / L₂ := by rw [hc']; field_simp
  have : 1 / L' ≤ 1 / L₂ := (h14.trans hle).trans_eq hfin
  rw [div_le_div_iff₀ hL' hL₂0] at this
  rw [hL₂] at this
  linarith

/-- **Theorem 1.2** of Park–Pham (2024, p. 1294) for arbitrary collections `Λ`, with any constant
`L > 1024`: for `0 < p < 1`, a finite set `X` and any collection `Λ` of nonnegative weight
sequences with `0 < E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i < ∞`, the family
`{S : sup_{λ ∈ Λ} ∑_{i ∈ S} λ_i ≥ L E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i}` is `p`-small. This is
Theorem 1.2 as stated (the paper allows any collection `Λ`), with the added hypothesis
`0 < E < ∞`; no other condition on `Λ` is needed. -/
theorem isPSmall_largeSupFamilySet {L : ℝ} (hL : 1024 < L) {X : Type} [Fintype X] [DecidableEq X]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Λ : Set (X → ℝ≥0)} (hE0 : 0 < expSupSet p Λ)
    (hEtop : expSupSet p Λ ≠ ⊤) : IsPSmall p (largeSupFamilySet p L Λ) :=
  isPSmall_largeSupFamilySet_of_selectorMeanBound (by norm_num) hL selectorMeanBound_1024 hp0 hp1
    hE0 hEtop

/-- **Theorem 1.4 implies Theorem 1.2 with any `L > L'`** (Park–Pham 2024, pp. 1299–1300), for
finite `Λ`, in the form `SelectorConjectureBound`; the companion
`selectorConjectureBound_of_selectorMeanBound` takes `L = 2L'`. -/
theorem selectorConjectureBound_of_selectorMeanBound_of_lt {L' L : ℝ} (hL' : 0 < L')
    (hL : L' < L) (h : SelectorMeanBound L') : SelectorConjectureBound L := by
  intro X _ _ p hp0 hp1 Λ hE
  have hEs : expSupSet p (Λ : Set (X → ℝ≥0)) = ENNReal.ofReal (expSup p Λ) :=
    expSupSet_coe hp0.le hp1.le Λ
  have hsmall := isPSmall_largeSupFamilySet_of_selectorMeanBound hL' hL h hp0 hp1
    (Λ := (Λ : Set (X → ℝ≥0))) (by rw [hEs]; exact ENNReal.ofReal_pos.2 hE)
    (by rw [hEs]; exact ENNReal.ofReal_ne_top)
  have hfam : largeSupFamily p L Λ = largeSupFamilySet p L (Λ : Set (X → ℝ≥0)) := by
    ext S
    simp only [largeSupFamily, largeSupFamilySet, mem_filter, mem_univ, true_and, hEs,
      supSumSet_coe]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul' hE.le]
    by_cases hL0 : 0 ≤ L * expSup p Λ
    · exact (ENNReal.ofReal_le_ofReal_iff (supSum Λ S).2).symm
    · constructor
      · intro _; exact ENNReal.ofReal_le_ofReal (by linarith [(supSum Λ S).2])
      · intro _; exact (le_of_lt (not_le.1 hL0)).trans (supSum Λ S).2
  rw [hfam]
  exact hsmall

/-- **Theorem 1.2** of Park–Pham (2024, p. 1294) with any constant `L > 1024` (finite `Λ`). -/
theorem selectorConjectureBound_of_lt {L : ℝ} (hL : 1024 < L) : SelectorConjectureBound L :=
  selectorConjectureBound_of_selectorMeanBound_of_lt (by norm_num) hL selectorMeanBound_1024

/-! ### Theorem 3.3 and the paper's derivation of Theorem 3.1 -/

section MultisetMean

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `sup_{S ∈ F} ∑_x s(x) λ_S(x)` for a family `F` of multisets with weights `λ_S` attached to its
members (Park–Pham 2024, display (47), p. 1312). The empty supremum is `0`. -/
noncomputable def multisetFamSup (F : Finset (Ω → ℕ)) (lam : (Ω → ℕ) → Ω → ℝ≥0) (s : Ω → ℕ) :
    ℝ≥0 :=
  F.sup fun S => ∑ x, (s x : ℝ≥0) * lam S x

end MultisetMean

/-- **Theorem 3.3** of Park–Pham (2024, p. 1312), with cost multiplier `A`, sample-size factor
`K` and constant `c₀`, as a predicate. For probability weights `μ` on a finite set `Ω`, `N ≥ 1`,
a finite family `F` of multisets over `Ω` and nonnegative weights `λ_S` with
`∑_x S(x) λ_S(x) ≥ 1` for `S ∈ F` (display (46)), if `F` has no cover `G` with
`∑_{G ∈ G} ∏_x (A N μ(x))^{G(x)} / G(x)! ≤ 1/2`, then for the multinomial multiset `W̃` of `K N`
i.i.d. draws from `μ`, `E sup_{S ∈ F} ∑_x W̃(x) λ_S(x) ≥ c₀` (display (47)).

The paper's statement is `MultisetMeanBound (Real.exp 1) K (10⁻¹¹)` for some positive integer `K`;
the cost multiplier `A` is the library's generalization (the paper fixes `A = e`). The paper
assumes `F` finite (p. 1313, "`τ < ∞` since `F` is finite"), as here. -/
def MultisetMeanBound (A : ℝ) (K : ℕ) (c₀ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
    ∀ N : ℕ, 0 < N → ∀ (F : Finset (Ω → ℕ)) (lam : (Ω → ℕ) → Ω → ℝ≥0),
      (∀ S ∈ F, 1 ≤ ∑ x, (S x : ℝ≥0) * lam S x) → ¬ IsMultisetSmall (A * N) μ F →
        c₀ ≤ ∑ s ∈ piAntidiag univ (K * N),
          multinomialWeight μ (K * N) s * (multisetFamSup F lam s : ℝ)

/-- **Theorem 3.1** of Park–Pham (2024, p. 1308) for the full family (34), with cost multiplier
`A` and constant `L`, as a predicate: as `MultisetFamilyCoverBound L` (which is the case
`A = e`, `multisetFamilyCoverCostBound_exp_iff`), with the cost
`∏_x (A N μ(x))^{G(x)} / G(x)!` in place of `∏_x (e N μ(x))^{G(x)} / G(x)!` in display (35). The
cost multiplier is the library's generalization; it is what Remark 3.2 needs for `c < 1/e`. -/
def MultisetFamilyCoverCostBound (A L : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
    ∀ N : ℕ, 0 < N → ∀ Λ : Finset (Ω → ℝ≥0), 0 < sampleSupMean μ N Λ →
      ∃ G : Finset (Ω → ℕ),
        (∀ s : Ω → ℕ, L * sampleSupMean μ N Λ ≤ (multisetSup Λ s : ℝ) → ∃ g ∈ G, g ≤ s) ∧
        ∑ g ∈ G, multisetCost (A * N) μ g ≤ 1 / 2

theorem multisetFamilyCoverCostBound_exp_iff (L : ℝ) :
    MultisetFamilyCoverCostBound (Real.exp 1) L ↔ MultisetFamilyCoverBound L := Iff.rfl

/-- **Theorem 3.3** of Park–Pham (2024, p. 1312) with constant `c₀ = 1/4` (the paper has
`10⁻¹¹`), for every cost multiplier `A ≥ 0` and every sample-size factor `K ≥ 1` with
`128 A ≤ K`; with `A = e` the paper's statement holds with `K = 348`
(`multisetMeanBound_exp_348`).

The proof is not the paper's (Propositions 3.6–3.9 and Lemma 3.10): it is the multiset Key Lemma of
Bednorz, Martynek and Meller (arXiv:2212.14636v3, 2026, Section 5, Theorem 5.11), in the form
`quarter_le_sum_multinomialWeight_mul`, applied to the weights `ρ_S = λ_S / ∑_x S(x) λ_S(x)`,
which are at most `λ_S` by (46). -/
theorem multisetMeanBound_quarter {A : ℝ} (hA : 0 ≤ A) {K : ℕ} (hK : 0 < K)
    (hAK : 128 * A ≤ K) : MultisetMeanBound A K (1 / 4) := by
  intro Ω _ _ μ hμ0 hμ1 N hN F lam hlam hns
  classical
  set D : (Ω → ℕ) → ℝ := fun r => ∑ y, (r y : ℝ) * (lam r y : ℝ) with hD
  have hD1 : ∀ r ∈ F, 1 ≤ D r := by
    intro r hr
    have := NNReal.coe_le_coe.2 (hlam r hr)
    push_cast at this
    exact this
  set ρ : (Ω → ℕ) → Ω → ℝ := fun r x => (lam r x : ℝ) / D r with hρ
  have hρ0 : ∀ r ∈ F, ∀ x, 0 ≤ ρ r x := fun r hr x =>
    div_nonneg (lam r x).2 (zero_le_one.trans (hD1 r hr))
  have hρ1 : ∀ r ∈ F, ∑ x, (r x : ℝ) * ρ r x = 1 := by
    intro r hr
    simp only [hρ, mul_div_assoc', ← sum_div]
    exact div_self (zero_lt_one.trans_le (hD1 r hr)).ne'
  set Φ : (Ω → ℕ) → ℝ := fun s => (multisetFamSup F lam s : ℝ) with hΦ
  have hΦ0 : ∀ s, 0 ≤ Φ s := fun s => (multisetFamSup F lam s).2
  have hΦ1 : ∀ s, ¬ IsBadMultiset F ρ s → 1 / 2 ≤ Φ s := by
    intro s hs
    unfold IsBadMultiset at hs
    push Not at hs
    obtain ⟨r, hr, hge⟩ := hs
    refine hge.trans ?_
    calc ∑ x, ((min (r x) (s x) : ℕ) : ℝ) * ρ r x ≤ ∑ x, (s x : ℝ) * (lam r x : ℝ) := by
          refine sum_le_sum fun x _ => mul_le_mul (by exact_mod_cast min_le_right _ _)
            (div_le_self (lam r x).2 (hD1 r hr)) (hρ0 r hr x) (Nat.cast_nonneg _)
      _ ≤ Φ s := by
          have := le_sup (f := fun S => ∑ x, (s x : ℝ≥0) * lam S x) hr
          have h' := NNReal.coe_le_coe.2 this
          push_cast at h'
          exact h'
  have hma : 128 * (A * N) ≤ ((K * N : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  exact quarter_le_sum_multinomialWeight_mul hμ0 hμ1 (mul_nonneg hA (Nat.cast_nonneg _)) hns
    hρ0 hρ1 (Nat.mul_pos hK hN) hma hΦ0 hΦ1

/-- **Theorem 3.3** of Park–Pham (2024, p. 1312) in the paper's form: `A = e`, with `K = 348` and
the constant `1/4` (better than the paper's `10⁻¹¹`). -/
theorem multisetMeanBound_exp_348 : MultisetMeanBound (Real.exp 1) 348 (1 / 4) := by
  refine multisetMeanBound_quarter (Real.exp_pos 1).le (by norm_num) ?_
  have := Real.exp_one_lt_d9
  push_cast
  linarith

/-- `MultisetMeanBound` is monotone in the constant; in particular the paper's constant `10⁻¹¹`
holds (`multisetMeanBound_exp_348_paper`). -/
theorem MultisetMeanBound.mono {A : ℝ} {K : ℕ} {c₀ c₁ : ℝ} (h : MultisetMeanBound A K c₀)
    (hc : c₁ ≤ c₀) : MultisetMeanBound A K c₁ :=
  fun Ω _ _ μ hμ0 hμ1 N hN F lam hlam hns => hc.trans (h Ω μ hμ0 hμ1 N hN F lam hlam hns)

/-- **Theorem 3.3** of Park–Pham (2024, p. 1312) exactly as stated, with `K = 348`. -/
theorem multisetMeanBound_exp_348_paper :
    MultisetMeanBound (Real.exp 1) 348 ((10 : ℝ) ^ (-11 : ℤ)) :=
  multisetMeanBound_exp_348.mono (by norm_num)

/-- **Theorem 3.3 implies Theorem 3.1** (Park–Pham 2024, pp. 1312–1313, displays (48)–(51)), for
the full family (34) and any cost multiplier `A`: if Theorem 3.3 holds with `K ≥ 1` and `c₀ > 0`,
then Theorem 3.1 holds with every `L > K / c₀`.

The paper's argument, made explicit: by contradiction, a family with no cheap cover and suprema at
least `L E` carries the weights `λ_S = τ^S / (L E)` (`τ^S` a maximizer, (49)), Theorem 3.3 gives
`E_{KN} sup ≥ c₀`, and subadditivity in the sample size ((48), `sampleSupMean_mul_le`) gives
`E_{KN} sup ≤ K E / (L E) = K / L`, so `L ≤ K / c₀`. The family (34) is infinite (multisets of
any size); it is first cut down to the finite subfamily of multisets truncated at
`truncLevel Λ (L E)` (`le_multisetSup_truncate`), which Theorem 3.3 (stated for finite `F`, as in
the paper) requires. As in the other forms, `E > 0` is assumed. -/
theorem multisetFamilyCoverCostBound_of_multisetMeanBound {A : ℝ} {K : ℕ} {c₀ L : ℝ}
    (hK : 0 < K) (hc₀ : 0 < c₀) (hL : K / c₀ < L) (h : MultisetMeanBound A K c₀) :
    MultisetFamilyCoverCostBound A L := by
  intro Ω _ _ μ hμ0 hμ1 N hN Λ hE
  classical
  set E := sampleSupMean μ N Λ with hEdef
  have hLpos : 0 < L := lt_of_le_of_lt (by positivity) hL
  set t := L * E with ht
  have htpos : 0 < t := mul_pos hLpos hE
  set B := truncLevel Λ t
  set F := (Fintype.piFinset fun _ : Ω => range (B + 1)).filter
    fun s => t ≤ (multisetSup Λ s : ℝ) with hF
  have hsmall : IsMultisetSmall (A * N) μ F := by
    by_contra hns
    have hΛ : Λ.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      simp [hEdef, sampleSupMean, sampleSup] at hE
    have hτ : ∀ r : Ω → ℕ, ∃ l ∈ Λ, multisetSup Λ r = ∑ x, (r x : ℝ≥0) * l x :=
      fun r => exists_mem_eq_sup Λ hΛ _
    choose τ hτmem hτeq using hτ
    set c : ℝ≥0 := ⟨t, htpos.le⟩ with hc
    have hc' : (c : ℝ) = t := rfl
    set lam : (Ω → ℕ) → Ω → ℝ≥0 := fun r x => τ r x * c⁻¹ with hlam
    have hlamF : ∀ r ∈ F, 1 ≤ ∑ x, (r x : ℝ≥0) * lam r x := by
      intro r hr
      have hsum : ∑ x, (r x : ℝ≥0) * lam r x = multisetSup Λ r * c⁻¹ := by
        rw [hτeq r, sum_mul]
        exact sum_congr rfl fun x _ => by simp only [hlam]; ring
      rw [hsum, ← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_inv, hc',
        ← div_eq_mul_inv, le_div_iff₀ htpos, one_mul]
      exact (mem_filter.1 hr).2
    have hpt : ∀ s : Ω → ℕ, (multisetFamSup F lam s : ℝ) ≤ (multisetSup Λ s : ℝ) / t := by
      intro s
      have hb : multisetFamSup F lam s ≤ multisetSup Λ s * c⁻¹ := by
        refine Finset.sup_le fun r _ => ?_
        calc ∑ x, (s x : ℝ≥0) * lam r x = (∑ x, (s x : ℝ≥0) * τ r x) * c⁻¹ := by
              rw [sum_mul]; exact sum_congr rfl fun x _ => by simp only [hlam]; ring
          _ ≤ multisetSup Λ s * c⁻¹ := by
              gcongr
              exact le_sup (f := fun l : Ω → ℝ≥0 => ∑ x, (s x : ℝ≥0) * l x) (hτmem r)
      have := NNReal.coe_le_coe.2 hb
      push_cast at this
      rw [hc', ← div_eq_mul_inv] at this
      exact this
    have h33 := h Ω μ hμ0 hμ1 N hN F lam hlamF hns
    have hup : ∑ s ∈ piAntidiag univ (K * N),
        multinomialWeight μ (K * N) s * (multisetFamSup F lam s : ℝ) ≤
          sampleSupMean μ (K * N) Λ / t := by
      calc ∑ s ∈ piAntidiag univ (K * N),
            multinomialWeight μ (K * N) s * (multisetFamSup F lam s : ℝ)
          ≤ ∑ s ∈ piAntidiag univ (K * N),
              multinomialWeight μ (K * N) s * ((multisetSup Λ s : ℝ) / t) :=
            sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (hpt s) (multinomialWeight_nonneg hμ0 _ s)
        _ = sampleSupMean μ (K * N) Λ / t := by
            rw [← sum_prod_mul_sampleCount μ (K * N) (fun s => (multisetSup Λ s : ℝ) / t),
              sampleSupMean, sum_div]
            refine sum_congr rfl fun y _ => ?_
            rw [sampleSup_eq_multisetSup]
            ring
    have hsub := sampleSupMean_mul_le hμ0 hμ1 K N Λ
    have h1 : c₀ ≤ K * E / t := by
      refine h33.trans (hup.trans ?_)
      exact div_le_div_of_nonneg_right hsub htpos.le
    have h2 : K * E / t = K / L := by rw [ht]; field_simp
    rw [h2, le_div_iff₀ hLpos] at h1
    rw [div_lt_iff₀ hc₀] at hL
    linarith
  obtain ⟨G, hG, hc⟩ := hsmall
  refine ⟨G, fun s hs => ?_, hc⟩
  have hmem : (fun x => min (s x) B) ∈ F := by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, le_multisetSup_truncate Λ hs⟩
    exact mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
  obtain ⟨g, hg, hle⟩ := hG _ hmem
  exact ⟨g, hg, fun x => (hle x).trans (min_le_left _ _)⟩

/-- **Theorem 3.1** of Park–Pham (2024, p. 1308) for the full family (34), with any cost
multiplier `A ≥ 0` and any constant `L > 4 (⌈128 A⌉ + 1)`. -/
theorem multisetFamilyCoverCostBound_of_lt {A L : ℝ} (hA : 0 ≤ A)
    (hL : 4 * ((⌈128 * A⌉₊ + 1 : ℕ) : ℝ) < L) : MultisetFamilyCoverCostBound A L := by
  refine multisetFamilyCoverCostBound_of_multisetMeanBound (K := ⌈128 * A⌉₊ + 1) (c₀ := 1 / 4)
    (Nat.succ_pos _) (by norm_num) ?_ (multisetMeanBound_quarter hA (Nat.succ_pos _) ?_)
  · rw [div_div_eq_mul_div, div_one]; linarith
  · push_cast
    linarith [Nat.le_ceil (128 * A)]

/-- **Theorem 3.1** of Park–Pham (2024, p. 1308) for the full family (34) with any constant
`L > 1392` (the companion `multisetFamilyCoverBound_2048` has `L = 2048`), through the paper's
route Theorem 3.3 ⇒ Theorem 3.1 with `K = 348`, `c₀ = 1/4`. -/
theorem multisetFamilyCoverBound_of_lt {L : ℝ} (hL : 1392 < L) : MultisetFamilyCoverBound L :=
  (multisetFamilyCoverCostBound_exp_iff L).1
    (multisetFamilyCoverCostBound_of_multisetMeanBound (by norm_num) (by norm_num)
      (by norm_num; linarith) multisetMeanBound_exp_348)

/-- **Theorem 1.3** of Park–Pham (2024, p. 1295) with any constant `L > 1393` (the companion
`positiveEmpiricalCoverBound_2049` has `L = 2049`). Every `L > 1392` is
`positiveEmpiricalCoverBound_of_1392_lt` in the module
`EmpiricalProcess.Literature.ParkPhamDiscretization`. -/
theorem positiveEmpiricalCoverBound_of_lt {L : ℝ} (hL : 1393 < L) :
    PositiveEmpiricalCoverBound L := by
  have h := positiveEmpiricalCoverBound_of_multisetSelectorCoverBound (L := L - 1)
    (by linarith) (multisetSelectorCoverBound_of_multisetFamilyCoverBound
      (multisetFamilyCoverBound_of_lt (by linarith)))
  rwa [sub_add_cancel] at h

/-! ### Theorem 1.3 for totally bounded classes -/

section TotallyBounded

open MeasureTheory Filter Topology

variable {T : Type*}

/-- `sup_{f ∈ F} Z_f(y)` for an arbitrary class `F` of nonnegative functions, as a real supremum
(`0` for an empty or unbounded family; the families below are bounded). -/
noncomputable def empSupSet (N : ℕ) (F : Set (T → ℝ≥0)) (y : Fin N → T) : ℝ :=
  ⨆ f : F, empZ N f.1 y

lemma empZ_eq_coe (N : ℕ) (g : T → ℝ≥0) (y : Fin N → T) :
    empZ N g y = (((N : ℝ≥0)⁻¹ * ∑ i, g (y i) : ℝ≥0) : ℝ) := by
  simp [empZ]

lemma empZ_nonneg (N : ℕ) (g : T → ℝ≥0) (y : Fin N → T) : 0 ≤ empZ N g y := by
  rw [empZ_eq_coe]; exact NNReal.coe_nonneg _

lemma empZ_le_empSup {N : ℕ} {F : Finset (T → ℝ≥0)} {f : T → ℝ≥0} (hf : f ∈ F)
    (y : Fin N → T) : empZ N f y ≤ empSup N F y := by
  rw [empZ_eq_coe]
  unfold empSup
  exact_mod_cast le_sup (f := fun f : T → ℝ≥0 => (N : ℝ≥0)⁻¹ * ∑ i, f (y i)) hf

lemma empSup_le_of_forall {N : ℕ} {F : Finset (T → ℝ≥0)} {y : Fin N → T} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f ∈ F, empZ N f y ≤ c) : empSup N F y ≤ c := by
  have hle : (F.sup fun f : T → ℝ≥0 => (N : ℝ≥0)⁻¹ * ∑ i, f (y i)) ≤ c.toNNReal := by
    refine Finset.sup_le fun f hf => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc, ← empZ_eq_coe]
    exact h f hf
  have := NNReal.coe_le_coe.2 hle
  rw [Real.coe_toNNReal _ hc] at this
  exact this

lemma empZ_le_of_le {N : ℕ} {g : T → ℝ≥0} {C : ℝ≥0} (h : ∀ x, g x ≤ C) (y : Fin N → T) :
    empZ N g y ≤ C := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [empZ]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold empZ
  calc (N : ℝ)⁻¹ * ∑ i, (g (y i) : ℝ) ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (C : ℝ) := by
        gcongr with i
        exact_mod_cast h (y i)
    _ = C := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

lemma empZ_le_empZ_add {N : ℕ} (hN : 0 < N) {f f' : T → ℝ≥0} {δ : ℝ}
    (h : ∀ x, (f x : ℝ) ≤ f' x + δ) (y : Fin N → T) : empZ N f y ≤ empZ N f' y + δ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold empZ
  calc (N : ℝ)⁻¹ * ∑ i, (f (y i) : ℝ) ≤ (N : ℝ)⁻¹ * ∑ i, ((f' (y i) : ℝ) + δ) := by
        gcongr with i
        exact h (y i)
    _ = (N : ℝ)⁻¹ * ∑ i, (f' (y i) : ℝ) + δ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
        field_simp

lemma measurable_empZ [MeasurableSpace T] {N : ℕ} {g : T → ℝ≥0} (hg : Measurable g) :
    Measurable (empZ N g) := by
  unfold empZ
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    measurable_coe_nnreal_real.comp (hg.comp (measurable_pi_apply i)))

/-- The supremum over a finite class of measurable functions is measurable. -/
lemma measurable_empSup [MeasurableSpace T] {N : ℕ} {F : Finset (T → ℝ≥0)}
    (hF : ∀ f ∈ F, Measurable f) : Measurable (empSup N F) := by
  classical
  unfold empSup
  refine measurable_coe_nnreal_real.comp ?_
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact measurable_const
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    refine Measurable.sup ?_ (ih fun f hf => hF f (mem_insert_of_mem hf))
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (hF a (mem_insert_self a s)).comp (measurable_pi_apply i))

lemma bddAbove_empZ {N : ℕ} {F : Set (T → ℝ≥0)} {C : ℝ≥0} (hC : ∀ f ∈ F, ∀ x, f x ≤ C)
    (y : Fin N → T) : BddAbove (Set.range fun f : F => empZ N f.1 y) :=
  ⟨C, by rintro _ ⟨f, rfl⟩; exact empZ_le_of_le (hC f.1 f.2) y⟩

lemma empSupSet_nonneg (N : ℕ) (F : Set (T → ℝ≥0)) (y : Fin N → T) : 0 ≤ empSupSet N F y :=
  Real.iSup_nonneg fun f => empZ_nonneg N f.1 y

lemma empSupSet_le {N : ℕ} {F : Set (T → ℝ≥0)} {C : ℝ≥0} (hC : ∀ f ∈ F, ∀ x, f x ≤ C)
    (y : Fin N → T) : empSupSet N F y ≤ C :=
  Real.iSup_le (fun f => empZ_le_of_le (hC f.1 f.2) y) C.2

/-- A finite `δ`-net `F' ⊆ F` (in the uniform distance) brackets the supremum:
`sup_{F'} Z ≤ sup_F Z ≤ sup_{F'} Z + δ`. -/
lemma empSup_le_empSupSet_le {N : ℕ} (hN : 0 < N) {F : Set (T → ℝ≥0)} {C : ℝ≥0}
    (hC : ∀ f ∈ F, ∀ x, f x ≤ C) {F' : Finset (T → ℝ≥0)} (hsub : (F' : Set (T → ℝ≥0)) ⊆ F)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnet : ∀ f ∈ F, ∃ f' ∈ F', ∀ x, |(f x : ℝ) - f' x| ≤ δ)
    (y : Fin N → T) :
    empSup N F' y ≤ empSupSet N F y ∧ empSupSet N F y ≤ empSup N F' y + δ := by
  constructor
  · refine empSup_le_of_forall (empSupSet_nonneg N F y) fun f hf => ?_
    exact le_ciSup (f := fun f : F => empZ N f.1 y) (bddAbove_empZ hC y) ⟨f, hsub hf⟩
  · refine Real.iSup_le (fun f => ?_) (add_nonneg (by unfold empSup; exact NNReal.coe_nonneg _) hδ)
    obtain ⟨f', hf', hff'⟩ := hnet f.1 f.2
    calc empZ N f.1 y ≤ empZ N f' y + δ :=
          empZ_le_empZ_add hN (fun x => by linarith [(abs_le.1 (hff' x)).2]) y
      _ ≤ empSup N F' y + δ := by gcongr; exact empZ_le_empSup hf' y

/-- The uniform-distance nets of a totally bounded class: for every `δ > 0`, a finite
`F' ⊆ F` with every `f ∈ F` within `δ` of some `f' ∈ F'` everywhere.

Deviation: total boundedness is taken in the everywhere-supremum distance
`sup_x |f(x) - f'(x)|`. The natural norm of the paper's `L^∞(T)` (p. 1295) is the
`ν`-essential supremum, so this hypothesis is stronger than total boundedness in `L^∞(T)`. -/
def HasUniformNets (F : Set (T → ℝ≥0)) : Prop :=
  ∀ δ > 0, ∃ F' : Finset (T → ℝ≥0), (F' : Set (T → ℝ≥0)) ⊆ F ∧
    ∀ f ∈ F, ∃ f' ∈ F', ∀ x, |(f x : ℝ) - f' x| ≤ δ

/-- A class with uniform nets whose members are bounded is uniformly bounded. -/
lemma HasUniformNets.exists_bound {F : Set (T → ℝ≥0)} (hnet : HasUniformNets F)
    (hb : ∀ f ∈ F, ∃ C : ℝ≥0, ∀ x, f x ≤ C) : ∃ C : ℝ≥0, ∀ f ∈ F, ∀ x, f x ≤ C := by
  classical
  obtain ⟨F', hsub, hF'⟩ := hnet 1 one_pos
  choose! Cf hCf using hb
  refine ⟨F'.sup Cf + 1, fun f hf x => ?_⟩
  obtain ⟨f', hf', hff'⟩ := hF' f hf
  have h1 : (f x : ℝ) ≤ f' x + 1 := by linarith [(abs_le.1 (hff' x)).2]
  have h2 : f' x ≤ F'.sup Cf := (hCf f' (hsub hf') x).trans (le_sup hf')
  rw [← NNReal.coe_le_coe]
  push_cast
  have : (f' x : ℝ) ≤ F'.sup Cf := by exact_mod_cast h2
  linarith

/-- For a class of measurable functions with uniform nets, `sup_{f ∈ F} Z_f` is measurable: it is
the uniform limit of the suprema over `1/(n+1)`-nets. -/
lemma measurable_empSupSet [MeasurableSpace T] {N : ℕ} (hN : 0 < N) {F : Set (T → ℝ≥0)}
    (hF : ∀ f ∈ F, Measurable f) {C : ℝ≥0} (hC : ∀ f ∈ F, ∀ x, f x ≤ C)
    (hnet : HasUniformNets F) : Measurable (empSupSet N F) := by
  have hnet' : ∀ n : ℕ, ∃ F' : Finset (T → ℝ≥0), (F' : Set (T → ℝ≥0)) ⊆ F ∧
      ∀ f ∈ F, ∃ f' ∈ F', ∀ x, |(f x : ℝ) - f' x| ≤ 1 / ((n : ℝ) + 1) :=
    fun n => hnet _ (by positivity)
  choose Fn hsub hFn using hnet'
  refine measurable_of_tendsto_metrizable (f := fun n => empSup N (Fn n))
    (fun n => measurable_empSup fun f hf => hF f (hsub n hf)) ?_
  refine tendsto_pi_nhds.2 fun y => ?_
  have hb := fun n => empSup_le_empSupSet_le hN hC (hsub n) (by positivity) (hFn n) y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ => empSupSet N F y - 1 / ((n : ℝ) + 1)) (h := fun _ => empSupSet N F y)
    ?_ tendsto_const_nhds (fun n => ?_) (fun n => (hb n).1)
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (empSupSet N F y)
    simpa using this
  · have := (hb n).2
    simp only
    linarith

lemma integrable_empSupSet [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ}
    (hN : 0 < N) {F : Set (T → ℝ≥0)} (hF : ∀ f ∈ F, Measurable f) {C : ℝ≥0}
    (hC : ∀ f ∈ F, ∀ x, f x ≤ C) (hnet : HasUniformNets F) :
    Integrable (empSupSet N F) (Measure.pi fun _ : Fin N => ν) :=
  Integrable.of_bound (measurable_empSupSet hN hF hC hnet).aestronglyMeasurable C
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (empSupSet_nonneg N F y)]
      exact empSupSet_le hC y)

/-- **Theorem 1.3 extends to totally bounded classes** (Park–Pham 2024, remark on p. 1295). Let `ν`
be a probability on a measurable space `T`, `N ≥ 1`, and `F` a class of bounded measurable
functions `T → ℝ≥0` that is totally bounded for the everywhere-sup distance (`HasUniformNets F`:
finite `δ`-nets inside `F` for every `δ > 0`; stronger than total boundedness in the paper's
`L^∞(T)`, whose norm is the `ν`-essential sup), with `E = E sup_{f ∈ F} Z_f > 0`. If
Theorem 1.3 holds on `(T, ν, N)` with constant `L₀ ≥ 0` for every finite subclass of `F`, then
for every `L > L₀` the event `{sup_{f ∈ F} Z_f ≥ L E}` is covered by events `{Z_g ≥ t}`
(`g ≥ 0` measurable, `t > 0`) of total probability at most `1/2`.

`sup_{f ∈ F} Z_f` is measurable and bounded (`measurable_empSupSet`, `integrable_empSupSet`), so
`E` is a genuine expectation. The proof takes a `δ`-net `F'` with `δ = min((L - L₀)E, E/2)`:
`E' = E sup_{F'} Z_f ∈ [E/2, E]` and `{sup_F Z ≥ L E} ⊆ {sup_{F'} Z ≥ L₀ E'}`. The constant
increases by an arbitrarily small amount; whether `L₀` itself suffices is not settled here. -/
theorem positiveEmpiricalCover_of_hasUniformNets {T : Type} [MeasurableSpace T] {ν : Measure T}
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {L₀ L : ℝ} (hL₀ : 0 ≤ L₀) (hL : L₀ < L)
    {F : Set (T → ℝ≥0)}
    (hfin : ∀ F' : Finset (T → ℝ≥0), (F' : Set (T → ℝ≥0)) ⊆ F →
      (∀ f ∈ F', Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) →
      0 < ∫ y, empSup N F' y ∂(Measure.pi fun _ : Fin N => ν) →
      ∃ (κ : Type) (_ : Countable κ) (g : κ → T → ℝ≥0) (t : κ → ℝ),
        (∀ k, Measurable (g k)) ∧ (∀ k, 0 < t k) ∧
        {y | L₀ * ∫ y, empSup N F' y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSup N F' y} ⊆
          ⋃ k, {y | t k ≤ empZ N (g k) y} ∧
        ∑' k, (Measure.pi fun _ : Fin N => ν) {y | t k ≤ empZ N (g k) y} ≤ 1 / 2)
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C)
    (hnet : HasUniformNets F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    ∃ (κ : Type) (_ : Countable κ) (g : κ → T → ℝ≥0) (t : κ → ℝ),
      (∀ k, Measurable (g k)) ∧ (∀ k, 0 < t k) ∧
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} ⊆
        ⋃ k, {y | t k ≤ empZ N (g k) y} ∧
      ∑' k, (Measure.pi fun _ : Fin N => ν) {y | t k ≤ empZ N (g k) y} ≤ 1 / 2 := by
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set E := ∫ y, empSupSet N F y ∂ν' with hEdef
  obtain ⟨C, hC⟩ := hnet.exists_bound fun f hf => (hF f hf).2
  have hmeas : ∀ f ∈ F, Measurable f := fun f hf => (hF f hf).1
  set δ := min ((L - L₀) * E) (E / 2) with hδ
  have hδ0 : 0 < δ := lt_min (mul_pos (by linarith) hE) (by linarith)
  obtain ⟨F', hsub, hF'⟩ := hnet δ hδ0
  have hb := empSup_le_empSupSet_le hN hC hsub hδ0.le hF'
  have hint : Integrable (empSupSet N F) ν' := integrable_empSupSet hN hmeas hC hnet
  have hint' : Integrable (empSup N F') ν' :=
    Integrable.of_bound (measurable_empSup fun f hf => hmeas f (hsub hf)).aestronglyMeasurable C
      (Eventually.of_forall fun y => by
        have h0 : 0 ≤ empSup N F' y := NNReal.coe_nonneg _
        rw [Real.norm_of_nonneg h0]
        exact (hb y).1.trans (empSupSet_le hC y))
  set E' := ∫ y, empSup N F' y ∂ν' with hE'def
  have hE'le : E' ≤ E := integral_mono hint' hint fun y => (hb y).1
  have hE'ge : E - δ ≤ E' := by
    have hint2 : Integrable (fun y => empSupSet N F y - δ) ν' := hint.sub (integrable_const δ)
    have := integral_mono hint2 hint' fun y => by
      have := (hb y).2; simp only; linarith
    rw [integral_sub hint (integrable_const δ), integral_const] at this
    simpa using this
  have hE'pos : 0 < E' := by linarith [min_le_right ((L - L₀) * E) (E / 2)]
  obtain ⟨κ, hκ, g, t, hg, ht, hcov, hsum⟩ :=
    hfin F' hsub (fun f hf => hF f (hsub hf)) hE'pos
  refine ⟨κ, hκ, g, t, hg, ht, fun y hy => hcov ?_, hsum⟩
  simp only [Set.mem_ofPred_eq] at hy ⊢
  have h1 := (hb y).2
  have h2 : δ ≤ (L - L₀) * E := min_le_left _ _
  have h3 : L₀ * E' ≤ L₀ * E := mul_le_mul_of_nonneg_left hE'le hL₀
  nlinarith

/-- **Theorem 1.3** of Park–Pham (2024, p. 1295) for totally bounded classes (the remark on
p. 1295), with any constant `L > 1393`: for a probability `ν` on any measurable space `T`,
`N ≥ 1` and a class `F` of bounded measurable functions `T → ℝ≥0` that is totally bounded for
the everywhere-sup distance (`HasUniformNets`; stronger than in the `ν`-essential sup), with
`E sup_{f ∈ F} Z_f > 0`, the event `{sup_{f ∈ F} Z_f ≥ L E sup Z}` is covered by events
`{Z_g ≥ t}` (`g ≥ 0` measurable, `t > 0`) of total probability at most `1/2`.
No topology on `T` is used. Every `L > 1392` is `positiveEmpiricalCover_hasUniformNets_of_1392_lt`
in the module `EmpiricalProcess.Literature.ParkPhamDiscretization`. -/
theorem positiveEmpiricalCover_hasUniformNets_of_lt {L : ℝ} (hL : 1393 < L) {T : Type}
    [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N)
    {F : Set (T → ℝ≥0)} (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C)
    (hnet : HasUniformNets F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    ∃ (κ : Type) (_ : Countable κ) (g : κ → T → ℝ≥0) (t : κ → ℝ),
      (∀ k, Measurable (g k)) ∧ (∀ k, 0 < t k) ∧
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} ⊆
        ⋃ k, {y | t k ≤ empZ N (g k) y} ∧
      ∑' k, (Measure.pi fun _ : Fin N => ν) {y | t k ≤ empZ N (g k) y} ≤ 1 / 2 := by
  set L₁ := (1392 + (L - 1)) / 2 with hL₁
  have h1 : 1392 < L₁ := by rw [hL₁]; linarith
  have h2 : L₁ + 1 < L := by rw [hL₁]; linarith
  have hS : MultisetSelectorCoverBound L₁ :=
    multisetSelectorCoverBound_of_multisetFamilyCoverBound (multisetFamilyCoverBound_of_lt h1)
  exact positiveEmpiricalCover_of_hasUniformNets hN (by linarith) h2
    (fun F' _ hF' hE' => positiveEmpiricalCover_of_multisetSelectorCoverBound (by linarith) hS ν N
      hN F' hF' hE') hF hnet hE

end TotallyBounded

/-! ### Remark 3.2 -/

section Remark

open MeasureTheory

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] in
/-- The sample multiset does not depend on the order of the sample. -/
lemma sampleCount_comp_perm {k : ℕ} (z : Fin k → Ω) (σ : Equiv.Perm (Fin k)) :
    sampleCount (fun j => z (σ j)) = sampleCount z := by
  funext x
  unfold sampleCount
  exact card_equiv σ fun j => by simp

omit [Fintype Ω] in
/-- A sub-multiset `g` of the multiset of a sample `z` is the multiset of a subsample
`z_{i_1}, …, z_{i_k}` with `i_1 < ⋯ < i_k` and `k = |g|`. -/
lemma exists_strictMono_sampleCount [Fintype Ω] {N : ℕ} (z : Fin N → Ω) {g : Ω → ℕ}
    (hg : ∀ x, g x ≤ sampleCount z x) :
    ∃ ι : Fin (∑ x, g x) → Fin N, StrictMono ι ∧ sampleCount (fun j => z (ι j)) = g := by
  have hsub : ∀ x, ∃ S ⊆ univ.filter (fun j => z j = x), S.card = g x :=
    fun x => exists_subset_card_eq (hg x)
  choose S hS hScard using hsub
  set I := univ.biUnion S with hI
  have hmemS : ∀ x i, i ∈ S x → z i = x := fun x i hi => (mem_filter.1 (hS x hi)).2
  have hdisj : ((univ : Finset Ω) : Set Ω).PairwiseDisjoint S := by
    intro x _ x' _ hne
    refine Finset.disjoint_left.2 fun i hi hi' => hne ?_
    rw [← hmemS x i hi, hmemS x' i hi']
  have hIcard : I.card = ∑ x, g x := by
    rw [hI, card_biUnion hdisj]
    exact sum_congr rfl fun x _ => hScard x
  refine ⟨I.orderEmbOfFin hIcard, (I.orderEmbOfFin hIcard).strictMono, ?_⟩
  funext x
  unfold sampleCount
  have hmap : (univ.filter fun j => z (I.orderEmbOfFin hIcard j) = x).map
      (I.orderEmbOfFin hIcard).toEmbedding = S x := by
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hmem := I.orderEmbOfFin_mem hIcard j
      obtain ⟨x', -, hx'⟩ := mem_biUnion.1 (show _ ∈ univ.biUnion S from hmem)
      rw [hmemS x' _ hx'] at hj
      rw [← hj]
      exact hx'
    · intro hi
      have hiI : i ∈ I := mem_biUnion.2 ⟨x, mem_univ x, hi⟩
      have hr : i ∈ Set.range (I.orderEmbOfFin hIcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hiI
      obtain ⟨j, hj⟩ := hr
      exact ⟨j, by rw [hj]; exact hmemS x i hi, hj⟩
  rw [← card_map (I.orderEmbOfFin hIcard).toEmbedding, hmap, hScard]

omit [DecidableEq Ω] in
/-- The cost of a multiset in closed form: `∏_x (a μ(x))^{g(x)} / g(x)! =
a^{|g|} ∏_x μ(x)^{g(x)} / ∏_x g(x)!`. -/
lemma multisetCost_eq (a : ℝ) (μ : Ω → ℝ) (g : Ω → ℕ) :
    multisetCost a μ g =
      a ^ (∑ x, g x) * (∏ x, μ x ^ g x) / ∏ x, ((g x).factorial : ℝ) := by
  unfold multisetCost
  rw [prod_div_distrib]
  simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]

omit [DecidableEq Ω] in
/-- The multinomial probability of a multiset `g` of size `k` against its cost:
`P_k(g) ≤ (k / a)^k ∏_x (a μ(x))^{g(x)} / g(x)!` for `a > 0`. -/
lemma multinomialWeight_le_mul_multisetCost {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) {a : ℝ}
    (ha : 0 < a) {k : ℕ} {g : Ω → ℕ} (hg : ∑ x, g x = k) :
    multinomialWeight μ k g ≤ ((k : ℝ) / a) ^ k * multisetCost a μ g := by
  have hP : 0 ≤ ∏ x, μ x ^ g x := prod_nonneg fun x _ => pow_nonneg (hμ x) _
  have hF : 0 < ∏ x, ((g x).factorial : ℝ) :=
    prod_pos fun x _ => by exact_mod_cast Nat.factorial_pos _
  rw [multisetCost_eq, hg, multinomialWeight, div_pow]
  have hk : ((k.factorial : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hak : 0 < a ^ k := pow_pos ha k
  rw [show (k : ℝ) ^ k / a ^ k * (a ^ k * (∏ x, μ x ^ g x) / ∏ x, ((g x).factorial : ℝ)) =
      (k : ℝ) ^ k / (∏ x, ((g x).factorial : ℝ)) * ∏ x, μ x ^ g x by field_simp]
  gcongr

/-- **Discretization** (Park–Pham 2024, Section 3.2, p. 1309, displays (37) and the comparison on
p. 1311). For `N ≥ 1`, a finite class `F` of bounded measurable functions `T → ℝ≥0` and `δ > 0`,
there are a finite measurable space `Ω`, a measurable `φ : T → Ω` and a finite collection `Λ` of
weight functions on `Ω` with `sup_λ ∑_j λ(φ(y_j)) ≤ N sup_f Z_f(y)` and
`sup_f Z_f(y) ≤ N⁻¹ sup_λ ∑_j λ(φ(y_j)) + δ` for every sample `y`. The cells are the level sets of
`(⌊f/δ⌋)_{f ∈ F}` and `λ_f = δ ⌊f/δ⌋`, as in the proof of
`positiveEmpiricalCover_of_multisetSelectorCoverBound`. -/
theorem exists_discretization {T : Type} [MeasurableSpace T] (N : ℕ) (hN : 0 < N)
    (F : Finset (T → ℝ≥0)) (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) {δ : ℝ}
    (hδ0 : 0 < δ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (_ : MeasurableSpace Ω)
      (_ : MeasurableSingletonClass Ω) (φ : T → Ω) (Λ : Finset (Ω → ℝ≥0)), Measurable φ ∧
      ∀ y : Fin N → T, (sampleSup Λ (fun j => φ (y j)) : ℝ) ≤ N * empSup N F y ∧
        empSup N F y ≤ (sampleSup Λ (fun j => φ (y j)) : ℝ) / N + δ := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : ∀ f ∈ F, ∃ C : ℝ≥0, ∀ x, f x ≤ C := fun f hf => (hF f hf).2
  choose! Cf hCf using hb
  set C : ℝ≥0 := F.sup Cf with hC
  have hfC : ∀ f ∈ F, ∀ y, f y ≤ C := fun f hf y => (hCf f hf y).trans (le_sup hf)
  set K : ℕ := ⌊(C : ℝ) / δ⌋₊ with hK
  set φ : T → ({f // f ∈ F} → Fin (K + 1)) :=
    fun y f => ⟨min ⌊(f.1 y : ℝ) / δ⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hφdef
  have hφ : Measurable φ := by
    refine measurable_pi_iff.2 fun f => ?_
    have h1 : Measurable fun y => ⌊(f.1 y : ℝ) / δ⌋₊ :=
      ((measurable_coe_nnreal_real.comp (hF f.1 f.2).1).div_const δ).nat_floor
    exact (measurable_of_countable (fun n : ℕ =>
      (⟨min n K, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (K + 1)))).comp h1
  have hfloor : ∀ y (f : {f // f ∈ F}), ((φ y f : ℕ) : ℝ) = ⌊(f.1 y : ℝ) / δ⌋₊ := by
    intro y f
    have : ⌊(f.1 y : ℝ) / δ⌋₊ ≤ K := by
      refine Nat.floor_le_floor ?_
      gcongr
      exact_mod_cast hfC f.1 f.2 y
    simp only [hφdef, min_eq_left this]
  set lam : {f // f ∈ F} → ({f // f ∈ F} → Fin (K + 1)) → ℝ≥0 :=
    fun f k => (Real.toNNReal δ) * ((k f : ℕ) : ℝ≥0) with hlam
  have hlamR : ∀ y f, (lam f (φ y) : ℝ) = δ * ⌊(f.1 y : ℝ) / δ⌋₊ := by
    intro y f
    simp only [hlam, NNReal.coe_mul, Real.coe_toNNReal _ hδ0.le, NNReal.coe_natCast]
    rw [hfloor]
  have hlo : ∀ y f, (lam f (φ y) : ℝ) ≤ f.1 y := by
    intro y f
    rw [hlamR]
    have := Nat.floor_le (div_nonneg (f.1 y).2 hδ0.le)
    calc δ * ⌊(f.1 y : ℝ) / δ⌋₊ ≤ δ * ((f.1 y : ℝ) / δ) := by gcongr; exact this
      _ = f.1 y := by field_simp
  have hhi : ∀ y f, (f.1 y : ℝ) ≤ lam f (φ y) + δ := by
    intro y f
    rw [hlamR]
    have := Nat.lt_floor_add_one ((f.1 y : ℝ) / δ)
    have h2 : (f.1 y : ℝ) = δ * ((f.1 y : ℝ) / δ) := by field_simp
    nlinarith
  refine ⟨{f // f ∈ F} → Fin (K + 1), inferInstance, inferInstance, inferInstance, inferInstance,
    φ, univ.image lam, hφ, fun y => ⟨?_, ?_⟩⟩
  · have : sampleSup (univ.image lam) (fun j => φ (y j)) ≤
        (N : ℝ≥0) * F.sup fun f => (N : ℝ≥0)⁻¹ * ∑ i, f (y i) := by
      refine Finset.sup_le fun l hl => ?_
      obtain ⟨f, -, rfl⟩ := mem_image.1 hl
      calc ∑ j, lam f (φ (y j)) ≤ ∑ j, f.1 (y j) := sum_le_sum fun j _ => by
            have := hlo (y j) f
            exact_mod_cast this
        _ = (N : ℝ≥0) * ((N : ℝ≥0)⁻¹ * ∑ i, f.1 (y i)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
        _ ≤ _ := by
            gcongr
            exact le_sup (f := fun f : T → ℝ≥0 => (N : ℝ≥0)⁻¹ * ∑ i, f (y i)) f.2
    unfold empSup
    exact_mod_cast this
  · refine empSup_le_of_forall (by positivity) fun f hf => ?_
    have hs : (∑ j, (lam ⟨f, hf⟩ (φ (y j)) : ℝ)) ≤
        sampleSup (univ.image lam) (fun j => φ (y j)) := by
      have := le_sup (f := fun l : _ → ℝ≥0 => ∑ j, l (φ (y j)))
        (mem_image_of_mem lam (mem_univ ⟨f, hf⟩))
      exact_mod_cast this
    unfold empZ
    calc (N : ℝ)⁻¹ * ∑ i, (f (y i) : ℝ) ≤ (N : ℝ)⁻¹ * ∑ i, ((lam ⟨f, hf⟩ (φ (y i)) : ℝ) + δ) := by
          gcongr with i
          exact hhi (y i) ⟨f, hf⟩
      _ = (N : ℝ)⁻¹ * ∑ i, (lam ⟨f, hf⟩ (φ (y i)) : ℝ) + δ := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
          field_simp
      _ ≤ (sampleSup (univ.image lam) (fun j => φ (y j)) : ℝ) / N + δ := by
          rw [inv_mul_eq_div]
          gcongr

/-- The means under the discretization of `exists_discretization`, for `μ` the law of `φ(Y_1)`:
`N (E - δ) ≤ E sup_λ ∑_j λ(φ(Y_j)) ≤ N E`, where `E = E sup_f Z_f`. -/
theorem sampleSupMean_discretization_bounds {T : Type} [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {φ : T → Ω} (hφ : Measurable φ) {N : ℕ} {F : Finset (T → ℝ≥0)}
    {Λ : Finset (Ω → ℝ≥0)} {δ : ℝ}
    (hR1 : ∀ y : Fin N → T, (sampleSup Λ (fun j => φ (y j)) : ℝ) ≤ N * empSup N F y)
    (hR2 : ∀ y : Fin N → T, empSup N F y ≤ (sampleSup Λ (fun j => φ (y j)) : ℝ) / N + δ)
    (hN : 0 < N) (hint : Integrable (empSup N F) (Measure.pi fun _ : Fin N => ν)) :
    sampleSupMean (fun k => (ν (φ ⁻¹' {k})).toReal) N Λ ≤
        N * ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) ∧
      N * ((∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν)) - δ) ≤
        sampleSupMean (fun k => (ν (φ ⁻¹' {k})).toReal) N Λ := by
  set ν' := Measure.pi fun _ : Fin N => ν
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hDint, hDeq⟩ := integrable_integral_pi_comp ν hφ (N := N)
    (fun x => (sampleSup Λ x : ℝ))
  have hEd : sampleSupMean (fun k => (ν (φ ⁻¹' {k})).toReal) N Λ =
      ∫ y, (sampleSup Λ (fun j => φ (y j)) : ℝ) ∂ν' := by
    rw [hDeq, sampleSupMean]
  rw [hEd]
  constructor
  · rw [← integral_const_mul]
    exact integral_mono hDint (hint.const_mul _) hR1
  · have hle : ∀ y, (N : ℝ) * empSup N F y - N * δ ≤ (sampleSup Λ (fun j => φ (y j)) : ℝ) := by
      intro y
      have := hR2 y
      have h2 : (N : ℝ) * ((sampleSup Λ (fun j => φ (y j)) : ℝ) / N) =
          sampleSup Λ (fun j => φ (y j)) := by field_simp
      nlinarith
    have hint2 : Integrable (fun y => (N : ℝ) * empSup N F y - N * δ) ν' :=
      (hint.const_mul _).sub (integrable_const _)
    have := integral_mono hint2 hDint hle
    rw [integral_sub (hint.const_mul _) (integrable_const _), integral_const_mul,
      integral_const] at this
    simp only [probReal_univ, one_smul] at this
    linarith

/-- **Remark 3.2** of Park–Pham (2024, pp. 1311–1312), for every `c > 0`, with the explicit
constant `L = 8 (⌈128/c⌉ + 1) + 1`. Let `ν` be a probability on a measurable space `T`, `N ≥ 1`,
and `F` a finite class of bounded measurable functions `T → ℝ≥0` with `E = E sup_{f ∈ F} Z_f > 0`.
There are measurable symmetric sets `V_k ⊆ T^k` (invariant under permutations of coordinates)
such that every sample `(Y_1, …, Y_N)` in `{sup_f Z_f ≥ L E}` has, for some `k ≥ 1`, a subsample
`(Y_{i_1}, …, Y_{i_k})` with `i_1 < ⋯ < i_k` in `V_k`, and
`P((Y_1, …, Y_k) ∈ V_k) ≤ (1/2) (c k / N)^k` for every `k` (`Y_j` i.i.d. `ν`).

Reading of the statement: the paper writes "for each `k ≥ 1`, there exists a symmetric set `V_k`
such that … there exists `i_1 < ⋯ < i_k`"; the subsample length `k` is existential (as in the
paper's construction `V_k = ⋃_{|G| = k} V_k(G)`), since a fixed `k > N` admits no subsample.
`E > 0` is assumed as in Theorem 1.3; without it the statement fails for `c < 2`
(`T` a point, `N = 1`, `F = {0}`: the event is everything, so `V_1` must be all of `T`).

On the derivation: Theorem 3.1 as stated (cost `∏_x (e N μ(x))^{G(x)} / G(x)!`) gives the
bound with `c = 1/e` directly, since `k! ≤ k^k`. For `c < 1/e` it needs Theorem 3.1 with the cost
multiplier `1/c` in place of `e` (`MultisetFamilyCoverCostBound`), which the proof of Theorem 3.1
gives with a larger `L`; this is what is used here. The sets `V_k` are those of the paper: the
`k`-tuples whose discretized multiset belongs to the cover. -/
theorem symmetricSubsampleCover {c : ℝ} (hc : 0 < c) {T : Type} [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {F : Finset (T → ℝ≥0)}
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C)
    (hE : 0 < ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    ∃ V : (k : ℕ) → Set (Fin k → T),
      (∀ k, MeasurableSet (V k)) ∧
      (∀ k (σ : Equiv.Perm (Fin k)) (w : Fin k → T), (fun j => w (σ j)) ∈ V k ↔ w ∈ V k) ∧
      (∀ y : Fin N → T,
        (8 * ((⌈128 / c⌉₊ + 1 : ℕ) : ℝ) + 1) *
            ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSup N F y →
          ∃ k, 0 < k ∧ ∃ ι : Fin k → Fin N, StrictMono ι ∧ (fun j => y (ι j)) ∈ V k) ∧
      ∀ k, (Measure.pi fun _ : Fin k => ν) (V k) ≤ ENNReal.ofReal (1 / 2 * (c * k / N) ^ k) := by
  classical
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set E := ∫ y, empSup N F y ∂ν' with hEdef
  set L₀ : ℝ := 8 * ((⌈128 / c⌉₊ + 1 : ℕ) : ℝ) with hL₀
  have hL₀pos : 0 ≤ L₀ := by positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨Ω, _, _, _, _, φ, Λ, hφ, hR⟩ := exists_discretization N hN F hF (δ := E / 2) (by linarith)
  set μ : Ω → ℝ := fun k => (ν (φ ⁻¹' {k})).toReal with hμ
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => ENNReal.toReal_nonneg
  have hμ1 : ∑ k, μ k = 1 := by
    simp only [hμ]
    rw [← ENNReal.toReal_sum fun k _ => measure_ne_top _ _,
      sum_measure_preimage_singleton _ fun k _ => hφ (measurableSet_singleton _)]
    simp
  have hEint : Integrable (empSup N F) ν' := Integrable.of_integral_ne_zero hE.ne'
  obtain ⟨hEd_le, hEd_ge⟩ := sampleSupMean_discretization_bounds ν hφ (fun y => (hR y).1)
    (fun y => (hR y).2) hN hEint
  set Ed := sampleSupMean μ N Λ with hEd
  have hEdpos : 0 < Ed := by
    have : 0 < (N : ℝ) * (E - E / 2) := mul_pos hN' (by linarith)
    exact this.trans_le hEd_ge
  -- Theorem 3.1 with cost multiplier `1/c`
  have hcov : MultisetFamilyCoverCostBound (1 / c) L₀ := by
    refine multisetFamilyCoverCostBound_of_lt (by positivity) ?_
    rw [hL₀, show 128 * (1 / c) = 128 / c by ring]
    have : (0 : ℝ) < ((⌈128 / c⌉₊ + 1 : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨G, hGcov, hGcost⟩ := hcov Ω μ hμ0 hμ1 N hN Λ hEdpos
  have ha : 0 < 1 / c * N := by positivity
  have hcost0 : ∀ g, 0 ≤ multisetCost (1 / c * N) μ g := multisetCost_nonneg ha.le hμ0
  have hG0 : ∀ g ∈ G, g ≠ 0 := by
    rintro g hg rfl
    have := single_le_sum (fun g _ => hcost0 g) hg
    rw [multisetCost_zero] at this
    linarith
  set V : (k : ℕ) → Set (Fin k → T) :=
    fun k => {w | sampleCount (fun j => φ (w j)) ∈ G} with hV
  have hVpre : ∀ k, V k = (fun (w : Fin k → T) j => φ (w j)) ⁻¹'
      {x : Fin k → Ω | sampleCount x ∈ G} := fun k => rfl
  refine ⟨V, fun k => ?_, fun k σ w => ?_, fun y hy => ?_, fun k => ?_⟩
  · -- measurability
    rw [hVpre]
    exact (measurable_pi_iff.2 fun j => hφ.comp (measurable_pi_apply j))
      (Set.toFinite _).measurableSet
  · -- symmetry
    simp only [hV, Set.mem_ofPred_eq]
    rw [sampleCount_comp_perm (fun j => φ (w j)) σ]
  · -- the inclusion
    have hlarge : L₀ * Ed ≤ (multisetSup Λ (sampleCount fun j => φ (y j)) : ℝ) := by
      rw [← sampleSup_eq_multisetSup]
      have h2 := (hR y).2
      have h3 : (N : ℝ) * ((sampleSup Λ (fun j => φ (y j)) : ℝ) / N) =
          sampleSup Λ (fun j => φ (y j)) := by field_simp
      have h4 : (N : ℝ) * ((L₀ + 1) * E) - N * (E / 2) ≤ sampleSup Λ (fun j => φ (y j)) := by
        nlinarith
      have h5 : L₀ * Ed ≤ L₀ * (N * E) := mul_le_mul_of_nonneg_left hEd_le hL₀pos
      nlinarith
    obtain ⟨g, hg, hgle⟩ := hGcov _ hlarge
    obtain ⟨ι, hι, hιg⟩ := exists_strictMono_sampleCount (fun j => φ (y j)) hgle
    refine ⟨∑ x, g x, ?_, ι, hι, ?_⟩
    · rw [pos_iff_ne_zero]
      intro h0
      exact hG0 g hg (funext fun x => (sum_eq_zero_iff.1 h0) x (mem_univ x))
    · simp only [hV, Set.mem_ofPred_eq]
      rw [hιg]
      exact hg
  · -- the probability bound
    have hmeas := measure_pi_comp_mem ν hφ (N := k) {x : Fin k → Ω | sampleCount x ∈ G}
    rw [hVpre]
    refine hmeas.trans_le (ENNReal.ofReal_le_ofReal ?_)
    have hπ : ∀ x : Fin k → Ω, ∏ j, (ν (φ ⁻¹' {x j})).toReal = ∏ j, μ (x j) := fun x => rfl
    simp only [hπ]
    have h1 : ∑ x : Fin k → Ω, (∏ j, μ (x j)) *
        (if x ∈ {x : Fin k → Ω | sampleCount x ∈ G} then 1 else 0) =
        ∑ s ∈ piAntidiag univ k, multinomialWeight μ k s * (if s ∈ G then 1 else 0) := by
      rw [← sum_prod_mul_sampleCount μ k (fun s => if s ∈ G then 1 else 0)]
      rfl
    rw [h1]
    calc ∑ s ∈ piAntidiag univ k, multinomialWeight μ k s * (if s ∈ G then 1 else 0)
        = ∑ s ∈ (piAntidiag univ k).filter (· ∈ G), multinomialWeight μ k s := by
          rw [sum_filter]; exact sum_congr rfl fun s _ => by split_ifs <;> simp
      _ ≤ ∑ s ∈ (piAntidiag univ k).filter (· ∈ G),
            (c * k / N) ^ k * multisetCost (1 / c * N) μ s := by
          refine sum_le_sum fun s hs => ?_
          have hsk : ∑ x, s x = k := (mem_piAntidiag.1 (mem_filter.1 hs).1).1
          have := multinomialWeight_le_mul_multisetCost hμ0 ha hsk
          rwa [show (k : ℝ) / (1 / c * N) = c * k / N by field_simp] at this
      _ ≤ ∑ s ∈ G, (c * k / N) ^ k * multisetCost (1 / c * N) μ s := by
          refine sum_le_sum_of_subset_of_nonneg (fun s hs => (mem_filter.1 hs).2) fun s _ _ =>
            mul_nonneg (by positivity) (hcost0 s)
      _ = (c * k / N) ^ k * ∑ s ∈ G, multisetCost (1 / c * N) μ s := by rw [mul_sum]
      _ ≤ (c * k / N) ^ k * (1 / 2) := by gcongr
      _ = 1 / 2 * (c * k / N) ^ k := by ring

/-- **Remark 3.2** of Park–Pham (2024, pp. 1311–1312) as stated: for every `c > 0` there is
`L > 0` with the property of `symmetricSubsampleCover`, uniformly in `T`, `ν`, `N` and `F`. -/
theorem exists_symmetricSubsampleCover {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ (T : Type) [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
      (N : ℕ), 0 < N → ∀ F : Finset (T → ℝ≥0),
      (∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) →
      0 < ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) →
      ∃ V : (k : ℕ) → Set (Fin k → T),
        (∀ k, MeasurableSet (V k)) ∧
        (∀ k (σ : Equiv.Perm (Fin k)) (w : Fin k → T), (fun j => w (σ j)) ∈ V k ↔ w ∈ V k) ∧
        (∀ y : Fin N → T, L * ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSup N F y →
          ∃ k, 0 < k ∧ ∃ ι : Fin k → Fin N, StrictMono ι ∧ (fun j => y (ι j)) ∈ V k) ∧
        ∀ k, (Measure.pi fun _ : Fin k => ν) (V k) ≤ ENNReal.ofReal (1 / 2 * (c * k / N) ^ k) :=
  ⟨8 * ((⌈128 / c⌉₊ + 1 : ℕ) : ℝ) + 1, by positivity,
    fun _ _ ν _ _ hN _ hF hE => symmetricSubsampleCover hc ν hN hF hE⟩

end Remark

/-! ### Non-vacuity -/

section Examples

open MeasureTheory

/-- The infinite collection `{λ : λ_i ≤ 1 for all i}` of weight functions on `Fin 1`. -/
def unitBoxWeights : Set (Fin 1 → ℝ≥0) := {l | ∀ i, l i ≤ 1}

lemma supSumSet_unitBoxWeights (A : Finset (Fin 1)) :
    supSumSet unitBoxWeights A = (A.card : ℝ≥0∞) := by
  apply le_antisymm
  · refine iSup₂_le fun l hl => ?_
    have h : ∑ i ∈ A, l i ≤ ∑ _i ∈ A, (1 : ℝ≥0) := sum_le_sum fun i _ => hl i
    rw [sum_const, nsmul_one] at h
    exact_mod_cast h
  · have h := coe_sum_le_supSumSet (Λ := unitBoxWeights) (l := fun _ => 1) (fun _ => le_rfl) A
    simpa using h

lemma expSupSet_unitBoxWeights :
    expSupSet (1 / 4096 : ℝ) unitBoxWeights = ENNReal.ofReal (1 / 4096) := by
  have h := sum_muP_mul_card (α := Fin 1) (1 / 4096 : ℝ)
  simp only [Fintype.card_fin, Nat.cast_one, one_mul] at h
  have h2 : expSupSet (1 / 4096 : ℝ) unitBoxWeights =
      ENNReal.ofReal (∑ B : Finset (Fin 1), muP (1 / 4096) B * (B.card : ℝ)) := by
    rw [expSupSet, ENNReal.ofReal_sum_of_nonneg (s := univ)
      (f := fun B : Finset (Fin 1) => muP (1 / 4096) B * (B.card : ℝ)) fun B _ =>
        mul_nonneg (muP_nonneg (by norm_num) (by norm_num) B) (Nat.cast_nonneg _)]
    refine sum_congr rfl fun A _ => ?_
    rw [supSumSet_unitBoxWeights, ENNReal.ofReal_mul (muP_nonneg (by norm_num) (by norm_num) A),
      ENNReal.ofReal_natCast]
  rw [h2, h]

/-- Non-vacuity of `isPSmall_largeSupFamilySet` (Theorem 1.2 for arbitrary `Λ`): for `X = Fin 1`,
`p = 1/4096` and the infinite collection `Λ = {λ : λ ≤ 1}`, the expectation is `1/4096`
(positive and finite), and the family of Theorem 1.2 with `L = 2048` contains `X`. -/
theorem selectorSet_example :
    0 < expSupSet (1 / 4096 : ℝ) unitBoxWeights ∧ expSupSet (1 / 4096 : ℝ) unitBoxWeights ≠ ⊤ ∧
      univ ∈ largeSupFamilySet (1 / 4096 : ℝ) 2048 unitBoxWeights ∧
      IsPSmall (1 / 4096 : ℝ) (largeSupFamilySet (1 / 4096 : ℝ) 2048 unitBoxWeights) := by
  have hE := expSupSet_unitBoxWeights
  have hpos : 0 < expSupSet (1 / 4096 : ℝ) unitBoxWeights := by
    rw [hE]; exact ENNReal.ofReal_pos.2 (by norm_num)
  have htop : expSupSet (1 / 4096 : ℝ) unitBoxWeights ≠ ⊤ := by rw [hE]; exact ENNReal.ofReal_ne_top
  refine ⟨hpos, htop, ?_, isPSmall_largeSupFamilySet (by norm_num) (by norm_num) (by norm_num)
    hpos htop⟩
  rw [largeSupFamilySet, mem_filter, hE, supSumSet_unitBoxWeights, ← ENNReal.ofReal_mul
    (by norm_num)]
  refine ⟨mem_univ _, ?_⟩
  simp only [card_univ, Fintype.card_fin, Nat.cast_one]
  exact ENNReal.ofReal_le_one.2 (by norm_num)

/-- Non-vacuity of `multisetMeanBound_quarter` (Theorem 3.3): on a one-point set with `μ = 1`,
`A = 1`, `N = 1`, `K = 128`, the family `{δ}` with `λ ≡ 1` satisfies (46) and has no cover of
cost at most `1/2`. -/
example : (1 : ℝ) / 4 ≤ ∑ s ∈ piAntidiag univ (128 * 1),
    multinomialWeight (fun _ : Unit => (1 : ℝ)) (128 * 1) s *
      (multisetFamSup {fun _ => 1} (fun _ _ => 1) s : ℝ) :=
  multisetMeanBound_quarter (A := 1) (by norm_num) (K := 128) (by norm_num) (by norm_num) Unit
    (fun _ => 1) (fun _ => zero_le_one) (by simp) 1 one_pos {fun _ => 1} (fun _ _ => 1)
    (fun S hS => by rw [mem_singleton.1 hS]; simp)
    (by simpa using not_isMultisetSmall_single_unit)

/-- The weights `μ(true) = 1/4096`, `μ(false) = 4095/4096` on `Bool`. -/
noncomputable def exBernWeight : Bool → ℝ := fun b => if b then 1 / 4096 else 4095 / 4096

/-- The indicator of `true` on `Bool`. -/
noncomputable def exIndTrue : Bool → ℝ≥0 := fun b => if b then 1 else 0

lemma exBernWeight_nonneg (b : Bool) : 0 ≤ exBernWeight b := by
  unfold exBernWeight; split_ifs <;> norm_num

lemma sum_exBernWeight : ∑ b, exBernWeight b = 1 := by simp [exBernWeight]; norm_num

lemma sampleSupMean_exBernWeight : sampleSupMean exBernWeight 1 {exIndTrue} = 1 / 4096 := by
  unfold sampleSupMean sampleSup exIndTrue exBernWeight
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp

/-- Non-vacuity of `multisetFamilyCoverBound_of_lt` (Theorem 3.1 with `L = 1393`): for
`Ω = Bool`, `μ(true) = 1/4096`, `N = 1` and `Λ = {1_{true}}`, the mean is `1/4096 > 0`, and the
multiset with multiplicities `5` at `true` and `7` at `false` lies in the family (34). -/
theorem multisetFamilyCover_of_lt_example :
    0 < sampleSupMean exBernWeight 1 {exIndTrue} ∧
      1393 * sampleSupMean exBernWeight 1 {exIndTrue} ≤
        (multisetSup {exIndTrue} (fun b => if b then 5 else 7) : ℝ) ∧
      ∃ G : Finset (Bool → ℕ),
        (∀ s : Bool → ℕ, 1393 * sampleSupMean exBernWeight 1 {exIndTrue} ≤
            (multisetSup {exIndTrue} s : ℝ) → ∃ g ∈ G, g ≤ s) ∧
          ∑ g ∈ G, multisetCost (Real.exp 1 * (1 : ℕ)) exBernWeight g ≤ 1 / 2 := by
  have hE := sampleSupMean_exBernWeight
  have hpos : 0 < sampleSupMean exBernWeight 1 {exIndTrue} := by rw [hE]; norm_num
  refine ⟨hpos, ?_, multisetFamilyCoverBound_of_lt (by norm_num) Bool exBernWeight
    exBernWeight_nonneg sum_exBernWeight 1 one_pos {exIndTrue} hpos⟩
  rw [hE]
  simp [multisetSup, exIndTrue]
  norm_num

/-- `ν = Bernoulli(1/4096)` on `Bool`, with masses `exBernWeight`. -/
noncomputable def exBernMeasure : Measure Bool :=
  (PMF.ofFintype (fun b => ENNReal.ofReal (exBernWeight b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => exBernWeight_nonneg b, sum_exBernWeight,
      ENNReal.ofReal_one])).toMeasure

instance : IsProbabilityMeasure exBernMeasure := by
  unfold exBernMeasure; infer_instance

lemma exBernMeasure_singleton (b : Bool) :
    (exBernMeasure (id ⁻¹' {b})).toReal = exBernWeight b := by
  unfold exBernMeasure
  rw [Set.preimage_id, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (exBernWeight_nonneg b)]

/-- Expectations of functions of one Bernoulli(`1/4096`) draw. -/
lemma integral_exBernMeasure (h : (Fin 1 → Bool) → ℝ) :
    Integrable h (Measure.pi fun _ : Fin 1 => exBernMeasure) ∧
      ∫ y, h y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) =
        1 / 4096 * h (fun _ => true) + 4095 / 4096 * h (fun _ => false) := by
  have h' := integrable_integral_pi_comp exBernMeasure measurable_id (N := 1) h
  simp only [id] at h'
  refine ⟨h'.1, ?_⟩
  rw [h'.2, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp only [Fintype.sum_bool, Equiv.funUnique_symm_apply, Fin.prod_univ_one,
    exBernMeasure_singleton]
  have hu : ∀ b : Bool, (uniqueElim b : Fin 1 → Bool) = fun _ => b := fun b =>
    funext fun i => by rw [Subsingleton.elim i default, uniqueElim_default]
  simp [exBernWeight, hu]

/-- The countable class `g_n = (n / (n + 1)) 1_{true}`, totally bounded for the uniform distance;
its supremum `1_{true}` is not attained. -/
noncomputable def ratioClass : Set (Bool → ℝ≥0) :=
  Set.range fun n : ℕ => fun b => if b then (n : ℝ≥0) / (n + 1) else 0

lemma ratio_le_one (n : ℕ) : (n : ℝ≥0) / (n + 1) ≤ 1 :=
  div_le_one_of_le₀ (by simp) (by positivity)

lemma ratioClass_le {f : Bool → ℝ≥0} (hf : f ∈ ratioClass) (b : Bool) : f b ≤ exIndTrue b := by
  obtain ⟨n, rfl⟩ := hf
  cases b <;> simp [exIndTrue, ratio_le_one]

lemma hasUniformNets_ratioClass : HasUniformNets ratioClass := by
  intro δ hδ
  set g : ℕ → Bool → ℝ≥0 := fun n b => if b then (n : ℝ≥0) / (n + 1) else 0 with hg
  set M := ⌈1 / δ⌉₊
  refine ⟨(range (M + 1)).image g, fun f hf => ?_, ?_⟩
  · obtain ⟨n, -, rfl⟩ := mem_image.1 hf
    exact ⟨n, rfl⟩
  · rintro f ⟨n, rfl⟩
    by_cases hn : n ≤ M
    · exact ⟨g n, mem_image_of_mem g (mem_range.2 (Nat.lt_succ_of_le hn)),
        fun x => by simp [hg, hδ.le]⟩
    · refine ⟨g M, mem_image_of_mem g (mem_range.2 (Nat.lt_succ_self M)), fun x => ?_⟩
      push Not at hn
      cases x
      · simp [hg, hδ.le]
      · simp only [hg, ite_true, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
          NNReal.coe_one]
        have hM : (1 : ℝ) / δ ≤ M := Nat.le_ceil _
        have hnM : (M : ℝ) < n := by exact_mod_cast hn
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        have h1 : (n : ℝ) / (n + 1) - M / (M + 1) ≤ 1 / (M + 1) := by
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          nlinarith
        have h2 : 0 ≤ (n : ℝ) / (n + 1) - M / (M + 1) := by
          rw [div_sub_div _ _ (by positivity) (by positivity)]
          refine div_nonneg ?_ (by positivity)
          nlinarith
        have h3 : (1 : ℝ) / (M + 1) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hδ] at hM
          nlinarith
        rw [abs_of_nonneg h2]
        linarith

/-- Non-vacuity of `positiveEmpiricalCover_hasUniformNets_of_lt` (Theorem 1.3 for totally bounded
classes, `L = 1394`): for `T = Bool`, `ν = Bernoulli(1/4096)`, `N = 1` and the infinite class
`{(n / (n + 1)) 1_{true} : n ∈ ℕ}` (uniformly totally bounded, supremum not attained), the
hypotheses hold and the large-supremum event contains the sample `(true)`. -/
theorem positiveEmpiricalCover_hasUniformNets_example :
    (∀ f ∈ ratioClass, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) ∧ HasUniformNets ratioClass ∧
      0 < ∫ y, empSupSet 1 ratioClass y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) ∧
      1394 * ∫ y, empSupSet 1 ratioClass y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) ≤
        empSupSet 1 ratioClass (fun _ => true) := by
  have hF : ∀ f ∈ ratioClass, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C := fun f hf =>
    ⟨measurable_of_countable _, 1, fun b => (ratioClass_le hf b).trans (by
      cases b <;> simp [exIndTrue])⟩
  have hC : ∀ f ∈ ratioClass, ∀ x, f x ≤ 1 := fun f hf b =>
    (ratioClass_le hf b).trans (by cases b <;> simp [exIndTrue])
  have hnet := hasUniformNets_ratioClass
  have hint := integrable_empSupSet (ν := exBernMeasure) one_pos (fun f hf => (hF f hf).1) hC hnet
  set g₁ : Bool → ℝ≥0 := fun b => if b then ((1 : ℕ) : ℝ≥0) / ((1 : ℕ) + 1) else 0 with hg₁
  have hg₁F : g₁ ∈ ratioClass := ⟨1, rfl⟩
  have hlo : ∀ y : Fin 1 → Bool, empZ 1 g₁ y ≤ empSupSet 1 ratioClass y := fun y =>
    le_ciSup (f := fun f : ratioClass => empZ 1 f.1 y) (bddAbove_empZ hC y) ⟨g₁, hg₁F⟩
  have hhi : ∀ y : Fin 1 → Bool, empSupSet 1 ratioClass y ≤ empZ 1 exIndTrue y := fun y =>
    Real.iSup_le (fun f => by
      have := empZ_le_empZ_add (δ := 0) one_pos (f := f.1) (f' := exIndTrue)
        (fun x => by have := ratioClass_le f.2 x; simp only [add_zero]; exact_mod_cast this) y
      simpa using this) (empZ_nonneg 1 exIndTrue y)
  obtain ⟨hilo, hvlo⟩ := integral_exBernMeasure (empZ 1 g₁)
  obtain ⟨hihi, hvhi⟩ := integral_exBernMeasure (empZ 1 exIndTrue)
  have h1 := integral_mono hilo hint hlo
  have h2 := integral_mono hint hihi hhi
  have hv1 : 1 / 4096 * empZ 1 g₁ (fun _ => true) + 4095 / 4096 * empZ 1 g₁ (fun _ => false) =
      1 / 8192 := by
    simp [empZ, hg₁]; norm_num
  have hv2 : 1 / 4096 * empZ 1 exIndTrue (fun _ => true) +
      4095 / 4096 * empZ 1 exIndTrue (fun _ => false) = 1 / 4096 := by
    simp [empZ, exIndTrue]
  rw [hvlo, hv1] at h1
  rw [hvhi, hv2] at h2
  have h3 : (1 : ℝ) / 2 ≤ empSupSet 1 ratioClass (fun _ => true) := by
    have := hlo (fun _ => true)
    have hv : empZ 1 g₁ (fun _ => true) = 1 / 2 := by simp [empZ, hg₁]; norm_num
    linarith
  exact ⟨hF, hnet, by linarith, by linarith⟩

lemma integral_empSup_exIndTrue :
    ∫ y, empSup 1 {exIndTrue} y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) = 1 / 4096 := by
  rw [(integral_exBernMeasure (empSup 1 {exIndTrue})).2]
  simp [empSup, exIndTrue]

/-- Non-vacuity of `symmetricSubsampleCover` (Remark 3.2) with `c = 1` (`L = 1033`): for
`T = Bool`, `ν = Bernoulli(1/4096)`, `N = 1` and `F = {1_{true}}`, the hypotheses hold and the
large-supremum event contains the sample `(true)`, which therefore has a subsample in some `V_k`. -/
theorem symmetricSubsampleCover_example :
    (∀ f ∈ ({exIndTrue} : Finset (Bool → ℝ≥0)), Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) ∧
      0 < ∫ y, empSup 1 {exIndTrue} y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) ∧
      (8 * ((⌈128 / (1 : ℝ)⌉₊ + 1 : ℕ) : ℝ) + 1) *
          ∫ y, empSup 1 {exIndTrue} y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) ≤
        empSup 1 {exIndTrue} (fun _ => true) := by
  refine ⟨fun f hf => ?_, by rw [integral_empSup_exIndTrue]; norm_num, ?_⟩
  · rw [mem_singleton.1 hf]
    exact ⟨measurable_of_countable _, 1, fun b => by cases b <;> simp [exIndTrue]⟩
  · rw [integral_empSup_exIndTrue]
    have hc : ⌈(128 : ℝ) / 1⌉₊ = 128 := by
      rw [div_one]; exact_mod_cast Nat.ceil_natCast 128
    rw [hc]
    simp [empSup, exIndTrue]
    norm_num

end Examples

end EmpiricalProcess.ParkPham
