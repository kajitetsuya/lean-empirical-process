/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CsikosMustafaKupavskii
import EmpiricalProcess.Literature.EisenstatAngluinDesign
import Mathlib.Analysis.Convex.Radon

/-!
# Half-spaces: VC-dimension, open half-spaces, and k-fold operations

Companion to the lower bound of Csikós, Mustafa and Kupavskii (2019) for k-fold unions of
half-spaces. The facts used there without proof are proved here.

## Main results

* `vcDim_le_finrank_add_one`: in a finite-dimensional real vector space `E`, a class of convex
  sets whose complements are convex shatters no set of `dim E + 2` points (Radon's theorem), so its
  VC-dimension is at most `dim E + 1`.
* `vcDim_closedHalfSpaces`, `vcDim_openHalfSpaces`: the closed and the open half-spaces of `ℝ^ι`,
  `ι` finite and nonempty, have VC-dimension exactly `|ι| + 1` (the fact quoted by Csikós, Mustafa
  and Kupavskii 2019, p. 2: "the VC-dimension of the set system induced by half-spaces in `ℝ^d` is
  `d + 1`").
* `shatters_kUnion_closedHalfSpaces_iff`, `shatters_kInter_closedHalfSpaces_iff`,
  `shatters_kSymmDiff_closedHalfSpaces_iff`: **Remark 2** of Csikós, Mustafa and Kupavskii
  (2019, p. 3), for the three k-fold operations: a finite set is shattered by the k-fold unions
  (intersections, symmetric differences) of closed half-spaces if and only if it is shattered by
  those of open half-spaces. The reason is that on a finite set every closed half-space agrees
  with an open one and conversely (`exists_openHalfSpace_agree`, `exists_closedHalfSpace_agree`).
* `shatters_kInter_closedHalfSpaces_of_kUnion`: **Remark 3** (p. 3), the De Morgan step from
  unions to intersections: the complements of open half-spaces are the closed half-spaces.
* `kSymmDiff`: the k-fold symmetric difference (p. 1: the points lying in an odd number of
  `R₁, …, R_k`), with the upper bound `card_le_of_shatters_kSymmDiff` (the `O(d k log k)` bound of
  the remark after Theorem A, p. 2).

## References

M. Csikós, N. H. Mustafa and A. Kupavskii (2019), *Tight lower bounds on the VC-dimension of
geometric set systems*, J. Mach. Learn. Res. 20, 1–8: §1, pp. 1–2; Remarks 2 and 3, p. 3.
J. Radon (1921), *Mengen konvexer Körper, die einen gemeinsamen Punkt enthalten*, Math. Ann. 83,
113–115 (Mathlib's `Convex.radon_partition`).
-/

namespace EmpiricalProcess

namespace CsikosMustafaKupavskii

open Finset

variable {α : Type*}

/-! ### The k-fold symmetric difference -/

/-- The k-fold symmetric difference of `C`: for `k` (not necessarily distinct) members
`A 0, …, A (k - 1)` of `C`, the points lying in an odd number of them (Csikós, Mustafa and
Kupavskii 2019, p. 1). -/
def kSymmDiff (C : Set (Set α)) (k : ℕ) : Set (Set α) :=
  {u | ∃ A : Fin k → Set α, (∀ l, A l ∈ C) ∧
    u = {x | Odd {l | x ∈ A l}.ncard}}

/-- **Upper bound for k-fold symmetric differences** (Csikós, Mustafa and Kupavskii 2019, remark
after Theorem A, p. 2): if `C` shatters no set of more than `d` points, a set shattered by the
k-fold symmetric differences of `C` has at most `2 d k log₂ (3 k)` points. The explicit constant
is derived here; the paper states `O(VC-dim · k log k)`, citing Matoušek (2002). -/
theorem card_le_of_shatters_kSymmDiff {C : Set (Set α)} {s : Finset α} {k d : ℕ}
    (hd : ∀ u : Finset α, Shatters C u → u.card ≤ d) (hs : Shatters (kSymmDiff C k) s) :
    (s.card : ℝ) ≤ 2 * d * k * Real.logb 2 (3 * k) :=
  card_le_of_shatters_of_mem_iff (E := kSymmDiff C k) (fun p => Odd {l | p l}.ncard) hd
    (fun _ ⟨A, hA, hu⟩ => ⟨A, hA, fun x => by rw [hu]; rfl⟩) hs

/-! ### Transfer of shattering along agreeing classes -/

/-- If every member of `C` agrees on `s` with a member of `C'`, then any fixed pointwise Boolean
combination of `k` members transfers: shattering of `s` by the combinations from `C` gives
shattering by those from `C'`. -/
theorem shatters_of_agree_of_mem_iff {C C' E E' : Set (Set α)} {s : Finset α} {k : ℕ}
    (b : (Fin k → Prop) → Prop)
    (hE : ∀ u ∈ E, ∃ A : Fin k → Set α, (∀ l, A l ∈ C) ∧ ∀ x, x ∈ u ↔ b fun l => x ∈ A l)
    (hE' : ∀ A : Fin k → Set α, (∀ l, A l ∈ C') → {x | b fun l => x ∈ A l} ∈ E')
    (hCC' : ∀ c ∈ C, ∃ c' ∈ C', ∀ x ∈ s, x ∈ c ↔ x ∈ c') (hs : Shatters E s) :
    Shatters E' s := by
  intro t ht
  obtain ⟨u, hu, hsu⟩ := hs t ht
  obtain ⟨A, hA, hAu⟩ := hE u hu
  choose A' hA' hAA' using fun l => hCC' (A l) (hA l)
  refine ⟨_, hE' A' hA', ?_⟩
  rw [← hsu]
  ext x
  simp only [Set.mem_inter_iff, mem_coe, Set.mem_ofPred_eq, hAu]
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    have : (fun l => x ∈ A' l) = fun l => x ∈ A l := funext fun l => propext (hAA' l x hx).symm
    rwa [this] at hb
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    have : (fun l => x ∈ A' l) = fun l => x ∈ A l := funext fun l => propext (hAA' l x hx).symm
    rwa [this]

theorem shatters_kUnion_of_agree {C C' : Set (Set α)} {s : Finset α} {k : ℕ}
    (hCC' : ∀ c ∈ C, ∃ c' ∈ C', ∀ x ∈ s, x ∈ c ↔ x ∈ c') (hs : Shatters (kUnion C k) s) :
    Shatters (kUnion C' k) s :=
  shatters_of_agree_of_mem_iff (E := kUnion C k) (E' := kUnion C' k)
    (fun p => ∃ l, p l)
    (fun _ ⟨A, hA, hu⟩ => ⟨A, hA, fun x => by rw [← hu, Set.mem_iUnion]⟩)
    (fun A hA => ⟨A, hA, by ext x; simp⟩) hCC' hs

theorem shatters_kInter_of_agree {C C' : Set (Set α)} {s : Finset α} {k : ℕ}
    (hCC' : ∀ c ∈ C, ∃ c' ∈ C', ∀ x ∈ s, x ∈ c ↔ x ∈ c') (hs : Shatters (kInter C k) s) :
    Shatters (kInter C' k) s :=
  shatters_of_agree_of_mem_iff (E := kInter C k) (E' := kInter C' k)
    (fun p => ∀ l, p l)
    (fun _ ⟨A, hA, hu⟩ => ⟨A, hA, fun x => by rw [← hu, Set.mem_iInter]⟩)
    (fun A hA => ⟨A, hA, by ext x; simp⟩) hCC' hs

theorem shatters_kSymmDiff_of_agree {C C' : Set (Set α)} {s : Finset α} {k : ℕ}
    (hCC' : ∀ c ∈ C, ∃ c' ∈ C', ∀ x ∈ s, x ∈ c ↔ x ∈ c') (hs : Shatters (kSymmDiff C k) s) :
    Shatters (kSymmDiff C' k) s :=
  shatters_of_agree_of_mem_iff (E := kSymmDiff C k) (E' := kSymmDiff C' k)
    (fun p => Odd {l | p l}.ncard)
    (fun _ ⟨A, hA, hu⟩ => ⟨A, hA, fun x => by rw [hu]; rfl⟩)
    (fun A hA => ⟨A, hA, rfl⟩) hCC' hs

/-! ### Open half-spaces -/

/-- The open half-spaces `{y | ∑ i, w i y i < c}`, `w ≠ 0`, of `ℝ^ι`. -/
def openHalfSpaces (ι : Type*) [Fintype ι] : Set (Set (ι → ℝ)) :=
  {u | ∃ w : ι → ℝ, w ≠ 0 ∧ ∃ c : ℝ, {y | ∑ i, w i * y i < c} = u}

variable {ι : Type*} [Fintype ι]

private theorem isLinearMap_sum_mul (w : ι → ℝ) : IsLinearMap ℝ fun y : ι → ℝ => ∑ i, w i * y i :=
  ⟨fun y z => by simp [mul_add, sum_add_distrib], fun a y => by
    simp [mul_sum, mul_left_comm]⟩

theorem convex_and_compl_of_mem_closedHalfSpaces {u : Set (ι → ℝ)}
    (hu : u ∈ closedHalfSpaces ι) : Convex ℝ u ∧ Convex ℝ uᶜ := by
  obtain ⟨w, -, c, rfl⟩ := hu
  refine ⟨convex_halfSpace_le (isLinearMap_sum_mul w) c, ?_⟩
  rw [Set.compl_ofPred]
  simp only [not_le]
  exact convex_halfSpace_gt (isLinearMap_sum_mul w) c

theorem convex_and_compl_of_mem_openHalfSpaces {u : Set (ι → ℝ)}
    (hu : u ∈ openHalfSpaces ι) : Convex ℝ u ∧ Convex ℝ uᶜ := by
  obtain ⟨w, -, c, rfl⟩ := hu
  refine ⟨convex_halfSpace_lt (isLinearMap_sum_mul w) c, ?_⟩
  rw [Set.compl_ofPred]
  simp only [not_lt]
  exact convex_halfSpace_ge (isLinearMap_sum_mul w) c

/-- The complements of the open half-spaces are the closed half-spaces. -/
theorem compl_image_openHalfSpaces : compl '' openHalfSpaces ι = closedHalfSpaces ι := by
  ext u
  constructor
  · rintro ⟨v, ⟨w, hw, c, rfl⟩, rfl⟩
    refine ⟨-w, neg_ne_zero.2 hw, -c, ?_⟩
    ext y
    simp [sum_neg_distrib]
  · rintro ⟨w, hw, c, rfl⟩
    refine ⟨_, ⟨-w, neg_ne_zero.2 hw, -c, rfl⟩, ?_⟩
    ext y
    simp [sum_neg_distrib]

/-! ### Radon's theorem and the VC-dimension -/

/-- **Radon's theorem, shattering form.** In a finite-dimensional real vector space `E`, a class
of convex sets with convex complements shatters no set of at least `dim E + 2` points. -/
theorem not_shatters_of_convex_compl {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {C : Set (Set E)} (hC : ∀ c ∈ C, Convex ℝ c ∧ Convex ℝ cᶜ)
    {s : Finset E} (hs : Module.finrank ℝ E + 2 ≤ s.card) : ¬ Shatters C s := by
  classical
  intro hsh
  have hdep : ¬ AffineIndependent ℝ (fun p : s => (p : E)) := by
    intro hai
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range fun p : s => (p : E)))
    simp only [Fintype.card_coe] at h1
    omega
  obtain ⟨I, z, hz1, hz2⟩ := Convex.radon_partition hdep
  obtain ⟨c, hc, hsc⟩ :=
    hsh (s.filter fun p => ∃ h : p ∈ s, (⟨p, h⟩ : s) ∈ I) (filter_subset _ _)
  have h1 : (fun p : s => (p : E)) '' I ⊆ c := by
    rintro _ ⟨p, hp, rfl⟩
    have : (p : E) ∈ (s : Set E) ∩ c := by
      rw [hsc]
      exact mem_filter.2 ⟨p.2, p.2, hp⟩
    exact this.2
  have h2 : (fun p : s => (p : E)) '' Iᶜ ⊆ cᶜ := by
    rintro _ ⟨p, hp, rfl⟩ hpc
    have : (p : E) ∈ (s : Set E) ∩ c := ⟨p.2, hpc⟩
    rw [hsc] at this
    obtain ⟨-, h, hI⟩ := mem_filter.1 this
    exact hp hI
  exact convexHull_min h2 (hC c hc).2 hz2 (convexHull_min h1 (hC c hc).1 hz1)

/-- A class of convex sets with convex complements in a finite-dimensional real vector space has
VC-dimension at most `dim E + 1`. -/
theorem vcDim_le_finrank_add_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {C : Set (Set E)} (hC : ∀ c ∈ C, Convex ℝ c ∧ Convex ℝ cᶜ) :
    vcDim C ≤ (Module.finrank ℝ E + 1 : ℕ) :=
  vcDim_le_of_not_shatters fun _ hs => not_shatters_of_convex_compl hC (by omega)

/-- The points `0, e_i` of `ℝ^ι`, labelled by `Option ι`. -/
noncomputable def cornerPoint [DecidableEq ι] : Option ι → ι → ℝ
  | none => 0
  | some i => Pi.single i 1

private theorem sum_mul_cornerPoint [DecidableEq ι] (w : ι → ℝ) (p : Option ι) :
    ∑ i, w i * cornerPoint p i = match p with | none => 0 | some j => w j := by
  classical
  cases p with
  | none => simp [cornerPoint]
  | some j => simp [cornerPoint, Pi.single_apply]

omit [Fintype ι] in
theorem cornerPoint_injective [DecidableEq ι] : Function.Injective (cornerPoint (ι := ι)) := by
  classical
  intro p q h
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some j =>
      have := congrFun h j
      simp [cornerPoint] at this
  | some i =>
    cases q with
    | none =>
      have := congrFun h i
      simp [cornerPoint] at this
    | some j =>
      have := congrFun h i
      simp only [cornerPoint, Pi.single_eq_same] at this
      by_contra hij
      have hij' : i ≠ j := fun e => hij (by rw [e])
      rw [Pi.single_eq_of_ne hij'] at this
      exact one_ne_zero this

/-- The `|ι| + 1` points `0, e_i` are shattered by the closed half-spaces. -/
theorem shatters_closedHalfSpaces_cornerPoint [DecidableEq ι] [Nonempty ι] :
    Shatters (closedHalfSpaces ι) (univ.image cornerPoint) := by
  classical
  refine shatters_image_of_forall fun t _ => ?_
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨{y | ∑ i, (fun i => if some i ∈ t then (-1 : ℝ) else 1) i * y i ≤
    if none ∈ t then 0 else -1 / 2}, ⟨_, fun h0 => ?_, _, rfl⟩, fun p _ => ?_⟩
  · have := congrFun h0 i₀
    simp only [Pi.zero_apply] at this
    split_ifs at this <;> norm_num at this
  · simp only [Set.mem_ofPred_eq, sum_mul_cornerPoint]
    cases p with
    | none => by_cases h : none ∈ t <;> simp [h]; norm_num
    | some j =>
      by_cases h : some j ∈ t <;> by_cases h' : none ∈ t <;> simp [h, h'] <;> norm_num

/-- The `|ι| + 1` points `0, e_i` are shattered by the open half-spaces. -/
theorem shatters_openHalfSpaces_cornerPoint [DecidableEq ι] [Nonempty ι] :
    Shatters (openHalfSpaces ι) (univ.image cornerPoint) := by
  classical
  refine shatters_image_of_forall fun t _ => ?_
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨{y | ∑ i, (fun i => if some i ∈ t then (-1 : ℝ) else 1) i * y i <
    if none ∈ t then 1 / 2 else 0}, ⟨_, fun h0 => ?_, _, rfl⟩, fun p _ => ?_⟩
  · have := congrFun h0 i₀
    simp only [Pi.zero_apply] at this
    split_ifs at this <;> norm_num at this
  · simp only [Set.mem_ofPred_eq, sum_mul_cornerPoint]
    cases p with
    | none => by_cases h : none ∈ t <;> simp [h]
    | some j =>
      by_cases h : some j ∈ t <;> by_cases h' : none ∈ t <;> simp [h, h'] <;> norm_num

theorem card_image_cornerPoint [DecidableEq ι] :
    (univ.image (cornerPoint (ι := ι))).card = Fintype.card ι + 1 := by
  classical
  rw [card_image_of_injective _ cornerPoint_injective, card_univ, Fintype.card_option]

/-- **The VC-dimension of closed half-spaces.** For finite nonempty `ι`, the closed half-spaces of
`ℝ^ι` have VC-dimension `|ι| + 1`. -/
theorem vcDim_closedHalfSpaces [Nonempty ι] :
    vcDim (closedHalfSpaces ι) = (Fintype.card ι + 1 : ℕ) := by
  classical
  refine le_antisymm ?_ ?_
  · have := vcDim_le_finrank_add_one (E := ι → ℝ) (C := closedHalfSpaces ι)
      fun _ hc => convex_and_compl_of_mem_closedHalfSpaces hc
    rwa [Module.finrank_fintype_fun_eq_card] at this
  · have := card_le_vcDim (shatters_closedHalfSpaces_cornerPoint (ι := ι))
    rwa [card_image_cornerPoint] at this

/-- **The VC-dimension of open half-spaces.** For finite nonempty `ι`, the open half-spaces of
`ℝ^ι` have VC-dimension `|ι| + 1`. -/
theorem vcDim_openHalfSpaces [Nonempty ι] :
    vcDim (openHalfSpaces ι) = (Fintype.card ι + 1 : ℕ) := by
  classical
  refine le_antisymm ?_ ?_
  · have := vcDim_le_finrank_add_one (E := ι → ℝ) (C := openHalfSpaces ι)
      fun _ hc => convex_and_compl_of_mem_openHalfSpaces hc
    rwa [Module.finrank_fintype_fun_eq_card] at this
  · have := card_le_vcDim (shatters_openHalfSpaces_cornerPoint (ι := ι))
    rwa [card_image_cornerPoint] at this

/-! ### Remark 2: closed and open half-spaces agree on finite sets -/

/-- On a finite set, every closed half-space agrees with an open half-space. -/
theorem exists_openHalfSpace_agree (s : Finset (ι → ℝ)) {u : Set (ι → ℝ)}
    (hu : u ∈ closedHalfSpaces ι) : ∃ v ∈ openHalfSpaces ι, ∀ y ∈ s, y ∈ u ↔ y ∈ v := by
  classical
  obtain ⟨w, hw, c, rfl⟩ := hu
  obtain ⟨ε, hε, hεr⟩ := exists_pos_lt_of_finset (s.image fun y => ∑ i, w i * y i - c)
  refine ⟨_, ⟨w, hw, c + ε, rfl⟩, fun y hy => ?_⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h; linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have := hεr _ (mem_image_of_mem _ hy) (by linarith)
    linarith

/-- On a finite set, every open half-space agrees with a closed half-space. -/
theorem exists_closedHalfSpace_agree (s : Finset (ι → ℝ)) {u : Set (ι → ℝ)}
    (hu : u ∈ openHalfSpaces ι) : ∃ v ∈ closedHalfSpaces ι, ∀ y ∈ s, y ∈ u ↔ y ∈ v := by
  classical
  obtain ⟨w, hw, c, rfl⟩ := hu
  obtain ⟨ε, hε, hεr⟩ := exists_pos_lt_of_finset (s.image fun y => c - ∑ i, w i * y i)
  refine ⟨_, ⟨w, hw, c - ε, rfl⟩, fun y hy => ?_⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have := hεr _ (mem_image_of_mem _ hy) (by linarith)
    linarith
  · intro h; linarith

/-- **Csikós, Mustafa and Kupavskii (2019), Remark 2, p. 3** (unions): a finite set is shattered
by the k-fold unions of closed half-spaces iff it is shattered by those of open half-spaces. -/
theorem shatters_kUnion_closedHalfSpaces_iff {s : Finset (ι → ℝ)} {k : ℕ} :
    Shatters (kUnion (closedHalfSpaces ι) k) s ↔ Shatters (kUnion (openHalfSpaces ι) k) s :=
  ⟨shatters_kUnion_of_agree fun _ hc => exists_openHalfSpace_agree s hc,
    shatters_kUnion_of_agree fun _ hc => exists_closedHalfSpace_agree s hc⟩

/-- Remark 2 for k-fold intersections. -/
theorem shatters_kInter_closedHalfSpaces_iff {s : Finset (ι → ℝ)} {k : ℕ} :
    Shatters (kInter (closedHalfSpaces ι) k) s ↔ Shatters (kInter (openHalfSpaces ι) k) s :=
  ⟨shatters_kInter_of_agree fun _ hc => exists_openHalfSpace_agree s hc,
    shatters_kInter_of_agree fun _ hc => exists_closedHalfSpace_agree s hc⟩

/-- Remark 2 for k-fold symmetric differences. -/
theorem shatters_kSymmDiff_closedHalfSpaces_iff {s : Finset (ι → ℝ)} {k : ℕ} :
    Shatters (kSymmDiff (closedHalfSpaces ι) k) s ↔
      Shatters (kSymmDiff (openHalfSpaces ι) k) s :=
  ⟨shatters_kSymmDiff_of_agree fun _ hc => exists_openHalfSpace_agree s hc,
    shatters_kSymmDiff_of_agree fun _ hc => exists_closedHalfSpace_agree s hc⟩

/-- **Csikós, Mustafa and Kupavskii (2019), Remark 3, p. 3** (De Morgan): a set shattered by the
k-fold unions of closed half-spaces is shattered by their k-fold intersections. -/
theorem shatters_kInter_closedHalfSpaces_of_kUnion {s : Finset (ι → ℝ)} {k : ℕ}
    (h : Shatters (kUnion (closedHalfSpaces ι) k) s) :
    Shatters (kInter (closedHalfSpaces ι) k) s := by
  have h' := (shatters_kUnion_closedHalfSpaces_iff.1 h).compl
  rwa [← kInter_compl_image, compl_image_openHalfSpaces] at h'

end CsikosMustafaKupavskii

end EmpiricalProcess
