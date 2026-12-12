/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ENat.Lattice

/-!
# Control by `q` points: the isoperimetric inequality for product measures

van der Vaart and Wellner (2023), Appendix A.4, Proposition A.4.1 (printed p. 621), Talagrand's
"control by `q` points" inequality (Talagrand 1995, *Concentration of measure and isoperimetric
inequalities in product spaces*, Publ. Math. IHÉS 81, Theorem 3.1.1).

## Setting

Let `(𝒳, 𝒜)` be a measurable space and `μ` a probability measure on it. For points
`x, y ∈ 𝒳ⁿ` say that `y` *controls* the coordinate `i` of `x` if `yᵢ = xᵢ`. Given
`y¹, …, y^q ∈ 𝒳ⁿ`, `uncontrolledCount y x` is the number of coordinates of `x` controlled by none
of the `yˡ`, and for sets `A₁, …, A_q ⊆ 𝒳ⁿ` the *control number* `f(A₁, …, A_q, x)`
(`controlNumber A x`) is the minimum of these numbers over `yˡ ∈ Aˡ`. It is valued in `ℕ∞`, with
`f = ∞` when some `Aˡ` is empty (no admissible choice); the book tacitly takes the `Aˡ` nonempty.
`controlWeight q k` is `q^k`, with `q^∞ = ∞`.

## Main results

* `outerLIntegral_controlWeight_le`: **Proposition A.4.1**, first display (p. 621): for
  `q ≥ 1` and measurable `A₁, …, A_q ⊆ 𝒳ⁿ`,
  `E* q^{f(A₁,…,A_q,X)} ≤ (∏ₗ P(X ∈ Aₗ))⁻¹`, where `X` has law `μⁿ` and `E*` is the outer
  integral (`outerLIntegral`).
* `measure_le_controlNumber_le`, `measure_le_controlNumber_le_pow`: **Proposition A.4.1**, second
  display: if `P(X ∈ A) ≥ 1/2`, then `P*(f(A, …, A, X) ≥ k) ≤ 2^q / q^k`, and `≤ (2/q)^k` for
  `k ≥ q` (`q` copies of `A`). The outer probability is Mathlib's outer measure
  `Measure.pi … {x | k ≤ f(A, …, A, x)}`.

## Method and the measurability gap in the book's proof

The book proves the first display by Talagrand's induction on `n` and then observes (p. 623) that
the argument "ignores issues of measurability and is false in general", because
`x ↦ f(A₁, …, A_q, x)` need not be measurable; it repairs the proof for compact sets in Polish
spaces, extends to Borel sets by inner regularity and sketches a reduction of a general sample
space to a Polish one through countably generated sub-`σ`-fields.

Here the induction is run instead on an explicit *measurable majorant* of `q^f`
(`controlMajorant`), defined by recursion on `n` with the last `n` coordinates as `Y` and the
first as `Z` (the book splits off the last coordinate; the order is immaterial):

* `G₀(A) = 1` if every `Aₗ` is nonempty and `∞` otherwise;
* `G_{n+1}(A)(z, y) = min(q G_n(B)(y), minₗ G_n(B₁, …, B_{l-1}, A_l(z), B_{l+1}, …)(y))`,

where `Aₗ(z) = {y : (z, y) ∈ Aₗ}` is the section and `Bₗ = {y : μ{z : (z, y) ∈ Aₗ} > 0}`. The
book's `Bₗ` is the full projection `{y : (z, y) ∈ Aₗ for some z}`, which need not be measurable;
`Bₗ` here is a measurable subset of it, still large enough that `μⁿ(Aₗ(z)) ≤ μⁿ(Bₗ)` for
`μ`-almost every `z` (Fubini). The two control inequalities of the book (p. 622) give
`q^{f(A, ·)} ≤ G_n(A)` (`controlWeight_le_controlMajorant`); `G_n(A)` is measurable, jointly in
measurable families of sets (`measurable_controlMajorant`); and Talagrand's induction applies to
`G_n` verbatim (`lintegral_controlMajorant_le`), with the elementary inequality
`E(q ∧ minₗ Uₗ⁻¹) ∏ₗ E Uₗ ≤ 1` for `[0, 1]`-valued `Uₗ` (`lintegral_min_inv_mul_prod_le`, p. 622).
So the proposition holds for an arbitrary measurable space, with no regularity of `𝒳` or of the
sets.

## Deviations from the book

* The book states the result for i.i.d. random elements `X₁, …, Xₙ` on an arbitrary probability
  space. Here `X` is the identity on the canonical product `(𝒳ⁿ, μⁿ)`; outer integrals of
  non-measurable maps depend on the underlying space, and the canonical space is the one on which
  the book's proof (and its use in Lemma 2.9.8) operates. The bounds transfer to any measurable
  `X : Ω → 𝒳ⁿ` with law `μⁿ` (i.i.d. coordinates): `G_n(A) ∘ X` is a measurable majorant of
  `q^{f(A, X)}` with `∫ G_n(A) ∘ X = ∫ G_n(A) dμⁿ`, so the same bounds hold for `E*` and `P*`
  computed on `Ω`.
* The control number is `∞`-valued for empty sets, so no nonemptiness hypothesis is needed.
-/

namespace EmpiricalProcess

open MeasureTheory Set Finset
open scoped ENNReal

universe u

variable {𝒳 : Type u} [MeasurableSpace 𝒳]

/-! ### Control numbers -/

open Classical in
/-- The number of coordinates of `x` controlled by none of the points `y l`, `l < q`. -/
noncomputable def uncontrolledCount {n q : ℕ} (y : Fin q → Fin n → 𝒳) (x : Fin n → 𝒳) : ℕ :=
  (Finset.univ.filter fun i => ∀ l, y l i ≠ x i).card

/-- The control number `f(A₁, …, A_q, x)` (Appendix A.4, p. 621): the minimal number of
coordinates of `x` left uncontrolled by points `yˡ ∈ Aˡ`; `∞` if some `Aˡ` is empty. -/
noncomputable def controlNumber {n q : ℕ} (A : Fin q → Set (Fin n → 𝒳)) (x : Fin n → 𝒳) : ℕ∞ :=
  ⨅ y : {y : Fin q → Fin n → 𝒳 // ∀ l, y l ∈ A l}, (uncontrolledCount y.1 x : ℕ∞)

/-- `q^k` for `k ∈ ℕ∞`, with `q^∞ = ∞`. -/
noncomputable def controlWeight (q : ℕ) (k : ℕ∞) : ℝ≥0∞ :=
  if k = ⊤ then ⊤ else (q : ℝ≥0∞) ^ k.toNat

theorem controlWeight_mono {q : ℕ} (hq : 1 ≤ q) {k k' : ℕ∞} (h : k ≤ k') :
    controlWeight q k ≤ controlWeight q k' := by
  unfold controlWeight
  by_cases hk' : k' = ⊤
  · simp [hk']
  have hk : k ≠ ⊤ := ne_top_of_le_ne_top hk' h
  simp only [hk, hk', ↓reduceIte]
  exact pow_le_pow_right₀ (by exact_mod_cast hq) (ENat.toNat_le_toNat h hk')

theorem controlWeight_add_one {q : ℕ} (hq : 1 ≤ q) (k : ℕ∞) :
    controlWeight q (k + 1) = q * controlWeight q k := by
  unfold controlWeight
  by_cases hk : k = ⊤
  · have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    simp [hk, ENNReal.mul_top hq0]
  have hk1 : k + 1 ≠ ⊤ := by simpa using hk
  simp only [hk, hk1, ↓reduceIte]
  lift k to ℕ using hk
  rw [show (k : ℕ∞) + 1 = ((k + 1 : ℕ) : ℕ∞) by push_cast; rfl, ENat.toNat_natCast,
    ENat.toNat_natCast, pow_succ, mul_comm]

theorem controlWeight_coe (q k : ℕ) : controlWeight q k = (q : ℝ≥0∞) ^ k := by
  simp [controlWeight]

omit [MeasurableSpace 𝒳] in
/-- A finite control number is attained. -/
theorem exists_uncontrolledCount_eq {n q : ℕ} {A : Fin q → Set (Fin n → 𝒳)} {x : Fin n → 𝒳}
    (h : controlNumber A x ≠ ⊤) :
    ∃ y : Fin q → Fin n → 𝒳, (∀ l, y l ∈ A l) ∧
      (uncontrolledCount y x : ℕ∞) = controlNumber A x := by
  have hne : Nonempty {y : Fin q → Fin n → 𝒳 // ∀ l, y l ∈ A l} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact h (by simp [controlNumber])
  obtain ⟨y, hy⟩ := ciInf_mem fun y : {y : Fin q → Fin n → 𝒳 // ∀ l, y l ∈ A l} =>
    (uncontrolledCount y.1 x : ℕ∞)
  exact ⟨y.1, y.2, hy⟩

omit [MeasurableSpace 𝒳] in
theorem controlNumber_le {n q : ℕ} {A : Fin q → Set (Fin n → 𝒳)} {y : Fin q → Fin n → 𝒳}
    (hy : ∀ l, y l ∈ A l) (x : Fin n → 𝒳) :
    controlNumber A x ≤ uncontrolledCount y x :=
  iInf_le (fun y : {y : Fin q → Fin n → 𝒳 // ∀ l, y l ∈ A l} =>
    (uncontrolledCount y.1 x : ℕ∞)) ⟨y, hy⟩

omit [MeasurableSpace 𝒳] in
open Classical in
/-- Counting after splitting off the first coordinate. -/
theorem uncontrolledCount_cons {n q : ℕ} (w : Fin q → 𝒳) (y : Fin q → Fin n → 𝒳) (z : 𝒳)
    (x : Fin n → 𝒳) :
    uncontrolledCount (fun l => (Fin.cons (w l) (y l) : Fin (n + 1) → 𝒳))
        (Fin.cons z x : Fin (n + 1) → 𝒳) =
      (if ∀ l, w l ≠ z then 1 else 0) + uncontrolledCount y x := by
  classical
  unfold uncontrolledCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-! ### The measurable majorant -/

/-- The measurable part `Bₗ = {y : μ{z : (z, y) ∈ Aₗ} > 0}` of the projection of `Aₗ` on the
last `n` coordinates. -/
def controlProjSet (μ : Measure 𝒳) {n q : ℕ} (A : Fin q → Set (Fin (n + 1) → 𝒳)) (l : Fin q) :
    Set (Fin n → 𝒳) :=
  {y | 0 < μ {z | (Fin.cons z y : Fin (n + 1) → 𝒳) ∈ A l}}

/-- The section `Aₗ(z) = {y : (z, y) ∈ Aₗ}`. -/
def controlSlice {n q : ℕ} (A : Fin q → Set (Fin (n + 1) → 𝒳)) (l : Fin q) (z : 𝒳) :
    Set (Fin n → 𝒳) :=
  {y | (Fin.cons z y : Fin (n + 1) → 𝒳) ∈ A l}

open Classical in
/-- The measurable majorant `G_n(A)` of `q^{f(A, ·)}` (see the module docstring). -/
noncomputable def controlMajorant (μ : Measure 𝒳) (q : ℕ) :
    (n : ℕ) → (Fin q → Set (Fin n → 𝒳)) → (Fin n → 𝒳) → ℝ≥0∞
  | 0, A, _ => if ∀ l, (A l).Nonempty then 1 else ⊤
  | n + 1, A, x => min ((q : ℝ≥0∞) * controlMajorant μ q n (controlProjSet μ A) (Fin.tail x))
      (⨅ l, controlMajorant μ q n
        (Function.update (controlProjSet μ A) l (controlSlice A l (x 0))) (Fin.tail x))

variable {μ : Measure 𝒳}

theorem controlMajorant_cons (q n : ℕ) (A : Fin q → Set (Fin (n + 1) → 𝒳)) (z : 𝒳)
    (y : Fin n → 𝒳) :
    controlMajorant μ q (n + 1) A (Fin.cons z y) =
      min ((q : ℝ≥0∞) * controlMajorant μ q n (controlProjSet μ A) y)
        (⨅ l, controlMajorant μ q n
          (Function.update (controlProjSet μ A) l (controlSlice A l z)) y) := by
  simp only [controlMajorant, Fin.tail_cons, Fin.cons_zero]

theorem measurable_finCons {n : ℕ} :
    Measurable fun p : 𝒳 × (Fin n → 𝒳) => (Fin.cons p.1 p.2 : Fin (n + 1) → 𝒳) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_finTail {n : ℕ} :
    Measurable fun x : Fin (n + 1) → 𝒳 => Fin.tail x :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- The projection sets of a measurable family of sets form a measurable family. -/
theorem measurableSet_controlProjSet [SFinite μ] {n q : ℕ} {W : Type u} [MeasurableSpace W]
    {A : W → Fin q → Set (Fin (n + 1) → 𝒳)}
    (hA : ∀ l, MeasurableSet {p : W × (Fin (n + 1) → 𝒳) | p.2 ∈ A p.1 l}) (l : Fin q) :
    MeasurableSet {p : W × (Fin n → 𝒳) | p.2 ∈ controlProjSet μ (A p.1) l} := by
  have hS : MeasurableSet {r : (W × (Fin n → 𝒳)) × 𝒳 |
      (r.1.1, (Fin.cons r.2 r.1.2 : Fin (n + 1) → 𝒳)) ∈
        {p : W × (Fin (n + 1) → 𝒳) | p.2 ∈ A p.1 l}} :=
    (measurable_fst.fst.prodMk
      (measurable_finCons.comp (measurable_snd.prodMk measurable_fst.snd))) (hA l)
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left hS)

/-- **Measurability of the majorant**, jointly in a measurable family of sets. -/
theorem measurable_controlMajorant [SFinite μ] (q : ℕ) :
    ∀ (n : ℕ) {W : Type u} [MeasurableSpace W] (A : W → Fin q → Set (Fin n → 𝒳)),
      (∀ l, MeasurableSet {p : W × (Fin n → 𝒳) | p.2 ∈ A p.1 l}) →
      Measurable fun p : W × (Fin n → 𝒳) => controlMajorant μ q n (A p.1) p.2 := by
  intro n
  induction n with
  | zero =>
    intro W _ A hA
    classical
    have hset : MeasurableSet {p : W × (Fin 0 → 𝒳) | ∀ l, (A p.1 l).Nonempty} := by
      have : {p : W × (Fin 0 → 𝒳) | ∀ l, (A p.1 l).Nonempty} =
          ⋂ l, (fun p : W × (Fin 0 → 𝒳) => (p.1, (default : Fin 0 → 𝒳))) ⁻¹'
            {p : W × (Fin 0 → 𝒳) | p.2 ∈ A p.1 l} := by
        ext p
        simp only [mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
        refine forall_congr' fun l => ⟨fun ⟨y, hy⟩ => ?_, fun h => ⟨_, h⟩⟩
        rwa [Subsingleton.elim y default] at hy
      rw [this]
      exact MeasurableSet.iInter fun l => (measurable_fst.prodMk measurable_const) (hA l)
    simp only [controlMajorant]
    exact Measurable.ite hset measurable_const measurable_const
  | succ n ih =>
    intro W _ A hA
    have hB := measurableSet_controlProjSet (μ := μ) hA
    have h1 : Measurable fun p : W × (Fin (n + 1) → 𝒳) =>
        controlMajorant μ q n (controlProjSet μ (A p.1)) (Fin.tail p.2) :=
      (ih (fun w => controlProjSet μ (A w)) hB).comp
        (measurable_fst.prodMk (measurable_finTail.comp measurable_snd))
    have h2 : ∀ l, Measurable fun p : W × (Fin (n + 1) → 𝒳) =>
        controlMajorant μ q n (Function.update (controlProjSet μ (A p.1)) l
          (controlSlice (A p.1) l (p.2 0))) (Fin.tail p.2) := by
      intro l
      have hU : ∀ j, MeasurableSet {r : (W × 𝒳) × (Fin n → 𝒳) |
          r.2 ∈ Function.update (controlProjSet μ (A r.1.1)) l (controlSlice (A r.1.1) l r.1.2)
            j} := by
        intro j
        by_cases hj : j = l
        · subst hj
          simp only [Function.update_self]
          exact (measurable_fst.fst.prodMk
            (measurable_finCons.comp (measurable_fst.snd.prodMk measurable_snd))) (hA j)
        · simp only [Function.update_of_ne hj]
          exact (measurable_fst.fst.prodMk measurable_snd) (hB j)
      exact (ih (fun w : W × 𝒳 => Function.update (controlProjSet μ (A w.1)) l
          (controlSlice (A w.1) l w.2)) hU).comp
        ((measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)).prodMk
          (measurable_finTail.comp measurable_snd))
    simp only [controlMajorant]
    exact (h1.const_mul _).min (Measurable.iInf h2)

theorem measurable_controlMajorant_of_measurableSet [SFinite μ] {q n : ℕ}
    {A : Fin q → Set (Fin n → 𝒳)} (hA : ∀ l, MeasurableSet (A l)) :
    Measurable (controlMajorant μ q n A) := by
  have := measurable_controlMajorant (μ := μ) q n (W := PUnit.{u + 1}) (fun _ => A)
    (fun l => measurable_snd (hA l))
  exact this.comp ((measurable_const (a := (PUnit.unit : PUnit.{u + 1}))).prodMk measurable_id)

/-! ### The control inequalities -/

/-- `q^{f(A, x)} ≤ G_n(A)(x)` (the two control inequalities of p. 622, by induction). -/
theorem controlWeight_le_controlMajorant {q : ℕ} (hq : 1 ≤ q) :
    ∀ (n : ℕ) (A : Fin q → Set (Fin n → 𝒳)) (x : Fin n → 𝒳),
      controlWeight q (controlNumber A x) ≤ controlMajorant μ q n A x := by
  intro n
  induction n with
  | zero =>
    intro A x
    classical
    simp only [controlMajorant]
    split_ifs with h
    · choose y hy using h
      have h0 : controlNumber A x ≤ (0 : ℕ) := by
        refine (controlNumber_le hy x).trans ?_
        simp [uncontrolledCount]
      exact (controlWeight_mono hq h0).trans (by rw [controlWeight_coe, pow_zero])
    · exact le_top
  | succ n ih =>
    intro A x
    classical
    rw [← Fin.cons_self_tail x, controlMajorant_cons]
    set z := x 0
    set y := Fin.tail x
    -- a general bound from a choice of points `(w l, y' l) ∈ A l`
    have hgen : ∀ (w : Fin q → 𝒳) (y' : Fin q → Fin n → 𝒳),
        (∀ l, (Fin.cons (w l) (y' l) : Fin (n + 1) → 𝒳) ∈ A l) →
        controlNumber A (Fin.cons z y) ≤
          (((if ∀ l, w l ≠ z then 1 else 0) + uncontrolledCount y' y : ℕ) : ℕ∞) := by
      intro w y' hwy
      rw [← uncontrolledCount_cons]
      exact controlNumber_le hwy _
    refine le_min ?_ (le_iInf fun l => ?_)
    · -- `f(A, (z, y)) ≤ 1 + f(B, y)`
      have hf : controlNumber A (Fin.cons z y) ≤ controlNumber (controlProjSet μ A) y + 1 := by
        by_cases htop : controlNumber (controlProjSet μ A) y = ⊤
        · simp [htop]
        obtain ⟨y', hy', hcount⟩ := exists_uncontrolledCount_eq htop
        have hw : ∀ l, ∃ w, (Fin.cons w (y' l) : Fin (n + 1) → 𝒳) ∈ A l := by
          intro l
          have hpos := hy' l
          simp only [controlProjSet, mem_ofPred_eq] at hpos
          obtain ⟨w, hw⟩ := nonempty_of_measure_ne_zero hpos.ne'
          exact ⟨w, hw⟩
        choose w hw using hw
        refine (hgen w y' hw).trans ?_
        rw [← hcount]
        split_ifs <;> push_cast <;> [rw [add_comm]; simp]
      calc controlWeight q (controlNumber A (Fin.cons z y))
          ≤ controlWeight q (controlNumber (controlProjSet μ A) y + 1) := controlWeight_mono hq hf
        _ = q * controlWeight q (controlNumber (controlProjSet μ A) y) :=
          controlWeight_add_one hq _
        _ ≤ q * controlMajorant μ q n (controlProjSet μ A) y := by gcongr; exact ih _ _
    · -- `f(A, (z, y)) ≤ f(B₁, …, Aₗ(z), …, B_q, y)`
      have hf : controlNumber A (Fin.cons z y) ≤
          controlNumber (Function.update (controlProjSet μ A) l (controlSlice A l z)) y := by
        by_cases htop : controlNumber
            (Function.update (controlProjSet μ A) l (controlSlice A l z)) y = ⊤
        · simp [htop]
        obtain ⟨y', hy', hcount⟩ := exists_uncontrolledCount_eq htop
        have hw : ∀ j, ∃ w, (Fin.cons w (y' j) : Fin (n + 1) → 𝒳) ∈ A j ∧ (j = l → w = z) := by
          intro j
          by_cases hj : j = l
          · subst hj
            have := hy' j
            rw [Function.update_self] at this
            exact ⟨z, this, fun _ => rfl⟩
          · have hpos := hy' j
            rw [Function.update_of_ne hj] at hpos
            simp only [controlProjSet, mem_ofPred_eq] at hpos
            obtain ⟨w, hw⟩ := nonempty_of_measure_ne_zero hpos.ne'
            exact ⟨w, hw, fun h => absurd h hj⟩
        choose w hw hwl using hw
        refine (hgen w y' hw).trans ?_
        have hn : ¬ ∀ j, w j ≠ z := fun h => h l (hwl l rfl)
        rw [← hcount]
        simp only [hn, ↓reduceIte, zero_add, le_refl]
      exact (controlWeight_mono hq hf).trans (ih _ _)

/-! ### Talagrand's elementary inequality -/

/-- `x + q x⁻¹ ≤ 1 + q` for `1 ≤ x ≤ q`. -/
theorem add_mul_inv_le_one_add {q : ℕ} {x : ℝ≥0∞} (h1 : 1 ≤ x) (hq : x ≤ q) :
    x + q * x⁻¹ ≤ 1 + q := by
  have hxtop : x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top q) hq
  have hx0 : x ≠ 0 := (lt_of_lt_of_le one_pos h1).ne'
  lift x to NNReal using hxtop
  have hx0' : x ≠ 0 := by exact_mod_cast hx0
  rw [← ENNReal.coe_inv hx0']
  have h1' : (1 : ℝ) ≤ x := by exact_mod_cast h1
  have hq' : (x : ℝ) ≤ q := by exact_mod_cast hq
  have key : (x : ℝ) + q * (x : ℝ)⁻¹ ≤ 1 + q := by
    have hxpos : (0 : ℝ) < x := by linarith
    have : (q : ℝ) * (x : ℝ)⁻¹ ≤ 1 + q - x := by
      rw [← div_eq_mul_inv, div_le_iff₀ hxpos]
      nlinarith
    linarith
  have : ((x + q * x⁻¹ : NNReal) : ℝ) ≤ ((1 + q : NNReal) : ℝ) := by
    push_cast
    exact key
  exact_mod_cast this

/-- `a b^q ≤ 1` for `b ≥ 0` with `a + q b ≤ 1 + q` (p. 622, via `log x ≤ x − 1`). -/
theorem mul_pow_le_one_of_add_le {q : ℕ} {a b : ℝ} (hb : 0 ≤ b)
    (h : a + q * b ≤ 1 + q) : a * b ^ q ≤ 1 := by
  have ha' : a ≤ Real.exp (a - 1) := by linarith [Real.add_one_le_exp (a - 1)]
  have hb' : b ≤ Real.exp (b - 1) := by linarith [Real.add_one_le_exp (b - 1)]
  have hbq : b ^ q ≤ Real.exp (q * (b - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hb hb' q
  calc a * b ^ q ≤ Real.exp (a - 1) * Real.exp (q * (b - 1)) :=
        mul_le_mul ha' hbq (pow_nonneg hb q) (Real.exp_pos _).le
    _ = Real.exp (a - 1 + q * (b - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

/-- **Talagrand's inequality** (p. 622, first paragraph of the proof): for `[0, 1]`-valued
measurable `U₁, …, U_q`, `E(q ∧ minₗ Uₗ⁻¹) ∏ₗ E Uₗ ≤ 1`. -/
theorem lintegral_min_inv_mul_prod_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {q : ℕ} (hq : 1 ≤ q) {U : Fin q → Ω → ℝ≥0∞}
    (hU : ∀ l, Measurable (U l)) (hU1 : ∀ l ω, U l ω ≤ 1) :
    (∫⁻ ω, min (q : ℝ≥0∞) (⨅ l, (U l ω)⁻¹) ∂ρ) * ∏ l, ∫⁻ ω, U l ω ∂ρ ≤ 1 := by
  set V : Ω → ℝ≥0∞ := fun ω => min (q : ℝ≥0∞) (⨅ l, (U l ω)⁻¹) with hVdef
  have hV : Measurable V := measurable_const.min (Measurable.iInf fun l => (hU l).inv)
  have hV1 : ∀ ω, 1 ≤ V ω := fun ω =>
    le_min (by exact_mod_cast hq) (le_iInf fun l => ENNReal.one_le_inv.2 (hU1 l ω))
  have hVq : ∀ ω, V ω ≤ q := fun ω => min_le_left _ _
  have hUV : ∀ l ω, U l ω ≤ (V ω)⁻¹ := fun l ω =>
    ENNReal.le_inv_iff_le_inv.2 ((min_le_right _ _).trans (iInf_le _ l))
  have hprod : ∏ l, ∫⁻ ω, U l ω ∂ρ ≤ (∫⁻ ω, (V ω)⁻¹ ∂ρ) ^ q := by
    calc ∏ l, ∫⁻ ω, U l ω ∂ρ ≤ ∏ _l : Fin q, ∫⁻ ω, (V ω)⁻¹ ∂ρ :=
          Finset.prod_le_prod fun l _ => lintegral_mono (hUV l)
      _ = (∫⁻ ω, (V ω)⁻¹ ∂ρ) ^ q := by simp
  have hsum : ∫⁻ ω, V ω ∂ρ + q * ∫⁻ ω, (V ω)⁻¹ ∂ρ ≤ 1 + q := by
    rw [← lintegral_const_mul (q : ℝ≥0∞) (f := fun ω => (V ω)⁻¹) hV.inv,
      ← lintegral_add_left hV]
    calc ∫⁻ ω, V ω + q * (V ω)⁻¹ ∂ρ ≤ ∫⁻ _ω, (1 + q : ℝ≥0∞) ∂ρ :=
          lintegral_mono fun ω => add_mul_inv_le_one_add (hV1 ω) (hVq ω)
      _ = 1 + q := by simp
  set a := ∫⁻ ω, V ω ∂ρ
  set b := ∫⁻ ω, (V ω)⁻¹ ∂ρ
  have ha : a ≤ q := by
    calc a ≤ ∫⁻ _ω, (q : ℝ≥0∞) ∂ρ := lintegral_mono hVq
      _ = q := by simp
  have hb : b ≤ 1 := by
    calc b ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂ρ := lintegral_mono fun ω => ENNReal.inv_le_one.2 (hV1 ω)
      _ = 1 := by simp
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top q) ha
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have hreal : a.toReal * b.toReal ^ q ≤ 1 := by
    refine mul_pow_le_one_of_add_le ENNReal.toReal_nonneg ?_
    have := ENNReal.toReal_mono (by finiteness) hsum
    rwa [ENNReal.toReal_add hat (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_add
      ENNReal.one_ne_top (ENNReal.natCast_ne_top q)] at this
  calc a * ∏ l, ∫⁻ ω, U l ω ∂ρ ≤ a * b ^ q := mul_le_mul_right hprod a
    _ = ENNReal.ofReal (a.toReal * b.toReal ^ q) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hat, ENNReal.ofReal_toReal hbt]
    _ ≤ 1 := ENNReal.ofReal_le_one.2 hreal

/-- Talagrand's inequality in the normalized form used in the induction step: if
`aₗ ≤ bₗ` almost everywhere, then
`E[(q ∏ₗ bₗ⁻¹) ∧ minₗ (aₗ ∏_{j ≠ l} bⱼ)⁻¹] ≤ (∏ₗ E aₗ)⁻¹`. -/
theorem lintegral_min_inv_prod_update_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {q : ℕ} (hq : 1 ≤ q) {a : Fin q → Ω → ℝ≥0∞}
    (ha : ∀ l, Measurable (a l)) {b : Fin q → ℝ≥0∞} (hbtop : ∀ l, b l ≠ ⊤)
    (hab : ∀ l, ∀ᵐ ω ∂ρ, a l ω ≤ b l) :
    ∫⁻ ω, min ((q : ℝ≥0∞) * (∏ l, b l)⁻¹)
        (⨅ l, (∏ j, Function.update b l (a l ω) j)⁻¹) ∂ρ ≤ (∏ l, ∫⁻ ω, a l ω ∂ρ)⁻¹ := by
  classical
  by_cases hb0 : ∃ l, b l = 0
  · obtain ⟨l, hl⟩ := hb0
    have : ∫⁻ ω, a l ω ∂ρ = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ ω, a l ω ∂ρ ≤ ∫⁻ _ω, b l ∂ρ := lintegral_mono_ae (hab l)
        _ = 0 := by simp [hl]
    rw [Finset.prod_eq_zero (f := fun l => ∫⁻ ω, a l ω ∂ρ) (Finset.mem_univ l) this,
      ENNReal.inv_zero]
    exact le_top
  push Not at hb0
  set c := ∏ l, b l with hc
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hb0 l
  have hctop : c ≠ ⊤ := ENNReal.prod_ne_top fun l _ => hbtop l
  set U : Fin q → Ω → ℝ≥0∞ := fun l ω => min (a l ω / b l) 1 with hUdef
  have hU : ∀ l, Measurable (U l) := fun l => ((ha l).div_const _).min measurable_const
  have hU1 : ∀ l ω, U l ω ≤ 1 := fun l ω => min_le_right _ _
  have hall : ∀ᵐ ω ∂ρ, ∀ l, a l ω ≤ b l := ae_all_iff.2 hab
  -- on the good set, `Uₗ bₗ = aₗ`
  have hUb : ∀ᵐ ω ∂ρ, ∀ l, U l ω * b l = a l ω := by
    filter_upwards [hall] with ω hω l
    have : a l ω / b l ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hω l)
    simp only [hUdef, min_eq_left this]
    exact ENNReal.div_mul_cancel (hb0 l) (hbtop l)
  -- pointwise bound by `c⁻¹ (q ∧ minₗ Uₗ⁻¹)`
  set V : Ω → ℝ≥0∞ := fun ω => min (q : ℝ≥0∞) (⨅ l, (U l ω)⁻¹)
  have hV : Measurable V := measurable_const.min (Measurable.iInf fun l => (hU l).inv)
  have hpt : ∀ᵐ ω ∂ρ, min ((q : ℝ≥0∞) * c⁻¹)
      (⨅ l, (∏ j, Function.update b l (a l ω) j)⁻¹) ≤ c⁻¹ * V ω := by
    filter_upwards [hUb] with ω hω
    have hprodU : ∀ l, ∏ j, Function.update b l (a l ω) j = U l ω * c := by
      intro l
      rw [Finset.prod_update_of_mem (Finset.mem_univ l), hc,
        ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ l), ← mul_assoc, hω l,
        Finset.sdiff_singleton_eq_erase]
    have hmono : Monotone fun t : ℝ≥0∞ => c⁻¹ * t := fun s t h => mul_le_mul_right h _
    simp only [V]
    rw [hmono.map_min, ENNReal.mul_iInf_of_ne (ENNReal.inv_ne_zero.2 hctop)
      (ENNReal.inv_ne_top.2 hc0)]
    refine min_le_min (le_of_eq (mul_comm _ _)) (le_of_eq (iInf_congr fun l => ?_))
    rw [hprodU l, ENNReal.mul_inv (Or.inr hctop) (Or.inr hc0), mul_comm]
  have hkey := lintegral_min_inv_mul_prod_le (ρ := ρ) hq hU hU1
  have hint : ∀ l, ∫⁻ ω, a l ω ∂ρ = (∫⁻ ω, U l ω ∂ρ) * b l := by
    intro l
    rw [← lintegral_mul_const _ (hU l)]
    refine lintegral_congr_ae ?_
    filter_upwards [hUb] with ω hω
    exact (hω l).symm
  calc _ ≤ ∫⁻ ω, c⁻¹ * V ω ∂ρ := lintegral_mono_ae hpt
    _ = c⁻¹ * ∫⁻ ω, V ω ∂ρ := lintegral_const_mul _ hV
    _ ≤ c⁻¹ * (∏ l, ∫⁻ ω, U l ω ∂ρ)⁻¹ := by
        gcongr
        exact ENNReal.le_inv_iff_mul_le.2 hkey
    _ = (∏ l, ∫⁻ ω, a l ω ∂ρ)⁻¹ := by
        simp_rw [hint]
        rw [Finset.prod_mul_distrib, ← hc, ENNReal.mul_inv (Or.inr hctop) (Or.inr hc0),
          mul_comm]

/-! ### The induction on the dimension -/

/-- Fubini on `𝒳^{n+1} = 𝒳 × 𝒳ⁿ` (first coordinate split off). -/
theorem lintegral_pi_succ [SigmaFinite μ] {n : ℕ} {g : (Fin (n + 1) → 𝒳) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫⁻ z, ∫⁻ y, g (Fin.cons z y) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  have hsymm := MeasurePreserving.symm _ hmp
  have he : ∀ p : 𝒳 × (Fin n → 𝒳),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝒳) 0).symm p = Fin.cons p.1 p.2 :=
    fun p => by simp [MeasurableEquiv.piFinSuccAbove]; rfl
  rw [← hsymm.lintegral_comp hg]
  simp only [he]
  exact lintegral_prod _ (hg.comp measurable_finCons).aemeasurable

/-- `μ^{n+1}(A) = ∫ μⁿ(A(z)) dμ(z)`. -/
theorem pi_succ_apply [SigmaFinite μ] {n : ℕ} {A : Set (Fin (n + 1) → 𝒳)}
    (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin (n + 1) => μ) A =
      ∫⁻ z, Measure.pi (fun _ : Fin n => μ) {y | (Fin.cons z y : Fin (n + 1) → 𝒳) ∈ A} ∂μ := by
  rw [← lintegral_indicator_one hA, lintegral_pi_succ (measurable_one.indicator hA)]
  refine lintegral_congr fun z => ?_
  have hS : MeasurableSet {y : Fin n → 𝒳 | (Fin.cons z y : Fin (n + 1) → 𝒳) ∈ A} :=
    (measurable_finCons.comp measurable_prodMk_left) hA
  rw [← lintegral_indicator_one hS]
  refine lintegral_congr fun y => ?_
  simp [Set.indicator]

theorem measurableSet_controlProjSet' [SFinite μ] {n q : ℕ}
    {A : Fin q → Set (Fin (n + 1) → 𝒳)} (hA : ∀ l, MeasurableSet (A l)) (l : Fin q) :
    MeasurableSet (controlProjSet μ A l) := by
  have := measurableSet_controlProjSet (μ := μ) (W := PUnit.{u + 1}) (A := fun _ => A)
    (fun l => measurable_snd (hA l)) l
  exact ((measurable_const (a := (PUnit.unit : PUnit.{u + 1}))).prodMk measurable_id) this

/-- For `μ`-almost every `z`, `μⁿ(Aₗ(z)) ≤ μⁿ(Bₗ)`. -/
theorem ae_measure_controlSlice_le [IsProbabilityMeasure μ] {n q : ℕ}
    {A : Fin q → Set (Fin (n + 1) → 𝒳)} (hA : ∀ l, MeasurableSet (A l)) (l : Fin q) :
    ∀ᵐ z ∂μ, Measure.pi (fun _ : Fin n => μ) (controlSlice A l z) ≤
      Measure.pi (fun _ : Fin n => μ) (controlProjSet μ A l) := by
  set ν := Measure.pi fun _ : Fin n => μ
  have hB : MeasurableSet (controlProjSet μ A l) := measurableSet_controlProjSet' hA l
  set S : Set (𝒳 × (Fin n → 𝒳)) :=
    {p | (Fin.cons p.1 p.2 : Fin (n + 1) → 𝒳) ∈ A l ∧ p.2 ∉ controlProjSet μ A l}
  have hS : MeasurableSet S :=
    (measurable_finCons (hA l)).inter (measurable_snd hB.compl)
  have hzero : (μ.prod ν) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    refine le_antisymm ?_ bot_le
    calc ∫⁻ y, μ ((fun z => (z, y)) ⁻¹' S) ∂ν ≤ ∫⁻ _y, 0 ∂ν := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ controlProjSet μ A l
          · have : (fun z => (z, y)) ⁻¹' S = ∅ := by
              ext z; simp [S, hy]
            simp [this]
          · have hy' : μ {z | (Fin.cons z y : Fin (n + 1) → 𝒳) ∈ A l} = 0 := by
              simpa [controlProjSet] using hy
            refine le_of_eq ((measure_mono_null (fun z hz => ?_) hy'))
            exact hz.1
      _ = 0 := by simp
  rw [Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)] at hzero
  filter_upwards [hzero] with z hz
  calc ν (controlSlice A l z) ≤ ν (controlSlice A l z ∩ controlProjSet μ A l) +
        ν (controlSlice A l z \ controlProjSet μ A l) := measure_le_inter_add_sdiff _ _ _
    _ ≤ ν (controlProjSet μ A l) + 0 := by
        gcongr
        · exact inter_subset_right
        · exact le_of_eq hz
    _ = _ := add_zero _

theorem measurableSet_controlSlice {n q : ℕ} {A : Fin q → Set (Fin (n + 1) → 𝒳)}
    (hA : ∀ l, MeasurableSet (A l)) (l : Fin q) (z : 𝒳) :
    MeasurableSet (controlSlice A l z) :=
  (measurable_finCons.comp measurable_prodMk_left) (hA l)

/-- **Talagrand's induction** (p. 622): `∫ G_n(A) dμⁿ ≤ (∏ₗ μⁿ(Aₗ))⁻¹`. -/
theorem lintegral_controlMajorant_le [IsProbabilityMeasure μ] {q : ℕ} (hq : 1 ≤ q) :
    ∀ (n : ℕ) (A : Fin q → Set (Fin n → 𝒳)), (∀ l, MeasurableSet (A l)) →
      ∫⁻ x, controlMajorant μ q n A x ∂(Measure.pi fun _ : Fin n => μ) ≤
        (∏ l, Measure.pi (fun _ : Fin n => μ) (A l))⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro A _
    classical
    simp only [controlMajorant]
    split_ifs with h
    · have hA : ∀ l, A l = univ := fun l => (h l).eq_univ
      simp [hA]
    · push Not at h
      obtain ⟨l, hl⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl]), ENNReal.inv_zero]
      exact le_top
  | succ n ih =>
    intro A hA
    classical
    set ν := Measure.pi fun _ : Fin n => μ
    have hB := measurableSet_controlProjSet' (μ := μ) hA
    have hupd : ∀ l z j, MeasurableSet
        (Function.update (controlProjSet μ A) l (controlSlice A l z) j) := by
      intro l z j
      by_cases hj : j = l
      · subst hj; rw [Function.update_self]; exact measurableSet_controlSlice hA j z
      · rw [Function.update_of_ne hj]; exact hB j
    rw [lintegral_pi_succ (measurable_controlMajorant_of_measurableSet hA)]
    simp_rw [controlMajorant_cons]
    set b : Fin q → ℝ≥0∞ := fun l => ν (controlProjSet μ A l)
    set a : Fin q → 𝒳 → ℝ≥0∞ := fun l z => ν (controlSlice A l z)
    have ha : ∀ l, Measurable (a l) := fun l => by
      have hS : MeasurableSet {p : 𝒳 × (Fin n → 𝒳) | (Fin.cons p.1 p.2 : Fin (n + 1) → 𝒳) ∈ A l} :=
        measurable_finCons (hA l)
      exact measurable_measure_prodMk_left hS
    have hinner : ∀ z, ∫⁻ y, min ((q : ℝ≥0∞) * controlMajorant μ q n (controlProjSet μ A) y)
        (⨅ l, controlMajorant μ q n
          (Function.update (controlProjSet μ A) l (controlSlice A l z)) y) ∂ν ≤
        min ((q : ℝ≥0∞) * (∏ l, b l)⁻¹) (⨅ l, (∏ j, Function.update b l (a l z) j)⁻¹) := by
      intro z
      refine le_min ?_ (le_iInf fun l => ?_)
      · calc _ ≤ ∫⁻ y, (q : ℝ≥0∞) * controlMajorant μ q n (controlProjSet μ A) y ∂ν :=
              lintegral_mono fun y => min_le_left _ _
          _ = q * ∫⁻ y, controlMajorant μ q n (controlProjSet μ A) y ∂ν :=
              lintegral_const_mul _ (measurable_controlMajorant_of_measurableSet hB)
          _ ≤ _ := by gcongr; exact ih _ hB
      · calc _ ≤ ∫⁻ y, controlMajorant μ q n
                (Function.update (controlProjSet μ A) l (controlSlice A l z)) y ∂ν :=
              lintegral_mono fun y => (min_le_right _ _).trans (iInf_le _ l)
          _ ≤ _ := ih _ (hupd l z)
          _ = _ := by
              congr 1
              refine Finset.prod_congr rfl fun j _ => ?_
              by_cases hj : j = l
              · subst hj; simp [a]
              · simp [Function.update_of_ne hj, b]
    calc _ ≤ ∫⁻ z, min ((q : ℝ≥0∞) * (∏ l, b l)⁻¹)
            (⨅ l, (∏ j, Function.update b l (a l z) j)⁻¹) ∂μ := lintegral_mono hinner
      _ ≤ (∏ l, ∫⁻ z, a l z ∂μ)⁻¹ :=
          lintegral_min_inv_prod_update_le hq ha (fun l => measure_ne_top _ _)
            (fun l => ae_measure_controlSlice_le hA l)
      _ = _ := by
          congr 1
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [pi_succ_apply (hA l)]
          rfl

/-! ### Proposition A.4.1 -/

/-- **Proposition A.4.1**, first display (van der Vaart and Wellner 2023, p. 621; Talagrand
1995, Theorem 3.1.1): for `q ≥ 1`, measurable `A₁, …, A_q ⊆ 𝒳ⁿ` and `X` with law `μⁿ`,
`E* q^{f(A₁, …, A_q, X)} ≤ (∏ₗ P(X ∈ Aₗ))⁻¹`. Valid on an arbitrary measurable space (the book
proves it for Polish spaces and sketches the extension; see the module docstring). -/
theorem outerLIntegral_controlWeight_le [IsProbabilityMeasure μ] {q : ℕ} (hq : 1 ≤ q) {n : ℕ}
    (A : Fin q → Set (Fin n → 𝒳)) (hA : ∀ l, MeasurableSet (A l)) :
    outerLIntegral (Measure.pi fun _ : Fin n => μ)
        (fun x => controlWeight q (controlNumber A x)) ≤
      (∏ l, Measure.pi (fun _ : Fin n => μ) (A l))⁻¹ :=
  (outerLIntegral_le_lintegral (measurable_controlMajorant_of_measurableSet (μ := μ) hA)
    (controlWeight_le_controlMajorant hq n A)).trans (lintegral_controlMajorant_le hq n A hA)

/-- **Proposition A.4.1**, second display, first inequality (p. 621): if `P(X ∈ A) ≥ 1/2`, then
`P*(f(A, …, A, X) ≥ k) ≤ 2^q / q^k` (`q` copies of `A`, `q ≥ 1`, every `k ∈ ℕ`). -/
theorem measure_le_controlNumber_le [IsProbabilityMeasure μ] {q : ℕ} (hq : 1 ≤ q) {n : ℕ}
    {A : Set (Fin n → 𝒳)} (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ Measure.pi (fun _ : Fin n => μ) A) (k : ℕ) :
    Measure.pi (fun _ : Fin n => μ) {x | (k : ℕ∞) ≤ controlNumber (fun _ : Fin q => A) x} ≤
      2 ^ q / (q : ℝ≥0∞) ^ k := by
  set ν := Measure.pi fun _ : Fin n => μ
  set G := controlMajorant μ q n (fun _ : Fin q => A)
  have hG : Measurable G := measurable_controlMajorant_of_measurableSet (μ := μ) fun _ => hA
  have hq0 : ((q : ℝ≥0∞) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0))
  have hqt : ((q : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)
  have hsub : {x | (k : ℕ∞) ≤ controlNumber (fun _ : Fin q => A) x} ⊆
      {x | (q : ℝ≥0∞) ^ k ≤ G x} := by
    intro x hx
    have := (controlWeight_mono hq hx).trans (controlWeight_le_controlMajorant (μ := μ) hq n _ x)
    rwa [controlWeight_coe] at this
  have hint : ∫⁻ x, G x ∂ν ≤ 2 ^ q := by
    refine (lintegral_controlMajorant_le hq n _ fun _ => hA).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (2 : ℝ≥0∞)⁻¹ ^ q ≤ ν A ^ q := by
      gcongr
      simpa [one_div] using hA2
    calc (ν A ^ q)⁻¹ ≤ ((2 : ℝ≥0∞)⁻¹ ^ q)⁻¹ := ENNReal.inv_le_inv.2 h2
      _ = 2 ^ q := by rw [ENNReal.inv_pow, inv_inv]
  calc ν {x | (k : ℕ∞) ≤ controlNumber (fun _ : Fin q => A) x}
      ≤ ν {x | (q : ℝ≥0∞) ^ k ≤ G x} := measure_mono hsub
    _ ≤ (∫⁻ x, G x ∂ν) / (q : ℝ≥0∞) ^ k := meas_ge_le_lintegral_div hG.aemeasurable hq0 hqt
    _ ≤ 2 ^ q / (q : ℝ≥0∞) ^ k := by gcongr

/-- **Proposition A.4.1**, second display, second inequality (p. 621): if `P(X ∈ A) ≥ 1/2` and
`k ≥ q ≥ 1`, then `P*(f(A, …, A, X) ≥ k) ≤ (2/q)^k`. -/
theorem measure_le_controlNumber_le_pow [IsProbabilityMeasure μ] {q : ℕ} (hq : 1 ≤ q) {n : ℕ}
    {A : Set (Fin n → 𝒳)} (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ Measure.pi (fun _ : Fin n => μ) A) {k : ℕ} (hk : q ≤ k) :
    Measure.pi (fun _ : Fin n => μ) {x | (k : ℕ∞) ≤ controlNumber (fun _ : Fin q => A) x} ≤
      (2 / (q : ℝ≥0∞)) ^ k := by
  refine (measure_le_controlNumber_le hq hA hA2 k).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  gcongr
  exact one_le_two

/-- Non-vacuity: under fair coin flips on `Bool⁵`, the set `A = {x₀ = true}` has
`P(A) = 1/2 < 1`, and the second display of Proposition A.4.1 gives
`P(f(A, A, A, X) ≥ 3) ≤ (2/3)³`. -/
example :
    Measure.pi (fun _ : Fin 5 => (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false))
        {x | (3 : ℕ∞) ≤ controlNumber (fun _ : Fin 3 => {x : Fin 5 → Bool | x 0 = true}) x} ≤
      (2 / 3 : ℝ≥0∞) ^ 3 := by
  set ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν, ENNReal.inv_two_add_inv_two]⟩
  have hA : MeasurableSet {x : Fin 5 → Bool | x 0 = true} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hPA : Measure.pi (fun _ : Fin 5 => ν) {x | x 0 = true} = 1 / 2 := by
    rw [show {x : Fin 5 → Bool | x 0 = true} =
        Function.eval (0 : Fin 5) ⁻¹' ({true} : Set Bool) from rfl,
      (measurePreserving_eval (fun _ : Fin 5 => ν) 0).measure_preimage
        (measurableSet_singleton _).nullMeasurableSet]
    simp [hν]
  have := measure_le_controlNumber_le_pow (μ := ν) (q := 3) (by norm_num) hA hPA.ge
    (k := 3) le_rfl
  simpa only [Nat.cast_ofNat] using this

end EmpiricalProcess
