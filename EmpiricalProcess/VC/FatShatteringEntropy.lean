/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.FatShattering
import EmpiricalProcess.Entropy.Packing
import EmpiricalProcess.Maximal.SubGaussianBernsteinExtra
import Mathlib.Basic.Real.ENatENNReal

/-!
# Fat shattering and entropy (Theorems 2.6.25, 2.6.27, 2.6.28)

van der Vaart and Wellner (2023), §2.6.7, pp. 216–217. For a class `F` of functions
`f : X → [0, 1]` the book states three entropy bounds in terms of the fat-shattering dimension
`V(ε, F)`, all cited from the literature without proof:

* Theorem 2.6.25 (Mendelson and Vershynin (2003)): `N(ε, F, L₂(Q)) ≤ (2/ε)^{D V(cε, F)}`;
* Theorem 2.6.27 (Rudelson and Vershynin (2006)): if `V(dε, F) ≤ V(ε, F)/2` for some `d > 1` and
  all `ε > 0`, then `log N(ε, F, L₂(Q)) ≤ D V(cε, F)`;
* Theorem 2.6.28 (Rudelson and Vershynin (2006)):
  `c ∫₀¹ √V(ε, F) dε ≤ ∫₀¹ sup_Q √(log N(ε, F, L₂(Q))) dε ≤ C ∫₀¹ √V(ε, F) dε`.

They enter here as explicit hypotheses, and their consequences in the book are derived from them.

## Main declarations

* `FatShatteringPackingBound`, `FatShatteringPackingBoundOfHalving`,
  `FatShatteringUniformEntropyIntegral`: Theorems 2.6.25, 2.6.27 and 2.6.28 as hypotheses.
* `lpPackingNumber_monotoneUnitClass_le`: Example 2.6.26 combined with Theorem 2.6.25, the bound
  `log D(ε, F, L₂(Q)) ≤ D (1 + 1/(cε)) log(2/ε)` of order `(1/ε) log(1/ε)` for the monotone
  functions into `[0, 1]` (p. 217).
* `fatDim_eq_zero_of_halving`, `subsingleton_of_vcDimSubgraph_ne_top_of_halving`: the remark
  after Theorem 2.6.27 (p. 217) that the condition `V(dε, F) ≤ V(ε, F)/2` "cannot be satisfied by
  a nontrivial VC-class": a VC-subgraph class satisfying it has at most one element. Proved
  directly, without the theorem.
* `uniformEntropyIntegral_lt_top_iff`: Theorem 2.6.28 makes the uniform entropy integral finite
  exactly when `∫₀¹ √V(ε, F) dε` is finite ("the fat-shattering dimension characterizes the uniform
  Donsker property", p. 217).

## Implementation notes

* The library works with packing numbers `D(ε, F, L₂(Q))` (strict separation). Since
  `N(ε) ≤ D(ε) ≤ N(ε/2)`, each covering bound of the book is equivalent to the packing bound here
  up to the values of the constants (for Theorem 2.6.25, `(4/ε)^K ≤ (2/ε)^{2K}` for `ε < 1`), so
  the hypotheses, stated with existential constants, are true by the cited theorems.
* The functions are required to be measurable (the `L₂(Q)`-distances are then genuine); the
  probability spaces carrying `X` live in `Type`. Fat-shattering dimensions are in `ℕ∞`; a bound
  `V(cε, F) ≤ V` with `V ∈ ℕ` is assumed where the book's right side would be infinite otherwise.
* Non-vacuity: the hypotheses are statements about all classes, so no instance can be exhibited
  short of proving the cited theorems; `lpPackingNumber_monotoneUnitClass_le` shows the class
  conditions met by a class that is not VC.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### The remark after Theorem 2.6.27 -/

section Halving

variable {α : Type*} {F : Set (α → ℝ)}

/-- Two members `f, g` of `F` shatter the point `(x, g x)` at margin `f x − g x`. -/
theorem one_le_fatDim_sub {f g : α → ℝ} (hf : f ∈ F) (hg : g ∈ F) (x : α) :
    1 ≤ fatDim F (f x - g x) := by
  classical
  have hsh : FatShatters F (f x - g x) {(x, g x)} := by
    intro I hI
    rcases Finset.subset_singleton_iff.1 hI with rfl | rfl
    · exact ⟨g, hg, fun p hp => by
        rw [Finset.mem_singleton] at hp
        subst hp
        exact ⟨fun h => absurd h (Finset.notMem_empty _), fun _ => le_rfl⟩⟩
    · exact ⟨f, hf, fun p hp => by
        rw [Finset.mem_singleton] at hp
        subst hp
        exact ⟨fun _ => by simp, fun h => absurd (Finset.mem_singleton_self _) h⟩⟩
  simpa using card_le_fatDim hsh

/-- Iterating the condition `V(dε, F) ≤ V(ε, F)/2`: `2ᵏ V(ε, F) ≤ V(ε/dᵏ, F)`. -/
theorem two_pow_mul_fatDim_le_of_halving {d : ℝ} (hd : 1 < d)
    (hhalf : ∀ ε, 0 < ε → 2 * fatDim F (d * ε) ≤ fatDim F ε) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    2 ^ k * fatDim F ε ≤ fatDim F (ε / d ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd0 : 0 < d := lt_trans one_pos hd
    have heq : d * (ε / d ^ (k + 1)) = ε / d ^ k := by
      rw [pow_succ]; field_simp
    calc 2 ^ (k + 1) * fatDim F ε = 2 * (2 ^ k * fatDim F ε) := by ring
      _ ≤ 2 * fatDim F (ε / d ^ k) := by gcongr
      _ = 2 * fatDim F (d * (ε / d ^ (k + 1))) := by rw [heq]
      _ ≤ fatDim F (ε / d ^ (k + 1)) := hhalf _ (by positivity)

/-- The remark after **Theorem 2.6.27** (p. 217), first form: if `V(dε, F) ≤ V(ε, F)/2` for some
`d > 1` and every `ε > 0`, and the fat-shattering dimensions are bounded by a finite `n`, then
`V(ε, F) = 0` for every `ε > 0`. -/
theorem fatDim_eq_zero_of_halving {d : ℝ} (hd : 1 < d)
    (hhalf : ∀ ε, 0 < ε → 2 * fatDim F (d * ε) ≤ fatDim F ε) {n : ℕ}
    (hbdd : ∀ ε, 0 < ε → fatDim F ε ≤ n) {ε : ℝ} (hε : 0 < ε) : fatDim F ε = 0 := by
  by_contra h0
  have h1 : 1 ≤ fatDim F ε := Order.one_le_iff_ne_zero.2 h0
  have hd0 : 0 < d := lt_trans one_pos hd
  have := (two_pow_mul_fatDim_le_of_halving hd hhalf hε n).trans (hbdd _ (by positivity))
  have h2 : ((2 ^ n : ℕ) : ℕ∞) ≤ n := by
    calc ((2 ^ n : ℕ) : ℕ∞) = 2 ^ n * 1 := by push_cast; ring
      _ ≤ 2 ^ n * fatDim F ε := by gcongr
      _ ≤ n := this
  have : 2 ^ n ≤ n := by exact_mod_cast h2
  exact absurd this (not_le.2 n.lt_two_pow_self)

/-- The remark after **Theorem 2.6.27** (p. 217): the condition `V(dε, F) ≤ V(ε, F)/2` (some
`d > 1`, every `ε > 0`) "cannot be satisfied by a nontrivial VC-class". Precisely: a VC-subgraph
class satisfying it has at most one element. (The book argues through the theorem, which would
give an `ε`-free entropy bound; the direct argument here iterates the condition, using
`V(ε, F) ≤ V(F)`.) The hypotheses hold for `F = {f}`, and that is the only possibility. -/
theorem subsingleton_of_vcDimSubgraph_ne_top_of_halving (hF : vcDimSubgraph F ≠ ⊤)
    {d : ℝ} (hd : 1 < d) (hhalf : ∀ ε, 0 < ε → 2 * fatDim F (d * ε) ≤ fatDim F ε) :
    F.Subsingleton := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hF
  have hbdd : ∀ ε, 0 < ε → fatDim F ε ≤ n := fun ε hε => hn ▸ fatDim_le_vcDimSubgraph hε
  intro f hf g hg
  by_contra hfg
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hfg
  rcases lt_or_gt_of_ne hx with h | h
  · have := one_le_fatDim_sub hg hf x
    rw [fatDim_eq_zero_of_halving hd hhalf hbdd (sub_pos.2 h)] at this
    exact absurd this (by simp)
  · have := one_le_fatDim_sub hf hg x
    rw [fatDim_eq_zero_of_halving hd hhalf hbdd (sub_pos.2 h)] at this
    exact absurd this (by simp)

end Halving

/-! ### The cited theorems as hypotheses -/

/-- A class of measurable functions with values in `[0, 1]`, the setting of §2.6.7. -/
def IsUnitMeasurableClass {α : Type*} [MeasurableSpace α] (F : Set (α → ℝ)) : Prop :=
  ∀ f ∈ F, Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1

/-- **Theorem 2.6.25** (p. 216), cited by the book from Mendelson and Vershynin (2003),
"Entropy and the combinatorial dimension", Invent. Math. 152: there are universal constants
`D, c > 0` such that for every class `F` of measurable functions into `[0, 1]`, every probability
measure `Q` and `0 < ε < 1`, `D(ε, F, L₂(Q)) ≤ (2/ε)^{D V(cε, F)}`. Stated for packing numbers
(equivalent to the book's covering form up to the constants) and for `V(cε, F) ≤ V ∈ ℕ`. An
explicit hypothesis, true by the cited theorem. -/
def FatShatteringPackingBound : Prop :=
  ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ (α : Type) [MeasurableSpace α] (F : Set (α → ℝ)),
    IsUnitMeasurableClass F → ∀ Q : Measure α, IsProbabilityMeasure Q →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ V : ℕ, fatDim F (c * ε) ≤ V →
      (lpPackingNumber 2 Q (ENNReal.ofReal ε) F : ℝ≥0∞) ≤ ENNReal.ofReal ((2 / ε) ^ (D * V))

/-- **Theorem 2.6.27** (p. 217), cited by the book from Rudelson and Vershynin (2006),
"Combinatorics of random processes and sections of convex bodies", Ann. of Math. 164: there is a
universal `c > 0` and, for every `d > 1`, a constant `D` depending only on `d`, such that every
class `F` of measurable functions into `[0, 1]` with `V(dε, F) ≤ V(ε, F)/2` for all `ε > 0`
satisfies `log D(ε, F, L₂(Q)) ≤ D V(cε, F)` for every probability measure `Q` and `0 < ε < 1`.
Stated for packing numbers and for `V(cε, F) ≤ V ∈ ℕ`. An explicit hypothesis, true by the cited
theorem. -/
def FatShatteringPackingBoundOfHalving : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℝ, 1 < d → ∃ D : ℝ, 0 < D ∧
    ∀ (α : Type) [MeasurableSpace α] (F : Set (α → ℝ)), IsUnitMeasurableClass F →
    (∀ ε, 0 < ε → 2 * fatDim F (d * ε) ≤ fatDim F ε) →
    ∀ Q : Measure α, IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ V : ℕ, fatDim F (c * ε) ≤ V →
      (lpPackingNumber 2 Q (ENNReal.ofReal ε) F : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (D * V))

/-- The uniform entropy integral `∫₀¹ sup_Q √(log D(ε, F, L₂(Q))) dε` over probability measures
`Q` (with `√(log ∞) = ∞`). -/
noncomputable def uniformEntropyIntegralTwo {α : Type*} [MeasurableSpace α]
    (F : Set (α → ℝ)) : ℝ≥0∞ :=
  ∫⁻ ε in Ioo (0 : ℝ) 1, ⨆ (Q : Measure α) (_ : IsProbabilityMeasure Q),
    sqrtLogENN (lpPackingNumber 2 Q (ENNReal.ofReal ε) F : ℝ≥0∞)

/-- The integral `∫₀¹ √V(ε, F) dε` of the square root of the fat-shattering dimension. -/
noncomputable def fatDimIntegral {α : Type*} (F : Set (α → ℝ)) : ℝ≥0∞ :=
  ∫⁻ ε in Ioo (0 : ℝ) 1, (fatDim F ε : ℝ≥0∞) ^ (1 / 2 : ℝ)

/-- **Theorem 2.6.28** (p. 217), cited by the book from Rudelson and Vershynin (2006): there are
constants `0 < c` and `C < ∞` such that for every class `F` of measurable functions into `[0, 1]`,
`c ∫₀¹ √V(ε, F) dε ≤ ∫₀¹ sup_Q √(log D(ε, F, L₂(Q))) dε ≤ C ∫₀¹ √V(ε, F) dε`. Stated for packing
numbers (equivalent to the covering form up to the constants, by `N(ε) ≤ D(ε) ≤ N(ε/2)` and a
change of variables). An explicit hypothesis, true by the cited theorem. -/
def FatShatteringUniformEntropyIntegral : Prop :=
  ∃ c C : ℝ≥0, 0 < c ∧ ∀ (α : Type) [MeasurableSpace α] (F : Set (α → ℝ)),
    IsUnitMeasurableClass F →
      (c : ℝ≥0∞) * fatDimIntegral F ≤ uniformEntropyIntegralTwo F ∧
        uniformEntropyIntegralTwo F ≤ C * fatDimIntegral F

/-! ### Consequences -/

theorem isUnitMeasurableClass_monotoneUnitClass : IsUnitMeasurableClass monotoneUnitClass :=
  fun _ hf => ⟨hf.1.elim Monotone.measurable Antitone.measurable, hf.2⟩

/-- **Example 2.6.26 with Theorem 2.6.25** (p. 217): for the monotone functions `ℝ → [0, 1]`,
`D(ε, F, L₂(Q)) ≤ (2/ε)^{D ⌊1 + 1/(cε)⌋}` for every probability measure `Q` and `0 < ε < 1`,
i.e. an entropy bound of order `(1/ε) log(1/ε)`, although the class is not VC
(`vcDimSubgraph_monotoneUnitClass_eq_top`). Assumes Theorem 2.6.25. -/
theorem lpPackingNumber_monotoneUnitClass_le (h : FatShatteringPackingBound) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ Q : Measure ℝ, IsProbabilityMeasure Q →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (lpPackingNumber 2 Q (ENNReal.ofReal ε) monotoneUnitClass : ℝ≥0∞) ≤
          ENNReal.ofReal ((2 / ε) ^ (D * ⌊1 + 1 / (c * ε)⌋₊)) := by
  obtain ⟨D, c, hD, hc, hb⟩ := h
  exact ⟨D, c, hD, hc, fun Q hQ ε hε hε1 => hb ℝ monotoneUnitClass
    isUnitMeasurableClass_monotoneUnitClass Q hQ ε hε hε1 _
    (fatDim_monotoneUnitClass_le (by positivity))⟩

/-- **Theorem 2.6.28, consequence** (p. 217): the uniform entropy integral of a class of
measurable functions into `[0, 1]` is finite if and only if `∫₀¹ √V(ε, F) dε` is finite.
Assumes Theorem 2.6.28. -/
theorem uniformEntropyIntegral_lt_top_iff (h : FatShatteringUniformEntropyIntegral)
    {α : Type} [MeasurableSpace α] {F : Set (α → ℝ)} (hF : IsUnitMeasurableClass F) :
    uniformEntropyIntegralTwo F < ⊤ ↔ fatDimIntegral F < ⊤ := by
  obtain ⟨c, C, hc, hb⟩ := h
  obtain ⟨hlow, hup⟩ := hb α F hF
  constructor
  · intro hlt
    have h1 : (c : ℝ≥0∞) * fatDimIntegral F < ⊤ := lt_of_le_of_lt hlow hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast hc.ne')] at h1
    exact lt_irrefl _ h1
  · intro hlt
    exact lt_of_le_of_lt hup (ENNReal.mul_lt_top ENNReal.coe_lt_top hlt)

end EmpiricalProcess
