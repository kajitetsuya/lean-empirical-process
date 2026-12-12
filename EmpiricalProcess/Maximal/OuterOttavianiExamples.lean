/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.OuterOttaviani

/-!
# Symmetric differences: a measurable and a nonmeasurable instance of the §A.1 inequalities

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §A.1,
p. 595, footnote: if each `(Ω_i, 𝒰_i, P_i)` is a product `(𝒳_i, 𝒜_i, Q_i)²` of two identical
probability spaces and `X_i(x₁, x₂) = Z_i(x₁) - Z_i(x₂)` for some (possibly nonmeasurable)
process `Z_i`, then `X_1, X_2, …` are symmetric.

## Main results

* `isSignSymmetric_sub_swap`: this example satisfies the library's symmetry hypothesis
  `IsSignSymmetric`, through the coordinatewise swap `swapOn s` (`measurePreserving_swapOn`).
* Non-vacuity, with an informative conclusion: for `𝒳_i = Bool` with the uniform law and
  `Z_i = 1_{true}`, so that `X_i ∈ {-1, 0, 1}` with probabilities `1/4, 1/2, 1/4`, and
  `‖·‖ = |·|` on `ℤ` (`intNorm`), Ottaviani's inequality with `n = 2`, `λ = μ = 1/2` reads
  `(1 - 1/2) · (1/8) = 1/16 ≤ 5/8`, both sides strictly between `0` and `1`
  (`ottaviani_boolX_values`); the outer Lévy and Hoffmann-Jørgensen inequalities apply as well.
* A nonmeasurable instance: on `CoarseBool` (the two-point set with the trivial σ-algebra
  `{∅, univ}`) with the uniform measure, the processes `X_i(ω) = Z(ω_{i,1}) - Z(ω_{i,2})` with
  `Z b = (t ↦ 1_{b})` in `ℝ → ℝ` and `‖·‖` the supremum over the uncountable index set `ℝ`
  satisfy every hypothesis of Ottaviani's, Lévy's and Hoffmann-Jørgensen's inequalities, and the
  event `{‖S_1‖ > 0}` is not measurable (`not_measurableSet_coarse_partialSum`). This shows that
  the hypotheses do not force measurability; it is not a non-vacuity example, since every
  nonempty event there has outer probability `1` and the inequalities hold trivially.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace EmpiricalProcess

/-! ### The symmetric example of the book -/

section Swap

variable {𝒳 : ℕ → Type*} [∀ i, MeasurableSpace (𝒳 i)]

/-- The measurable bijection of `∏_i (𝒳_i × 𝒳_i)` swapping the two components of the
coordinates `i ∈ s`. -/
def swapOn (s : Finset ℕ) : ((i : ℕ) → 𝒳 i × 𝒳 i) ≃ᵐ ((i : ℕ) → 𝒳 i × 𝒳 i) :=
  MeasurableEquiv.piCongrRight fun i =>
    if i ∈ s then MeasurableEquiv.prodComm else MeasurableEquiv.refl _

theorem swapOn_apply (s : Finset ℕ) (ω : (i : ℕ) → 𝒳 i × 𝒳 i) (i : ℕ) :
    swapOn s ω i = if i ∈ s then (ω i).swap else ω i := by
  by_cases h : i ∈ s
  · simp [swapOn, h, MeasurableEquiv.piCongrRight]; rfl
  · simp [swapOn, h, MeasurableEquiv.piCongrRight]

/-- Swapping the components of some coordinates preserves the product measure
`∏_i (Q_i ⊗ Q_i)`. -/
theorem measurePreserving_swapOn {Q : (i : ℕ) → Measure (𝒳 i)}
    [∀ i, IsProbabilityMeasure (Q i)] (s : Finset ℕ) :
    MeasurePreserving (swapOn (𝒳 := 𝒳) s) (Measure.infinitePi fun i => (Q i).prod (Q i))
      (Measure.infinitePi fun i => (Q i).prod (Q i)) := by
  classical
  refine ⟨(swapOn s).measurable, ?_⟩
  set f : (i : ℕ) → 𝒳 i × 𝒳 i → 𝒳 i × 𝒳 i := fun i => if i ∈ s then Prod.swap else id
  have hf : ∀ i, Measurable (f i) := fun i => by
    by_cases h : i ∈ s
    · simp only [f, h, ite_true]; exact measurable_swap
    · simp only [f, h, ite_false]; exact measurable_id
  have h : ⇑(swapOn (𝒳 := 𝒳) s) = fun ω i => f i (ω i) := by
    funext ω i
    rw [swapOn_apply]
    by_cases h : i ∈ s <;> simp [f, h]
  rw [h, Measure.infinitePi_map_pi _ hf]
  congr 1
  funext i
  by_cases h : i ∈ s
  · simp only [f, h, ite_true]; exact Measure.prod_swap
  · simp only [f, h, ite_false]; exact Measure.map_id

/-- **The symmetric example of van der Vaart and Wellner (2023), §A.1, footnote, p. 595**: on
`∏_i (𝒳_i × 𝒳_i, Q_i ⊗ Q_i)`, the processes `X_i(ω) = Z_i(ω_{i,1}) - Z_i(ω_{i,2})` satisfy
`IsSignSymmetric`, for arbitrary (not necessarily measurable) maps `Z_i : 𝒳_i → E`. -/
theorem isSignSymmetric_sub_swap {Q : (i : ℕ) → Measure (𝒳 i)}
    [∀ i, IsProbabilityMeasure (Q i)] {E : Type*} [AddCommGroup E] (Z : (i : ℕ) → 𝒳 i → E) :
    IsSignSymmetric (Measure.infinitePi fun i => (Q i).prod (Q i))
      (fun i ω => Z i (ω i).1 - Z i (ω i).2) := fun s =>
  ⟨swapOn s, measurePreserving_swapOn s, fun i ω => by
    simp only [swapOn_apply]
    by_cases h : i ∈ s <;> simp [h]⟩

omit [∀ i, MeasurableSpace (𝒳 i)] in
theorem dependsOn_sub_swap {E : Type*} [AddCommGroup E] (Z : (i : ℕ) → 𝒳 i → E) (i : ℕ) :
    DependsOn (fun ω : (i : ℕ) → 𝒳 i × 𝒳 i => Z i (ω i).1 - Z i (ω i).2) {c | id c = i} :=
  fun x y h => by
    show Z i (x i).1 - Z i (x i).2 = Z i (y i).1 - Z i (y i).2
    rw [h i rfl]

end Swap

/-! ### A nonmeasurable instance -/

section Coarse

/-- A two-point set (a copy of `Bool`) carrying the trivial σ-algebra `{∅, univ}`; every
nonconstant map on it is nonmeasurable. -/
structure CoarseBool where
  /-- The underlying Boolean. -/
  val : Bool

instance : MeasurableSpace CoarseBool := ⊥

/-- The uniform probability measure on `CoarseBool`. -/
noncomputable def coarseUniform : Measure CoarseBool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac ⟨true⟩ + Measure.dirac ⟨false⟩)

instance : IsProbabilityMeasure coarseUniform := by
  constructor
  rw [coarseUniform, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The process `Z b = (t ↦ 1_{b})` on `CoarseBool`, with values in `ℝ → ℝ`. -/
noncomputable def coarseZ (b : CoarseBool) : ℝ → ℝ := fun _ => if b.val then 1 else 0

/-- The symmetric differences `X_i(ω) = Z(ω_{i,1}) - Z(ω_{i,2})` on `∏_i CoarseBool²`. -/
noncomputable def coarseX (i : ℕ) (ω : ℕ → CoarseBool × CoarseBool) : ℝ → ℝ :=
  coarseZ (ω i).1 - coarseZ (ω i).2

theorem measurableSpace_coarse_eq_bot :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → CoarseBool × CoarseBool)) = ⊥ := by
  refine le_bot_iff.1 (iSup_le fun i => ?_)
  show MeasurableSpace.comap (fun ω : ℕ → CoarseBool × CoarseBool => ω i)
    (MeasurableSpace.comap Prod.fst ⊥ ⊔ MeasurableSpace.comap Prod.snd ⊥) ≤ ⊥
  simp [MeasurableSpace.comap_bot]

/-- In the coarse example the event `{‖S_1‖ > 0}` (supremum over the uncountable index set `ℝ`)
is not measurable. -/
theorem not_measurableSet_coarse_partialSum :
    ¬ MeasurableSet {ω : ℕ → CoarseBool × CoarseBool | 0 < supNorm (partialSum coarseX 1 ω)} := by
  intro h
  have h' : MeasurableSet[⊥] {ω : ℕ → CoarseBool × CoarseBool |
      0 < supNorm (partialSum coarseX 1 ω)} := measurableSpace_coarse_eq_bot ▸ h
  have hS : ∀ ω : ℕ → CoarseBool × CoarseBool, partialSum coarseX 1 ω = coarseX 1 ω := by
    intro ω; simp [partialSum, seqSum]
  rcases MeasurableSpace.measurableSet_bot_iff.1 h' with h0 | h1
  · have hpos : (0 : ℝ≥0∞) < supNorm (partialSum coarseX 1 fun _ => (⟨true⟩, ⟨false⟩)) := by
      rw [hS]; simp [coarseX, coarseZ, supNorm]
    have hmem : (fun _ => ((⟨true⟩ : CoarseBool), (⟨false⟩ : CoarseBool))) ∈
        {ω : ℕ → CoarseBool × CoarseBool | 0 < supNorm (partialSum coarseX 1 ω)} := hpos
    rw [h0] at hmem
    exact hmem
  · have hmem : (fun _ => ((⟨true⟩ : CoarseBool), (⟨true⟩ : CoarseBool))) ∈
        {ω : ℕ → CoarseBool × CoarseBool | 0 < supNorm (partialSum coarseX 1 ω)} := by
      rw [h1]; trivial
    have hpos : (0 : ℝ≥0∞) < supNorm (partialSum coarseX 1 fun _ => (⟨true⟩, ⟨true⟩)) := hmem
    rw [hS] at hpos
    simp [coarseX, coarseZ, supNorm] at hpos

/-- The measure of the coarse example: `∏_i (CoarseBool², uniform ⊗ uniform)`. -/
noncomputable abbrev coarseMeasure : Measure (ℕ → CoarseBool × CoarseBool) :=
  Measure.infinitePi fun _ => coarseUniform.prod coarseUniform

/-- `ottaviani_outer` applies to nonmeasurable processes with values in `ℝ → ℝ` and the
supremum norm over the uncountable index set `ℝ`. -/
example (n : ℕ) (lam eta : ℝ≥0∞) :
    (1 - (Icc 1 n).sup fun k =>
        coarseMeasure {ω | eta < supNorm (partialSum coarseX n ω - partialSum coarseX k ω)}) *
      coarseMeasure {ω | lam + eta < maxSum supNorm coarseX n ω} ≤
      coarseMeasure {ω | lam < supNorm (partialSum coarseX n ω)} :=
  ottaviani_outer (block := id) isNormLike_supNorm
    (dependsOn_sub_swap fun _ => coarseZ) n lam eta

/-- Lévy's inequalities (`levy_maxSum_outer`, `levy_maxTerm_outer`,
`levy_reverse_outer`) apply in the coarse example. -/
example (n : ℕ) (lam : ℝ≥0∞) :
    coarseMeasure {ω | lam < maxSum supNorm coarseX n ω} ≤
        2 * coarseMeasure {ω | lam < supNorm (partialSum coarseX n ω)} ∧
      coarseMeasure {ω | lam < maxTerm supNorm coarseX n ω} ≤
        2 * coarseMeasure {ω | lam < supNorm (partialSum coarseX n ω)} ∧
      coarseMeasure {ω | lam < (Icc 1 n).sup fun k =>
          supNorm (partialSum coarseX n ω - partialSum coarseX k ω)} ≤
        2 * coarseMeasure {ω | lam < supNorm (partialSum coarseX n ω)} :=
  have hS : IsSignSymmetric coarseMeasure coarseX :=
    isSignSymmetric_sub_swap (Q := fun _ => coarseUniform) fun _ => coarseZ
  ⟨levy_maxSum_outer isNormLike_supNorm (hS.upTo n) lam,
    levy_maxTerm_outer isNormLike_supNorm (hS.upTo n) lam,
    levy_reverse_outer isNormLike_supNorm (hS.upTo n) lam⟩

/-- `hoffmannJorgensen_outer` and `hoffmannJorgensen_outer_symm` apply in the coarse
example. -/
example (n : ℕ) (lam eta : ℝ≥0∞) :
    coarseMeasure {ω | 3 * lam + eta < maxSum supNorm coarseX n ω} ≤
        coarseMeasure {ω | lam < maxSum supNorm coarseX n ω} ^ 2 +
          coarseMeasure {ω | eta < maxTerm supNorm coarseX n ω} ∧
      coarseMeasure {ω | 2 * lam + eta < supNorm (partialSum coarseX n ω)} ≤
        4 * coarseMeasure {ω | lam < supNorm (partialSum coarseX n ω)} ^ 2 +
          coarseMeasure {ω | eta < maxTerm supNorm coarseX n ω} :=
  ⟨hoffmannJorgensen_outer (block := id) isNormLike_supNorm
      (dependsOn_sub_swap fun _ => coarseZ) n lam eta,
    hoffmannJorgensen_outer_symm (block := id) isNormLike_supNorm
      (dependsOn_sub_swap fun _ => coarseZ)
      ((isSignSymmetric_sub_swap (Q := fun _ => coarseUniform) fun _ => coarseZ).upTo n)
      lam eta⟩

end Coarse

/-! ### An informative measurable instance -/

section BoolExample

theorem boolUniform_singleton (b : Bool) : boolUniform {b} = 2⁻¹ := by
  cases b <;> simp [boolUniform]

/-- The absolute value on `ℤ`, valued in `[0, ∞]`. -/
noncomputable def intNorm (x : ℤ) : ℝ≥0∞ := (x.natAbs : ℝ≥0∞)

theorem isNormLike_intNorm : IsNormLike intNorm where
  map_zero := by simp [intNorm]
  add_le x y := by
    simp only [intNorm]
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (Int.natAbs_add_le x y)
  neg x := by simp [intNorm]
  add_self x := by
    simp only [intNorm, ← two_mul, Int.natAbs_mul]
    push_cast
    rfl

theorem inv_two_lt_intNorm_iff (z : ℤ) : 2⁻¹ < intNorm z ↔ z ≠ 0 := by
  constructor
  · rintro h rfl
    simp [intNorm] at h
  · intro hz
    have h1 : (1 : ℝ≥0∞) ≤ intNorm z := by
      simp only [intNorm, Nat.one_le_cast]
      exact Int.natAbs_pos.2 hz
    exact (ENNReal.inv_lt_one.2 ENNReal.one_lt_two).trans_le h1

theorem one_lt_intNorm_iff (z : ℤ) : 2⁻¹ + 2⁻¹ < intNorm z ↔ 1 < z.natAbs := by
  rw [ENNReal.inv_two_add_inv_two, intNorm, Nat.one_lt_cast]

/-- `Z b = 1_{b}` on `Bool`, with integer values. -/
def boolZ (b : Bool) : ℤ := if b then 1 else 0

/-- The symmetric differences `d(x₁, x₂) = Z(x₁) - Z(x₂) ∈ {-1, 0, 1}`. -/
def boolD (q : Bool × Bool) : ℤ := boolZ q.1 - boolZ q.2

/-- The processes `X_i(ω) = Z(ω_{i,1}) - Z(ω_{i,2})` on `∏_i Bool²`, with values `-1, 0, 1`
with probabilities `1/4, 1/2, 1/4`. -/
def boolX (i : ℕ) (ω : ℕ → Bool × Bool) : ℤ := boolD (ω i)

/-- The product measure `∏_i (Bool², uniform ⊗ uniform)`. -/
noncomputable abbrev boolMeasure : Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi fun _ => boolUniform.prod boolUniform

/-- Events depending on the coordinates `1` and `2` have probability `#(cases) / 16`. -/
theorem boolMeasure_setOf (p : Bool × Bool → Bool × Bool → Prop) [∀ a b, Decidable (p a b)] :
    boolMeasure {ω | p (ω 1) (ω 2)} =
      ((univ.filter fun q : (Bool × Bool) × (Bool × Bool) => p q.1 q.2).card : ℝ≥0∞) *
        16⁻¹ := by
  set ν := boolUniform.prod boolUniform
  have hf : Measurable fun ω : ℕ → Bool × Bool => (ω 1, ω 2) :=
    (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
  have hind : IndepFun (fun ω : ℕ → Bool × Bool => ω 1) (fun ω => ω 2) boolMeasure :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x)
      (fun _ => measurable_id)).indepFun (by decide : (1 : ℕ) ≠ 2)
  have hmap : boolMeasure.map (fun ω : ℕ → Bool × Bool => (ω 1, ω 2)) = ν.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 1).aemeasurable
      (measurable_pi_apply 2).aemeasurable).1 hind, Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval]
  set T := univ.filter fun q : (Bool × Bool) × (Bool × Bool) => p q.1 q.2
  have hset : {ω : ℕ → Bool × Bool | p (ω 1) (ω 2)} =
      (fun ω : ℕ → Bool × Bool => (ω 1, ω 2)) ⁻¹' (T : Set _) := by
    ext ω; simp [T]
  have hs : ∀ q : (Bool × Bool) × (Bool × Bool), (ν.prod ν) {q} = 16⁻¹ := by
    intro q
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, ← Set.singleton_prod_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
      boolUniform_singleton, boolUniform_singleton, boolUniform_singleton,
      boolUniform_singleton]
    calc (2 : ℝ≥0∞)⁻¹ * 2⁻¹ * (2⁻¹ * 2⁻¹) = (2⁻¹) ^ 4 := by ring
      _ = 16⁻¹ := by rw [← ENNReal.inv_pow]; norm_num
  rw [hset, ← Measure.map_apply hf T.measurableSet, hmap, ← sum_measure_singleton]
  simp only [hs, sum_const, nsmul_eq_mul]

theorem partialSum_boolX_one (ω : ℕ → Bool × Bool) : partialSum boolX 1 ω = boolD (ω 1) := by
  simp [partialSum, seqSum, boolX]

theorem partialSum_boolX_two (ω : ℕ → Bool × Bool) :
    partialSum boolX 2 ω = boolD (ω 1) + boolD (ω 2) := by
  show ∑ i ∈ Ioc 0 2, boolX i ω = _
  rw [show Ioc 0 2 = ({1, 2} : Finset ℕ) by decide, sum_pair (by decide)]
  rfl

/-- **An informative instance of Ottaviani's inequality** (`ottaviani_outer`) for the symmetric
differences of the book's example (footnote, p. 595) with `𝒳_i = Bool`, `Q_i` uniform,
`Z_i = 1_{true}`, `n = 2`, `λ = μ = 1/2` and `‖·‖ = |·|` on `ℤ`: the denominator term is
`max_{k ≤ 2} P(|S_2 - S_k| > 1/2) = P(X_2 ≠ 0) = 1/2`, the left side is
`P(max_{k ≤ 2} |S_k| > 1) = P(|S_2| = 2) = 1/8`, and the right side is
`P(|S_2| > 1/2) = P(S_2 ≠ 0) = 5/8`; so the inequality reads `(1/2)(1/8) = 1/16 ≤ 5/8`, with
both sides strictly between `0` and `1`. -/
theorem ottaviani_boolX_values :
    ((Icc 1 2).sup fun k =>
        boolMeasure {ω | 2⁻¹ < intNorm (partialSum boolX 2 ω - partialSum boolX k ω)}) = 2⁻¹ ∧
      boolMeasure {ω | 2⁻¹ + 2⁻¹ < maxSum intNorm boolX 2 ω} = 8⁻¹ ∧
      boolMeasure {ω | 2⁻¹ < intNorm (partialSum boolX 2 ω)} = 5 * 8⁻¹ := by
  have h16 : ∀ a : ℝ≥0∞, a * 16⁻¹ = a * 2⁻¹ * 8⁻¹ := fun a => by
    rw [mul_assoc, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have h2c : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have h1 : boolMeasure {ω | 2⁻¹ < intNorm (partialSum boolX 2 ω - partialSum boolX 1 ω)} =
      2⁻¹ := by
    have : {ω : ℕ → Bool × Bool | 2⁻¹ < intNorm (partialSum boolX 2 ω - partialSum boolX 1 ω)} =
        {ω | (fun (_ b : Bool × Bool) => boolD b ≠ 0) (ω 1) (ω 2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, partialSum_boolX_one, partialSum_boolX_two,
        add_sub_cancel_left, inv_two_lt_intNorm_iff]
    rw [this, boolMeasure_setOf (fun _ b => boolD b ≠ 0)]
    rw [show (univ.filter fun q : (Bool × Bool) × (Bool × Bool) => boolD q.2 ≠ 0).card = 8
      by decide, Nat.cast_ofNat, h16, mul_right_comm,
      ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  have h2 : boolMeasure {ω | 2⁻¹ < intNorm (partialSum boolX 2 ω - partialSum boolX 2 ω)} =
      0 := by
    simp [isNormLike_intNorm.map_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sup_insert, sup_singleton, h1, h2]
    simp
  · have : {ω : ℕ → Bool × Bool | 2⁻¹ + 2⁻¹ < maxSum intNorm boolX 2 ω} =
        {ω | (fun (a b : Bool × Bool) => 1 < (boolD a).natAbs ∨ 1 < (boolD a + boolD b).natAbs)
          (ω 1) (ω 2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, maxSum, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
        sup_insert, sup_singleton, lt_sup_iff, partialSum_boolX_one, partialSum_boolX_two,
        one_lt_intNorm_iff]
    rw [this, boolMeasure_setOf
      (fun a b => 1 < (boolD a).natAbs ∨ 1 < (boolD a + boolD b).natAbs)]
    rw [show (univ.filter fun q : (Bool × Bool) × (Bool × Bool) =>
      1 < (boolD q.1).natAbs ∨ 1 < (boolD q.1 + boolD q.2).natAbs).card = 2 by decide,
      Nat.cast_ofNat, h16, h2c, one_mul]
  · have : {ω : ℕ → Bool × Bool | 2⁻¹ < intNorm (partialSum boolX 2 ω)} =
        {ω | (fun (a b : Bool × Bool) => boolD a + boolD b ≠ 0) (ω 1) (ω 2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, partialSum_boolX_two, inv_two_lt_intNorm_iff]
    rw [this, boolMeasure_setOf (fun a b => boolD a + boolD b ≠ 0)]
    rw [show (univ.filter fun q : (Bool × Bool) × (Bool × Bool) =>
      boolD q.1 + boolD q.2 ≠ 0).card = 10 by decide, Nat.cast_ofNat, h16,
      show (10 : ℝ≥0∞) = 5 * 2 by norm_num, mul_assoc 5 2, h2c, mul_one]

/-- Non-vacuity of `ottaviani_outer` with both sides strictly between `0` and `1`: the instance
of `ottaviani_boolX_values` reads `(1 - 1/2) · (1/8) ≤ 5/8`. -/
example : (1 - (2 : ℝ≥0∞)⁻¹) * 8⁻¹ ≤ 5 * 8⁻¹ := by
  have h : (1 - (Icc 1 2).sup fun k =>
        boolMeasure {ω | 2⁻¹ < intNorm (partialSum boolX 2 ω - partialSum boolX k ω)}) *
      boolMeasure {ω | 2⁻¹ + 2⁻¹ < maxSum intNorm boolX 2 ω} ≤
      boolMeasure {ω | 2⁻¹ < intNorm (partialSum boolX 2 ω)} :=
    ottaviani_outer (block := id) isNormLike_intNorm (dependsOn_sub_swap fun _ => boolZ) 2
      2⁻¹ 2⁻¹
  obtain ⟨hm, hl, hr⟩ := ottaviani_boolX_values
  rw [hm, hl, hr] at h
  exact h

/-- Non-vacuity of the outer Lévy inequalities and of `hoffmannJorgensen_outer_symm` for the
measurable symmetric example (`isSignSymmetric_sub_swap`). -/
example (n : ℕ) (lam eta : ℝ≥0∞) :
    boolMeasure {ω | lam < maxSum intNorm boolX n ω} ≤
        2 * boolMeasure {ω | lam < intNorm (partialSum boolX n ω)} ∧
      boolMeasure {ω | 2 * lam + eta < intNorm (partialSum boolX n ω)} ≤
        4 * boolMeasure {ω | lam < intNorm (partialSum boolX n ω)} ^ 2 +
          boolMeasure {ω | eta < maxTerm intNorm boolX n ω} :=
  have hS : IsSignSymmetric boolMeasure boolX :=
    isSignSymmetric_sub_swap (Q := fun _ => boolUniform) fun _ => boolZ
  ⟨levy_maxSum_outer isNormLike_intNorm (hS.upTo n) lam,
    hoffmannJorgensen_outer_symm (block := id) isNormLike_intNorm
      (dependsOn_sub_swap fun _ => boolZ) (hS.upTo n) lam eta⟩

end BoolExample

end EmpiricalProcess
