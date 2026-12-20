/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The Banach space of bounded Lipschitz functions: Problem 1.12.4

van der Vaart and Wellner (2023), Problem 1.12.4 (p. 75).

For `f : D → ℝ` on a (pseudo)metric space `D`, the Lipschitz seminorm is
`‖f‖_l = sup {|f(x) − f(y)| / d(x, y) : d(x, y) ≠ 0}` (`lipNorm`). The problem states that
`‖f‖_l` is the smallest `c` with `|f(x) − f(y)| ≤ c d(x, y)` for all `x, y`, and that
`‖f‖_∞ + ‖f‖_l` and `‖f‖_∞ ∨ ‖f‖_l` are equivalent norms that make the Lipschitz functions a
Banach space.

## Main declarations

* `lipNorm`, `isLeast_lipNorm`: the Lipschitz seminorm and its characterization as the
  smallest Lipschitz constant.
* `boundedLipschitz`: the bounded Lipschitz functions as a submodule of `D →ᵇ ℝ`;
  `BoundedLipschitz D`: the same space as a type, with the norm `‖f‖_∞ + ‖f‖_l`
  (`norm_def`), a `NormedAddCommGroup`, `NormedSpace ℝ` and `CompleteSpace` (**Problem 1.12.4**).
* `blMaxNorm`: the norm `‖f‖_∞ ∨ ‖f‖_l`; `blMaxNorm_le_norm`, `norm_le_two_mul_blMaxNorm`:
  the two norms are equivalent; `exists_tendsto_blMaxNorm_of_cauchy`: completeness for
  `‖·‖_∞ ∨ ‖·‖_l`; `blMaxNorm_le_iff`: its closed balls are the classes `BL_c` of functions
  bounded by `c` and `c`-Lipschitz (for `c = 1` the class `BL₁` of §1.12).
* `not_bounded_id_real`: **a slip in the wording of Problem 1.12.4** — "all Lipschitz
  functions" should be "all bounded Lipschitz functions": `id : ℝ → ℝ` is `1`-Lipschitz and
  unbounded, so `‖f‖_∞ = ∞`. The footnote on p. 72 defines `BL(D)` with `‖·‖_∞ ∨ ‖·‖_l`, and
  for bounded `D` the statement is correct as written. The bounded form is proved here.

## Conventions

The supremum defining `lipNorm` is Mathlib's real `⨆`, which is `0` over the empty family
(when all points are at distance zero) and is a junk value for non-Lipschitz `f`; all
statements about it assume `f` Lipschitz in the form `∃ c, ∀ x y, |f x − f y| ≤ c d(x, y)`.
-/

namespace EmpiricalProcess

open Filter Topology Set Metric
open scoped BoundedContinuousFunction

variable {D : Type*} [PseudoMetricSpace D]

/-! ### The Lipschitz seminorm -/

section LipNorm

/-- The Lipschitz seminorm `‖f‖_l = sup {|f(x) − f(y)| / d(x, y) : d(x, y) ≠ 0}`
(Problem 1.12.4, p. 75). -/
noncomputable def lipNorm (f : D → ℝ) : ℝ :=
  ⨆ q : {q : D × D // dist q.1 q.2 ≠ 0}, |f q.1.1 - f q.1.2| / dist q.1.1 q.1.2

theorem lipNorm_nonneg (f : D → ℝ) : 0 ≤ lipNorm f :=
  Real.iSup_nonneg fun _ => div_nonneg (abs_nonneg _) dist_nonneg

/-- Any nonnegative Lipschitz constant bounds `‖f‖_l`. -/
theorem lipNorm_le {f : D → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, |f x - f y| ≤ c * dist x y) : lipNorm f ≤ c :=
  Real.iSup_le (fun q => (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm q.2))).2
    (h _ _)) hc

/-- `‖f‖_l` is a Lipschitz constant of a Lipschitz `f`. -/
theorem abs_sub_le_lipNorm_mul {f : D → ℝ} {c : ℝ} (h : ∀ x y, |f x - f y| ≤ c * dist x y)
    (x y : D) : |f x - f y| ≤ lipNorm f * dist x y := by
  by_cases hxy : dist x y = 0
  · have := h x y
    rw [hxy, mul_zero] at this ⊢
    exact this
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have hbdd : BddAbove (range fun q : {q : D × D // dist q.1 q.2 ≠ 0} =>
        |f q.1.1 - f q.1.2| / dist q.1.1 q.1.2) := by
      refine ⟨max c 0, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact ((div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm q.2))).2 (h _ _)).trans
        (le_max_left _ _)
    have := le_ciSup hbdd ⟨(x, y), hxy⟩
    rwa [div_le_iff₀ hpos] at this

/-- **`‖f‖_l` is the smallest Lipschitz constant** (Problem 1.12.4, p. 75): for a Lipschitz
`f`, `‖f‖_l` is the least `c ≥ 0` with `|f(x) − f(y)| ≤ c d(x, y)` for all `x, y`. (The book
says "smallest `c`"; the constraint `c ≥ 0` matters only when all distances vanish.) -/
theorem isLeast_lipNorm {f : D → ℝ} {c : ℝ} (h : ∀ x y, |f x - f y| ≤ c * dist x y) :
    IsLeast {c | 0 ≤ c ∧ ∀ x y, |f x - f y| ≤ c * dist x y} (lipNorm f) :=
  ⟨⟨lipNorm_nonneg f, abs_sub_le_lipNorm_mul h⟩, fun _ hc => lipNorm_le hc.1 hc.2⟩

theorem lipNorm_const (a : ℝ) : lipNorm (fun _ : D => a) = 0 :=
  le_antisymm (lipNorm_le le_rfl fun x y => by simp) (lipNorm_nonneg _)

theorem lipNorm_add_le {f g : D → ℝ} {c₁ c₂ : ℝ} (hf : ∀ x y, |f x - f y| ≤ c₁ * dist x y)
    (hg : ∀ x y, |g x - g y| ≤ c₂ * dist x y) :
    lipNorm (fun x => f x + g x) ≤ lipNorm f + lipNorm g := by
  refine lipNorm_le (add_nonneg (lipNorm_nonneg f) (lipNorm_nonneg g)) fun x y => ?_
  calc |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ ≤ lipNorm f * dist x y + lipNorm g * dist x y :=
        add_le_add (abs_sub_le_lipNorm_mul hf x y) (abs_sub_le_lipNorm_mul hg x y)
    _ = (lipNorm f + lipNorm g) * dist x y := by ring

theorem lipNorm_neg (f : D → ℝ) : lipNorm (fun x => -f x) = lipNorm f := by
  unfold lipNorm
  congr 1
  ext q
  rw [show -f q.1.1 - -f q.1.2 = -(f q.1.1 - f q.1.2) by ring, abs_neg]

theorem lipNorm_smul_le {f : D → ℝ} {c : ℝ} (hf : ∀ x y, |f x - f y| ≤ c * dist x y) (a : ℝ) :
    lipNorm (fun x => a * f x) ≤ |a| * lipNorm f := by
  refine lipNorm_le (mul_nonneg (abs_nonneg a) (lipNorm_nonneg f)) fun x y => ?_
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm_mul hf x y) (abs_nonneg a)

end LipNorm

/-! ### The space of bounded Lipschitz functions -/

section Space

variable (D) in
/-- The bounded Lipschitz functions on `D`, as a submodule of `D →ᵇ ℝ`. -/
def boundedLipschitz : Submodule ℝ (D →ᵇ ℝ) where
  carrier := {f | ∃ c, ∀ x y, |f x - f y| ≤ c * dist x y}
  add_mem' := by
    rintro f g ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, fun x y => ?_⟩
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
    calc |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
      _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
      _ ≤ c₁ * dist x y + c₂ * dist x y := add_le_add (h₁ x y) (h₂ x y)
      _ = (c₁ + c₂) * dist x y := by ring
  zero_mem' := ⟨0, fun x y => by simp⟩
  smul_mem' := by
    rintro a f ⟨c, h⟩
    refine ⟨|a| * c, fun x y => ?_⟩
    simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg a)

theorem mem_boundedLipschitz_iff {f : D →ᵇ ℝ} :
    f ∈ boundedLipschitz D ↔ ∃ K, LipschitzWith K f := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨Real.toNNReal c, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq, Real.coe_toNNReal']
    exact (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · rintro ⟨K, hK⟩
    exact ⟨K, fun x y => by rw [← Real.dist_eq]; exact hK.dist_le_mul x y⟩

variable (D) in
/-- **The space of bounded Lipschitz functions** on `D` (Problem 1.12.4, p. 75), with the norm
`‖f‖ = ‖f‖_∞ + ‖f‖_l` (`norm_def`). A type synonym of `boundedLipschitz D`, so that the norm
is not the one inherited from `D →ᵇ ℝ`. -/
def BoundedLipschitz : Type _ := boundedLipschitz D

namespace BoundedLipschitz

noncomputable instance : AddCommGroup (BoundedLipschitz D) :=
  inferInstanceAs (AddCommGroup (boundedLipschitz D))

noncomputable instance : Module ℝ (BoundedLipschitz D) :=
  inferInstanceAs (Module ℝ (boundedLipschitz D))

/-- The underlying bounded continuous function. -/
def toBCF (f : BoundedLipschitz D) : D →ᵇ ℝ := (f : boundedLipschitz D).1

/-- Construct a member from a bounded continuous function and a Lipschitz bound. -/
def mk (f : D →ᵇ ℝ) (hf : ∃ c, ∀ x y, |f x - f y| ≤ c * dist x y) : BoundedLipschitz D :=
  (⟨f, hf⟩ : boundedLipschitz D)

@[simp] theorem toBCF_mk (f : D →ᵇ ℝ) (hf : ∃ c, ∀ x y, |f x - f y| ≤ c * dist x y) :
    toBCF (mk f hf) = f := rfl

theorem toBCF_injective : Function.Injective (toBCF : BoundedLipschitz D → D →ᵇ ℝ) :=
  Subtype.val_injective

theorem exists_lip (f : BoundedLipschitz D) :
    ∃ c, ∀ x y, |toBCF f x - toBCF f y| ≤ c * dist x y :=
  (f : boundedLipschitz D).2

@[simp] theorem toBCF_zero : toBCF (0 : BoundedLipschitz D) = 0 := rfl
@[simp] theorem toBCF_add (f g : BoundedLipschitz D) : toBCF (f + g) = toBCF f + toBCF g := rfl
@[simp] theorem toBCF_neg (f : BoundedLipschitz D) : toBCF (-f) = -toBCF f := rfl
@[simp] theorem toBCF_sub (f g : BoundedLipschitz D) : toBCF (f - g) = toBCF f - toBCF g := rfl
@[simp] theorem toBCF_smul (a : ℝ) (f : BoundedLipschitz D) : toBCF (a • f) = a • toBCF f :=
  rfl

/-- The norm `‖f‖_∞ + ‖f‖_l`, as an additive group norm. -/
noncomputable def sumNorm : AddGroupNorm (BoundedLipschitz D) where
  toFun f := ‖toBCF f‖ + lipNorm (toBCF f)
  map_zero' := by
    simp only [toBCF_zero, norm_zero, zero_add]
    exact lipNorm_const 0
  add_le' f g := by
    obtain ⟨c₁, h₁⟩ := exists_lip f
    obtain ⟨c₂, h₂⟩ := exists_lip g
    have := lipNorm_add_le h₁ h₂
    simp only [toBCF_add]
    have hn := norm_add_le (toBCF f) (toBCF g)
    have hl : lipNorm (⇑(toBCF f + toBCF g)) ≤ lipNorm (toBCF f) + lipNorm (toBCF g) := this
    linarith
  neg' f := by
    simp only [toBCF_neg, norm_neg]
    congr 1
    exact lipNorm_neg (toBCF f)
  eq_zero_of_map_eq_zero' f h := by
    have h1 := norm_nonneg (toBCF f)
    have h2 := lipNorm_nonneg (toBCF f)
    have h3 : ‖toBCF f‖ = 0 := by
      have : ‖toBCF f‖ + lipNorm (toBCF f) = 0 := h
      linarith
    exact toBCF_injective (norm_eq_zero.1 h3)

noncomputable instance : NormedAddCommGroup (BoundedLipschitz D) :=
  sumNorm.toNormedAddCommGroup

/-- The norm of a bounded Lipschitz function is `‖f‖_∞ + ‖f‖_l`. -/
theorem norm_def (f : BoundedLipschitz D) : ‖f‖ = ‖toBCF f‖ + lipNorm (toBCF f) := rfl

theorem dist_def (f g : BoundedLipschitz D) :
    dist f g = ‖toBCF f - toBCF g‖ + lipNorm (toBCF f - toBCF g) := by
  rw [dist_eq_norm, norm_def, toBCF_sub]

noncomputable instance : NormedSpace ℝ (BoundedLipschitz D) where
  norm_smul_le a f := by
    obtain ⟨c, h⟩ := exists_lip f
    rw [norm_def, norm_def, toBCF_smul, norm_smul, Real.norm_eq_abs, mul_add]
    exact add_le_add le_rfl (lipNorm_smul_le h a)

/-- The sup norm is at most the norm. -/
theorem norm_toBCF_le (f : BoundedLipschitz D) : ‖toBCF f‖ ≤ ‖f‖ := by
  rw [norm_def]; linarith [lipNorm_nonneg (toBCF f)]

/-- The Lipschitz seminorm is at most the norm. -/
theorem lipNorm_le_norm (f : BoundedLipschitz D) : lipNorm (toBCF f) ≤ ‖f‖ := by
  rw [norm_def]; linarith [norm_nonneg (toBCF f)]

/-- **Problem 1.12.4** (p. 75): the bounded Lipschitz functions with the norm
`‖f‖_∞ + ‖f‖_l` form a Banach space. A Cauchy sequence converges uniformly to a bounded
continuous `g`; letting `m → ∞` in `|(fₙ − fₘ)(x) − (fₙ − fₘ)(y)| ≤ ε d(x, y)` shows that
`fₙ − g` is `ε`-Lipschitz, so `g` is Lipschitz and `fₙ → g` in the norm. -/
instance : CompleteSpace (BoundedLipschitz D) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq fun n => toBCF (u n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← toBCF_sub]
    exact (norm_toBCF_le _).trans_lt (by rw [← dist_eq_norm]; exact hN m hm n hn)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu'
  have hpt : ∀ x, Tendsto (fun n => toBCF (u n) x) atTop (𝓝 (g x)) := fun x =>
    ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto g).comp hg
  -- the key estimate
  have hkey : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, (∀ x, |toBCF (u n) x - g x| ≤ ε) ∧
      ∀ x y, |(toBCF (u n) x - g x) - (toBCF (u n) y - g y)| ≤ ε * dist x y := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn => ⟨fun x => ?_, fun x y => ?_⟩⟩
    · refine le_of_tendsto ((continuous_abs.tendsto _).comp
        (tendsto_const_nhds.sub (hpt x))) ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have h1 := (hN n hn m hm).le
      rw [dist_def] at h1
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (toBCF (u n) - toBCF (u m)) x
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h2
      simp only [Function.comp_apply]
      linarith [lipNorm_nonneg (⇑(toBCF (u n) - toBCF (u m)))]
    · have hlim : Tendsto (fun m => |(toBCF (u n) x - toBCF (u m) x) -
          (toBCF (u n) y - toBCF (u m) y)|) atTop
          (𝓝 |(toBCF (u n) x - g x) - (toBCF (u n) y - g y)|) :=
        (continuous_abs.tendsto _).comp
          ((tendsto_const_nhds.sub (hpt x)).sub (tendsto_const_nhds.sub (hpt y)))
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have h1 := (hN n hn m hm).le
      rw [dist_def] at h1
      obtain ⟨c, hc⟩ := exists_lip (u n - u m)
      rw [toBCF_sub] at hc
      have h2 := abs_sub_le_lipNorm_mul hc x y
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply] at h2
      calc _ ≤ lipNorm (⇑(toBCF (u n) - toBCF (u m))) * dist x y := h2
        _ ≤ ε * dist x y := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          linarith [norm_nonneg (toBCF (u n) - toBCF (u m))]
  have hglip : ∃ c, ∀ x y, |g x - g y| ≤ c * dist x y := by
    obtain ⟨N, hN⟩ := hkey 1 one_pos
    obtain ⟨c, hc⟩ := exists_lip (u N)
    refine ⟨c + 1, fun x y => ?_⟩
    have h1 := (hN N le_rfl).2 x y
    have h2 := hc x y
    calc |g x - g y| = |(toBCF (u N) x - toBCF (u N) y) -
          ((toBCF (u N) x - g x) - (toBCF (u N) y - g y))| := by ring_nf
      _ ≤ |toBCF (u N) x - toBCF (u N) y| +
          |(toBCF (u N) x - g x) - (toBCF (u N) y - g y)| := abs_sub _ _
      _ ≤ c * dist x y + 1 * dist x y := add_le_add h2 h1
      _ = (c + 1) * dist x y := by ring
  refine ⟨mk g hglip, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hkey (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hsup, hlip⟩ := hN n hn
  rw [dist_def, toBCF_mk]
  have h1 : ‖toBCF (u n) - g‖ ≤ ε / 3 :=
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => by
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, Real.norm_eq_abs]; exact hsup x
  have h2 : lipNorm (⇑(toBCF (u n) - g)) ≤ ε / 3 :=
    lipNorm_le (by positivity) fun x y => by
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]; exact hlip x y
  linarith

/-! ### The norm `‖f‖_∞ ∨ ‖f‖_l` -/

/-- The norm `‖f‖_∞ ∨ ‖f‖_l` of Problem 1.12.4 (p. 75), as an additive group norm. -/
noncomputable def blMaxNorm : AddGroupNorm (BoundedLipschitz D) where
  toFun f := max ‖toBCF f‖ (lipNorm (toBCF f))
  map_zero' := by
    simp only [toBCF_zero, norm_zero]
    rw [show (⇑(0 : D →ᵇ ℝ)) = fun _ => (0 : ℝ) from rfl, lipNorm_const, max_self]
  add_le' f g := by
    obtain ⟨c₁, h₁⟩ := exists_lip f
    obtain ⟨c₂, h₂⟩ := exists_lip g
    have hl : lipNorm (⇑(toBCF f + toBCF g)) ≤ lipNorm (toBCF f) + lipNorm (toBCF g) :=
      lipNorm_add_le h₁ h₂
    have hn := norm_add_le (toBCF f) (toBCF g)
    simp only [toBCF_add]
    refine max_le ?_ ?_
    · exact hn.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact hl.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  neg' f := by
    simp only [toBCF_neg, norm_neg]
    congr 1
    exact lipNorm_neg (toBCF f)
  eq_zero_of_map_eq_zero' f h := by
    have h3 : ‖toBCF f‖ = 0 := le_antisymm
      ((le_max_left _ _).trans (le_of_eq h)) (norm_nonneg _)
    exact toBCF_injective (norm_eq_zero.1 h3)

theorem blMaxNorm_apply (f : BoundedLipschitz D) :
    blMaxNorm f = max ‖toBCF f‖ (lipNorm (toBCF f)) := rfl

/-- `‖f‖_∞ ∨ ‖f‖_l` is homogeneous. -/
theorem blMaxNorm_smul (a : ℝ) (f : BoundedLipschitz D) :
    blMaxNorm (a • f) ≤ |a| * blMaxNorm f := by
  obtain ⟨c, h⟩ := exists_lip f
  rw [blMaxNorm_apply, blMaxNorm_apply, toBCF_smul, norm_smul, Real.norm_eq_abs,
    mul_max_of_nonneg _ _ (abs_nonneg a)]
  exact max_le_max le_rfl (lipNorm_smul_le h a)

/-- **The two norms are equivalent** (Problem 1.12.4, p. 75), first inequality. -/
theorem blMaxNorm_le_norm (f : BoundedLipschitz D) : blMaxNorm f ≤ ‖f‖ :=
  max_le (norm_toBCF_le f) (lipNorm_le_norm f)

/-- **The two norms are equivalent** (Problem 1.12.4, p. 75), second inequality. -/
theorem norm_le_two_mul_blMaxNorm (f : BoundedLipschitz D) : ‖f‖ ≤ 2 * blMaxNorm f := by
  rw [norm_def, blMaxNorm_apply, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- **Completeness for `‖·‖_∞ ∨ ‖·‖_l`** (Problem 1.12.4, p. 75): a sequence that is Cauchy for
`‖·‖_∞ ∨ ‖·‖_l` converges for it. -/
theorem exists_tendsto_blMaxNorm_of_cauchy (u : ℕ → BoundedLipschitz D)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, blMaxNorm (u m - u n) < ε) :
    ∃ g, Tendsto (fun n => blMaxNorm (u n - g)) atTop (𝓝 0) := by
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    linarith [norm_le_two_mul_blMaxNorm (u m - u n), hN m hm n hn]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, squeeze_zero (fun n => apply_nonneg _ _) (fun n => blMaxNorm_le_norm _) ?_⟩
  simpa [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.1 hg)

/-- The closed balls of `‖·‖_∞ ∨ ‖·‖_l` are the classes of functions bounded by `c` and
`c`-Lipschitz; for `c = 1` this is the class `BL₁` of §1.12 (p. 73). -/
theorem blMaxNorm_le_iff (f : BoundedLipschitz D) {c : ℝ} (hc : 0 ≤ c) :
    blMaxNorm f ≤ c ↔ (∀ x, |toBCF f x| ≤ c) ∧ ∀ x y, |toBCF f x - toBCF f y| ≤ c * dist x y := by
  obtain ⟨c', h'⟩ := exists_lip f
  rw [blMaxNorm_apply, max_le_iff, BoundedContinuousFunction.norm_le hc]
  simp only [Real.norm_eq_abs]
  refine and_congr Iff.rfl ⟨fun h x y => ?_, lipNorm_le hc⟩
  exact (abs_sub_le_lipNorm_mul h' x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)

/-- Non-vacuity: on a nonempty `D` the space is nontrivial (it contains the constant `1`, of
norm `1`). -/
theorem norm_const_one [Nonempty D] :
    ‖mk (BoundedContinuousFunction.const D (1 : ℝ)) ⟨0, fun x y => by simp⟩‖ = 1 := by
  rw [norm_def, toBCF_mk, BoundedContinuousFunction.norm_const_eq, norm_one]
  rw [show (⇑(BoundedContinuousFunction.const D (1 : ℝ))) = fun _ => (1 : ℝ) from rfl,
    lipNorm_const, add_zero]

end BoundedLipschitz

end Space

/-- **A slip in the wording of Problem 1.12.4** (p. 75): the problem speaks of "the set of all
Lipschitz functions", but `‖f‖_∞` is infinite for an unbounded Lipschitz function; this is the
witness, the identity of `ℝ`, on which `‖·‖_∞ + ‖·‖_l` and `‖·‖_∞ ∨ ‖·‖_l` are not finite. The
footnote on p. 72 defines `BL(D)` with `‖·‖_∞ ∨ ‖·‖_l`, and for bounded `D` the statement is
correct as written. The statement holds for the bounded Lipschitz functions
(`BoundedLipschitz`). -/
theorem not_bounded_id_real : LipschitzWith 1 (id : ℝ → ℝ) ∧ ¬ ∃ C, ∀ x : ℝ, |id x| ≤ C := by
  refine ⟨LipschitzWith.id, fun ⟨C, hC⟩ => ?_⟩
  have := hC (|C| + 1)
  simp only [id] at this
  rw [abs_of_pos (by positivity)] at this
  linarith [le_abs_self C]

end EmpiricalProcess
