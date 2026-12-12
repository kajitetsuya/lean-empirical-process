/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Basic
import EmpiricalProcess.Donsker.Reduction
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bracketing numbers, bracketing integrals and the Bernstein "norm"

van der Vaart and Wellner (2023), §2.14, p. 338: the Bernstein "norm"
`‖f‖_{P,B} = (2 P(e^{|f|} − 1 − |f|))^{1/2}` and the nonstandardized bracketing integral
`J̃_[](δ, 𝓕, ‖·‖) = ∫₀^δ √(1 + log N_[](ε, 𝓕, ‖·‖)) dε`. Bracketing numbers are defined in §2.1.1
(Definition 2.1.6, p. 132). Brackets have size `< ε`, as there; Theorem 2.14.18′ assumes
`‖f‖_{P,B} ≤ δ`.

Bracketing numbers are generic in the bracketing structure: `adm l u` says which pairs `[l, u]`
are admissible brackets and `size l u` measures them. A finite cover by admissible brackets of
size `< ε` is `IsBracketCover`; `bracketingNumber` is the least size of such a cover, `⊤` when
none exists. Entropies and integrals take values in `[0, ∞]`.

For the Bernstein "norm" (`bBracketingIntegral`) the admissible brackets are pairs of measurable
functions of finite Bernstein "norm" with size `‖u − l‖_{P,B}`. Requiring measurable endpoints
can only enlarge bracketing numbers, so bounds stated in terms of `bBracketingIntegral` are no
stronger than the book's.

The file also defines `empProcSup P 𝓕 x = sup_{f ∈ 𝓕} |𝔾ₙ f|` (in `[0, ∞]`, `0` for an empty
class), with `𝔾ₙ = empProc` the empirical process `√n (ℙₙ − P)`, and proves linearity and a
deterministic bound for `empProc`.

## Main declarations

* `IsBracketCover`, `bracketingNumber`, `entropyIntegrand`, `bracketingIntegral`.
* `bernsteinKernel`, `bernsteinFunSq`, `bernsteinFun`, `BernsteinAdmissible`,
  `bernsteinBracketSize`, `bBracketingIntegral`.
* `empProcSup`; `empProc_eq_sqrt_mul`, `empProc_add`, `empProc_finset_sum`,
  `abs_empProc_le_of_bounded`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Finset
open scoped ENNReal NNReal

/-! ### Brackets, bracketing numbers and the nonstandardized bracketing integral -/

section Bracketing

variable {𝒳 : Type*} {β : Type*} [Preorder β]

/-- A finite family of brackets, each admissible and of size below `ε`, covers `F` pointwise.
Bracket endpoints need not belong to `F`. -/
def IsBracketCover (adm : (𝒳 → β) → (𝒳 → β) → Prop)
    (size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞) (ε : ℝ≥0∞) (F : Set (𝒳 → β))
    {n : ℕ} (b : Fin n → (𝒳 → β) × (𝒳 → β)) : Prop :=
  (∀ i, adm (b i).1 (b i).2 ∧ (b i).1 ≤ (b i).2 ∧ size (b i).1 (b i).2 < ε) ∧
    ∀ f ∈ F, ∃ i, (b i).1 ≤ f ∧ f ≤ (b i).2

/-- The bracketing number `N_[](ε, F)` (van der Vaart and Wellner 2023, Definition 2.1.6,
p. 132): the least size of a bracket cover, and `⊤` when no finite cover exists. The empty class
has bracketing number `0`. -/
noncomputable def bracketingNumber (adm : (𝒳 → β) → (𝒳 → β) → Prop)
    (size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞) (ε : ℝ≥0∞) (F : Set (𝒳 → β)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ b : Fin n → (𝒳 → β) × (𝒳 → β), IsBracketCover adm size ε F b), (n : ℕ∞)

/-- The integrand `√(1 + log N)`. An infinite bracketing number gives `⊤`. `Real.log 0 = 0`,
so the empty class (`N = 0`) has integrand `1`, the same as a single bracket. -/
noncomputable def entropyIntegrand (N : ℕ∞) : ℝ≥0∞ :=
  if N = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt (1 + Real.log (N.toNat : ℝ)))

/-- The nonstandardized bracketing integral `J̃_[](δ, F) = ∫₀^δ √(1 + log N_[](ε, F)) dε`
(van der Vaart and Wellner 2023, p. 338), in extended values. The bracketing number is antitone
in `ε` and `entropyIntegrand` is monotone, so the integrand is antitone, hence measurable. -/
noncomputable def bracketingIntegral (adm : (𝒳 → β) → (𝒳 → β) → Prop)
    (size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞) (δ : ℝ) (F : Set (𝒳 → β)) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc 0 δ, entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal ε) F)

variable {adm : (𝒳 → β) → (𝒳 → β) → Prop} {size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞}

theorem bracketingNumber_mono_set {ε : ℝ≥0∞} {F G : Set (𝒳 → β)} (h : F ⊆ G) :
    bracketingNumber adm size ε F ≤ bracketingNumber adm size ε G :=
  le_iInf₂ fun n ⟨b, hb⟩ ↦ iInf₂_le_of_le n ⟨b, hb.1, fun f hf ↦ hb.2 f (h hf)⟩ le_rfl

theorem bracketingNumber_antitone_radius {ε ε' : ℝ≥0∞} {F : Set (𝒳 → β)} (h : ε ≤ ε') :
    bracketingNumber adm size ε' F ≤ bracketingNumber adm size ε F :=
  le_iInf₂ fun n ⟨b, hb⟩ ↦ iInf₂_le_of_le n
    ⟨b, fun i ↦ ⟨(hb.1 i).1, (hb.1 i).2.1, (hb.1 i).2.2.trans_le h⟩, hb.2⟩ le_rfl

/-- A finite bracketing number is attained: there is a cover with exactly that many brackets. -/
theorem exists_cover_of_bracketingNumber_ne_top {ε : ℝ≥0∞} {F : Set (𝒳 → β)}
    (h : bracketingNumber adm size ε F ≠ ⊤) :
    ∃ b : Fin (bracketingNumber adm size ε F).toNat → (𝒳 → β) × (𝒳 → β),
      IsBracketCover adm size ε F b := by
  classical
  have hS : ∃ n : ℕ, ∃ b : Fin n → (𝒳 → β) × (𝒳 → β), IsBracketCover adm size ε F b := by
    by_contra hne
    push Not at hne
    apply h
    refine le_antisymm le_top (le_iInf₂ fun n hn ↦ ?_)
    obtain ⟨b, hb⟩ := hn
    exact absurd hb (hne n b)
  have heq : bracketingNumber adm size ε F = (Nat.find hS : ℕ∞) := by
    refine le_antisymm (iInf₂_le (Nat.find hS) (Nat.find_spec hS)) (le_iInf₂ fun n hn ↦ ?_)
    exact Nat.cast_le.mpr (Nat.find_min' hS hn)
  rw [heq, ENat.toNat_natCast]
  exact Nat.find_spec hS

theorem entropyIntegrand_mono {N N' : ℕ∞} (h : N ≤ N') :
    entropyIntegrand N ≤ entropyIntegrand N' := by
  by_cases hN' : N' = ⊤
  · simp [entropyIntegrand, hN']
  have hN : N ≠ ⊤ := ne_top_of_le_ne_top hN' h
  have hle : N.toNat ≤ N'.toNat := ENat.toNat_le_toNat h hN'
  have hlog : Real.log (N.toNat : ℝ) ≤ Real.log (N'.toNat : ℝ) := by
    rcases Nat.eq_zero_or_pos N.toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
  simp only [entropyIntegrand, hN, hN', ite_false]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))

theorem one_le_entropyIntegrand (N : ℕ∞) : 1 ≤ entropyIntegrand N := by
  by_cases hN : N = ⊤
  · simp [entropyIntegrand, hN]
  simp only [entropyIntegrand, hN, ite_false]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (Real.one_le_sqrt.mpr (by linarith [Real.log_natCast_nonneg N.toNat]))

/-- The integrand of a bracketing integral is antitone in the radius, hence measurable. -/
theorem antitone_entropyIntegrand_bracketingNumber (F : Set (𝒳 → β)) :
    Antitone fun ε : ℝ ↦ entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal ε) F) :=
  fun _ _ h ↦ entropyIntegrand_mono
    (bracketingNumber_antitone_radius (ENNReal.ofReal_le_ofReal h))

theorem bracketingIntegral_mono_set {δ : ℝ} {F G : Set (𝒳 → β)} (h : F ⊆ G) :
    bracketingIntegral adm size δ F ≤ bracketingIntegral adm size δ G :=
  lintegral_mono fun _ ↦ entropyIntegrand_mono (bracketingNumber_mono_set h)

theorem bracketingIntegral_mono_radius {δ δ' : ℝ} (F : Set (𝒳 → β)) (h : δ ≤ δ') :
    bracketingIntegral adm size δ F ≤ bracketingIntegral adm size δ' F :=
  lintegral_mono_set (Ioc_subset_Ioc_right h)

/-- `δ ≤ J̃(δ, F)`, since the integrand is at least one. -/
theorem ofReal_le_bracketingIntegral (δ : ℝ) (F : Set (𝒳 → β)) :
    ENNReal.ofReal δ ≤ bracketingIntegral adm size δ F := by
  calc ENNReal.ofReal δ = ∫⁻ _ in Ioc (0 : ℝ) δ, 1 := by simp [Real.volume_Ioc]
    _ ≤ bracketingIntegral adm size δ F := lintegral_mono fun _ ↦ one_le_entropyIntegrand _

end Bracketing

/-! ### The Bernstein "norm" -/

/-- The nonnegative Bernstein kernel `2 (e^{|δ l|} − 1 − |δ l|)`, including its factor `2`. -/
noncomputable def bernsteinKernel (δ l : ℝ) : ℝ :=
  2 * (Real.exp (|δ * l|) - 1 - |δ * l|)

theorem bernsteinKernel_nonneg (δ l : ℝ) : 0 ≤ bernsteinKernel δ l := by
  have h := Real.add_one_le_exp (|δ * l|)
  dsimp [bernsteinKernel]
  linarith

section Bernstein

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `‖f‖²_{P,B} = 2 P(e^{|f|} − 1 − |f|)` (van der Vaart and Wellner 2023, p. 338). Not a norm:
neither homogeneous nor subadditive. -/
noncomputable def bernsteinFunSq (P : Measure 𝒳) (f : 𝒳 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (bernsteinKernel 1 (f x)) ∂P

/-- The Bernstein "norm" `‖f‖_{P,B}` (p. 338), the nonnegative square root of
`bernsteinFunSq`. -/
noncomputable def bernsteinFun (P : Measure 𝒳) (f : 𝒳 → ℝ) : ℝ≥0∞ :=
  bernsteinFunSq P f ^ (1 / 2 : ℝ)

/-- Bernstein brackets: measurable endpoints of finite Bernstein "norm". -/
def BernsteinAdmissible (P : Measure 𝒳) (l u : 𝒳 → ℝ) : Prop :=
  Measurable l ∧ Measurable u ∧ bernsteinFun P l < ∞ ∧ bernsteinFun P u < ∞

/-- Bracket size `‖u − l‖_{P,B}`. -/
noncomputable def bernsteinBracketSize (P : Measure 𝒳) (l u : 𝒳 → ℝ) : ℝ≥0∞ :=
  bernsteinFun P (u - l)

/-- `J̃_[](δ, F, ‖·‖_{P,B})` (van der Vaart and Wellner 2023, p. 338). -/
noncomputable def bBracketingIntegral (P : Measure 𝒳) (δ : ℝ) (F : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  bracketingIntegral (BernsteinAdmissible P) (bernsteinBracketSize P) δ F

/-- `‖f‖_B ≤ δ ↔ ‖f‖²_B ≤ δ²` for `δ ≥ 0`. -/
theorem bernsteinFun_le_ofReal_iff (P : Measure 𝒳) (f : 𝒳 → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    bernsteinFun P f ≤ ENNReal.ofReal δ ↔ bernsteinFunSq P f ≤ ENNReal.ofReal (δ ^ 2) := by
  unfold bernsteinFun
  rw [show ENNReal.ofReal δ = (ENNReal.ofReal (δ ^ 2)) ^ (1 / 2 : ℝ) by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hδ]]
  exact ENNReal.rpow_le_rpow_iff (by norm_num)

/-- `‖f‖_B < ε ↔ ‖f‖²_B < ε²` for `ε ≥ 0`. -/
theorem bernsteinFun_lt_ofReal_iff (P : Measure 𝒳) (f : 𝒳 → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    bernsteinFun P f < ENNReal.ofReal ε ↔ bernsteinFunSq P f < ENNReal.ofReal (ε ^ 2) := by
  unfold bernsteinFun
  rw [show ENNReal.ofReal ε = (ENNReal.ofReal (ε ^ 2)) ^ (1 / 2 : ℝ) by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hε]]
  exact ENNReal.rpow_lt_rpow_iff (by norm_num)

end Bernstein

/-! ### The supremum of the empirical process -/

section EmpProc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) {n : ℕ}

/-- `‖𝔾ₙ‖_F = sup_{f ∈ F} |𝔾ₙ f|` at the sample `x`, in extended values; `0` for an empty class.
`𝔾ₙ = √n (ℙₙ − P)` is `empProc`. -/
noncomputable def empProcSup (P : Measure 𝒳) {n : ℕ} (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) :
    ℝ≥0∞ :=
  ⨆ f ∈ F, ENNReal.ofReal |empProc P f x|

/-- `𝔾ₙ f = √n (ℙₙ f − P f)`. -/
theorem empProc_eq_sqrt_mul (f : 𝒳 → ℝ) (x : Fin n → 𝒳) :
    empProc P f x = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, f (x i) - ∫ y, f y ∂P) := by
  unfold empProc
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  have h1 : (Real.sqrt n)⁻¹ * n = Real.sqrt n := by
    rw [inv_mul_eq_div, Real.div_sqrt]
  have h2 : (Real.sqrt n)⁻¹ = Real.sqrt n * (n : ℝ)⁻¹ :=
    calc (Real.sqrt n)⁻¹ = (Real.sqrt n)⁻¹ * n * (n : ℝ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
      _ = Real.sqrt n * (n : ℝ)⁻¹ := by rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  calc (Real.sqrt n)⁻¹ * (∑ i, f (x i) - n * ∫ z, f z ∂P)
      = (Real.sqrt n)⁻¹ * ∑ i, f (x i) - ((Real.sqrt n)⁻¹ * n) * ∫ z, f z ∂P := by ring
    _ = Real.sqrt n * (n : ℝ)⁻¹ * ∑ i, f (x i) - Real.sqrt n * ∫ z, f z ∂P := by
        rw [h1, ← h2]
    _ = _ := by ring

theorem empProc_add {g h : 𝒳 → ℝ} (hg : Integrable g P) (hh : Integrable h P)
    (x : Fin n → 𝒳) : empProc P (g + h) x = empProc P g x + empProc P h x := by
  simp only [empProc, Pi.add_apply, integral_add hg hh, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem empProc_zero (x : Fin n → 𝒳) : empProc P (0 : 𝒳 → ℝ) x = 0 := by
  simp [empProc]

theorem empProc_finset_sum {ι : Type*} (s : Finset ι) {g : ι → 𝒳 → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) (x : Fin n → 𝒳) :
    empProc P (∑ i ∈ s, g i) x = ∑ i ∈ s, empProc P (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [empProc_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      empProc_add P (hg a (mem_insert_self a s))
        (integrable_finsetSum' s fun i hi ↦ hg i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (mem_insert_of_mem hi)]

/-- Equal functions have equal empirical processes. -/
theorem empProc_congr {g h : 𝒳 → ℝ} (hgh : g = h) (x : Fin n → 𝒳) :
    empProc P g x = empProc P h x := by rw [hgh]

/-- A function bounded by `c` has `|𝔾ₙ g| ≤ 2 √n c` at every sample point. -/
theorem abs_empProc_le_of_bounded [IsProbabilityMeasure P] {g : 𝒳 → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hgc : ∀ y, |g y| ≤ c) (x : Fin n → 𝒳) :
    |empProc P g x| ≤ 2 * Real.sqrt n * c := by
  have hmean : |(n : ℝ)⁻¹ * ∑ i, g (x i)| ≤ c := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simpa using hc
    have hn : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [abs_mul, abs_inv, Nat.abs_cast]
    calc (n : ℝ)⁻¹ * |∑ i, g (x i)| ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, c := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hgc (x i))
      _ = c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hint : |∫ y, g y ∂P| ≤ c := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := g) (C := c)
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hgc y)
    simpa [Real.norm_eq_abs] using this
  rw [empProc_eq_sqrt_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt n * |(n : ℝ)⁻¹ * ∑ i, g (x i) - ∫ y, g y ∂P|
      ≤ Real.sqrt n * (c + c) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add hmean hint)
    _ = 2 * Real.sqrt n * c := by ring

end EmpProc

end EmpiricalProcess
