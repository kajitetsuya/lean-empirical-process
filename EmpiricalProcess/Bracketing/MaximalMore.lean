/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.L2Bounded

/-!
# Bracketing maximal inequalities: general bounds and standardized forms

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14.2,
Theorems 2.14.17, 2.14.17′ and 2.14.18 (p. 338).

## Main results

* `outerLIntegral_empProcSup_le_l2Bracketing_of_abs_le`: **Theorem 2.14.17′** (p. 338) for a
  general uniform bound `M`: if `|f| ≤ M` and `‖f‖_{P,2} ≤ δ` on the class, then
  `E* ‖𝔾ₙ‖_𝓕 ≤ 120 J̃ (1 + 2 M J̃ / (δ² √n))`, `J̃ = J̃_[](δ, 𝓕, L₂(P))`. The library's earlier
  `outerLIntegral_empProcSup_le_l2Bracketing_of_bounded` is the case `M = 1/2`.
* `stdBracketingIntegral`: the standardized bracketing integral
  `J_[](δ, 𝓕 | F, ‖·‖) = ∫₀^δ √(1 + log N_[](ε ‖F‖, 𝓕, ‖·‖)) dε` (p. 337), and
  `bracketingIntegral_mul_eq`: `J̃_[](r δ) = r J_[](δ | F)` for `r = ‖F‖ > 0`.
* `outerLIntegral_empProcSup_le_l2Bracketing_std`: **Theorem 2.14.17** (p. 338): if `|f| ≤ 1`
  and `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` on the class, then
  `E* ‖𝔾ₙ‖_𝓕 ≤ 120 J (1 + 2 J / (δ² √n ‖F‖_{P,2})) ‖F‖_{P,2}`, `J = J_[](δ, 𝓕 | F, L₂(P))`.
* `outerLIntegral_empProcSup_le_bracketing_std`: **Theorem 2.14.18** (p. 338): if
  `‖f‖_{P,B} ≤ δ ‖F‖_{P,B}` on the class, then
  `E* ‖𝔾ₙ‖_𝓕 ≤ 80 J (1 + J / (δ² √n ‖F‖_{P,B})) ‖F‖_{P,B}`, `J = J_[](δ, 𝓕 | F, ‖·‖_{P,B})`.

## Conventions (the library's own)

* The constants `120` and `80` are the library's (the book's `≲` are unspecified); they come
  from the library's Theorem 2.14.18′ (p. 339; `outerLIntegral_empProcSup_le_bracketing_of_le`,
  constant
  `80`) and its `L₂(P)` form for classes bounded by `1/2` (constant `120`).
* Theorems 2.14.17 and 2.14.18 are the nonstandardized Theorems 2.14.17′ and 2.14.18′ after the
  change of variables `ε = u ‖F‖` (p. 338). The book defines `J_[](δ, 𝓕 | F)` for an envelope
  `F` (p. 337); the change of variables uses only `0 < ‖F‖ < ∞`, so here `F` need not be an
  envelope. The book
  states 2.14.17 with `P f² < δ² P F²`; here `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}`, which is weaker.
* `‖f‖_∞ ≤ M` is formalized pointwise (`∀ x, |f x| ≤ M`); in Theorem 2.14.17′ the book's
  `P f² < δ²` is relaxed to `‖f‖_{P,2} ≤ δ`.
* General `M` in Theorem 2.14.17′ is reduced to `M = 1/2` by scaling the class by `1/(2M)`;
  bracketing numbers scale accordingly (`l2BracketingNumber_smul_image_le`).
* Bracket endpoints are measurable (and in `L₂(P)`, resp. of finite Bernstein "norm"), which can
  only enlarge bracketing numbers.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Scaling a class -/

/-- Scaling a class by `a > 0` scales its `L₂(P)` bracketing numbers: if `a ε' ≤ ε`, then
`N_[](ε, a 𝓕, L₂(P)) ≤ N_[](ε', 𝓕, L₂(P))`. -/
theorem l2BracketingNumber_smul_image_le (P : Measure 𝒳) {a : ℝ} (ha : 0 < a)
    {ε ε' : ℝ≥0∞} (hε : ENNReal.ofReal a * ε' ≤ ε) (𝓕 : Set (𝒳 → ℝ)) :
    l2BracketingNumber P ε ((fun f => a • f) '' 𝓕) ≤ l2BracketingNumber P ε' 𝓕 := by
  unfold l2BracketingNumber bracketingNumber
  refine le_iInf fun m => le_iInf fun ⟨b, hb⟩ => iInf₂_le_of_le m ?_ le_rfl
  refine ⟨fun i => (a • (b i).1, a • (b i).2), fun i => ?_, ?_⟩
  · obtain ⟨⟨hl, hu, hl2, hu2⟩, hlu, hsize⟩ := hb.1 i
    refine ⟨⟨hl.const_smul a, hu.const_smul a, hl2.const_smul a, hu2.const_smul a⟩,
      fun x => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hlu x) ha.le
    · simp only [l2BracketSize] at hsize ⊢
      rw [← smul_sub, eLpNorm_const_smul, Real.enorm_eq_ofReal ha.le]
      calc ENNReal.ofReal a * eLpNorm ((b i).2 - (b i).1) 2 P < ENNReal.ofReal a * ε' := by
            rw [mul_comm (ENNReal.ofReal a), mul_comm (ENNReal.ofReal a)]
            exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top
              hsize
        _ ≤ ε := hε
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨i, hl, hu⟩ := hb.2 f hf
    refine ⟨i, fun x => ?_, fun x => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hl x) ha.le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hu x) ha.le

/-- `J̃_[](δ / c, c⁻¹ 𝓕, L₂(P)) ≤ c⁻¹ J̃_[](δ, 𝓕, L₂(P))` for `c > 0`. -/
theorem l2BracketingIntegral_inv_smul_image_le (P : Measure 𝒳) {c : ℝ} (hc : 0 < c) (δ : ℝ)
    (𝓕 : Set (𝒳 → ℝ)) :
    l2BracketingIntegral P (δ / c) ((fun f => c⁻¹ • f) '' 𝓕) ≤
      ENNReal.ofReal c⁻¹ * l2BracketingIntegral P δ 𝓕 := by
  set g : ℝ → ℝ≥0∞ := fun ε => entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal ε) 𝓕)
  have hJ : l2BracketingIntegral P δ 𝓕 = ENNReal.ofReal c * ∫⁻ s in Ioc 0 (δ / c), g (c * s) := by
    rw [← setLIntegral_Ioc_mul g hc, mul_div_cancel₀ δ hc.ne']
    rfl
  rw [hJ, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]
  unfold l2BracketingIntegral bracketingIntegral
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => entropyIntegrand_mono ?_
  refine l2BracketingNumber_smul_image_le P (inv_pos.2 hc) (le_of_eq ?_) 𝓕
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- `‖𝔾ₙ‖_𝓕 = c ‖𝔾ₙ‖_{c⁻¹ 𝓕}` for `c > 0`. -/
theorem empProcSup_eq_mul_inv_smul_image (P : Measure 𝒳) {c : ℝ} (hc : 0 < c)
    (𝓕 : Set (𝒳 → ℝ)) {n : ℕ} (x : Fin n → 𝒳) :
    empProcSup P 𝓕 x = ENNReal.ofReal c * empProcSup P ((fun f => c⁻¹ • f) '' 𝓕) x := by
  simp only [empProcSup, iSup_image, ENNReal.mul_iSup]
  refine iSup_congr fun f => iSup_congr fun _ => ?_
  rw [← ENNReal.ofReal_mul hc.le, ← abs_of_pos hc, ← abs_mul, abs_of_pos hc]
  congr 2
  simp only [empProc, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  simp_rw [← mul_sub]
  rw [← Finset.mul_sum, mul_left_comm, mul_inv_cancel_left₀ hc.ne']

/-! ### Theorem 2.14.17′ with a general bound `M` -/

/-- **Theorem 2.14.17′** (van der Vaart and Wellner 2023, p. 338), with explicit constant `120`
(the library's): if every `f ∈ 𝓕` is measurable with `|f| ≤ M` and `‖f‖_{P,2} ≤ δ`, then
`E* ‖𝔾ₙ‖_𝓕 ≤ 120 J̃ (1 + 2 M J̃ / (δ² √n))`, `J̃ = J̃_[](δ, 𝓕, L₂(P))`.
The book's `‖f‖_∞ ≤ M` is formalized pointwise (`∀ x, |f x| ≤ M`), and its `P f² < δ²` is
relaxed to `‖f‖_{P,2} ≤ δ`. The book's bound is `J̃ (1 + J̃ M / (δ² √n))` up to a universal
constant; the case `M = 1/2` is
`outerLIntegral_empProcSup_le_l2Bracketing_of_bounded`, from which this follows by scaling the
class by `1/(2M)`. -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_of_abs_le (P : Measure 𝒳)
    [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) {n : ℕ} {δ M : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hM : 0 < M)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ M) ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕) ≤
      ((120 : ℝ≥0) : ℝ≥0∞) * l2BracketingIntegral P δ 𝓕 *
        (1 + 2 * ENNReal.ofReal M * l2BracketingIntegral P δ 𝓕 /
          ENNReal.ofReal (δ ^ 2 * Real.sqrt n)) := by
  set J := l2BracketingIntegral P δ 𝓕 with hJdef
  by_cases hJ : J = ⊤
  · rw [hJ, ENNReal.mul_top (by norm_num), ENNReal.top_mul
      (lt_of_lt_of_le zero_lt_one le_self_add).ne']
    exact le_top
  set c := 2 * M with hcdef
  have hc : 0 < c := by positivity
  set H := (fun f => c⁻¹ • f) '' 𝓕 with hHdef
  have hH : ∀ h ∈ H, Measurable h ∧ (∀ x, |h x| ≤ 1 / 2) ∧
      eLpNorm h 2 P ≤ ENNReal.ofReal (δ / c) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hm, hb, h2⟩ := h𝓕 f hf
    refine ⟨hm.const_smul _, fun x => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc]
      rw [inv_mul_le_iff₀ hc, hcdef]
      linarith [hb x]
    · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hc.le), div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
      gcongr
  have hmax := outerLIntegral_empProcSup_le_l2Bracketing_of_bounded P H hn (div_pos hδ hc) hH
  have hJH := l2BracketingIntegral_inv_smul_image_le P hc δ 𝓕
  rw [← hJdef] at hJH
  set j := J.toReal with hjdef
  have hj : 0 ≤ j := ENNReal.toReal_nonneg
  have hJj : J = ENNReal.ofReal j := (ENNReal.ofReal_toReal hJ).symm
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hD : 0 < (δ / c) ^ 2 * Real.sqrt n := by positivity
  calc outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕)
      = outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
          (fun x => ENNReal.ofReal c * empProcSup P H x) := by
        congr 1
        funext x
        exact empProcSup_eq_mul_inv_smul_image P hc 𝓕 x
    _ ≤ ENNReal.ofReal c * outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P H) :=
        outerLIntegral_const_mul_le _ _
    _ ≤ ENNReal.ofReal c * (((120 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal c⁻¹ * J) *
          (1 + ENNReal.ofReal c⁻¹ * J / ENNReal.ofReal ((δ / c) ^ 2 * Real.sqrt n))) := by
        gcongr
        exact hmax.trans (by gcongr)
    _ = ENNReal.ofReal (120 * j * (1 + 2 * M * j / (δ ^ 2 * Real.sqrt n))) := by
        rw [hJj, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le),
          ← ENNReal.ofReal_div_of_pos hD, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity),
          show ((120 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 120 by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hc.le]
        congr 1
        rw [hcdef]
        field_simp
    _ = _ := by
        rw [hJj, show ((120 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 120 by simp,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

/-! ### Standardized bracketing integrals -/

/-- The standardized bracketing integral `J_[](δ, 𝓕 | F, ‖·‖) = ∫₀^δ √(1 + log N_[](ε ‖F‖, 𝓕,
‖·‖)) dε` (van der Vaart and Wellner 2023, p. 337), for a bracketing structure `adm, size` and
the value `r = ‖F‖` of the norm of the envelope. -/
noncomputable def stdBracketingIntegral {β : Type*} [Preorder β]
    (adm : (𝒳 → β) → (𝒳 → β) → Prop) (size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞) (r δ : ℝ)
    (𝓕 : Set (𝒳 → β)) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc 0 δ, entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal (ε * r)) 𝓕)

omit [MeasurableSpace 𝒳] in
/-- The change of variables `ε = u ‖F‖` (p. 338): `J̃_[](r δ, 𝓕) = r J_[](δ, 𝓕 | F)` for
`r = ‖F‖ > 0`. -/
theorem bracketingIntegral_mul_eq {β : Type*} [Preorder β]
    (adm : (𝒳 → β) → (𝒳 → β) → Prop) (size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    (δ : ℝ) (𝓕 : Set (𝒳 → β)) :
    bracketingIntegral adm size (r * δ) 𝓕 =
      ENNReal.ofReal r * stdBracketingIntegral adm size r δ 𝓕 := by
  unfold bracketingIntegral stdBracketingIntegral
  rw [setLIntegral_Ioc_mul (fun ε => entropyIntegrand (bracketingNumber adm size
    (ENNReal.ofReal ε) 𝓕)) hr δ]
  simp_rw [mul_comm r]

/-- The algebra of the standardization: with `R = ‖F‖ ∈ (0, ∞)`,
`K (R J) (1 + a (R J) / (R R X)) = K J (1 + a J / (X R)) R`. -/
theorem mul_mul_one_add_div_std (K a J R X : ℝ≥0∞) (hR0 : R ≠ 0) (hRt : R ≠ ⊤) :
    K * (R * J) * (1 + a * (R * J) / (R * R * X)) = K * J * (1 + a * J / (X * R)) * R := by
  have h : a * (R * J) / (R * R * X) = a * J / (X * R) := by
    rw [show a * (R * J) = a * J * R by ring, show R * R * X = X * R * R by ring,
      ENNReal.mul_div_mul_right _ _ hR0 hRt]
  rw [h]
  ring

/-- `(r δ)² √n = r · r · δ² √n` in `[0, ∞]`. -/
theorem ofReal_mul_sq_mul_sqrt {r δ s : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal ((r * δ) ^ 2 * s) =
      ENNReal.ofReal r * ENNReal.ofReal r * ENNReal.ofReal (δ ^ 2 * s) := by
  rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Theorem 2.14.18** (van der Vaart and Wellner 2023, p. 338), with explicit constant `80`
(the library's): if every `f ∈ 𝓕` is measurable with `‖f‖_{P,B} ≤ δ ‖F‖_{P,B}`, where
`0 < ‖F‖_{P,B} < ∞`, then
`E* ‖𝔾ₙ‖_𝓕 ≤ 80 J (1 + J / (δ² √n ‖F‖_{P,B})) ‖F‖_{P,B}`, `J = J_[](δ, 𝓕 | F, ‖·‖_{P,B})`.
This is Theorem 2.14.18′ (`outerLIntegral_empProcSup_le_bracketing_of_le`) at radius
`δ ‖F‖_{P,B}` after the change of variables of p. 338 (`bracketingIntegral_mul_eq`). The book
defines `J_[](δ, 𝓕 | F)` for an envelope `F` (p. 337); the change of variables uses only
`0 < ‖F‖ < ∞`, so here `F` need not be an envelope. -/
theorem outerLIntegral_empProcSup_le_bracketing_std (P : Measure 𝒳) [IsProbabilityMeasure P]
    (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hF0 : bernsteinFun P F ≠ 0) (hFt : bernsteinFun P F ≠ ⊤)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal δ * bernsteinFun P F) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕) ≤
      ((80 : ℝ≥0) : ℝ≥0∞) *
        stdBracketingIntegral (BernsteinAdmissible P) (bernsteinBracketSize P)
          (bernsteinFun P F).toReal δ 𝓕 *
        (1 + stdBracketingIntegral (BernsteinAdmissible P) (bernsteinBracketSize P)
          (bernsteinFun P F).toReal δ 𝓕 /
          (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * bernsteinFun P F)) * bernsteinFun P F := by
  set r := (bernsteinFun P F).toReal with hrdef
  have hr : 0 < r := ENNReal.toReal_pos hF0 hFt
  have hRr : bernsteinFun P F = ENNReal.ofReal r := (ENNReal.ofReal_toReal hFt).symm
  have h𝓕' : ∀ f ∈ 𝓕, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal (r * δ) := by
    intro f hf
    refine ⟨(h𝓕 f hf).1, (h𝓕 f hf).2.trans (le_of_eq ?_)⟩
    rw [hRr, ← ENNReal.ofReal_mul hδ.le, mul_comm]
  have h := outerLIntegral_empProcSup_le_bracketing_of_le P 𝓕 hn (mul_pos hr hδ) h𝓕'
  rw [bBracketingIntegral, bracketingIntegral_mul_eq _ _ hr,
    ofReal_mul_sq_mul_sqrt (s := Real.sqrt n) hr.le] at h
  refine h.trans (le_of_eq ?_)
  rw [hRr]
  have := mul_mul_one_add_div_std ((80 : ℝ≥0) : ℝ≥0∞) 1
    (stdBracketingIntegral (BernsteinAdmissible P) (bernsteinBracketSize P) r δ 𝓕)
    (ENNReal.ofReal r) (ENNReal.ofReal (δ ^ 2 * Real.sqrt n))
    (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
  simpa only [one_mul] using this

/-- **Theorem 2.14.17** (van der Vaart and Wellner 2023, p. 338), with explicit constant `120`
(the library's): if every `f ∈ 𝓕` is measurable with `|f| ≤ 1` and
`‖f‖_{P,2} ≤ δ ‖F‖_{P,2}`, where `0 < ‖F‖_{P,2} < ∞`, then
`E* ‖𝔾ₙ‖_𝓕 ≤ 120 J (1 + 2 J / (δ² √n ‖F‖_{P,2})) ‖F‖_{P,2}`, `J = J_[](δ, 𝓕 | F, L₂(P))`.
This is Theorem 2.14.17′ with `M = 1` (`outerLIntegral_empProcSup_le_l2Bracketing_of_abs_le`)
at radius `δ ‖F‖_{P,2}`, after the change of variables of p. 338. The book's `‖f‖_∞ ≤ 1` is
formalized pointwise (`∀ x, |f x| ≤ 1`), and its `P f² < δ² P F²` is relaxed to
`‖f‖_{P,2} ≤ δ ‖F‖_{P,2}`. The book defines `J_[](δ, 𝓕 | F)` for an envelope `F` (p. 337);
the change of variables uses only `0 < ‖F‖ < ∞`, so here `F` need not be an envelope. -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_std (P : Measure 𝒳) [IsProbabilityMeasure P]
    (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hF0 : eLpNorm F 2 P ≠ 0) (hFt : eLpNorm F 2 P ≠ ⊤)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P 𝓕) ≤
      ((120 : ℝ≥0) : ℝ≥0∞) *
        stdBracketingIntegral (L2Admissible P) (l2BracketSize P) (eLpNorm F 2 P).toReal δ 𝓕 *
        (1 + 2 * stdBracketingIntegral (L2Admissible P) (l2BracketSize P)
          (eLpNorm F 2 P).toReal δ 𝓕 /
          (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * eLpNorm F 2 P)) * eLpNorm F 2 P := by
  set r := (eLpNorm F 2 P).toReal with hrdef
  have hr : 0 < r := ENNReal.toReal_pos hF0 hFt
  have hRr : eLpNorm F 2 P = ENNReal.ofReal r := (ENNReal.ofReal_toReal hFt).symm
  have h𝓕' : ∀ f ∈ 𝓕, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      eLpNorm f 2 P ≤ ENNReal.ofReal (r * δ) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := h𝓕 f hf
    refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
    rw [hRr, ← ENNReal.ofReal_mul hδ.le, mul_comm]
  have h := outerLIntegral_empProcSup_le_l2Bracketing_of_abs_le P 𝓕 hn (mul_pos hr hδ)
    one_pos h𝓕'
  rw [l2BracketingIntegral, bracketingIntegral_mul_eq _ _ hr,
    ofReal_mul_sq_mul_sqrt (s := Real.sqrt n) hr.le, ENNReal.ofReal_one, mul_one] at h
  refine h.trans (le_of_eq ?_)
  rw [hRr]
  exact mul_mul_one_add_div_std ((120 : ℝ≥0) : ℝ≥0∞) 2
    (stdBracketingIntegral (L2Admissible P) (l2BracketSize P) r δ 𝓕)
    (ENNReal.ofReal r) (ENNReal.ofReal (δ ^ 2 * Real.sqrt n))
    (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top

end EmpiricalProcess
