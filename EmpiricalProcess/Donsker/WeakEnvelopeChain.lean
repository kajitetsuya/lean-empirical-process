/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.CellChain
import EmpiricalProcess.Bracketing.EntropySums
import EmpiricalProcess.Bracketing.Mgf
import EmpiricalProcess.Bracketing.L2Donsker
import EmpiricalProcess.Bracketing.MaximalEnvelope
import EmpiricalProcess.Symmetrization.WeakSecondMoment
import EmpiricalProcess.Donsker.ULLN

/-!
# The chaining bound behind the bracketing central limit theorem with weak `L₂` brackets

van der Vaart and Wellner (2023), proof of Theorem 2.5.8 (pp. 195–197). This file contains the
weak `L₂` pseudonorm, the weak second moment, and the chaining bound for the empirical process
`𝔾ₙ(f − π₀ f)` over a class with prescribed cells (`EmpiricalProcess.Bracketing.CellChain`).

## The weak `L₂` pseudonorm

`‖f‖_{P,2,∞} = (sup_{x > 0} x² P(|f| > x))^{1/2}` (p. 194), `weakL2Norm`; `weakL2NormSq` is its
square. A function `G ≥ 0` has a weak second moment if `x² P(G > x) → 0` as `x → ∞`
(`HasWeakSecondMoment`, p. 194). Under a weak second moment, `√n P(G 1{G > a√n}) → 0` for
`a > 0` (`tendsto_sqrt_mul_lintegral_tail_of_weak`, the use of Problem 2.5.6 in the proof of
Theorem 2.5.8) and `G` is integrable (`integrable_of_hasWeakSecondMoment`, cf. Problem 2.5.7).

## The chaining bound

For a chain `C` of prescribed cells over a class `F` (cells of level `q` with brackets whose
widths have weak `L₂` size at most `e_q = c / 2^q` in tail form, and `L₂(P)`-diameter at most
`e_q`), with level-`0` widths dominated by a measurable integrable `D`, and with thresholds
`t_q = √n a_q`, `a_q = e_q / √L(M_{q+1})`, `M_q` the number of level-`q` index tuples and
`L(m) = 1 + log m`, the outer expectation of `sup_f |𝔾ₙ(f − π₀ f)|` is at most
`2 √n P(D 1{D > t₀}) + 26 Σ_{1 ≤ q ≤ Q} e_q √L(M_{q+1}) + 2 n e_Q` for every `Q`
(`outerLIntegral_iSup_empProc_sub_proj_le`). This is the book's decomposition of `f − π_{q₀} f`
into the three sums on p. 196, with the book's Problem 2.5.5 (in the form
`E V 1{V > t} ≤ 4 η / t` of `lintegral_indicator_le_of_tail`) and the maximal inequality (2.5.7)
(`lintegral_iSup_empProc_le_of_bounded`). The infinite chain of the book is cut at a finite level
`Q`, with the remainder `(f − π_Q f) A_Q f`, bounded by `t_Q`. The book bounds the first term by
`E*‖𝔾ₙ(f − π f) B f‖ ≤ 4√n P(F 1{2F > √n a})`; here `D` plays the role of `2F`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal

/-! ### The weak `L₂` pseudonorm and weak second moments -/

section WeakL2

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The square `sup_{x > 0} x² P(|f| > x)` of the weak `L₂` pseudonorm (p. 194). -/
noncomputable def weakL2NormSq (P : Measure 𝒳) (f : 𝒳 → ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ≥0, (x : ℝ≥0∞) ^ 2 * P {z | (x : ℝ) < |f z|}

/-- The weak `L₂` pseudonorm `‖f‖_{P,2,∞} = (sup_{x > 0} x² P(|f| > x))^{1/2}` (p. 194). It is
not a norm (no triangle inequality), and `‖f‖_{P,2,∞} ≤ ‖f‖_{P,2}`. -/
noncomputable def weakL2Norm (P : Measure 𝒳) (f : 𝒳 → ℝ) : ℝ≥0∞ :=
  weakL2NormSq P f ^ (1 / 2 : ℝ)

/-- A weak second moment (p. 194): `x² P(G > x) → 0` as `x → ∞`. -/
def HasWeakSecondMoment (P : Measure 𝒳) (G : 𝒳 → ℝ) : Prop :=
  Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 * P {z | (x : ℝ) < G z}) atTop (𝓝 0)

theorem sq_mul_measure_le_weakL2NormSq (P : Measure 𝒳) (f : 𝒳 → ℝ) (x : ℝ≥0) :
    (x : ℝ≥0∞) ^ 2 * P {z | (x : ℝ) < |f z|} ≤ weakL2NormSq P f :=
  le_iSup (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 * P {z | (x : ℝ) < |f z|}) x

theorem weakL2NormSq_eq_sq (P : Measure 𝒳) (f : 𝒳 → ℝ) :
    weakL2NormSq P f = weakL2Norm P f ^ 2 := by
  rw [weakL2Norm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖f‖_{P,2,∞} < e` gives `x² P(|f| > x) ≤ e²` for every `x`, in the tail form used by
`lintegral_indicator_le_of_tail`. -/
theorem sq_mul_measure_lt_ofReal_le_of_weakL2Norm_lt {P : Measure 𝒳} {f : 𝒳 → ℝ} {e : ℝ}
    (h : weakL2Norm P f < ENNReal.ofReal e) (s : ℝ≥0∞) (hs : s ≠ ⊤) :
    s ^ 2 * P {z | s < ENNReal.ofReal (f z)} ≤ ENNReal.ofReal (e ^ 2) := by
  have he : 0 < e := by
    by_contra hne
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hne)] at h
    exact (ENNReal.not_lt_zero h).elim
  have hsq : weakL2NormSq P f ≤ ENNReal.ofReal (e ^ 2) := by
    rw [weakL2NormSq_eq_sq, ENNReal.ofReal_pow he.le]
    exact pow_le_pow_left₀ zero_le h.le 2
  lift s to ℝ≥0 using hs
  refine le_trans ?_ ((sq_mul_measure_le_weakL2NormSq P f s).trans hsq)
  gcongr with z
  intro hz
  have h1 : (s : ℝ) < f z := by
    rw [← ENNReal.ofReal_coe_nnreal] at hz
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hz).1
  exact h1.trans_le (le_abs_self _)

/-- The tail form of `‖f‖_{P,2,∞} ≤ e`: `x² P(f > x) ≤ e²` for every finite `x ≥ 0`. -/
def WeakTailLE (P : Measure 𝒳) (f : 𝒳 → ℝ) (e : ℝ) : Prop :=
  ∀ s : ℝ≥0∞, s ≠ ⊤ → s ^ 2 * P {z | s < ENNReal.ofReal (f z)} ≤ ENNReal.ofReal (e ^ 2)

/-- **Problem 2.5.5** (p. 198), second inequality, in the library's form: if
`x² P(w > x) ≤ e²` for every `x`, then `P(w 1{w > τ}) ≤ 4 e² / τ` for `τ > 0` (the book has the
constant `2`). -/
theorem lintegral_indicator_le_of_weakTailLE {P : Measure 𝒳} {w : 𝒳 → ℝ} (hw : Measurable w)
    {e : ℝ} (htail : WeakTailLE P w e) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ z, {z | τ < w z}.indicator (fun z => ENNReal.ofReal (w z)) z ∂P ≤
      ENNReal.ofReal (4 * e ^ 2 / τ) := by
  have hV : Measurable fun z => ENNReal.ofReal (w z) := ENNReal.measurable_ofReal.comp hw
  have h := lintegral_indicator_le_of_tail (μ := P) hV (c := ENNReal.ofReal τ)
    (η := ENNReal.ofReal (e ^ 2)) (ENNReal.ofReal_pos.2 hτ).ne' ENNReal.ofReal_ne_top
    (fun s _ hs => htail s hs)
  have hpt : ∀ z, {x | ENNReal.ofReal τ < x}.indicator id (ENNReal.ofReal (w z)) =
      {z | τ < w z}.indicator (fun z => ENNReal.ofReal (w z)) z := by
    intro z
    by_cases hz : τ < w z
    · rw [indicator_of_mem (show ENNReal.ofReal (w z) ∈ {x | ENNReal.ofReal τ < x} from
        (ENNReal.ofReal_lt_ofReal_iff (hτ.trans hz)).2 hz),
        indicator_of_mem (show z ∈ {z | τ < w z} from hz)]
      rfl
    · rw [indicator_of_notMem (show z ∉ {z | τ < w z} from hz),
        indicator_of_notMem (show ENNReal.ofReal (w z) ∉ {x | ENNReal.ofReal τ < x} from
          fun h' => hz (ENNReal.ofReal_lt_ofReal_iff'.1 h').1)]
  simp only [hpt] at h
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos hτ, ENNReal.ofReal_mul (by norm_num), div_eq_mul_inv]
  norm_num

/-- **Weak second moments and truncated first moments** (the use of Problem 2.5.6, p. 198, in
the proof of Theorem 2.5.8, p. 196): if `x² P(D > x) → 0`, then `√n P(D 1{D > a√n}) → 0` for
every `a > 0`. -/
theorem tendsto_sqrt_mul_lintegral_tail_of_weak {P : Measure 𝒳} {D : 𝒳 → ℝ}
    (hD : Measurable D) (hw : HasWeakSecondMoment P D) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) *
      ∫⁻ z, {z | a * Real.sqrt n < D z}.indicator (fun z => ENNReal.ofReal (D z)) z ∂P)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  set e := ε.toReal with hedef
  have he : 0 < e := ENNReal.toReal_pos hε.ne' hεt
  set η : ℝ := e * a / 4 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hw)
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη))
  have hs : Tendsto (fun n : ℕ => a * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  filter_upwards [hs.eventually_ge_atTop (t₀ : ℝ), eventually_gt_atTop 0] with n hn hn0
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hτ : 0 < a * Real.sqrt n := mul_pos ha hsn
  have hV : Measurable fun z => ENNReal.ofReal (D z) := ENNReal.measurable_ofReal.comp hD
  have h := lintegral_indicator_le_of_tail (μ := P) hV (c := ENNReal.ofReal (a * Real.sqrt n))
    (η := ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hτ).ne' ENNReal.ofReal_ne_top (by
      intro s hcs hst
      lift s to ℝ≥0 using hst
      have hts : t₀ ≤ s := by
        have : a * Real.sqrt n ≤ (s : ℝ) := by
          rw [← ENNReal.ofReal_coe_nnreal] at hcs
          exact (ENNReal.ofReal_le_ofReal_iff s.2).1 hcs
        exact_mod_cast (hn.trans this)
      refine le_trans ?_ (ht₀ s hts)
      gcongr with z
      intro hz
      rw [← ENNReal.ofReal_coe_nnreal] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hz).1)
  have hpt : ∀ z, {x | ENNReal.ofReal (a * Real.sqrt n) < x}.indicator id (ENNReal.ofReal (D z)) =
      {z | a * Real.sqrt n < D z}.indicator (fun z => ENNReal.ofReal (D z)) z := by
    intro z
    by_cases hz : a * Real.sqrt n < D z
    · rw [indicator_of_mem (show ENNReal.ofReal (D z) ∈
          {x | ENNReal.ofReal (a * Real.sqrt n) < x} from
        (ENNReal.ofReal_lt_ofReal_iff (hτ.trans hz)).2 hz),
        indicator_of_mem (show z ∈ {z | a * Real.sqrt n < D z} from hz)]
      rfl
    · rw [indicator_of_notMem (show z ∉ {z | a * Real.sqrt n < D z} from hz),
        indicator_of_notMem (show ENNReal.ofReal (D z) ∉
          {x | ENNReal.ofReal (a * Real.sqrt n) < x} from
          fun h' => hz (ENNReal.ofReal_lt_ofReal_iff'.1 h').1)]
  simp only [hpt] at h
  calc ENNReal.ofReal (Real.sqrt n) *
        ∫⁻ z, {z | a * Real.sqrt n < D z}.indicator (fun z => ENNReal.ofReal (D z)) z ∂P
      ≤ ENNReal.ofReal (Real.sqrt n) *
          (4 * ENNReal.ofReal η * (ENNReal.ofReal (a * Real.sqrt n))⁻¹) := by gcongr
    _ = ENNReal.ofReal (Real.sqrt n * (4 * η * (a * Real.sqrt n)⁻¹)) := by
        have h4 : (0 : ℝ) ≤ 4 * η := by linarith
        rw [ENNReal.ofReal_mul hsn.le, ENNReal.ofReal_mul h4,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_inv_of_pos hτ]
        norm_num
    _ = ε := by
        rw [show Real.sqrt n * (4 * η * (a * Real.sqrt n)⁻¹) = e by
          rw [hηdef]; field_simp, hedef, ENNReal.ofReal_toReal hεt]
    _ ≤ ε := le_rfl

/-- A nonnegative function with a weak second moment is integrable (cf. Problem 2.5.7, p. 198,
`‖X‖₁ ≤ 3 ‖X‖_{2,∞}`, here without the constant). -/
theorem integrable_of_hasWeakSecondMoment {P' : Measure 𝒳} [IsFiniteMeasure P'] {D : 𝒳 → ℝ}
    (hD : Measurable D) (hD0 : ∀ z, 0 ≤ D z) (hw : HasWeakSecondMoment P' D) :
    Integrable D P' := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hw) 1 one_pos)
  set c : ℝ := max (t₀ : ℝ) 1 with hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hV : Measurable fun z => ENNReal.ofReal (D z) := ENNReal.measurable_ofReal.comp hD
  have h := lintegral_indicator_le_of_tail (μ := P') hV (c := ENNReal.ofReal c) (η := 1)
    (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top (by
      intro s hcs hst
      lift s to ℝ≥0 using hst
      have hts : t₀ ≤ s := by
        have : c ≤ (s : ℝ) := by
          rw [← ENNReal.ofReal_coe_nnreal] at hcs
          exact (ENNReal.ofReal_le_ofReal_iff s.2).1 hcs
        exact_mod_cast (le_max_left _ _).trans this
      refine le_trans ?_ (ht₀ s hts)
      gcongr with z
      intro hz
      rw [← ENNReal.ofReal_coe_nnreal] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hz).1)
  refine ⟨hD.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hD0)]
  calc ∫⁻ z, ENNReal.ofReal (D z) ∂P'
      ≤ ∫⁻ z, (ENNReal.ofReal c + {x | ENNReal.ofReal c < x}.indicator id
          (ENNReal.ofReal (D z))) ∂P' :=
        lintegral_mono fun z => le_add_indicator_id _ _
    _ = ENNReal.ofReal c * P' univ + ∫⁻ z, {x | ENNReal.ofReal c < x}.indicator id
          (ENNReal.ofReal (D z)) ∂P' := by
        rw [lintegral_add_left measurable_const, lintegral_const]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (measure_lt_top _ _), lt_of_le_of_lt h (by
            exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.one_lt_top)
              (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hc0)))⟩

end WeakL2

/-! ### Arithmetic of one level -/

section Arithmetic

/-- The `B`-pieces at one level: the variance proxy `σ_B = 3 e √L₂ / √L₁` dominates
`t_{q−1} · 4 e² / t_q`. -/
theorem thr_mul_le_sq {e s1 s2 sn : ℝ} (he : 0 < e) (hs1 : 0 < s1) (h12 : s1 ≤ s2)
    (hsn : 0 < sn) :
    sn * (2 * e / s1) * (4 * e ^ 2 / (sn * (e / s2))) ≤ (3 * e * s2 / s1) ^ 2 := by
  have hs2 : 0 < s2 := hs1.trans_le h12
  have h1 : sn * (2 * e / s1) * (4 * e ^ 2 / (sn * (e / s2))) = 8 * e ^ 2 * s2 / s1 := by
    field_simp; norm_num
  rw [h1, div_pow, mul_pow, mul_pow, le_div_iff₀ (by positivity)]
  have : 8 * e ^ 2 * s2 / s1 * s1 ^ 2 = 8 * e ^ 2 * s2 * s1 := by field_simp
  rw [this]
  have hs : s2 * s1 ≤ s2 * s2 := mul_le_mul_of_nonneg_left h12 hs2.le
  nlinarith [sq_nonneg e, mul_pos hs1 hs2]

/-- The bound of one level: `B`-pieces (maximal inequality plus centring) and links. -/
theorem level_bound_le {e s1 s2 sn : ℝ} (he : 0 < e) (hs1 : 0 < s1) (h12 : s1 ≤ s2)
    (hsn : 0 < sn) :
    (2 * (3 * e * s2 / s1) * s1 + 2 * (sn * (2 * e / s1) / sn) * s1 ^ 2
      + 2 * sn * (4 * e ^ 2 / (sn * (e / s2))))
      + (2 * (2 * e) * s1 + 2 * (sn * (2 * e / s1) / sn) * s1 ^ 2) ≤ 26 * e * s2 := by
  have hs2 : 0 < s2 := hs1.trans_le h12
  have e1 : 2 * (3 * e * s2 / s1) * s1 = 6 * e * s2 := by field_simp; norm_num
  have e2 : 2 * (sn * (2 * e / s1) / sn) * s1 ^ 2 = 4 * e * s1 := by field_simp; norm_num
  have e3 : 2 * sn * (4 * e ^ 2 / (sn * (e / s2))) = 8 * e * s2 := by field_simp; norm_num
  rw [e1, e2, e3]
  nlinarith [mul_le_mul_of_nonneg_left h12 he.le]

end Arithmetic

/-! ### The chaining families -/

namespace CellChain

variable {𝒳 : Type*} {F : Set (𝒳 → ℝ)} (C : CellChain F) (t : ℕ → ℝ)

open Classical in
/-- The `B`-majorant family `Δ_q B_q`, the zero function off realized tuples. -/
noncomputable def gB (q : ℕ) (k : Tup C.N q) : 𝒳 → ℝ :=
  if C.Realized q k then C.termB t q k else 0

open Classical in
/-- The link family `(π_q − π_{q−1}) A_{q−1}`, the zero function off realized tuples. -/
noncomputable def gL (q : ℕ) (k : Tup C.N q) : 𝒳 → ℝ :=
  if C.Realized q k then C.link t q k else 0

theorem gB_idx (q : ℕ) (f : F) : C.gB t q (C.idx q f) = C.termB t q (C.idx q f) := by
  unfold gB; exact ite_eq_left ⟨f, rfl⟩

theorem gL_idx (q : ℕ) (f : F) : C.gL t q (C.idx q f) = C.link t q (C.idx q f) := by
  unfold gL; exact ite_eq_left ⟨f, rfl⟩

theorem termB_idx_nonneg (q : ℕ) (f : F) (x : 𝒳) : 0 ≤ C.termB t q (C.idx q f) x :=
  mul_nonneg (C.width_idx_nonneg q f x) (C.indB_nonneg t q _ x)

/-- `Δ_q B_q ≤ w 1{w > t_q}` for the width `w` of the level-`q` bracket. -/
theorem termB_idx_le_indicator {q : ℕ} (ht : 0 < t q) (f : F) (x : 𝒳) :
    C.termB t q (C.idx q f) x ≤
      {z | t q < C.u q (C.cell q f) z - C.l q (C.cell q f) z}.indicator
        (fun z => C.u q (C.cell q f) z - C.l q (C.cell q f) z) x := by
  have hw := C.width_idx_le q f x
  have hw0 := C.width_idx_nonneg q f x
  have hB0 := C.indB_nonneg t q (C.idx q f) x
  have hB1 := C.indB_le_one t q (C.idx q f) x
  by_cases h : t q < C.width q (C.idx q f) x
  · rw [indicator_of_mem (show x ∈ {z | t q < C.u q (C.cell q f) z - C.l q (C.cell q f) z}
      from h.trans_le hw)]
    unfold termB
    nlinarith
  · have h0 : C.indB t q (C.idx q f) x = 0 := by
      unfold indB; simp [h]
    unfold termB
    rw [h0, mul_zero]
    by_cases h' : t q < C.u q (C.cell q f) x - C.l q (C.cell q f) x
    · rw [indicator_of_mem (show x ∈ {z | t q < C.u q (C.cell q f) z - C.l q (C.cell q f) z}
        from h')]
      linarith
    · rw [indicator_of_notMem (show x ∉ {z | t q < C.u q (C.cell q f) z -
        C.l q (C.cell q f) z} from h')]

theorem abs_gB_le {q : ℕ} (hq : 1 ≤ q) (ht : 0 ≤ t (q - 1)) (k : Tup C.N q) (x : 𝒳) :
    |C.gB t q k x| ≤ t (q - 1) := by
  unfold gB
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    rw [abs_of_nonneg (C.termB_idx_nonneg t q f x)]
    exact C.width_mul_indB_le t hq ht f x
  · simpa using ht

theorem abs_gL_le {q : ℕ} (ht : 0 ≤ t (q - 1)) (k : Tup C.N q) (x : 𝒳) :
    |C.gL t q k x| ≤ t (q - 1) := by
  unfold gL
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    exact C.abs_link_le_of_nonneg t q ht f x
  · simpa using ht

section Measure

variable [MeasurableSpace 𝒳] {C}

theorem measurable_gB (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i)) (q : ℕ)
    (k : Tup C.N q) : Measurable (C.gB t q k) := by
  unfold gB
  split_ifs
  · exact measurable_termB t hm q k
  · exact measurable_const

theorem measurable_gL (hF : ∀ g ∈ F, Measurable g)
    (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i)) (q : ℕ) (k : Tup C.N q) :
    Measurable (C.gL t q k) := by
  unfold gL
  split_ifs
  · exact measurable_link t hF hm q k
  · exact measurable_const

variable (P : Measure 𝒳) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- `P(Δ_q B_q) ≤ 4 e_q² / t_q` (Problem 2.5.5 for the level-`q` bracket). -/
theorem lintegral_termB_idx_le (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
    {e : ℕ → ℝ} (htail : ∀ q i, WeakTailLE P (C.u q i - C.l q i) (e q)) {q : ℕ}
    (ht : 0 < t q) (f : F) :
    ∫⁻ x, ENNReal.ofReal (C.termB t q (C.idx q f) x) ∂P ≤
      ENNReal.ofReal (4 * e q ^ 2 / t q) := by
  have hwm : Measurable (C.u q (C.cell q f) - C.l q (C.cell q f)) :=
    (hm q _).2.sub (hm q _).1
  refine le_trans (lintegral_mono fun x => ?_)
    (lintegral_indicator_le_of_weakTailLE hwm (htail q (C.cell q f)) ht)
  refine (ENNReal.ofReal_le_ofReal (C.termB_idx_le_indicator t ht f x)).trans (le_of_eq ?_)
  by_cases hx : t q < (C.u q (C.cell q f) - C.l q (C.cell q f)) x
  · rw [indicator_of_mem (show x ∈ {z | t q < C.u q (C.cell q f) z - C.l q (C.cell q f) z}
      from hx), indicator_of_mem (show x ∈ {z | t q < (C.u q (C.cell q f) -
      C.l q (C.cell q f)) z} from hx)]
    rfl
  · rw [indicator_of_notMem (show x ∉ {z | t q < C.u q (C.cell q f) z - C.l q (C.cell q f) z}
      from hx), indicator_of_notMem (show x ∉ {z | t q < (C.u q (C.cell q f) -
      C.l q (C.cell q f)) z} from hx), ENNReal.ofReal_zero]

omit [IsProbabilityMeasure P] in
theorem integrable_termB_idx (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
    {e : ℕ → ℝ} (htail : ∀ q i, WeakTailLE P (C.u q i - C.l q i) (e q)) {q : ℕ}
    (ht : 0 < t q) (f : F) : Integrable (C.termB t q (C.idx q f)) P := by
  refine ⟨(measurable_termB t hm q _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (C.termB_idx_nonneg t q f))]
  exact (lintegral_termB_idx_le t P hm htail ht f).trans_lt ENNReal.ofReal_lt_top

omit [IsProbabilityMeasure P] in
theorem integral_termB_idx_le (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
    {e : ℕ → ℝ} (htail : ∀ q i, WeakTailLE P (C.u q i - C.l q i) (e q)) {q : ℕ}
    (ht : 0 < t q) (f : F) :
    ∫ x, C.termB t q (C.idx q f) x ∂P ≤ 4 * e q ^ 2 / t q := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (C.termB_idx_nonneg t q f))
    (measurable_termB t hm q _).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by have := sq_nonneg (e q); positivity)
    (lintegral_termB_idx_le t P hm htail ht f)

/-- `P(Δ_q B_q)² ≤ t_{q−1} · 4 e_q² / t_q` for `q ≥ 1`. -/
theorem integral_sq_gB_le (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
    {e : ℕ → ℝ} (htail : ∀ q i, WeakTailLE P (C.u q i - C.l q i) (e q)) {q : ℕ} (hq : 1 ≤ q)
    (ht : ∀ q, 0 < t q) (k : Tup C.N q) :
    ∫ x, C.gB t q k x ^ 2 ∂P ≤ t (q - 1) * (4 * e q ^ 2 / t q) := by
  have hpos : 0 ≤ t (q - 1) * (4 * e q ^ 2 / t q) := by
    have := ht (q - 1); have := ht q; have := sq_nonneg (e q); positivity
  unfold gB
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    have hi := integrable_termB_idx t P hm htail (ht q) f
    have hb : ∀ x, |C.termB t q (C.idx q f) x| ≤ t (q - 1) := fun x => by
      rw [abs_of_nonneg (C.termB_idx_nonneg t q f x)]
      exact C.width_mul_indB_le t hq (ht _).le f x
    have hsq : Integrable (fun x => C.termB t q (C.idx q f) x ^ 2) P :=
      (memLp_two_of_abs_le P (measurable_termB t hm q _) hb).integrable_sq
    calc ∫ x, C.termB t q (C.idx q f) x ^ 2 ∂P
        ≤ ∫ x, t (q - 1) * C.termB t q (C.idx q f) x ∂P := by
          refine integral_mono hsq (hi.const_mul _) fun x => ?_
          have h0 := C.termB_idx_nonneg t q f x
          have h1 : C.termB t q (C.idx q f) x ≤ t (q - 1) := (abs_of_nonneg h0) ▸ hb x
          nlinarith
      _ = t (q - 1) * ∫ x, C.termB t q (C.idx q f) x ∂P := integral_const_mul _ _
      _ ≤ t (q - 1) * (4 * e q ^ 2 / t q) :=
          mul_le_mul_of_nonneg_left (integral_termB_idx_le t P hm htail (ht q) f) (ht _).le
  · simpa using hpos

omit [IsProbabilityMeasure P] in
/-- `P ((π_q f − π_{q−1} f) A_{q−1} f)² ≤ e_{q−1}²`, from the `L₂(P)` diameter of
level-`(q−1)` cells. -/
theorem integral_sq_gL_le (hF : ∀ g ∈ F, Measurable g) (hF2 : ∀ g ∈ F, MemLp g 2 P)
    (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i)) {e : ℕ → ℝ}
    (hdiam : ∀ q (f g : F), C.cell q f = C.cell q g →
      eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P ≤ ENNReal.ofReal (e q))
    (he : ∀ q, 0 ≤ e q) (q : ℕ) (k : Tup C.N q) :
    ∫ x, C.gL t q k x ^ 2 ∂P ≤ e (q - 1) ^ 2 := by
  unfold gL
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    set d : 𝒳 → ℝ := C.proj q f - C.proj (q - 1) f with hd
    have hd2 : MemLp d 2 P := by
      rw [hd, C.proj_eq_projF, C.proj_eq_projF]
      exact (hF2 _ (C.projF q f).2).sub (hF2 _ (C.projF (q - 1) f).2)
    have hcell : C.cell (q - 1) (C.projF q f) = C.cell (q - 1) (C.projF (q - 1) f) := by
      have h1 : C.idx (q - 1) (C.projF q f) = C.idx (q - 1) f :=
        C.idx_projF_of_le (Nat.sub_le q 1) f
      have h2 : C.idx (q - 1) (C.projF (q - 1) f) = C.idx (q - 1) f := C.idx_projF (q - 1) f
      have := congrFun (h1.trans h2.symm) (Fin.last (q - 1))
      simpa [idx_last] using this
    have hdn : eLpNorm d 2 P ≤ ENNReal.ofReal (e (q - 1)) := by
      rw [hd, C.proj_eq_projF, C.proj_eq_projF]
      exact hdiam (q - 1) _ _ hcell
    have hbd : ∀ x, C.link t q (C.idx q f) x ^ 2 ≤ d x ^ 2 := fun x => by
      rw [link_idx]
      have h0 := C.indA_nonneg t (q - 1) (C.idx (q - 1) f) x
      have h1 := C.indA_le_one t (q - 1) (C.idx (q - 1) f) x
      rw [mul_pow]
      have : (C.indA t (q - 1) (C.idx (q - 1) f) x) ^ 2 ≤ 1 := by nlinarith
      have h3 : 0 ≤ (C.proj q f x - C.proj (q - 1) f x) ^ 2 := sq_nonneg _
      calc (C.proj q f x - C.proj (q - 1) f x) ^ 2 * C.indA t (q - 1) (C.idx (q - 1) f) x ^ 2
          ≤ (C.proj q f x - C.proj (q - 1) f x) ^ 2 * 1 := mul_le_mul_of_nonneg_left this h3
        _ = d x ^ 2 := by rw [mul_one, hd]; rfl
    have hlm : Measurable (C.link t q (C.idx q f)) := measurable_link t hF hm q _
    have hl2 : Integrable (fun x => C.link t q (C.idx q f) x ^ 2) P :=
      hd2.integrable_sq.mono' (hlm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd x)
    calc ∫ x, C.link t q (C.idx q f) x ^ 2 ∂P ≤ ∫ x, d x ^ 2 ∂P :=
          integral_mono hl2 hd2.integrable_sq hbd
      _ ≤ e (q - 1) ^ 2 := integral_sq_le_sq_of_eLpNorm_le P hd2 (he _) hdn
  · simpa using sq_nonneg (e (q - 1))

end Measure

/-! ### The pointwise chaining bound -/

section Chain

variable [MeasurableSpace 𝒳] {C} (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- The chain decomposition `f − π₀ f = (f − π₀ f) B₀ f + Σ_{1 ≤ q ≤ Q} (f − π_q f) B_q f
+ Σ_{1 ≤ q ≤ Q} (π_q f − π_{q−1} f) A_{q−1} f + (f − π_Q f) A_Q f` (`sub_proj_zero_eq`), with
the bounds on the `B`-pieces for `q ≥ 1`, the links and the remainder, pointwise in the
sample. -/
theorem abs_empProc_sub_proj_le (hF2 : ∀ g ∈ F, MemLp g 2 P)
    (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i)) {e : ℕ → ℝ}
    (htail : ∀ q i, WeakTailLE P (C.u q i - C.l q i) (e q)) (ht : ∀ q, 0 < t q) (Q : ℕ)
    (f : F) {n : ℕ} (y : Fin n → 𝒳) :
    |empProc P (fun x => (f : 𝒳 → ℝ) x - C.proj 0 f x) y| ≤
      |empProc P (fun x => ((f : 𝒳 → ℝ) x - C.proj 0 f x) * C.indB t 0 (C.idx 0 f) x) y|
      + ∑ q ∈ Finset.Ico 1 (Q + 1), (|empProc P (C.gB t q (C.idx q f)) y|
          + 2 * Real.sqrt n * (4 * e q ^ 2 / t q))
      + ∑ q ∈ Finset.Ico 1 (Q + 1), |empProc P (C.gL t q (C.idx q f)) y|
      + 2 * Real.sqrt n * t Q := by
  have hint : ∀ g ∈ F, Integrable g P := fun g hg => (hF2 g hg).integrable one_le_two
  have hf := hint f f.2
  have hp : ∀ q, Integrable (C.proj q f) P := fun q => hint _ (C.proj_mem q f)
  have hpB : ∀ q, Integrable (fun y => ((f : 𝒳 → ℝ) y - C.proj q f y) *
      C.indB t q (C.idx q f) y) P := fun q =>
    BracketChain.integrable_mul_ind (hf.sub (hp q)) (measurable_indB t hm _ _)
      (C.indB_nonneg t q _) (C.indB_le_one t q _)
  have hpL : ∀ q, Integrable (fun y => (C.proj q f y - C.proj (q - 1) f y) *
      C.indA t (q - 1) (C.idx (q - 1) f) y) P := fun q =>
    BracketChain.integrable_mul_ind ((hp q).sub (hp (q - 1))) (measurable_indA t hm _ _)
      (C.indA_nonneg t _ _) (C.indA_le_one t _ _)
  have hrem : Integrable (fun y => ((f : 𝒳 → ℝ) y - C.proj Q f y) *
      C.indA t Q (C.idx Q f) y) P :=
    BracketChain.integrable_mul_ind (hf.sub (hp Q)) (measurable_indA t hm _ _)
      (C.indA_nonneg t _ _) (C.indA_le_one t _ _)
  have hdecomp : (fun x => (f : 𝒳 → ℝ) x - C.proj 0 f x) =
      (fun x => ((f : 𝒳 → ℝ) x - C.proj 0 f x) * C.indB t 0 (C.idx 0 f) x) +
      ((∑ q ∈ Finset.Ico 1 (Q + 1), fun y => ((f : 𝒳 → ℝ) y - C.proj q f y) *
          C.indB t q (C.idx q f) y)
        + (∑ q ∈ Finset.Ico 1 (Q + 1), fun y => (C.proj q f y - C.proj (q - 1) f y) *
          C.indA t (q - 1) (C.idx (q - 1) f) y)
        + fun y => ((f : 𝒳 → ℝ) y - C.proj Q f y) * C.indA t Q (C.idx Q f) y) := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply]
    have h := C.sub_proj_zero_eq t f Q x
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h
    linarith
  have hSB := integrable_finsetSum' (Finset.Ico 1 (Q + 1)) fun q _ => hpB q
  have hSL := integrable_finsetSum' (Finset.Ico 1 (Q + 1)) fun q _ => hpL q
  rw [empProc_congr P hdecomp y,
    empProc_add P (hpB 0) ((hSB.add hSL).add hrem),
    empProc_add P (hSB.add hSL) hrem, empProc_add P hSB hSL,
    empProc_finset_sum P _ (fun q _ => hpB q),
    empProc_finset_sum P _ (fun q _ => hpL q)]
  have hB : ∀ q, |empProc P (fun y => ((f : 𝒳 → ℝ) y - C.proj q f y) *
      C.indB t q (C.idx q f) y) y| ≤
      |empProc P (C.gB t q (C.idx q f)) y| + 2 * Real.sqrt n * (4 * e q ^ 2 / t q) := by
    intro q
    refine (abs_empProc_le_of_abs_le P (hpB q)
      (integrable_termB_idx t P hm htail (ht q) f)
      (fun y => C.abs_sub_proj_mul_indB_le t q f y) y).trans ?_
    rw [gB_idx]
    gcongr
    exact integral_termB_idx_le t P hm htail (ht q) f
  have hL : ∀ q, empProc P (fun y => (C.proj q f y - C.proj (q - 1) f y) *
      C.indA t (q - 1) (C.idx (q - 1) f) y) y =
      empProc P (C.gL t q (C.idx q f)) y := by
    intro q
    rw [gL_idx]
    rfl
  have hR : |empProc P (fun y => ((f : 𝒳 → ℝ) y - C.proj Q f y) *
      C.indA t Q (C.idx Q f) y) y| ≤ 2 * Real.sqrt n * t Q :=
    abs_empProc_le_of_bounded P (ht Q).le
      (fun y => C.abs_sub_proj_mul_indA_le_of_nonneg t (ht Q).le f y) y
  have h1 := Finset.abs_sum_le_sum_abs (fun q => empProc P (fun y =>
    ((f : 𝒳 → ℝ) y - C.proj q f y) * C.indB t q (C.idx q f) y) y) (Finset.Ico 1 (Q + 1))
  have h2 := Finset.abs_sum_le_sum_abs (fun q => empProc P (fun y =>
    (C.proj q f y - C.proj (q - 1) f y) * C.indA t (q - 1) (C.idx (q - 1) f) y) y)
    (Finset.Ico 1 (Q + 1))
  have h3 := Finset.sum_le_sum fun q (_ : q ∈ Finset.Ico 1 (Q + 1)) => hB q
  simp only [hL] at h2 ⊢
  have habs := BracketChain.abs_add_four_le
    (empProc P (fun x => ((f : 𝒳 → ℝ) x - C.proj 0 f x) * C.indB t 0 (C.idx 0 f) x) y)
    (∑ q ∈ Finset.Ico 1 (Q + 1), empProc P (fun y =>
      ((f : 𝒳 → ℝ) y - C.proj q f y) * C.indB t q (C.idx q f) y) y)
    (∑ q ∈ Finset.Ico 1 (Q + 1), empProc P (C.gL t q (C.idx q f)) y)
    (empProc P (fun y => ((f : 𝒳 → ℝ) y - C.proj Q f y) * C.indA t Q (C.idx Q f) y) y)
  linarith

omit [MeasurableSpace 𝒳] in
/-- The level-`0` `B`-piece is dominated by `D 1{D > t₀}` when the level-`0` bracket widths are
dominated by `D`. -/
theorem abs_sub_proj_mul_indB_zero_le {D : 𝒳 → ℝ} (hD0 : ∀ i x, C.u 0 i x - C.l 0 i x ≤ D x)
    (ht : 0 < t 0) (f : F) (x : 𝒳) :
    |((f : 𝒳 → ℝ) x - C.proj 0 f x) * C.indB t 0 (C.idx 0 f) x| ≤
      {z | t 0 < D z}.indicator D x := by
  refine (C.abs_sub_proj_mul_indB_le t 0 f x).trans ?_
  refine (C.termB_idx_le_indicator t ht f x).trans ?_
  have hw := hD0 (C.cell 0 f) x
  by_cases h : t 0 < C.u 0 (C.cell 0 f) x - C.l 0 (C.cell 0 f) x
  · rw [indicator_of_mem (show x ∈ {z | t 0 < C.u 0 (C.cell 0 f) z - C.l 0 (C.cell 0 f) z}
      from h), indicator_of_mem (show x ∈ {z | t 0 < D z} from h.trans_le hw)]
    exact hw
  · rw [indicator_of_notMem (show x ∉ {z | t 0 < C.u 0 (C.cell 0 f) z -
      C.l 0 (C.cell 0 f) z} from h)]
    by_cases h' : t 0 < D x
    · rw [indicator_of_mem (show x ∈ {z | t 0 < D z} from h')]; linarith
    · rw [indicator_of_notMem (show x ∉ {z | t 0 < D z} from h')]

/-- **The measurable majorant** of `sup_f |𝔾ₙ(f − π₀ f)|`. -/
theorem iSup_empProc_sub_proj_le_majorant (hF2 : ∀ g ∈ F, MemLp g 2 P)
    (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
    {e : ℕ → ℝ} (htail : ∀ q i, WeakTailLE P (C.u q i - C.l q i) (e q)) (ht : ∀ q, 0 < t q)
    {D : 𝒳 → ℝ} (hD : Measurable D) (hDi : Integrable D P)
    (hD0 : ∀ i x, C.u 0 i x - C.l 0 i x ≤ D x) (Q : ℕ) {n : ℕ} (y : Fin n → 𝒳) :
    (⨆ f : F, ENNReal.ofReal |empProc P (fun x => (f : 𝒳 → ℝ) x - C.proj 0 f x) y|) ≤
      ENNReal.ofReal (Real.sqrt n) * ((n : ℝ≥0∞)⁻¹ *
          ∑ i, ENNReal.ofReal ({z | t 0 < D z}.indicator D (y i))
        + ∫⁻ z, ENNReal.ofReal ({z | t 0 < D z}.indicator D z) ∂P)
      + ∑ q ∈ Finset.Ico 1 (Q + 1), (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gB t q k) y|)
      + ∑ q ∈ Finset.Ico 1 (Q + 1), (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gL t q k) y|)
      + ENNReal.ofReal (∑ q ∈ Finset.Ico 1 (Q + 1), 2 * Real.sqrt n * (4 * e q ^ 2 / t q)
          + 2 * Real.sqrt n * t Q) := by
  refine iSup_le fun f => ?_
  have hint : ∀ g ∈ F, Integrable g P := fun g hg => (hF2 g hg).integrable one_le_two
  have hp0 : Integrable (fun x => ((f : 𝒳 → ℝ) x - C.proj 0 f x) *
      C.indB t 0 (C.idx 0 f) x) P :=
    BracketChain.integrable_mul_ind ((hint f f.2).sub (hint _ (C.proj_mem 0 f)))
      (measurable_indB t hm _ _) (C.indB_nonneg t 0 _) (C.indB_le_one t 0 _)
  have hgi : Integrable ({z | t 0 < D z}.indicator D) P :=
    hDi.indicator (measurableSet_lt measurable_const hD)
  have h0 := ofReal_abs_empProc_le hp0 hgi
    (fun x => C.abs_sub_proj_mul_indB_zero_le t hD0 (ht 0) f x) y
  have h := abs_empProc_sub_proj_le t P hF2 hm htail ht Q f y
  have hc : 0 ≤ ∑ q ∈ Finset.Ico 1 (Q + 1), 2 * Real.sqrt n * (4 * e q ^ 2 / t q)
      + 2 * Real.sqrt n * t Q := by
    have := ht Q
    refine add_nonneg (Finset.sum_nonneg fun q _ => ?_) (by positivity)
    have := ht q; have := sq_nonneg (e q)
    positivity
  have hreal : |empProc P (fun x => (f : 𝒳 → ℝ) x - C.proj 0 f x) y| ≤
      |empProc P (fun x => ((f : 𝒳 → ℝ) x - C.proj 0 f x) * C.indB t 0 (C.idx 0 f) x) y|
      + ∑ q ∈ Finset.Ico 1 (Q + 1), |empProc P (C.gB t q (C.idx q f)) y|
      + ∑ q ∈ Finset.Ico 1 (Q + 1), |empProc P (C.gL t q (C.idx q f)) y|
      + (∑ q ∈ Finset.Ico 1 (Q + 1), 2 * Real.sqrt n * (4 * e q ^ 2 / t q)
        + 2 * Real.sqrt n * t Q) := by
    rw [Finset.sum_add_distrib] at h
    linarith
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_add (by positivity) hc,
    ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  gcongr with q hq q hq
  · exact le_iSup (fun k => ENNReal.ofReal |empProc P (C.gB t q k) y|) _
  · exact le_iSup (fun k => ENNReal.ofReal |empProc P (C.gL t q k) y|) _

end Chain

/-! ### The outer expectation -/

/-- The square root `√L(M_q)` of `1 + log` of the number of level-`q` index tuples. -/
noncomputable def sqrtLogCard (q : ℕ) : ℝ := Real.sqrt (entropyLog (Fintype.card (Tup C.N q)))

/-- The truncation levels `t_q = √n e_q / √L(M_{q+1})`, `e_q = c / 2^q`, of the proof of
Theorem 2.5.8 (p. 196, with `a_q = e_q / √L(M_{q+1})`), with `L = 1 + log` in place of `log`, so
that `a_q` is defined when `N_{q+1} = 1`, where the printed `a_q = 2^{-q}/√(log N_{q+1})`
(p. 196) divides by `log 1 = 0`. -/
noncomputable def thr (c : ℝ) (n : ℕ) (q : ℕ) : ℝ :=
  Real.sqrt n * (c / 2 ^ q / C.sqrtLogCard (q + 1))

theorem one_le_sqrtLogCard (q : ℕ) : 1 ≤ C.sqrtLogCard q :=
  Real.one_le_sqrt.2 (one_le_entropyLog _)

theorem sqrtLogCard_mono (hN : ∀ q, 0 < C.N q) (q : ℕ) :
    C.sqrtLogCard q ≤ C.sqrtLogCard (q + 1) := by
  unfold sqrtLogCard
  refine Real.sqrt_le_sqrt (entropyLog_mono ?_)
  rw [Tup.card, Tup.card, Fin.prod_univ_castSucc (n := q + 1)]
  simp only [Fin.val_castSucc, Fin.val_last]
  exact Nat.le_mul_of_pos_right _ (hN _)

theorem thr_pos {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n) (q : ℕ) : 0 < C.thr c n q := by
  have := C.one_le_sqrtLogCard (q + 1)
  have : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  unfold thr; positivity

theorem ofReal_indicator_eq (D : 𝒳 → ℝ) (τ : ℝ) (z : 𝒳) :
    ENNReal.ofReal ({z | τ < D z}.indicator D z) =
      {z | τ < D z}.indicator (fun z => ENNReal.ofReal (D z)) z := by
  by_cases hz : τ < D z
  · rw [indicator_of_mem (show z ∈ {z | τ < D z} from hz),
      indicator_of_mem (show z ∈ {z | τ < D z} from hz)]
  · rw [indicator_of_notMem (show z ∉ {z | τ < D z} from hz),
      indicator_of_notMem (show z ∉ {z | τ < D z} from hz), ENNReal.ofReal_zero]

section Outer

variable [MeasurableSpace 𝒳] {C} (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- **The chaining bound of Theorem 2.5.8** (proof, pp. 196–197). For a chain of prescribed
cells over `F` whose level-`q` bracket widths have weak `L₂` size `e_q = c / 2^q` (tail form) and
whose level-`q` cells have `L₂(P)`-diameter at most `e_q`, with level-`0` widths dominated by a
measurable integrable `D`, for every `n ≥ 1` and every `Q`:
`E* sup_f |𝔾ₙ(f − π₀ f)| ≤ 2 √n P(D 1{D > t₀}) + 26 Σ_{1 ≤ q ≤ Q} e_q √L(M_{q+1}) + 2 n e_Q`,
with the thresholds `t_q = C.thr c n q`. Non-vacuity: the hypotheses hold for the chains built in
`EmpiricalProcess.Donsker.WeakEnvelopeDonsker` (`WeakL2LevelCover.diffChain`), for instance for the
spike class of `EmpiricalProcess.Donsker.WeakEnvelopeSpike`. -/
theorem outerLIntegral_iSup_empProc_sub_proj_le (hF : ∀ g ∈ F, Measurable g)
    (hF2 : ∀ g ∈ F, MemLp g 2 P) (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
    {c : ℝ} (hc : 0 < c) (htail : ∀ q i, WeakTailLE P (C.u q i - C.l q i) (c / 2 ^ q))
    (hdiam : ∀ q (f g : F), C.cell q f = C.cell q g →
      eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P ≤ ENNReal.ofReal (c / 2 ^ q))
    (hN : ∀ q, 0 < C.N q) {D : 𝒳 → ℝ} (hD : Measurable D) (hDi : Integrable D P)
    (hD0 : ∀ i x, C.u 0 i x - C.l 0 i x ≤ D x) {n : ℕ} (hn : 0 < n) (Q : ℕ) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun y => ⨆ f : F, ENNReal.ofReal |empProc P (fun x => (f : 𝒳 → ℝ) x - C.proj 0 f x) y|)
      ≤ 2 * (ENNReal.ofReal (Real.sqrt n) *
          ∫⁻ z, {z | C.thr c n 0 < D z}.indicator (fun z => ENNReal.ofReal (D z)) z ∂P)
        + ENNReal.ofReal (26 * ∑ q ∈ Finset.Ico 1 (Q + 1), c / 2 ^ q * C.sqrtLogCard (q + 1)
          + 2 * n * (c / 2 ^ Q)) := by
  set t := C.thr c n with htdef
  set e : ℕ → ℝ := fun q => c / 2 ^ q with hedef
  have ht : ∀ q, 0 < t q := C.thr_pos hc hn
  have he : ∀ q, 0 < e q := fun q => by simp only [hedef]; positivity
  have hne : ∀ q, Nonempty (Tup C.N q) := fun q => ⟨fun p => ⟨0, hN p⟩⟩
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set g0E : 𝒳 → ℝ≥0∞ := {z | t 0 < D z}.indicator (fun z => ENNReal.ofReal (D z)) with hg0E
  have hg0m : Measurable g0E :=
    (ENNReal.measurable_ofReal.comp hD).indicator (measurableSet_lt measurable_const hD)
  have hg0eq : ∀ z, ENNReal.ofReal ({z | t 0 < D z}.indicator D z) = g0E z := fun z =>
    ofReal_indicator_eq D (t 0) z
  -- the majorant
  have mBd : Measurable fun y : Fin n → 𝒳 => ENNReal.ofReal (Real.sqrt n) *
      ((n : ℝ≥0∞)⁻¹ * ∑ i, g0E (y i) + ∫⁻ z, g0E z ∂P) :=
    measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hg0m.comp (measurable_pi_apply i))).add measurable_const)
  have mB : ∀ q, Measurable fun y : Fin n → 𝒳 =>
      ⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gB t q k) y| := fun q =>
    BracketChain.measurable_iSup_abs_empProc (P := P) (C.gB t q) (measurable_gB t hm q) n
  have mL : ∀ q, Measurable fun y : Fin n → 𝒳 =>
      ⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gL t q k) y| := fun q =>
    BracketChain.measurable_iSup_abs_empProc (P := P) (C.gL t q) (measurable_gL t hF hm q) n
  have mSB := Finset.measurable_sum (Finset.Ico 1 (Q + 1)) fun q _ => mB q
  have mSL := Finset.measurable_sum (Finset.Ico 1 (Q + 1)) fun q _ => mL q
  have hpt : ∀ y : Fin n → 𝒳,
      (⨆ f : F, ENNReal.ofReal |empProc P (fun x => (f : 𝒳 → ℝ) x - C.proj 0 f x) y|) ≤
      ENNReal.ofReal (Real.sqrt n) * ((n : ℝ≥0∞)⁻¹ * ∑ i, g0E (y i) + ∫⁻ z, g0E z ∂P)
      + ∑ q ∈ Finset.Ico 1 (Q + 1),
          (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gB t q k) y|)
      + ∑ q ∈ Finset.Ico 1 (Q + 1),
          (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gL t q k) y|)
      + ENNReal.ofReal (∑ q ∈ Finset.Ico 1 (Q + 1), 2 * Real.sqrt n * (4 * e q ^ 2 / t q)
          + 2 * Real.sqrt n * t Q) := by
    intro y
    have h := iSup_empProc_sub_proj_le_majorant t P hF2 hm htail ht hD hDi hD0 Q y
    simp only [hg0eq] at h
    exact h
  refine (outerLIntegral_le_lintegral (((mBd.add mSB).add mSL).add measurable_const)
    hpt).trans ?_
  simp only [Pi.add_apply]
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ mSL,
    lintegral_add_right _ mSB, lintegral_finsetSum _ fun q _ => mB q,
    lintegral_finsetSum _ fun q _ => mL q, lintegral_const, measure_univ, mul_one]
  -- the root term
  have hroot : ∫⁻ y, ENNReal.ofReal (Real.sqrt n) *
      ((n : ℝ≥0∞)⁻¹ * ∑ i, g0E (y i) + ∫⁻ z, g0E z ∂P) ∂Pn =
      2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, g0E z ∂P) := by
    have hm' : Measurable fun y : Fin n → 𝒳 => (n : ℝ≥0∞)⁻¹ * ∑ i, g0E (y i) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ => hg0m.comp (measurable_pi_apply i))
    rw [lintegral_const_mul _ (hm'.add_const _), lintegral_add_right _ measurable_const,
      lintegral_pi_mean P hg0m hn, lintegral_const, measure_univ, mul_one]
    ring
  rw [hroot]
  -- one level
  have hlev : ∀ q ∈ Finset.Ico 1 (Q + 1),
      (∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gB t q k) y|) ∂Pn)
        + ENNReal.ofReal (2 * Real.sqrt n * (4 * e q ^ 2 / t q))
        + (∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gL t q k) y|) ∂Pn)
      ≤ ENNReal.ofReal (26 * (e q * C.sqrtLogCard (q + 1))) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ico.1 hq).1
    have := hne q
    set s1 := C.sqrtLogCard q with hs1
    set s2 := C.sqrtLogCard (q + 1) with hs2
    have hs1p : 0 < s1 := lt_of_lt_of_le one_pos (C.one_le_sqrtLogCard q)
    have h12 : s1 ≤ s2 := C.sqrtLogCard_mono hN q
    have hL : Real.sqrt (1 + Real.log (Fintype.card (Tup C.N q))) = s1 := rfl
    have hL2 : 1 + Real.log (Fintype.card (Tup C.N q)) = s1 ^ 2 := by
      rw [← hL, Real.sq_sqrt (by linarith [Real.log_natCast_nonneg (Fintype.card (Tup C.N q))])]
    have hq' : q - 1 + 1 = q := Nat.sub_add_cancel hq1
    have hepred : e (q - 1) = 2 * e q := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, hq'.symm⟩
      simp only [hedef, Nat.add_sub_cancel, pow_succ]
      field_simp
    have htpred : t (q - 1) = Real.sqrt n * (2 * e q / s1) := by
      simp only [htdef, thr, hq', hs1]
      rw [← hepred]
    have htq : t q = Real.sqrt n * (e q / s2) := rfl
    -- `B`-pieces
    have hσB : 0 < 3 * e q * s2 / s1 := by
      have := he q; have := hs1p.trans_le h12; positivity
    have hB := lintegral_iSup_empProc_le_of_bounded P (C.gB t q) (measurable_gB t hm q)
      hσB (ht (q - 1)) (fun k x => C.abs_gB_le t hq1 (ht _).le k x)
      (fun k => (integral_sq_gB_le t P hm htail hq1 ht k).trans (by
        rw [htpred, htq]; exact thr_mul_le_sq (he q) hs1p h12 hsn)) hn
    -- links
    have hL' := lintegral_iSup_empProc_le_of_bounded P (C.gL t q) (measurable_gL t hF hm q)
      (he (q - 1)) (ht (q - 1)) (fun k x => C.abs_gL_le t (ht _).le k x)
      (fun k => integral_sq_gL_le t P hF hF2 hm hdiam (fun q => (he q).le) q k) hn
    rw [hL, hL2, htpred] at hB
    rw [hL, hL2, htpred, hepred] at hL'
    calc (∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gB t q k) y|) ∂Pn)
          + ENNReal.ofReal (2 * Real.sqrt n * (4 * e q ^ 2 / t q))
          + (∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gL t q k) y|) ∂Pn)
        ≤ ENNReal.ofReal (2 * (3 * e q * s2 / s1) * s1 + 2 * (Real.sqrt n * (2 * e q / s1) /
              Real.sqrt n) * s1 ^ 2)
          + ENNReal.ofReal (2 * Real.sqrt n * (4 * e q ^ 2 / (Real.sqrt n * (e q / s2))))
          + ENNReal.ofReal (2 * (2 * e q) * s1 + 2 * (Real.sqrt n * (2 * e q / s1) /
              Real.sqrt n) * s1 ^ 2) := by
          rw [htq] at *
          gcongr
      _ = ENNReal.ofReal ((2 * (3 * e q * s2 / s1) * s1 + 2 * (Real.sqrt n * (2 * e q / s1) /
              Real.sqrt n) * s1 ^ 2
            + 2 * Real.sqrt n * (4 * e q ^ 2 / (Real.sqrt n * (e q / s2))))
            + (2 * (2 * e q) * s1 + 2 * (Real.sqrt n * (2 * e q / s1) /
              Real.sqrt n) * s1 ^ 2)) := by
          have := he q; have hs2p := hs1p.trans_le h12
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (26 * (e q * s2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := level_bound_le (he q) hs1p h12 hsn
          linarith
  -- assembling the levels
  have hmean0 : ∀ q ∈ Finset.Ico 1 (Q + 1), 0 ≤ 2 * Real.sqrt n * (4 * e q ^ 2 / t q) :=
    fun q _ => by have := ht q; have := sq_nonneg (e q); positivity
  have hrem0 : 0 ≤ 2 * Real.sqrt n * t Q := by have := ht Q; positivity
  rw [ENNReal.ofReal_add (Finset.sum_nonneg hmean0) hrem0,
    ENNReal.ofReal_sum_of_nonneg hmean0]
  have hsum : ∑ q ∈ Finset.Ico 1 (Q + 1),
        ∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gB t q k) y|) ∂Pn
      + ∑ q ∈ Finset.Ico 1 (Q + 1),
        ∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gL t q k) y|) ∂Pn
      + ∑ q ∈ Finset.Ico 1 (Q + 1), ENNReal.ofReal (2 * Real.sqrt n * (4 * e q ^ 2 / t q))
      ≤ ENNReal.ofReal (26 * ∑ q ∈ Finset.Ico 1 (Q + 1), c / 2 ^ q * C.sqrtLogCard (q + 1)) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun q _ => by
      have := C.one_le_sqrtLogCard (q + 1); positivity), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    have := hlev q hq
    calc _ = (∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gB t q k) y|) ∂Pn)
          + ENNReal.ofReal (2 * Real.sqrt n * (4 * e q ^ 2 / t q))
          + (∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gL t q k) y|) ∂Pn) := by ring
      _ ≤ _ := this
  have hremle : ENNReal.ofReal (2 * Real.sqrt n * t Q) ≤ ENNReal.ofReal (2 * n * (c / 2 ^ Q)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hs := C.one_le_sqrtLogCard (Q + 1)
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hcQ : 0 < c / 2 ^ Q := by positivity
    simp only [htdef, thr]
    calc 2 * Real.sqrt n * (Real.sqrt n * (c / 2 ^ Q / C.sqrtLogCard (Q + 1)))
        = 2 * (Real.sqrt n * Real.sqrt n) * (c / 2 ^ Q / C.sqrtLogCard (Q + 1)) := by ring
      _ = 2 * n * (c / 2 ^ Q / C.sqrtLogCard (Q + 1)) := by rw [hsq]
      _ ≤ 2 * n * (c / 2 ^ Q) :=
          mul_le_mul_of_nonneg_left (div_le_self hcQ.le hs) (by positivity)
  have hfin : 0 ≤ 26 * ∑ q ∈ Finset.Ico 1 (Q + 1), c / 2 ^ q * C.sqrtLogCard (q + 1) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ => ?_)
    have := C.one_le_sqrtLogCard (q + 1); positivity
  rw [ENNReal.ofReal_add hfin (by positivity)]
  calc 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, g0E z ∂P)
        + ∑ q ∈ Finset.Ico 1 (Q + 1),
          ∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gB t q k) y|) ∂Pn
        + ∑ q ∈ Finset.Ico 1 (Q + 1),
          ∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gL t q k) y|) ∂Pn
        + (∑ q ∈ Finset.Ico 1 (Q + 1), ENNReal.ofReal (2 * Real.sqrt n * (4 * e q ^ 2 / t q))
          + ENNReal.ofReal (2 * Real.sqrt n * t Q))
      = 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, g0E z ∂P)
        + (∑ q ∈ Finset.Ico 1 (Q + 1),
          ∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gB t q k) y|) ∂Pn
        + ∑ q ∈ Finset.Ico 1 (Q + 1),
          ∫⁻ y, (⨆ k : Tup C.N q, ENNReal.ofReal |empProc P (C.gL t q k) y|) ∂Pn
        + ∑ q ∈ Finset.Ico 1 (Q + 1), ENNReal.ofReal (2 * Real.sqrt n * (4 * e q ^ 2 / t q)))
        + ENNReal.ofReal (2 * Real.sqrt n * t Q) := by ring
    _ ≤ 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, g0E z ∂P)
        + ENNReal.ofReal (26 * ∑ q ∈ Finset.Ico 1 (Q + 1), c / 2 ^ q * C.sqrtLogCard (q + 1))
        + ENNReal.ofReal (2 * n * (c / 2 ^ Q)) := by gcongr
    _ = _ := by ring

end Outer

end CellChain

end EmpiricalProcess
