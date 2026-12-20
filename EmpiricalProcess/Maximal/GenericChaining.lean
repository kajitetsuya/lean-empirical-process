/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Chaining
import EmpiricalProcess.Maximal.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Generic chaining

van der Vaart and Wellner (2023), §2.2.5, pp. 154–160: Theorem 2.2.14 and Lemma 2.2.15.

A sequence `T₀, T₁, …` of subsets of a semimetric space `T` (infinite distances allowed: a
pseudo-emetric space, a generalization) is `ψ`-admissible if `|T₀| = 1` and
`|Tⱼ| ≤ ψ(4ʲ)` for `j ≥ 1` (p. 154). For a separable process with `‖X_s − X_t‖_ψ ≤ C d(s, t)`,
Theorem 2.2.14 bounds `‖sup_{s,t} |X_s − X_t|‖_φ` by
`K C (sup_t ∑ⱼ d(t, Tⱼ) 4ʲ + ∑ⱼ ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ)`, and for `ψ = φ = ψ_p` by
`K C sup_t ∑ⱼ d(t, Tⱼ) 4ʲ`. Lemma 2.2.15 constructs admissible sequences whose series is bounded
by a constant multiple of the entropy integral `∫₀^{diam T} ψ⁻¹(N(ε, T, d)) dε`.

## Main declarations

* `IsAdmissibleSeq`, `chainSum`, `chainAvg`: the admissible sequences and the two series of
  Theorem 2.2.14; `gammaFunctional`: `γ_p(T, d)` (p. 160).
* `ChainingCompatible φ ψ c`: the condition `φ(y / x) ≤ ψ(y) / ψ(x)` for `y ≥ c x`, `x ≥ 1`.
* `IsYoung.exists_genericChaining`: Theorem 2.2.14, general `φ`, `ψ`.
* `genericChaining_psiExp`: Theorem 2.2.14, exponential case `ψ = ψ_p`, with constant `180`.
* `IsYoung.exists_admissible_le_coveringNumberIntegral`: Lemma 2.2.15.
* `iSup_chainSum_le`, `IsAdmissibleSeq.chainAvg_le`: both series of Theorem 2.2.14 are bounded by
  `∑ⱼ sup_t d(t, Tⱼ) 4ʲ` (p. 157); `IsYoung.exists_genericChaining_coveringNumberIntegral` and
  `exists_genericChaining_psiExp_coveringNumberIntegral`: Theorem 2.2.14 with Lemma 2.2.15, the
  entropy bound with covering numbers (cf. the alternative proof of Corollary 2.2.5 mentioned
  on p. 158; Corollary 2.2.5 itself, with packing numbers, is not derived here).

## Implementation notes

* Separability is as in `EmpiricalProcess.Maximal.Chaining`: the supremum over `T` is almost
  surely the supremum over a countable set. The bound is proved for finite index sets and
  extended by monotone convergence.
* The book reduces to `T = Tₖ₊₁` by enlarging the sets `Tⱼ`. Here the chains of depth `k` end in
  the finite index set `F` itself; the corresponding extra term of the second series is
  `ψ(4ᵏ⁺¹)⁻¹ ∑_{t ∈ F} d(t, Tₖ) 4ᵏ⁺¹`, which tends to zero as `k → ∞`, while the cardinality
  bounds of admissibility are used (in the exponential case) only up to level `k`.
* The chain lengths satisfy `∑ⱼ d(tⱼ₊₁, tⱼ) 4ʲ⁺¹ ≤ 10 ∑ⱼ d(t, Tⱼ) 4ʲ` (`sum_edist_chainPt_le`);
  the book's constant is `16`.
* Constants are explicit: `2 (14 + 10 c κ_φ)` in the general case, with `κ_φ` a bound for the
  `φ`-norm of constants, and `180` in the exponential case. The increment constant `C` enters as a
  factor.
* The covering numbers of Lemma 2.2.15 are Mathlib's `Metric.coveringNumber` (closed balls with
  centers in `T`).
* Theorem 2.2.16 (modulus version) and Problem 2.2.27 are in
  `EmpiricalProcess.Maximal.GenericChainingModulus`. Lemma 2.2.17, Problems 2.2.18–2.2.19 and
  the partition form are in `EmpiricalProcess.Maximal.GenericChainingPartitions`; Theorem 2.2.19
  is in `EmpiricalProcess.Maximal.GenericChainingTwoMetrics`; the lower inequality of
  Proposition 2.2.18 is in `EmpiricalProcess.Maximal.MajorizingMeasureLower` (finite sets) and
  `EmpiricalProcess.Maximal.MajorizingMeasureGeneral` (general Gaussian processes).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ψ φ : ℝ → ℝ}

namespace IsYoung

/-- The Orlicz norm is attained: `‖Y‖_ψ ≤ m` implies `E ψ(Y / m) ≤ 1`, for every `m ∈ [0, ∞]`
(with `Y / 0 = ∞` on `{Y > 0}` and `Y / ∞ = 0`). -/
theorem lintegral_youngExt_div_le_one (hψ : IsYoung ψ) {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y μ)
    {m : ℝ≥0∞} (hm : orliczNormENN ψ Y μ ≤ m) : ∫⁻ ω, youngExt ψ (Y ω / m) ∂μ ≤ 1 := by
  by_cases htop : m = ⊤
  · subst htop
    simp [hψ.youngExt_zero]
  set C : ℕ → ℝ≥0 := fun n => m.toNNReal + ((n : ℝ≥0) + 1)⁻¹ with hC
  have hmC : ∀ n, orliczNormENN ψ Y μ < C n := by
    intro n
    refine lt_of_le_of_lt hm ?_
    rw [hC, ENNReal.coe_add, ENNReal.coe_toNNReal htop]
    exact ENNReal.lt_add_right htop (by positivity)
  have hinf : (⨅ n, (C n : ℝ≥0∞)) = m := by
    rw [hC]
    simp only [ENNReal.coe_add, ENNReal.coe_toNNReal htop]
    rw [← ENNReal.add_iInf]
    have : (⨅ n : ℕ, (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) = 0 := by
      refine le_antisymm ?_ zero_le
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
      refine (iInf_le _ n).trans ?_
      rw [zero_add]
      refine le_trans ?_ hn.le
      rw [ENNReal.coe_inv (by positivity)]
      push_cast
      exact ENNReal.inv_le_inv.2 le_self_add
    rw [this, add_zero]
  have hmono : ∀ ω, Monotone fun n => youngExt ψ (Y ω / C n) := by
    intro ω i j hij
    refine hψ.monotone_youngExt (ENNReal.div_le_div_left ?_ _)
    simp only [hC]
    gcongr
  have hsup : ∀ ω, youngExt ψ (Y ω / m) = ⨆ n, youngExt ψ (Y ω / C n) := by
    intro ω
    rw [← hψ.youngExt_iSup]
    congr 1
    rw [← hinf, div_eq_mul_inv, ENNReal.inv_iInf, ENNReal.mul_iSup]
    rfl
  simp_rw [hsup]
  rw [lintegral_iSup' (f := fun n ω => youngExt ψ (Y ω / C n))
    (fun n => hψ.measurable_youngExt.comp_aemeasurable (hY.div_const _))
    (Eventually.of_forall hmono)]
  exact iSup_le fun n => hψ.lintegral_le_one_of_lt (hmC n)

/-- If `E ψ(Y / 0) ≤ 1` then `Y = 0` almost surely. -/
theorem ae_eq_zero_of_lintegral_div_zero (hψ : IsYoung ψ) {Y : Ω → ℝ≥0∞}
    (hY : AEMeasurable Y μ) (h : ∫⁻ ω, youngExt ψ (Y ω / 0) ∂μ ≤ 1) : ∀ᵐ ω ∂μ, Y ω = 0 := by
  have hm : AEMeasurable (fun ω => youngExt ψ (Y ω / 0)) μ :=
    hψ.measurable_youngExt.comp_aemeasurable (hY.div_const _)
  have h1 := (mul_meas_ge_le_lintegral₀ hm ⊤).trans h
  have h0 : μ {ω | ⊤ ≤ youngExt ψ (Y ω / 0)} = 0 := by
    by_contra hne
    rw [ENNReal.top_mul hne] at h1
    exact absurd h1 (by simp)
  refine measure_mono_null (fun ω hω => ?_) h0
  simp only [mem_ofPred_eq] at hω ⊢
  rw [ENNReal.div_zero hω]
  simp

/-- Conversely, `E ψ(Y / m) ≤ 1` gives `‖Y‖_ψ ≤ m`, for every `m ∈ [0, ∞]`. -/
theorem orliczNormENN_le_of_lintegral (hψ : IsYoung ψ) {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y μ)
    {m : ℝ≥0∞} (h : ∫⁻ ω, youngExt ψ (Y ω / m) ∂μ ≤ 1) : orliczNormENN ψ Y μ ≤ m := by
  by_cases htop : m = ⊤
  · simp [htop]
  rcases eq_or_ne m 0 with rfl | h0
  · have hz := hψ.ae_eq_zero_of_lintegral_div_zero hY h
    refine (hψ.orliczNormENN_mono_ae (Z := fun _ => 0) ?_).trans
      (le_of_eq hψ.orliczNormENN_zero)
    filter_upwards [hz] with ω hω
    rw [hω]
  · have := orliczNormENN_le (μ := μ) (ψ := ψ) (Y := Y) (C := m.toNNReal)
      (ENNReal.toNNReal_pos h0 htop) (by rwa [ENNReal.coe_toNNReal htop])
    rwa [ENNReal.coe_toNNReal htop] at this

/-- The Orlicz norm of a constant: `‖a‖_ψ ≤ κ a` under a probability measure, with `κ` depending
only on `ψ`. -/
theorem exists_orliczNormENN_const_le (hψ : IsYoung ψ) : ∃ κ : ℝ≥0, ∀ {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ≥0∞),
    orliczNormENN ψ (fun _ => a) μ ≤ κ * a := by
  obtain ⟨x₀, hx₀, hψx₀⟩ := hψ.exists_pos
  set τ : ℝ := min 1 (1 / ψ x₀) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτψ : ψ (τ * x₀) ≤ 1 := by
    refine (hψ.le_mul_self hτ0.le (min_le_left _ _) hx₀.le).trans ?_
    calc τ * ψ x₀ ≤ 1 / ψ x₀ * ψ x₀ := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  refine ⟨(τ * x₀).toNNReal⁻¹, fun {Ω} _ μ _ a => ?_⟩
  have hpos : 0 < (τ * x₀).toNNReal := Real.toNNReal_pos.2 (by positivity)
  refine hψ.orliczNormENN_le_of_lintegral aemeasurable_const ?_
  rw [lintegral_const, measure_univ, mul_one]
  by_cases ha : a = 0
  · simp [ha, hψ.youngExt_zero]
  by_cases hat : a = ⊤
  · rw [hat, ENNReal.mul_top (by simpa using hpos.ne')]
    simp [hψ.youngExt_zero]
  have : a / (((τ * x₀).toNNReal⁻¹ : ℝ≥0) * a : ℝ≥0∞) = ((τ * x₀).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_inv hpos.ne', ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inr hat) (Or.inr ha), inv_inv,
      mul_assoc, ENNReal.inv_mul_cancel ha hat, mul_one]
  rw [this, youngExt_coe, Real.coe_toNNReal _ (mul_pos hτ0 hx₀).le]
  exact ENNReal.ofReal_le_one.2 hτψ

/-- Convexity on `[0, ∞]` with weights of total mass at most one. -/
theorem youngExt_add_le' (hψ : IsYoung ψ) {a b : ℝ≥0∞} (hab : a + b ≤ 1) (y z : ℝ≥0∞) :
    youngExt ψ (a * y + b * z) ≤ a * youngExt ψ y + b * youngExt ψ z := by
  set s := a + b with hs
  rcases eq_or_ne s 0 with h0 | h0
  · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 h0
    simp [hψ.youngExt_zero]
  have hst : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hab
  have hsum : a / s + b / s = 1 := by
    rw [ENNReal.div_add_div_same, ENNReal.div_self h0 hst]
  have ha : a = s * (a / s) := (ENNReal.mul_div_cancel h0 hst).symm
  have hb : b = s * (b / s) := (ENNReal.mul_div_cancel h0 hst).symm
  calc youngExt ψ (a * y + b * z) = youngExt ψ (s * (a / s * y + b / s * z)) := by
        congr 1
        conv_lhs => rw [ha, hb]
        ring
    _ ≤ s * youngExt ψ (a / s * y + b / s * z) := hψ.youngExt_mul_le hab _
    _ ≤ s * (a / s * youngExt ψ y + b / s * youngExt ψ z) := by
        gcongr; exact hψ.youngExt_add_le hsum y z
    _ = a * youngExt ψ y + b * youngExt ψ z := by
        conv_rhs => rw [ha, hb]
        ring

/-- **Jensen's inequality** on `[0, ∞]` for finitely many weights of total mass at most one:
`ψ(∑ λᵢ yᵢ) ≤ ∑ λᵢ ψ(yᵢ)`. -/
theorem youngExt_sum_le (hψ : IsYoung ψ) {ι : Type*} (s : Finset ι) {l : ι → ℝ≥0∞}
    (y : ι → ℝ≥0∞) (hl : ∑ i ∈ s, l i ≤ 1) :
    youngExt ψ (∑ i ∈ s, l i * y i) ≤ ∑ i ∈ s, l i * youngExt ψ (y i) := by
  classical
  induction s using Finset.induction_on generalizing l with
  | empty => simp [hψ.youngExt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hl
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    set L := ∑ i ∈ s, l i with hL
    rcases eq_or_ne L 0 with h0 | h0
    · have hz : ∀ i ∈ s, l i = 0 := fun i hi => (Finset.sum_eq_zero_iff.1 h0) i hi
      have h1 : ∑ i ∈ s, l i * y i = 0 := Finset.sum_eq_zero fun i hi => by simp [hz i hi]
      have h2 : ∑ i ∈ s, l i * youngExt ψ (y i) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [hz i hi]
      rw [h1, h2, add_zero, add_zero]
      exact hψ.youngExt_mul_le (le_trans le_self_add hl) _
    have hLt : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self hl)
    have hsplit : ∀ f : ι → ℝ≥0∞, ∑ i ∈ s, l i * f i = L * ∑ i ∈ s, l i / L * f i := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ENNReal.mul_div_cancel h0 hLt]
    have hl' : ∑ i ∈ s, l i / L ≤ 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← hL, ENNReal.mul_inv_cancel h0 hLt]
    rw [hsplit y, hsplit (fun i => youngExt ψ (y i))]
    refine (hψ.youngExt_add_le' hl _ _).trans ?_
    gcongr
    exact ih hl'

end IsYoung

/-! ### Admissible sequences and the generic chaining functionals -/

section Defs

variable {T : Type*} [PseudoEMetricSpace T]

/-- A sequence `T₀, T₁, …` of subsets of `T` is `ψ`-admissible (p. 154) if `|T₀| = 1` and
`|Tⱼ| ≤ ψ(4ʲ)` for every `j ≥ 1`. -/
def IsAdmissibleSeq (ψ : ℝ → ℝ) (S : ℕ → Set T) : Prop :=
  (S 0).encard = 1 ∧ ∀ j, 1 ≤ j → ((S j).encard : ℝ≥0∞) ≤ ENNReal.ofReal (ψ (4 ^ j))

/-- The series `∑ⱼ d(t, Tⱼ) 4ʲ` in the first term of the bound of Theorem 2.2.14 (p. 155). -/
noncomputable def chainSum (S : ℕ → Set T) (t : T) : ℝ≥0∞ :=
  ∑' j, infEDist t (S j) * 4 ^ j

/-- The second term of the bound of Theorem 2.2.14 (p. 155):
`∑ⱼ ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ`. -/
noncomputable def chainAvg (ψ : ℝ → ℝ) (S : ℕ → Set T) : ℝ≥0∞ :=
  ∑' j, (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ * ∑' u : S (j + 1), infEDist (u : T) (S j) * 4 ^ j

end Defs

/-! ### Chains -/

section Chains

variable {T : Type*}

/-- The library's chain iteration: `chainIter π k t n` is the point reached from `t` after `n`
projections `π k, π (k - 1), …`. -/
def chainIter (π : ℕ → T → T) (k : ℕ) (t : T) : ℕ → T
  | 0 => t
  | n + 1 => π (k - n) (chainIter π k t n)

/-- The library's chain points: `chainPt π k t j = tⱼ` in the chain `t = tₖ₊₁, tₖ, …, t₀` with
`tⱼ = πⱼ tⱼ₊₁` of the proof of Theorem 2.2.14 (p. 155). -/
def chainPt (π : ℕ → T → T) (k : ℕ) (t : T) (j : ℕ) : T :=
  chainIter π k t (k + 1 - j)

theorem chainPt_top (π : ℕ → T → T) (k : ℕ) (t : T) : chainPt π k t (k + 1) = t := by
  simp [chainPt, chainIter]

theorem chainPt_succ (π : ℕ → T → T) {k j : ℕ} (t : T) (hj : j ≤ k) :
    chainPt π k t j = π j (chainPt π k t (j + 1)) := by
  have h1 : k + 1 - j = (k - j) + 1 := by omega
  have h2 : k + 1 - (j + 1) = k - j := by omega
  have h3 : k - (k - j) = j := by omega
  simp only [chainPt, h1, h2, chainIter, h3]

/-- Weighted backward recursion: if `e n = 0` and `eⱼ ≤ aⱼ + 2 eⱼ₊₁` for `j < n`, then
`∑_{j ≤ n} eⱼ 4ʲ + e₀ ≤ 2 ∑_{j < n} aⱼ 4ʲ`. -/
theorem sum_mul_four_pow_le (n : ℕ) : ∀ e a : ℕ → ℝ≥0∞, e n = 0 →
    (∀ j < n, e j ≤ a j + 2 * e (j + 1)) →
    ∑ j ∈ Finset.range (n + 1), e j * 4 ^ j + e 0 ≤ 2 * ∑ j ∈ Finset.range n, a j * 4 ^ j := by
  induction n with
  | zero => intro e a h0 _; simp [h0]
  | succ n ih =>
    intro e a hn hrec
    have h := ih (fun j => e (j + 1)) (fun j => a (j + 1)) hn (fun j hj => hrec (j + 1) (by omega))
    have h0 := hrec 0 (by omega)
    rw [Finset.sum_range_succ' (fun j => e j * 4 ^ j) (n + 1),
      Finset.sum_range_succ' (fun j => a j * 4 ^ j) n]
    simp only [pow_zero, mul_one]
    have hs : ∀ f : ℕ → ℝ≥0∞, ∑ j ∈ Finset.range n.succ, f (j + 1) * 4 ^ (j + 1) =
        4 * ∑ j ∈ Finset.range n.succ, f (j + 1) * 4 ^ j := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hs' : ∑ j ∈ Finset.range n, a (j + 1) * 4 ^ (j + 1) =
        4 * ∑ j ∈ Finset.range n, a (j + 1) * 4 ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs, hs']
    calc 4 * ∑ j ∈ Finset.range n.succ, e (j + 1) * 4 ^ j + e 0 + e 0
        ≤ 4 * ∑ j ∈ Finset.range n.succ, e (j + 1) * 4 ^ j + (a 0 + 2 * e 1) +
            (a 0 + 2 * e 1) := by gcongr
      _ = 4 * (∑ j ∈ Finset.range (n + 1), e (j + 1) * 4 ^ j + e (0 + 1)) + 2 * a 0 := by ring
      _ ≤ 4 * (2 * ∑ j ∈ Finset.range n, a (j + 1) * 4 ^ j) + 2 * a 0 := by gcongr
      _ = 2 * (4 * ∑ j ∈ Finset.range n, a (j + 1) * 4 ^ j + a 0) := by ring

variable [PseudoEMetricSpace T]

/-- The geometric part of the proof of Theorem 2.2.14 (last paragraph, pp. 156–157): if every
`π j u` is a point of `Tⱼ` closest to `u`, the chain from `t` satisfies
`∑_{j ≤ k} d(tⱼ₊₁, tⱼ) 4ʲ⁺¹ ≤ 10 ∑_{j ≤ k} d(t, Tⱼ) 4ʲ`. (The book's constant is `16`.) -/
theorem sum_edist_chainPt_le {S : ℕ → Set T} {π : ℕ → T → T}
    (hπ : ∀ j u, edist u (π j u) = infEDist u (S j)) (k : ℕ) (t : T) :
    ∑ j ∈ Finset.range (k + 1), edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1) ≤
      10 * ∑ j ∈ Finset.range (k + 1), infEDist t (S j) * 4 ^ j := by
  set e : ℕ → ℝ≥0∞ := fun j => edist t (chainPt π k t j) with he
  set a : ℕ → ℝ≥0∞ := fun j => infEDist t (S j) with ha
  have hlast : e (k + 1) = 0 := by simp [he, chainPt_top]
  have hrec : ∀ j < k + 1, e j ≤ a j + 2 * e (j + 1) := by
    intro j hj
    simp only [he, ha]
    rw [chainPt_succ π t (by omega : j ≤ k)]
    set v := chainPt π k t (j + 1)
    calc edist t (π j v) ≤ edist t v + edist v (π j v) := edist_triangle _ _ _
      _ = edist t v + infEDist v (S j) := by rw [hπ]
      _ ≤ edist t v + (edist v t + infEDist t (S j)) := by
          gcongr; exact infEDist_le_edist_add_infEDist
      _ = infEDist t (S j) + 2 * edist t v := by rw [edist_comm v t]; ring
  have hmain := sum_mul_four_pow_le (k + 1) e a hlast hrec
  have hE : ∑ j ∈ Finset.range (k + 2), e j * 4 ^ j ≤
      2 * ∑ j ∈ Finset.range (k + 1), a j * 4 ^ j := le_trans le_self_add hmain
  have hlink : ∀ j, edist (chainPt π k t (j + 1)) (chainPt π k t j) ≤ e (j + 1) + e j :=
    fun j => edist_triangle_left _ _ _
  calc ∑ j ∈ Finset.range (k + 1), edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1)
      ≤ ∑ j ∈ Finset.range (k + 1), (e (j + 1) * 4 ^ (j + 1) + 4 * (e j * 4 ^ j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1)
            ≤ (e (j + 1) + e j) * 4 ^ (j + 1) := by gcongr; exact hlink j
          _ = _ := by ring
    _ = ∑ j ∈ Finset.range (k + 1), e (j + 1) * 4 ^ (j + 1) +
          4 * ∑ j ∈ Finset.range (k + 1), e j * 4 ^ j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (k + 2), e j * 4 ^ j + 4 * ∑ j ∈ Finset.range (k + 2), e j * 4 ^ j := by
        refine add_le_add ?_ (mul_le_mul_right (Finset.sum_le_sum_of_subset
          (f := fun j => e j * 4 ^ j) (Finset.range_subset_range.2 (by omega))) 4)
        rw [Finset.sum_range_succ' (fun j => e j * 4 ^ j) (k + 1)]
        exact le_self_add
    _ ≤ 2 * ∑ j ∈ Finset.range (k + 1), a j * 4 ^ j +
          4 * (2 * ∑ j ∈ Finset.range (k + 1), a j * 4 ^ j) := by gcongr
    _ = 10 * ∑ j ∈ Finset.range (k + 1), infEDist t (S j) * 4 ^ j := by ring

end Chains


/-! ### The probabilistic step for a fixed depth -/

/-- The condition `φ(y / x) ≤ ψ(y) / ψ(x)` for `y ≥ c x` and `x ≥ 1` of Theorem 2.2.14.
With Lean's convention `a / 0 = 0`, this forces `ψ > 0` on `[1, ∞)` when `φ ≠ 0`; the book's
condition is meant for such `ψ`. -/
def ChainingCompatible (φ ψ : ℝ → ℝ) (c : ℝ≥0) : Prop :=
  ∀ x y : ℝ, 1 ≤ x → (c : ℝ) * x ≤ y → φ (y / x) ≤ ψ y / ψ x

theorem four_pow_eq_ofReal (j : ℕ) : (4 : ℝ≥0∞) ^ j = ENNReal.ofReal ((4 : ℝ) ^ j) := by
  rw [ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- One link of the chain (p. 156): on the event `|Xᵤ − X_{πu}| > c d(u, πu) 4ʲ⁺¹`, the
assumption on `φ` and `ψ` gives `φ(|Xᵤ − X_{πu}| / (d 4ʲ⁺¹)) ≤ ψ(|Xᵤ − X_{πu}| / d) / ψ(4ʲ⁺¹)`. -/
theorem ChainingCompatible.youngExt_le {c : ℝ≥0} (h : ChainingCompatible φ ψ c) (hψ : IsYoung ψ)
    (hφ : IsYoung φ) {m Y : ℝ≥0∞} (hm0 : m ≠ 0) (hmt : m ≠ ⊤) (hY : Y ≠ ⊤) (j : ℕ) :
    youngExt φ ((if (c : ℝ≥0∞) * (m * 4 ^ (j + 1)) < Y then Y else 0) / (m * 4 ^ (j + 1))) ≤
      (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ * youngExt ψ (Y / m) := by
  split_ifs with hlt
  swap
  · simp [hφ.youngExt_zero]
  set x : ℝ := (4 : ℝ) ^ (j + 1) with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hx0 : 0 < x := by linarith
  have hYm : Y / m ≠ ⊤ := ENNReal.div_ne_top hY hm0
  set y : ℝ := (Y / m).toReal with hy
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hYm' : Y / m = ENNReal.ofReal y := (ENNReal.ofReal_toReal hYm).symm
  have h4 : (4 : ℝ≥0∞) ^ (j + 1) = ENNReal.ofReal x := four_pow_eq_ofReal (j + 1)
  have hdiv : Y / (m * 4 ^ (j + 1)) = ENNReal.ofReal (y / x) := by
    rw [ENNReal.ofReal_div_of_pos hx0, ← hYm', ← h4, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv, ENNReal.mul_inv (Or.inl hm0) (Or.inl hmt), mul_assoc]
  -- the event gives `c x < y`
  have hcxy : (c : ℝ) * x ≤ y := by
    have h1 : (c : ℝ≥0∞) * 4 ^ (j + 1) < Y / m := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hm0) (Or.inl hmt)]
      calc (c : ℝ≥0∞) * 4 ^ (j + 1) * m = c * (m * 4 ^ (j + 1)) := by ring
        _ < Y := hlt
    rw [hYm', h4, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h1).le
  have hkey := h x y hx1 hcxy
  rw [hdiv, youngExt_of_ne_top _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (div_nonneg hy0 hx0.le), hYm',
    youngExt_of_ne_top _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hy0]
  rcases (hψ.nonneg hx0.le).eq_or_lt with hψx | hψx
  · rw [← hψx, div_zero] at hkey
    have : φ (y / x) = 0 := le_antisymm hkey (hφ.nonneg (div_nonneg hy0 hx0.le))
    simp [this]
  · rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hψx]
    exact ENNReal.ofReal_le_ofReal hkey


section Core

variable {T : Type*} [PseudoEMetricSpace T]

/-- The core of the proof of Theorem 2.2.14 for general `ψ` (pp. 155–156), for a finite set `F`
of points, each linked to the base point `t₀` by a chain `p t (k + 1) = t, …, p t 0 = t₀` with
links `p t j = π j (p t (j + 1))`, the point `p t (j + 1)` lying in the finite set `Lev j`. With
`Λ` a bound for the weighted chain lengths `∑ⱼ C d(tⱼ₊₁, tⱼ) 4ʲ⁺¹` and `κ` a constant for the
`φ`-norm of constants,
`‖max_{t ∈ F} |X_t − X_{t₀}|‖_φ ≤ Λ + Ã + κ c Λ`, with
`Ã = ∑_{j ≤ k} ψ(4ʲ⁺¹)⁻¹ ∑_{u ∈ Lev j} C d(u, πⱼ u) 4ʲ⁺¹`, the book's `Ã`; the bound uses
`Λ + Ã` in place of the book's `A ∨ Ã`. -/
theorem orliczNormENN_iSup_chain_le (hφ : IsYoung φ) (hψ : IsYoung ψ) {c : ℝ≥0}
    (hc : ChainingCompatible φ ψ c) {κ : ℝ≥0}
    (hκ : ∀ a : ℝ≥0∞, orliczNormENN φ (fun _ => a) μ ≤ κ * a)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) (C : ℝ≥0)
    (hE : ∀ s t, ∫⁻ ω, youngExt ψ (‖X s ω - X t ω‖ₑ / (C * edist s t)) ∂μ ≤ 1)
    (π : ℕ → T → T) (p : T → ℕ → T) (k : ℕ) (F : Finset T) (Lev : ℕ → Finset T) (t₀ : T)
    (hp0 : ∀ t ∈ F, p t 0 = t₀) (hpk : ∀ t ∈ F, p t (k + 1) = t)
    (hpl : ∀ t ∈ F, ∀ j ≤ k, p t j = π j (p t (j + 1)))
    (hpL : ∀ t ∈ F, ∀ j ≤ k, p t (j + 1) ∈ Lev j) {Λ : ℝ≥0∞}
    (hΛ : ∀ t ∈ F, ∑ j ∈ Finset.range (k + 1),
      C * edist (p t (j + 1)) (p t j) * 4 ^ (j + 1) ≤ Λ) :
    orliczNormENN φ (fun ω => ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ) μ ≤
      (Λ + ∑ j ∈ Finset.range (k + 1), (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
        ∑ u ∈ Lev j, C * edist u (π j u) * 4 ^ (j + 1)) + κ * (c * Λ) := by
  classical
  set Y : ℕ → T → Ω → ℝ≥0∞ := fun j u ω => ‖X u ω - X (π j u) ω‖ₑ with hYdef
  set m : ℕ → T → ℝ≥0∞ := fun j u => C * edist u (π j u) with hm
  set w : ℕ → T → ℝ≥0∞ := fun j u => m j u * 4 ^ (j + 1) with hw
  set Z : ℕ → T → Ω → ℝ≥0∞ := fun j u ω =>
    if (c : ℝ≥0∞) * w j u < Y j u ω then Y j u ω else 0 with hZ
  set ψi : ℕ → ℝ≥0∞ := fun j => (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ with hψi
  set At : ℝ≥0∞ := ∑ j ∈ Finset.range (k + 1), ψi j * ∑ u ∈ Lev j, w j u with hAt
  set B : ℝ≥0∞ := Λ + At with hB
  set V : Ω → ℝ≥0∞ := fun ω => ⨆ t ∈ F, ∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω
    with hV
  -- measurability
  have hYm : ∀ j u, AEMeasurable (Y j u) μ := fun j u => ((hX u).sub (hX _)).enorm
  have hZm : ∀ j u, AEMeasurable (Z j u) μ := by
    intro j u
    have : Measurable fun y : ℝ≥0∞ => if (c : ℝ≥0∞) * w j u < y then y else 0 :=
      Measurable.ite measurableSet_Ioi measurable_id measurable_const
    exact this.comp_aemeasurable (hYm j u)
  have hVm : AEMeasurable V μ :=
    aemeasurable_biSup_countable (D := (F : Set T)) F.countable_toSet fun t _ =>
      Finset.aemeasurable_fun_sum _ fun j _ => hZm _ _
  -- the weights along a chain
  have hwt : ∀ t ∈ F, ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) ≤ Λ := by
    intro t ht
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (hΛ t ht)
    have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
    simp only [hw, hm]
    rw [← hpl t ht j hjk]
  -- the pointwise decomposition
  have hdec : ∀ ω, (⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ) ≤ V ω + (c : ℝ≥0∞) * Λ := by
    intro ω
    refine iSup₂_le fun t ht => ?_
    have htel : ∀ n ≤ k + 1, ‖X (p t n) ω - X (p t 0) ω‖ₑ ≤
        ∑ j ∈ Finset.range n, Y j (p t (j + 1)) ω := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ]
        have hlink : Y n (p t (n + 1)) ω = ‖X (p t (n + 1)) ω - X (p t n) ω‖ₑ := by
          simp only [hYdef]
          rw [← hpl t ht n (by omega)]
        calc ‖X (p t (n + 1)) ω - X (p t 0) ω‖ₑ
            ≤ ‖X (p t (n + 1)) ω - X (p t n) ω‖ₑ + ‖X (p t n) ω - X (p t 0) ω‖ₑ :=
              enorm_sub_le_add _ _ _
          _ ≤ Y n (p t (n + 1)) ω + ∑ j ∈ Finset.range n, Y j (p t (j + 1)) ω := by
              rw [hlink]; gcongr; exact ih (by omega)
          _ = _ := add_comm _ _
    have h1 := htel (k + 1) le_rfl
    rw [hpk t ht, hp0 t ht] at h1
    have hYZ : ∀ j u, Y j u ω ≤ Z j u ω + c * w j u := by
      intro j u
      simp only [hZ]
      split_ifs with h
      · exact le_self_add
      · exact (not_lt.1 h).trans le_add_self
    calc ‖X t ω - X t₀ ω‖ₑ ≤ ∑ j ∈ Finset.range (k + 1), Y j (p t (j + 1)) ω := h1
      _ ≤ ∑ j ∈ Finset.range (k + 1), (Z j (p t (j + 1)) ω + c * w j (p t (j + 1))) :=
          Finset.sum_le_sum fun j _ => hYZ _ _
      _ = ∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω +
            c * ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ V ω + c * Λ := by
          gcongr
          · exact le_iSup₂_of_le (f := fun t (_ : t ∈ F) =>
              ∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω) t ht le_rfl
          · exact hwt t ht
  -- the good event: links of length zero carry no increment
  have hgood : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range (k + 1), ∀ u ∈ Lev j, m j u = 0 → Y j u ω = 0 := by
    rw [eventually_all_finset]
    intro j _
    rw [eventually_all_finset]
    intro u _
    by_cases h0 : m j u = 0
    · have hE' := hE u (π j u)
      have h0' : (C : ℝ≥0∞) * edist u (π j u) = 0 := h0
      rw [h0'] at hE'
      have := hψ.ae_eq_zero_of_lintegral_div_zero (hYm j u) hE'
      filter_upwards [this] with ω hω
      exact fun _ => hω
    · exact Eventually.of_forall fun ω h => absurd h h0
  -- the dominating variable
  set R : Ω → ℝ≥0∞ := fun ω => ∑ j ∈ Finset.range (k + 1), ∑ u ∈ Lev j,
    w j u / B * (ψi j * youngExt ψ (Y j u ω / m j u)) with hR
  have hRint : ∫⁻ ω, R ω ∂μ ≤ 1 := by
    have hfm : ∀ j u, AEMeasurable (fun ω => youngExt ψ (Y j u ω / m j u)) μ := fun j u =>
      hψ.measurable_youngExt.comp_aemeasurable ((hYm j u).div_const _)
    calc ∫⁻ ω, R ω ∂μ = ∑ j ∈ Finset.range (k + 1), ∑ u ∈ Lev j,
          w j u / B * (ψi j * ∫⁻ ω, youngExt ψ (Y j u ω / m j u) ∂μ) := by
          rw [lintegral_finsetSum' _ fun j _ =>
            Finset.aemeasurable_fun_sum _ fun u _ => ((hfm j u).const_mul _).const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_finsetSum' _ fun u _ => ((hfm j u).const_mul _).const_mul _]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [lintegral_const_mul'' _ ((hfm j u).const_mul _), lintegral_const_mul'' _ (hfm j u)]
      _ ≤ ∑ j ∈ Finset.range (k + 1), ∑ u ∈ Lev j, w j u / B * (ψi j * 1) := by
          gcongr with j _ u _
          exact hE u (π j u)
      _ = At / B := by
          rw [hAt, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [div_eq_mul_inv]
          ring
      _ ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  -- Jensen's inequality along each chain
  have hpt : ∀ᵐ ω ∂μ, youngExt φ (V ω / B) ≤ R ω := by
    filter_upwards [hgood] with ω hω
    by_cases hBt : B = ⊤
    · rw [hBt, ENNReal.div_top, hφ.youngExt_zero]
      exact zero_le
    have hVB : V ω / B = ⨆ t ∈ F, (∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω) / B := by
      simp only [hV, ENNReal.iSup_div]
    rw [hVB, hφ.youngExt_iSup]
    refine iSup_le fun t => ?_
    rw [hφ.youngExt_iSup]
    refine iSup_le fun ht => ?_
    have hwB : ∀ j ∈ Finset.range (k + 1), w j (p t (j + 1)) ≤ B := fun j hj =>
      (Finset.single_le_sum (f := fun j => w j (p t (j + 1))) (fun _ _ => zero_le) hj).trans
        ((hwt t ht).trans le_self_add)
    have hwtop : ∀ j ∈ Finset.range (k + 1), w j (p t (j + 1)) ≠ ⊤ := fun j hj =>
      ne_top_of_le_ne_top hBt (hwB j hj)
    have hsum1 : ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) / B ≤ 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact (hwt t ht).trans le_self_add)
    have hrepr : (∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω) / B =
        ∑ j ∈ Finset.range (k + 1),
          w j (p t (j + 1)) / B * (Z j (p t (j + 1)) ω / w j (p t (j + 1))) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hw0 : w j (p t (j + 1)) = 0
      · have hm0 : m j (p t (j + 1)) = 0 := by
          have : m j (p t (j + 1)) * 4 ^ (j + 1) = 0 := hw0
          simpa using this
        have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
        have hY0 := hω j hj _ (hpL t ht j hjk) hm0
        have hZ0 : Z j (p t (j + 1)) ω = 0 := by simp [hZ, hY0]
        rw [hZ0, hw0]
        simp
      · rw [div_eq_mul_inv (w j _), div_eq_mul_inv (Z j _ ω),
          show w j (p t (j + 1)) * B⁻¹ * (Z j (p t (j + 1)) ω * (w j (p t (j + 1)))⁻¹) =
            Z j (p t (j + 1)) ω * B⁻¹ * (w j (p t (j + 1)) * (w j (p t (j + 1)))⁻¹) by ring,
          ENNReal.mul_inv_cancel hw0 (hwtop j hj), mul_one]
    rw [hrepr]
    refine (hφ.youngExt_sum_le _ _ hsum1).trans ?_
    calc ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) / B *
          youngExt φ (Z j (p t (j + 1)) ω / w j (p t (j + 1)))
        ≤ ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) / B *
          (ψi j * youngExt ψ (Y j (p t (j + 1)) ω / m j (p t (j + 1)))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          by_cases hw0 : w j (p t (j + 1)) = 0
          · simp [hw0]
          · gcongr
            have hm0 : m j (p t (j + 1)) ≠ 0 := fun h => hw0 (by simp [hw, h])
            have hmt : m j (p t (j + 1)) ≠ ⊤ := fun h => hwtop j hj (by simp [hw, h])
            exact hc.youngExt_le hψ hφ hm0 hmt eNorm_ne_top j
      _ ≤ R ω := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
          exact Finset.single_le_sum
            (f := fun u => w j u / B * (ψi j * youngExt ψ (Y j u ω / m j u)))
            (fun _ _ => zero_le) (hpL t ht j hjk)
  -- conclusion
  have hVn : orliczNormENN φ V μ ≤ B :=
    hφ.orliczNormENN_le_of_lintegral hVm ((lintegral_mono_ae hpt).trans hRint)
  calc orliczNormENN φ (fun ω => ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ) μ
      ≤ orliczNormENN φ (fun ω => V ω + (c : ℝ≥0∞) * Λ) μ := hφ.orliczNormENN_mono hdec
    _ ≤ orliczNormENN φ V μ + orliczNormENN φ (fun _ => (c : ℝ≥0∞) * Λ) μ :=
        hφ.orliczNormENN_add_le hVm
    _ ≤ B + κ * (c * Λ) := add_le_add hVn (hκ _)

end Core


/-! ### Theorem 2.2.14 -/

section Main

variable {T : Type*} [PseudoEMetricSpace T]

omit [PseudoEMetricSpace T] in
theorem sum_toFinset_le_tsum_subtype {s : Set T} (hs : s.Finite) (f : T → ℝ≥0∞) :
    ∑ u ∈ hs.toFinset, f u ≤ ∑' u : s, f u := by
  rw [tsum_subtype]
  calc ∑ u ∈ hs.toFinset, f u = ∑ u ∈ hs.toFinset, s.indicator f u :=
        Finset.sum_congr rfl fun u hu => (indicator_of_mem (hs.mem_toFinset.1 hu) f).symm
    _ ≤ ∑' u, s.indicator f u := ENNReal.sum_le_tsum _

omit [PseudoEMetricSpace T] in
theorem IsAdmissibleSeq.finite {S : ℕ → Set T} (hS : IsAdmissibleSeq ψ S) (j : ℕ) :
    (S j).Finite := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Set.encard_ne_top_iff.1 (by rw [hS.1]; simp)
  · refine Set.encard_ne_top_iff.1 fun htop => ?_
    have := hS.2 j hj
    rw [htop] at this
    simp at this

/-- **Theorem 2.2.14** (general `ψ`) for a finite set `F` of indices, with explicit constants:
`‖max_{s,t ∈ F} |X_s − X_t|‖_φ ≤ 2 C ((10 + 10 c κ) sup_t ∑ⱼ d(t, Tⱼ) 4ʲ + 4 ∑ⱼ ψ(4ʲ⁺¹)⁻¹
∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ)`, where `κ` bounds the `φ`-norm of constants. -/
theorem orliczNormENN_iSup_sub_le_finset (hφ : IsYoung φ) (hψ : IsYoung ψ) {c : ℝ≥0}
    (hc : ChainingCompatible φ ψ c) {κ : ℝ≥0}
    (hκ : ∀ a : ℝ≥0∞, orliczNormENN φ (fun _ => a) μ ≤ κ * a)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) (C : ℝ≥0)
    (hE : ∀ s t, ∫⁻ ω, youngExt ψ (‖X s ω - X t ω‖ₑ / (C * edist s t)) ∂μ ≤ 1)
    {S : ℕ → Set T} (hS : IsAdmissibleSeq ψ S) (hne : ∀ j, (S j).Nonempty) (F : Finset T) :
    orliczNormENN φ (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ) μ ≤
      2 * (C * (10 * ⨆ t, chainSum S t) + 4 * C * chainAvg ψ S +
        κ * (c * (C * (10 * ⨆ t, chainSum S t)))) := by
  classical
  set Γ : ℝ≥0∞ := ⨆ t, chainSum S t with hΓ
  set G : ℝ≥0∞ := chainAvg ψ S with hG
  obtain ⟨t₀, ht₀⟩ := Set.encard_eq_one.1 hS.1
  have hfin := hS.finite
  have hex : ∀ j u, ∃ y ∈ S j, infEDist u (S j) = edist u y := fun j u =>
    (hfin j).isCompact.exists_infEDist_eq_edist (hne j) u
  choose π hπS hπd using hex
  have hπ0 : ∀ u, π 0 u = t₀ := fun u => by simpa [ht₀] using hπS 0 u
  have hπ : ∀ j u, edist u (π j u) = infEDist u (S j) := fun j u => (hπd j u).symm
  set ε : ℕ → ℝ≥0∞ := fun k =>
    (ENNReal.ofReal (ψ (4 ^ (k + 1))))⁻¹ * ∑ u ∈ F, infEDist u (S k) * 4 ^ k with hε
  set W : Ω → ℝ≥0∞ := fun ω => ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ with hW
  set Q : ℝ≥0∞ := C * (10 * Γ) + 4 * C * G + κ * (c * (C * (10 * Γ))) with hQ
  -- the bound at depth `k`
  have hk : ∀ k, orliczNormENN φ W μ ≤ Q + 4 * C * ε k := by
    intro k
    set Lev : ℕ → Finset T := fun j => if j < k then (hfin (j + 1)).toFinset else F with hLev
    have hcore := orliczNormENN_iSup_chain_le hφ hψ hc hκ X hX C hE π (fun t => chainPt π k t) k F
      Lev t₀ (fun t _ => by rw [chainPt_succ π t (Nat.zero_le k), hπ0])
      (fun t _ => chainPt_top π k t) (fun t _ j hj => chainPt_succ π t hj)
      (fun t ht j hj => by
        rcases lt_or_eq_of_le hj with hjk | rfl
        · simp only [hLev, hjk, ↓reduceIte]
          rw [chainPt_succ π t (by omega : j + 1 ≤ k)]
          exact (hfin (j + 1)).mem_toFinset.2 (hπS _ _)
        · simp only [hLev, lt_irrefl, ↓reduceIte]
          rw [chainPt_top]
          exact ht)
      (Λ := C * (10 * Γ)) (fun t _ => by
        calc ∑ j ∈ Finset.range (k + 1),
              C * edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1)
            = C * ∑ j ∈ Finset.range (k + 1),
                edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ ≤ C * (10 * ∑ j ∈ Finset.range (k + 1), infEDist t (S j) * 4 ^ j) := by
              gcongr
              exact sum_edist_chainPt_le hπ k t
          _ ≤ C * (10 * Γ) := by
              gcongr
              exact (ENNReal.sum_le_tsum _).trans (le_iSup (fun t => chainSum S t) t))
    refine hcore.trans ?_
    -- the second series at depth `k`
    have hAt : ∑ j ∈ Finset.range (k + 1), (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
        ∑ u ∈ Lev j, C * edist u (π j u) * 4 ^ (j + 1) ≤ 4 * C * G + 4 * C * ε k := by
      rw [Finset.sum_range_succ]
      have hterm : ∀ (j : ℕ) (L : Finset T), ∑ u ∈ L, (C : ℝ≥0∞) * edist u (π j u) * 4 ^ (j + 1) =
          4 * C * ∑ u ∈ L, infEDist u (S j) * 4 ^ j := by
        intro j L
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hπ, pow_succ]
        ring
      refine add_le_add ?_ (le_of_eq ?_)
      · calc ∑ j ∈ Finset.range k, (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
              ∑ u ∈ Lev j, C * edist u (π j u) * 4 ^ (j + 1)
            = 4 * C * ∑ j ∈ Finset.range k, (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
                ∑ u ∈ (hfin (j + 1)).toFinset, infEDist u (S j) * 4 ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [hLev, Finset.mem_range.1 hj, ↓reduceIte]
              rw [hterm]
              ring
          _ ≤ 4 * C * G := by
              gcongr
              refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range k))
              gcongr with j _
              exact sum_toFinset_le_tsum_subtype (hfin (j + 1)) _
      · simp only [hLev, lt_irrefl, ↓reduceIte, hε]
        rw [hterm]
        ring
    calc C * (10 * Γ) + ∑ j ∈ Finset.range (k + 1), (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
          ∑ u ∈ Lev j, C * edist u (π j u) * 4 ^ (j + 1) + κ * (c * (C * (10 * Γ)))
        ≤ C * (10 * Γ) + (4 * C * G + 4 * C * ε k) + κ * (c * (C * (10 * Γ))) := by gcongr
      _ = Q + 4 * C * ε k := by rw [hQ]; ring
  -- let the depth tend to infinity
  have hW : orliczNormENN φ W μ ≤ Q := by
    rcases eq_or_ne (C : ℝ≥0∞) 0 with hC0 | hC0
    · simpa [hC0] using hk 0
    by_cases hΓt : Γ = ⊤
    · have : Q = ⊤ := by
        rw [hQ, hΓt]
        simp [ENNReal.mul_top, hC0]
      rw [this]
      exact le_top
    have hlim0 : ∀ u, Tendsto (fun k => infEDist u (S k) * 4 ^ k) atTop (𝓝 0) := fun u =>
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top
        (ne_top_of_le_ne_top hΓt (le_iSup (fun t => chainSum S t) u))
    have hsum0 : Tendsto (fun k => ∑ u ∈ F, infEDist u (S k) * 4 ^ k) atTop (𝓝 0) := by
      have := tendsto_finsetSum F fun u _ => hlim0 u
      simpa using this
    have hev : ∀ᶠ k in atTop, (ENNReal.ofReal (ψ (4 ^ (k + 1))))⁻¹ ≤ 1 := by
      have h4 : Tendsto (fun k : ℕ => (4 : ℝ) ^ (k + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
          (tendsto_add_atTop_nat 1)
      filter_upwards [(hψ.tendsto_atTop.comp h4).eventually_ge_atTop 1] with k hk
      rw [ENNReal.inv_le_one]
      exact ENNReal.one_le_ofReal.2 hk
    have hε0 : Tendsto ε atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hev] with k hk
      simp only [hε]
      calc (ENNReal.ofReal (ψ (4 ^ (k + 1))))⁻¹ * ∑ u ∈ F, infEDist u (S k) * 4 ^ k
          ≤ 1 * ∑ u ∈ F, infEDist u (S k) * 4 ^ k := by gcongr
        _ = _ := one_mul _
    have hlim : Tendsto (fun k => Q + 4 * C * ε k) atTop (𝓝 (Q + 4 * C * 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hε0
        (Or.inr (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)))
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim hk
  -- from `t₀` to pairs
  have hpair : ∀ ω, (⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ) ≤ ((2 : ℝ≥0) : ℝ≥0∞) * W ω := by
    intro ω
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    have h1 : ‖X s ω - X t₀ ω‖ₑ ≤ W ω :=
      le_iSup₂_of_le (f := fun t (_ : t ∈ F) => ‖X t ω - X t₀ ω‖ₑ) s hs le_rfl
    have h2 : ‖X t ω - X t₀ ω‖ₑ ≤ W ω :=
      le_iSup₂_of_le (f := fun t (_ : t ∈ F) => ‖X t ω - X t₀ ω‖ₑ) t ht le_rfl
    calc ‖X s ω - X t ω‖ₑ ≤ ‖X s ω - X t₀ ω‖ₑ + ‖X t₀ ω - X t ω‖ₑ := enorm_sub_le_add _ _ _
      _ ≤ W ω + W ω := by rw [enorm_sub_comm' (X t₀ ω)]; gcongr
      _ = ((2 : ℝ≥0) : ℝ≥0∞) * W ω := by push_cast; ring
  calc orliczNormENN φ (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ) μ
      ≤ orliczNormENN φ (fun ω => ((2 : ℝ≥0) : ℝ≥0∞) * W ω) μ := hφ.orliczNormENN_mono hpair
    _ ≤ (2 : ℝ≥0) * orliczNormENN φ W μ := hφ.orliczNormENN_const_mul_le 2
    _ ≤ 2 * Q := by push_cast; gcongr


omit [PseudoEMetricSpace T] in
/-- From finite to countable index sets by monotone convergence: a bound for
`‖max_{s,t ∈ F} |X_s − X_t|‖_φ` uniform in finite `F ⊆ T` holds for the supremum over a countable
`D ⊆ T`. -/
theorem IsYoung.orliczNormENN_iSup_sub_le_countable (hφ : IsYoung φ) (X : T → Ω → ℝ)
    (hX : ∀ t, AEMeasurable (X t) μ) {B : ℝ≥0∞}
    (hB : ∀ F : Finset T, orliczNormENN φ (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ) μ ≤ B)
    {D : Set T} (hD : D.Countable) :
    orliczNormENN φ (fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) μ ≤ B := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp [hφ.orliczNormENN_zero]
  obtain ⟨f, rfl⟩ := hD.exists_eq_range hDne
  set F : ℕ → Finset T := fun n => (Finset.range n).image f with hF
  set G : ℕ → Ω → ℝ≥0∞ := fun n ω => ⨆ s ∈ F n, ⨆ t ∈ F n, ‖X s ω - X t ω‖ₑ with hG
  have hFmono : Monotone F := fun m n h => Finset.image_subset_image (Finset.range_mono h)
  have hGmono : ∀ ω, Monotone fun n => G n ω := fun ω m n h =>
    iSup₂_mono' fun s hs => ⟨s, hFmono h hs, iSup₂_mono' fun t ht => ⟨t, hFmono h ht, le_rfl⟩⟩
  have hGm : ∀ n, AEMeasurable (G n) μ := fun n =>
    aemeasurable_biSup_countable (D := (F n : Set T)) (F n).countable_toSet fun s _ =>
      aemeasurable_biSup_countable (D := (F n : Set T)) (F n).countable_toSet fun t _ =>
        ((hX s).sub (hX t)).enorm
  have hle : ∀ ω, (⨆ s ∈ range f, ⨆ t ∈ range f, ‖X s ω - X t ω‖ₑ) ≤ ⨆ n, G n ω := by
    intro ω
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    obtain ⟨i, rfl⟩ := hs
    obtain ⟨j, rfl⟩ := ht
    refine le_iSup_of_le (max i j + 1) ?_
    have hi : f i ∈ F (max i j + 1) := Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
    have hj : f j ∈ F (max i j + 1) := Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
    exact le_iSup₂_of_le (f := fun s (_ : s ∈ F (max i j + 1)) =>
      ⨆ t ∈ F (max i j + 1), ‖X s ω - X t ω‖ₑ) (f i) hi
      (le_iSup₂_of_le (f := fun t (_ : t ∈ F (max i j + 1)) => ‖X (f i) ω - X t ω‖ₑ) (f j) hj
        le_rfl)
  calc orliczNormENN φ (fun ω => ⨆ s ∈ range f, ⨆ t ∈ range f, ‖X s ω - X t ω‖ₑ) μ
      ≤ orliczNormENN φ (fun ω => ⨆ n, G n ω) μ := hφ.orliczNormENN_mono hle
    _ ≤ ⨆ n, orliczNormENN φ (G n) μ := hφ.orliczNormENN_iSup_le hGm hGmono
    _ ≤ B := iSup_le fun n => hB (F n)

/-- The increment bound `‖X_s − X_t‖_ψ ≤ C d(s, t)` in integral form,
`E ψ(|X_s − X_t| / (C d(s, t))) ≤ 1`. -/
theorem IsYoung.lintegral_youngExt_sub_le_one (hψ : IsYoung ψ) {X : T → Ω → ℝ}
    (hX : ∀ t, AEMeasurable (X t) μ) {C : ℝ≥0}
    (hinc : ∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t) (s t : T) :
    ∫⁻ ω, youngExt ψ (‖X s ω - X t ω‖ₑ / (C * edist s t)) ∂μ ≤ 1 :=
  hψ.lintegral_youngExt_div_le_one ((hX s).sub (hX t)).enorm (hinc s t)

/-- **Theorem 2.2.14** (maximal inequality, p. 155), general form. Let `φ` and `ψ` be Young
functions with `φ(y / x) ≤ ψ(y) / ψ(x)` for every `y ≥ c x` and `x ≥ 1`. There is a constant `K`,
depending only on `φ`, `ψ` and `c`, such that for every separable process `{X_t : t ∈ T}` on a
semimetric space with `‖X_s − X_t‖_ψ ≤ C d(s, t)` and every sequence `T₀, T₁, …` of nonempty
subsets of `T` with `|T₀| = 1` and `|Tⱼ| ≤ ψ(4ʲ)` for `j ≥ 1`,
`‖sup_{s,t} |X_s − X_t|‖_φ ≤ K C (sup_t ∑ⱼ d(t, Tⱼ) 4ʲ + ∑ⱼ ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ)`.

Separability is as in Theorem 2.2.4 (footnote on p. 147): the supremum over `T` is almost surely
the supremum over a countable set `D`. The book's constant depends on `φ, ψ, c` and `C`; here `C`
enters as a factor. The cardinality bounds `|Tⱼ| ≤ ψ(4ʲ)` are used only through the finiteness of
the sets `Tⱼ`. -/
theorem IsYoung.exists_genericChaining (hφ : IsYoung φ) (hψ : IsYoung ψ) {c : ℝ≥0}
    (hc : ChainingCompatible φ ψ c) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable →
      ((fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) →
      ∀ S : ℕ → Set T, IsAdmissibleSeq ψ S → (∀ j, (S j).Nonempty) →
      orliczNormENN φ (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * ((⨆ t, chainSum S t) + chainAvg ψ S) := by
  obtain ⟨κ, hκ⟩ := hφ.exists_orliczNormENN_const_le
  refine ⟨2 * (14 + 10 * c * κ), fun {Ω} _ μ _ {T} _ X hX C hinc D hD hsep S hS hne => ?_⟩
  refine (hφ.orliczNormENN_mono_ae hsep).trans ?_
  refine (hφ.orliczNormENN_iSup_sub_le_countable X hX (fun F =>
    orliczNormENN_iSup_sub_le_finset hφ hψ hc (hκ μ) X hX C
      (hψ.lintegral_youngExt_sub_le_one hX hinc) hS hne F) hD).trans ?_
  set Γ := ⨆ t, chainSum S t
  set G := chainAvg ψ S
  push_cast
  calc 2 * (C * (10 * Γ) + 4 * C * G + κ * (c * (C * (10 * Γ))))
      = 2 * C * ((10 + 10 * c * κ) * Γ + 4 * G) := by ring
    _ ≤ 2 * C * ((14 + 10 * c * κ) * Γ + (14 + 10 * c * κ) * G) := by
        gcongr 2 * C * (?_ * Γ + ?_ * G)
        · exact add_le_add_left (by norm_num) _
        · exact le_add_right (by norm_num)
    _ = _ := by ring

end Main


/-- The series of the exponential case of Theorem 2.2.14 (p. 155), one term:
for `x ^ p ≥ 2`, `ψ_p(4ʲ⁺¹) / ψ_p(x 4ʲ⁺¹) ≤ 2 e^{-x^p} 2^{-(j+1)}`. -/
theorem psiExp_div_psiExp_le {p : ℝ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) (hxp : 2 ≤ x ^ p)
    (j : ℕ) : psiExp p (4 ^ (j + 1)) / psiExp p (x * 4 ^ (j + 1)) ≤
      2 * Real.exp (-(x ^ p)) * (1 / 2) ^ (j + 1) := by
  set q : ℝ := (4 : ℝ) ^ (j + 1) with hq
  set a : ℝ := q ^ p with ha
  set y : ℝ := x ^ p with hy
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hqj : (j : ℝ) + 3 ≤ q := by
    have := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) (j + 1)
    rw [hq]
    push_cast at this ⊢
    norm_num at this
    linarith
  have hqa : q ≤ a := Real.self_le_rpow_of_one_le hq1 hp
  have hxq : (x * q) ^ p = y * a := Real.mul_rpow hx (by linarith)
  have hexp : Real.exp (y * a) ≥ 2 := by
    have := Real.add_one_le_exp (y * a)
    nlinarith
  have hden : 0 < psiExp p (x * q) := by
    rw [psiExp, hxq]
    linarith
  rw [div_le_iff₀ hden, psiExp, psiExp, hxq]
  have hnum : Real.exp a - 1 ≤ Real.exp a := by linarith
  have hkey : a ≤ y * a - y - (j + 1) := by nlinarith
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have := Real.add_one_le_exp (1 : ℝ)
    rw [div_le_div_iff₀ (Real.exp_pos 1) two_pos]
    linarith
  have hpow : Real.exp (-((j : ℝ) + 1)) ≤ (1 / 2) ^ (j + 1) := by
    have : Real.exp (-((j : ℝ) + 1)) = Real.exp (-1) ^ (j + 1) := by
      rw [← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he1 _
  calc Real.exp a - 1 ≤ Real.exp a := hnum
    _ ≤ Real.exp (y * a - y - (j + 1)) := Real.exp_le_exp.2 hkey
    _ = Real.exp (y * a) * (Real.exp (-y) * Real.exp (-((j : ℝ) + 1))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ (2 * (Real.exp (y * a) - 1)) * (Real.exp (-y) * (1 / 2) ^ (j + 1)) := by
        exact mul_le_mul (by linarith) (by gcongr) (by positivity) (by linarith)
    _ = 2 * Real.exp (-y) * (1 / 2) ^ (j + 1) * (Real.exp (y * a) - 1) := by ring

/-- The series of the exponential case: `∑_{j < k} ψ_p(4ʲ⁺¹) / ψ_p(x 4ʲ⁺¹) ≤ 2 e^{-x^p}` for
`x ^ p ≥ 2`. -/
theorem sum_psiExp_div_psiExp_le {p : ℝ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) (hxp : 2 ≤ x ^ p)
    (k : ℕ) : ∑ j ∈ Finset.range k, psiExp p (4 ^ (j + 1)) / psiExp p (x * 4 ^ (j + 1)) ≤
      2 * Real.exp (-(x ^ p)) := by
  calc ∑ j ∈ Finset.range k, psiExp p (4 ^ (j + 1)) / psiExp p (x * 4 ^ (j + 1))
      ≤ ∑ j ∈ Finset.range k, 2 * Real.exp (-(x ^ p)) * (1 / 2) ^ (j + 1) :=
        Finset.sum_le_sum fun j _ => psiExp_div_psiExp_le hp hx hxp j
    _ = 2 * Real.exp (-(x ^ p)) * (1 / 2 * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 2 * Real.exp (-(x ^ p)) * (1 / 2 * 2) := by
        gcongr
        exact sum_geometric_two_le k
    _ = 2 * Real.exp (-(x ^ p)) := by ring


/-! ### The exponential case of Theorem 2.2.14 -/

section Exponential

variable {T : Type*} [PseudoEMetricSpace T]

omit [PseudoEMetricSpace T] [MeasurableSpace Ω] in
/-- Telescoping along a chain `p (k + 1), p k, …, p 0` with `p j = πⱼ (p (j + 1))`. -/
theorem enorm_sub_le_sum_chain (X : T → Ω → ℝ) (π : ℕ → T → T) (p : ℕ → T) (k : ℕ)
    (hpl : ∀ j ≤ k, p j = π j (p (j + 1))) (ω : Ω) :
    ‖X (p (k + 1)) ω - X (p 0) ω‖ₑ ≤
      ∑ j ∈ Finset.range (k + 1), ‖X (p (j + 1)) ω - X (π j (p (j + 1))) ω‖ₑ := by
  have h : ∀ n ≤ k + 1, ‖X (p n) ω - X (p 0) ω‖ₑ ≤
      ∑ j ∈ Finset.range n, ‖X (p (j + 1)) ω - X (π j (p (j + 1))) ω‖ₑ := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ← hpl n (by omega)]
      calc ‖X (p (n + 1)) ω - X (p 0) ω‖ₑ
          ≤ ‖X (p (n + 1)) ω - X (p n) ω‖ₑ + ‖X (p n) ω - X (p 0) ω‖ₑ := enorm_sub_le_add _ _ _
        _ ≤ ‖X (p (n + 1)) ω - X (p n) ω‖ₑ +
              ∑ j ∈ Finset.range n, ‖X (p (j + 1)) ω - X (π j (p (j + 1))) ω‖ₑ := by
            gcongr; exact ih (by omega)
        _ = _ := add_comm _ _
  exact h (k + 1) le_rfl

/-- Markov's inequality for one link: if `E ψ(Y / m) ≤ 1`, then `P(Y > m z) ≤ 1 / ψ(z)` for
`z > 0`. -/
theorem IsYoung.measure_mul_lt_le (hψ : IsYoung ψ) {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y μ)
    {m : ℝ≥0∞} (h : ∫⁻ ω, youngExt ψ (Y ω / m) ∂μ ≤ 1) {z : ℝ} (hz : 0 < z) :
    μ {ω | m * ENNReal.ofReal z < Y ω} ≤ (ENNReal.ofReal (ψ z))⁻¹ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have h0 := hψ.ae_eq_zero_of_lintegral_div_zero hY h
    rw [measure_mono_null (fun ω hω => ?_) (ae_iff.1 h0)]
    · exact zero_le
    simp only [mem_ofPred_eq, zero_mul] at hω ⊢
    exact hω.ne'
  by_cases hmt : m = ⊤
  · have : {ω | m * ENNReal.ofReal z < Y ω} = ∅ := by
      ext ω
      simp [hmt, ENNReal.top_mul (ENNReal.ofReal_pos.2 hz).ne']
    rw [this, measure_empty]
    exact zero_le
  have hsub : {ω | m * ENNReal.ofReal z < Y ω} ⊆
      {ω | ENNReal.ofReal (ψ z) ≤ youngExt ψ (Y ω / m)} := by
    intro ω hω
    have : ENNReal.ofReal z ≤ Y ω / m := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmt), mul_comm]
      exact hω.le
    have h2 := hψ.monotone_youngExt this
    rwa [youngExt_of_ne_top _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hz.le] at h2
  have hm' : AEMeasurable (fun ω => youngExt ψ (Y ω / m)) μ :=
    hψ.measurable_youngExt.comp_aemeasurable (hY.div_const _)
  have h3 := (mul_meas_ge_le_lintegral₀ hm' (ENNReal.ofReal (ψ z))).trans h
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  exact (mul_le_mul_right (measure_mono hsub) _).trans h3

/-- The tail bound of the exponential case for a fixed depth (p. 155):
`P(max_{t ∈ F} |X_t − X_{t₀}| > x Λ) ≤ ∑_{j ≤ k} |Lev j| / ψ(x 4ʲ⁺¹)`. -/
theorem IsYoung.measure_iSup_chain_gt_le (hψ : IsYoung ψ) (X : T → Ω → ℝ)
    (hX : ∀ t, AEMeasurable (X t) μ) (C : ℝ≥0)
    (hE : ∀ s t, ∫⁻ ω, youngExt ψ (‖X s ω - X t ω‖ₑ / (C * edist s t)) ∂μ ≤ 1)
    (π : ℕ → T → T) (p : T → ℕ → T) (k : ℕ) (F : Finset T) (Lev : ℕ → Finset T) (t₀ : T)
    (hp0 : ∀ t ∈ F, p t 0 = t₀) (hpk : ∀ t ∈ F, p t (k + 1) = t)
    (hpl : ∀ t ∈ F, ∀ j ≤ k, p t j = π j (p t (j + 1)))
    (hpL : ∀ t ∈ F, ∀ j ≤ k, p t (j + 1) ∈ Lev j) {Λ : ℝ≥0∞}
    (hΛ : ∀ t ∈ F, ∑ j ∈ Finset.range (k + 1),
      C * edist (p t (j + 1)) (p t j) * 4 ^ (j + 1) ≤ Λ) {x : ℝ} (hx : 0 < x) :
    μ {ω | ENNReal.ofReal x * Λ < ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ} ≤
      ∑ j ∈ Finset.range (k + 1), (Lev j).card * (ENNReal.ofReal (ψ (x * 4 ^ (j + 1))))⁻¹ := by
  classical
  set Ev : ℕ → T → Set Ω := fun j u => {ω | (C : ℝ≥0∞) * edist u (π j u) *
    ENNReal.ofReal (x * 4 ^ (j + 1)) < ‖X u ω - X (π j u) ω‖ₑ} with hEv
  have hsub : {ω | ENNReal.ofReal x * Λ < ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ} ⊆
      ⋃ j ∈ Finset.range (k + 1), ⋃ u ∈ Lev j, Ev j u := by
    intro ω hω
    by_contra hno
    simp only [mem_iUnion, not_exists] at hno
    simp only [mem_ofPred_eq] at hω
    refine (not_lt.2 ?_) hω
    refine iSup₂_le fun t ht => ?_
    have htel := enorm_sub_le_sum_chain X π (p t) k (hpl t ht) ω
    rw [hpk t ht, hp0 t ht] at htel
    refine htel.trans ?_
    calc ∑ j ∈ Finset.range (k + 1), ‖X (p t (j + 1)) ω - X (π j (p t (j + 1))) ω‖ₑ
        ≤ ∑ j ∈ Finset.range (k + 1),
            ENNReal.ofReal x * (C * edist (p t (j + 1)) (p t j) * 4 ^ (j + 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
          have h1 := hno j hj (p t (j + 1)) (hpL t ht j hjk)
          simp only [hEv, mem_ofPred_eq, not_lt] at h1
          rw [hpl t ht j hjk]
          refine h1.trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul hx.le, ← four_pow_eq_ofReal]
          ring
      _ = ENNReal.ofReal x *
            ∑ j ∈ Finset.range (k + 1), C * edist (p t (j + 1)) (p t j) * 4 ^ (j + 1) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal x * Λ := by gcongr; exact hΛ t ht
  calc μ {ω | ENNReal.ofReal x * Λ < ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ}
      ≤ μ (⋃ j ∈ Finset.range (k + 1), ⋃ u ∈ Lev j, Ev j u) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range (k + 1), μ (⋃ u ∈ Lev j, Ev j u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), ∑ u ∈ Lev j, μ (Ev j u) :=
        Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), ∑ _u ∈ Lev j, (ENNReal.ofReal (ψ (x * 4 ^ (j + 1))))⁻¹ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ => ?_
        exact hψ.measure_mul_lt_le ((hX u).sub (hX _)).enorm (hE u (π j u)) (by positivity)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- The data of the chains used in the proof of Theorem 2.2.14 for an admissible sequence: a base
point `t₀` with `T₀ = {t₀}` and projections `πⱼ u ∈ Tⱼ` onto closest points. -/
theorem IsAdmissibleSeq.exists_proj {S : ℕ → Set T} (hS : IsAdmissibleSeq ψ S)
    (hne : ∀ j, (S j).Nonempty) : ∃ (t₀ : T) (π : ℕ → T → T), (∀ j u, π j u ∈ S j) ∧
      (∀ j u, edist u (π j u) = infEDist u (S j)) ∧ (∀ u, π 0 u = t₀) := by
  obtain ⟨t₀, ht₀⟩ := Set.encard_eq_one.1 hS.1
  have hex : ∀ j u, ∃ y ∈ S j, infEDist u (S j) = edist u y := fun j u =>
    ((hS.finite j).isCompact).exists_infEDist_eq_edist (hne j) u
  choose π hπS hπd using hex
  exact ⟨t₀, π, hπS, fun j u => (hπd j u).symm, fun u => by simpa [ht₀] using hπS 0 u⟩

/-- The chain hypotheses of `orliczNormENN_iSup_chain_le` and `measure_iSup_chain_gt_le` for the
chains `chainPt π k t` and the levels `Tⱼ₊₁` (`j < k`) and `F` (`j = k`). -/
theorem chainPt_hyps {S : ℕ → Set T} (hfin : ∀ j, (S j).Finite) {t₀ : T} {π : ℕ → T → T}
    (hπS : ∀ j u, π j u ∈ S j) (hπ : ∀ j u, edist u (π j u) = infEDist u (S j))
    (hπ0 : ∀ u, π 0 u = t₀) (C : ℝ≥0) (k : ℕ) (F : Finset T) :
    (∀ t ∈ F, chainPt π k t 0 = t₀) ∧ (∀ t ∈ F, chainPt π k t (k + 1) = t) ∧
    (∀ t ∈ F, ∀ j ≤ k, chainPt π k t j = π j (chainPt π k t (j + 1))) ∧
    (∀ t ∈ F, ∀ j ≤ k, chainPt π k t (j + 1) ∈
      (if j < k then (hfin (j + 1)).toFinset else F)) ∧
    (∀ t ∈ F, ∑ j ∈ Finset.range (k + 1),
      C * edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1) ≤
        C * (10 * ⨆ t, chainSum S t)) := by
  refine ⟨fun t _ => by rw [chainPt_succ π t (Nat.zero_le k), hπ0],
    fun t _ => chainPt_top π k t, fun t _ j hj => chainPt_succ π t hj, ?_, ?_⟩
  · intro t ht j hj
    rcases lt_or_eq_of_le hj with hjk | rfl
    · simp only [hjk, ↓reduceIte]
      rw [chainPt_succ π t (by omega : j + 1 ≤ k)]
      exact (hfin (j + 1)).mem_toFinset.2 (hπS _ _)
    · simp only [lt_irrefl, ↓reduceIte]
      rw [chainPt_top]
      exact ht
  · intro t _
    calc ∑ j ∈ Finset.range (k + 1),
          C * edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1)
        = C * ∑ j ∈ Finset.range (k + 1),
            edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ C * (10 * ∑ j ∈ Finset.range (k + 1), infEDist t (S j) * 4 ^ j) := by
          gcongr
          exact sum_edist_chainPt_le hπ k t
      _ ≤ C * (10 * ⨆ t, chainSum S t) := by
          gcongr
          exact (ENNReal.sum_le_tsum _).trans (le_iSup (fun t => chainSum S t) t)

theorem one_add_exp_two_rpow_le {p : ℝ} (hp : 1 ≤ p) :
    ((1 + Real.exp 2) / 1) ^ (1 / p) ≤ 9 := by
  have he : Real.exp 2 < 8 := by
    have h1 := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    nlinarith [Real.exp_pos 1]
  have h1 : 1 ≤ (1 + Real.exp 2) / 1 := by rw [div_one]; linarith [Real.exp_pos 2]
  calc ((1 + Real.exp 2) / 1) ^ (1 / p) ≤ ((1 + Real.exp 2) / 1) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by rw [div_le_one (by linarith)]; exact hp)
    _ ≤ 9 := by rw [Real.rpow_one, div_one]; linarith

/-- **Theorem 2.2.14**, exponential case (p. 155), for a finite set `F` of indices: for
`ψ = ψ_p`, `p ≥ 1`, `‖max_{s,t ∈ F} |X_s − X_t|‖_{ψ_p} ≤ 18 C · 10 sup_t ∑ⱼ d(t, Tⱼ) 4ʲ`. -/
theorem orliczNormENN_iSup_sub_le_finset_psiExp [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) (C : ℝ≥0)
    (hE : ∀ s t, ∫⁻ ω, youngExt (psiExp p) (‖X s ω - X t ω‖ₑ / (C * edist s t)) ∂μ ≤ 1)
    {S : ℕ → Set T} (hS : IsAdmissibleSeq (psiExp p) S) (hne : ∀ j, (S j).Nonempty)
    (F : Finset T) :
    orliczNormENN (psiExp p) (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ) μ ≤
      2 * (9 * (C * (10 * ⨆ t, chainSum S t))) := by
  classical
  have hψ := isYoung_psiExp hp
  have hp0 : 0 < p := by linarith
  set Λ : ℝ≥0∞ := C * (10 * ⨆ t, chainSum S t) with hΛ
  obtain ⟨t₀, π, hπS, hπ, hπ0⟩ := hS.exists_proj hne
  have hfin := hS.finite
  set W : Ω → ℝ≥0∞ := fun ω => ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ with hW
  have hWm : AEMeasurable W μ :=
    aemeasurable_biSup_countable (D := (F : Set T)) F.countable_toSet fun t _ =>
      ((hX t).sub (hX t₀)).enorm
  have hWt : ∀ ω, W ω ≠ ⊤ := by
    intro ω
    refine ne_top_of_le_ne_top (b := ∑ t ∈ F, ‖X t ω - X t₀ ω‖ₑ)
      (ENNReal.sum_ne_top.2 fun t _ => eNorm_ne_top) (iSup₂_le fun t ht => ?_)
    exact Finset.single_le_sum (f := fun t => ‖X t ω - X t₀ ω‖ₑ) (fun _ _ => zero_le) ht
  -- the tail bound
  have htail : ∀ r : ℝ≥0∞, Λ ≤ r → ∀ x : ℝ, 0 < x → 2 ≤ x ^ p →
      μ {ω | ENNReal.ofReal x * r < W ω} ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ p))) := by
    intro r hr x hx hxp
    have hk : ∀ k, μ {ω | ENNReal.ofReal x * r < W ω} ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ p)))
        + F.card * (ENNReal.ofReal (psiExp p (x * 4 ^ (k + 1))))⁻¹ := by
      intro k
      obtain ⟨h0, hk1, hl, hL, hΛk⟩ := chainPt_hyps hfin hπS hπ hπ0 C k F
      refine (hψ.measure_iSup_chain_gt_le X hX C hE π (fun t => chainPt π k t) k F _ t₀ h0 hk1
        hl hL (fun t ht => (hΛk t ht).trans hr) hx).trans ?_
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte]
      refine add_le_add ?_ le_rfl
      calc ∑ j ∈ Finset.range k, ((if j < k then (hfin (j + 1)).toFinset else F).card : ℝ≥0∞) *
            (ENNReal.ofReal (psiExp p (x * 4 ^ (j + 1))))⁻¹
          ≤ ∑ j ∈ Finset.range k, ENNReal.ofReal
              (psiExp p (4 ^ (j + 1)) / psiExp p (x * 4 ^ (j + 1))) := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [Finset.mem_range.1 hj, ↓reduceIte]
            have hpos : 0 < psiExp p (x * 4 ^ (j + 1)) := by
              rw [psiExp, sub_pos, Real.one_lt_exp_iff]
              exact Real.rpow_pos_of_pos (by positivity) _
            rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
            gcongr
            have hc := hS.2 (j + 1) (by omega)
            rw [(hfin (j + 1)).encard_eq_coe_toFinset_card] at hc
            exact_mod_cast hc
        _ = ENNReal.ofReal (∑ j ∈ Finset.range k,
              psiExp p (4 ^ (j + 1)) / psiExp p (x * 4 ^ (j + 1))) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg
              (psiExp_nonneg (by positivity)) (psiExp_nonneg (by positivity))]
        _ ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ p))) :=
            ENNReal.ofReal_le_ofReal (sum_psiExp_div_psiExp_le hp hx.le hxp k)
    have h4 : Tendsto (fun k : ℕ => x * (4 : ℝ) ^ (k + 1)) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
        (tendsto_add_atTop_nat 1)).const_mul_atTop hx
    have hinv : Tendsto (fun k : ℕ => (ENNReal.ofReal (psiExp p (x * 4 ^ (k + 1))))⁻¹) atTop
        (𝓝 0) := by
      have := (ENNReal.tendsto_ofReal_atTop.comp (hψ.tendsto_atTop.comp h4))
      exact ENNReal.inv_top ▸ tendsto_inv_iff.2 this
    have hlim := (tendsto_const_nhds (x := ENNReal.ofReal (2 * Real.exp (-(x ^ p))))).add
      (ENNReal.Tendsto.const_mul hinv (Or.inr (ENNReal.natCast_ne_top F.card)))
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim hk
  -- the Orlicz norm of `W`
  have hWn : orliczNormENN (psiExp p) W μ ≤ 9 * Λ := by
    refine ENNReal_le_of_forall_coe_gt fun r' hr' => ?_
    set r : ℝ≥0 := r' / 9 with hr
    have hΛr : Λ < r := by
      rw [hr, ENNReal.coe_div (by norm_num), ENNReal.lt_div_iff_mul_lt (by norm_num)
        (by norm_num), mul_comm]
      exact_mod_cast hr'
    have hr0 : (r : ℝ≥0∞) ≠ 0 := (lt_of_le_of_lt zero_le hΛr).ne'
    set Z : Ω → ℝ := fun ω => (W ω / r).toReal with hZ
    have hZm : AEMeasurable Z μ := (hWm.div_const _).ennreal_toReal
    have hZtail : ∀ x : ℝ, 0 < x → μ {ω | x < |Z ω|} ≤
        ENNReal.ofReal (Real.exp 2 * Real.exp (-1 * x ^ p)) := by
      intro x hx
      have hsub : {ω | x < |Z ω|} ⊆ {ω | ENNReal.ofReal x * r < W ω} := by
        intro ω hω
        simp only [mem_ofPred_eq, hZ, abs_of_nonneg ENNReal.toReal_nonneg] at hω ⊢
        have h1 : ENNReal.ofReal x < W ω / r :=
          (ENNReal.ofReal_lt_iff_lt_toReal hx.le (ENNReal.div_ne_top (hWt ω) hr0)).2 hω
        exact (ENNReal.lt_div_iff_mul_lt (Or.inl hr0) (Or.inl ENNReal.coe_ne_top)).1 h1
      refine (measure_mono hsub).trans ?_
      by_cases hxp : 2 ≤ x ^ p
      · refine (htail r hΛr.le x hx hxp).trans (ENNReal.ofReal_le_ofReal ?_)
        have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        rw [neg_one_mul]
        gcongr
      · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
    have hZn := orliczNorm_psiExp_le_of_tail hp (Real.exp_pos 2).le one_pos hZm hZtail
    have hWZ : ∀ ω, W ω = r * ‖Z ω‖ₑ := by
      intro ω
      rw [hZ, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.div_ne_top (hWt ω) hr0),
        ENNReal.mul_div_cancel hr0 ENNReal.coe_ne_top]
    calc orliczNormENN (psiExp p) W μ = orliczNormENN (psiExp p) (fun ω => r * ‖Z ω‖ₑ) μ := by
          congr 1
          exact funext hWZ
      _ ≤ r * orliczNorm (psiExp p) Z μ := hψ.orliczNormENN_const_mul_le r
      _ ≤ r * 9 := by
          gcongr
          refine hZn.trans ?_
          rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num]
          exact ENNReal.ofReal_le_ofReal (one_add_exp_two_rpow_le hp)
      _ = r' := by
          rw [hr, ENNReal.coe_div (by norm_num)]
          exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  -- from `t₀` to pairs
  have hpair : ∀ ω, (⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ) ≤ ((2 : ℝ≥0) : ℝ≥0∞) * W ω := by
    intro ω
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    have h1 : ‖X s ω - X t₀ ω‖ₑ ≤ W ω :=
      le_iSup₂_of_le (f := fun t (_ : t ∈ F) => ‖X t ω - X t₀ ω‖ₑ) s hs le_rfl
    have h2 : ‖X t ω - X t₀ ω‖ₑ ≤ W ω :=
      le_iSup₂_of_le (f := fun t (_ : t ∈ F) => ‖X t ω - X t₀ ω‖ₑ) t ht le_rfl
    calc ‖X s ω - X t ω‖ₑ ≤ ‖X s ω - X t₀ ω‖ₑ + ‖X t₀ ω - X t ω‖ₑ := enorm_sub_le_add _ _ _
      _ ≤ W ω + W ω := by rw [enorm_sub_comm' (X t₀ ω)]; gcongr
      _ = ((2 : ℝ≥0) : ℝ≥0∞) * W ω := by push_cast; ring
  calc orliczNormENN (psiExp p) (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ) μ
      ≤ orliczNormENN (psiExp p) (fun ω => ((2 : ℝ≥0) : ℝ≥0∞) * W ω) μ :=
        hψ.orliczNormENN_mono hpair
    _ ≤ (2 : ℝ≥0) * orliczNormENN (psiExp p) W μ := hψ.orliczNormENN_const_mul_le 2
    _ ≤ 2 * (9 * Λ) := by push_cast; gcongr

/-- **Theorem 2.2.14** (maximal inequality, p. 155), exponential case. For `ψ = ψ_p`, `p ≥ 1`,
every separable process `{X_t : t ∈ T}` with `‖X_s − X_t‖_{ψ_p} ≤ C d(s, t)` and every sequence
`T₀, T₁, …` of nonempty subsets of `T` with `|T₀| = 1` and `|Tⱼ| ≤ ψ_p(4ʲ)` for `j ≥ 1`,
`‖sup_{s,t} |X_s − X_t|‖_{ψ_p} ≤ K C sup_t ∑ⱼ d(t, Tⱼ) 4ʲ` with the library's universal constant
`K = 180` (the book's constant depends on `ψ` and `C`; here `C` enters as a factor). -/
theorem genericChaining_psiExp {p : ℝ} (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ)
    (C : ℝ≥0) (hinc : ∀ s t, orliczNorm (psiExp p) (fun ω => X s ω - X t ω) μ ≤ C * edist s t)
    (D : Set T) (hD : D.Countable)
    (hsep : (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
      fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ)
    (S : ℕ → Set T) (hS : IsAdmissibleSeq (psiExp p) S) (hne : ∀ j, (S j).Nonempty) :
    orliczNormENN (psiExp p) (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
      180 * C * ⨆ t, chainSum S t := by
  have hψ := isYoung_psiExp hp
  refine (hψ.orliczNormENN_mono_ae hsep).trans ?_
  refine (hψ.orliczNormENN_iSup_sub_le_countable X hX (fun F =>
    orliczNormENN_iSup_sub_le_finset_psiExp hp X hX C
      (hψ.lintegral_youngExt_sub_le_one hX hinc) hS hne F) hD).trans (le_of_eq ?_)
  ring

end Exponential


/-! ### Lemma 2.2.15: admissible sequences from covering numbers -/

section CoveringNumbers

/-- A geometric bound: `3 ∑ⱼ 4ʲ⁺¹ 1{4ʲ⁺¹ ≤ M} ≤ 4 M`. -/
theorem three_mul_tsum_four_pow_le (M : ℝ≥0∞) :
    3 * ∑' j : ℕ, (if (4 : ℝ≥0∞) ^ (j + 1) ≤ M then 4 ^ (j + 1) else 0) ≤ 4 * M := by
  set f : ℕ → ℝ≥0∞ := fun j => if (4 : ℝ≥0∞) ^ (j + 1) ≤ M then 4 ^ (j + 1) else 0 with hf
  have key : ∀ n, 3 * ∑ j ∈ Finset.range n, f j + 4 ≤ 4 ^ (n + 1) ∧
      3 * ∑ j ∈ Finset.range n, f j ≤ 4 * M := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      by_cases h : (4 : ℝ≥0∞) ^ (n + 1) ≤ M
      · have hfn : f n = 4 ^ (n + 1) := by simp [hf, h]
        rw [hfn]
        constructor
        · calc 3 * ∑ j ∈ Finset.range n, f j + 3 * 4 ^ (n + 1) + 4
              = (3 * ∑ j ∈ Finset.range n, f j + 4) + 3 * 4 ^ (n + 1) := by ring
            _ ≤ 4 ^ (n + 1) + 3 * 4 ^ (n + 1) := by gcongr; exact ih.1
            _ = 4 ^ (n + 1 + 1) := by ring
        · calc 3 * ∑ j ∈ Finset.range n, f j + 3 * 4 ^ (n + 1)
              ≤ (3 * ∑ j ∈ Finset.range n, f j + 4) + 3 * 4 ^ (n + 1) := by
                gcongr; exact le_self_add
            _ ≤ 4 ^ (n + 1) + 3 * 4 ^ (n + 1) := by gcongr; exact ih.1
            _ = 4 * 4 ^ (n + 1) := by ring
            _ ≤ 4 * M := by gcongr
      · have hfn : f n = 0 := by simp [hf, h]
        rw [hfn, mul_zero, add_zero]
        refine ⟨ih.1.trans ?_, ih.2⟩
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
  exact iSup_le fun n => (key n).2

/-- `∑ⱼ η 8^{-(j+1)} 4^{j+1} = η`. -/
theorem tsum_div_eight_pow_mul_four_pow (η : ℝ≥0) :
    ∑' j : ℕ, ((η / 8 ^ (j + 1) : ℝ≥0) : ℝ≥0∞) * 4 ^ (j + 1) = η := by
  have h1 : ∀ j : ℕ, ((η / 8 ^ (j + 1) : ℝ≥0) : ℝ≥0∞) * 4 ^ (j + 1) =
      (η : ℝ≥0∞) * 2⁻¹ * 2⁻¹ ^ j := by
    intro j
    have hn : η / 8 ^ (j + 1) * 4 ^ (j + 1) = η * 2⁻¹ * 2⁻¹ ^ j := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, mul_assoc, ← pow_succ']
      norm_num
    calc ((η / 8 ^ (j + 1) : ℝ≥0) : ℝ≥0∞) * 4 ^ (j + 1)
        = ((η / 8 ^ (j + 1) * 4 ^ (j + 1) : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
      _ = ((η * 2⁻¹ * 2⁻¹ ^ j : ℝ≥0) : ℝ≥0∞) := by rw [hn]
      _ = (η : ℝ≥0∞) * 2⁻¹ * 2⁻¹ ^ j := by simp [ENNReal.coe_inv, ENNReal.inv_pow]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

variable (ψ) in
/-- The library's covering integral with covering numbers, `∫₀^η ψ⁻¹(N(ε, T, d)) dε`, as in
Lemma 2.2.15 (p. 157). `N(ε, T, d)` is Mathlib's `Metric.coveringNumber` of `T` (closed balls of
radius `ε` with centers in `T`); the book's `N(ε, T, d)` with open balls differs from it at
countably many `ε` only, so the integral is the same. `youngInv ψ m` is the generalized inverse
`sup {x : ψ(x) ≤ m}`. -/
noncomputable def coveringNumberIntegral (T : Type*) [PseudoEMetricSpace T] (η : ℝ≥0) :
    ℝ≥0∞ :=
  ∫⁻ ε in Ioc (0 : ℝ) η, youngInv ψ (coveringNumber ε.toNNReal (univ : Set T))

/-- The integral comparison in the proof of Lemma 2.2.15 (p. 157): if `εⱼ ≤ η` and
`N(x, T, d) > ψ(4ʲ⁺¹)` for `x < εⱼ`, then `3 ∑ⱼ εⱼ 4ʲ⁺¹ ≤ 4 ∫₀^η ψ⁻¹(N(ε, T, d)) dε`. -/
theorem three_mul_tsum_le_coveringNumberIntegral {T : Type*} [PseudoEMetricSpace T] {η : ℝ≥0}
    (ε : ℕ → ℝ≥0) (hle : ∀ j, ε j ≤ η)
    (hlt : ∀ j (x : ℝ≥0), x < ε j →
      ENNReal.ofReal (ψ (4 ^ (j + 1))) < coveringNumber x (univ : Set T)) :
    3 * ∑' j : ℕ, (ε j : ℝ≥0∞) * 4 ^ (j + 1) ≤ 4 * coveringNumberIntegral ψ T η := by
  set g : ℕ → ℝ → ℝ≥0∞ := fun j => (Ioo (0 : ℝ) (ε j)).indicator fun _ => 4 ^ (j + 1)
    with hg
  have hterm : ∀ j, (ε j : ℝ≥0∞) * 4 ^ (j + 1) = ∫⁻ x in Ioc (0 : ℝ) η, g j x := by
    intro j
    rw [hg, lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right
        (by exact_mod_cast hle j))), Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_coe_nnreal, mul_comm]
  have hpt : ∀ x ∈ Ioc (0 : ℝ) η, 3 * ∑' j, g j x ≤
      4 * youngInv ψ (coveringNumber x.toNNReal (univ : Set T)) := by
    intro x _
    refine le_trans ?_ (three_mul_tsum_four_pow_le _)
    gcongr with j
    simp only [hg, indicator]
    split_ifs with hx h4
    · exact le_rfl
    · exfalso
      apply h4
      have hlt' : x.toNNReal < ε j := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx.1.le]
        exact hx.2
      have h4' : youngExt ψ (((4 ^ (j + 1) : ℝ≥0)) : ℝ≥0∞) ≤
          (coveringNumber x.toNNReal (univ : Set T) : ℝ≥0∞) := by
        rw [youngExt_coe]
        push_cast
        exact (hlt j _ hlt').le
      exact_mod_cast le_youngInv h4'
    · exact zero_le
    · exact le_rfl
  calc 3 * ∑' j : ℕ, (ε j : ℝ≥0∞) * 4 ^ (j + 1)
      = 3 * ∫⁻ x in Ioc (0 : ℝ) η, ∑' j, g j x := by
        rw [lintegral_tsum fun j => (measurable_const.indicator measurableSet_Ioo).aemeasurable]
        exact congrArg _ (tsum_congr hterm)
    _ = ∫⁻ x in Ioc (0 : ℝ) η, 3 * ∑' j, g j x := by
        rw [lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ ∫⁻ x in Ioc (0 : ℝ) η, 4 * youngInv ψ (coveringNumber x.toNNReal (univ : Set T)) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = 4 * coveringNumberIntegral ψ T η := by
        rw [lintegral_const_mul' _ _ (by norm_num)]; rfl

/-- **Lemma 2.2.15** (p. 157). Let `ψ` be a Young function with `ψ(4) ≥ 1`. There is a constant
`K`, depending only on `ψ`, such that every nonempty semimetric space `T` and every `η` at least
the diameter of `T` admit a `ψ`-admissible sequence of nonempty sets `Tⱼ` with
`∑ⱼ sup_t d(t, Tⱼ) 4ʲ ≤ K ∫₀^η ψ⁻¹(N(ε, T, d)) dε`.
The book takes `η = diam T`; when the diameter is infinite the bound is infinite. The book's
construction takes `Tⱼ` a minimal `2εⱼ`-net, or `Tⱼ = T` if `εⱼ = 0`; here `Tⱼ` is a minimal
`(εⱼ + η 8⁻ʲ)`-net, which also covers the case `εⱼ = 0` for a semimetric. -/
theorem IsYoung.exists_admissible_le_coveringNumberIntegral (hψ : IsYoung ψ) (hψ4 : 1 ≤ ψ 4) :
    ∃ K : ℝ≥0, ∀ {T : Type*} [PseudoEMetricSpace T] [Nonempty T] (η : ℝ≥0),
      ediam (univ : Set T) ≤ η → ∃ S : ℕ → Set T, IsAdmissibleSeq ψ S ∧
        (∀ j, (S j).Nonempty) ∧
        ∑' j, (⨆ t, infEDist t (S j)) * 4 ^ j ≤ K * coveringNumberIntegral ψ T η := by
  classical
  -- a point `y₁ > 0` with `ψ(y₁) ≤ 1`
  obtain ⟨x₀, hx₀, hψx₀⟩ := hψ.exists_pos
  set τ : ℝ := min 1 (1 / ψ x₀) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτψ : ψ (τ * x₀) ≤ 1 := by
    refine (hψ.le_mul_self hτ0.le (min_le_left _ _) hx₀.le).trans ?_
    calc τ * ψ x₀ ≤ 1 / ψ x₀ * ψ x₀ := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  set y₁ : ℝ≥0 := (τ * x₀).toNNReal with hy₁
  have hy₁0 : 0 < y₁ := Real.toNNReal_pos.2 (mul_pos hτ0 hx₀)
  have hy₁ψ : youngExt ψ y₁ ≤ 1 := by
    rw [youngExt_coe, hy₁, Real.coe_toNNReal _ (mul_pos hτ0 hx₀).le]
    exact ENNReal.ofReal_le_one.2 hτψ
  refine ⟨2 / y₁ + 2, fun {T} _ _ η hη => ?_⟩
  set I := coveringNumberIntegral ψ T η with hI
  set t₀ : T := Classical.arbitrary T
  have hψj : ∀ j, 1 ≤ j → 1 ≤ ψ (4 ^ j) := fun j hj =>
    hψ4.trans (hψ.mono (by norm_num) (le_self_pow₀ (by norm_num) (by omega)))
  have hN1 : coveringNumber η (univ : Set T) ≤ 1 := coveringNumber_le_one_of_ediam_le hη
  -- `η y₁ ≤ I`
  have hIge : (η : ℝ≥0∞) * y₁ ≤ I := by
    calc (η : ℝ≥0∞) * y₁ = ∫⁻ _ in Ioc (0 : ℝ) η, (y₁ : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]
      _ ≤ I := by
          refine lintegral_mono fun ε => ?_
          refine (le_youngInv hy₁ψ).trans (youngInv_mono ψ ?_)
          have : (1 : ℕ∞) ≤ coveringNumber ε.toNNReal (univ : Set T) :=
            Order.one_le_iff_pos.2 (coveringNumber_pos_iff.2 univ_nonempty)
          exact_mod_cast this
  have hdiam : ∀ s t : T, edist s t ≤ η := fun s t =>
    (edist_le_ediam_of_mem (mem_univ s) (mem_univ t)).trans hη
  -- the trivial case `η = 0`
  rcases eq_or_ne η 0 with rfl | hη0
  · refine ⟨fun _ => {t₀}, ⟨by simp, fun j hj => ?_⟩, fun _ => singleton_nonempty _, ?_⟩
    · simpa using hψj j hj
    · have : ∀ j, (⨆ t, infEDist t ({t₀} : Set T)) * 4 ^ j = 0 := by
        intro j
        simp only [infEDist_singleton]
        have : (⨆ t, edist t t₀) = 0 := by
          refine le_antisymm (iSup_le fun t => ?_) zero_le
          simpa using hdiam t t₀
        rw [this, zero_mul]
      rw [tsum_congr this, tsum_zero]
      exact zero_le
  -- the radii `εⱼ`
  set E : ℕ → Set ℝ≥0 := fun j =>
    {e | (coveringNumber e (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (ψ (4 ^ j))} with hE
  have hηE : ∀ j, 1 ≤ j → η ∈ E j := by
    intro j hj
    simp only [hE, mem_ofPred_eq]
    calc (coveringNumber η (univ : Set T) : ℝ≥0∞) ≤ 1 := by exact_mod_cast hN1
      _ ≤ ENNReal.ofReal (ψ (4 ^ j)) := ENNReal.one_le_ofReal.2 (hψj j hj)
  set ε : ℕ → ℝ≥0 := fun j => sInf (E j) with hε
  have hε_le : ∀ j, 1 ≤ j → ε j ≤ η := fun j hj => csInf_le (OrderBot.bddBelow _) (hηE j hj)
  have hε_gt : ∀ j, 1 ≤ j → ∀ r, ε j < r → r ∈ E j := by
    intro j hj r hr
    obtain ⟨e, he, her⟩ := exists_lt_of_csInf_lt ⟨η, hηE j hj⟩ hr
    simp only [hE, mem_ofPred_eq] at he ⊢
    refine le_trans ?_ he
    exact_mod_cast coveringNumber_anti her.le
  have hε_lt : ∀ j e, e < ε j → e ∉ E j := fun j e he hmem =>
    not_le.2 he (csInf_le (OrderBot.bddBelow _) hmem)
  -- the nets
  set r : ℕ → ℝ≥0 := fun j => ε j + η / 8 ^ j with hr
  have hrE : ∀ j, 1 ≤ j → r j ∈ E j := fun j hj =>
    hε_gt j hj _ (lt_add_of_pos_right _ (div_pos (pos_iff_ne_zero.2 hη0) (by positivity)))
  have hrtop : ∀ j, 1 ≤ j → coveringNumber (r j) (univ : Set T) ≠ ⊤ := by
    intro j hj htop
    have := hrE j hj
    simp only [hE, mem_ofPred_eq, htop] at this
    simp at this
  set S : ℕ → Set T := fun j => if j = 0 then {t₀} else minimalCover (r j) univ with hS
  have hSj : ∀ j, j ≠ 0 → S j = minimalCover (r j) univ := fun j hj => by
    rw [hS]
    simp [hj]
  have hS0 : S 0 = {t₀} := by rw [hS]; rfl
  clear_value S
  have hSadm : IsAdmissibleSeq ψ S := by
    refine ⟨by simp [hS0], fun j hj => ?_⟩
    rw [hSj j (by omega), encard_minimalCover (hrtop j hj)]
    exact hrE j hj
  have hSne : ∀ j, (S j).Nonempty := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hS0]
    · rw [hSj j (by omega)]
      exact (isCover_minimalCover (hrtop j hj)).nonempty univ_nonempty
  have hdist : ∀ j, 1 ≤ j → ∀ t, infEDist t (S j) ≤ r j := by
    intro j hj t
    rw [hSj j (by omega)]
    obtain ⟨c, hc, hd⟩ := (isCover_minimalCover (hrtop j hj)) (mem_univ t)
    exact (infEDist_le_edist_of_mem hc).trans hd
  refine ⟨S, hSadm, hSne, ?_⟩
  -- the series `∑ⱼ εⱼ₊₁ 4ʲ⁺¹` against the integral
  set A : ℝ≥0∞ := ∑' j : ℕ, (ε (j + 1) : ℝ≥0∞) * 4 ^ (j + 1) with hA
  have hAI : 3 * A ≤ 4 * I :=
    three_mul_tsum_le_coveringNumberIntegral (fun j => ε (j + 1))
      (fun j => hε_le (j + 1) (by omega)) (fun j x hx => by
        have hnot := hε_lt (j + 1) _ hx
        simpa only [hE, mem_ofPred_eq, not_le] using hnot)
  have hA2 : A ≤ 2 * I := by
    have : 3 * A ≤ 3 * (2 * I) := hAI.trans (by
      rw [← mul_assoc]
      gcongr
      norm_num)
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 this
  -- assemble
  set f : ℕ → ℝ≥0∞ := fun j => (⨆ t, infEDist t (S j)) * 4 ^ j with hf
  have hsplit : ∑' j, f j = f 0 + ∑' j, f (j + 1) :=
    tsum_eq_zero_add' ENNReal.summable
  have h0 : f 0 ≤ η := by
    simp only [hf, hS0, infEDist_singleton, pow_zero, mul_one]
    exact iSup_le fun t => hdiam t t₀
  have hrest : ∑' j, f (j + 1) ≤ A + η := by
    calc ∑' j, f (j + 1)
        ≤ ∑' j : ℕ, ((ε (j + 1) : ℝ≥0∞) * 4 ^ (j + 1) +
            ((η / 8 ^ (j + 1) : ℝ≥0) : ℝ≥0∞) * 4 ^ (j + 1)) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          rw [← add_mul, hf]
          beta_reduce
          gcongr
          refine iSup_le fun t => (hdist (j + 1) (by omega) t).trans ?_
          simp only [hr]
          push_cast
          exact le_rfl
      _ = A + η := by rw [ENNReal.tsum_add, tsum_div_eight_pow_mul_four_pow]
  have hηI : (η : ℝ≥0∞) ≤ I / y₁ :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hy₁0.ne')) (Or.inl (by simp))).2 hIge
  calc ∑' j, f j ≤ η + (A + η) := by
        rw [hsplit]
        gcongr
    _ = 2 * η + A := by ring
    _ ≤ 2 * (I / y₁) + 2 * I := by gcongr
    _ = ((2 / y₁ + 2 : ℝ≥0) : ℝ≥0∞) * I := by
        rw [ENNReal.coe_add, ENNReal.coe_div hy₁0.ne', add_mul]
        push_cast
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring

end CoveringNumbers


/-! ### Comparison with the entropy bound (p. 157) -/

section Comparison

variable {T : Type*} [PseudoEMetricSpace T]

variable (T) in
/-- The generic chaining functional `γ_p(T, d)` of p. 160: the infimum, over nested sequences of
partitions `T = ∪ₖ T_{j,k}` with at most `e^{2ʲ} − 1` sets at level `j`, of
`sup_t ∑ⱼ diam(Tⱼ(t)) 2^{j/p}`, where `Tⱼ(t)` is the set of the `j`-th partition containing `t`.
In the library's encoding the `j`-th partition is given by the fibers of a labeling
`c j : T → ℕ` (the number of sets is the cardinality of its range), and nestedness says that
`c (j + 1) s = c (j + 1) t` implies `c j s = c j t`. Only the definition is given here, intended
for `p ≥ 1`; the comparison with admissible sequences (Lemma 2.2.17
with `r = 2^{1/p}`, both directions) and the maximal inequality in terms of `γ_p` are in
`EmpiricalProcess.Maximal.GenericChainingPartitions`, and the two-metric bound of Theorem 2.2.19 in
`EmpiricalProcess.Maximal.GenericChainingTwoMetrics`. -/
noncomputable def gammaFunctional (p : ℝ) : ℝ≥0∞ :=
  ⨅ (c : ℕ → T → ℕ) (_ : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t)
    (_ : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1)),
    ⨆ t, ∑' j : ℕ, ediam {s | c j s = c j t} * ENNReal.ofReal (2 ^ ((j : ℝ) / p))

/-- The first term of Theorem 2.2.14 increases if the supremum is moved inside the sum (p. 157):
`sup_t ∑ⱼ d(t, Tⱼ) 4ʲ ≤ ∑ⱼ sup_t d(t, Tⱼ) 4ʲ`. -/
theorem iSup_chainSum_le (S : ℕ → Set T) :
    ⨆ t, chainSum S t ≤ ∑' j, (⨆ t, infEDist t (S j)) * 4 ^ j :=
  iSup_le fun t => ENNReal.tsum_le_tsum fun j => by
    gcongr
    exact le_iSup (fun t => infEDist t (S j)) t

/-- The second term of Theorem 2.2.14 is bounded by the same series (p. 157), since
`ψ(4ʲ⁺¹) ≥ |Tⱼ₊₁|`: `∑ⱼ ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ ≤ ∑ⱼ sup_t d(t, Tⱼ) 4ʲ`. -/
theorem IsAdmissibleSeq.chainAvg_le {S : ℕ → Set T} (hS : IsAdmissibleSeq ψ S)
    (hne : ∀ j, (S j).Nonempty) :
    chainAvg ψ S ≤ ∑' j, (⨆ t, infEDist t (S j)) * 4 ^ j := by
  refine ENNReal.tsum_le_tsum fun j => ?_
  set a : ℝ≥0∞ := ENNReal.ofReal (ψ (4 ^ (j + 1))) with ha
  have hc : ((S (j + 1)).encard : ℝ≥0∞) ≤ a := hS.2 (j + 1) (by omega)
  have h1 : (1 : ℝ≥0∞) ≤ (S (j + 1)).encard := by
    exact_mod_cast Order.one_le_iff_pos.2 (Set.encard_pos.2 (hne (j + 1)))
  have ha0 : a ≠ 0 := (lt_of_lt_of_le one_pos (h1.trans hc)).ne'
  calc a⁻¹ * ∑' u : S (j + 1), infEDist (u : T) (S j) * 4 ^ j
      ≤ a⁻¹ * ∑' _ : S (j + 1), (⨆ t, infEDist t (S j)) * 4 ^ j := by
        gcongr with u
        exact le_iSup (fun t => infEDist t (S j)) (u : T)
    _ = a⁻¹ * (S (j + 1)).encard * ((⨆ t, infEDist t (S j)) * 4 ^ j) := by
        rw [ENNReal.tsum_set_const, mul_assoc]
    _ ≤ a⁻¹ * a * ((⨆ t, infEDist t (S j)) * 4 ^ j) := by gcongr
    _ = (⨆ t, infEDist t (S j)) * 4 ^ j := by
        rw [ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]

/-- **Theorem 2.2.14 combined with Lemma 2.2.15**: the covering-number entropy bound by which
the book obtains Corollary 2.2.5 (p. 158); the corollary itself, with packing numbers
`D(ε, d) ≥ N(ε, d)` and Theorem 2.2.4's condition on `ψ`, is not derived here. General form: if
moreover `ψ(4) ≥ 1`, there is a constant `K` depending only on `φ`, `ψ` and `c` such that for
every separable process on a nonempty semimetric space with `‖X_s − X_t‖_ψ ≤ C d(s, t)` and
every `η ≥ diam T`,
`‖sup_{s,t} |X_s − X_t|‖_φ ≤ K C ∫₀^η ψ⁻¹(N(ε, T, d)) dε`. -/
theorem IsYoung.exists_genericChaining_coveringNumberIntegral (hφ : IsYoung φ)
    (hψ : IsYoung ψ) (hψ4 : 1 ≤ ψ 4) {c : ℝ≥0} (hc : ChainingCompatible φ ψ c) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] [Nonempty T] (X : T → Ω → ℝ),
      (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable →
      ((fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) →
      ∀ η : ℝ≥0, ediam (univ : Set T) ≤ η →
      orliczNormENN φ (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * coveringNumberIntegral ψ T η := by
  obtain ⟨K₁, hK₁⟩ := hφ.exists_genericChaining hψ hc
  obtain ⟨K₂, hK₂⟩ := hψ.exists_admissible_le_coveringNumberIntegral hψ4
  refine ⟨K₁ * (2 * K₂), fun {Ω} _ μ _ {T} _ _ X hX C hinc D hD hsep η hη => ?_⟩
  obtain ⟨S, hS, hne, hsum⟩ := hK₂ η hη
  refine (hK₁ μ X hX C hinc D hD hsep S hS hne).trans ?_
  calc (K₁ : ℝ≥0∞) * C * ((⨆ t, chainSum S t) + chainAvg ψ S)
      ≤ K₁ * C * (∑' j, (⨆ t, infEDist t (S j)) * 4 ^ j +
          ∑' j, (⨆ t, infEDist t (S j)) * 4 ^ j) := by
        gcongr
        · exact iSup_chainSum_le S
        · exact hS.chainAvg_le hne
    _ ≤ K₁ * C * (K₂ * coveringNumberIntegral ψ T η + K₂ * coveringNumberIntegral ψ T η) := by
        gcongr
    _ = ((K₁ * (2 * K₂) : ℝ≥0) : ℝ≥0∞) * C * coveringNumberIntegral ψ T η := by
        push_cast
        ring

/-- **Theorem 2.2.14 (exponential case) combined with Lemma 2.2.15**: for `ψ = ψ_p`, `p ≥ 1`,
there is a constant `K` depending only on `p` such that
`‖sup_{s,t} |X_s − X_t|‖_{ψ_p} ≤ K C ∫₀^η ψ_p⁻¹(N(ε, T, d)) dε` for every separable process on a
nonempty semimetric space with `‖X_s − X_t‖_{ψ_p} ≤ C d(s, t)` and every `η ≥ diam T`. -/
theorem exists_genericChaining_psiExp_coveringNumberIntegral {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] [Nonempty T] (X : T → Ω → ℝ),
      (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm (psiExp p) (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable →
      ((fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) →
      ∀ η : ℝ≥0, ediam (univ : Set T) ≤ η →
      orliczNormENN (psiExp p) (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * coveringNumberIntegral (psiExp p) T η := by
  have hψ4 : 1 ≤ psiExp p 4 := by
    rw [psiExp]
    have h1 : (1 : ℝ) ≤ 4 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
    have := Real.add_one_le_exp ((4 : ℝ) ^ p)
    linarith
  obtain ⟨K₂, hK₂⟩ := (isYoung_psiExp hp).exists_admissible_le_coveringNumberIntegral hψ4
  refine ⟨180 * K₂, fun {Ω} _ μ _ {T} _ _ X hX C hinc D hD hsep η hη => ?_⟩
  obtain ⟨S, hS, hne, hsum⟩ := hK₂ η hη
  refine (genericChaining_psiExp hp μ X hX C hinc D hD hsep S hS hne).trans ?_
  calc 180 * (C : ℝ≥0∞) * ⨆ t, chainSum S t
      ≤ 180 * C * (K₂ * coveringNumberIntegral (psiExp p) T η) := by
        gcongr
        exact (iSup_chainSum_le S).trans hsum
    _ = ((180 * K₂ : ℝ≥0) : ℝ≥0∞) * C * coveringNumberIntegral (psiExp p) T η := by
        push_cast
        ring

end Comparison

end EmpiricalProcess
