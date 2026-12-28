/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Argmax
import EmpiricalProcess.Outer.Transform
import EmpiricalProcess.Weak.OuterConvergence
import EmpiricalProcess.Weak.AlmostSureRepresentation

/-!
# Refinements: the extended continuous mapping theorem

van der Vaart and Wellner (2023), §1.11, pp. 66–69, together with Slutsky's lemma
(Example 1.4.7, pp. 31–32), which is used downstream; its proof uses Lemma 1.10.2 (p. 57) from
`EmpiricalProcess.Weak.AlmostSureRepresentation`.

## Main declarations

* `limitSet Dn`: the set `D∞` of limits of sequences `xn ∈ Dn` (proof of Theorem 1.11.1, p. 66);
  `limitSet_eq_infDist`, `measurableSet_limitSet`.
* `ExtendedContinuity Dn D0 gn g`: the hypothesis of Theorem 1.11.1 (`xn → x` with `xn ∈ Dn`
  and `x ∈ D0` imply `gn(xn) → g(x)`). Its consequences from the proof (p. 66–67):
  `ExtendedContinuity.tendsto_subseq` ("third"), `ExtendedContinuity.continuousOn` ("second"),
  and the library's local uniform form `ExtendedContinuity.eventually_dist_lt`.
* **Theorem 1.11.1 (i)**: `weakConv_extended` (separable limit), from the core
  `weakConv_extended_of_ae_mem` (only `P(X ∈ D∞) = 1` used, as in the hint to Problem 1.11.1);
  `weakConv_extended_of_subset` (Problem 1.11.1: `D0 ⊆ Dn` for all `n`, no separability).
* **Theorem 1.11.1 (ii)**: `tendsto_measure_extended` (separable limit), core
  `tendsto_measure_extended_of_ae_mem`, and `tendsto_measure_extended_of_subset`
  (Problem 1.11.1); with §1.9's `TendstoOuterProb`: `TendstoOuterProb.comp_extended`.
* **Theorem 1.11.1 (iii)**: `TendstoOuterAS.comp_extended` (outer almost sure convergence,
  `TendstoOuterAS` of §1.9), from `tendsto_measure_sup_extended` in the form
  `sup_{m ≥ n} d(Xm, X) →P* 0`; no separability (Problem 1.11.1, first sentence). The bridge
  between the two forms is `tendstoOuterAS_iff_sup`.
* **Counterexample 1.11.2**: `exists_antitone_indicator_not_tendstoOuterAS` (on `[0, 1]` with
  Lebesgue measure), from the abstract core `not_tendstoOuterAS_indicator_of_antitone`.
* **Slutsky's lemma** (Example 1.4.7, and the remark after it, p. 32):
  `tendsto_outerExp_prod_const` (`(Xα, Yα) ⇝ (X, c)`), `weakConv_map_prod_const`
  (`h(Xα, Yα) ⇝ h(X, c)` for continuous `h`), `weakConv_add_const`, `weakConv_smul_const`.
  It uses Lemma 1.10.2 (i), `WeakConv.of_distTendstoOuterProb` (§1.10). The forms with
  `Yα ⇝ δ_c` in place of `Yα →P* c` are `WeakConv.prodMk_const`, `WeakConv.add_const` and
  `WeakConv.smul_const` in `EmpiricalProcess.Weak.ProductSpaces`, derived from these.
* **Theorem 1.11.3** for nonnegative `f`, in `[0, ∞]`:
  (i) `tendsto_outerLIntegral_of_unifIntegrable`, (ii) `tendsto_outerLIntegral_of_limsup_le`;
  the continuous mapping step for bounded real maps continuous on `D0`
  (`tendsto_outerExp_of_continuousAt`, Theorem 1.3.6 in the form used).
  The finiteness of the limit in (i): `lintegral_lt_top_of_unifIntegrable`.
* **Example 1.11.6**, first assertion: `unifIntegrable_of_abs_le`.

## Encodings and conventions (the library's own)

* `gn : Dn → E` is encoded as a total map `gn : D → E`; its values off `Dn` are never used.
  Likewise `g : D0 → E` is a total map `g : D → E`.
* Outer probabilities are measures of arbitrary sets (`μ s = P*(s)`). Convergence in outer
  probability (Definition 1.9.1 (i), p. 52; Definition 1.10.1, p. 57) is written out:
  `∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε < dist (Xn n ω) (X ω)}) atTop (𝓝 0)`, which is
  the definition of `TendstoOuterProb P Xn atTop X` (§1.9).
* **Outer almost sure convergence** (Definition 1.9.1 (iii), `TendstoOuterAS`) is equivalent
  for sequences to `sup_{m ≥ n} d(Xm, X) →P* 0` (Lemma 1.9.2 (iii) and Lemma 1.9.3 (i), p. 53,
  proved in §1.9; `tendstoOuterAS_iff_sup` here restates the second form with `∃ m ≥ n`). The
  book's proof of (iii) also reduces to this form (p. 67).
* **Separability of `X`** (p. 15: `P(X ∈ S) = 1` for a separable measurable `S`) is written as
  `P*(X ∉ S) = 0` for a separable `S`, not required to be measurable (equivalent for measurable
  `X`: the closure of `S` is separable, closed and has the same property).
* **The law of `g(X)`.** In Theorem 1.11.1 (i) the limit law is `P ∘ (g ∘ X)⁻¹`
  (`P.map (g ∘ X)`); the proof shows that `g ∘ X` is almost everywhere measurable (the book: "the
  map `g(X)` is Borel measurable" after modifying `X` on a null set, p. 67).
* **Slutsky.** The product `D × E` carries the product metric `max(d, e)`. In a nonseparable
  space the Borel σ-field of `D × E` can be larger than the product σ-field that Mathlib puts on
  `D × E`, so the joint statement `(Xα, Yα) ⇝ (X, c)` is given in the integral form of
  Definition 1.3.3: `E* f(Xα, Yα) → ∫ f(x, c) dL(x)` for every bounded continuous `f`. The
  hypothesis `Yα ⇝ c` is used in the equivalent form `Yα →P* c` (Lemma 1.10.2 (iii)). The
  book assumes `X` separable and argues by tightness; the proof here goes through Lemma 1.10.2
  (i) and needs no separability.
* **Asymptotic uniform integrability** (p. 68) of a real net `Yα` is written out:
  `Tendsto (fun M => limsup (fun i => E* |Yα| 1{|Yα| > M}) l) atTop (𝓝 0)`, with `E*` the
  `[0, ∞]`-valued `outerLIntegral`.

## Proof notes and deviations

* `D∞` is shown to be Borel (`measurableSet_limitSet`, as `{x : d(x, Dn) → 0}`), and
  `P(X ∈ D∞) = 1` is proved directly from separability and weak convergence (or convergence in
  outer probability) by covering `D∞ᶜ ∩ S` with countably many null balls
  (`measure_compl_limitSet_eq_zero`). The book instead invokes the almost sure representation
  theorem (Theorem 1.10.4; the library has Theorem 1.10.3 and the common construction in
  `EmpiricalProcess.Weak.AlmostSureRepresentation`, but not 1.10.4 (ii)).
* The proofs of (ii) and (iii) use the closed sets `C_j` of `exists_closed_good` in place of
  the book's sets `Bn` and a sequence `δn ↓ 0`; this avoids Problem 1.2.18.
* Theorem 1.11.3 is formalized here for nonnegative `f`, with `[0, ∞]`-valued outer
  expectations; the book's signed version (with the extended-real `E*` of real maps) is in
  `EmpiricalProcess.Weak.MeansSigned`.
* Not formalized: Example 1.11.4 (moments), Example 1.11.5 (Gaussian nets), the second
  assertion of Example 1.11.6 (dominated convergence for signed `Xα`); the last part of
  Problem 1.11.1 (the strengthened subsequence condition); the quotient `Xα / Yα ⇝ X / c` of
  p. 32.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### The set `D∞` and the hypothesis of Theorem 1.11.1 -/

section Domains

variable {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E]

/-- The set `D∞` of all `x` for which there is a sequence `xn ∈ Dn` with `xn → x` (proof of
Theorem 1.11.1, p. 66). -/
def limitSet (Dn : ℕ → Set D) : Set D :=
  {x | ∃ w : ℕ → D, (∀ n, w n ∈ Dn n) ∧ Tendsto w atTop (𝓝 x)}

/-- The hypothesis of **Theorem 1.11.1** (p. 66): if `xn → x` with `xn ∈ Dn` for every `n` and
`x ∈ D0`, then `gn(xn) → g(x)`. -/
def ExtendedContinuity (Dn : ℕ → Set D) (D0 : Set D) (gn : ℕ → D → E) (g : D → E) : Prop :=
  ∀ (x : ℕ → D) (x₀ : D), (∀ n, x n ∈ Dn n) → x₀ ∈ D0 → Tendsto x atTop (𝓝 x₀) →
    Tendsto (fun n => gn n (x n)) atTop (𝓝 (g x₀))

/-- If every `Dn` is nonempty, `D∞ = {x : d(x, Dn) → 0}`. -/
theorem limitSet_eq_infDist (Dn : ℕ → Set D) (hne : ∀ n, (Dn n).Nonempty) :
    limitSet Dn = {x | Tendsto (fun n => infDist x (Dn n)) atTop (𝓝 0)} := by
  ext x
  constructor
  · rintro ⟨w, hw, hwx⟩
    have h0 := tendsto_iff_dist_tendsto_zero.1 hwx
    refine squeeze_zero (fun n => infDist_nonneg) (fun n => ?_) h0
    rw [dist_comm]
    exact infDist_le_dist_of_mem (hw n)
  · intro hx
    have : ∀ n : ℕ, ∃ y ∈ Dn n, dist x y < infDist x (Dn n) + 1 / ((n : ℝ) + 1) := fun n =>
      (infDist_lt_iff (hne n)).1 (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    choose w hw hwd using this
    refine ⟨w, hw, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    have hlim : Tendsto (fun n : ℕ => infDist x (Dn n) + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using hx.add tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [dist_comm]; exact (hwd n).le)
      hlim

/-- `D∞` is a Borel set when every `Dn` is nonempty. -/
theorem measurableSet_limitSet [MeasurableSpace D] [OpensMeasurableSpace D] {Dn : ℕ → Set D}
    (hne : ∀ n, (Dn n).Nonempty) : MeasurableSet (limitSet Dn) := by
  rw [limitSet_eq_infDist Dn hne]
  exact measurableSet_tendsto (𝓝 0) fun n => (continuous_infDist_pt _).measurable

variable {Dn : ℕ → Set D} {D0 : Set D} {gn : ℕ → D → E} {g : D → E}

/-- The "third" property in the proof of Theorem 1.11.1 (p. 66): along a subsequence
`x_{n'} → x ∈ D0 ∩ D∞` with `x_{n'} ∈ D_{n'}`, `g_{n'}(x_{n'}) → g(x)`. The subsequence is
filled out to a whole sequence, as in the book. -/
theorem ExtendedContinuity.tendsto_subseq (hg : ExtendedContinuity Dn D0 gn g) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {y : ℕ → D} (hy : ∀ k, y k ∈ Dn (φ k)) {x₀ : D}
    (hx₀ : x₀ ∈ D0 ∩ limitSet Dn) (hyx : Tendsto y atTop (𝓝 x₀)) :
    Tendsto (fun k => gn (φ k) (y k)) atTop (𝓝 (g x₀)) := by
  classical
  obtain ⟨w, hw, hwx⟩ := hx₀.2
  let z : ℕ → D := fun n => if h : ∃ k, φ k = n then y h.choose else w n
  have hz_phi : ∀ k, z (φ k) = y k := by
    intro k
    have h : ∃ k', φ k' = φ k := ⟨k, rfl⟩
    simp only [z, h, ↓reduceDIte]
    rw [hφ.injective h.choose_spec]
  have hzD : ∀ n, z n ∈ Dn n := by
    intro n
    by_cases h : ∃ k, φ k = n
    · simp only [z, h, ↓reduceDIte]
      have := hy h.choose
      rwa [h.choose_spec] at this
    · simp only [z, h, ↓reduceDIte]
      exact hw n
  have hzx : Tendsto z atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop] at hyx hwx ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hyx ε hε
    obtain ⟨N₂, hN₂⟩ := hwx ε hε
    refine ⟨max (φ N₁) N₂, fun n hn => ?_⟩
    by_cases h : ∃ k, φ k = n
    · simp only [z, h, ↓reduceDIte]
      apply hN₁
      have : φ N₁ ≤ φ h.choose := by rw [h.choose_spec]; exact le_of_max_le_left hn
      exact hφ.le_iff_le.1 this
    · simp only [z, h, ↓reduceDIte]
      exact hN₂ n (le_of_max_le_right hn)
  have := (hg z x₀ hzD hx₀.1 hzx).comp hφ.tendsto_atTop
  refine this.congr fun k => ?_
  simp only [Function.comp_apply, hz_phi]

/-- A local uniform form of the hypothesis of Theorem 1.11.1 at points of `D0 ∩ D∞` (the
library's reformulation of the subsequence argument on pp. 66–67): for `ε > 0` there is
`δ > 0` with `e(gn(y), g(x₀)) < ε` for all large `n` and all `y ∈ Dn` with `d(y, x₀) < δ`. -/
theorem ExtendedContinuity.eventually_dist_lt (hg : ExtendedContinuity Dn D0 gn g) {x₀ : D}
    (hx₀ : x₀ ∈ D0 ∩ limitSet Dn) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ y ∈ Dn n, dist y x₀ < δ → dist (gn n y) (g x₀) < ε := by
  by_contra hcon
  push Not at hcon
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ∃ y ∈ Dn n, dist y x₀ < 1 / ((k : ℝ) + 1) ∧
      ε ≤ dist (gn n y) (g x₀) := fun k => hcon _ Nat.one_div_pos_of_nat
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently hfreq
  choose y hyD hyd hyε using hP
  have hyx : Tendsto y atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun k => dist_nonneg) (fun k => (hyd k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := hg.tendsto_subseq hφ hyD hx₀ hyx
  rw [tendsto_iff_dist_tendsto_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact absurd (hyε k) (not_le.2 hk)

/-- The "second" property in the proof of Theorem 1.11.1 (p. 67): the restriction of `g` to
`D0 ∩ D∞` is continuous. -/
theorem ExtendedContinuity.continuousOn (hg : ExtendedContinuity Dn D0 gn g) :
    ContinuousOn g (D0 ∩ limitSet Dn) := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hev⟩ := hg.eventually_dist_lt hx₀ (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro x hx hxd
  obtain ⟨w, hw, hwx⟩ := hx.2
  have hlim := hg w x hw hx.1 hwx
  have hw' : ∀ᶠ n in atTop, dist (w n) x₀ < δ := by
    have : ∀ᶠ n in atTop, dist (w n) x < δ / 2 :=
      (tendsto_iff_dist_tendsto_zero.1 hwx).eventually (gt_mem_nhds (half_pos hδ))
    filter_upwards [this] with n hn
    calc dist (w n) x₀ ≤ dist (w n) x + dist x x₀ := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hn hxd
      _ = δ := add_halves δ
  have hbound : ∀ᶠ n in atTop, dist (gn n (w n)) (g x₀) ≤ ε / 2 := by
    filter_upwards [hev, hw'] with n hn hn' using (hn _ (hw n) hn').le
  have : dist (g x) (g x₀) ≤ ε / 2 := le_of_tendsto (hlim.dist tendsto_const_nhds) hbound
  linarith

/-- Closed sets on which the convergence `gn → g` is uniform at a fixed scale; used in the
proofs of Theorem 1.11.1 (ii) and (iii) in place of the book's sets `Bn` (p. 67). For `ε > 0`
there are closed sets `C_j ↑` covering `D0 ∩ D∞` such that `e(gm(y), g(x)) ≤ ε` whenever
`x ∈ C_j ∩ D0 ∩ D∞`, `m ≥ j`, `y ∈ Dm` and `d(y, x) < 1/(j+1)`. -/
theorem ExtendedContinuity.exists_closed_good (hg : ExtendedContinuity Dn D0 gn g) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℕ → Set D, (∀ j, IsClosed (C j)) ∧ Monotone C ∧ D0 ∩ limitSet Dn ⊆ ⋃ j, C j ∧
      ∀ j, ∀ x ∈ C j ∩ (D0 ∩ limitSet Dn), ∀ m ≥ j, ∀ y ∈ Dn m,
        dist y x < 1 / ((j : ℝ) + 1) → dist (gn m y) (g x) ≤ ε := by
  let W : ℕ → Set D := fun j => {x | x ∈ D0 ∩ limitSet Dn ∧ ∀ m ≥ j, ∀ y ∈ Dn m,
    dist y x < 1 / ((j : ℝ) + 1) → dist (gn m y) (g x) ≤ ε}
  refine ⟨fun j => closure (W j), fun j => isClosed_closure, ?_, ?_, ?_⟩
  · intro j j' hjj'
    refine closure_mono fun x hx => ⟨hx.1, fun m hm y hy hyx => hx.2 m (le_trans hjj' hm) y hy
      (lt_of_lt_of_le hyx (Nat.one_div_le_one_div hjj'))⟩
  · intro x hx
    obtain ⟨δ, hδ, hev⟩ := hg.eventually_dist_lt hx hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.2 ⟨max N k, subset_closure ⟨hx, fun m hm y hy hyx => ?_⟩⟩
    refine (hN m (le_trans (le_max_left _ _) hm) y hy ?_).le
    calc dist y x < 1 / (((max N k : ℕ) : ℝ) + 1) := hyx
      _ ≤ 1 / ((k : ℝ) + 1) := Nat.one_div_le_one_div (le_max_right _ _)
      _ < δ := hk
  · intro j x hx m hm y hy hyx
    have hcont : ContinuousWithinAt g (W j) x :=
      (hg.continuousOn x hx.2).mono fun z hz => hz.1
    have : (𝓝[W j] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx.1
    have h1 : Tendsto (fun z => dist (gn m y) (g z)) (𝓝[W j] x) (𝓝 (dist (gn m y) (g x))) :=
      tendsto_const_nhds.dist hcont
    refine le_of_tendsto h1 ?_
    have h2 : ∀ᶠ z in 𝓝[W j] x, dist y z < 1 / ((j : ℝ) + 1) :=
      (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.dist continuous_id).tendsto x)).eventually (gt_mem_nhds hyx)
    filter_upwards [h2, self_mem_nhdsWithin] with z hz hzW
    exact hzW.2 m hm y hy hz

end Domains

/-! ### Measure-theoretic lemmas -/

section MeasureLemmas

variable {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E] [MeasurableSpace D]

/-- **`P(X ∈ D∞) = 1` for a separable limit.** If `ν` is concentrated on a separable set `S`
and every ball `B(c, r)` that misses infinitely many `Dn` by the margin `2r` is `ν`-null, then
`ν(D∞ᶜ) = 0`. The library's replacement for the appeal to the almost sure representation
theorem in the proof of Theorem 1.11.1 (p. 66). -/
theorem measure_compl_limitSet_eq_zero {Dn : ℕ → Set D} (hne : ∀ n, (Dn n).Nonempty)
    (ν : Measure D) {S : Set D} (hS : TopologicalSpace.IsSeparable S) (hSν : ν Sᶜ = 0)
    (hball : ∀ c : D, ∀ r : ℝ, 0 < r → (∃ᶠ n in atTop, ∀ y ∈ Dn n, 2 * r ≤ dist y c) →
      ν (ball c r) = 0) :
    ν (limitSet Dn)ᶜ = 0 := by
  obtain ⟨C, hCc, hSC⟩ := hS
  let bad : D → ℕ → Prop := fun c k =>
    ∃ᶠ n in atTop, ∀ y ∈ Dn n, 2 * (1 / ((k : ℝ) + 1)) ≤ dist y c
  have hsub : (limitSet Dn)ᶜ ⊆
      (⋃ (p : C × ℕ) (_ : bad p.1 p.2), ball (p.1 : D) (1 / ((p.2 : ℝ) + 1))) ∪ Sᶜ := by
    intro x hx
    by_cases hxS : x ∈ S
    swap
    · exact Or.inr hxS
    left
    rw [mem_compl_iff, limitSet_eq_infDist Dn hne, mem_ofPred_eq, Metric.tendsto_nhds] at hx
    push Not at hx
    obtain ⟨η, hη, hfreq⟩ := hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < η / 3)
    have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨c, hcC, hxc⟩ := Metric.mem_closure_iff.1 (hSC hxS) _ hr
    refine mem_iUnion₂.2 ⟨(⟨c, hcC⟩, k), ?_, by rw [mem_ball]; exact hxc⟩
    refine hfreq.mono fun n hn y hy => ?_
    rw [Real.dist_0_eq_abs, abs_of_nonneg infDist_nonneg] at hn
    have h1 : infDist x (Dn n) ≤ dist x y := infDist_le_dist_of_mem hy
    have h2 : dist x y ≤ dist x c + dist c y := dist_triangle _ _ _
    rw [dist_comm c y] at h2
    simp only
    linarith
  have : Countable C := hCc.to_subtype
  refine measure_mono_null hsub (measure_union_null ?_ hSν)
  exact measure_iUnion_null fun p => measure_iUnion_null fun hp =>
    hball _ _ Nat.one_div_pos_of_nat hp

variable [MeasurableSpace E] [BorelSpace E]

/-- If `X ∈ D0` everywhere, `X ∈ M` almost surely for a Borel set `M`, and `g` is continuous on
`D0 ∩ M`, then `g ∘ X` is almost everywhere measurable (proof of Theorem 1.11.1, p. 67). -/
theorem aemeasurable_comp_of_continuousOn [OpensMeasurableSpace D] {Ω' : Type*}
    [MeasurableSpace Ω'] {P : Measure Ω'}
    {X : Ω' → D} (hX : Measurable X) {D0 M : Set D} (hX0 : ∀ ω, X ω ∈ D0)
    (hM : MeasurableSet M) (hXM : P (X ⁻¹' Mᶜ) = 0) {g : D → E}
    (hg : ContinuousOn g (D0 ∩ M)) : AEMeasurable (fun ω => g (X ω)) P := by
  classical
  rcases isEmpty_or_nonempty Ω' with hΩ | ⟨⟨ω₀⟩⟩
  · exact Subsingleton.measurable.aemeasurable
  let Y : Ω' → E := fun ω => if X ω ∈ M then g (X ω) else g (X ω₀)
  have hY : Measurable Y := by
    refine measurable_of_isOpen fun V hV => ?_
    obtain ⟨U, hU, hUV⟩ := continuousOn_iff'.1 hg V hV
    have : Y ⁻¹' V = X ⁻¹' (U ∩ M) ∪ (X ⁻¹' Mᶜ ∩ {_ω | g (X ω₀) ∈ V}) := by
      ext ω
      have hiff := Set.ext_iff.1 hUV (X ω)
      simp only [mem_inter_iff, mem_preimage] at hiff
      by_cases hm : X ω ∈ M
      · simp only [Y, hm, ite_true, mem_preimage, mem_union, mem_inter_iff, mem_compl_iff,
          not_true_eq_false, false_and, or_false, and_true]
        simpa [hX0 ω, hm] using hiff
      · simp [Y, hm]
    rw [this]
    exact (hX (hU.measurableSet.inter hM)).union ((hX hM.compl).inter (MeasurableSet.const _))
  refine hY.aemeasurable.congr ?_
  have hae : ∀ᵐ ω ∂P, X ω ∈ M := by
    rw [ae_iff]
    exact hXM
  filter_upwards [hae] with ω hω
  simp [Y, hω]

/-- Closed sets of full limit probability: if `T ⊆ ⋃ C_j` with `C_j ↑` closed and
`P(X ∉ T) = 0`, then `P(X ∉ C_j) → 0`. -/
theorem tendsto_measure_preimage_compl [OpensMeasurableSpace D] {Ω' : Type*}
    [MeasurableSpace Ω'] {P : Measure Ω'} [IsFiniteMeasure P] {X : Ω' → D} (hX : Measurable X)
    {T : Set D} (hXT : P (X ⁻¹' Tᶜ) = 0) {C : ℕ → Set D} (hC : ∀ j, IsClosed (C j))
    (hmono : Monotone C) (hcov : T ⊆ ⋃ j, C j) :
    Tendsto (fun j => P (X ⁻¹' (C j)ᶜ)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun j => X ⁻¹' (C j)ᶜ)
    (fun j => (hX (hC j).isOpen_compl.measurableSet).nullMeasurableSet)
    (fun j j' h => preimage_mono (compl_subset_compl.2 (hmono h))) ⟨0, measure_ne_top _ _⟩
  have h0 : P (⋂ j, X ⁻¹' (C j)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hXT
    rw [mem_preimage, mem_compl_iff]
    intro hωT
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hωT)
    exact mem_iInter.1 hω j hj
  rw [h0] at h
  exact h

end MeasureLemmas

/-! ### Theorem 1.11.1 (i): weak convergence -/

section WeakPart

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {D E : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {Dn : ℕ → Set D} {D0 : Set D} {gn : ℕ → D → E} {g : D → E}
  {Xn : ∀ n, Ω n → D}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {X : Ω' → D}

/-- **Theorem 1.11.1 (i)**, core form (p. 66; proof p. 67): under the hypothesis of the theorem,
if `Xn ⇝ X` with `X` Borel measurable, taking values in `D0`, and `P(X ∈ D∞) = 1`, then
`gn(Xn) ⇝ g(X)`. As the hint to Problem 1.11.1 (p. 69) notes, separability is used only to
ensure `P(X ∈ D∞) = 1`. -/
theorem weakConv_extended_of_ae_mem (hg : ExtendedContinuity Dn D0 gn g)
    (hXn : ∀ n ω, Xn n ω ∈ Dn n) (hX : Measurable X) (hX0 : ∀ ω, X ω ∈ D0)
    (hXinf : P (X ⁻¹' (limitSet Dn)ᶜ) = 0) (h : WeakConv μ Xn atTop (P.map X)) :
    WeakConv μ (fun n ω => gn n (Xn n ω)) atTop (P.map fun ω => g (X ω)) := by
  have hne : ∀ n, (Dn n).Nonempty := fun n =>
    ⟨_, hXn n (nonempty_of_isProbabilityMeasure (μ n)).some⟩
  have hM := measurableSet_limitSet hne
  have hgX : AEMeasurable (fun ω => g (X ω)) P :=
    aemeasurable_comp_of_continuousOn hX hX0 hM hXinf hg.continuousOn
  refine weakConv_of_forall_isClosed fun F hF => ?_
  rw [Measure.map_apply_of_aemeasurable hgX hF.measurableSet]
  let A : ℕ → Set D := fun k => closure (⋃ m ≥ k, Dn m ∩ gn m ⁻¹' F)
  have hstep : ∀ k, limsup (fun n => μ n {ω | gn n (Xn n ω) ∈ F}) atTop ≤ P (X ⁻¹' A k) := by
    intro k
    calc limsup (fun n => μ n {ω | gn n (Xn n ω) ∈ F}) atTop
        ≤ limsup (fun n => μ n {ω | Xn n ω ∈ A k}) atTop := by
          refine limsup_le_limsup ?_
          filter_upwards [eventually_ge_atTop k] with n hn
          exact measure_mono fun ω hω => subset_closure (mem_iUnion₂.2 ⟨n, hn, hXn n ω, hω⟩)
      _ ≤ P.map X (A k) := h.limsup_measure_le_of_isClosed isClosed_closure
      _ = P (X ⁻¹' A k) := Measure.map_apply hX isClosed_closure.measurableSet
  have hanti : Antitone A := by
    intro k k' hkk'
    refine closure_mono fun x hx => ?_
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨m, hm, hx⟩ := hx
    exact ⟨m, le_trans hkk' hm, hx⟩
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := fun k => X ⁻¹' A k)
    (fun k => (hX isClosed_closure.measurableSet).nullMeasurableSet)
    (fun k k' h => preimage_mono (hanti h)) ⟨0, measure_ne_top _ _⟩
  have key : ∀ x ∈ D0 ∩ limitSet Dn, (∀ k, x ∈ A k) → g x ∈ F := by
    intro x hx hA
    by_contra hxF
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl (g x) hxF
    obtain ⟨δ, hδ, hev⟩ := hg.eventually_dist_lt hx hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.1 (hA N) δ hδ
    simp only [mem_iUnion, mem_inter_iff, mem_preimage] at hy
    obtain ⟨m, hm, hyD, hyF⟩ := hy
    have := hN m hm y hyD (by rwa [dist_comm])
    exact hball (by rwa [mem_ball]) hyF
  have hinter : P (⋂ k, X ⁻¹' A k) ≤ P ((fun ω => g (X ω)) ⁻¹' F) := by
    refine (measure_mono (t := (fun ω => g (X ω)) ⁻¹' F ∪ X ⁻¹' (limitSet Dn)ᶜ) ?_).trans
      ((measure_union_le _ _).trans (by rw [hXinf, add_zero]))
    intro ω hω
    by_cases hωM : X ω ∈ limitSet Dn
    · exact Or.inl (key (X ω) ⟨hX0 ω, hωM⟩ fun k => mem_iInter.1 hω k)
    · exact Or.inr hωM
  exact (ge_of_tendsto' hlim hstep).trans hinter

/-- **Theorem 1.11.1 (i)** (p. 66): under the hypothesis of the theorem, if `Xn ⇝ X` with `X`
Borel measurable, separable and taking values in `D0`, then `gn(Xn) ⇝ g(X)`. Separability is
`P*(X ∉ S) = 0` for a separable `S`. -/
theorem weakConv_extended (hg : ExtendedContinuity Dn D0 gn g)
    (hXn : ∀ n ω, Xn n ω ∈ Dn n) (hX : Measurable X) (hX0 : ∀ ω, X ω ∈ D0)
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ P (X ⁻¹' Sᶜ) = 0)
    (h : WeakConv μ Xn atTop (P.map X)) :
    WeakConv μ (fun n ω => gn n (Xn n ω)) atTop (P.map fun ω => g (X ω)) := by
  have hne : ∀ n, (Dn n).Nonempty := fun n =>
    ⟨_, hXn n (nonempty_of_isProbabilityMeasure (μ n)).some⟩
  obtain ⟨S, hS, hSP⟩ := hsep
  have hSc : P.map X (closure S)ᶜ = 0 := by
    rw [Measure.map_apply hX isClosed_closure.isOpen_compl.measurableSet]
    exact measure_mono_null (preimage_mono (compl_subset_compl.2 subset_closure)) hSP
  have hball : ∀ c : D, ∀ r : ℝ, 0 < r → (∃ᶠ n in atTop, ∀ y ∈ Dn n, 2 * r ≤ dist y c) →
      P.map X (ball c r) = 0 := by
    intro c r hr hfr
    refine le_antisymm ((h.le_liminf_one_sub_measure_of_isOpen isOpen_ball).trans
      (liminf_le_of_frequently_le ?_)) bot_le
    refine hfr.mono fun n hn => ?_
    have : {ω | Xn n ω ∉ ball c r} = univ := eq_univ_of_forall fun ω hω => by
      rw [mem_ball] at hω
      have := hn _ (hXn n ω)
      linarith
    rw [this, measure_univ, tsub_self]
  have hinf := measure_compl_limitSet_eq_zero hne (P.map X) hS.closure hSc hball
  rw [Measure.map_apply hX (measurableSet_limitSet hne).compl] at hinf
  exact weakConv_extended_of_ae_mem hg hXn hX hX0 hinf h

/-- **Problem 1.11.1** (p. 69), for part (i): if every `Dn` contains `D0`, separability of `X`
is not needed (then `D0 ⊆ D∞`). -/
theorem weakConv_extended_of_subset (hg : ExtendedContinuity Dn D0 gn g)
    (hXn : ∀ n ω, Xn n ω ∈ Dn n) (hX : Measurable X) (hX0 : ∀ ω, X ω ∈ D0)
    (hD0 : ∀ n, D0 ⊆ Dn n) (h : WeakConv μ Xn atTop (P.map X)) :
    WeakConv μ (fun n ω => gn n (Xn n ω)) atTop (P.map fun ω => g (X ω)) := by
  refine weakConv_extended_of_ae_mem hg hXn hX hX0 ?_ h
  have : X ⁻¹' (limitSet Dn)ᶜ = ∅ := eq_empty_of_forall_notMem fun ω hω =>
    hω ⟨fun _ => X ω, fun n => hD0 n (hX0 ω), tendsto_const_nhds⟩
  rw [this, measure_empty]

end WeakPart

/-! ### Theorem 1.11.1 (ii) and (iii): outer probability and outer almost sure convergence -/

section ProbPart

variable {D E : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [PseudoMetricSpace E]
  {Dn : ℕ → Set D} {D0 : Set D} {gn : ℕ → D → E} {g : D → E}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xn : ℕ → Ω → D} {X : Ω → D}

/-- **Theorem 1.11.1 (ii)**, core form (p. 66; proof p. 67): if `Xn →P* X`, with `X` Borel
measurable, taking values in `D0`, and `P(X ∈ D∞) = 1`, then `gn(Xn) →P* g(X)`. -/
theorem tendsto_measure_extended_of_ae_mem (hg : ExtendedContinuity Dn D0 gn g)
    (hXn : ∀ n ω, Xn n ω ∈ Dn n) (hX : Measurable X) (hX0 : ∀ ω, X ω ∈ D0)
    (hXinf : P (X ⁻¹' (limitSet Dn)ᶜ) = 0)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε < dist (Xn n ω) (X ω)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ε < dist (gn n (Xn n ω)) (g (X ω))}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨C, hC, hmono, hcov, hgood⟩ := hg.exists_closed_good hε
  have hT : P (X ⁻¹' (D0 ∩ limitSet Dn)ᶜ) = 0 :=
    measure_mono_null (fun ω hω => by
      simp only [mem_preimage, mem_compl_iff, mem_inter_iff, not_and] at hω ⊢
      exact hω (hX0 ω)) hXinf
  have hCl := tendsto_measure_preimage_compl hX hT hC hmono hcov
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨j, hj⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hCl (η / 2) hη2)
  have hr : (0 : ℝ) < 1 / ((j : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hd := ENNReal.tendsto_nhds_zero.1 (h _ (half_pos hr)) (η / 2) hη2
  filter_upwards [hd, eventually_ge_atTop j] with n hn hnj
  calc P {ω | ε < dist (gn n (Xn n ω)) (g (X ω))}
      ≤ P ({ω | 1 / ((j : ℝ) + 1) / 2 < dist (Xn n ω) (X ω)} ∪ X ⁻¹' (C j)ᶜ ∪
          X ⁻¹' (D0 ∩ limitSet Dn)ᶜ) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, mem_preimage, mem_compl_iff, not_or, not_lt,
          not_not] at hcon
        obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
        have := hgood j (X ω) ⟨h2, h3⟩ n hnj (Xn n ω) (hXn n ω)
          (lt_of_le_of_lt h1 (half_lt_self hr))
        exact absurd hω (not_lt.2 this)
    _ ≤ P {ω | 1 / ((j : ℝ) + 1) / 2 < dist (Xn n ω) (X ω)} + P (X ⁻¹' (C j)ᶜ) +
          P (X ⁻¹' (D0 ∩ limitSet Dn)ᶜ) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ η / 2 + η / 2 + 0 := by rw [hT]; gcongr; exact hj j le_rfl
    _ = η := by rw [add_zero, ENNReal.add_halves]

/-- **Theorem 1.11.1 (ii)** (p. 66): if `Xn →P* X` with `X` Borel measurable, separable and
taking values in `D0`, then `gn(Xn) →P* g(X)`. -/
theorem tendsto_measure_extended (hg : ExtendedContinuity Dn D0 gn g)
    (hXn : ∀ n ω, Xn n ω ∈ Dn n) (hX : Measurable X) (hX0 : ∀ ω, X ω ∈ D0)
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ P (X ⁻¹' Sᶜ) = 0)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε < dist (Xn n ω) (X ω)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ε < dist (gn n (Xn n ω)) (g (X ω))}) atTop (𝓝 0) := by
  have hne : ∀ n, (Dn n).Nonempty := fun n =>
    ⟨_, hXn n (nonempty_of_isProbabilityMeasure P).some⟩
  obtain ⟨S, hS, hSP⟩ := hsep
  have hSc : P.map X (closure S)ᶜ = 0 := by
    rw [Measure.map_apply hX isClosed_closure.isOpen_compl.measurableSet]
    exact measure_mono_null (preimage_mono (compl_subset_compl.2 subset_closure)) hSP
  have hball : ∀ c : D, ∀ r : ℝ, 0 < r → (∃ᶠ n in atTop, ∀ y ∈ Dn n, 2 * r ≤ dist y c) →
      P.map X (ball c r) = 0 := by
    intro c r hr hfr
    rw [Measure.map_apply hX measurableSet_ball]
    refine le_antisymm (ge_of_tendsto_of_frequently (h r hr) (hfr.mono fun n hn => ?_))
      bot_le
    refine measure_mono fun ω hω => ?_
    rw [mem_preimage, mem_ball] at hω
    have h1 := hn _ (hXn n ω)
    have h2 : dist (Xn n ω) c ≤ dist (Xn n ω) (X ω) + dist (X ω) c := dist_triangle _ _ _
    show r < dist (Xn n ω) (X ω)
    linarith
  have hinf := measure_compl_limitSet_eq_zero hne (P.map X) hS.closure hSc hball
  rw [Measure.map_apply hX (measurableSet_limitSet hne).compl] at hinf
  exact tendsto_measure_extended_of_ae_mem hg hXn hX hX0 hinf h

/-- **Problem 1.11.1** (p. 69), for part (ii): if every `Dn` contains `D0`, separability of `X`
is not needed. -/
theorem tendsto_measure_extended_of_subset (hg : ExtendedContinuity Dn D0 gn g)
    (hXn : ∀ n ω, Xn n ω ∈ Dn n) (hX : Measurable X) (hX0 : ∀ ω, X ω ∈ D0)
    (hD0 : ∀ n, D0 ⊆ Dn n)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε < dist (Xn n ω) (X ω)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ε < dist (gn n (Xn n ω)) (g (X ω))}) atTop (𝓝 0) := by
  refine tendsto_measure_extended_of_ae_mem hg hXn hX hX0 ?_ h
  have : X ⁻¹' (limitSet Dn)ᶜ = ∅ := eq_empty_of_forall_notMem fun ω hω =>
    hω ⟨fun _ => X ω, fun n => hD0 n (hX0 ω), tendsto_const_nhds⟩
  rw [this, measure_empty]

/-- **Theorem 1.11.1 (iii)** (p. 66; proof p. 67), with outer almost sure convergence in the
equivalent form `sup_{m ≥ n} d(Xm, X) →P* 0` (Lemmas 1.9.2 (iii) and 1.9.3 (i), p. 53; see
`tendstoOuterAS_iff_sup` and `TendstoOuterAS.comp_extended`; the book's proof of (iii) reduces
to this form): if
`P*(sup_{m ≥ n} d(Xm, X) > ε) → 0` for every `ε > 0`, with `X` Borel measurable and taking
values in `D0`, then `P*(sup_{m ≥ n} e(gm(Xm), g(X)) > ε) → 0`. No separability is needed
(Problem 1.11.1, p. 69): here `P(X ∈ D∞) = 1` follows from the hypothesis. -/
theorem tendsto_measure_sup_extended (hg : ExtendedContinuity Dn D0 gn g)
    (hXn : ∀ n ω, Xn n ω ∈ Dn n) (hX : Measurable X) (hX0 : ∀ ω, X ω ∈ D0)
    (h : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ m ≥ n, ε < dist (Xn m ω) (X ω)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ∃ m ≥ n, ε < dist (gn m (Xn m ω)) (g (X ω))}) atTop
      (𝓝 0) := by
  have hXinf : P (X ⁻¹' (limitSet Dn)ᶜ) = 0 := by
    have hsub : X ⁻¹' (limitSet Dn)ᶜ ⊆
        ⋃ k : ℕ, ⋂ n : ℕ, {ω | ∃ m ≥ n, 1 / ((k : ℝ) + 1) < dist (Xn m ω) (X ω)} := by
      intro ω hω
      by_contra hcon
      simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, not_exists, not_forall] at hcon
      refine hω ⟨fun m => Xn m ω, fun m => hXn m ω, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn⟩ := hcon k
      push Not at hn
      exact ⟨n, fun m hm => lt_of_le_of_lt (hn m hm) hk⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    exact le_antisymm (ge_of_tendsto' (h _ Nat.one_div_pos_of_nat)
      fun n => measure_mono (iInter_subset _ n)) bot_le
  intro ε hε
  obtain ⟨C, hC, hmono, hcov, hgood⟩ := hg.exists_closed_good hε
  have hT : P (X ⁻¹' (D0 ∩ limitSet Dn)ᶜ) = 0 :=
    measure_mono_null (fun ω hω => by
      simp only [mem_preimage, mem_compl_iff, mem_inter_iff, not_and] at hω ⊢
      exact hω (hX0 ω)) hXinf
  have hCl := tendsto_measure_preimage_compl hX hT hC hmono hcov
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨j, hj⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hCl (η / 2) hη2)
  have hr : (0 : ℝ) < 1 / ((j : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hd := ENNReal.tendsto_nhds_zero.1 (h _ (half_pos hr)) (η / 2) hη2
  filter_upwards [hd, eventually_ge_atTop j] with n hn hnj
  calc P {ω | ∃ m ≥ n, ε < dist (gn m (Xn m ω)) (g (X ω))}
      ≤ P ({ω | ∃ m ≥ n, 1 / ((j : ℝ) + 1) / 2 < dist (Xn m ω) (X ω)} ∪ X ⁻¹' (C j)ᶜ ∪
          X ⁻¹' (D0 ∩ limitSet Dn)ᶜ) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨m, hm, hmω⟩ := hω
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, mem_preimage, mem_compl_iff, not_or, not_not]
          at hcon
        obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
        push Not at h1
        have := hgood j (X ω) ⟨h2, h3⟩ m (le_trans hnj hm) (Xn m ω) (hXn m ω)
          (lt_of_le_of_lt (h1 m hm) (half_lt_self hr))
        exact absurd hmω (not_lt.2 this)
    _ ≤ P {ω | ∃ m ≥ n, 1 / ((j : ℝ) + 1) / 2 < dist (Xn m ω) (X ω)} + P (X ⁻¹' (C j)ᶜ) +
          P (X ⁻¹' (D0 ∩ limitSet Dn)ᶜ) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ η / 2 + η / 2 + 0 := by rw [hT]; gcongr; exact hj j le_rfl
    _ = η := by rw [add_zero, ENNReal.add_halves]

/-- **Counterexample 1.11.2** (p. 67), abstract core: for decreasing sets `Bn` with empty
intersection and outer probability one, `1_{Bn}(ω) → 0` for every `ω`, but
`P*(sup_{m ≥ n} 1_{Bm} > 1/2) = 1` for every `n`. See `exists_antitone_indicator_not_tendstoOuterAS`
for the book's instance. -/
theorem not_tendstoOuterAS_indicator_of_antitone (B : ℕ → Set Ω) (hB : Antitone B)
    (hB0 : ⋂ n, B n = ∅)
    (hB1 : ∀ n, P (B n) = 1) :
    (∀ ω, Tendsto (fun n => (B n).indicator (fun _ => (1 : ℝ)) ω) atTop (𝓝 0)) ∧
      ∀ n, P {ω | ∃ m ≥ n, (1 / 2 : ℝ) < dist ((B m).indicator (fun _ => (1 : ℝ)) ω) 0} = 1 := by
  refine ⟨fun ω => ?_, fun n => ?_⟩
  · have : ω ∉ ⋂ n, B n := by rw [hB0]; exact notMem_empty ω
    obtain ⟨N, hN⟩ := (mem_iInter.not.1 this |> not_forall.1)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    exact indicator_of_notMem (fun h => hN (hB hn h)) _
  · refine le_antisymm prob_le_one ((hB1 n).symm.le.trans (measure_mono fun ω hω => ?_))
    refine ⟨n, le_rfl, ?_⟩
    rw [indicator_of_mem hω, dist_zero_right, norm_one]
    norm_num

/-- **Theorem 1.11.1 (ii)** (p. 66) with §1.9's `TendstoOuterProb`: if `Xn →P* X` with `X`
Borel measurable, separable and taking values in `D0`, then `gn(Xn) →P* g(X)`. -/
theorem TendstoOuterProb.comp_extended (hg : ExtendedContinuity Dn D0 gn g)
    (hXn : ∀ n ω, Xn n ω ∈ Dn n) (hX : Measurable X) (hX0 : ∀ ω, X ω ∈ D0)
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ P (X ⁻¹' Sᶜ) = 0)
    (h : TendstoOuterProb P Xn atTop X) :
    TendstoOuterProb P (fun n ω => gn n (Xn n ω)) atTop (g ∘ X) :=
  tendsto_measure_extended hg hXn hX hX0 hsep h

end ProbPart

section OuterAS

variable {D : Type*} [PseudoMetricSpace D] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Xn : ℕ → Ω → D} {X : Ω → D}

omit [MeasurableSpace Ω] in
/-- The two ways of writing `P*(sup_{m ≥ n} d(Xm, X) > ε)`: with an `edist` supremum, as in §1.9
(`tendstoAlmostUniformly_iff_sup`), and with `∃ m ≥ n`, as in Theorem 1.11.1 (iii) here. -/
theorem setOf_ofReal_lt_iSup_edist {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    {ω | ENNReal.ofReal ε < ⨆ m ≥ n, edist (Xn m ω) (X ω)} =
      {ω | ∃ m ≥ n, ε < dist (Xn m ω) (X ω)} := by
  ext ω
  simp only [mem_ofPred_eq, lt_iSup_iff, exists_prop, lt_dist_iff_ofReal_lt_edist hε]

/-- For sequences, `Xn →as* X` (Definition 1.9.1 (iii)) if and only if
`P*(sup_{m ≥ n} d(Xm, X) > ε) → 0` for every `ε > 0` (Lemma 1.9.2 (iii) and Lemma 1.9.3 (i),
p. 53, from §1.9). -/
theorem tendstoOuterAS_iff_sup [IsFiniteMeasure P] :
    TendstoOuterAS P Xn atTop X ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ m ≥ n, ε < dist (Xn m ω) (X ω)}) atTop (𝓝 0) := by
  rw [tendstoOuterAS_iff_tendstoAlmostUniformly, tendstoAlmostUniformly_iff_sup]
  refine forall_congr' fun ε => imp_congr_right fun hε => ?_
  simp only [setOf_ofReal_lt_iSup_edist hε.le]

variable [MeasurableSpace D] [OpensMeasurableSpace D] [IsProbabilityMeasure P]
  {E : Type*} [PseudoMetricSpace E] {Dn : ℕ → Set D} {D0 : Set D} {gn : ℕ → D → E} {g : D → E}

/-- **Theorem 1.11.1 (iii)** (p. 66): under the hypothesis of the theorem, if `Xn →as* X` with
`X` Borel measurable and taking values in `D0`, then `gn(Xn) →as* g(X)`. No separability is
needed (Problem 1.11.1, p. 69). -/
theorem TendstoOuterAS.comp_extended (hg : ExtendedContinuity Dn D0 gn g)
    (hXn : ∀ n ω, Xn n ω ∈ Dn n) (hX : Measurable X) (hX0 : ∀ ω, X ω ∈ D0)
    (h : TendstoOuterAS P Xn atTop X) :
    TendstoOuterAS P (fun n ω => gn n (Xn n ω)) atTop (g ∘ X) :=
  tendstoOuterAS_iff_sup.2
    (tendsto_measure_sup_extended hg hXn hX hX0 (tendstoOuterAS_iff_sup.1 h))

end OuterAS

/-- **Counterexample 1.11.2** (p. 67): pointwise convergence `gn(Xn(ω)) → g(X(ω))` for every
`ω` does not suffice in Theorem 1.11.1 (iii). On `[0, 1]` with Lebesgue measure (`ℝ` with
`volume.restrict (Icc 0 1)`), take `Xn = X` the identity, `g = 0` and `gn = 1_{Bn}` with the
sets `Bn` of Counterexample 1.9.4 (p. 54, `exists_antitone_outer_measure_one`). Then
`gn(Xn(ω)) = 1_{Bn}(ω) → 0` for every `ω`, but `gn(Xn)` does not converge to `0` outer almost
surely. -/
theorem exists_antitone_indicator_not_tendstoOuterAS : ∃ B : ℕ → Set ℝ,
    (∀ ω, Tendsto (fun n => (B n).indicator (fun _ => (1 : ℝ)) ω) atTop (𝓝 0)) ∧
    ¬ TendstoOuterAS (volume.restrict (Icc (0 : ℝ) 1))
      (fun n ω => (B n).indicator (fun _ => (1 : ℝ)) ω) atTop (fun _ => 0) := by
  obtain ⟨B, hBanti, hBempty, hB⟩ := exists_antitone_outer_measure_one
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hB1 : ∀ n, volume.restrict (Icc (0 : ℝ) 1) (B n) = 1 := fun n => by
    rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.2 (hB n).1, (hB n).2]
  have core :=
      not_tendstoOuterAS_indicator_of_antitone (P := volume.restrict (Icc (0 : ℝ) 1)) B hBanti
    hBempty hB1
  refine ⟨B, core.1, fun h => ?_⟩
  have hlim := tendstoOuterAS_iff_sup.1 h (1 / 2) (by norm_num)
  simp only [core.2] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-! ### Slutsky's lemma -/

section Slutsky

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

variable {E : Type*} [PseudoMetricSpace E]

/-- **Slutsky's lemma** (Example 1.4.7, p. 31): if `Xα ⇝ L` and `Yα →P* c` (equivalently
`Yα ⇝ c`, Lemma 1.10.2 (iii)), then `(Xα, Yα) ⇝ (X, c)`, stated through Definition 1.3.3:
`E* f(Xα, Yα) → ∫ f(x, c) dL(x)` for every bounded continuous `f` on `D × E` (product metric).
This is exactly `WeakConv μ (fun i ω => (X i ω, Y i ω)) l (L.map fun x => (x, c))` for the
Borel σ-field `borel (D × E)` on `D × E`, which the proof installs as a local instance (Mathlib's
global instance on `D × E` is the product σ-field). The book assumes `X` separable; this proof
(via Lemma 1.10.2 (i)) does not need it. -/
theorem tendsto_outerExp_prod_const {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → E} {L : Measure D}
    [IsProbabilityMeasure L] {c : E} (hX : WeakConv μ X l L)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < dist (Y i ω) c}) l (𝓝 0))
    (f : D × E →ᵇ ℝ) :
    Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω, Y i ω)) l (𝓝 (∫ x, f (x, c) ∂L)) := by
  let mDE : MeasurableSpace (D × E) := borel (D × E)
  have hB : BorelSpace (D × E) := ⟨rfl⟩
  have hcont : Continuous fun x : D => (x, c) := continuous_id.prodMk continuous_const
  have hm : Measurable fun x : D => (x, c) := hcont.measurable
  have hmap : WeakConv μ (fun i ω => (X i ω, c)) l (L.map fun x => (x, c)) := by
    intro g
    rw [integral_map hm.aemeasurable g.continuous.aestronglyMeasurable]
    exact hX (g.compContinuous ⟨_, hcont⟩)
  have hdist : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < dist (X i ω, c) (X i ω, Y i ω)}) l
      (𝓝 0) := by
    intro ε hε
    refine (hY ε hε).congr fun i => ?_
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, dist_comm c]
    rw [max_eq_right dist_nonneg]
  have := (hmap.of_distTendstoOuterProb hdist) f
  rwa [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable] at this

/-- **Slutsky's lemma with a continuous map** (Example 1.4.7 combined with the continuous
mapping theorem, p. 32): if `Xα ⇝ L` and `Yα →P* c`, then `h(Xα, Yα) ⇝ h(X, c)` for every
continuous `h : D × E → F`. -/
theorem weakConv_map_prod_const {F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → E} {L : Measure D}
    [IsProbabilityMeasure L] {c : E} (hX : WeakConv μ X l L)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < dist (Y i ω) c}) l (𝓝 0))
    {h : D × E → F} (hh : Continuous h) :
    WeakConv μ (fun i ω => h (X i ω, Y i ω)) l (L.map fun x => h (x, c)) := by
  intro f
  have hc : Continuous fun x : D => h (x, c) := hh.comp (continuous_id.prodMk continuous_const)
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_outerExp_prod_const hX hY (f.compContinuous ⟨h, hh⟩)

end Slutsky

section SlutskyAlgebra

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]

/-- **Slutsky's lemma, sums** (p. 32): if `Xα ⇝ L` and `Yα →P* c` in a normed group, then
`Xα + Yα ⇝ X + c`. -/
theorem weakConv_add_const {X Y : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] {c : D}
    (hX : WeakConv μ X l L)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < dist (Y i ω) c}) l (𝓝 0)) :
    WeakConv μ (fun i ω => X i ω + Y i ω) l (L.map fun x => x + c) :=
  weakConv_map_prod_const hX hY (h := fun p : D × D => p.1 + p.2) (by fun_prop)

/-- **Slutsky's lemma, products** (p. 32): if `Xα ⇝ L` in a normed space and the scalars
`Yα →P* c`, then `Yα Xα ⇝ c X`. -/
theorem weakConv_smul_const [NormedSpace ℝ D] {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → ℝ}
    {L : Measure D} [IsProbabilityMeasure L] {c : ℝ} (hX : WeakConv μ X l L)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < dist (Y i ω) c}) l (𝓝 0)) :
    WeakConv μ (fun i ω => Y i ω • X i ω) l (L.map fun x => c • x) :=
  weakConv_map_prod_const hX hY (h := fun p : D × ℝ => p.2 • p.1) (by fun_prop)

end SlutskyAlgebra

/-! ### Theorem 1.11.3: convergence of means (nonnegative maps) -/

section Means

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {X : ∀ i, Ω i → D} {D0 : Set D}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {Z : Ω' → D}

/-- The continuous mapping theorem for a bounded real map `h` continuous at every point of `D0`
(Theorem 1.3.6, p. 19, in the form used in the proof of Theorem 1.11.3, p. 68): if `Xα ⇝ Z`
with `Z` Borel measurable and taking values in `D0`, then `E* h(Xα) → E h(Z)`. -/
theorem tendsto_outerExp_of_continuousAt {h : D → ℝ} (hb : ∃ C, ∀ x, |h x| ≤ C)
    (hc : ∀ x ∈ D0, ContinuousAt h x) (hZ : Measurable Z) (hZ0 : ∀ ω, Z ω ∈ D0)
    (hX : WeakConv μ X l (P.map Z)) :
    Tendsto (fun i => outerExp (μ i) fun ω => h (X i ω)) l (𝓝 (∫ ω, h (Z ω) ∂P)) := by
  have hae : AEMeasurable (fun ω => h (Z ω)) P :=
    aemeasurable_comp_of_continuousOn hZ hZ0 MeasurableSet.univ (by simp)
      fun x hx => (hc x hx.1).continuousWithinAt
  have hY : WeakConv μ (fun i ω => h (X i ω)) l (P.map fun ω => h (Z ω)) := by
    refine weakConv_of_forall_isClosed fun F hF => ?_
    rw [Measure.map_apply_of_aemeasurable hae hF.measurableSet]
    calc limsup (fun i => μ i {ω | h (X i ω) ∈ F}) l
        ≤ limsup (fun i => μ i {ω | X i ω ∈ closure (h ⁻¹' F)}) l :=
          limsup_le_limsup (Eventually.of_forall fun i =>
            measure_mono fun ω hω => subset_closure hω)
      _ ≤ P.map Z (closure (h ⁻¹' F)) := hX.limsup_measure_le_of_isClosed isClosed_closure
      _ = P (Z ⁻¹' closure (h ⁻¹' F)) := Measure.map_apply hZ isClosed_closure.measurableSet
      _ ≤ P ((fun ω => h (Z ω)) ⁻¹' F) := measure_mono fun ω hω => by
          have := (hc _ (hZ0 ω)).continuousWithinAt.mem_closure_image hω
          exact hF.closure_subset_iff.2 (image_preimage_subset h F) this
  obtain ⟨C, hC⟩ := hb
  set K : ℝ := |C|
  have hK : ∀ x, |h x| ≤ K := fun x => (hC x).trans (le_abs_self C)
  have hclamp : ∀ y : ℝ, |max (-K) (min y K)| ≤ K := fun y =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_right _ _)⟩
  have hid : ∀ y : ℝ, |y| ≤ K → max (-K) (min y K) = y := fun y hy => by
    rw [min_eq_left (abs_le.1 hy).2, max_eq_right (abs_le.1 hy).1]
  let c : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => max (-K) (min y K), by fun_prop⟩ (2 * K) fun y z => by
      have h1 := abs_le.1 (hclamp y)
      have h2 := abs_le.1 (hclamp z)
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcv : ∀ y, c y = max (-K) (min y K) := fun _ => rfl
  have := hY c
  rw [integral_map hae c.continuous.aestronglyMeasurable] at this
  simp only [hcv, hid _ (hK _)] at this
  exact this

/-- The truncation `min(f, M)`: `E* min(f, M)(Xα) → E min(f, M)(Z)` in `[0, ∞]` (proof of
Theorem 1.11.3, p. 68). -/
theorem tendsto_outerLIntegral_min {f : D → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hc : ∀ x ∈ D0, ContinuousAt f x) (hZ : Measurable Z) (hZ0 : ∀ ω, Z ω ∈ D0)
    (hX : WeakConv μ X l (P.map Z)) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal (min (f (X i ω)) M)) l
      (𝓝 (∫⁻ ω, ENNReal.ofReal (min (f (Z ω)) M) ∂P)) := by
  have hb : ∀ x, |min (f x) M| ≤ M := fun x =>
    abs_le.2 ⟨by linarith [le_min (hf0 x) hM], min_le_right _ _⟩
  have hlim := tendsto_outerExp_of_continuousAt (h := fun x => min (f x) M) ⟨M, hb⟩
    (fun x hx => (hc x hx).min continuousAt_const) hZ hZ0 hX
  have hae : AEMeasurable (fun ω => min (f (Z ω)) M) P :=
    aemeasurable_comp_of_continuousOn (g := fun x => min (f x) M) hZ hZ0 MeasurableSet.univ
      (by simp) fun x hx => ContinuousAt.continuousWithinAt ((hc x hx.1).min continuousAt_const)
  have hint : Integrable (fun ω => min (f (Z ω)) M) P :=
    Integrable.of_bound hae.aestronglyMeasurable M
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω => le_min (hf0 _) hM)]
  refine (ENNReal.tendsto_ofReal hlim).congr fun i => ?_
  have hbd : IsBoundedMap fun ω => min (f (X i ω)) M := ⟨M, fun ω => hb _⟩
  rw [outerExp_eq_toReal_outerLIntegral hbd fun ω => le_min (hf0 _) hM,
    ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
  refine (outerLIntegral_le_lintegral (U := fun _ => ENNReal.ofReal M) measurable_const
    fun ω => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
  simp

/-- The lower half of Theorem 1.11.3 (proof, p. 68), for `f ≥ 0`: every number below
`E f(Z)` is eventually below `E* f(Xα)`. -/
theorem eventually_lt_outerLIntegral {f : D → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hc : ∀ x ∈ D0, ContinuousAt f x) (hZ : Measurable Z) (hZ0 : ∀ ω, Z ω ∈ D0)
    (hX : WeakConv μ X l (P.map Z)) {a : ℝ≥0∞}
    (ha : a < ∫⁻ ω, ENNReal.ofReal (f (Z ω)) ∂P) :
    ∀ᶠ i in l, a < outerLIntegral (μ i) fun ω => ENNReal.ofReal (f (X i ω)) := by
  have hsup : ∫⁻ ω, ENNReal.ofReal (f (Z ω)) ∂P =
      ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (min (f (Z ω)) n) ∂P := by
    rw [← lintegral_iSup']
    · refine lintegral_congr fun ω => le_antisymm ?_ (iSup_le fun n =>
        ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨n, hn⟩ := exists_nat_ge (f (Z ω))
      exact le_iSup_of_le n (by rw [min_eq_left hn])
    · intro n
      exact (aemeasurable_comp_of_continuousOn (g := fun x => min (f x) (n : ℝ)) hZ hZ0
        MeasurableSet.univ (by simp) fun x hx =>
          ContinuousAt.continuousWithinAt ((hc x hx.1).min continuousAt_const)).ennreal_ofReal
    · exact Eventually.of_forall fun ω n m hnm =>
        ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hnm))
  rw [hsup] at ha
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 ha
  filter_upwards [(tendsto_outerLIntegral_min hf0 hc hZ hZ0 hX (Nat.cast_nonneg n)).eventually
    (lt_mem_nhds hn)] with i hi
  exact lt_of_lt_of_le hi (outerLIntegral_mono fun ω =>
    ENNReal.ofReal_le_ofReal (min_le_left _ _))

/-- **Theorem 1.11.3 (ii)** (p. 68), for nonnegative `f`: let `f : D → [0, ∞)` be continuous at
every point of `D0` and `Xα ⇝ Z` with `Z` Borel measurable and taking values in `D0`. If
`limsup E* f(Xα) ≤ E f(Z)`, then `E* f(Xα) → E f(Z)`. Expectations are `[0, ∞]`-valued
(`outerLIntegral`, `lintegral`), so the book's hypothesis `E f(Z) < ∞` is not needed. -/
theorem tendsto_outerLIntegral_of_limsup_le {f : D → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hc : ∀ x ∈ D0, ContinuousAt f x) (hZ : Measurable Z) (hZ0 : ∀ ω, Z ω ∈ D0)
    (hX : WeakConv μ X l (P.map Z))
    (hlim : limsup (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal (f (X i ω))) l ≤
      ∫⁻ ω, ENNReal.ofReal (f (Z ω)) ∂P) :
    Tendsto (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal (f (X i ω))) l
      (𝓝 (∫⁻ ω, ENNReal.ofReal (f (Z ω)) ∂P)) :=
  tendsto_order.2 ⟨fun _ ha => eventually_lt_outerLIntegral hf0 hc hZ hZ0 hX ha,
    fun _ ha => eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim ha)⟩

/-- **Theorem 1.11.3 (i)** (p. 68), for nonnegative `f`: if `f(Xα)` is asymptotically
uniformly integrable (p. 68: `lim_{M → ∞} limsup E* |f(Xα)| 1{|f(Xα)| > M} = 0`), then
`E* f(Xα) → E f(Z)`, in `[0, ∞]`. -/
theorem tendsto_outerLIntegral_of_unifIntegrable {f : D → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hc : ∀ x ∈ D0, ContinuousAt f x) (hZ : Measurable Z) (hZ0 : ∀ ω, Z ω ∈ D0)
    (hX : WeakConv μ X l (P.map Z))
    (hUI : Tendsto (fun M : ℝ => limsup (fun i => outerLIntegral (μ i) fun ω =>
      {ω' | M < |f (X i ω')|}.indicator (fun ω' => ENNReal.ofReal |f (X i ω')|) ω) l) atTop
      (𝓝 0)) :
    Tendsto (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal (f (X i ω))) l
      (𝓝 (∫⁻ ω, ENNReal.ofReal (f (Z ω)) ∂P)) := by
  refine tendsto_order.2 ⟨fun _ ha => eventually_lt_outerLIntegral hf0 hc hZ hZ0 hX ha,
    fun a ha => ?_⟩
  obtain ⟨b, hIb, hba⟩ := exists_between ha
  have hδ : 0 < a - b := tsub_pos_of_lt hba
  obtain ⟨M, hMt, hM0⟩ :=
    ((hUI.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop 0)).exists
  have hcM : ∫⁻ ω, ENNReal.ofReal (min (f (Z ω)) M) ∂P < b :=
    lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)) hIb
  filter_upwards [eventually_lt_of_limsup_lt hMt,
    (tendsto_outerLIntegral_min hf0 hc hZ hZ0 hX hM0).eventually (gt_mem_nhds hcM)]
    with i htail hmin
  calc outerLIntegral (μ i) (fun ω => ENNReal.ofReal (f (X i ω)))
      ≤ outerLIntegral (μ i) (fun ω => ENNReal.ofReal (min (f (X i ω)) M) +
          {ω' | M < |f (X i ω')|}.indicator (fun ω' => ENNReal.ofReal |f (X i ω')|) ω) := by
        refine outerLIntegral_mono fun ω => ?_
        by_cases hω : M < |f (X i ω)|
        · rw [indicator_of_mem (show ω ∈ {ω' | M < |f (X i ω')|} from hω),
            abs_of_nonneg (hf0 _)]
          exact le_add_self
        · rw [indicator_of_notMem (show ω ∉ {ω' | M < |f (X i ω')|} from hω), add_zero]
          rw [abs_of_nonneg (hf0 _), not_lt] at hω
          rw [min_eq_left hω]
    _ ≤ _ := outerLIntegral_add_le _ _
    _ < b + (a - b) := ENNReal.add_lt_add hmin htail
    _ = a := add_tsub_cancel_of_le hba.le

/-- **Theorem 1.11.3 (i)** (p. 68), the finiteness of the limit: along a nontrivial filter, if
`f(Xα)` is asymptotically uniformly integrable, then `E f(Z) < ∞` (the book: "the asymptotic
uniform integrability implies that the limit is finite"). -/
theorem lintegral_lt_top_of_unifIntegrable [l.NeBot] {f : D → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hc : ∀ x ∈ D0, ContinuousAt f x) (hZ : Measurable Z) (hZ0 : ∀ ω, Z ω ∈ D0)
    (hX : WeakConv μ X l (P.map Z))
    (hUI : Tendsto (fun M : ℝ => limsup (fun i => outerLIntegral (μ i) fun ω =>
      {ω' | M < |f (X i ω')|}.indicator (fun ω' => ENNReal.ofReal |f (X i ω')|) ω) l) atTop
      (𝓝 0)) :
    ∫⁻ ω, ENNReal.ofReal (f (Z ω)) ∂P < ∞ := by
  obtain ⟨M, hMt, hM0⟩ :=
    ((hUI.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 0)).exists
  have hlim := tendsto_outerLIntegral_of_unifIntegrable hf0 hc hZ hZ0 hX hUI
  refine lt_of_le_of_lt (b := ENNReal.ofReal M + 1) (le_of_tendsto hlim ?_)
    (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)
  filter_upwards [eventually_lt_of_limsup_lt hMt] with i htail
  calc outerLIntegral (μ i) (fun ω => ENNReal.ofReal (f (X i ω)))
      ≤ outerLIntegral (μ i) (fun ω => ENNReal.ofReal (min (f (X i ω)) M) +
          {ω' | M < |f (X i ω')|}.indicator (fun ω' => ENNReal.ofReal |f (X i ω')|) ω) := by
        refine outerLIntegral_mono fun ω => ?_
        by_cases hω : M < |f (X i ω)|
        · rw [indicator_of_mem (show ω ∈ {ω' | M < |f (X i ω')|} from hω),
            abs_of_nonneg (hf0 _)]
          exact le_add_self
        · rw [indicator_of_notMem (show ω ∉ {ω' | M < |f (X i ω')|} from hω), add_zero]
          rw [abs_of_nonneg (hf0 _), not_lt] at hω
          rw [min_eq_left hω]
    _ ≤ _ := outerLIntegral_add_le _ _
    _ ≤ ENNReal.ofReal M + 1 := by
        refine add_le_add ?_ htail.le
        refine (outerLIntegral_le_lintegral (U := fun _ => ENNReal.ofReal M) measurable_const
          fun ω => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
        simp

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Example 1.11.6** (p. 68), first assertion: if `|Yα| ≤ Gα` and `Gα` is asymptotically
uniformly integrable, then so is `Yα`. -/
theorem unifIntegrable_of_abs_le {Y G : ∀ i, Ω i → ℝ} (hYG : ∀ i ω, |Y i ω| ≤ G i ω)
    (hG : Tendsto (fun M : ℝ => limsup (fun i => outerLIntegral (μ i) fun ω =>
      {ω' | M < |G i ω'|}.indicator (fun ω' => ENNReal.ofReal |G i ω'|) ω) l) atTop (𝓝 0)) :
    Tendsto (fun M : ℝ => limsup (fun i => outerLIntegral (μ i) fun ω =>
      {ω' | M < |Y i ω'|}.indicator (fun ω' => ENNReal.ofReal |Y i ω'|) ω) l) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG (fun _ => zero_le)
    fun M => limsup_le_limsup (Eventually.of_forall fun i => outerLIntegral_mono fun ω => ?_)
  have hG' : |Y i ω| ≤ |G i ω| := (hYG i ω).trans (le_abs_self _)
  by_cases hω : M < |Y i ω|
  · rw [indicator_of_mem (show ω ∈ {ω' | M < |Y i ω'|} from hω),
      indicator_of_mem (show ω ∈ {ω' | M < |G i ω'|} from lt_of_lt_of_le hω hG')]
    exact ENNReal.ofReal_le_ofReal hG'
  · rw [indicator_of_notMem (show ω ∉ {ω' | M < |Y i ω'|} from hω)]
    exact zero_le

end Means

end EmpiricalProcess
