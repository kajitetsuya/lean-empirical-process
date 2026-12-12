/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodTightness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Polish

/-!
# The complete Skorokhod metric `d₀`

van der Vaart and Wellner (2023), §1.14.1 (p. 83) and Problems 1.14.8 and 1.14.9 (pp. 108–109):
the log-slope of a time change, the metric `d₀`, its equivalence with the Skorokhod metric `d`,
its completeness, and the Polish property of `D[a, b]`.

For a time change `φ` of `[a, b]` (an increasing bijection) the log-slope is
`‖φ‖° = sup_{s < t} |log ((φ(t) − φ(s)) / (t − s))|`, and
`d₀(z, w) = inf_φ max (‖φ‖°, sup_t d(z(φ(t)), w(t)))`.

## Main declarations

* `timeChangeLogSlope`: the log-slope `‖φ‖°`, with values in `[0, ∞]`;
  `timeChangeLogSlope_le_ofReal_iff`: `‖φ‖° ≤ r` if and only if
  `e^{−r} (t − s) ≤ φ(t) − φ(s) ≤ e^r (t − s)`; `timeChangeLogSlope_symm`,
  `timeChangeLogSlope_trans`: invariance under inversion and subadditivity under composition;
  `abs_sub_le_of_timeChangeLogSlope_le`: `|φ(t) − t| ≤ (e^{‖φ‖°} − 1)(b − a)` (the inequality
  in the hint to Problem 1.14.8).
* `piecewiseLinear_sub_mem_Icc`, `timeChangeLogSlope_piecewiseLinearTimeChange_le`: the
  log-slope of a piecewise-linear time change is controlled by its block slopes.
* `skorokhodLogEDist`: the distance `d₀` of **Problem 1.14.8**; `skorokhodLogEDist_comm`,
  `skorokhodLogEDist_triangle`: the metric axioms.
* `skorokhodEDist_le_of_skorokhodLogEDist_lt`, `exists_pos_forall_skorokhodLogEDist_lt`: `d` is
  uniformly controlled by `d₀`.
* `skorokhodLogEDist_le_of_skorokhodEDist_lt`: **Problem 1.14.9**, sharper for the max form of
  `d₀`,
  `d₀(z, w) ≤ max (4 η / γ, 2 θ + η)` when `d(z, w) < η`, `4 η ≤ γ` and `w'(z, γ) < θ`;
  `exists_pos_forall_skorokhodEDist_lt_skorokhodLogEDist_lt`: the resulting continuity of `d₀`
  with respect to `d`, uniform over sets with uniformly small modulus.
* `IsCadlag.comp_orderIso`: a cadlag function composed with a time change is cadlag;
  `exists_orderIso_of_tendsto`: pointwise limits of time changes with bounded log-slope are time
  changes.
* `exists_isCadlag_tendsto_skorokhodLogEDist`: the completeness argument of Problem 1.14.8.
* `SkorokhodLogSpace a b E`: `D([a, b], E)` with the metric `d₀`;
  `SkorokhodLogSpace.homeomorph`: the identity is a homeomorphism onto `SkorokhodSpace (Icc a b) E`
  with the Skorokhod metric (`d₀` generates the Skorokhod topology);
  `SkorokhodLogSpace.instCompleteSpace`: `d₀` is complete for complete `E`.
* `isCompletelyMetrizableSpace_skorokhodSpace_Icc`, `polishSpace_skorokhodSpace_Icc`:
  **Problem 1.14.8**, the Skorokhod topology of `D[a, b]` is completely metrizable, and Polish
  for complete separable `E` (with Problem 1.14.6).

## Conventions and deviations

* The time set is `[a, b] ⊆ ℝ` (the book: `[0, 1]`) and the values lie in any (pseudo)metric
  space, complete where completeness of `d₀` is concerned (the book: `ℝ`).
* As for `d` in `EmpiricalProcess.Weak.SkorokhodMetric`, `d₀` takes the maximum of the two terms
  instead of their sum; `d_max ≤ d_sum ≤ 2 d_max`, so the two have the same topology, Cauchy
  sequences and totally bounded sets. The fit term compares `z ∘ φ` with `w` (the book:
  `x − y ∘ λ`), which is the same after replacing `φ` by its inverse.
* The book restricts the infimum to Lipschitz time changes; here it runs over all time changes,
  with `‖φ‖° = ∞` when `φ` or `φ⁻¹` is not Lipschitz, which gives the same infimum.
* Problem 1.14.9 states `d₀(x, y) ≤ 5 δ + 2 w'(x, δ)` for `d(x, y) < δ² ≤ 1/16`; with `γ = δ`,
  `η = δ²` and `θ > w'(x, δ)` the bound here gives `max (4 δ, 2 θ + δ²) ≤ 5 δ + 2 θ` for the
  max form of `d₀` (for the book's sum form this holds up to a factor `2`).
* In the completeness proof the time changes are composed on the outside,
  `ρₙ = μₙ₋₁ ∘ ⋯ ∘ μ₀`, where the book's hint composes on the inside; the limit `ρ∞` exists by
  pointwise convergence and the log-slope bounds.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric
open scoped ENNReal

/-! ### Time changes of `[a, b]` and their log-slope -/

section LogSlope

variable {a b : ℝ}

/-- **The log-slope of a time change** (Problem 1.14.8, p. 108):
`‖φ‖° = sup_{s < t} |log ((φ(t) − φ(s)) / (t − s))|`, with values in `[0, ∞]`. -/
noncomputable def timeChangeLogSlope (φ : Icc a b ≃o Icc a b) : ℝ≥0∞ :=
  ⨆ (s : Icc a b) (t : Icc a b) (_ : s < t),
    ENNReal.ofReal |Real.log (((φ t : ℝ) - φ s) / ((t : ℝ) - s))|

private theorem abs_log_le_iff {x r : ℝ} (hx : 0 < x) :
    |Real.log x| ≤ r ↔ Real.exp (-r) ≤ x ∧ x ≤ Real.exp r := by
  rw [abs_le, Real.le_log_iff_exp_le hx, Real.log_le_iff_le_exp hx]

/-- **The log-slope through bounds on increments**: `‖φ‖° ≤ r` if and only if
`e^{−r} (t − s) ≤ φ(t) − φ(s) ≤ e^r (t − s)` for all `s ≤ t`. -/
theorem timeChangeLogSlope_le_ofReal_iff (φ : Icc a b ≃o Icc a b) {r : ℝ} (hr : 0 ≤ r) :
    timeChangeLogSlope φ ≤ ENNReal.ofReal r ↔ ∀ s t : Icc a b, s ≤ t →
      Real.exp (-r) * ((t : ℝ) - s) ≤ (φ t : ℝ) - φ s ∧
        (φ t : ℝ) - φ s ≤ Real.exp r * ((t : ℝ) - s) := by
  simp only [timeChangeLogSlope, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hr]
  refine forall₂_congr fun s t => ⟨fun h hst => ?_, fun h hst => ?_⟩
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    have hd : (0 : ℝ) < (t : ℝ) - s := sub_pos.2 hlt
    have hφ : (0 : ℝ) < (φ t : ℝ) - φ s := sub_pos.2 (φ.strictMono hlt)
    obtain ⟨h1, h2⟩ := (abs_log_le_iff (div_pos hφ hd)).1 (h hlt)
    exact ⟨(le_div_iff₀ hd).1 h1, (div_le_iff₀ hd).1 h2⟩
  · have hd : (0 : ℝ) < (t : ℝ) - s := sub_pos.2 hst
    have hφ : (0 : ℝ) < (φ t : ℝ) - φ s := sub_pos.2 (φ.strictMono hst)
    obtain ⟨h1, h2⟩ := h hst.le
    exact (abs_log_le_iff (div_pos hφ hd)).2 ⟨(le_div_iff₀ hd).2 h1, (div_le_iff₀ hd).2 h2⟩

/-- An inequality in `[0, ∞]` checked against all finite real bounds. -/
private theorem ennreal_le_of_forall_ofReal {x y : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 ≤ r → y ≤ ENNReal.ofReal r → x ≤ ENNReal.ofReal r) : x ≤ y := by
  refine le_of_forall_ge fun c hc => ?_
  rcases eq_or_ne c ⊤ with rfl | hne
  · exact le_top
  · rw [← ENNReal.ofReal_toReal hne] at hc ⊢
    exact h _ ENNReal.toReal_nonneg hc

theorem timeChangeLogSlope_refl : timeChangeLogSlope (OrderIso.refl (Icc a b)) = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero, timeChangeLogSlope_le_ofReal_iff _ le_rfl]
  intro s t _
  simp

/-- The log-slope of the inverse time change is the same. -/
theorem timeChangeLogSlope_symm (φ : Icc a b ≃o Icc a b) :
    timeChangeLogSlope φ.symm = timeChangeLogSlope φ := by
  have key : ∀ ψ : Icc a b ≃o Icc a b, timeChangeLogSlope ψ.symm ≤ timeChangeLogSlope ψ := by
    intro ψ
    refine ennreal_le_of_forall_ofReal fun r hr h => ?_
    rw [timeChangeLogSlope_le_ofReal_iff _ hr] at h ⊢
    intro s t hst
    have hst' : ψ.symm s ≤ ψ.symm t := ψ.symm.monotone hst
    obtain ⟨h1, h2⟩ := h _ _ hst'
    rw [ψ.apply_symm_apply, ψ.apply_symm_apply] at h1 h2
    have he : Real.exp (-r) * Real.exp r = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos := Real.exp_pos (-r)
    have hpos' := Real.exp_pos r
    constructor
    · have := mul_le_mul_of_nonneg_left h2 hpos.le
      rwa [← mul_assoc, he, one_mul] at this
    · have := mul_le_mul_of_nonneg_left h1 hpos'.le
      rwa [← mul_assoc, mul_comm (Real.exp r), he, one_mul] at this
  exact le_antisymm (key φ) (by simpa using key φ.symm)

/-- **Log-slopes add under composition.** -/
theorem timeChangeLogSlope_trans (φ ψ : Icc a b ≃o Icc a b) :
    timeChangeLogSlope (ψ.trans φ) ≤ timeChangeLogSlope φ + timeChangeLogSlope ψ := by
  rcases eq_or_ne (timeChangeLogSlope φ) ⊤ with h | hφ
  · simp [h]
  rcases eq_or_ne (timeChangeLogSlope ψ) ⊤ with h | hψ
  · simp [h]
  set p := (timeChangeLogSlope φ).toReal
  set q := (timeChangeLogSlope ψ).toReal
  have hp : timeChangeLogSlope φ ≤ ENNReal.ofReal p := (ENNReal.ofReal_toReal hφ).ge
  have hq : timeChangeLogSlope ψ ≤ ENNReal.ofReal q := (ENNReal.ofReal_toReal hψ).ge
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hφ, ← ENNReal.ofReal_toReal hψ,
    ← ENNReal.ofReal_add hp0 hq0, timeChangeLogSlope_le_ofReal_iff _ (add_nonneg hp0 hq0)]
  rw [timeChangeLogSlope_le_ofReal_iff _ hp0] at hp
  rw [timeChangeLogSlope_le_ofReal_iff _ hq0] at hq
  intro s t hst
  obtain ⟨h1, h2⟩ := hq s t hst
  obtain ⟨h3, h4⟩ := hp _ _ (ψ.monotone hst)
  simp only [OrderIso.trans_apply]
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 hst
  rw [neg_add, Real.exp_add, Real.exp_add]
  constructor
  · calc Real.exp (-p) * Real.exp (-q) * ((t : ℝ) - s)
          = Real.exp (-p) * (Real.exp (-q) * ((t : ℝ) - s)) := by ring
      _ ≤ Real.exp (-p) * ((ψ t : ℝ) - ψ s) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ _ := h3
  · calc ((φ (ψ t) : ℝ) - φ (ψ s)) ≤ Real.exp p * ((ψ t : ℝ) - ψ s) := h4
      _ ≤ Real.exp p * (Real.exp q * ((t : ℝ) - s)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by ring

/-- A time change fixes the left endpoint. -/
theorem coe_orderIso_Icc_of_eq_left (φ : Icc a b ≃o Icc a b) {x : Icc a b} (hx : (x : ℝ) = a) :
    (φ x : ℝ) = a := by
  have h1 : x ≤ φ.symm x := Subtype.coe_le_coe.1 (by rw [hx]; exact (φ.symm x).2.1)
  have h2 : φ x ≤ φ (φ.symm x) := φ.monotone h1
  rw [φ.apply_symm_apply] at h2
  have h3 : (φ x : ℝ) ≤ x := Subtype.coe_le_coe.2 h2
  linarith [(φ x).2.1]

/-- A time change fixes the right endpoint. -/
theorem coe_orderIso_Icc_of_eq_right (φ : Icc a b ≃o Icc a b) {x : Icc a b}
    (hx : (x : ℝ) = b) : (φ x : ℝ) = b := by
  have h1 : φ.symm x ≤ x := Subtype.coe_le_coe.1 (by rw [hx]; exact (φ.symm x).2.2)
  have h2 : φ (φ.symm x) ≤ φ x := φ.monotone h1
  rw [φ.apply_symm_apply] at h2
  have h3 : (x : ℝ) ≤ φ x := Subtype.coe_le_coe.2 h2
  linarith [(φ x).2.2]

/-- **A time change of small log-slope moves points little**: if `‖φ‖° ≤ r`, then
`|φ(t) − t| ≤ (e^r − 1)(b − a)`. -/
theorem abs_sub_le_of_timeChangeLogSlope_le {φ : Icc a b ≃o Icc a b} {r : ℝ} (hr : 0 ≤ r)
    (h : timeChangeLogSlope φ ≤ ENNReal.ofReal r) (t : Icc a b) :
    |(φ t : ℝ) - t| ≤ (Real.exp r - 1) * (b - a) := by
  set A : Icc a b := ⟨a, le_rfl, t.2.1.trans t.2.2⟩
  have hA : (φ A : ℝ) = a := coe_orderIso_Icc_of_eq_left φ rfl
  obtain ⟨h1, h2⟩ := (timeChangeLogSlope_le_ofReal_iff φ hr).1 h A t
    (Subtype.coe_le_coe.1 t.2.1)
  rw [hA] at h1 h2
  have hta : (0 : ℝ) ≤ (t : ℝ) - a := sub_nonneg.2 t.2.1
  have hbt : (0 : ℝ) ≤ b - t := sub_nonneg.2 t.2.2
  have e1 := Real.add_one_le_exp r
  have e2 := Real.add_one_le_exp (-r)
  have k1 : (Real.exp r - 1) * ((t : ℝ) - a) ≤ (Real.exp r - 1) * (b - a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k2 : (1 - Real.exp (-r)) * ((t : ℝ) - a) ≤ (Real.exp r - 1) * ((t : ℝ) - a) :=
    mul_le_mul_of_nonneg_right (by linarith) hta
  simp only [A] at h1 h2
  rw [abs_le]
  constructor <;> nlinarith

/-- With `r ≤ 1` the displacement bound reads `|φ(t) − t| ≤ 2 r (b − a)`. -/
theorem abs_sub_le_two_mul_of_timeChangeLogSlope_le {φ : Icc a b ≃o Icc a b} {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : timeChangeLogSlope φ ≤ ENNReal.ofReal r) (t : Icc a b) :
    |(φ t : ℝ) - t| ≤ 2 * r * (b - a) := by
  refine (abs_sub_le_of_timeChangeLogSlope_le hr h t).trans ?_
  have hba : 0 ≤ b - a := by linarith [t.2.1, t.2.2]
  have := Real.abs_exp_sub_one_le (x := r) (by rw [abs_of_nonneg hr]; exact hr1)
  rw [abs_of_nonneg hr] at this
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans this) hba

/-- The size `sup_t |φ(t) − t|` of a time change is controlled by its log-slope. -/
theorem timeChangeEDist_le_of_timeChangeLogSlope_le {φ : Icc a b ≃o Icc a b} {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : timeChangeLogSlope φ ≤ ENNReal.ofReal r) :
    timeChangeEDist φ ≤ ENNReal.ofReal (2 * r * (b - a)) :=
  timeChangeEDist_le_ofReal fun t => abs_sub_le_two_mul_of_timeChangeLogSlope_le hr hr1 h t

end LogSlope

/-! ### Log-slopes of piecewise-linear time changes -/

section PiecewiseLinear

variable {s t : ℕ → ℝ} {k : ℕ}

private theorem node_le_node {u : ℕ → ℝ} (hu : ∀ i < k, u i < u (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ k) : u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hu j (by omega)).le

/-- A function monotone on each block `[s i, s (i + 1)]` is monotone on `[s 0, s k]`. -/
private theorem monotoneOn_Icc_of_blocks (hs : ∀ i < k, s i < s (i + 1)) {F : ℝ → ℝ}
    (hF : ∀ i < k, MonotoneOn F (Icc (s i) (s (i + 1)))) :
    MonotoneOn F (Icc (s 0) (s k)) := by
  have key : ∀ j ≤ k, MonotoneOn F (Icc (s 0) (s j)) := by
    intro j hj
    induction j with
    | zero =>
      intro u hu v hv _
      have : u = v := by linarith [hu.1, hu.2, hv.1, hv.2]
      rw [this]
    | succ j ih =>
      have h0j : s 0 ≤ s j := node_le_node hs (Nat.zero_le _) (by omega)
      have hjj : s j ≤ s (j + 1) := (hs j (by omega)).le
      rw [← Icc_union_Icc_eq_Icc h0j hjj]
      exact MonotoneOn.union_right (ih (by omega)) (hF j (by omega)) (isGreatest_Icc h0j)
        (isLeast_Icc hjj)
  exact key k le_rfl

/-- **Increments of a piecewise-linear map are bounded by its block slopes**: if every block
slope `(t (i + 1) − t i) / (s (i + 1) − s i)` lies in `[m, M]`, then
`m (y − x) ≤ λ(y) − λ(x) ≤ M (y − x)` for `x ≤ y` in `[s 0, s k]`. -/
theorem piecewiseLinear_sub_mem_Icc (hs : ∀ i < k, s i < s (i + 1)) {m M : ℝ}
    (hm : ∀ i < k, m * (s (i + 1) - s i) ≤ t (i + 1) - t i)
    (hM : ∀ i < k, t (i + 1) - t i ≤ M * (s (i + 1) - s i)) {x y : ℝ}
    (hx : x ∈ Icc (s 0) (s k)) (hy : y ∈ Icc (s 0) (s k)) (hxy : x ≤ y) :
    m * (y - x) ≤ piecewiseLinear s t k y - piecewiseLinear s t k x ∧
      piecewiseLinear s t k y - piecewiseLinear s t k x ≤ M * (y - x) := by
  have h1 : MonotoneOn (fun z => piecewiseLinear s t k z - m * z) (Icc (s 0) (s k)) := by
    refine monotoneOn_Icc_of_blocks hs fun i hi u hu v hv huv => ?_
    rw [piecewiseLinear_of_mem_Icc hs hi hu, piecewiseLinear_of_mem_Icc hs hi hv]
    have hD := sub_pos.2 (hs i hi)
    have hsl : m ≤ (t (i + 1) - t i) / (s (i + 1) - s i) := (le_div_iff₀ hD).2 (hm i hi)
    nlinarith
  have h2 : MonotoneOn (fun z => M * z - piecewiseLinear s t k z) (Icc (s 0) (s k)) := by
    refine monotoneOn_Icc_of_blocks hs fun i hi u hu v hv huv => ?_
    rw [piecewiseLinear_of_mem_Icc hs hi hu, piecewiseLinear_of_mem_Icc hs hi hv]
    have hD := sub_pos.2 (hs i hi)
    have hsl : (t (i + 1) - t i) / (s (i + 1) - s i) ≤ M := (div_le_iff₀ hD).2 (hM i hi)
    nlinarith
  have h3 := h1 hx hy hxy
  have h4 := h2 hx hy hxy
  simp only at h3 h4
  constructor <;> linarith

variable {a b : ℝ} {hs : ∀ i < k, s i < s (i + 1)} {ht : ∀ i < k, t i < t (i + 1)}
  {hs0 : s 0 = a} {hsk : s k = b} {ht0 : t 0 = a} {htk : t k = b}

/-- **The log-slope of a piecewise-linear time change** is at most `r` if every block slope lies
in `[e^{−r}, e^r]`. -/
theorem timeChangeLogSlope_piecewiseLinearTimeChange_le {r : ℝ} (hr : 0 ≤ r)
    (hlo : ∀ i < k, Real.exp (-r) * (s (i + 1) - s i) ≤ t (i + 1) - t i)
    (hhi : ∀ i < k, t (i + 1) - t i ≤ Real.exp r * (s (i + 1) - s i)) :
    timeChangeLogSlope (piecewiseLinearTimeChange s t k hs ht hs0 hsk ht0 htk) ≤
      ENNReal.ofReal r := by
  rw [timeChangeLogSlope_le_ofReal_iff _ hr]
  intro x y hxy
  simp only [coe_piecewiseLinearTimeChange_apply]
  have hx : (x : ℝ) ∈ Icc (s 0) (s k) := by rw [hs0, hsk]; exact x.2
  have hy : (y : ℝ) ∈ Icc (s 0) (s k) := by rw [hs0, hsk]; exact y.2
  exact piecewiseLinear_sub_mem_Icc hs hlo hhi hx hy hxy

end PiecewiseLinear

/-! ### The distance `d₀` -/

section LogEDist

variable {a b : ℝ} {E : Type*} [PseudoEMetricSpace E]

/-- **The Skorokhod distance `d₀`** of Problem 1.14.8 (p. 108): the infimum over time changes `φ`
of `[a, b]` of `max (‖φ‖°, sup_t d(z(φ(t)), w(t)))`, where `‖φ‖°` is the log-slope
(`timeChangeLogSlope`). The book takes the sum of the two terms; the maximum gives a uniformly
equivalent distance (`d_max ≤ d_sum ≤ 2 d_max`). -/
noncomputable def skorokhodLogEDist (z w : Icc a b → E) : ℝ≥0∞ :=
  ⨅ φ : Icc a b ≃o Icc a b, max (timeChangeLogSlope φ) (⨆ t, edist (z (φ t)) (w t))

theorem skorokhodLogEDist_le (z w : Icc a b → E) (φ : Icc a b ≃o Icc a b) :
    skorokhodLogEDist z w ≤ max (timeChangeLogSlope φ) (⨆ t, edist (z (φ t)) (w t)) :=
  iInf_le _ φ

/-- `d₀` is at most the uniform distance. -/
theorem skorokhodLogEDist_le_iSup_edist (z w : Icc a b → E) :
    skorokhodLogEDist z w ≤ ⨆ t, edist (z t) (w t) :=
  (skorokhodLogEDist_le z w (OrderIso.refl _)).trans (by simp [timeChangeLogSlope_refl])

theorem skorokhodLogEDist_self (z : Icc a b → E) : skorokhodLogEDist z z = 0 :=
  le_antisymm ((skorokhodLogEDist_le_iSup_edist z z).trans (by simp)) bot_le

/-- Symmetry of `d₀`. -/
theorem skorokhodLogEDist_comm (z w : Icc a b → E) :
    skorokhodLogEDist z w = skorokhodLogEDist w z := by
  have key : ∀ z w : Icc a b → E, skorokhodLogEDist w z ≤ skorokhodLogEDist z w := by
    intro z w
    refine le_iInf fun φ => (skorokhodLogEDist_le w z φ.symm).trans (le_of_eq ?_)
    rw [timeChangeLogSlope_symm]
    congr 1
    rw [← φ.toEquiv.iSup_comp]
    simp [edist_comm]
  exact le_antisymm (key w z) (key z w)

/-- Triangle inequality for `d₀`. -/
theorem skorokhodLogEDist_triangle (z w u : Icc a b → E) :
    skorokhodLogEDist z u ≤ skorokhodLogEDist z w + skorokhodLogEDist w u := by
  refine ENNReal.le_iInf_add_iInf fun φ ψ => ?_
  refine (skorokhodLogEDist_le z u (ψ.trans φ)).trans (max_le ?_ ?_)
  · exact (timeChangeLogSlope_trans φ ψ).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · refine iSup_le fun t => ?_
    calc edist (z (φ (ψ t))) (u t) ≤ edist (z (φ (ψ t))) (w (ψ t)) + edist (w (ψ t)) (u t) :=
          edist_triangle _ _ _
      _ ≤ max (timeChangeLogSlope φ) (⨆ s, edist (z (φ s)) (w s)) +
          max (timeChangeLogSlope ψ) (⨆ s, edist (w (ψ s)) (u s)) :=
        add_le_add ((le_iSup (fun s => edist (z (φ s)) (w s)) (ψ t)).trans (le_max_right _ _))
          ((le_iSup (fun s => edist (w (ψ s)) (u s)) t).trans (le_max_right _ _))

/-- A `d₀`-distance below `ε` is witnessed by a time change. -/
theorem exists_of_skorokhodLogEDist_lt {z w : Icc a b → E} {ε : ℝ≥0∞}
    (h : skorokhodLogEDist z w < ε) :
    ∃ φ : Icc a b ≃o Icc a b, timeChangeLogSlope φ < ε ∧ ∀ t, edist (z (φ t)) (w t) < ε := by
  obtain ⟨φ, hφ⟩ := iInf_lt_iff.1 h
  rw [max_lt_iff] at hφ
  exact ⟨φ, hφ.1, fun t => (le_iSup (fun s => edist (z (φ s)) (w s)) t).trans_lt hφ.2⟩

/-- **`d` is controlled by `d₀`** (Problem 1.14.8, p. 108): if `d₀(z, w) < r ≤ 1`, then
`d(z, w) ≤ max (2 r (b − a), r)`. -/
theorem skorokhodEDist_le_of_skorokhodLogEDist_lt {z w : Icc a b → E} {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (h : skorokhodLogEDist z w < ENNReal.ofReal r) :
    skorokhodEDist z w ≤ ENNReal.ofReal (max (2 * r * (b - a)) r) := by
  obtain ⟨φ, hφ1, hφ2⟩ := exists_of_skorokhodLogEDist_lt h
  refine (skorokhodEDist_le z w φ).trans (max_le ?_ (iSup_le fun t => ?_))
  · exact (timeChangeEDist_le_of_timeChangeLogSlope_le hr hr1 hφ1.le).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact (hφ2 t).le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- **Uniform comparison of `d` with `d₀`**: for every `ε > 0` there is `r > 0` such that
`d₀(z, w) < r` implies `d(z, w) < ε`. -/
theorem exists_pos_forall_skorokhodLogEDist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z w : Icc a b → E, skorokhodLogEDist z w < ENNReal.ofReal r →
      skorokhodEDist z w < ENNReal.ofReal ε := by
  set c := |b - a| + 1
  have hc : 0 < c := by positivity
  refine ⟨min (1 / 2) (ε / (2 * c)), lt_min (by norm_num) (by positivity), fun z w h => ?_⟩
  set r := min (1 / 2) (ε / (2 * c))
  have hr0 : 0 ≤ r := le_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hrc : r ≤ ε / (2 * c) := min_le_right _ _
  have h2 : 2 * r * c ≤ ε := by
    rw [le_div_iff₀ (by positivity)] at hrc
    linarith
  refine (skorokhodEDist_le_of_skorokhodLogEDist_lt hr0 hr1 h).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (max_lt ?_ ?_))
  · have h1 : 2 * r * (b - a) ≤ 2 * r * |b - a| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have h3 : 2 * r * |b - a| + 2 * r = 2 * r * c := by ring
    have h4 : r ≤ ε / 2 := hrc.trans (div_le_div_of_nonneg_left hε.le (by norm_num)
      (by nlinarith [abs_nonneg (b - a)]))
    by_contra hcon
    push Not at hcon
    nlinarith
  · have : ε / (2 * c) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg (b - a)]
    linarith

/-- On a degenerate interval (at most one point) `d₀ ≤ d`. -/
theorem skorokhodLogEDist_le_skorokhodEDist_of_not_lt (hab : ¬ a < b) (z w : Icc a b → E) :
    skorokhodLogEDist z w ≤ skorokhodEDist z w := by
  have hsub : ∀ s t : Icc a b, s = t := fun s t => by
    apply Subtype.ext
    push Not at hab
    linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  refine le_iInf fun φ => (skorokhodLogEDist_le z w φ).trans (max_le_max ?_ le_rfl)
  refine iSup₂_le fun s t => iSup_le fun hst => ?_
  exact absurd (hsub s t) hst.ne

end LogEDist

/-! ### `d₀` is controlled by `d` and the modulus `w'` -/

section Modulus

variable {a b : ℝ} {E : Type*} [PseudoMetricSpace E]

/-- A partition witnessing `w'(z, δ) < η`, listed in increasing order. -/
private theorem exists_nodes_of_skorokhodModulus_lt' (hab : a < b) {z : Icc a b → E}
    {δ η : ℝ} (hη : skorokhodModulus z δ < ENNReal.ofReal η) :
    ∃ (k : ℕ) (u : ℕ → ℝ), u 0 = a ∧ u k = b ∧ (∀ i < k, u i < u (i + 1)) ∧
      (∀ i < k, u i + δ < u (i + 1)) ∧
      ∀ i < k, ∀ x y : Icc a b, (y : ℝ) = u i → u i ≤ x → (x : ℝ) < u (i + 1) →
        dist (z x) (z y) < η := by
  classical
  obtain ⟨P, hP⟩ := iInf_lt_iff.1 hη
  obtain ⟨⟨hP1, hP2, hP3⟩, hP⟩ := iInf_lt_iff.1 hP
  have hosc : ∀ p ∈ P, ∀ t : Icc a b, p ≤ t → (∀ q ∈ P, p < q → t < q) →
      dist (z t) (z p) < η := by
    intro p hp t h1 h2
    rw [← edist_lt_ofReal]
    have h := le_iSup₂ (f := fun (t : Icc a b) (_ : p ≤ t ∧ ∀ q ∈ P, p < q → t < q) =>
      edist (z t) (z p)) t ⟨h1, h2⟩
    have h' := le_iSup₂ (f := fun p' (_ : p' ∈ P) =>
      ⨆ t, ⨆ (_ : p' ≤ t ∧ ∀ q ∈ P, p' < q → t < q), edist (z t) (z p')) p hp
    exact (h.trans h').trans_lt hP
  set A : Icc a b := ⟨a, left_mem_Icc.2 hab.le⟩
  set B : Icc a b := ⟨b, right_mem_Icc.2 hab.le⟩
  have hA : A ∈ P := by
    obtain ⟨p, hp, hpA⟩ := hP1 A
    rwa [le_antisymm hpA (Subtype.coe_le_coe.1 p.2.1)] at hp
  have hB : B ∈ P := by
    obtain ⟨p, hp, hpB⟩ := hP2 B
    have hpB' : p = B := Subtype.ext (le_antisymm p.2.2 (Subtype.coe_le_coe.2 hpB))
    rwa [hpB'] at hp
  set K := P.card with hK
  set e := P.orderEmbOfFin hK.symm
  have hK2 : 1 < K := Finset.one_lt_card.2 ⟨A, hA, B, hB, fun h => by
    have := congrArg Subtype.val h
    simp [A, B] at this
    exact hab.ne this⟩
  have hrange : ∀ q ∈ P, ∃ m : Fin K, e m = q := fun q hq => by
    have : q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hq
    exact this
  set u : ℕ → ℝ := fun i => if h : i < K then (e ⟨i, h⟩ : ℝ) else b with hu
  have hu_of : ∀ i (h : i < K), u i = e ⟨i, h⟩ := fun i h => by simp [hu, h]
  refine ⟨K - 1, u, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu_of 0 (by omega)]
    obtain ⟨m, hm⟩ := hrange A hA
    have : e ⟨0, by omega⟩ ≤ e m := e.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
    rw [hm] at this
    exact le_antisymm this (e ⟨0, by omega⟩).2.1
  · rw [hu_of (K - 1) (by omega)]
    obtain ⟨m, hm⟩ := hrange B hB
    have : e m ≤ e ⟨K - 1, by omega⟩ := e.monotone (Fin.mk_le_mk.2 (by omega))
    rw [hm] at this
    exact le_antisymm (e ⟨K - 1, by omega⟩).2.2 this
  · intro i hi
    rw [hu_of i (by omega), hu_of (i + 1) (by omega)]
    exact Subtype.coe_lt_coe.2 (e.strictMono (show (⟨i, by omega⟩ : Fin K) < ⟨i + 1, by omega⟩
      from Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
  · intro i hi
    rw [hu_of i (by omega), hu_of (i + 1) (by omega)]
    have hlt := e.strictMono (show (⟨i, by omega⟩ : Fin K) < ⟨i + 1, by omega⟩
      from Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    have := hP3 _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _) hlt
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.2 (Subtype.coe_lt_coe.2 hlt))] at this
    linarith
  · intro i hi x y hy hx1 hx2
    rw [hu_of i (by omega)] at hy hx1
    rw [hu_of (i + 1) (by omega)] at hx2
    have hy' : y = e ⟨i, by omega⟩ := Subtype.ext hy
    subst hy'
    refine hosc _ (Finset.orderEmbOfFin_mem _ _ _) x hx1 fun q hq hpq => ?_
    obtain ⟨m, rfl⟩ := hrange q hq
    have him : i < (m : ℕ) := Fin.mk_lt_mk.1 (e.lt_iff_lt.1 hpq)
    exact lt_of_lt_of_le (Subtype.coe_lt_coe.1 (show (x : ℝ) < (e ⟨i + 1, by omega⟩ : ℝ)
      from hx2)) (e.monotone (Fin.mk_le_mk.2 (by omega)))

/-- **Problem 1.14.9** (p. 109), sharper for the max form of `d₀`: if `w'(z, γ) < θ`,
`d(z, w) < η` and `4 η ≤ γ`, then `d₀(z, w) ≤ max (4 η / γ, 2 θ + η)`. The book states
`d₀(x, y) ≤ 5 δ + 2 w'(x, δ)` for `d(x, y) < δ² ≤ 1/16` (for its sum form of `d₀`); with
`γ = δ`, `η = δ²` and any `θ > w'(x, δ)` the bound here is
`max (4 δ, 2 θ + δ²) ≤ 5 δ + 2 θ` for the max form, which yields the sum-form bound only up to a
factor `2`. As in the book's hint, the
time change is piecewise linear and maps the preimages of the partition points of `z` under a
near-optimal time change for `d` back to the partition points. -/
theorem skorokhodLogEDist_le_of_skorokhodEDist_lt (hab : a < b) {z w : Icc a b → E}
    {γ η θ : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η) (hηγ : 4 * η ≤ γ)
    (hz : skorokhodModulus z γ < ENNReal.ofReal θ) (hd : skorokhodEDist z w < ENNReal.ofReal η) :
    skorokhodLogEDist z w ≤ ENNReal.ofReal (max (4 * η / γ) (2 * θ + η)) := by
  obtain ⟨k, u, hu0, huk, hu, huγ, hosc⟩ := exists_nodes_of_skorokhodModulus_lt' hab hz
  have hθ : 0 < θ := ENNReal.ofReal_pos.1 (bot_le.trans_lt hz)
  obtain ⟨μ, hμ1, hμ2⟩ := exists_of_skorokhodEDist_lt hd
  have hμ : ∀ t, |(μ t : ℝ) - t| < η := fun t => by
    have := (le_iSup (fun s => edist (μ s) s) t).trans_lt hμ1
    rw [edist_lt_ofReal, Subtype.dist_eq, Real.dist_eq] at this
    exact this
  have hμs : ∀ x, |(μ.symm x : ℝ) - x| < η := fun x => by
    have := hμ (μ.symm x)
    rwa [μ.apply_symm_apply, abs_sub_comm] at this
  have umem : ∀ i ≤ k, u i ∈ Icc a b := fun i hi =>
    ⟨hu0 ▸ node_le_node hu (Nat.zero_le _) hi, huk ▸ node_le_node hu hi le_rfl⟩
  set U : ℕ → Icc a b := fun i => projIcc a b hab.le (u i) with hUdef
  have hU : ∀ i ≤ k, (U i : ℝ) = u i := fun i hi => by
    simp only [hUdef, projIcc_of_mem _ (umem i hi)]
  set S : ℕ → ℝ := fun i => (μ.symm (U i) : ℝ) with hSdef
  have hSu : ∀ i ≤ k, |S i - u i| < η := fun i hi => by
    rw [← hU i hi]
    exact hμs _
  have hS0 : S 0 = a := coe_orderIso_Icc_of_eq_left μ.symm (by rw [hU 0 (Nat.zero_le _), hu0])
  have hSk : S k = b := coe_orderIso_Icc_of_eq_right μ.symm (by rw [hU k le_rfl, huk])
  have hUlt : ∀ i < k, U i < U (i + 1) := fun i hi =>
    Subtype.coe_lt_coe.1 (by rw [hU i hi.le, hU (i + 1) hi]; exact hu i hi)
  have hS : ∀ i < k, S i < S (i + 1) := fun i hi =>
    Subtype.coe_lt_coe.2 (μ.symm.strictMono (hUlt i hi))
  set lam := piecewiseLinearTimeChange S u k hS hu hS0 hSk hu0 huk with hlam
  set r := 4 * η / γ with hr
  set x := 2 * η / γ with hx
  have hx0 : 0 ≤ x := by positivity
  have hxγ : x * γ = 2 * η := by rw [hx]; field_simp
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hγ]
    linarith
  have hrx : r = 2 * x := by rw [hr, hx]; ring
  have hr0 : 0 ≤ r := by positivity
  -- the log-slope of `lam`
  have hslope : timeChangeLogSlope lam ≤ ENNReal.ofReal r := by
    refine timeChangeLogSlope_piecewiseLinearTimeChange_le hr0 (fun i hi => ?_) (fun i hi => ?_)
    · have hG : γ < u (i + 1) - u i := by linarith [huγ i hi]
      have h2η : 2 * η ≤ x * (u (i + 1) - u i) := by
        rw [← hxγ]; exact mul_le_mul_of_nonneg_left hG.le hx0
      have hA := abs_lt.1 (hSu i hi.le)
      have hB := abs_lt.1 (hSu (i + 1) hi)
      have hD : S (i + 1) - S i ≤ (1 + x) * (u (i + 1) - u i) := by nlinarith
      have hD' : S (i + 1) - S i ≤ Real.exp r * (u (i + 1) - u i) :=
        hD.trans (mul_le_mul_of_nonneg_right ((by linarith [Real.add_one_le_exp x] :
          1 + x ≤ Real.exp x).trans (Real.exp_le_exp.2 (by linarith))) (by linarith))
      have := mul_le_mul_of_nonneg_left hD' (Real.exp_pos (-r)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    · have hG : γ < u (i + 1) - u i := by linarith [huγ i hi]
      have h2η : 2 * η ≤ x * (u (i + 1) - u i) := by
        rw [← hxγ]; exact mul_le_mul_of_nonneg_left hG.le hx0
      have hA := abs_lt.1 (hSu i hi.le)
      have hB := abs_lt.1 (hSu (i + 1) hi)
      have hD : (u (i + 1) - u i) * (1 - x) ≤ S (i + 1) - S i := by nlinarith
      have hG0 : 0 ≤ u (i + 1) - u i := by linarith
      have h1 : u (i + 1) - u i ≤ (1 + 2 * x) * ((u (i + 1) - u i) * (1 - x)) := by
        have := mul_nonneg (mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)) hG0
        nlinarith
      have h2 : (1 + 2 * x) ≤ Real.exp r := by
        rw [hrx]; linarith [Real.add_one_le_exp (2 * x)]
      calc u (i + 1) - u i ≤ (1 + 2 * x) * ((u (i + 1) - u i) * (1 - x)) := h1
        _ ≤ (1 + 2 * x) * (S (i + 1) - S i) :=
            mul_le_mul_of_nonneg_left hD (by linarith)
        _ ≤ Real.exp r * (S (i + 1) - S i) :=
            mul_le_mul_of_nonneg_right h2 (by linarith [hS i hi])
  -- the fit of `lam`
  have hfit : ∀ t : Icc a b, dist (z (lam t)) (w t) ≤ 2 * θ + η := by
    intro t
    have hμt : dist (z (μ t)) (w t) < η := by
      have := hμ2 t
      rwa [edist_lt_ofReal] at this
    rcases eq_or_lt_of_le t.2.2 with htb | htb
    · have h1 : lam t = μ t := Subtype.ext ((coe_orderIso_Icc_of_eq_right lam htb).trans
        (coe_orderIso_Icc_of_eq_right μ htb).symm)
      rw [h1]
      linarith
    obtain ⟨i, hi, hti, hti'⟩ := exists_block_of_mem_Ico hS (x := t)
      ⟨by rw [hS0]; exact t.2.1, by rw [hSk]; exact htb⟩
    have hSmem : ∀ j ≤ k, S j ∈ Icc (S 0) (S k) := fun j hj =>
      ⟨node_le_node hS (Nat.zero_le _) hj, node_le_node hS hj le_rfl⟩
    have htmem : (t : ℝ) ∈ Icc (S 0) (S k) := by rw [hS0, hSk]; exact t.2
    have hlt : (lam t : ℝ) = piecewiseLinear S u k t := rfl
    have hlo : u i ≤ (lam t : ℝ) := by
      rw [hlt, ← piecewiseLinear_node (t := u) hS hi.le]
      exact (strictMonoOn_piecewiseLinear hS hu).monotoneOn (hSmem i hi.le) htmem hti
    have hhi : (lam t : ℝ) < u (i + 1) := by
      rw [hlt, ← piecewiseLinear_node (t := u) hS hi]
      exact strictMonoOn_piecewiseLinear hS hu htmem (hSmem (i + 1) hi) hti'
    have hμlo : u i ≤ (μ t : ℝ) := by
      have h1 : μ.symm (U i) ≤ t := Subtype.coe_le_coe.1 hti
      have h2 := μ.monotone h1
      rw [μ.apply_symm_apply] at h2
      rw [← hU i hi.le]
      exact Subtype.coe_le_coe.2 h2
    have hμhi : (μ t : ℝ) < u (i + 1) := by
      have h1 : t < μ.symm (U (i + 1)) := Subtype.coe_lt_coe.1 hti'
      have h2 := μ.strictMono h1
      rw [μ.apply_symm_apply] at h2
      rw [← hU (i + 1) hi]
      exact Subtype.coe_lt_coe.2 h2
    have h1 := hosc i hi (lam t) (U i) (hU i hi.le) hlo hhi
    have h2 := hosc i hi (μ t) (U i) (hU i hi.le) hμlo hμhi
    calc dist (z (lam t)) (w t) ≤ dist (z (lam t)) (z (U i)) + dist (z (μ t)) (z (U i)) +
          dist (z (μ t)) (w t) := by
          linarith [dist_triangle (z (lam t)) (z (U i)) (w t),
            dist_triangle (z (U i)) (z (μ t)) (w t), dist_comm (z (U i)) (z (μ t))]
      _ ≤ 2 * θ + η := by linarith
  refine (skorokhodLogEDist_le z w lam).trans (max_le ?_ (iSup_le fun t => ?_))
  · exact hslope.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((hfit t).trans (le_max_right _ _))

/-- **Continuity of `d₀` with respect to `d`, uniformly over a modulus**: for `ε > 0` and
`γ > 0` there is `η > 0` such that `w'(z, γ) < ε / 4` and `d(z, w) < η` imply `d₀(z, w) < ε`. -/
theorem exists_pos_forall_skorokhodEDist_lt_skorokhodLogEDist_lt (hab : a < b) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ η > 0, ∀ z w : Icc a b → E, skorokhodModulus z γ < ENNReal.ofReal (ε / 4) →
      skorokhodEDist z w < ENNReal.ofReal η → skorokhodLogEDist z w < ENNReal.ofReal ε := by
  set η := min (γ / 4) (min (ε / 4) (ε * γ / 8)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨η, hη, fun z w hz hd => ?_⟩
  have h1 : 4 * η ≤ γ := by linarith [min_le_left (γ / 4) (min (ε / 4) (ε * γ / 8))]
  have h2 : η ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : η ≤ ε * γ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  refine (skorokhodLogEDist_le_of_skorokhodEDist_lt hab hγ hη.le h1 hz hd).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (max_lt ?_ (by linarith)))
  rw [div_lt_iff₀ hγ]
  nlinarith

end Modulus

/-! ### Composition with a time change and limits of time changes -/

/-- **A cadlag function composed with an increasing bijection of the time set is cadlag.** -/
theorem IsCadlag.comp_orderIso {T E : Type*} [LinearOrder T] [TopologicalSpace T]
    [OrderTopology T] [TopologicalSpace E] {z : T → E} (hz : IsCadlag z) (φ : T ≃o T) :
    IsCadlag (z ∘ φ) := by
  have hR : ∀ t, Tendsto φ (𝓝[>] t) (𝓝[>] (φ t)) := fun t =>
    tendsto_nhdsWithin_iff.2 ⟨(φ.continuous.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs => φ.strictMono hs⟩
  have hL : ∀ t, Tendsto φ (𝓝[<] t) (𝓝[<] (φ t)) := fun t =>
    tendsto_nhdsWithin_iff.2 ⟨(φ.continuous.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs => φ.strictMono hs⟩
  refine ⟨fun t => ?_, fun t => ?_⟩
  · exact (hz.isRightContinuous (φ t)).tendsto.comp (hR t)
  · obtain ⟨l, hl⟩ := hz.tendsto_nhdsLT (φ t)
    exact ⟨l, hl.comp (hL t)⟩

section Limit

variable {a b : ℝ}

/-- **Pointwise limits of time changes with bounded log-slope are time changes**: if time changes
`σₘ` with `‖σₘ‖° ≤ r` converge pointwise to `f`, then `f` is a time change `τ` with
`‖τ‖° ≤ r`. -/
theorem exists_orderIso_of_tendsto {σ : ℕ → Icc a b ≃o Icc a b} {f : Icc a b → ℝ}
    (h : ∀ t, Tendsto (fun m => (σ m t : ℝ)) atTop (𝓝 (f t))) {r : ℝ} (hr : 0 ≤ r)
    (hσ : ∀ m, timeChangeLogSlope (σ m) ≤ ENNReal.ofReal r) :
    ∃ τ : Icc a b ≃o Icc a b, (∀ t, (τ t : ℝ) = f t) ∧ timeChangeLogSlope τ ≤ ENNReal.ofReal r := by
  rcases isEmpty_or_nonempty (Icc a b) with hE | ⟨⟨t₀, ht₀⟩⟩
  · exact ⟨OrderIso.refl _, fun t => isEmptyElim t, by rw [timeChangeLogSlope_refl]; exact bot_le⟩
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hbd : ∀ s t : Icc a b, s ≤ t → Real.exp (-r) * ((t : ℝ) - s) ≤ f t - f s ∧
      f t - f s ≤ Real.exp r * ((t : ℝ) - s) := by
    intro s t hst
    have hlim := (h t).sub (h s)
    have hb := fun m => (timeChangeLogSlope_le_ofReal_iff _ hr).1 (hσ m) s t hst
    exact ⟨ge_of_tendsto' hlim fun m => (hb m).1, le_of_tendsto' hlim fun m => (hb m).2⟩
  set F : ℝ → ℝ := fun x => f (projIcc a b hab x) with hF
  have hFeq : ∀ t : Icc a b, F t = f t := fun t => by simp [hF, projIcc_val]
  have hmono : StrictMonoOn F (Icc a b) := by
    intro x hx y hy hxy
    simp only [hF, projIcc_of_mem _ hx, projIcc_of_mem _ hy]
    have h1 := (hbd ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.coe_le_coe.1 hxy.le)).1
    have h2 : 0 < Real.exp (-r) * (y - x) := mul_pos (Real.exp_pos _) (sub_pos.2 hxy)
    simp only at h1
    linarith
  have hf : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := (Real.exp r).toNNReal) fun s t => ?_).continuous
    rw [Real.coe_toNNReal _ (Real.exp_pos r).le, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have he := (Real.exp_pos (-r)).le
    rcases le_total s t with hst | hst
    · obtain ⟨h1, h2⟩ := hbd s t hst
      have hst' : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 hst
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith), abs_sub_comm, abs_of_nonneg hst']
      exact h2
    · obtain ⟨h1, h2⟩ := hbd t s hst
      have hst' : (0 : ℝ) ≤ (s : ℝ) - t := sub_nonneg.2 hst
      rw [abs_of_nonneg (by nlinarith), abs_of_nonneg hst']
      exact h2
  have hcont : Continuous F := hf.comp continuous_projIcc
  have hend : ∀ c : Icc a b, (∀ m, (σ m c : ℝ) = c) → f c = c := fun c hc =>
    tendsto_nhds_unique (h c) (tendsto_const_nhds.congr fun m => (hc m).symm)
  have ha : F a = a := by
    simp only [hF, projIcc_left]
    exact hend _ fun m => coe_orderIso_Icc_of_eq_left (σ m) rfl
  have hb : F b = b := by
    simp only [hF, projIcc_right]
    exact hend _ fun m => coe_orderIso_Icc_of_eq_right (σ m) rfl
  refine ⟨orderIsoIccOfStrictMonoOn hab F hmono hcont.continuousOn ha hb,
    fun t => by simp [hFeq], ?_⟩
  rw [timeChangeLogSlope_le_ofReal_iff _ hr]
  intro s t hst
  simp only [coe_orderIsoIccOfStrictMonoOn_apply, hFeq]
  exact hbd s t hst

end Limit

/-! ### Completeness of `d₀` -/

section Complete

variable {a b : ℝ} {E : Type*} [PseudoMetricSpace E]

/-- **The completeness argument for `d₀`** (Problem 1.14.8, p. 108): a sequence of cadlag
functions with `d₀(xₙ, xₙ₊₁) < βₙ`, `βₙ ≤ 1` summable, converges for `d₀` to a cadlag function.
The time changes `ρₙ = μₙ₋₁ ∘ ⋯ ∘ μ₀` built from near-optimal time changes `μⱼ` for
`d₀(xⱼ₊₁, xⱼ)` converge to a time change `ρ∞`, the functions `xₙ ∘ ρₙ` converge uniformly to
some cadlag `Y`, and `Y ∘ ρ∞⁻¹` is the `d₀`-limit. -/
theorem exists_isCadlag_tendsto_skorokhodLogEDist [CompleteSpace E] {x : ℕ → Icc a b → E}
    (hx : ∀ n, IsCadlag (x n)) {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n ≤ 1)
    (hβ : Summable β) (h : ∀ n, skorokhodLogEDist (x n) (x (n + 1)) < ENNReal.ofReal (β n)) :
    ∃ y : Icc a b → E, IsCadlag y ∧
      Tendsto (fun n => skorokhodLogEDist (x n) y) atTop (𝓝 0) := by
  have h' : ∀ n, skorokhodLogEDist (x (n + 1)) (x n) < ENNReal.ofReal (β n) := fun n => by
    rw [skorokhodLogEDist_comm]; exact h n
  choose μ hμ1 hμ2 using fun n => exists_of_skorokhodLogEDist_lt (h' n)
  let ρ : ℕ → (Icc a b ≃o Icc a b) := fun n =>
    Nat.rec (OrderIso.refl _) (fun m r => r.trans (μ m)) n
  have hρs : ∀ n t, ρ (n + 1) t = μ n (ρ n t) := fun n t => rfl
  set tail : ℕ → ℝ := fun n => ∑' j, β (j + n) with htaildef
  have htail : Tendsto tail atTop (𝓝 0) := tendsto_sum_nat_add β
  have htail0 : ∀ n, 0 ≤ tail n := fun n => tsum_nonneg fun j => hβ0 _
  have hsum_le : ∀ n m, ∑ j ∈ Finset.range m, β (j + n) ≤ tail n := fun n m =>
    Summable.sum_le_tsum _ (fun j _ => hβ0 _) ((summable_nat_add_iff n).2 hβ)
  -- the log-slope of `ρ (n + m) ∘ (ρ n)⁻¹`
  have hpart : ∀ n m, timeChangeLogSlope ((ρ n).symm.trans (ρ (n + m))) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range m, β (j + n)) := by
    intro n m
    induction m with
    | zero =>
      have : (ρ n).symm.trans (ρ (n + 0)) = OrderIso.refl _ := OrderIso.symm_trans_self _
      rw [this, timeChangeLogSlope_refl]
      exact bot_le
    | succ m ih =>
      have heq : (ρ n).symm.trans (ρ (n + (m + 1))) =
          ((ρ n).symm.trans (ρ (n + m))).trans (μ (n + m)) := by
        ext t; rfl
      rw [heq, Finset.sum_range_succ,
        ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => hβ0 _) (hβ0 _)]
      refine (timeChangeLogSlope_trans _ _).trans ?_
      rw [add_comm (ENNReal.ofReal _)]
      refine add_le_add ((hμ1 (n + m)).le.trans ?_) ih
      rw [add_comm m n]
  -- the pointwise limit of `ρ n`
  have hdisp : ∀ n (s : Icc a b), |(μ n s : ℝ) - s| ≤ 2 * β n * (b - a) := fun n s =>
    abs_sub_le_two_mul_of_timeChangeLogSlope_le (hβ0 n) (hβ1 n) (hμ1 n).le s
  have hρcauchy : ∀ t, CauchySeq fun n => (ρ n t : ℝ) := fun t =>
    cauchySeq_of_dist_le_of_summable (fun n => 2 * β n * (b - a))
      (fun n => by
        rw [Real.dist_eq, abs_sub_comm]
        exact hdisp n (ρ n t))
      ((hβ.mul_left 2).mul_right (b - a))
  choose R hR using fun t => cauchySeq_tendsto_of_complete (hρcauchy t)
  have hlim : ∀ n, ∃ τ : Icc a b ≃o Icc a b, (∀ t, (τ t : ℝ) = R ((ρ n).symm t)) ∧
      timeChangeLogSlope τ ≤ ENNReal.ofReal (tail n) := by
    intro n
    refine exists_orderIso_of_tendsto (σ := fun m => (ρ n).symm.trans (ρ (n + m)))
      (fun t => ?_) (htail0 n)
      (fun m => (hpart n m).trans (ENNReal.ofReal_le_ofReal (hsum_le n m)))
    refine ((hR ((ρ n).symm t)).comp (tendsto_add_atTop_nat n)).congr fun m => ?_
    simp only [Function.comp_apply, OrderIso.trans_apply]
    rw [Nat.add_comm m n]
  choose τ hτ1 hτ2 using hlim
  -- the uniform limit of `x n ∘ ρ n`
  have hy : ∀ n t, dist (x n (ρ n t)) (x (n + 1) (ρ (n + 1) t)) ≤ β n := fun n t => by
    rw [hρs, dist_comm, ← ENNReal.ofReal_le_ofReal_iff (hβ0 n), ← edist_dist]
    exact (hμ2 n (ρ n t)).le
  have hycauchy : ∀ t, CauchySeq fun n => x n (ρ n t) := fun t =>
    cauchySeq_of_dist_le_of_summable β (fun n => hy n t) hβ
  choose Y hY using fun t => cauchySeq_tendsto_of_complete (hycauchy t)
  have hYrate : ∀ n t, dist (x n (ρ n t)) (Y t) ≤ tail n := fun n t => by
    have := dist_le_tsum_of_dist_le_of_tendsto β (fun n => hy n t) hβ (hY t) n
    refine this.trans (le_of_eq ?_)
    simp only [htaildef]
    exact tsum_congr fun m => by rw [Nat.add_comm]
  have hYcadlag : IsCadlag Y := by
    refine IsCadlag.of_tendstoUniformly (F := fun n t => x n (ρ n t)) (l := atTop)
      (fun n => IsCadlag.comp_orderIso (hx n) (ρ n)) (Metric.tendstoUniformly_iff.2 fun ε hε => ?_)
    filter_upwards [htail.eventually (gt_mem_nhds hε)] with n hn t
    rw [dist_comm]
    exact (hYrate n t).trans_lt hn
  -- the limit `Y ∘ ρ∞⁻¹`
  refine ⟨fun t => Y ((τ 0).symm t), IsCadlag.comp_orderIso hYcadlag (τ 0).symm, ?_⟩
  have hofReal : Tendsto (fun n => ENNReal.ofReal (tail n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal htail
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hofReal ε hε] with n hn
  refine (skorokhodLogEDist_le (x n) _ (τ n).symm).trans (max_le ?_ (iSup_le fun t => ?_))
  · rw [timeChangeLogSlope_symm]
    exact (hτ2 n).trans hn
  · set s := (τ 0).symm t
    have h0 : (τ 0 s : ℝ) = t := by rw [OrderIso.apply_symm_apply]
    have hkey : (τ n).symm t = ρ n s := by
      rw [OrderIso.symm_apply_eq]
      apply Subtype.ext
      rw [hτ1 n, OrderIso.symm_apply_apply, ← h0, hτ1 0]
      rfl
    rw [hkey, edist_dist]
    exact (ENNReal.ofReal_le_ofReal (hYrate n s)).trans hn

end Complete

/-! ### The space `D[a, b]` with the metric `d₀` -/

section Space

variable (a b : ℝ) (E : Type*) [TopologicalSpace E]

/-- **`D([a, b], E)` with the complete Skorokhod metric `d₀`** (Problem 1.14.8, p. 108): the same
set as `SkorokhodSpace (Icc a b) E` (cadlag functions), carrying the metric
`skorokhodLogEDist` instead of the Skorokhod metric `d`. The identity is a homeomorphism
(`SkorokhodLogSpace.homeomorph`), and the metric is complete for complete `E`. -/
def SkorokhodLogSpace : Type _ := SkorokhodSpace (Icc a b) E

variable {a b E}

namespace SkorokhodLogSpace

/-- The underlying element of `SkorokhodSpace (Icc a b) E`. -/
def toSkorokhodSpace (z : SkorokhodLogSpace a b E) : SkorokhodSpace (Icc a b) E := z

/-- An element of `SkorokhodSpace (Icc a b) E` as an element of `SkorokhodLogSpace a b E`. -/
def ofSkorokhodSpace (z : SkorokhodSpace (Icc a b) E) : SkorokhodLogSpace a b E := z

instance : CoeFun (SkorokhodLogSpace a b E) fun _ => Icc a b → E :=
  ⟨fun z => (toSkorokhodSpace z : Icc a b → E)⟩

theorem isCadlag (z : SkorokhodLogSpace a b E) : IsCadlag (z : Icc a b → E) :=
  (toSkorokhodSpace z).isCadlag

@[simp] theorem coe_ofSkorokhodSpace (z : SkorokhodSpace (Icc a b) E) :
    ⇑(ofSkorokhodSpace z) = ⇑z := rfl

@[simp] theorem coe_toSkorokhodSpace (z : SkorokhodLogSpace a b E) :
    ⇑(toSkorokhodSpace z) = ⇑z := rfl

@[ext] theorem ext {z w : SkorokhodLogSpace a b E} (h : ∀ t, z t = w t) : z = w :=
  SkorokhodSpace.ext (z := toSkorokhodSpace z) (w := toSkorokhodSpace w) h

end SkorokhodLogSpace

end Space

section SpaceMetric

variable {a b : ℝ} {E : Type*} [MetricSpace E]

namespace SkorokhodLogSpace

/-- On `[a, b]` the distance `d₀` between cadlag functions is finite. -/
theorem skorokhodLogEDist_ne_top (z w : SkorokhodLogSpace a b E) :
    skorokhodLogEDist (z : Icc a b → E) w ≠ ⊤ := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1
    ((IsCadlag.isBounded_range z.isCadlag).union (IsCadlag.isBounded_range w.isCadlag))
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
    ((skorokhodLogEDist_le_iSup_edist _ _).trans (iSup_le fun t => ?_))
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hC (Or.inl ⟨t, rfl⟩) (Or.inr ⟨t, rfl⟩))

/-- The extended metric structure given by `d₀`. -/
private noncomputable abbrev eMetric : EMetricSpace (SkorokhodLogSpace a b E) where
  edist z w := skorokhodLogEDist (z : Icc a b → E) w
  edist_self z := skorokhodLogEDist_self _
  edist_comm z w := skorokhodLogEDist_comm _ _
  edist_triangle z w u := skorokhodLogEDist_triangle _ _ _
  eq_of_edist_eq_zero {z w} h := by
    have hd : skorokhodEDist (z : Icc a b → E) w = 0 := by
      by_contra hne
      obtain ⟨ε, -, hε, hεd⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 hne)
      obtain ⟨r, hr, hdr⟩ := exists_pos_forall_skorokhodLogEDist_lt (E := E) (a := a) (b := b)
        (ENNReal.ofReal_pos.1 hε)
      have := hdr z w (by rw [h]; exact ENNReal.ofReal_pos.2 hr)
      exact absurd hεd (not_lt.2 this.le)
    have := eq_of_skorokhodEDist_eq_zero z.isCadlag.1 w.isCadlag.1 hd
    exact ext fun t => congrFun this t

/-- **The metric `d₀` on `D[a, b]`** (Problem 1.14.8, p. 108). -/
noncomputable instance instMetricSpace : MetricSpace (SkorokhodLogSpace a b E) :=
  @EMetricSpace.toMetricSpace _ eMetric skorokhodLogEDist_ne_top

theorem edist_eq (z w : SkorokhodLogSpace a b E) :
    edist z w = skorokhodLogEDist (z : Icc a b → E) w := rfl

theorem dist_eq (z w : SkorokhodLogSpace a b E) :
    dist z w = (skorokhodLogEDist (z : Icc a b → E) w).toReal := rfl

/-- **`d₀` and `d` have the same topology** (Problem 1.14.8, p. 108): the identity of
`D[a, b]` is a homeomorphism from the metric `d₀` to the Skorokhod metric `d`. The identity
from `d₀` to `d` is uniformly continuous (`exists_pos_forall_skorokhodLogEDist_lt`); the identity
from `d` to `d₀` is continuous at every point by `skorokhodLogEDist_le_of_skorokhodEDist_lt`
(for instance for `E = ℝ` and `a < b` it is not uniformly continuous, since `d` is not complete
there by Problem 1.14.7 while `d₀` is). -/
noncomputable def homeomorph : SkorokhodLogSpace a b E ≃ₜ SkorokhodSpace (Icc a b) E where
  toFun := toSkorokhodSpace
  invFun := ofSkorokhodSpace
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Metric.continuous_iff.2 fun z ε hε => ?_
    obtain ⟨r, hr, hdr⟩ := exists_pos_forall_skorokhodLogEDist_lt (E := E) (a := a) (b := b) hε
    refine ⟨r, hr, fun w hw => ?_⟩
    rw [← edist_lt_ofReal] at hw ⊢
    exact hdr _ _ hw
  continuous_invFun := by
    refine Metric.continuous_iff.2 fun z ε hε => ?_
    by_cases hab : a < b
    · have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
      obtain ⟨γ, hγ, hzγ⟩ := IsCadlag.exists_skorokhodModulus_le z.isCadlag
        (show 0 < ε / 8 by positivity)
      obtain ⟨η, hη, hU⟩ := exists_pos_forall_skorokhodEDist_lt_skorokhodLogEDist_lt (E := E) hab
        hε hγ
      refine ⟨η, hη, fun w hw => ?_⟩
      rw [← edist_lt_ofReal] at hw ⊢
      rw [edist_comm] at hw ⊢
      exact hU _ _ (hzγ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (by linarith))) hw
    · refine ⟨ε, hε, fun w hw => ?_⟩
      rw [← edist_lt_ofReal] at hw ⊢
      exact (skorokhodLogEDist_le_skorokhodEDist_of_not_lt hab _ _).trans_lt hw

@[simp] theorem coe_homeomorph (z : SkorokhodLogSpace a b E) : ⇑(homeomorph z) = ⇑z := rfl

@[simp] theorem coe_homeomorph_symm (z : SkorokhodSpace (Icc a b) E) :
    ⇑(homeomorph.symm z) = ⇑z := rfl

/-- **`d₀` is complete** (Problem 1.14.8, p. 108) for values in a complete metric space. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (SkorokhodLogSpace a b E) := by
  refine EMetric.complete_of_convergent_controlled_sequences
    (fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) (fun n => ENNReal.ofReal_pos.2 (by positivity))
    fun u hu => ?_
  obtain ⟨y, hy, hlim⟩ := exists_isCadlag_tendsto_skorokhodLogEDist
    (x := fun n => (u n : Icc a b → E)) (fun n => (u n).isCadlag) (β := fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) (fun n => pow_le_one₀ (by norm_num) (by norm_num))
    summable_geometric_two (fun n => hu n n (n + 1) le_rfl (Nat.le_succ n))
  exact ⟨ofSkorokhodSpace (SkorokhodSpace.mk y hy), tendsto_iff_edist_tendsto_0.2 hlim⟩

/-- `D[a, b]` with `d₀` is separable for separable `E` (Problem 1.14.6, p. 108). -/
theorem separableSpace [TopologicalSpace.SeparableSpace E] (hab : a < b) :
    TopologicalSpace.SeparableSpace (SkorokhodLogSpace a b E) :=
  haveI := separableSpace_skorokhodSpace_Icc (E := E) hab
  homeomorph.symm.surjective.denseRange.separableSpace homeomorph.symm.continuous

end SkorokhodLogSpace

/-- **The Skorokhod topology of `D[a, b]` is completely metrizable** (Problem 1.14.8, p. 108):
`d₀` is a complete metric inducing it, for values in a complete metric space. -/
theorem isCompletelyMetrizableSpace_skorokhodSpace_Icc [CompleteSpace E] :
    TopologicalSpace.IsCompletelyMetrizableSpace (SkorokhodSpace (Icc a b) E) :=
  SkorokhodLogSpace.homeomorph.symm.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- **`D[a, b]` is Polish** (Problem 1.14.8 with Problem 1.14.6, p. 108): for values in a
complete separable metric space, the Skorokhod topology is separable and completely
metrizable. -/
theorem polishSpace_skorokhodSpace_Icc [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hab : a < b) : PolishSpace (SkorokhodSpace (Icc a b) E) :=
  haveI := SkorokhodLogSpace.separableSpace (E := E) hab
  SkorokhodLogSpace.homeomorph.symm.isClosedEmbedding.polishSpace

end SpaceMetric

end EmpiricalProcess
