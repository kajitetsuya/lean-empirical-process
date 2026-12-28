/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.Chain

/-!
# Asymptotic equicontinuity with bracketing from moment inequalities

The dependence of the observations enters only through a moment inequality: for some `p ≥ 1` and a monotone size `d` of
functions, the `L_p` norm of `S_n(h) / √n` is at most a multiple of `max (d h) (r n)`, where `r n → 0`. If functions `h`
with `d h ≤ 2 r n` have `E ∑ |h(X i)| = o(√n)`, and `∑ₖ 2 ^ (-k) N(2 ^ (-k)) ^ (1 / p) < ∞` for the bracketing numbers `N`
for the size `d`, then the empirical process is asymptotically equicontinuous. No truncation is needed. The argument is
that of Andrews and Pollard (1994), who consider strongly mixing sequences and uniformly bounded functions.

* `lintegral_iSup_le_of_eLpNorm_le`: a maximal inequality for finitely many variables with bounded `L_p` norms.
* `exists_cells_eventually_measure_le_of_moment`: asymptotic equicontinuity.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒳 : Type*}
  [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {F : Set (𝒳 → ℝ)}

/-- The mean of the maximum of `N` variables whose `L_p` norms are at most `c` is at most `N ^ (1 / p) c`. -/
theorem lintegral_iSup_le_of_eLpNorm_le {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) {Y : ι → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) {c : ℝ≥0∞} (hc : ∀ j, eLpNorm (Y j) (ENNReal.ofReal p) μ ≤ c) :
    ∫⁻ ω, ⨆ j, ‖Y j ω‖ₑ ∂μ ≤ (Fintype.card ι : ℝ≥0∞) ^ (1 / p) * c := by
  have hp0 : 0 < p := by linarith
  have hYp : ∀ j, ∫⁻ ω, ‖Y j ω‖ₑ ^ p ∂μ ≤ c ^ p := fun j => by
    have h1 := ENNReal.rpow_le_rpow (hc j) hp0.le
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top (hY j).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
  have hsm : Measurable fun ω => ⨆ j, ‖Y j ω‖ₑ := Measurable.iSup fun j => (hY j).eNorm
  have h2 : ∫⁻ ω, ⨆ j, ‖Y j ω‖ₑ ∂μ ≤ (∫⁻ ω, (⨆ j, ‖Y j ω‖ₑ) ^ p ∂μ) ^ (1 / p) := by
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simp
    · have hq := Real.HolderConjugate.conjExponent hp1
      have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq hsm.aemeasurable (g := fun _ => 1) aemeasurable_const
      simpa using this
  have h4 : ∀ ω, (⨆ j, ‖Y j ω‖ₑ) ^ p ≤ ∑ j, ‖Y j ω‖ₑ ^ p := fun ω => by
    rw [← ENNReal.le_rpow_inv_iff hp0]
    refine iSup_le fun j => ?_
    rw [ENNReal.le_rpow_inv_iff hp0]
    exact Finset.single_le_sum (f := fun j => ‖Y j ω‖ₑ ^ p) (fun _ _ => zero_le) (Finset.mem_univ j)
  refine h2.trans ?_
  calc (∫⁻ ω, (⨆ j, ‖Y j ω‖ₑ) ^ p ∂μ) ^ (1 / p) ≤ (∑ _j : ι, c ^ p) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow ((lintegral_mono h4).trans ?_) (by positivity)
        rw [lintegral_finsetSum _ fun j _ => (hY j).eNorm.pow_const p]
        exact Finset.sum_le_sum fun j _ => hYp j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **Asymptotic equicontinuity from a moment inequality.** See the introduction of this file. The brackets at level `k`
have size at most `2 ^ (-k)`. -/
theorem exists_cells_eventually_measure_le_of_moment (hXm : ∀ i, Measurable (X i)) (hne : F.Nonempty)
    (hFm : ∀ f ∈ F, Measurable f) (hFi : ∀ f ∈ F, ∀ i, Integrable (fun ω => f (X i ω)) μ) (C : BracketChain F)
    (hCm : ∀ k j, Measurable (C.l k j) ∧ Measurable (C.u k j))
    (hCi : ∀ k j i, Integrable (fun ω => (C.u k j - C.l k j) (X i ω)) μ) {d : (𝒳 → ℝ) → ℝ≥0∞}
    (hd : ∀ g h : 𝒳 → ℝ, (∀ x, |g x| ≤ |h x|) → d g ≤ d h)
    (hCd : ∀ k j, d (C.u k j - C.l k j) ≤ ENNReal.ofReal ((1 / 2) ^ k)) {p : ℝ} (hp : 1 ≤ p)
    (hsum : ∑' k, (C.N k : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal ((1 / 2) ^ k) ≠ ∞) {K : ℝ≥0∞} (hK : K ≠ ∞)
    {r ε : ℕ → ℝ} (hr0 : ∀ᶠ n in atTop, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hM : ∀ᶠ n in atTop, ∀ h : 𝒳 → ℝ, Measurable h → eLpNorm (centeredSum μ X n h) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal √n * (K * max (d h) (ENNReal.ofReal (r n))))
    (hT : ∀ᶠ n in atTop, ∀ h : 𝒳 → ℝ, Measurable h → d h ≤ ENNReal.ofReal (2 * r n) →
      ∑ i ∈ Finset.range n, ∫⁻ ω, ‖h (X i ω)‖ₑ ∂μ ≤ ENNReal.ofReal √n * ENNReal.ofReal (ε n)) {x η : ℝ} (hx : 0 < x)
    (hη : 0 < η) : ∃ (m : ℕ) (cell : F → Fin m), ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ f g : F, cell f = cell g ∧ x * √n < |centeredSum μ X n (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η := by
  classical
  obtain ⟨f₀, hf₀⟩ := hne
  have hp0 : 0 < p := by linarith
  -- representatives
  let g : ∀ k, Fin (C.N k) → F := fun k i => if h : ∃ f, C.cell k f = i then h.choose else ⟨f₀, hf₀⟩
  let rep : ℕ → F → F := fun k f => g k (C.cell k f)
  have hrep : ∀ k f, C.cell k (rep k f) = C.cell k f := fun k f => by
    have h : ∃ f', C.cell k f' = C.cell k f := ⟨f, rfl⟩
    have e : rep k f = h.choose := dite_eq_left h
    rw [e]; exact h.choose_spec
  -- members of the same bracket
  have hsame : ∀ k (f f' : F), C.cell k f = C.cell k f' → ∀ x, |f.1 x - f'.1 x| ≤
      (C.u k (C.cell k f) - C.l k (C.cell k f)) x := fun k f f' h x => by
    have h1 := C.l_cell_le k f x; have h2 := C.le_u_cell k f x
    have h3 := C.l_cell_le k f' x; have h4 := C.le_u_cell k f' x
    rw [← h] at h3 h4
    simp only [Pi.sub_apply]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hdsame : ∀ k (f f' : F), C.cell k f = C.cell k f' → d (fun x => f.1 x - f'.1 x) ≤
      ENNReal.ofReal ((1 / 2) ^ k) := fun k f f' h =>
    (hd _ _ fun x => (hsame k f f' h x).trans (le_abs_self _)).trans (hCd k _)
  let S : ℕ → F → Ω → ℝ := fun n f => centeredSum μ X n f.1
  have hS : ∀ n (f f' : F), centeredSum μ X n (fun x => f.1 x - f'.1 x) = fun ω => S n f ω - S n f' ω := fun n f f' => by
    funext ω; exact centeredSum_sub (hFi _ f.2) (hFi _ f'.2) ω
  have hSm : ∀ n f, Measurable (S n f) := fun n f => measurable_centeredSum hXm n (hFm _ f.2)
  -- the constants
  set c : ℕ → ℝ≥0∞ := fun k => (C.N k : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal ((1 / 2) ^ k) with hc
  set y : ℝ≥0∞ := ENNReal.ofReal (x * η / 3) with hy
  have hy0 : 0 < y := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨m, hm⟩ : ∃ m, 12 * (K * ∑' k, c (k + (m + 1))) ≤ y := by
    have h1 := (tendsto_add_atTop_iff_nat 1).2 (ENNReal.tendsto_sum_nat_add c hsum)
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h1 (.inr hK)) (.inr (ENNReal.ofNat_ne_top (n := 12)))
    simp only [mul_zero] at h2
    exact (h2.eventually (ge_mem_nhds hy0)).exists
  set τ := ∑' k, c (k + (m + 1)) with hτ
  set Nm : ℝ≥0∞ := (Fintype.card (Fin (C.N m) × Fin (C.N m)) : ℝ≥0∞) ^ (1 / p) with hNm
  have hNmt : Nm ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _)
  have hpow : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
  obtain ⟨M, hMy⟩ : ∃ M : ℕ, Nm * (K * ENNReal.ofReal ((1 / 2) ^ M)) ≤ y := by
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hpow (.inr hK)) (.inr hNmt)
    simp only [mul_zero] at h2
    exact (h2.eventually (ge_mem_nhds hy0)).exists
  refine ⟨C.N M, C.cell M, ?_⟩
  filter_upwards [hM, hT, hr0, eventually_ge_atTop 1,
    hr.eventually (ge_mem_nhds (show (0 : ℝ) < (1 / 2) ^ M by positivity)),
    hr.eventually (ge_mem_nhds (show (0 : ℝ) < (1 / 2) ^ (m + 1) by positivity)),
    hε.eventually (ge_mem_nhds (show (0 : ℝ) < x * η / 24 by positivity))] with n hMn hTn hrn hn1 hrM hrm hεn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set R := ENNReal.ofReal √(n : ℝ) with hR
  -- the last level
  obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t : ℕ, 1 ≤ t ∧ r n ≤ (1 / 2) ^ (m + t) ∧ (1 / 2 : ℝ) ^ (m + t) ≤ 2 * r n := by
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hrn
      (hrm.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hkm : m + 1 < k + 1 := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 (hk1.trans_le hrm)
    refine ⟨k - m, by omega, ?_, ?_⟩ <;> rw [show m + (k - m) = k by omega]
    · exact hk2
    · rw [pow_succ] at hk1; linarith
  have hmom : ∀ {ι : Type} [Fintype ι] (φ ψ : ι → F) (k : ℕ), r n ≤ (1 / 2) ^ k →
      (∀ i, C.cell k (φ i) = C.cell k (ψ i)) → ∫⁻ ω, ⨆ i, ‖S n (φ i) ω - S n (ψ i) ω‖ₑ ∂μ ≤
        (Fintype.card ι : ℝ≥0∞) ^ (1 / p) * (R * (K * ENNReal.ofReal ((1 / 2) ^ k))) := fun φ ψ k hk h => by
    refine lintegral_iSup_le_of_eLpNorm_le hp (Y := fun i ω => S n (φ i) ω - S n (ψ i) ω)
      (fun i => (hSm _ _).sub (hSm _ _)) fun i => ?_
    rw [← hS]
    refine (hMn _ ((hFm _ (φ i).2).sub (hFm _ (ψ i).2))).trans ?_
    gcongr
    exact max_le (hdsame k _ _ (h i)) (ENNReal.ofReal_le_ofReal hk)
  -- the links
  let Λ : ℕ → Ω → ℝ≥0∞ := fun k ω => ⨆ i : Fin (C.N (k + 1)), ‖S n (g (k + 1) i) ω - S n (rep k (g (k + 1) i)) ω‖ₑ
  have hΛm : ∀ k, Measurable (Λ k) := fun k => Measurable.iSup fun i => ((hSm _ _).sub (hSm _ _)).eNorm
  have hΛ : ∀ k, r n ≤ (1 / 2) ^ k → ∫⁻ ω, Λ k ω ∂μ ≤ 2 * (R * (K * c (k + 1))) := fun k hk => by
    refine (hmom _ _ k hk fun i => (hrep k _).symm).trans (le_of_eq ?_)
    have e : ENNReal.ofReal ((1 / 2 : ℝ) ^ k) = 2 * ENNReal.ofReal ((1 / 2) ^ (k + 1)) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; rw [pow_succ]; ring
    rw [e, Fintype.card_fin]; simp only [hc]; ring
  let A : ℕ → F → F := fun t => Nat.rec (fun f => f) (fun t A f => A (rep (m + t) f)) t
  have hA0 : ∀ f, A 0 f = f := fun _ => rfl
  have hA1 : ∀ t f, A (t + 1) f = A t (rep (m + t) f) := fun _ _ => rfl
  have hAr : ∀ t i, ∃ j, A t (g (m + t) i) = g m j := fun t => by
    induction t with
    | zero => exact fun i => ⟨i, rfl⟩
    | succ t ih => exact fun i => by rw [hA1]; exact ih _
  have hAS : ∀ t i ω, ‖S n (g (m + t) i) ω - S n (A t (g (m + t) i)) ω‖ₑ ≤ ∑ j ∈ Finset.range t, Λ (m + j) ω := by
    intro t
    induction t with
    | zero => intro i ω; simp [hA0]
    | succ t ih =>
      intro i ω
      rw [hA1, Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range t, Λ (m + j) ω)]
      have e : S n (g (m + (t + 1)) i) ω - S n (A t (rep (m + t) (g (m + (t + 1)) i))) ω =
          (S n (g (m + (t + 1)) i) ω - S n (rep (m + t) (g (m + (t + 1)) i)) ω) +
            (S n (rep (m + t) (g (m + (t + 1)) i)) ω - S n (A t (rep (m + t) (g (m + (t + 1)) i))) ω) := by ring
      rw [e]
      exact (eNorm_add_le _ _).trans (add_le_add
        (le_iSup (fun i : Fin (C.N (m + t + 1)) => ‖S n (g (m + t + 1) i) ω - S n (rep (m + t) (g (m + t + 1) i)) ω‖ₑ) i)
        (ih _ ω))
  -- the remainder at the last level
  let W : Fin (C.N (m + t)) → 𝒳 → ℝ := fun i => C.u (m + t) i - C.l (m + t) i
  have hWm : ∀ i, Measurable (W i) := fun i => (hCm _ i).2.sub (hCm _ i).1
  let Γ : Ω → ℝ≥0∞ := fun ω => ⨆ i, ‖centeredSum μ X n (W i) ω‖ₑ
  have hΓm : Measurable Γ := Measurable.iSup fun i => (measurable_centeredSum hXm n (hWm i)).eNorm
  have hΓ : ∫⁻ ω, Γ ω ∂μ ≤ R * (K * c (m + t)) := by
    refine (lintegral_iSup_le_of_eLpNorm_le hp (c := R * (K * ENNReal.ofReal ((1 / 2) ^ (m + t))))
      (fun i => measurable_centeredSum hXm n (hWm i)) fun i => (hMn _ (hWm i)).trans ?_).trans (le_of_eq ?_)
    · gcongr
      exact max_le (hCd _ i) (ENNReal.ofReal_le_ofReal ht2)
    · rw [Fintype.card_fin]; simp only [hc]; ring
  let a : F → F := fun f => A t (rep (m + t) f)
  let Ψ : Ω → ℝ≥0∞ := fun ω => Γ ω + 2 * (R * ENNReal.ofReal (ε n)) + ∑ j ∈ Finset.range t, Λ (m + j) ω
  have hΨm : Measurable Ψ := (hΓm.add_const _).add (Finset.measurable_fun_sum _ fun j _ => hΛm _)
  have ha : ∀ f ω, ‖S n f ω - S n (a f) ω‖ₑ ≤ Ψ ω := fun f ω => by
    have e : S n f ω - S n (a f) ω = (S n f ω - S n (rep (m + t) f) ω) +
        (S n (rep (m + t) f) ω - S n (a f) ω) := by ring
    rw [e]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ (hAS t _ ω))
    have h1 := eNorm_centeredSum_le_add (n := n) (hCi (m + t) (C.cell (m + t) f))
      (hsame (m + t) f (rep (m + t) f) (hrep _ _).symm) ω
    rw [hS] at h1
    refine h1.trans (add_le_add (le_iSup (fun i => ‖centeredSum μ X n (W i) ω‖ₑ) (C.cell (m + t) f)) ?_)
    gcongr
    exact hTn _ (hWm _) ((hCd _ _).trans (ENNReal.ofReal_le_ofReal ht3))
  have hΨi : ∫⁻ ω, Ψ ω ∂μ ≤ R * (3 * (K * τ) + 2 * ENNReal.ofReal (ε n)) := by
    have hct : c (m + t) ≤ τ := by
      have := le_tsum (fun k => c (k + (m + 1))) (t - 1)
      rwa [show t - 1 + (m + 1) = m + t by omega] at this
    have hcs : ∑ j ∈ Finset.range t, c (m + j + 1) ≤ τ := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (sum_le_tsum (Finset.range t))
      congr 1; omega
    calc ∫⁻ ω, Ψ ω ∂μ = ∫⁻ ω, Γ ω ∂μ + 2 * (R * ENNReal.ofReal (ε n)) + ∑ j ∈ Finset.range t, ∫⁻ ω, Λ (m + j) ω ∂μ := by
          rw [lintegral_add_left (hΓm.add_const _), lintegral_add_left hΓm, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum _ fun j _ => hΛm _]
      _ ≤ R * (K * τ) + 2 * (R * ENNReal.ofReal (ε n)) + ∑ j ∈ Finset.range t, 2 * (R * (K * c (m + j + 1))) := by
          refine add_le_add (add_le_add (hΓ.trans (by gcongr)) le_rfl) (Finset.sum_le_sum fun j hj => hΛ _ ?_)
          have := Finset.mem_range.1 hj
          exact ht2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      _ ≤ R * (K * τ) + 2 * (R * ENNReal.ofReal (ε n)) + 2 * (R * (K * τ)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
      _ = _ := by ring
  -- pairs of representatives at the first level
  let Pr : Fin (C.N m) × Fin (C.N m) → F × F → Prop := fun q f =>
    C.cell M f.1 = C.cell M f.2 ∧ a f.1 = g m q.1 ∧ a f.2 = g m q.2
  have hex : ∀ q, ∃ f : F × F, C.cell M f.1 = C.cell M f.2 ∧ ((∃ f' : F × F, Pr q f') → Pr q f) := fun q => by
    rcases em (∃ f' : F × F, Pr q f') with h | h
    · exact ⟨h.choose, h.choose_spec.1, fun _ => h.choose_spec⟩
    · exact ⟨(⟨f₀, hf₀⟩, ⟨f₀, hf₀⟩), rfl, fun h' => absurd h' h⟩
  choose π hπ hπ' using hex
  let Θ : Ω → ℝ≥0∞ := fun ω => ⨆ q, ‖S n (π q).1 ω - S n (π q).2 ω‖ₑ
  have hΘm : Measurable Θ := Measurable.iSup fun i => ((hSm _ _).sub (hSm _ _)).eNorm
  have hΘ : ∫⁻ ω, Θ ω ∂μ ≤ R * y := by
    refine (hmom (fun q => (π q).1) (fun q => (π q).2) M hrM hπ).trans ?_
    calc Nm * (R * (K * ENNReal.ofReal ((1 / 2) ^ M))) = R * (Nm * (K * ENNReal.ofReal ((1 / 2) ^ M))) := by ring
      _ ≤ R * y := by gcongr
  have hbound : ∀ f f' : F, C.cell M f = C.cell M f' → ∀ ω, ‖S n f ω - S n f' ω‖ₑ ≤ 4 * Ψ ω + Θ ω := by
    intro f f' hff ω
    obtain ⟨i, hi⟩ := hAr t (C.cell (m + t) f)
    obtain ⟨i', hi'⟩ := hAr t (C.cell (m + t) f')
    obtain ⟨-, h1, h2⟩ : Pr (i, i') (π (i, i')) := hπ' _ ⟨(f, f'), hff, hi, hi'⟩
    set q := π (i, i') with hq
    have ea : a f = a q.1 := (show a f = g m i from hi).trans h1.symm
    have ea' : a f' = a q.2 := (show a f' = g m i' from hi').trans h2.symm
    have e : S n f ω - S n f' ω = (S n f ω - S n (a f) ω) + -(S n q.1 ω - S n (a q.1) ω) + (S n q.1 ω - S n q.2 ω) +
        (S n q.2 ω - S n (a q.2) ω) + -(S n f' ω - S n (a f') ω) := by rw [ea, ea']; ring
    rw [e]
    refine (eNorm_add_le _ _).trans ((add_le_add ((eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
      (add_le_add ((eNorm_add_le _ _).trans (add_le_add (ha f ω) ((eNorm_neg _).trans_le (ha q.1 ω))))
      (le_iSup (fun q => ‖S n (π q).1 ω - S n (π q).2 ω‖ₑ) (i, i')))) (ha q.2 ω)))
      ((eNorm_neg _).trans_le (ha f' ω))).trans (le_of_eq ?_))
    ring
  have htot : ∫⁻ ω, (4 * Ψ ω + Θ ω) ∂μ ≤ ENNReal.ofReal (x * √n) * ENNReal.ofReal η := by
    rw [lintegral_add_left (hΨm.const_mul 4), lintegral_const_mul _ hΨm]
    calc 4 * ∫⁻ ω, Ψ ω ∂μ + ∫⁻ ω, Θ ω ∂μ ≤ 4 * (R * (3 * (K * τ) + 2 * ENNReal.ofReal (ε n))) + R * y := by gcongr
      _ = R * (12 * (K * τ) + 8 * ENNReal.ofReal (ε n) + y) := by ring
      _ ≤ R * (y + y + y) := by
          gcongr
          calc 8 * ENNReal.ofReal (ε n) ≤ 8 * ENNReal.ofReal (x * η / 24) := by gcongr
            _ = y := by
              rw [hy, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ = _ := by
          rw [hy, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), hR, ← ENNReal.ofReal_mul hsn.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hy' : ENNReal.ofReal (x * √n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc μ {ω | ∃ f g : F, C.cell M f = C.cell M g ∧ x * √n < |centeredSum μ X n (fun y => f.1 y - g.1 y) ω|}
      ≤ μ {ω | ENNReal.ofReal (x * √n) ≤ 4 * Ψ ω + Θ ω} := measure_mono fun ω hω => by
        obtain ⟨f, f', hff, hlt⟩ := hω
        rw [hS] at hlt
        refine le_trans ?_ (hbound f f' hff ω)
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hlt.le
    _ ≤ (∫⁻ ω, (4 * Ψ ω + Θ ω) ∂μ) / ENNReal.ofReal (x * √n) :=
        meas_ge_le_lintegral_div ((hΨm.const_mul 4).add hΘm).aemeasurable hy' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal η := ENNReal.div_le_of_le_mul' htot

end DependentEmpiricalProcess
