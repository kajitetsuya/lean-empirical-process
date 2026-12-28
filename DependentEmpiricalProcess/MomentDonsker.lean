/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.MomentBrackets
import DependentEmpiricalProcess.MomentChaining
import StrongMixing.Moments
import EmpiricalProcess.Bracketing.Monotone

/-!
# Donsker theorems from moment inequalities, and for strongly mixing sequences

* `exists_weakConv_empProcLInfOf_of_moment`: a Donsker theorem for observations with an arbitrary dependence, under a
  moment inequality and convergence of the finite-dimensional distributions.
* `exists_eLpNorm_centeredSum_le`: the moment inequality for bounded functions of a strongly mixing sequence.
* `exists_weakConv_empProcLInfOf_of_isStronglyMixing`: the Donsker theorem for uniformly bounded classes and strongly
  mixing sequences, with `L_ℓ` brackets. For `ℓ = 2`, it is in the spirit of Andrews and Pollard (1994).
* `exists_weakConv_empProcLInfOf_of_isStronglyMixing_polynomial`: classes with polynomial bracketing numbers.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒳 : Type*}
  [MeasurableSpace 𝒳] {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {a : ℕ → ℝ} {F : Set (𝒳 → ℝ)}

/-- **Donsker theorem from a moment inequality.** The observations have the same distribution `P`, and their dependence
is restricted only by convergence of the finite-dimensional distributions and by the moment inequality of
`exists_cells_eventually_measure_le_of_moment`. -/
theorem exists_weakConv_empProcLInfOf_of_moment (hXm : ∀ i, Measurable (X i)) {P : Measure 𝒳}
    (hP : ∀ i, μ.map (X i) = P) (hne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) (hFi : ∀ f ∈ F, Integrable f P)
    (Lm : ∀ k, (Fin k → F) → Measure (EuclideanSpace ℝ (Fin k))) [∀ k φ, IsProbabilityMeasure (Lm k φ)]
    (hfidi : ∀ k (φ : Fin k → F), TendstoInDistribution
      (fun (n : ℕ) ω => WithLp.toLp 2 fun j => empProc P (φ j).1 fun i : Fin n => X i ω) atTop id (fun _ => μ) (Lm k φ))
    (C : BracketChain F) (hCm : ∀ k j, Measurable (C.l k j) ∧ Measurable (C.u k j))
    (hCi : ∀ k j, Integrable (C.u k j - C.l k j) P) {d : (𝒳 → ℝ) → ℝ≥0∞}
    (hd : ∀ g h : 𝒳 → ℝ, (∀ x, |g x| ≤ |h x|) → d g ≤ d h)
    (hCd : ∀ k j, d (C.u k j - C.l k j) ≤ ENNReal.ofReal ((1 / 2) ^ k)) {p : ℝ} (hp : 1 ≤ p)
    (hsum : ∑' k, (C.N k : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal ((1 / 2) ^ k) ≠ ∞) {K : ℝ≥0∞} (hK : K ≠ ∞)
    {r ε : ℕ → ℝ} (hr0 : ∀ᶠ n in atTop, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hM : ∀ᶠ n in atTop, ∀ h : 𝒳 → ℝ, Measurable h → eLpNorm (centeredSum μ X n h) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal √n * (K * max (d h) (ENNReal.ofReal (r n))))
    (hT : ∀ᶠ n in atTop, ∀ h : 𝒳 → ℝ, Measurable h → d h ≤ ENNReal.ofReal (2 * r n) →
      n * ∫⁻ x, ‖h x‖ₑ ∂P ≤ ENNReal.ofReal √n * ENNReal.ofReal (ε n)) :
    ∃ (hB : IsPointwiseCenteredBounded P F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf P hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → F), ν.map (coordVec φ) = Lm k φ := by
  have : Nonempty F := hne.to_subtype
  have hcomp : ∀ {h : 𝒳 → ℝ}, Integrable h P → ∀ i, Integrable (fun ω => h (X i ω)) μ := fun h i =>
    Integrable.comp_measurable (by rwa [hP i]) (hXm i)
  refine ⟨isPointwiseCenteredBounded_of_cover hFi (hCi 0) (C.cover 0), ?_⟩
  refine exists_weakConv_empProcLInfOf_of_centeredSum hXm hP hFm hFi _ Lm hfidi fun x hx η hη =>
    exists_cells_eventually_measure_le_of_moment hXm hne hFm (fun f hf => hcomp (hFi f hf)) C hCm
      (fun k j => hcomp (hCi k j)) hd hCd hp hsum hK hr0 hr hε hM ?_ hx hη
  filter_upwards [hT] with n hn h hh hdh
  refine le_trans (le_of_eq ?_) (hn h hh hdh)
  have e : ∀ i, ∫⁻ ω, ‖h (X i ω)‖ₑ ∂μ = ∫⁻ x, ‖h x‖ₑ ∂P := fun i => by
    rw [← hP i, lintegral_map hh.eNorm (hXm i)]
  simp [e]

/-- **Moment inequality for bounded functions of a strongly mixing sequence.** For `p ≥ 2`, `s > 1`, and rates with
`∑ₖ k ^ ((p - 1) s / (s - 1) - 1) a k < ∞`, the `L_p` norm of `S_n(h) / √n` is at most a multiple of
`max ((E |h|) ^ (1 / (2 s))) (n ^ (-1/2))`, uniformly over functions with values in `[-B, B]`. -/
theorem exists_eLpNorm_centeredSum_le (hX : IsStronglyMixing μ 𝒢 ℱ X a) {P : Measure 𝒳} (hP : ∀ i, μ.map (X i) = P)
    {p s ℓ : ℝ} (hp : 2 ≤ p) (hs : 1 < s) (hℓ : 1 ≤ ℓ) (hℓs : ℓ < 2 * s)
    (ha : Summable fun k : ℕ => ((k : ℝ) + 1) ^ ((p - 1) * (s / (s - 1)) - 1) * a k) (B : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : 𝒳 → ℝ, Measurable h → (∀ x, |h x| ≤ B) →
      eLpNorm (centeredSum μ X n h) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal √n *
        (K * max ((∫⁻ x, ‖h x‖ₑ ^ ℓ ∂P) ^ (1 / (2 * s))) (ENNReal.ofReal (√n)⁻¹)) := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ2 : ℓ / s ≤ 2 := by rw [div_le_iff₀ hs0]; linarith
  set s' := s / (s - 1) with hs'
  have hconj : s'.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div hs1).2 (by linarith), by rw [hs']; field_simp; ring⟩
  have hs'1 : 1 < s' := hconj.lt
  have ha0 : ∀ k, 0 ≤ a k := fun k => (hX.mixing 0 k).nonneg
  -- the integral of the powers of the block length
  set I : ℝ≥0∞ := (∫⁻ u in Ioo 0 1, mixingLength a u ^ ((p - 1) * s')) ^ (1 / s') with hI
  have hIt : I ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (lintegral_mixingLength_rpow_ne_top (by nlinarith) ?_)
    have h2 : Summable fun k : ℕ => ((k : ℝ) + 1) ^ ((p - 1) * s' - 1) * (2 * a k) := by
      refine (ha.mul_left 2).congr fun k => by ring
    simp_rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (_ : ℕ) + 1) _)]
    exact h2.tsum_ofReal_ne_top
  set D : ℝ≥0∞ := ENNReal.ofReal (2 * B) with hD
  -- the integrals of powers of the quantile function
  have hq : ∀ (q : ℝ → ℝ≥0∞), Measurable q → (∀ u, q u ≤ D) → ∀ θ : ℝ≥0∞, ∫⁻ u in Ioo 0 1, q u ^ ℓ ≤ 2 ^ ℓ * θ →
      ∀ v w : ℝ, 0 ≤ v → v ≤ p - 1 → 2 ≤ w → ∫⁻ u in Ioo 0 1, mixingLength a u ^ v * q u ^ w ≤
        D ^ (w - ℓ / s) * (I * (2 ^ ℓ * θ) ^ (1 / s)) := by
    intro q hqm hqD θ hθ v w hv hv1 hw
    have hw1 : 0 ≤ w - ℓ / s := by linarith
    have h1 : ∀ u, mixingLength a u ^ v * q u ^ w ≤ D ^ (w - ℓ / s) * (mixingLength a u ^ (p - 1) * q u ^ (ℓ / s)) := fun u => by
      have e : q u ^ w = q u ^ (w - ℓ / s) * q u ^ (ℓ / s) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hw1 (by positivity)]; congr 1; ring
      rw [e]
      calc mixingLength a u ^ v * (q u ^ (w - ℓ / s) * q u ^ (ℓ / s)) ≤
            mixingLength a u ^ (p - 1) * (D ^ (w - ℓ / s) * q u ^ (ℓ / s)) := by
            gcongr
            · exact one_le_mixingLength a u
            · exact hqD u
        _ = _ := by ring
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) 1)) hconj
      (f := fun u => mixingLength a u ^ (p - 1)) (g := fun u => q u ^ (ℓ / s))
      ((antitone_mixingLength a).measurable.pow_const _).aemeasurable (hqm.pow_const _).aemeasurable
    simp only [Pi.mul_apply, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hs0.ne'] at h2
    refine (lintegral_mono h1).trans ?_
    by_cases hDt : D ^ (w - ℓ / s) = ∞
    · exact absurd hDt (ENNReal.rpow_ne_top_of_nonneg hw1 ENNReal.ofReal_ne_top)
    rw [lintegral_const_mul' _ _ hDt]
    gcongr
    refine h2.trans ?_
    gcongr
  set K₀ : ℝ≥0∞ := (D ^ (2 - ℓ / s) + D ^ (p - ℓ / s)) * (I * (2 ^ ℓ) ^ (1 / s)) with hK₀
  have hK₀t : K₀ ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (ENNReal.mul_ne_top hIt ?_)
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.rpow_ne_top_of_nonneg hℓ0.le (by simp))
  set C₁ := ENNReal.ofReal (2 ^ p * 4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1)) with hC₁
  set C₂ := ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1)) with hC₂
  refine ⟨(C₁ * K₀ ^ (p / 2) + C₂ * K₀) ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₀t⟩), fun n hn h hh hhB => ?_⟩
  have : IsProbabilityMeasure P := hP 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set θ := ∫⁻ x, ‖h x‖ₑ ^ ℓ ∂P with hθ
  -- the centered variables
  let g : 𝒳 → ℝ := fun x => h x - ∫ y, h y ∂P
  have hgm : Measurable g := hh.sub_const _
  let Y : ℕ → Ω → ℝ := fun i ω => g (X i ω)
  have hhi : Integrable h P := Integrable.of_bound hh.aestronglyMeasurable B (.of_forall hhB)
  have hmean : |∫ y, h y ∂P| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := h) (C := B) (.of_forall hhB)
    simpa using this
  have hgB : ∀ x, |g x| ≤ 2 * B := fun x => (abs_sub _ _).trans (by linarith [hhB x])
  have hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i) := fun i => (hgm.comp (hX.measurable_past i)).stronglyMeasurable
  have hYm' : ∀ i, Measurable (Y i) := fun i => hgm.comp (hX.measurable i)
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i =>
    MemLp.of_bound (hYm' i).aestronglyMeasurable (2 * B) (.of_forall fun ω => hgB _)
  have hY0 : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i => by
    have : ∫ ω, Y i ω ∂μ = ∫ x, g x ∂P := by
      rw [← hP i, integral_map (hX.measurable i).aemeasurable hgm.aestronglyMeasurable]
    rw [this, integral_sub hhi (integrable_const _)]; simp
  have hYq : ∀ i, normQuantile μ (Y i) = normQuantile P g := fun i => tailQuantile_eq_of_tail_eq fun t => by
    rw [← hP i, Measure.map_apply (hX.measurable i) (measurableSet_lt measurable_const hgm.eNorm)]; rfl
  have hsum : ∀ ω, centeredSum μ X n h ω = ∑ i ∈ Finset.range n, Y i ω := fun ω => by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = h (X i ω) - ∫ y, h y ∂P
    rw [← hP i, integral_map (hX.measurable i).aemeasurable hh.aestronglyMeasurable]
  let 𝒢' : Filtration ℕ mΩ := ⟨𝒢, hX.past_mono, hX.past_le⟩
  have hmix : ∀ j i, StrongMixing.AlphaMixingLE μ (𝒢' j) (sequenceFutureSigmaAlgebra Y (j + i)) (a i) := fun j i =>
    (hX.mixing j i).mono le_rfl (iSup₂_le fun k hk =>
      (hgm.comp (hX.measurable_future k)).comap_le.trans (hX.future_anti hk)) le_rfl
  have hmom := lintegral_iSup_rpow_le_of_mixing (𝒢 := 𝒢') (X := Y) (isQuantileBound_tailQuantile P fun x => ‖g x‖ₑ) hX.rate_anti
    hYm hY2 hY0 hmix (fun k u _ => (congrFun (hYq k) u).le) (show 1 < p by linarith) n
  have hQm : Measurable (tailQuantile P fun x => ‖g x‖ₑ) := measurable_tailQuantile _ _
  have hQD : ∀ u, tailQuantile P (fun x => ‖g x‖ₑ) u ≤ D := fun u => tailQuantile_le_of_ae_le (.of_forall fun x => by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hgB x)) u
  have hQθ : ∫⁻ u in Ioo 0 1, tailQuantile P (fun x => ‖g x‖ₑ) u ^ ℓ ≤ 2 ^ ℓ * θ := by
    have e1 : ∀ f : 𝒳 → ℝ, Measurable f → ∫⁻ x, ‖f x‖ₑ ^ ℓ ∂P = eLpNorm f (ENNReal.ofReal ℓ) P ^ ℓ := fun f hf => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hℓ0) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
        ENNReal.toReal_ofReal hℓ0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hℓ0.ne', ENNReal.rpow_one]
    have e2 : ∫⁻ u in Ioo 0 1, tailQuantile P (fun x => ‖g x‖ₑ) u ^ ℓ = ∫⁻ x, ‖g x‖ₑ ^ ℓ ∂P := by
      rw [← lintegral_tailQuantile_of_measure_univ_le (a := 1) (by simp) (hgm.eNorm.pow_const ℓ).aemeasurable]
      exact lintegral_congr fun u => (tailQuantile_rpow (μ := P) (fun x => ‖g x‖ₑ) hℓ0 u).symm
    have h1ℓ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ℓ := by simpa using hℓ
    have e3 : ‖∫ y, h y ∂P‖ₑ ≤ eLpNorm h (ENNReal.ofReal ℓ) P :=
      (eNorm_integral_le_lintegral_eNorm h).trans (lintegral_eNorm_le_eLpNorm_one.trans
        (eLpNorm_le_eLpNorm_of_exponent_le h1ℓ))
    rw [e2, e1 g hgm, hθ, e1 h hh, ← ENNReal.mul_rpow_of_nonneg _ _ hℓ0.le]
    refine ENNReal.rpow_le_rpow ?_ hℓ0.le
    calc eLpNorm g (ENNReal.ofReal ℓ) P ≤ eLpNorm h (ENNReal.ofReal ℓ) P +
          eLpNorm (fun _ : 𝒳 => ∫ y, h y ∂P) (ENNReal.ofReal ℓ) P := eLpNorm_sub_le h1ℓ
      _ ≤ eLpNorm h (ENNReal.ofReal ℓ) P + eLpNorm h (ENNReal.ofReal ℓ) P := by
          gcongr
          rw [eLpNorm_const _ (by simpa using hℓ0) (IsProbabilityMeasure.ne_zero P)]
          simpa using e3
      _ = _ := (two_mul _).symm
  -- the level
  set m := max (θ ^ (1 / (2 * s))) (ENNReal.ofReal (√n)⁻¹) with hm
  have hθm : θ ^ (1 / s) ≤ m ^ 2 := by
    calc θ ^ (1 / s) = (θ ^ (1 / (2 * s))) ^ 2 := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; push_cast; field_simp
      _ ≤ m ^ 2 := by gcongr; exact le_max_left _ _
  set R := ENNReal.ofReal √(n : ℝ) with hR
  have hR2 : (n : ℝ≥0∞) = R ^ 2 := by
    rw [hR, ← ENNReal.ofReal_pow hsn.le, Real.sq_sqrt hn0.le, ENNReal.ofReal_natCast]
  have hRm : 1 ≤ R * m := by
    calc (1 : ℝ≥0∞) = R * ENNReal.ofReal (√n)⁻¹ := by
          rw [hR, ← ENNReal.ofReal_mul hsn.le, mul_inv_cancel₀ hsn.ne', ENNReal.ofReal_one]
      _ ≤ R * m := by gcongr; exact le_max_right _ _
  have hbd : ∀ v w : ℝ, 0 ≤ v → v ≤ p - 1 → 2 ≤ w → D ^ (w - ℓ / s) ≤ D ^ (2 - ℓ / s) + D ^ (p - ℓ / s) →
      n * ∫⁻ u in Ioo 0 1, mixingLength a u ^ v * tailQuantile P (fun x => ‖g x‖ₑ) u ^ w ≤ K₀ * (R * m) ^ 2 := by
    intro v w hv hv1 hw hDw
    calc n * ∫⁻ u in Ioo 0 1, mixingLength a u ^ v * tailQuantile P (fun x => ‖g x‖ₑ) u ^ w
        ≤ n * (D ^ (w - ℓ / s) * (I * (2 ^ ℓ * θ) ^ (1 / s))) := by gcongr; exact hq _ hQm hQD θ hQθ v w hv hv1 hw
      _ ≤ R ^ 2 * ((D ^ (2 - ℓ / s) + D ^ (p - ℓ / s)) * (I * ((2 ^ ℓ) ^ (1 / s) * m ^ 2))) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hR2]
          gcongr
      _ = _ := by rw [hK₀]; ring
  have h1 := hbd 1 2 zero_le_one (by linarith) le_rfl le_self_add
  have h2 := hbd (p - 1) p (by linarith) le_rfl hp le_add_self
  simp only [ENNReal.rpow_one, ENNReal.rpow_two] at h1
  have hfin : ∫⁻ ω, ‖centeredSum μ X n h ω‖ₑ ^ p ∂μ ≤ (C₁ * K₀ ^ (p / 2) + C₂ * K₀) * (R * m) ^ p := by
    calc ∫⁻ ω, ‖centeredSum μ X n h ω‖ₑ ^ p ∂μ ≤ ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, Y i ω‖ₑ ^ p ∂μ :=
          lintegral_mono fun ω => by
            rw [hsum]; exact le_iSup₂ (f := fun k (_ : k ≤ n) => ‖∑ i ∈ Finset.range k, Y i ω‖ₑ ^ p) n le_rfl
      _ ≤ C₁ * (K₀ * (R * m) ^ 2) ^ (p / 2) + C₂ * (K₀ * (R * m) ^ 2) := by
          refine hmom.trans (add_le_add ?_ ?_)
          · gcongr
          · gcongr
      _ ≤ C₁ * (K₀ ^ (p / 2) * (R * m) ^ p) + C₂ * (K₀ * (R * m) ^ p) := by
          refine add_le_add (le_of_eq ?_) ?_
          · rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            congr 3; push_cast; ring
          · gcongr
            rw [← ENNReal.rpow_two]
            exact ENNReal.rpow_le_rpow_of_exponent_le hRm hp
      _ = _ := by ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
    (measurable_centeredSum hX.measurable n hh).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow hfin (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul (R * m), mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one]
  ring

/-- **The Donsker theorem for uniformly bounded classes and strongly mixing sequences.** For some `p ≥ 2`, `s > 1`, and
`1 ≤ ℓ < 2 s`, the rates satisfy `∑ₖ k ^ ((p - 1) s / (s - 1) - 1) a k < ∞`, and the numbers `N` of `L_ℓ` brackets of size
`2 ^ (-2 s k / ℓ)` satisfy `∑ₖ 2 ^ (-k) N ^ (1 / p) < ∞`. The case `ℓ = 2` has the brackets of Andrews and Pollard (1994). For
indicator functions, all `ℓ` give the same condition. -/
theorem exists_weakConv_empProcLInfOf_of_isStronglyMixing (hX : IsStronglyMixing μ 𝒢 ℱ X a)
    (hst : IsPairwiseStationary μ X) (hne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) {B : ℝ} (hB : 0 < B)
    (hFB : ∀ f ∈ F, ∀ x, |f x| ≤ B) {p s ℓ : ℝ} (hp : 2 ≤ p) (hs : 1 < s) (hℓ : 1 ≤ ℓ) (hℓs : ℓ < 2 * s)
    (ha : Summable fun k : ℕ => ((k : ℝ) + 1) ^ ((p - 1) * (s / (s - 1)) - 1) * a k)
    {N : ℕ → ℕ} (hN : ∀ k : ℕ, lpBracketingNumber (μ.map (X 0)) (ENNReal.ofReal ℓ)
      (ENNReal.ofReal (((1 / 2) ^ k) ^ (2 * s / ℓ))) F ≤ N k)
    (hsum : Summable fun k : ℕ => (N k : ℝ) ^ (1 / p) * (1 / 2) ^ k) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → F), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  classical
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  set P := μ.map (X 0) with hP
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have ha0 : ∀ k, 0 ≤ a k := fun k => (hX.mixing 0 k).nonneg
  -- brackets
  have hcov : ∀ k, ∃ b : Fin (lpBracketingNumber P (ENNReal.ofReal ℓ)
        (ENNReal.ofReal (((1 / 2) ^ k) ^ (2 * s / ℓ))) F).toNat → (𝒳 → ℝ) × (𝒳 → ℝ),
      IsBracketCover (LpAdmissible P (ENNReal.ofReal ℓ)) (lpBracketSize P (ENNReal.ofReal ℓ))
        (ENNReal.ofReal (((1 / 2) ^ k) ^ (2 * s / ℓ))) F b := fun k =>
    exists_cover_of_bracketingNumber_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hN k))
  choose b hb using hcov
  let C : BracketChain F := ⟨_, fun k i x => clip B ((b k i).1 x), fun k i x => clip B ((b k i).2 x), fun k f hf => by
    obtain ⟨i, h1, h2⟩ := (hb k).2 f hf
    exact ⟨i, fun x => by rw [← clip_eq (hFB f hf x)]; exact monotone_clip B (h1 x),
      fun x => by rw [← clip_eq (hFB f hf x)]; exact monotone_clip B (h2 x)⟩⟩
  have hCm : ∀ k j, Measurable (C.l k j) ∧ Measurable (C.u k j) := fun k j =>
    ⟨(measurable_clip B).comp ((hb k).1 j).1.1, (measurable_clip B).comp ((hb k).1 j).1.2.1⟩
  have hCB : ∀ k j x, |(C.u k j - C.l k j) x| ≤ 2 * B := fun k j x => abs_clip_sub_clip_le hB.le _ _
  have hCw : ∀ k j, ∫⁻ x, ‖(C.u k j - C.l k j) x‖ₑ ^ ℓ ∂P ≤ ENNReal.ofReal (((1 / 2) ^ k) ^ (2 * s)) := fun k j => by
    have h0 : eLpNorm ((b k j).2 - (b k j).1) (ENNReal.ofReal ℓ) P ≤ ENNReal.ofReal (((1 / 2) ^ k) ^ (2 * s / ℓ)) :=
      ((hb k).1 j).2.2.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hℓ0) ENNReal.ofReal_ne_top
      (((hb k).1 j).1.2.1.sub ((hb k).1 j).1.1).aestronglyMeasurable, ENNReal.toReal_ofReal hℓ0.le] at h0
    have h2 := ENNReal.rpow_le_rpow h0 hℓ0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hℓ0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hℓ0.le, ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ hℓ0.ne'] at h2
    refine le_trans (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hℓ0.le) h2
    have h1 := ((hb k).1 j).2.1 x
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    change |clip B ((b k j).2 x) - clip B ((b k j).1 x)| ≤ |(b k j).2 x - (b k j).1 x|
    rw [abs_of_nonneg (sub_nonneg.2 (monotone_clip B h1)), abs_of_nonneg (sub_nonneg.2 h1)]
    exact clip_sub_clip_le B h1
  -- the size of functions
  let d : (𝒳 → ℝ) → ℝ≥0∞ := fun h =>
    if ∀ x, |h x| ≤ 2 * B then (∫⁻ x, ‖h x‖ₑ ^ ℓ ∂P) ^ (1 / (2 * s)) else ∞
  have hdB : ∀ h : 𝒳 → ℝ, (∀ x, |h x| ≤ 2 * B) → d h = (∫⁻ x, ‖h x‖ₑ ^ ℓ ∂P) ^ (1 / (2 * s)) := fun h hh =>
    ite_eq_left hh
  have hdt : ∀ h : 𝒳 → ℝ, (¬ ∀ x, |h x| ≤ 2 * B) → d h = ∞ := fun h hh => ite_eq_right hh
  obtain ⟨K, hK, hmom⟩ : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ K ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : 𝒳 → ℝ, Measurable h →
      (∀ x, |h x| ≤ 2 * B) → eLpNorm (centeredSum μ X n h) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal √n *
        (K * max ((∫⁻ x, ‖h x‖ₑ ^ ℓ ∂P) ^ (1 / (2 * s))) (ENNReal.ofReal (√n)⁻¹)) := by
    obtain ⟨K, hK, hmom⟩ := exists_eLpNorm_centeredSum_le hX hst.map_eq hp hs hℓ hℓs ha (2 * B)
    exact ⟨K + 1, by simpa using hK, by simp, fun n hn h hh hhB => (hmom n hn h hh hhB).trans (by gcongr; exact le_self_add)⟩
  obtain ⟨hK0, hmom⟩ := hmom
  have hbound : ∀ f ∈ F, betaNormSq P (fun k => 2 * a k) f ≠ ∞ := fun f hf => by
    -- the rates are summable
    have hs1 : 0 < s - 1 := by linarith
    have hs2 : 1 ≤ s / (s - 1) := by rw [le_div_iff₀ hs1]; linarith
    have ha1 : Summable a := Summable.of_nonneg_of_le ha0 (fun k => le_mul_of_one_le_left (ha0 k)
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by nlinarith))) ha
    obtain ⟨C', -, hC'⟩ := betaNorm_le_mul_eLpNorm_top (𝒳 := 𝒳) (b := fun k => 2 * a k)
      (fun k => mul_nonneg zero_le_two (ha0 k)) (ha1.mul_left 2)
    have h1 : betaNorm P (fun k => 2 * a k) f ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (MemLp.of_bound (hFm f hf).aestronglyMeasurable B (.of_forall (hFB f hf))).eLpNorm_ne_top) (hC' P f (hFm f hf))
    exact fun h => h1 (by rw [betaNorm, h, ENNReal.top_rpow_of_pos (by norm_num)])
  have hX' : IsStronglyMixing μ 𝒢 ℱ X fun k => 2 * a k / 2 := by
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using hX
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine exists_weakConv_empProcLInfOf_of_moment (d := d) hX.measurable hst.map_eq hne hFm
    (fun f hf => Integrable.of_bound (hFm f hf).aestronglyMeasurable B (.of_forall (hFB f hf)))
    (fun k φ => multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)))
    (fun k φ => tendstoInDistribution_empProc_of_isStronglyMixing hX' hst (fun j => hFm _ (φ j).2)
      fun j => hbound _ (φ j).2) C hCm (fun k j => Integrable.of_bound ((hCm k j).2.sub (hCm k j).1).aestronglyMeasurable
      (2 * B) (.of_forall (hCB k j))) (fun g h hgh => ?_) (fun k j => ?_) (show 1 ≤ p by linarith) ?_ hK
    (r := fun n => (√(n : ℝ))⁻¹) (ε := fun n => 2 ^ (2 * s / ℓ) * (√(n : ℝ)) ^ (-(2 * s / ℓ - 1))) ?_
    (tendsto_inv_atTop_zero.comp hsq) ?_ ?_ ?_
  · by_cases hh : ∀ x, |h x| ≤ 2 * B
    · rw [hdB h hh, hdB g fun x => (hgh x).trans (hh x)]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hℓ0.le) (by positivity)
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hgh x)
    · rw [hdt h hh]; exact le_top
  · rw [hdB _ (hCB k j)]
    refine (ENNReal.rpow_le_rpow (hCw k j) (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity), Real.rpow_one]
  · refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun k => ?_)
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
      ENNReal.ofReal_natCast]
    gcongr
    exact ENat.toNat_le_of_le_natCast (hN k)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · simpa using ((tendsto_rpow_neg_atTop (show 0 < 2 * s / ℓ - 1 by rw [sub_pos, one_lt_div hℓ0]; exact hℓs)).comp hsq).const_mul (2 ^ (2 * s / ℓ))
  · filter_upwards [eventually_ge_atTop 1] with n hn h hh
    by_cases hhB : ∀ x, |h x| ≤ 2 * B
    · rw [hdB h hhB]; exact hmom n hn h hh hhB
    · rw [hdt h hhB, max_eq_left le_top]
      rw [ENNReal.mul_top hK0, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))).ne']
      exact le_top
  · filter_upwards [eventually_ge_atTop 1] with n hn h hh hdh
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have hhB : ∀ x, |h x| ≤ 2 * B := by
      by_contra hhB
      rw [hdt h hhB] at hdh
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hdh)
    rw [hdB h hhB] at hdh
    have h1 := ENNReal.rpow_le_rpow hdh (show 0 ≤ 2 * s / ℓ by positivity)
    rw [← ENNReal.rpow_mul, show 1 / (2 * s) * (2 * s / ℓ) = 1 / ℓ by field_simp,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h1
    have h1' : ∫⁻ x, ‖h x‖ₑ ∂P ≤ (∫⁻ x, ‖h x‖ₑ ^ ℓ ∂P) ^ (1 / ℓ) := by
      have := lintegral_eNorm_le_eLpNorm_one.trans
        (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := h) (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal ℓ by simpa using hℓ))
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hℓ0) ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
        ENNReal.toReal_ofReal hℓ0.le] at this
    replace h1 := h1'.trans h1
    rw [← ENNReal.ofReal_natCast]
    refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hn0.le, ← ENNReal.ofReal_mul hsn.le]
    congr 1
    rw [Real.mul_rpow zero_le_two (inv_nonneg.2 hsn.le), Real.inv_rpow hsn.le, neg_sub, Real.rpow_sub hsn,
      Real.rpow_one]
    have : (n : ℝ) = √n * √n := (Real.mul_self_sqrt hn0.le).symm
    have h2 := Real.rpow_pos_of_pos hsn (2 * s / ℓ)
    field_simp
    nlinarith [this]

/-- **The Donsker theorem for strongly mixing sequences and uniformly bounded classes with polynomial bracketing
numbers**: at most `(A / ε ^ w + 2) ^ m` brackets of `L_ℓ` size `ε`, and `∑ₖ k ^ ((p - 1) s / (s - 1) - 1) a k < ∞` for some
`s > 1` with `2 s > ℓ`, and `p > 2 s w m / ℓ` with `p ≥ 2`. -/
theorem exists_weakConv_empProcLInfOf_of_isStronglyMixing_polynomial (hX : IsStronglyMixing μ 𝒢 ℱ X a)
    (hst : IsPairwiseStationary μ X) (hne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) {B : ℝ} (hB : 0 < B)
    (hFB : ∀ f ∈ F, ∀ x, |f x| ≤ B) {A w ℓ : ℝ} (hA : 0 ≤ A) (hw : 0 ≤ w) (hℓ : 1 ≤ ℓ)
    {m : ℕ} (hN : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → lpBracketingNumber (μ.map (X 0)) (ENNReal.ofReal ℓ) (ENNReal.ofReal ε) F ≤
      ((⌈A / ε ^ w⌉₊ + 1) ^ m : ℕ))
    {p s : ℝ} (hp : 2 ≤ p) (hs : 1 < s) (hℓs : ℓ < 2 * s) (hpw : 2 * s * w * m / ℓ < p)
    (ha : Summable fun k : ℕ => ((k : ℝ) + 1) ^ ((p - 1) * (s / (s - 1)) - 1) * a k) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → F), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  refine exists_weakConv_empProcLInfOf_of_isStronglyMixing hX hst hne hFm hB hFB hp hs hℓ hℓs ha
    (N := fun k => (⌈A / (((1 / 2 : ℝ) ^ k) ^ (2 * s / ℓ)) ^ w⌉₊ + 1) ^ m) (fun k => hN _ (by positivity)
      (Real.rpow_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity))) ?_
  -- a geometric series
  set t : ℝ := 2 * s / ℓ * w with ht
  have ht0 : 0 ≤ t := by positivity
  set ρ : ℝ := (2 : ℝ) ^ (t * m / p - 1) with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
    rw [sub_neg, div_lt_one hp0, ht]; refine lt_of_eq_of_lt ?_ hpw; ring)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by positivity) hρ1).mul_left ((A + 2) ^ (m / p)))
  have e1 : (((1 / 2 : ℝ) ^ k) ^ (2 * s / ℓ)) ^ w = ((2 : ℝ) ^ (t * k))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), one_div,
      Real.inv_rpow zero_le_two]
    congr 2; rw [ht]; ring
  have h1 : (1 : ℝ) ≤ 2 ^ (t * k) := Real.one_le_rpow one_le_two (by positivity)
  have h2 : ((⌈A / (((1 / 2 : ℝ) ^ k) ^ (2 * s / ℓ)) ^ w⌉₊ : ℝ) + 1) ≤ (A + 2) * 2 ^ (t * k) := by
    rw [e1, div_inv_eq_mul]
    have := (Nat.ceil_lt_add_one (show 0 ≤ A * 2 ^ (t * k) by positivity)).le
    nlinarith
  push_cast
  calc (((⌈A / (((1 / 2 : ℝ) ^ k) ^ (2 * s / ℓ)) ^ w⌉₊ : ℝ) + 1) ^ m) ^ (1 / p) * (1 / 2) ^ k
      ≤ (((A + 2) * 2 ^ (t * k)) ^ m) ^ (1 / p) * (1 / 2) ^ k := by gcongr
    _ = (A + 2) ^ (m / p) * ρ ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div, Real.mul_rpow (by positivity) (by positivity),
          mul_assoc, hρ, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast (1 / 2), one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_add two_pos]
        congr 2; ring

end DependentEmpiricalProcess
