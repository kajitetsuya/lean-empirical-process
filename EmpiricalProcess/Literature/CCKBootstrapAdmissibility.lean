/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKSourceBootstrap

/-!
# Original complexity conditions for CCK bootstrap couplings

The numerical absorption in CCK (2016), Theorems 2.2--2.3, p. 3637,
uses the source complexity rather than a constant multiple of it. Fixed
net constants may enlarge the radius without strengthening the sample
condition. Actual data and bootstrap joint laws are retained.
-/

namespace EmpiricalProcess.CCKBootstrapAdmissibility

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CCKModuli
  CCKPopulationNet CCKPopulationModulus CCKBootstrapRates CCKSigmaCoupling
  CCKBootstrap CCKEmpiricalBootstrap CCKEmpiricalBootstrapCoupling
  SupremumGaussianApprox CCKEnvelopeEfronRates CCKEnvelopeEfronExact CCKEnvelopeRates
  CCKEfronPaper CCKMultiplierCoupling CCKJointApproximation CCKSourceInputs
  CCKGaussianLaws GaussianComparison
open scoped ENNReal NNReal Matrix unitInterval

private lemma cube_root_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3⁻¹ : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem efronTailRate_scale {b sig L K C γ q : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (hsig : 0 ≤ sig) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hC : 1 ≤ C) (hLK : L ≤ C * K) (hγ : 0 < γ) :
    efronTailRate b sig L γ q n ≤ C ^ 2 * efronTailRate b sig K γ q n := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCs : 1 ≤ √C := Real.one_le_sqrt.2 hC
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hCsC : √C ≤ C := Real.sqrt_le_iff.2 ⟨hC0, by nlinarith⟩
  have hCsq : √C * √C = C := Real.mul_self_sqrt hC0
  have hKL : √L ≤ √C * √K := by
    calc √L ≤ √(C * K) := Real.sqrt_le_sqrt hLK
      _ = √C * √K := Real.sqrt_mul hC0 _
  have hLroot : L * √L ≤ C * √C * (K * √K) := by
    have h := mul_le_mul hLK hKL (Real.sqrt_nonneg _) (mul_nonneg hC0 hK)
    convert h using 1 ; ring
  have hL2 : L ^ 2 ≤ C ^ 2 * K ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hL hLK 2
  have hLn : √(L / (n : ℝ)) ≤ √C * √(K / (n : ℝ)) := by
    calc √(L / (n : ℝ)) ≤ √(C * (K / (n : ℝ))) :=
          Real.sqrt_le_sqrt (by simpa only [mul_div_assoc] using
            div_le_div_of_nonneg_right hLK (Nat.cast_nonneg n))
      _ = √C * √(K / (n : ℝ)) := Real.sqrt_mul hC0 _
  let M := envLevel b γ q n
  have hM : 0 ≤ M := by dsimp [M, envLevel]; positivity
  have h1 : M * L / √((n : ℝ) * γ) ≤ C ^ 2 * (M * K / √((n : ℝ) * γ)) := by
    have h := mul_le_mul_of_nonneg_left hLK hM
    have h' := div_le_div_of_nonneg_right h (Real.sqrt_nonneg ((n : ℝ) * γ))
    calc M * L / √((n : ℝ) * γ) ≤ C * (M * K / √((n : ℝ) * γ)) := by
          convert h' using 1 ; ring
      _ ≤ C ^ 2 * (M * K / √((n : ℝ) * γ)) :=
          mul_le_mul_of_nonneg_right hCC (by positivity)
  have h2in : sig * b * L * √(L / (n : ℝ)) / γ ≤
      C ^ 2 * (sig * b * K * √(K / (n : ℝ)) / γ) := by
    have h := mul_le_mul hLK hLn (Real.sqrt_nonneg _) (mul_nonneg hC0 hK)
    have h' : L * √(L / (n : ℝ)) ≤ C ^ 2 * (K * √(K / (n : ℝ))) := by
      calc L * √(L / (n : ℝ)) ≤ C * √C * (K * √(K / (n : ℝ))) := by
            convert h using 1 ; ring
        _ ≤ C ^ 2 * (K * √(K / (n : ℝ))) := by
            gcongr
            nlinarith
    have h'' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h' (mul_nonneg hsig hb)) hγ.le
    convert h'' using 1 <;> ring
  have h2 : √(sig * b * L * √(L / (n : ℝ)) / γ) ≤
      C ^ 2 * √(sig * b * K * √(K / (n : ℝ)) / γ) := by
    calc _ ≤ √(C ^ 2 * (sig * b * K * √(K / (n : ℝ)) / γ)) :=
          Real.sqrt_le_sqrt h2in
      _ = C * √(sig * b * K * √(K / (n : ℝ)) / γ) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCC (Real.sqrt_nonneg _)
  let X := sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ))
  let Y := sig ^ 2 * b * K ^ 2 / (γ * √(n : ℝ))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hXY : X ≤ C ^ 2 * Y := by
    dsimp [X, Y]
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ sig ^ 2 * b))
      (by positivity : 0 ≤ γ * √(n : ℝ))
    convert h using 1 ; ring
  have h3 : X ^ (3⁻¹ : ℝ) ≤ C ^ 2 * Y ^ (3⁻¹ : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [mul_pow, cube_root_cube hX, cube_root_cube hY]
    have hC6 : C ^ 2 ≤ (C ^ 2) ^ 3 := by nlinarith [sq_nonneg (C ^ 2 - 1)]
    exact hXY.trans (mul_le_mul_of_nonneg_right hC6 hY)
  let V := sig ^ 2 + sig * b * √(K / (n : ℝ)) + M ^ 2 * K / n
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hVL : sig ^ 2 + sig * b * √(L / (n : ℝ)) + M ^ 2 * L / n ≤ C * V := by
    have h0 := mul_le_mul_of_nonneg_right hC (sq_nonneg sig)
    have hmid : sig * b * √(L / (n : ℝ)) ≤ C * (sig * b * √(K / (n : ℝ))) := by
      have h := mul_le_mul_of_nonneg_left hLn (mul_nonneg hsig hb)
      calc _ ≤ √C * (sig * b * √(K / (n : ℝ))) := by
            convert h using 1 ; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCsC (by positivity)
    have hlast := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLK (sq_nonneg M)) (Nat.cast_nonneg n)
    have hlast' : M ^ 2 * L / n ≤ C * (M ^ 2 * K / n) := by
      convert hlast using 1 ; ring
    dsimp [V]
    nlinarith
  have h4 : efronTailGaussRate b sig L γ q n ≤
      C ^ 2 * efronTailGaussRate b sig K γ q n := by
    have hs : √(sig ^ 2 + sig * b * √(L / (n : ℝ)) + M ^ 2 * L / n) ≤ √C * √V := by
      calc _ ≤ √(C * V) := Real.sqrt_le_sqrt hVL
        _ = _ := Real.sqrt_mul hC0 _
    have hw := div_le_div_of_nonneg_right hLroot (Real.sqrt_nonneg (n : ℝ))
    have hprod := mul_le_mul hs hw (by positivity)
      (mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg V))
    unfold efronTailGaussRate
    change √(sig ^ 2 + sig * b * √(L / (n : ℝ)) + M ^ 2 * L / n) *
      (L * √L / √(n : ℝ)) ≤ C ^ 2 * (√V * (K * √K / √(n : ℝ)))
    calc _ ≤ (√C * √V) * (C * √C * (K * √K) / √(n : ℝ)) := hprod
      _ = _ := by
          calc _ = C * (√C * √C) * (√V * (K * √K / √(n : ℝ))) := by ring
            _ = _ := by rw [hCsq]; ring
  unfold efronTailRate envMultRate
  change M * L / √((n : ℝ) * γ) + √(sig * b * L * √(L / (n : ℝ)) / γ) +
    X ^ (3⁻¹ : ℝ) + efronTailGaussRate b sig L γ q n ≤ _
  nlinarith

private theorem small_sample_of_source_cube {K C : ℝ} {n : ℕ}
    (hK : 0 < K) (hC : 1 ≤ C) (hKn : K ^ 3 ≤ n) (hn : (n : ℝ) < C * K) :
    (n : ℝ) < C ^ 2 := by
  have hK2 : K ^ 2 < C := by
    by_contra h
    push Not at h
    have : C * K ≤ K ^ 3 := by nlinarith
    linarith
  have hKC : K < C := by nlinarith
  nlinarith


section Repair

variable {Ω A : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

private theorem exists_good_modification (Y : Ω → A) (P : A → Prop)
    (hP : ∀ᵐ ω ∂Q, P (Y ω)) :
    ∃ Y' : Ω → A, (∀ ω, P (Y' ω)) ∧ Y' =ᵐ[Q] Y ∧
      ∀ f : A → ℝ, Measurable (fun ω => f (Y ω)) → Measurable (fun ω => f (Y' ω)) := by
  classical
  let bad : Set Ω := {ω | ¬P (Y ω)}
  let N := toMeasurable Q bad
  have hN : Q N = 0 := by
    rw [show Q N = Q bad from measure_toMeasurable bad]
    exact hP
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  obtain ⟨ω0, hω0⟩ := hP.exists
  let Y' : Ω → A := fun ω => if ω ∈ N then Y ω0 else Y ω
  refine ⟨Y', ?_, ?_, ?_⟩
  · intro ω
    by_cases hω : ω ∈ N
    · simpa only [Y', ite_eq_left hω] using hω0
    · have hg : P (Y ω) := by
        by_contra hc
        exact hω (subset_toMeasurable Q bad hc)
      simpa only [Y', ite_eq_right hω] using hg
  · apply (ae_iff).2
    apply measure_mono_null (t := N) ?_ hN
    intro ω hω
    by_contra hn
    exact hω (by simp only [Y', ite_eq_right hn])
  · intro f hf
    have hi : Measurable fun ω => if ω ∈ N then f (Y ω0) else f (Y ω) :=
      Measurable.ite hNm measurable_const hf
    convert hi using 1
    funext ω
    by_cases hω : ω ∈ N <;> simp [Y', hω]

end Repair

section NetRepair

variable {Ω T : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {p : ℕ} {G : Ω → T → ℝ} {D : Ω → ℝ} {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p}

private theorem prepare_gaussian_net
    (hG : IsGaussianProcess (fun j ω => G ω (τ j)) Q)
    (h0 : ∀ j, ∫ ω, G ω (τ j) ∂Q = 0)
    (hZ : AEMeasurable (fun ω => shiftedSup c (G ω)) Q)
    (hD : ∀ᵐ ω ∂Q, ∀ t, |G ω t - G ω (τ (pr t))| ≤ D ω) :
    ∃ (B : Matrix (Fin p) (Fin p) ℝ) (G' : Ω → T → ℝ) (D' : Ω → ℝ),
      (∀ j k, (B * B.transpose) j k = cov[fun ω => G ω (τ j), fun ω => G ω (τ k); Q]) ∧
      AEMeasurable (fun ω j => G' ω (τ j)) Q ∧
      Q.map (fun ω j => G' ω (τ j)) = (gaussPi (Fin p)).map (B *ᵥ ·) ∧
      AEMeasurable (fun ω => shiftedSup c (G' ω)) Q ∧
      (∀ ω t, |G' ω t - G' ω (τ (pr t))| ≤ D' ω) ∧
      Q.map (fun ω => shiftedSup c (G' ω)) = Q.map (fun ω => shiftedSup c (G ω)) ∧
      D' =ᵐ[Q] D := by
  obtain ⟨B, hB, hlaw⟩ := exists_gaussPi_factor hG h0
  obtain ⟨Y, hY, hEq, _⟩ := exists_good_modification (fun ω => (G ω, D ω))
    (fun y : (T → ℝ) × ℝ => ∀ t, |y.1 t - y.1 (τ (pr t))| ≤ y.2) hD
  let G' : Ω → T → ℝ := fun ω => (Y ω).1
  let D' : Ω → ℝ := fun ω => (Y ω).2
  have hGeq : G' =ᵐ[Q] G := hEq.fun_comp Prod.fst
  have hDeq : D' =ᵐ[Q] D := hEq.fun_comp Prod.snd
  have hneteq : (fun ω j => G' ω (τ j)) =ᵐ[Q] (fun ω j => G ω (τ j)) := by
    filter_upwards [hGeq] with ω hω
    exact funext fun j => congrFun hω (τ j)
  have hsupeq : (fun ω => shiftedSup c (G' ω)) =ᵐ[Q] (fun ω => shiftedSup c (G ω)) :=
    hGeq.fun_comp (shiftedSup c)
  have hm : AEMeasurable (fun ω j => G ω (τ j)) Q :=
    AEMeasurable.of_eval fun j => hG.aemeasurable j
  refine ⟨B, G', D', hB, hm.congr hneteq.symm,
    (Measure.map_congr hneteq).trans hlaw, hZ.congr hsupeq.symm, ?_,
    Measure.map_congr hsupeq, hDeq⟩
  exact hY

end NetRepair

universe u w

section FixedNet

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {T : Type w} [Countable T] {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ]
  {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem exists_efron_fixedNet_source_cube [NeZero n] [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (K C : ℝ) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hLK : rateComplexity p n A v ≤ C * K) (hKn : K ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | 4 * ε + r₂
          + 2 * C ^ 2 * efronTailRateConst.{w} * cckDelta3 b sig K γ q n
          < |efronSupMap c f ω.1 - W ω|}
        ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + (10 + (etaConst * C) ^ 2) / n
          + ρ₂ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ rateComplexity p n A v :=
    zero_le_one.trans (one_le_rateComplexity (zero_le_one.trans hA) hv)
  have hR := efronTailRate_scale (q := q) (n := n) hb.le hsig hL (zero_le_one.trans hK) hC hLK hγ
  have hR' := efronTailRate_le_two_mul_cckDelta3 hsig hsigb hK hγ hγ1
    (by linarith : 0 < q) hn hKn
  have hR'' : efronTailRate b sig (rateComplexity p n A v) γ q n ≤
      2 * C ^ 2 * cckDelta3 b sig K γ q n := by
    have h := mul_le_mul_of_nonneg_left hR' (sq_nonneg C)
    nlinarith
  have hη : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hρ : 0 ≤ ρ₂ := measureReal_nonneg.trans hρ₂
  have hprob : 0 ≤ 4 + CCKNonnegSums.nonnegDevConst 1 (q / 3) := by
    have h := CCKNonnegSums.four_le_nonnegDevConst (η := 1) (s := q / 3)
      one_pos (by linarith)
    linarith
  by_cases hnL : etaConst * rateComplexity p n A v ≤ n
  · obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_envelope_tailRate
      hfm hFm hF0 hfF hF2 hq hb hFq hmq hsig hsigb hf2 hf3 hf4i hf4
      hA hv hVC hc B hB hGm hGlaw hZ hD' hr₂ hρ₂ hnet hnL hγ hγ1
    refine ⟨W, hW, hlaw, (measureReal_mono ?_).trans (hbad.trans ?_)⟩
    · intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have h := mul_le_mul_of_nonneg_left hR'' efronTailRateConst_nonneg.{w}
      nlinarith
    · have h : (10 : ℝ) / n ≤ (10 + (etaConst * C) ^ 2) / n := by
        gcongr
        nlinarith [sq_nonneg (etaConst * C)]
      linarith
  · have : IsProbabilityMeasure (Q.map fun ω => shiftedSup c (G ω)) :=
      (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
    obtain ⟨W, hW, hlaw⟩ := exists_efron_indep_of_law (μ := μ) (n := n)
      (Q.map fun ω => shiftedSup c (G ω))
    refine ⟨W, hW, hlaw, measureReal_le_one.trans ?_⟩
    have he : 1 ≤ etaConst * C := by
      calc 1 ≤ etaConst := one_le_etaConst
        _ = etaConst * 1 := (mul_one _).symm
        _ ≤ etaConst * C := mul_le_mul_of_nonneg_left hC
          (zero_le_one.trans one_le_etaConst)
    have hsmall := small_sample_of_source_cube (lt_of_lt_of_le one_pos hK) he hKn
      (lt_of_lt_of_le (lt_of_not_ge hnL)
        (by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hLK (zero_le_one.trans one_le_etaConst)))
    have h1 : 1 ≤ (10 + (etaConst * C) ^ 2) / n := by
      rw [le_div_iff₀ hn0]
      linarith
    have hγ0 := mul_nonneg hprob hγ.le
    linarith

private theorem exists_efron_gaussian_source_cube [NeZero n] [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    {G : Ω' → T → ℝ}
    (hGN : IsGaussianProcess (fun j ω' => G ω' (τ j)) Q)
    (hG0 : ∀ j, ∫ ω', G ω' (τ j) ∂Q = 0)
    (hGcov : ∀ j k, cov[fun ω' => G ω' (τ j), fun ω' => G ω' (τ k); Q] =
      ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ᵐ ω' ∂Q, ∀ t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (K C : ℝ) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hLK : rateComplexity p n A v ≤ C * K) (hKn : K ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | 4 * ε + r₂
          + 2 * C ^ 2 * efronTailRateConst.{w} * cckDelta3 b sig K γ q n
          < |efronSupMap c f ω.1 - W ω|}
        ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + (10 + (etaConst * C) ^ 2) / n
          + ρ₂ := by
  obtain ⟨B, Gs, Ds, hBC, hGsm, hGslaw, hZs, hDs, hSupLaw, hDeq⟩ :=
    prepare_gaussian_net hGN hG0 hZ hD'
  have hB : ∀ j k, (B * B.transpose) j k =
      ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ :=
    fun j k => (hBC j k).trans (hGcov j k)
  have hρs : Q.real {ω' | r₂ < Ds ω'} ≤ ρ₂ := by
    refine le_trans (measureReal_congr ?_).le hρ₂
    filter_upwards [hDeq] with ω hω
    simp only [Set.mem_ofPred_eq, hω]
  obtain ⟨W, hW, hlaw, hbad⟩ :=
    exists_efron_fixedNet_source_cube hfm hFm hF0 hfF hF2
      hq hb hFq hmq hsig hsigb hf2 hf3 hf4i hf4 hA hv hVC hc B hB hGsm hGslaw
      hZs hDs hr₂ hρs hnet K C hK hC hLK hKn hγ hγ1
  rw [hSupLaw] at hlaw
  exact ⟨W, hW, hlaw, hbad⟩

end FixedNet


section Variance

variable {S Ω T : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
  {μ : Measure S} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]

private theorem variance_increment_le_of_covariance {f : T → S → ℝ} {G : Ω → T → ℝ}
    (hf : ∀ t, MemLp (f t) 2 μ) (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ) (s t : T) :
    Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ := by
  have hcov' : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] = cov[f s, f t; μ] :=
    fun s t => (hcov s t).trans (covariance_eq_sub (hf s) (hf t)).symm
  have hs := (hG.hasGaussianLaw_eval s).memLp_two
  have ht := (hG.hasGaussianLaw_eval t).memLp_two
  have hGdiff : MemLp (fun ω => G ω s - G ω t) 2 Q := hs.sub ht
  have hFdiff : MemLp (fun x => f s x - f t x) 2 μ := (hf s).sub (hf t)
  have he : cov[fun ω => G ω s - G ω t, fun ω => G ω s - G ω t; Q] =
      cov[fun x => f s x - f t x, fun x => f s x - f t x; μ] := by
    rw [covariance_fun_sub_fun_sub hs ht hs ht,
      covariance_fun_sub_fun_sub (hf s) (hf t) (hf s) (hf t)]
    simp_rw [hcov']
  rw [← covariance_self (X := fun ω => G ω s - G ω t) hGdiff.aemeasurable, he,
    covariance_self (X := fun x => f s x - f t x) hFdiff.aemeasurable,
    variance_eq_sub hFdiff]
  exact sub_le_self _ (sq_nonneg _)

end Variance


private lemma toReal_eLpNorm_two_le_of_integral_rpow_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {F : S → ℝ} (hFm : Measurable F) {q b : ℝ} (hq : 2 ≤ q)
    (hb : 0 ≤ b) (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q) :
    (eLpNorm F 2 μ).toReal ≤ b := by
  have hq0 : 0 < q := by linarith
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hq
  have h1 : eLpNorm F 2 μ ≤ eLpNorm F (ENNReal.ofReal q) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le h2q
  have h2 : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hFm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    have hl : ∫⁻ x, ‖F x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, |F x| ^ q ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFq (Eventually.of_forall fun x => by positivity)]
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
    rw [hl]
    calc ENNReal.ofReal (∫ x, |F x| ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (b ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmq) (by positivity)
      _ = ENNReal.ofReal b := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
            Real.rpow_rpow_inv hb hq0.ne']
  exact ENNReal.toReal_le_of_le_ofReal hb (h1.trans h2)

private theorem cckKn_source_lower {A b sig v : ℝ} {m n : ℕ}
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b) :
    v ≤ cckKn m n A b sig v ∧ Real.log n ≤ cckKn m n A b sig v := by
  let M := max (Real.log n) (Real.log (A * b / sig))
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hb : 0 < b := hsig.trans_le hsigb
  have hlogA : 1 ≤ Real.log A := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hA
  have hlogRatio : 0 ≤ Real.log (b / sig) :=
    Real.log_nonneg ((one_le_div hsig).2 hsigb)
  have he : Real.log (A * b / sig) = Real.log A + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (div_pos hb hsig).ne']
  have hM1 : 1 ≤ M := le_max_of_le_right (by rw [he]; linarith)
  have hM0 : 0 ≤ M := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hVM : v * M ≤ cckKn m n A b sig v := by
    dsimp [M, cckKn]
    exact le_add_of_nonneg_left (Real.log_natCast_nonneg m)
  refine ⟨(le_mul_of_one_le_right hv0 hM1).trans hVM, ?_⟩
  exact (le_max_left _ _).trans ((le_mul_of_one_le_left hM0 hv).trans hVM)

private theorem cckKn_two_A_le {A b sig v : ℝ} {m n : ℕ}
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b) :
    cckKn m n (2 * A) b sig v ≤ 2 * cckKn m n A b sig v := by
  let M := max (Real.log n) (Real.log (A * b / sig))
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hb : 0 < b := hsig.trans_le hsigb
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hv0 : 0 ≤ v := by linarith
  have hKvar := (cckKn_source_lower (m := m) (n := n) hA hv hsig hsigb).1
  have he : Real.log (2 * A * b / sig) = Real.log 2 + Real.log (A * b / sig) := by
    rw [show 2 * A * b / sig = 2 * (A * b / sig) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hm : max (Real.log n) (Real.log 2 + Real.log (A * b / sig)) ≤ Real.log 2 + M := by
    apply max_le
    · have h := le_max_left (Real.log n) (Real.log (A * b / sig))
      change Real.log n ≤ Real.log 2 + max (Real.log n) (Real.log (A * b / sig))
      linarith
    · have hbM : Real.log (A * b / sig) ≤ M :=
        le_max_right (Real.log n) (Real.log (A * b / sig))
      linarith
  have ht := mul_le_mul_of_nonneg_left hm hv0
  have hvlog : v * Real.log 2 ≤ v := mul_le_of_le_one_right hv0 hl21
  dsimp [cckKn]
  rw [he]
  change Real.log m + v * max (Real.log n) (Real.log 2 + Real.log (A * b / sig)) ≤
    2 * (Real.log m + v * M)
  change v ≤ Real.log m + v * M at hKvar
  nlinarith



section CountableSource

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {T : Type w} [Countable T] {n : ℕ} {μ : Measure S} [IsProbabilityMeasure μ]
  {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

private theorem exists_efron_countable_source_cube [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (σc : Fin m → T) {η : ℝ} (hσc : ∀ t, ∃ j, |c t - c (σc j)| ≤ η)
    (K : ℝ) (hK : 1 ≤ K) (hKcomp : cckKn m n A b sig v ≤ 2 * K)
    (hKn : K ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (hGbdd : ∀ᵐ ω' ∂Q, BddAbove (range fun t => |G ω' t|))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q) :
    ∃ (p : ℕ) (τ : Fin p → T) (pr : T → Fin p), 0 < p ∧
      (p : ℝ) ≤ m * (3 * (A * b / sig) * √(n : ℝ)) ^ v ∧
      (∀ t, |c t - c (τ (pr t))| ≤ 2 * η) ∧
      (∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (sig * (√(n : ℝ))⁻¹)) ∧
      rateComplexity p n A v ≤ 34 * cckKn m n A b sig v ∧
      ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
          (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (efronSpace μ n).real {ω | 4 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹)
                * √(cckKn m n A b sig v)
              + 2 * (68 : ℝ) ^ 2 * efronTailRateConst.{w} * cckDelta3 b sig K γ q n
              < |efronSupMap c f ω.1 - W ω|}
            ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + (10 + (etaConst * 68) ^ 2) / n
              + (n : ℝ)⁻¹ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hv0 : 0 ≤ v := by linarith
  have hFb := toReal_eLpNorm_two_le_of_integral_rpow_le hFm (by linarith) hb.le hFq hmq
  obtain ⟨p, τ, pr, hp, hpb, hc, hnet⟩ :=
    exists_cckNet_sigma μ hfm hFm hfF hF2 hA1 hv0 hVC hb hFb hsig hsigb hn σc hσc
  have hm : 0 < m := by
    obtain ⟨t₀⟩ := ‹Nonempty T›
    exact Fin.pos (hσc t₀).choose
  have hL := rateComplexity_sigmaNet_le_cckKn hm hn hA hv hsig hsigb hpb
  have : NeZero p := ⟨hp.ne'⟩
  have hfL2 : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))
  have hGvar : ∀ s t, Var[fun ω' => G ω' s - G ω' t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ :=
    variance_increment_le_of_covariance hfL2 hG hGcov
  have h11 := measureReal_gaussModulus_sigma_gt_cckKn_le μ hfm hFm hfF hF2 hVC
    hA hv hG hG0 hGvar hsig hsigb hFb hn hnet m
  have hD' : ∀ᵐ ω' ∂Q, ∀ t, |G ω' t - G ω' (τ (pr t))| ≤
      ⨆ t, |G ω' t - G ω' (τ (pr t))| := by
    filter_upwards [hGbdd] with ω' hω t
    obtain ⟨M, hM⟩ := hω
    refine le_ciSup (f := fun t => |G ω' t - G ω' (τ (pr t))|) ⟨M + M, ?_⟩ t
    rintro _ ⟨s, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hM ⟨s, rfl⟩) (hM ⟨τ (pr s), rfl⟩))
  have hL0 : 0 ≤ rateComplexity p n A v :=
    le_trans zero_le_one (one_le_rateComplexity (zero_le_one.trans hA1) hv0)
  have hLsrc : rateComplexity p n A v ≤ 68 * K := by linarith
  have hnetb : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤
      ENNReal.ofReal (b * (√(n : ℝ))⁻¹) := fun t => (hnet t).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsigb (by positivity)))
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efron_gaussian_source_cube
    hfm hFm hF0 hfF hF2 hq hb hFq hmq hsig.le hsigb hf2 hf3 hf4i hf4 hA1 hv0 hVC hc
    (hG.comp_right τ) (fun j => hG0 (τ j)) (fun j k => hGcov (τ j) (τ k)) hZ hD'
    (by positivity) h11 hnetb K 68 hK (by norm_num) hLsrc hKn hγ hγ1
  exact ⟨p, τ, pr, hp, hpb, hc, hnet, hL, W, hW, hlaw, hbad⟩

end CountableSource

section SupremumRestriction

variable {S : Type*} [MeasurableSpace S] {T : Type w}

private theorem shiftedSup_eq_subtype [Nonempty T] {D : Set T} {c U : T → ℝ}
    (hb : BddAbove (range fun t => c t + U t))
    (ha : ∀ t, ∃ a : ℕ → D,
      Tendsto (fun k => c (a k) + U (a k)) atTop (𝓝 (c t + U t))) :
    shiftedSup c U = shiftedSup (fun d : D => c d) (fun d : D => U d) := by
  have : Nonempty D := ⟨(ha (Classical.arbitrary T)).choose 0⟩
  have hD : BddAbove (range fun d : D => c d + U d) := hb.mono (by
    rintro _ ⟨d, rfl⟩
    exact mem_range_self d.1)
  unfold shiftedSup
  apply le_antisymm
  · refine ciSup_le fun t => ?_
    obtain ⟨a, ht⟩ := ha t
    exact le_of_tendsto' ht fun k => le_ciSup hD (a k)
  · exact ciSup_le fun d => le_ciSup hb d.1

private theorem abs_shift_le_of_net [Nonempty T] {c : T → ℝ} {m : ℕ}
    (centers : Fin m → T) {η : ℝ} (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η) (t : T) :
    |c t| ≤ (∑ j, |c (centers j)|) + η := by
  obtain ⟨j, hj⟩ := hcenters t
  have hsum : |c (centers j)| ≤ ∑ j, |c (centers j)| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c (centers j))) (Finset.mem_univ j)
  calc |c t| = |(c t - c (centers j)) + c (centers j)| := by congr 1; ring
    _ ≤ |c t - c (centers j)| + |c (centers j)| := abs_add_le _ _
    _ ≤ _ := by linarith

omit [MeasurableSpace S] in
private theorem abs_empMean_le_envelope {n : ℕ} {f : T → S → ℝ} {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (y : Fin n → S) (t : T) :
    |(n : ℝ)⁻¹ * ∑ k, f t (y k)| ≤ (n : ℝ)⁻¹ * ∑ k, F (y k) := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hfF t (y k))

omit [MeasurableSpace S] in
private theorem abs_efron_le_envelope {n : ℕ} {f : T → S → ℝ} {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (y z : Fin n → S) (t : T) :
    |efronBootProc y f t z| ≤ (√(n : ℝ))⁻¹ *
      ∑ i, (F (z i) + (n : ℝ)⁻¹ * ∑ k, F (y k)) := by
  rw [efronBootProc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(n : ℝ))⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (abs_sub _ _).trans (add_le_add (hfF t (z i)) (abs_empMean_le_envelope hfF y t))

omit [MeasurableSpace S] in
private theorem efronSup_eq_subtype [Nonempty T] {D : Set T}
    {f : T → S → ℝ} {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) {c : T → ℝ}
    {m : ℕ} (centers : Fin m → T) {η : ℝ} (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (ha : ∀ t, ∃ a : ℕ → D,
      (∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x))) ∧
        Tendsto (fun k => c (a k)) atTop (𝓝 (c t)))
    {n : ℕ} (q : (Fin n → S) × (Fin n → Fin n)) :
    efronSupMap c f q = efronSupMap (fun d : D => c d) (fun d : D => f d) q := by
  unfold efronSupMap
  apply shiftedSup_eq_subtype
  · refine ⟨(∑ j, |c (centers j)|) + η + (√(n : ℝ))⁻¹ *
      ∑ i, (F (q.1 (q.2 i)) + (n : ℝ)⁻¹ * ∑ k, F (q.1 k)), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := (le_abs_self (c t)).trans (abs_shift_le_of_net centers hcenters t)
    have h2 := (le_abs_self _).trans (abs_efron_le_envelope hfF q.1 (fun i => q.1 (q.2 i)) t)
    linarith
  · intro t
    obtain ⟨a, hf, hc⟩ := ha t
    refine ⟨a, hc.add ?_⟩
    unfold efronBootProc
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
      (hf (q.1 (q.2 i))).sub (tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun k _ => hf (q.1 k))))

end SupremumRestriction

section FullSource

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {T : Type w} {n : ℕ} {μ : Measure S} [IsProbabilityMeasure μ]
  {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

private theorem exists_efron_full_source_cube [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (K : ℝ) (hK : 1 ≤ K) (hKcomp : cckKn m n A b sig v ≤ 2 * K)
    (hKn : K ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (ha : HasJointApproximation f c)
    (huc : HasUniformL2ContinuousPaths μ f G Q) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
          (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (efronSpace μ n).real {ω | 4 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹)
                * √(cckKn m n A b sig v)
              + 2 * (68 : ℝ) ^ 2 * efronTailRateConst.{w} * cckDelta3 b sig K γ q n
              < |efronSupMap c f ω.1 - W ω|}
            ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + (10 + (etaConst * 68) ^ 2) / n
              + (n : ℝ)⁻¹ := by
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  obtain ⟨D, hD, hcentersD, happ, heq, _, hGbdd⟩ :=
    exists_countable_gaussianSup_restriction μ hfm hFm hfF hF2 hVC hA1 (by linarith)
      ha centers hcenters G hG huc
  have : Countable D := hD.to_subtype
  have : Nonempty D := ⟨(happ (Classical.arbitrary T)).choose 0⟩
  let centersD : Fin m → D := fun j => ⟨centers j, hcentersD (mem_range_self j)⟩
  have hVCd : IsVCType (range fun d : D => f d) F A v := hVC.mono (by
    rintro _ ⟨d, rfl⟩
    exact mem_range_self d.1)
  have hGd : IsGaussianProcess (fun d : D => fun ω => G ω d) Q := hG.comp_right Subtype.val
  have hGbd : ∀ᵐ ω ∂Q, BddAbove (range fun d : D => |G ω d|) := by
    filter_upwards [hGbdd] with ω hω
    exact hω.mono (by rintro _ ⟨d, rfl⟩; exact mem_range_self d.1)
  have hZd : AEMeasurable (fun ω => shiftedSup (fun d : D => c d)
      (fun d : D => G ω d)) Q := by
    unfold shiftedSup
    exact AEMeasurable.iSup fun d => aemeasurable_const.add (hG.aemeasurable d)
  have hnetc : ∀ d : D, ∃ j, |c d - c (centersD j)| ≤ η := fun d => hcenters d
  obtain ⟨_, _, _, _, _, _, _, _, W, hW, hlaw, hbad⟩ :=
    exists_efron_countable_source_cube
      (fun d : D => hfm d) hFm hF0 (fun d : D => hfF d) hF2 hq hb hFq hmq hsig hsigb
      (fun d : D => hf2 d) (fun d : D => hf3 d) (fun d : D => hf4i d)
      (fun d : D => hf4 d) hA hv hVCd centersD hnetc K hK hKcomp hKn hγ hγ1 hGd
      (fun d : D => hG0 d) (fun d e : D => hGcov d e) hGbd hZd
  refine ⟨W, hW, ?_, ?_⟩
  · rwa [← Measure.map_congr heq] at hlaw
  · have hstat : ∀ q : (Fin n → S) × (Fin n → Fin n),
        efronSupMap c f q = efronSupMap (fun d : D => c d) (fun d : D => f d) q :=
      efronSup_eq_subtype hfF centers hcenters happ
    simpa only [← hstat] using hbad

end FullSource


/-- A sufficient constant for the source-K admissibility form of CCK (2016),
Theorem 2.3, p. 3637. Net conversion factors enter this radius/probability
constant, not the sample condition. It is not an optimal constant. -/
noncomputable def efronSourceConst (q : ℝ) : ℝ :=
  max (8 + 2 * (5 * (subGaussianConst.{u, w} : ℝ) + 2)
      + 2 * (68 : ℝ) ^ 2 * efronTailRateConst.{w})
    (max (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) (11 + (etaConst * 68) ^ 2))

private theorem sigmaModulus_le_delta3 {b sig K γ q : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (_hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hK : 1 ≤ K)
    (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 < q) :
    sig * (√(n : ℝ))⁻¹ * √K ≤ cckDelta3 b sig K γ q n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hroot : √K ≤ K := Real.sqrt_le_iff.2 ⟨hK0, by nlinarith⟩
  have hnum : sig * √K ≤ b * K :=
    mul_le_mul hsigb hroot (Real.sqrt_nonneg _) hb
  have hγpow : γ ^ (1 + 1 / q) ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by positivity)
  have hnpow : (n : ℝ) ^ (1 / 2 - 1 / q) ≤ √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have h := one_div_pos.2 hq
    linarith
  have hd : 0 < γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q) := by positivity
  have hden : γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q) ≤ √(n : ℝ) := by
    calc _ ≤ 1 * (n : ℝ) ^ (1 / 2 - 1 / q) :=
          mul_le_mul_of_nonneg_right hγpow (by positivity)
      _ ≤ _ := by simpa only [one_mul] using hnpow
  have hfirst : sig * (√(n : ℝ))⁻¹ * √K ≤
      b * K / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q)) := by
    calc _ = (sig * √K) / √(n : ℝ) := by ring
      _ ≤ (b * K) / √(n : ℝ) := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hb hK0) hd hden
  apply hfirst.trans
  unfold cckDelta3
  have h2 : 0 ≤ (b * sig ^ 2 * K ^ 2) ^ (3⁻¹ : ℝ) /
      (γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ)) := by positivity
  have h3 : 0 ≤ √(b * sig * K ^ (3 / 2 : ℝ)) /
      (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 4 : ℝ)) := by positivity
  linarith

section Source

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {T : Type w} {n : ℕ} {μ : Measure S} [IsProbabilityMeasure μ]
  {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- CCK (2016), Theorem 2.3, p. 3637, under the ORIGINAL source K^3<=n
condition, with native internal covering and envelope-q norm inputs from
Definition 2.1 and (A)--(C), p. 3635. The actual full Efron statistic and
original full Gaussian target are retained; the joint law with data is the
data product target law. The Gaussian regular version, mean and full
covariance are explicit. Constant net factors enlarge only the constant.

The supplied shift list has size m; identification with minimal strict N_B
is not asserted. The source's q>=4, a common whole-path L2-continuity input
and standard Borel data space are retained. For a literal functional on
functions, the shift must be constant on labels of the same function; the
indexed extension does not require this. Constants are not optimized. -/
theorem exists_efronSup_coupled_source_cube [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFqb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : HasSourceVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (hKn : cckKn m n A b sig v ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (ha : HasJointApproximation f c)
    (huc : HasUniformL2ContinuousPaths μ f G Q) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω)) =
        (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | efronSourceConst.{u, w} q *
          (η + cckDelta3 b sig (cckKn m n A b sig v) γ q n)
          < |efronSupMap c f ω.1 - W ω|} ≤
        efronSourceConst.{u, w} q * (γ + (n : ℝ)⁻¹) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hF2 := (lowerMoments_of_sourceEnvelopeNorm μ hq hFqb).1
  have hmom := integral_abs_rpow_le_of_sourceEnvelopeNorm μ hq hb.le hFqb
  have h4i : ∀ t, Integrable (fun x => f t x ^ 4) μ := fun t =>
    integrable_pow_four_of_sourceEnvelopeNorm μ (hfm t) (hfF t) hq hFqb
  have hA2 : Real.exp 1 ≤ 2 * A := by
    have hA0 : 0 ≤ A := (Real.exp_pos 1).le.trans hA
    linarith
  let K := cckKn m n A b sig v
  have hK : 1 ≤ K := one_le_cckKn hA hv hsig hsigb
  have hKcomp := cckKn_two_A_le (m := m) (n := n) hA hv hsig hsigb
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efron_full_source_cube hfm hFm hF0 hfF hF2
    (by linarith) hb hmom.1 hmom.2 hsig hsigb hf2 hf3 h4i hf4 hA2 hv hVC.isVCType
    centers hcenters K hK hKcomp hKn hγ hγ1 hG hG0 hGcov ha huc
  have hη : 0 ≤ η := by
    obtain ⟨j, hj⟩ := hcenters (Classical.arbitrary T)
    exact (abs_nonneg _).trans hj
  have hdelta : 0 ≤ cckDelta3 b sig K γ q n := by unfold cckDelta3; positivity
  have hmod := sigmaModulus_le_delta3 hb.le hsig.le hsigb hK hn hγ hγ1
    (by linarith : 0 < q)
  have hs : √(cckKn m n (2 * A) b sig v) ≤ 2 * √K := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hK)]
    linarith
  let D := 5 * (subGaussianConst.{u, w} : ℝ) + 2
  let R := 8 + 2 * D + 2 * (68 : ℝ) ^ 2 * efronTailRateConst.{w}
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have htail := efronTailRateConst_nonneg.{w}
  have hR : R ≤ efronSourceConst.{u, w} q := le_max_left _ _
  have hprob : 4 + CCKNonnegSums.nonnegDevConst 1 (q / 3) ≤
      efronSourceConst.{u, w} q := (le_max_left _ _).trans (le_max_right _ _)
  have hsmall : 11 + (etaConst * 68) ^ 2 ≤ efronSourceConst.{u, w} q :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨W, hW, hlaw, (measureReal_mono ?_).trans (hbad.trans ?_)⟩
  · intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have hm := mul_le_mul_of_nonneg_left hs
      (mul_nonneg hD (by positivity : 0 ≤ sig * (√(n : ℝ))⁻¹))
    have hmod' := mul_le_mul_of_nonneg_left hmod (mul_nonneg zero_le_two hD)
    have hr : R * (η + cckDelta3 b sig K γ q n) ≤
        efronSourceConst.{u, w} q * (η + cckDelta3 b sig K γ q n) :=
      mul_le_mul_of_nonneg_right hR (add_nonneg hη hdelta)
    dsimp [R, D] at hm hmod' hr
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right hprob hγ.le
    have h2 := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (n : ℝ)⁻¹)
    change _ ≤ efronSourceConst.{u, w} q * (γ + (n : ℝ)⁻¹)
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    nlinarith

end Source

end

end EmpiricalProcess.CCKBootstrapAdmissibility
