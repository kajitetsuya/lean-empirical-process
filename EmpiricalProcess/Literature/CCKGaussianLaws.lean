/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKEfronPaper
import EmpiricalProcess.Donsker.LipschitzGaussianization
import EmpiricalProcess.Probability.BorellTIS
import EmpiricalProcess.Probability.BrownianBridgeExists

/-!
# Gaussian finite-net laws and almost-sure path versions for CCK couplings

The finite Gaussian comparison in Chernozhukov, Chetverikov and Kato (2016),
Step 1 of the proof of Theorem 2.1, p. 3639, depends only on the finite net
covariance. A covariance square root gives the law under the ordinary product
`gaussPi`, with no finite-rank assumption on the whole indexed process.
-/

namespace EmpiricalProcess.CCKGaussianLaws

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric GaussianComparison WithLp
  SupremumGaussianApprox CCKModuli CCKBootstrapRates CCKEnvelopeEfronRates
  CCKEmpiricalBootstrapCoupling CCKEnvelopeRates CCKMultiplierCoupling CCKPopulationNet
  CCKEfronPaper CCKEnvelopeEfronExact CCKBootstrap
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator unitInterval

section Finite

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- Any centered finite Gaussian process has the ordinary product-Gaussian
matrix law with its own covariance square root, including singular covariance.
This derives the finite-net comparison law used by CCK (2016), Step 1, p. 3639,
and CCK (2014), Theorem 2.1, pp. 1569-1570. It is a finite-marginal statement,
not a finite-rank representation of an infinite indexed process. -/
theorem exists_gaussPi_factor {X : ι → Ω → ℝ} (hX : IsGaussianProcess X Q)
    (h0 : ∀ i, ∫ ω, X i ω ∂Q = 0) :
    ∃ B : Matrix ι ι ℝ,
      (∀ i j, (B * B.transpose) i j = cov[X i, X j; Q]) ∧
      Q.map (fun ω i => X i ω) = (gaussPi ι).map (B *ᵥ ·) := by
  classical
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  obtain ⟨hC, hlaw⟩ := BorellTIS.map_toLp_eq_multivariateGaussian hX
  let Y : Ω → EuclideanSpace ℝ ι := fun ω => toLp 2 (fun i => X i ω)
  let ν := Q.map Y
  have hY : HasGaussianLaw Y Q := BorellTIS.hasGaussianLaw_toLp hX
  have : IsGaussian ν := hY.isGaussian_map
  have hm : ν[id] = 0 := by
    ext i
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    change L (∫ x, id x ∂ν) = 0
    rw [← L.integral_comp_comm (IsGaussian.integrable_id (μ := ν))]
    have hi := integral_map hY.aemeasurable L.continuous.measurable.aestronglyMeasurable
    exact hi.trans (h0 i)
  rw [hm] at hlaw
  let C : Matrix ι ι ℝ := Matrix.of fun i j => cov[X i, X j; Q]
  let B := CFC.sqrt C
  have hBT : B.transpose = B := by
    have hs : star B = B := (CFC.sqrt_nonneg C).isSelfAdjoint
    ext i j
    have h := congrFun (congrFun hs i) j
    simpa only [Matrix.star_apply, Matrix.transpose_apply, star_trivial] using h
  have hBB : B * B.transpose = C := by
    rw [hBT]
    exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  refine ⟨B, fun i j => congrFun (congrFun hBB i) j, ?_⟩
  have hB := LipschitzGaussianization.map_mulVec_gaussPi B
  rw [hBB] at hB
  have he : Q.map Y = (gaussPi ι).map (fun ξ => toLp 2 (B *ᵥ ξ)) := hlaw.trans hB.symm
  have ho : Measurable (ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) := by fun_prop
  have hBm : Measurable fun ξ : ι → ℝ => toLp 2 (B *ᵥ ξ) := by fun_prop
  have h := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) => μ.map ofLp) he
  rw [AEMeasurable.map_map_of_aemeasurable ho.aemeasurable hY.aemeasurable,
    Measure.map_map ho hBm] at h
  simpa only [Function.comp_def] using h

end Finite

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

universe u w

section Couplings

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type u} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- CCK (2016), Theorem 2.3, p. 3637, in the fixed-net rate form, deriving the
finite Gaussian law from centered Gaussian marginals with matching covariance.
The Gaussian modulus bound is needed only on one common full-measure set of
whole paths. A measurable-null-set repair to a fixed good path/modulus pair
preserves the original supremum law. No matrix factor or B*g law is an input.

The finite-law step is the discretization of Step 1, p. 3639; the coupling and
constants retain the sufficient scope of the existing fixed-net theorem: countable
index class, its actual modulus tail, library packing constants, and q>=3 with
explicit lower moments rather than the source q>=4. The bound retains the
disclosed small-sample constant. No uncountable nonseparable supremum assertion
or improvement of the paper's sigma-scale gap is made. -/
theorem exists_efronSup_coupled_cckDelta3_gaussian_ae [NeZero n] [NeZero p] {f : T → S → ℝ}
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
    (hL3 : rateComplexity p n A v ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | 4 * ε + r₂
          + 2 * efronTailRateConst.{w} * cckDelta3 b sig (rateComplexity p n A v) γ q n
          < |efronSupMap c f ω.1 - W ω|}
        ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + efronSmallSampleConst / n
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
    CCKEfronPaper.exists_efronSup_coupled_cckDelta3_of_cube_le hfm hFm hF0 hfF hF2
      hq hb hFq hmq hsig hsigb hf2 hf3 hf4i hf4 hA hv hVC hc B hB hGsm hGslaw
      hZs hDs hr₂ hρs hnet hL3 hγ hγ1
  rw [hSupLaw] at hlaw
  exact ⟨W, hW, hlaw, hbad⟩

/-- CCK (2016), Theorem 2.2, p. 3637, in the fixed-net multiplier rate form
for an arbitrary centered Gaussian net with the data covariance. The finite B*g
law is derived, and the whole-path Gaussian modulus inequality may hold a.s.
The repaired path/modulus pair has the ORIGINAL Gaussian supremum law, so the
output W retains its exact independence/law statement without a new error term.

The finite comparison is Step 1 of the proof, p. 3639. All data entropy, moment,
measurability and actual modulus-tail assumptions remain explicit. Numerical
constants, the disclosed sample-size condition and the library q>=2 moment form
are retained; source (A)-(C), p. 3635, assumes q>=4 and a joint pointwise/shift
approximation condition, which is not derived here. -/
theorem exists_multiplierSup_coupled_cckDelta2_gaussian_ae [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 2 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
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
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂) (hn : 0 < n)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (hnL : etaConst * rateComplexity p n A v ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | 2 * ε + r₂
          + envMultRateConst.{w} * cckDelta2 b sig (rateComplexity p n A v) γ q n
          < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        ≤ 2 * γ + 4 / n + ρ₂ := by
  obtain ⟨B, Gs, Ds, hBC, hGsm, hGslaw, hZs, hDs, hSupLaw, hDeq⟩ :=
    prepare_gaussian_net hGN hG0 hZ hD'
  have hB : ∀ j k, (B * B.transpose) j k =
      ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ :=
    fun j k => (hBC j k).trans (hGcov j k)
  have hρs : Q.real {ω' | r₂ < Ds ω'} ≤ ρ₂ := by
    refine le_trans (measureReal_congr ?_).le hρ₂
    filter_upwards [hDeq] with ω hω
    simp only [Set.mem_ofPred_eq, hω]
  obtain ⟨W, hW, hlaw, hbad⟩ := CCKEnvelopeRates.exists_multiplierSup_coupled_cckDelta2
    hfm hFm hF0 hfF hF2 hq hb hFq hmq hsig hsigb hf2 hf4i hf4 hA hv hVC hc B hB
    hGsm hGslaw hZs hDs hr₂ hρs hn hnet hnL hγ hγ1
  rw [hSupLaw] at hlaw
  exact ⟨W, hW, hlaw, hbad⟩

/-- CCK (2016), Theorem 2.3, p. 3637, with a constructed population net and
the Gaussian modulus (11), Step 2, p. 3639. The target is ANY centered Gaussian
process with exactly the data covariance, a.s. absolute-bounded WHOLE paths,
and the given a.e.-measurable literal supremum. A covariance root is constructed
after the net cardinal p, so no reference matrix, fixed Gaussian dimension or
B*g representation is an assumption. A common-null-set path repair preserves
the original target law and the Gaussian modulus bound simultaneously.

Countability of the class and the actual Gaussian/entropy assumptions are
retained. Finite covariance alone is not asserted to control a nonseparable
uncountable supremum. The sufficient b/sqrt(n) net, scale b rather than sigma,
34K_n, explicit library constants and q>=3 moment formulation remain as in the
existing paper-shaped bound. This does not derive all source condition(A) or
improve those separate rate/constant deviations. -/
theorem exists_efronSup_coupled_cckKn_gaussian_ae [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (σc : Fin m → T) {η : ℝ} (hσc : ∀ t, ∃ j, |c t - c (σc j)| ≤ η)
    (hKn : (34 * cckKn m n A b sig v) ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (hGbdd : ∀ᵐ ω' ∂Q, BddAbove (range fun t => |G ω' t|))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q) :
    ∃ (p : ℕ) (τ : Fin p → T) (pr : T → Fin p), 0 < p ∧
      (p : ℝ) ≤ m * (3 * A * √(n : ℝ)) ^ v ∧
      (∀ t, |c t - c (τ (pr t))| ≤ 2 * η) ∧
      (∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹)) ∧
      rateComplexity p n A v ≤ 34 * cckKn m n A b sig v ∧
      ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
          (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (efronSpace μ n).real {ω | 4 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (b * (√(n : ℝ))⁻¹)
                * √(cckKn m n A b sig v)
              + 2 * efronTailRateConst.{w} * cckDelta3 b sig (34 * cckKn m n A b sig v) γ q n
              < |efronSupMap c f ω.1 - W ω|}
            ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + efronSmallSampleConst / n
              + (n : ℝ)⁻¹ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hv0 : 0 ≤ v := by linarith
  have hFb := toReal_eLpNorm_two_le_of_integral_rpow_le hFm (by linarith) hb.le hFq hmq
  obtain ⟨p, τ, pr, hp, hpb, hc, hnet⟩ :=
    exists_cckNet μ hfm hFm hfF hF2 hA1 hv0 hVC hb hFb hn σc hσc
  have hm : 0 < m := by
    obtain ⟨t₀⟩ := ‹Nonempty T›
    exact Fin.pos (hσc t₀).choose
  have hL := rateComplexity_le_cckKn hm hn hA hv hsig hsigb hpb
  have : NeZero p := ⟨hp.ne'⟩
  have hfL2 : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))
  have hGvar : ∀ s t, Var[fun ω' => G ω' s - G ω' t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ :=
    variance_increment_le_of_covariance hfL2 hG hGcov
  have h11 := CCKPopulationModulus.measureReal_gaussModulus_gt_cckKn_le μ hfm hFm hfF hF2 hVC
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
  have hL3 : rateComplexity p n A v ^ 3 ≤ n := (pow_le_pow_left₀ hL0 hL 3).trans hKn
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_cckDelta3_gaussian_ae
    hfm hFm hF0 hfF hF2 hq hb hFq hmq hsig.le hsigb hf2 hf3 hf4i hf4 hA1 hv0 hVC hc
    (hG.comp_right τ) (fun j => hG0 (τ j)) (fun j k => hGcov (τ j) (τ k)) hZ hD'
    (by positivity) h11 hnet hL3 hγ hγ1
  refine ⟨p, τ, pr, hp, hpb, hc, hnet, hL, W, hW, hlaw, ?_⟩
  apply le_trans (measureReal_mono ?_) hbad
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have hmono := CCKEfronPaper.cckDelta3_mono (q := q) (n := n) hb.le hsig.le hγ hL0 hL
  have hnonneg := mul_nonneg zero_le_two CCKEnvelopeEfronExact.efronTailRateConst_nonneg.{w}
  have hrate := mul_le_mul_of_nonneg_left hmono hnonneg
  linarith

end Couplings

section Example

/-- A null-set spike in the version of a nonzero Gaussian process: off zero the
whole indexed path is constant; at zero it is unbounded. This constructed model
exercises the a.s.-path scope used with CCK (2016), Theorems 2.2-2.3, p. 3637,
without changing any of its centered Gaussian finite laws. -/
noncomputable def nullSpikeGaussian (ω : ℝ) (t : ℕ) : ℝ :=
  if ω = 0 then (t : ℝ) + 1 else ω

private theorem nullSpikeGaussian_eq_ae :
    nullSpikeGaussian =ᵐ[gaussianReal 0 1] (fun ω (_ : ℕ) => ω) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  apply (ae_iff).2
  apply measure_mono_null (t := ({0} : Set ℝ)) ?_ (by simp)
  intro ω hω
  by_contra hn
  apply hω
  funext t
  simp only [nullSpikeGaussian, ite_eq_right (show ω ≠ 0 by simpa using hn)]

private theorem measurable_nullSpikeGaussian (t : ℕ) :
    Measurable (fun ω => nullSpikeGaussian ω t) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id

private theorem isGaussianProcess_flat :
    IsGaussianProcess (fun (_ : ℕ) (ω : ℝ) => ω) (gaussianReal 0 1) where
  hasGaussianLaw J := by
    let L : ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map L

private theorem isGaussianProcess_nullSpikeGaussian :
    IsGaussianProcess (fun t ω => nullSpikeGaussian ω t) (gaussianReal 0 1) :=
  isGaussianProcess_flat.congr fun t =>
    nullSpikeGaussian_eq_ae.symm.mono fun _ω hω => congrFun hω t

private theorem integral_nullSpikeGaussian (t : ℕ) :
    ∫ ω, nullSpikeGaussian ω t ∂gaussianReal 0 1 = 0 := by
  rw [integral_congr_ae (nullSpikeGaussian_eq_ae.mono fun ω hω => congrFun hω t),
    integral_id_gaussianReal]

private theorem covariance_nullSpikeGaussian (s t : ℕ) :
    cov[fun ω => nullSpikeGaussian ω s, fun ω => nullSpikeGaussian ω t; gaussianReal 0 1] = 1 := by
  rw [covariance_congr_ae
    (nullSpikeGaussian_eq_ae.mono fun ω hω => congrFun hω s)
    (nullSpikeGaussian_eq_ae.mono fun ω hω => congrFun hω t)]
  change cov[(fun ω : ℝ => ω), (fun ω : ℝ => ω); gaussianReal 0 1] = 1
  rw [covariance_self (X := fun ω : ℝ => ω) measurable_id.aemeasurable,
    variance_fun_id_gaussianReal]
  norm_num

private theorem bdd_nullSpikeGaussian_ae :
    ∀ᵐ ω ∂gaussianReal 0 1, BddAbove (range fun t => |nullSpikeGaussian ω t|) := by
  filter_upwards [nullSpikeGaussian_eq_ae] with ω hω
  refine ⟨|ω|, ?_⟩
  rintro _ ⟨t, rfl⟩
  change |nullSpikeGaussian ω t| ≤ |ω|
  rw [congrFun hω t]

private theorem not_bdd_nullSpikeGaussian :
    ¬∀ ω, BddAbove (range fun t => |nullSpikeGaussian ω t|) := by
  intro h
  obtain ⟨M, hM⟩ := h 0
  obtain ⟨t, ht⟩ := exists_nat_gt M
  have hb := hM (mem_range.mpr ⟨t, rfl⟩)
  change |nullSpikeGaussian 0 t| ≤ M at hb
  have hn : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
  simp [nullSpikeGaussian, abs_of_nonneg hn] at hb
  linarith

private theorem nullSpikeGaussian_sup_eq_ae :
    (fun ω => shiftedSup (fun _ : ℕ => (0 : ℝ)) (nullSpikeGaussian ω)) =ᵐ[gaussianReal 0 1] id := by
  filter_upwards [nullSpikeGaussian_eq_ae] with ω hω
  unfold shiftedSup
  simp only [zero_add, congrFun hω]
  simp

private theorem map_nullSpikeGaussian_sup :
    (gaussianReal 0 1).map (fun ω => shiftedSup (fun _ : ℕ => (0 : ℝ)) (nullSpikeGaussian ω)) =
      gaussianReal 0 1 :=
  (Measure.map_congr nullSpikeGaussian_sup_eq_ae).trans (Measure.map_id)

/-- The example has nonzero centered Gaussian finite laws and covariance1,
a.s. bounded paths, a genuine failure of everywhere boundedness, and the actual
literal-supremum law N(0,1). Thus a.s. rather than pointwise path assumptions in
the CCK (2016) coupling setting (p. 3637; discretization p. 3639) are genuinely
exercised. No nonseparable supremum assertion is involved: the index is N. -/
theorem nullSpikeGaussian_properties :
    (∀ t, Measurable (fun ω => nullSpikeGaussian ω t)) ∧
      IsGaussianProcess (fun t ω => nullSpikeGaussian ω t) (gaussianReal 0 1) ∧
      (∀ t, ∫ ω, nullSpikeGaussian ω t ∂gaussianReal 0 1 = 0) ∧
      (∀ s t, cov[fun ω => nullSpikeGaussian ω s, fun ω => nullSpikeGaussian ω t;
        gaussianReal 0 1] = 1) ∧
      (∀ᵐ ω ∂gaussianReal 0 1, BddAbove (range fun t => |nullSpikeGaussian ω t|)) ∧
      (¬∀ ω, BddAbove (range fun t => |nullSpikeGaussian ω t|)) ∧
      (gaussianReal 0 1).map
        (fun ω => shiftedSup (fun _ : ℕ => (0 : ℝ)) (nullSpikeGaussian ω)) = gaussianReal 0 1 :=
  ⟨measurable_nullSpikeGaussian, isGaussianProcess_nullSpikeGaussian,
    integral_nullSpikeGaussian, covariance_nullSpikeGaussian, bdd_nullSpikeGaussian_ae,
    not_bdd_nullSpikeGaussian, map_nullSpikeGaussian_sup⟩

local notation "radLaw" => HighDimCLT.rademacherReal
local notation "radClass" => (fun (_ : ℕ) (x : ℝ) => CCKBootstrapRateExample.rateClip x)

private theorem integral_radClip : ∫ x, CCKBootstrapRateExample.rateClip x ∂radLaw = 0 := by
  rw [HighDimCLT.integral_rademacherReal]
  norm_num [CCKBootstrapRateExample.rateClip]

private theorem integral_radClip_sq :
    ∫ x, CCKBootstrapRateExample.rateClip x ^ 2 ∂radLaw = 1 := by
  rw [HighDimCLT.integral_rademacherReal]
  norm_num [CCKBootstrapRateExample.rateClip]

private theorem integral_abs_radClip_three :
    ∫ x, |CCKBootstrapRateExample.rateClip x| ^ 3 ∂radLaw = 1 := by
  rw [HighDimCLT.integral_rademacherReal]
  norm_num [CCKBootstrapRateExample.rateClip]

private theorem integral_radClip_four :
    ∫ x, CCKBootstrapRateExample.rateClip x ^ 4 ∂radLaw = 1 := by
  rw [HighDimCLT.integral_rademacherReal]
  norm_num [CCKBootstrapRateExample.rateClip]

private theorem isVCType_radClass : IsVCType (range radClass) (fun _ => 1) 6 1 :=
  CCKUnboundedEnvelope.isVCType_of_encard_le (k := 6) (by norm_num [range_const]) _

private theorem nullSpikeGaussian_covariance_data (s t : ℕ) :
    cov[fun ω => nullSpikeGaussian ω s, fun ω => nullSpikeGaussian ω t; gaussianReal 0 1] =
      (∫ x, radClass s x * radClass t x ∂radLaw) -
        (∫ x, radClass s x ∂radLaw) * ∫ x, radClass t x ∂radLaw := by
  rw [covariance_nullSpikeGaussian]
  change 1 = (∫ x, CCKBootstrapRateExample.rateClip x * CCKBootstrapRateExample.rateClip x
    ∂radLaw) - (∫ x, CCKBootstrapRateExample.rateClip x ∂radLaw) *
      ∫ x, CCKBootstrapRateExample.rateClip x ∂radLaw
  rw [integral_radClip, zero_mul, sub_zero]
  simpa only [← sq] using integral_radClip_sq.symm

private theorem eventually_rad_sample_bounds :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n ∧
      (34 * cckKn 1 n 6 1 1 1) ^ 3 ≤ n ∧ etaConst * rateComplexity 1 n 6 1 ≤ n := by
  let C := rateComplexity 1 1 6 1
  have hL : ∀ n, rateComplexity 1 n 6 1 = C + 4 * Real.log n := by
    intro n
    dsimp [C, rateComplexity]
    simp only [Nat.cast_one, Real.log_one, max_eq_left zero_le_one]
    ring
  have hlog1 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
  have hC : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => etaConst * rateComplexity 1 n 6 1 / n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => etaConst * (C / n + 4 * (Real.log n / n)))
        atTop (𝓝 0) := by simpa using (hC.add (hlog1.const_mul 4)).const_mul etaConst
    refine ht.congr fun n => ?_
    rw [hL]
    ring
  have hlinear : ∀ᶠ n : ℕ in atTop, etaConst * rateComplexity 1 n 6 1 ≤ n := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.1 hratio).2 1 (by norm_num)]
      with n hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_le_one hn').mp h.le
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hsmall := (tendsto_order.1 hlog).2 (1 / 34) (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.log 6 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hsmall.and hlarge).and hlinear).and
    (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hn0⟩ := hN n hn
  refine ⟨hn0, ?_, h3⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hk : cckKn 1 n 6 1 1 1 = Real.log n := by
    simp only [cckKn, Nat.cast_one, Real.log_one, zero_add, one_mul, mul_one, div_one,
      max_eq_left h2]
  have hpos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
  rw [div_lt_iff₀ hpos] at h1
  have hl0 := Real.log_natCast_nonneg n
  rw [hk]
  calc (34 * Real.log n) ^ 3 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num

/-- A fully discharged nondegenerate application of the paper-shaped CCK (2016)
Theorem 2.3 counterpart, p. 3637, with the finite-net construction and modulus
of p. 3639. The data functions are identical clipped Rademacher coordinates,
globally dominated by envelope1, with q=4, b=sigma=1, A=6,v=1. The original
Gaussian process is bounded only a.s., as `nullSpikeGaussian_properties` proves.
The output has the actual N(0,1) supremum law, independently of the data.
All model hypotheses are discharged; only the tuning parameter gamma remains.
The stated sufficient complexity/constant/scale deviations are retained. -/
theorem exists_efronSup_coupled_nullSpikeGaussian {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
        (efronSpace radLaw n).map (fun ω => (ω.1.1, W ω)) =
          (Measure.pi fun _ : Fin n => radLaw).prod (gaussianReal 0 1) ∧
        (efronSpace radLaw n).real {ω |
            (5 * (subGaussianConst.{0, 0} : ℝ) + 2) * (√(n : ℝ))⁻¹ *
              √(cckKn 1 n 6 1 1 1) +
            2 * efronTailRateConst.{0} * cckDelta3 1 1 (34 * cckKn 1 n 6 1 1 1) γ 4 n <
              |efronSupMap (fun _ : ℕ => (0 : ℝ)) radClass ω.1 - W ω|} ≤
          (4 + CCKNonnegSums.nonnegDevConst 1 (4 / 3)) * γ + efronSmallSampleConst / n +
            (n : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_rad_sample_bounds
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, hKn, _⟩ := hN n hn
  have : NeZero n := ⟨hn0.ne'⟩
  have hF2 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 radLaw := memLp_const 1
  have hA : Real.exp 1 ≤ 6 := by
    have h := Real.exp_one_lt_d9
    norm_num at h
    linarith
  have hZ : AEMeasurable
      (fun ω => shiftedSup (fun _ : ℕ => (0 : ℝ)) (nullSpikeGaussian ω)) (gaussianReal 0 1) :=
    measurable_id.aemeasurable.congr nullSpikeGaussian_sup_eq_ae.symm
  obtain ⟨p, τ, pr, _, _, _, _, _, W, hW, hlaw, hbad⟩ :=
    exists_efronSup_coupled_cckKn_gaussian_ae (μ := radLaw) (Q := gaussianReal 0 1)
      (n := n) (f := radClass) (fun _ => CCKBootstrapRateExample.measurable_rateClip)
      (F := fun _ => 1) measurable_const (fun _ => zero_le_one)
      (fun _ => CCKBootstrapRateExample.abs_rateClip_le) hF2 (q := 4) (by norm_num) one_pos
      (by simp)
      (by norm_num) one_pos le_rfl (fun _ => by rw [integral_radClip_sq]; norm_num)
      (fun _ => by rw [integral_abs_radClip_three]; norm_num)
      (fun _ => HighDimCLT.integrable_rademacherReal _)
      (fun _ => by rw [integral_radClip_four]; norm_num)
      hA le_rfl isVCType_radClass (c := fun _ => 0) (fun _ : Fin 1 => 0) (η := 0)
      (fun _ => ⟨0, by simp⟩) hKn hγ hγ1 isGaussianProcess_nullSpikeGaussian
      integral_nullSpikeGaussian nullSpikeGaussian_covariance_data bdd_nullSpikeGaussian_ae hZ
  refine ⟨W, hW, ?_, ?_⟩
  · rwa [map_nullSpikeGaussian_sup] at hlaw
  · simpa only [mul_zero, zero_add, one_mul] using hbad

/-- A fully discharged application of CCK (2016), Theorem 2.2, p. 3637, in the
multiplier delta2 form, with a nonzero Gaussian target whose paths fail boundedness
at a null sample. The exact one-point class net has zero modulus only a.s.; the
whole-path repair therefore exercises the weakened input of the general theorem.
Clipped Rademacher data, global envelope1 and q=4 discharge all moments and VC
hypotheses. No B*g representation is supplied. The disclosed complexity/sample
size restrictions and constants of the multiplier bound are retained. -/
theorem exists_multiplierSup_coupled_nullSpikeGaussian {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ W : ((Fin n → ℝ) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
        (multiplierSpace radLaw n).map (fun ω => (ω.1.1, W ω)) =
          (Measure.pi fun _ : Fin n => radLaw).prod (gaussianReal 0 1) ∧
        (multiplierSpace radLaw n).real {ω |
            envMultRateConst.{0} * cckDelta2 1 1 (rateComplexity 1 n 6 1) γ 4 n <
              |shiftedSup (fun _ : ℕ => (0 : ℝ))
                (fun t => multiplierProc ω.1.1 radClass t ω.1.2) - W ω|} ≤ 2 * γ + 4 / n := by
  obtain ⟨N, hN⟩ := eventually_rad_sample_bounds
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, _, hnL⟩ := hN n hn
  have hF2 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 radLaw := memLp_const 1
  let τ : Fin 1 → ℕ := fun _ => 0
  let pr : ℕ → Fin 1 := fun _ => 0
  have hD : ∀ᵐ ω ∂gaussianReal 0 1, ∀ t,
      |nullSpikeGaussian ω t - nullSpikeGaussian ω (τ (pr t))| ≤ (0 : ℝ) := by
    filter_upwards [nullSpikeGaussian_eq_ae] with ω hω t
    rw [congrFun hω t, congrFun hω (τ (pr t))]
    simp
  have hZ : AEMeasurable
      (fun ω => shiftedSup (fun _ : ℕ => (0 : ℝ)) (nullSpikeGaussian ω)) (gaussianReal 0 1) :=
    measurable_id.aemeasurable.congr nullSpikeGaussian_sup_eq_ae.symm
  have hnet : ∀ t, eLpNorm (radClass t - radClass (τ (pr t))) 2 radLaw ≤
      ENNReal.ofReal ((1 : ℝ) * (√(n : ℝ))⁻¹) := by
    intro t
    change eLpNorm (CCKBootstrapRateExample.rateClip - CCKBootstrapRateExample.rateClip)
      2 radLaw ≤ _
    simp
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_multiplierSup_coupled_cckDelta2_gaussian_ae
    (μ := radLaw) (Q := gaussianReal 0 1) (n := n) (p := 1) (f := radClass)
    (fun _ => CCKBootstrapRateExample.measurable_rateClip) (F := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun _ => CCKBootstrapRateExample.abs_rateClip_le)
    hF2 (q := 4) (by norm_num) one_pos
    (by simp)
    (by norm_num) zero_le_one le_rfl (fun _ => by rw [integral_radClip_sq]; norm_num)
    (fun _ => HighDimCLT.integrable_rademacherReal _)
    (fun _ => by rw [integral_radClip_four]; norm_num) (by norm_num) zero_le_one
    isVCType_radClass (τ := τ) (pr := pr) (c := fun _ => 0) (ε := 0) (fun _ => by simp)
    (isGaussianProcess_nullSpikeGaussian.comp_right τ) (fun j => integral_nullSpikeGaussian (τ j))
    (fun j k => nullSpikeGaussian_covariance_data (τ j) (τ k)) hZ hD
    (r₂ := 0) (ρ₂ := 0) le_rfl (by simp) hn0 hnet hnL hγ hγ1
  refine ⟨W, hW, ?_, ?_⟩
  · rwa [map_nullSpikeGaussian_sup] at hlaw
  · simpa only [mul_zero, zero_add, add_zero] using hbad

end Example

end

end EmpiricalProcess.CCKGaussianLaws
