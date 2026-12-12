/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrapCRA
import EmpiricalProcess.Statistics.ArgmaxChangingClasses
import EmpiricalProcess.Donsker.UniformEntropyDonsker
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.Donsker.UniformMore

/-!
# Cattaneo, Jansson and Nagasawa (2020): Lemmas A.4–A.5 from Condition CRA

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, and its Supplemental Material (online appendix,
pp. 4–5). Condition CRA is stated on p. 2209. Further references: D. Pollard, *Asymptotics via
empirical processes*, Statist. Sci. 4 (1989), 341–354; J. Kim and D. Pollard, *Cube root
asymptotics*, Ann. Statist. 18 (1990), 191–219; D. Pollard, *Empirical Processes: Theory and
Applications*, NSF-CBMS Regional Conference Series 2 (1990).

Data `z₁, z₂, … ∼ P` are i.i.d. on `𝒳` (the product space `(𝒳ⁿ, Pⁿ)`), the sample criterion is
`M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(zᵢ, θ)` and `Mₙ(θ) = E mₙ(z, θ)`. The localized process of the paper is
`Ĝₙ(s) = rₙ²((M̂ₙ − Mₙ)(θ₀ + s/rₙ) − (M̂ₙ − Mₙ)(θ₀))1{θ₀ + s/rₙ ∈ Θ}`, here
`localize Θ rₙ θ₀ (M̂ₙ − Mₙ)`. For `n ≥ 1` it is the empirical process `n^{-1/2}∑ᵢ(f(zᵢ) − Pf)`
of the localized class `cubeRootClass` (`localize_empirical_eq`), whose members are
`n^{-1/2}rₙ²(mₙ(·, θ₀ + s/rₙ) − mₙ(·, θ₀))1{·}`; when `nqₙ = rₙ³` the factor `n^{-1/2}rₙ²` is the
paper's `√(rₙqₙ)`.

## Main declarations

* `weakConv_coordVec_localize_of_CRA`: **Lemma A.4**, finite-dimensional convergence of `Ĝₙ` to
  the centred Gaussian law with covariance `C₀`, from Condition CRA (iv) and `Qₙ(s) = o(√n)`.
* `asymptoticallyEquicontinuous_localize_of_CRA`: **Lemma A.5**, stochastic equicontinuity of
  `Ĝₙ` on compacta, from Conditions CRA (iii) and (v).
* `weakConv_localize_of_CRA`: **Lemmas A.4–A.5 combined**, `Ĝₙ ⇝ G₀` in `ℓ^∞(K)` for every
  compact `K`: the hypothesis `hconv` of `weakConv_estimator_argmax_of_CRA`.
* `weakConv_estimator_argmax_of_CRA_iid`: **Theorem 1, display (9)** (p. 2210) for i.i.d. data,
  with Lemmas A.1–A.5 proved and only Pollard's maximal inequality (for Lemmas A.1 and A.3) as an
  explicit literature result; the limit-process, argmax and measurability conditions remain
  hypotheses as in `weakConv_estimator_argmax_of_CRA`.
* `changingClassUniformEntropy_cubeRootClass`: the hypotheses of van der Vaart and Wellner
  (2023), Theorem 2.11.24 (p. 312), for the localized classes, from Conditions CRA (iii) and (v).
* `tendsto_covariance_cubeRootClass`: the covariance condition, from Condition CRA (iv).
* `uniformEntropyIntegral_image_const_mul_le`: `J(δ, c𝓕 | cF) ≤ J(δ, 𝓕 | F)` for `c > 0`.
* `weakConv_coordVec_localize_of_CRA_example`: non-vacuity of Lemma A.4 with a nondegenerate
  limit; `weakConv_localize_of_CRA_example`: joint satisfiability of the hypotheses of the
  combined theorem (degenerate).

## Condition CRA in the form used

Every hypothesis is a consequence of Condition CRA as stated in the paper, in some cases a
specialization of it to the sequences `δₙ = R/rₙ` that the proofs use, except the finiteness
conditions `hd2`, `hd4`, `hmint` (implicit in the paper) and the measurability conditions below.

* (ii): `θ₀` interior, `ball θ₀ η ⊆ Θ`.
* (iii): `d̄ₙ^δ` (`dbar`) is a measurable envelope of `𝒟ₙ^δ = {mₙ(·, θ) − mₙ(·, θ₀) : θ ∈ Θ,
  ‖θ − θ₀‖ ≤ δ}` (`incrClass`, `hd`), square integrable for every `n` and `δ` (`hd2`; for
  `δ ≥ η` this uses the envelope part of Condition CRA (i): the paper's envelopes satisfy
  `d̄ₙ^δ ≤ 2m̄ₙ` and `qₙE m̄ₙ(z)² = O(1)`; finiteness for small `n` is implicit in the paper).
  The moment condition `qₙ sup_{0 < δ' ≤ δ} E[d̄ₙ^{δ'}(z)²/δ'] = O(1)` is `hmom`. Uniform
  manageability of `𝒟ₙ^δ` for the envelopes `d̄ₙ^δ` enters through its consequence for the
  library's uniform entropy integral
  (`hent`): `J(x, 𝒟ₙ^δ | d̄ₙ^δ) ≤ J₀(x)` for all large `n` and `0 < δ < η`, with `J₀(x) → 0` as
  `x ↓ 0`. Manageability (Pollard (1990), §7; Kim and Pollard (1990), p. 199) bounds the
  packing numbers `D(x|α ⊙ d̄|, α ⊙ 𝒟)` in `ℝⁿ` by a deterministic `λ(x)`, `0 < x ≤ 1`, with
  `∫₀¹ √(log λ(x)) dx < ∞`, for all weights `α`; equal weights give the packing numbers in
  `L₂(ℙₙ)` used by the library, and packing numbers are nonincreasing in the radius, so
  `J₀(x) = ∫₀^x √(log(1 + λ(min(u, 1)))) du` works. Manageability is not defined in the library.
* (iv): the covariance display at `θ = θ₀` and `δₙ = 1/rₙ` (`hcov`), and
  `qₙ³rₙ⁻¹E[d̄ₙ^{δₙ}(z)⁴] = o(1)` for `δₙ = R/rₙ` (`hlyap`, with `hd4` the finiteness of the
  fourth moments, implicit in the paper). The positivity condition on `C₀` is not needed.
* (v): the truncated second moment display for `δₙ = R/rₙ` and `δ = δₙ` (`htail`) and the
  `L₁`-Lipschitz bound on `Θ₀^{δₙ}` for `δₙ = R/rₙ` (`hlip`).
* `Qₙ(s) = o(√n)` (`hQ`) as in the statement of Lemma A.4; in display (9) it is derived from
  Lemma A.2.

Measurability: the paper leaves the measurability of the classes implicit (Pollard's
permissibility). Lemma A.5 and the combined theorem take the measurability conditions of the
library's Theorem 2.11.24 for the localized classes (`hsep`: pointwise separability; `hmeas`:
measurable symmetrized suprema). Lemma A.4 needs neither these, nor the moment, entropy or
measurability parts of (iii), nor (v).

## Route compared with the paper

* Lemma A.4: the paper uses the Cramér–Wold device and Lyapunov's condition; here the
  multivariate Lindeberg–Feller theorem of the library
  (`weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope`) with the envelope
  `n^{-1/2}rₙ²d̄ₙ^{R/rₙ}`, whose Lindeberg condition follows from (iv) by Markov's inequality.
* Lemma A.5: the paper follows J. Kim and D. Pollard, *Cube root asymptotics*, Ann. Statist.
  18 (1990), 191–219, Lemma 4.6, with Pollard's maximal inequality; here the asymptotic
  equicontinuity part of Theorem 2.11.24
  (`asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy`), whose hypotheses are
  derived from (iii) and (v): `‖Fₙ‖²_{P,2} = rₙqₙE[d̄ₙ^{R/rₙ}(z)²] ≤ AR`, the Lindeberg condition
  from (v), the `L₂` continuity condition from (v) by the truncation of the proof of Lemma A.5,
  and the uniform entropy condition from (iii) and `uniformEntropyIntegral_image_const_mul_le`.
  No maximal inequality is assumed.
* The combined statement is Theorem 2.11.24 (`ChangingClassUniformEntropy.exists_weakConv`) with
  the limit identified by Lemma 1.5.3, as in `weakConv_localCrit_of_changingClass`.

## Deviations

* `Θ` lies in a real normed space `E` (the paper: `ℝᵈ`); display (9) needs `E` proper.
* The limit `G₀` enters, as in `weakConv_estimator_argmax_of_CRA`, as a process whose
  restrictions to compacta are tight in `ℓ^∞(K)` with centred Gaussian marginals of covariance
  `C₀`; the existence of such a version is not proved.

## Not formalized

* Here: Lemmas A.9–A.10 (the bootstrap analogues: conditional finite-dimensional convergence
  and conditional equicontinuity). They are in `EmpiricalProcess.Literature.CubeRootBootstrapA9`
  and `EmpiricalProcess.Literature.CubeRootBootstrapA10` (the latter through the changing-laws
  form of Theorem 2.11.24 applied to the resampling laws), with display (10). Lemma A.8 (rate
  of `θ̃*ₙ − θ̂ₙ`) is in `EmpiricalProcess.Literature.CubeRootBootstrapA8`.
* A nondegenerate instance of Lemma A.5 or of display (9): it needs the uniform entropy bound and
  the measurability conditions for a class of indicator functions (as for the maximum score
  estimator); the examples here are a nondegenerate instance of Lemma A.4 and a degenerate
  instance of the combined theorem. The scaling of the Lemma A.4 example (`rₙ = qₙ = √n`)
  violates Condition CRA (v); an instance of Lemma A.5 would use `qₙ = 1`, `rₙ = n^{1/3}`,
  `mₙ(z, θ) = 1{z ≤ θ}` under `U[0, 1]`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Scaling of the uniform entropy integral -/

section Scaling

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `J(δ, c𝓕 | cF) ≤ J(δ, 𝓕 | F)` for `c > 0` (in fact equality holds). -/
theorem uniformEntropyIntegral_image_const_mul_le {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {c : ℝ}
    (hc : 0 < c) (δ : ℝ) :
    uniformEntropyIntegral ((fun g z => c * g z) '' 𝓕) (fun z => c * F z) δ ≤
      uniformEntropyIntegral 𝓕 F δ := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  set Q := empiricalMeasure y
  have hnorm : ∀ g : 𝒳 → ℝ, eLpNorm (fun z => c * g z) 2 Q = ENNReal.ofReal c * eLpNorm g 2 Q := by
    intro g
    have h := eLpNorm_const_smul c g 2 Q
    rw [Real.enorm_eq_ofReal hc.le] at h
    exact h
  have hy' : eLpNorm F 2 Q ≠ 0 := by
    rw [hnorm] at hy
    exact right_ne_zero_of_mul hy
  refine le_trans ?_ (sampleEntropyIntegral_le_uniform 𝓕 F y hy' δ)
  unfold sampleEntropyIntegral
  refine lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2 ?_)
  set a := (eLpNorm F 2 Q).toReal
  have hca : (eLpNorm (fun z => c * F z) 2 Q).toReal = c * a := by
    rw [hnorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  rw [hca]
  refine lpPackingNumber_le_of_mapsTo (fun g z => c⁻¹ * g z) ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    convert hg using 1
    funext z
    field_simp
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ hlt
    have hfg : (fun z => c * g z) - (fun z => c * g' z) = fun z => c * (g - g') z := by
      funext z; simp only [Pi.sub_apply]; ring
    have hφ : (fun z => c⁻¹ * (c * g z)) - (fun z => c⁻¹ * (c * g' z)) = g - g' := by
      funext z; simp only [Pi.sub_apply]; field_simp
    simp only at hlt ⊢
    rw [hfg, hnorm] at hlt
    rw [hφ]
    have he : ((u * (c * a)).toNNReal : ℝ≥0∞) =
        ENNReal.ofReal c * ((u * a).toNNReal : ℝ≥0∞) := by
      change ENNReal.ofReal (u * (c * a)) = ENNReal.ofReal c * ENNReal.ofReal (u * a)
      rw [← ENNReal.ofReal_mul hc.le]
      ring_nf
    rw [he] at hlt
    by_contra hle
    push Not at hle
    exact absurd (mul_le_mul_right hle _) (not_le.2 hlt)

end Scaling


/-! ### The localized classes of Condition CRA -/

section Classes

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The class `𝒟ₙ^δ = {mₙ(·, θ) − mₙ(·, θ₀) : θ ∈ Θ, ‖θ − θ₀‖ ≤ δ}` of Condition CRA (iii)
(p. 2208), for one `n` (`m = mₙ`). -/
def incrClass (Θ : Set E) (θ0 : E) (m : E → 𝒳 → ℝ) (δ : ℝ) : Set (𝒳 → ℝ) :=
  (fun θ z => m θ z - m θ0 z) '' {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ δ}

/-- The localized classes of the proof of Lemma A.4 (online appendix, p. 4), indexed by `s ∈ K`:
`z ↦ n^{-1/2} rₙ² (mₙ(z, θ₀ + s/rₙ) − mₙ(z, θ₀)) 1{θ₀ + s/rₙ ∈ Θ}`. When `nqₙ = rₙ³` this is
`n^{-1/2} ψₙ(z; s)` up to the centring, with the paper's `ψₙ`; it is `localCritClass` with the
criterion `mₙ` of the `n`-th sample. -/
noncomputable def cubeRootClass (Θ : Set E) (r : ℕ → ℝ) (θ0 : E) (m : ℕ → E → 𝒳 → ℝ)
    (K : Set E) (n : ℕ) (s : K) (z : 𝒳) : ℝ :=
  localCritClass Θ (fun k => r k ^ 2) r (fun _ => θ0) (m n) K n s z

/-- The envelope `n^{-1/2} rₙ² d̄ₙ^{R/|rₙ|}` of `cubeRootClass` on `K ⊆ {‖s‖ ≤ R}`. -/
noncomputable def cubeRootEnvelope (r : ℕ → ℝ) (dbar : ℕ → ℝ → 𝒳 → ℝ) (R : ℝ) (n : ℕ)
    (z : 𝒳) : ℝ :=
  (Real.sqrt n)⁻¹ * r n ^ 2 * dbar n (R / |r n|) z

variable {Θ : Set E} {r : ℕ → ℝ} {θ0 : E} {m : ℕ → E → 𝒳 → ℝ} {K : Set E}

omit [MeasurableSpace 𝒳] in
/-- On `{θ₀ + s/rₙ ∈ Θ}` the localized class is `n^{-1/2}rₙ²(mₙ(·, θ₀ + s/rₙ) − mₙ(·, θ₀))`. -/
theorem cubeRootClass_of_mem {n : ℕ} {s : K} (h : θ0 + (r n)⁻¹ • (s : E) ∈ Θ) (z : 𝒳) :
    cubeRootClass Θ r θ0 m K n s z =
      (Real.sqrt n)⁻¹ * r n ^ 2 * (m n (θ0 + (r n)⁻¹ • (s : E)) z - m n θ0 z) := by
  simp only [cubeRootClass, localCritClass, indicator_of_mem h]
  ring

omit [MeasurableSpace 𝒳] in
/-- Off `{θ₀ + s/rₙ ∈ Θ}` the localized class vanishes. -/
theorem cubeRootClass_of_notMem {n : ℕ} {s : K} (h : θ0 + (r n)⁻¹ • (s : E) ∉ Θ) (z : 𝒳) :
    cubeRootClass Θ r θ0 m K n s z = 0 := by
  simp only [cubeRootClass, localCritClass, indicator_of_notMem h, mul_zero]

omit [NormedSpace ℝ E] in
private theorem norm_add_sub_cancel_left (a b : E) : ‖a + b - a‖ = ‖b‖ := by
  rw [add_sub_cancel_left]

/-- `‖ρ⁻¹ s‖ ≤ R/|ρ|` when `‖s‖ ≤ R`. -/
theorem norm_inv_smul_le_div_abs {ρ R : ℝ} {s : E} (hs : ‖s‖ ≤ R) : ‖ρ⁻¹ • s‖ ≤ R / |ρ| := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (abs_nonneg _))

/-- The localized class functions are measurable when the criteria are. -/
theorem measurable_cubeRootClass (hm : ∀ n θ, Measurable (m n θ)) (n : ℕ) (s : K) :
    Measurable (cubeRootClass Θ r θ0 m K n s) := by
  by_cases h : θ0 + (r n)⁻¹ • (s : E) ∈ Θ
  · rw [show cubeRootClass Θ r θ0 m K n s = fun z => (Real.sqrt n)⁻¹ * r n ^ 2 *
        (m n (θ0 + (r n)⁻¹ • (s : E)) z - m n θ0 z) from funext (cubeRootClass_of_mem h)]
    exact measurable_const.mul ((hm n _).sub (hm n θ0))
  · rw [show cubeRootClass Θ r θ0 m K n s = fun _ => 0 from funext (cubeRootClass_of_notMem h)]
    exact measurable_const

omit [MeasurableSpace 𝒳] in
/-- `cubeRootEnvelope` is an envelope of `cubeRootClass` on `K ⊆ {‖s‖ ≤ R}`, when `d̄ₙ^δ`
dominates `|mₙ(·, θ) − mₙ(·, θ₀)|` on `{θ ∈ Θ : ‖θ − θ₀‖ ≤ δ}`. -/
theorem abs_cubeRootClass_le {dbar : ℕ → ℝ → 𝒳 → ℝ} (hθ0 : θ0 ∈ Θ)
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    {R : ℝ} (hR : 0 ≤ R) (hK : ∀ s ∈ K, ‖s‖ ≤ R) (n : ℕ) (s : K) (z : 𝒳) :
    |cubeRootClass Θ r θ0 m K n s z| ≤ cubeRootEnvelope r dbar R n z := by
  unfold cubeRootEnvelope
  by_cases h : θ0 + (r n)⁻¹ • (s : E) ∈ Θ
  · rw [cubeRootClass_of_mem h, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (hd n _ _ h ?_ z) (by positivity)
    rw [norm_add_sub_cancel_left]
    exact norm_inv_smul_le_div_abs (hK s s.2)
  · rw [cubeRootClass_of_notMem h, abs_zero]
    have h0 := hd n (R / |r n|) θ0 hθ0 (by rw [sub_self, norm_zero]; positivity) z
    rw [sub_self, abs_zero] at h0
    positivity

omit [MeasurableSpace 𝒳] in
/-- The localized class lies in the dilation `n^{-1/2} rₙ² 𝒟ₙ^{R/|rₙ|}` of the class of
Condition CRA (iii). -/
theorem range_cubeRootClass_subset (hθ0 : θ0 ∈ Θ) {R : ℝ} (hR : 0 ≤ R)
    (hK : ∀ s ∈ K, ‖s‖ ≤ R) (n : ℕ) :
    range (cubeRootClass Θ r θ0 m K n) ⊆ (fun g z => (Real.sqrt n)⁻¹ * r n ^ 2 * g z) ''
      incrClass Θ θ0 (m n) (R / |r n|) := by
  rintro _ ⟨s, rfl⟩
  by_cases h : θ0 + (r n)⁻¹ • (s : E) ∈ Θ
  · refine ⟨_, ⟨θ0 + (r n)⁻¹ • (s : E), ⟨h, ?_⟩, rfl⟩, (funext (cubeRootClass_of_mem h)).symm⟩
    rw [norm_add_sub_cancel_left]
    exact norm_inv_smul_le_div_abs (hK s s.2)
  · refine ⟨_, ⟨θ0, ⟨hθ0, by rw [sub_self, norm_zero]; positivity⟩, rfl⟩, ?_⟩
    funext z
    simp only [sub_self, mul_zero]
    exact (cubeRootClass_of_notMem h z).symm

end Classes

/-! ### Elementary helpers -/

section Helpers

private theorem exists_forall_le_of_eventually {u : ℕ → ℝ≥0∞} (hfin : ∀ n, u n ≠ ⊤) {B : ℝ≥0}
    (h : ∀ᶠ n in atTop, u n ≤ B) : ∃ C : ℝ≥0, ∀ n, u n ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨B + ∑ k ∈ Finset.range N, (u k).toNNReal, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · rw [← ENNReal.coe_toNNReal (hfin n)]
    refine ENNReal.coe_le_coe.2 ?_
    exact (Finset.single_le_sum (fun k _ => (zero_le : (0 : ℝ≥0) ≤ (u k).toNNReal))
      (Finset.mem_range.2 hn)).trans
      le_add_self
  · exact (hN n hn).trans (ENNReal.coe_le_coe.2 le_self_add)

private theorem tendsto_zero_of_forall_le_ofReal {u : ℕ → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal ε) : Tendsto u atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hne
  · exact Eventually.of_forall fun _ => le_top
  · filter_upwards [h ε.toReal (ENNReal.toReal_pos hε.ne' hne)] with n hn
    rwa [ENNReal.ofReal_toReal hne] at hn

/-- `(n^{-1/2} r²)² = r q` when `nq = r³`. -/
private theorem sq_inv_sqrt_mul_sq {n : ℕ} {r q : ℝ} (hn : 0 < n) (hrq : (n : ℝ) * q = r ^ 3) :
    ((Real.sqrt n)⁻¹ * r ^ 2) ^ 2 = r * q := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [mul_pow, inv_pow, Real.sq_sqrt hn'.le]
  field_simp
  linear_combination (-r) * hrq

/-- `n^{-1/2} r² · r = q √n` when `nq = r³`. -/
private theorem inv_sqrt_mul_sq_mul {n : ℕ} {r q : ℝ} (hn : 0 < n) (hrq : (n : ℝ) * q = r ^ 3) :
    (Real.sqrt n)⁻¹ * r ^ 2 * r = q * Real.sqrt n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  field_simp
  linear_combination (-q) * hss - hrq

end Helpers


/-! ### The hypotheses of Theorem 2.11.24 from Condition CRA (iii) and (v) -/

section Bundle

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The changing-class hypotheses from Condition CRA (iii) and (v)**: the localized classes
`cubeRootClass` on a compact `K` satisfy the hypotheses of van der Vaart and Wellner (2023),
Theorem 2.11.24 (p. 312), bundled as `ChangingClassUniformEntropy`, with the envelope
`Fₙ = n^{-1/2}rₙ²d̄ₙ^{R/|rₙ|}` (`cubeRootEnvelope`, `K ⊆ {‖s‖ ≤ R}`).

Hypotheses (see the module docstring): `θ₀` interior (`hint`), `rₙ → ∞`, `nqₙ = rₙ³`, `qₙ > 0`;
Condition CRA (iii): envelopes `hd`, `hd2`, moments `hmom`, uniform entropy `hent`; Condition
CRA (v): `htail`, `hlip`; the measurability conditions `hsep`, `hmeas` of the library's
Theorem 2.11.24, which the paper leaves implicit. The proof of the `L₂` continuity condition is
the truncation argument of the proof of Lemma A.5 (online appendix, p. 5):
`(mₙ(z, θ) − mₙ(z, θ'))² ≤ 2(C/qₙ)|mₙ(z, θ) − mₙ(z, θ')| + 4d̄ₙ²1{qₙd̄ₙ > C}`.

Non-vacuity: `weakConv_localize_of_CRA_example` (degenerate). -/
theorem changingClassUniformEntropy_cubeRootClass (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {K : Set E} (hK : IsCompact K)
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool, Measurable fun x =>
      indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ)
        (x, e)) :
    ChangingClassUniformEntropy P (cubeRootClass Θ r θ0 m K) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  set R := max R0 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : ∀ s ∈ K, ‖s‖ ≤ R := fun s hs => (hR0 s hs).trans (le_max_left _ _)
  set F := cubeRootEnvelope r dbar R with hFdef
  have hfF := abs_cubeRootClass_le (r := r) (m := m) hθ0 hd hR.le hKR
  have hrpos := hr.eventually_gt_atTop 0
  have hRr : Tendsto (fun n => R / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  have hsmall := hRr.eventually (gt_mem_nhds hη)
  have hmemn : ∀ n, 0 < r n → R / r n < η → ∀ s : K, θ0 + (r n)⁻¹ • (s : E) ∈ ball θ0 η := by
    intro n hrn hRn s
    rw [mem_ball_iff_norm, norm_add_sub_cancel_left]
    exact lt_of_le_of_lt ((norm_inv_smul_le_div_abs (hKR s s.2)).trans_eq
      (by rw [abs_of_pos hrn])) hRn
  have hdist : ∀ n, 0 < r n → ∀ s : K, ‖θ0 + (r n)⁻¹ • (s : E) - θ0‖ ≤ R / r n := by
    intro n hrn s
    rw [norm_add_sub_cancel_left]
    exact (norm_inv_smul_le_div_abs (hKR s s.2)).trans_eq (by rw [abs_of_pos hrn])
  have hFeq : ∀ n, 0 < r n → ∀ z,
      F n z = (Real.sqrt n)⁻¹ * r n ^ 2 * dbar n (R / r n) z := by
    intro n hrn z
    simp only [hFdef, cubeRootEnvelope, abs_of_pos hrn]
  have hF2 : ∀ n, MemLp (F n) 2 P := fun n => (hd2 n _).const_mul _
  have hindm : ∀ n δ C, MeasurableSet {z | C < q n * dbar n δ z} := fun n δ C =>
    measurableSet_lt measurable_const ((hdm n δ).const_mul (q n))
  have hindInt : ∀ n δ C, Integrable ({z | C < q n * dbar n δ z}.indicator
      (fun z => dbar n δ z ^ 2)) P := fun n δ C =>
    (hd2 n δ).integrable_sq.indicator (hindm n δ C)
  -- the tail of the envelope in the normalized form `rₙqₙ E[d̄² 1{qₙd̄ > C}]`
  have htail' : ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ C', C ≤ C' → ∀ᶠ n in atTop,
      r n * q n * ∫ z, {z | C' < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P ≤ ε := by
    intro ε hε
    obtain ⟨C, hC⟩ := htail R hR (ε / R) (by positivity)
    refine ⟨max C 0, le_max_right _ _, fun C' hC' => ?_⟩
    filter_upwards [hC, hrpos, hq] with n hn hrn hqn
    have hRrn : 0 < R / r n := div_pos hR hrn
    have hmono : ∫ z, {z | C' < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P ≤ ∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P :=
      integral_mono_of_nonneg (ae_of_all _ fun z => indicator_nonneg (fun _ _ => sq_nonneg _) _)
        (hindInt n _ C) (ae_of_all _ fun z => indicator_le_indicator_of_subset
          (fun z hz => lt_of_le_of_lt ((le_max_left C 0).trans hC') hz)
          (fun _ => sq_nonneg _) z)
    have h1 := (div_le_iff₀ hRrn).1 hn
    calc r n * q n * ∫ z, {z | C' < q n * dbar n (R / r n) z}.indicator
          (fun z => dbar n (R / r n) z ^ 2) z ∂P
        ≤ r n * (q n * ∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
          (fun z => dbar n (R / r n) z ^ 2) z ∂P) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hqn.le) hrn.le
      _ ≤ r n * (ε / R * (R / r n)) := mul_le_mul_of_nonneg_left h1 hrn.le
      _ = ε := by field_simp
  refine ⟨measurable_cubeRootClass hm, ⟨F, fun n => (hdm n _).const_mul _, hfF, ?_, ?_, ?_⟩, ?_,
    hsep, hmeas⟩
  · -- `‖Fₙ‖_{P,2} = O(1)`
    refine exists_forall_le_of_eventually (fun n => (hF2 n).eLpNorm_lt_top.ne)
      (B := (Real.sqrt (max A 0 * R)).toNNReal) ?_
    filter_upwards [eventually_gt_atTop 0, hrpos, hq, hrq, hsmall, hmom]
      with n hn hrn hqn hrqn hRn hmomn
    rw [eLpNorm_two_eq_ofReal_sqrt (hF2 n)]
    change _ ≤ ENNReal.ofReal (Real.sqrt (max A 0 * R))
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have hc2 := sq_inv_sqrt_mul_sq hn hrqn
    have hm' := hmomn (R / r n) (div_pos hR hrn) hRn
    calc ∫ z, F n z ^ 2 ∂P = r n * (q n * ∫ z, dbar n (R / r n) z ^ 2 ∂P) := by
          simp_rw [hFeq n hrn, mul_pow]
          rw [integral_const_mul, ← mul_pow, hc2, mul_assoc]
      _ ≤ r n * (A * (R / r n)) := mul_le_mul_of_nonneg_left hm' hrn.le
      _ = A * R := by field_simp
      _ ≤ max A 0 * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le
  · -- the Lindeberg condition
    intro η' hη'
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨C, hC0, hC⟩ := htail' (ε / 2) (half_pos hε)
    have hηr := (hr.const_mul_atTop hη').eventually_ge_atTop C
    filter_upwards [eventually_gt_atTop 0, hrpos, hq, hrq, hC C le_rfl, hηr]
      with n hn hrn hqn hrqn hCn hηn
    have hnonneg : 0 ≤ ∫ z, {x : ℝ | η' * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P :=
      integral_nonneg fun z => indicator_nonneg (fun x _ => sq_nonneg x) _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    set c := (Real.sqrt n)⁻¹ * r n ^ 2 with hc
    set d := dbar n (R / r n) with hd'
    have hcpos : 0 < c := by
      have : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
      positivity
    have hcr : c * r n = q n * Real.sqrt n := inv_sqrt_mul_sq_mul hn hrqn
    have hpt : ∀ z, {x : ℝ | η' * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ≤
        c ^ 2 * {z | C < q n * d z}.indicator (fun z => d z ^ 2) z := by
      intro z
      rw [hFeq n hrn z]
      by_cases hx : η' * Real.sqrt n < c * d z
      · rw [indicator_of_mem (show c * d z ∈ {x : ℝ | η' * Real.sqrt n < x} from hx)]
        have hz : C < q n * d z := by
          have h1 : c * (η' * r n) < c * (q n * d z) := by
            have : c * (η' * r n) = q n * (η' * Real.sqrt n) := by
              rw [mul_left_comm, hcr]; ring
            rw [this]
            have h2 : q n * (η' * Real.sqrt n) < q n * (c * d z) :=
              mul_lt_mul_of_pos_left hx hqn
            linarith
          exact lt_of_le_of_lt hηn (lt_of_mul_lt_mul_left h1 hcpos.le)
        rw [indicator_of_mem (show z ∈ {z | C < q n * d z} from hz)]
        exact (mul_pow c (d z) 2).le
      · rw [indicator_of_notMem (show c * d z ∉ {x : ℝ | η' * Real.sqrt n < x} from hx)]
        exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
    calc ∫ z, {x : ℝ | η' * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P
        ≤ ∫ z, c ^ 2 * {z | C < q n * d z}.indicator (fun z => d z ^ 2) z ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun z => indicator_nonneg
            (fun x _ => sq_nonneg x) _) ((hindInt n _ C).const_mul _) (ae_of_all _ hpt)
      _ = r n * q n * ∫ z, {z | C < q n * d z}.indicator (fun z => d z ^ 2) z ∂P := by
          rw [integral_const_mul, sq_inv_sqrt_mul_sq hn hrqn]
      _ ≤ ε / 2 := hCn
      _ < ε := half_lt_self hε
  · -- the uniform entropy condition
    intro δ hδa hδp hδ0
    have hδw : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => NNReal.coe_pos.2 (hδp n)⟩
      simpa using NNReal.tendsto_coe.2 hδ0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hJ0.comp hδw)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0, hrpos, hsmall, hent] with n hn hrn hRn hentn
    have hc : 0 < (Real.sqrt n)⁻¹ * r n ^ 2 := by
      have : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
      positivity
    have hsub := range_cubeRootClass_subset (r := r) (m := m) (K := K) hθ0 hR.le hKR n
    rw [abs_of_pos hrn] at hsub
    have hFn : F n = fun z => (Real.sqrt n)⁻¹ * r n ^ 2 * dbar n (R / r n) z :=
      funext (hFeq n hrn)
    rw [hFn]
    exact (uniformEntropyIntegral_mono_set hsub _ _).trans
      ((uniformEntropyIntegral_image_const_mul_le hc _).trans
        (hentn _ (div_pos hR hrn) hRn _))
  · -- the `L₂` condition of (2.11.23)
    intro δ hδa hδp hδ0
    refine tendsto_zero_of_forall_le_ofReal fun ε hε => ?_
    obtain ⟨C, hC0, hC⟩ := htail' (ε / 8) (by positivity)
    obtain ⟨L, hL⟩ := hlip R hR
    set L' := max L 0 with hL'
    have hL'0 : 0 ≤ L' := le_max_right _ _
    have hδt : Tendsto (fun n => 2 * C * L' * (δ n : ℝ)) atTop (𝓝 0) := by
      simpa using (NNReal.tendsto_coe.2 hδ0).const_mul (2 * C * L')
    filter_upwards [eventually_gt_atTop 0, hrpos, hq, hrq, hsmall, hC C le_rfl, hL,
      hδt.eventually (ge_mem_nhds (half_pos hε))]
      with n hn hrn hqn hrqn hRn hCn hLn hδn
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ENNReal.ofReal_le_ofReal ?_
    set c := (Real.sqrt n)⁻¹ * r n ^ 2 with hc
    set θs := θ0 + (r n)⁻¹ • (s : E) with hθs
    set θt := θ0 + (r n)⁻¹ • (t : E) with hθt
    set d := dbar n (R / r n) with hd'
    have hs := hint (hmemn n hrn hRn s)
    have ht := hint (hmemn n hrn hRn t)
    have hfeq : ∀ z, cubeRootClass Θ r θ0 m K n s z - cubeRootClass Θ r θ0 m K n t z =
        c * (m n θs z - m n θt z) := fun z => by
      rw [cubeRootClass_of_mem hs, cubeRootClass_of_mem ht]; ring
    have hc2 : c ^ 2 = r n * q n := sq_inv_sqrt_mul_sq hn hrqn
    have habs : ∀ z, |m n θs z - m n θt z| ≤ 2 * d z := by
      intro z
      have h1 := hd n _ θs hs (hdist n hrn s) z
      have h2 := hd n _ θt ht (hdist n hrn t) z
      calc |m n θs z - m n θt z| = |(m n θs z - m n θ0 z) - (m n θt z - m n θ0 z)| := by
            ring_nf
        _ ≤ |m n θs z - m n θ0 z| + |m n θt z - m n θ0 z| := abs_sub _ _
        _ ≤ 2 * d z := by linarith
    set ind := {z | C < q n * d z}.indicator (fun z => d z ^ 2) with hind
    have hpt : ∀ z, (m n θs z - m n θt z) ^ 2 ≤
        2 * (C / q n) * |m n θs z - m n θt z| + 4 * ind z := by
      intro z
      have ha := habs z
      have ha0 := abs_nonneg (m n θs z - m n θt z)
      have hsq := sq_abs (m n θs z - m n θt z)
      by_cases hz : C < q n * d z
      · rw [hind, indicator_of_mem (show z ∈ {z | C < q n * d z} from hz)]
        have : 0 ≤ 2 * (C / q n) * |m n θs z - m n θt z| := by positivity
        nlinarith
      · rw [hind, indicator_of_notMem (show z ∉ {z | C < q n * d z} from hz)]
        push Not at hz
        have hdz : d z ≤ C / q n := by rw [le_div_iff₀ hqn]; linarith
        nlinarith
    have hdInt : Integrable d P := (hd2 n _).integrable one_le_two
    have haInt : Integrable (fun z => |m n θs z - m n θt z|) P :=
      (hdInt.const_mul 2).mono'
        (continuous_abs.measurable.comp ((hm n θs).sub (hm n θt))).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact habs z)
    have hI : ∫ z, (m n θs z - m n θt z) ^ 2 ∂P ≤
        2 * (C / q n) * ∫ z, |m n θs z - m n θt z| ∂P + 4 * ∫ z, ind z ∂P := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (haInt.const_mul _) ((hindInt n _ C).const_mul _)]
      exact integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
        ((haInt.const_mul _).add ((hindInt n _ C).const_mul _)) (ae_of_all _ hpt)
    have hLip : r n * ∫ z, |m n θs z - m n θt z| ∂P ≤ L' * (δ n : ℝ) := by
      have h1 := hLn θs θt (hdist n hrn s) (hdist n hrn t)
      have h2 : ‖θs - θt‖ ≤ (r n)⁻¹ * δ n := by
        rw [hθs, hθt, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos hrn]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hrn.le)
        have : dist (s : E) t < δ n := hst
        rw [dist_eq_norm] at this
        exact this.le
      have h3 : ∫ z, |m n θs z - m n θt z| ∂P ≤ L' * ((r n)⁻¹ * δ n) :=
        h1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h2 hL'0))
      calc r n * ∫ z, |m n θs z - m n θt z| ∂P ≤ r n * (L' * ((r n)⁻¹ * δ n)) :=
            mul_le_mul_of_nonneg_left h3 hrn.le
        _ = L' * δ n := by field_simp
    have hX0 : 0 ≤ ∫ z, |m n θs z - m n θt z| ∂P := integral_nonneg fun z => abs_nonneg _
    have hfeq' : ∫ z, (cubeRootClass Θ r θ0 m K n s z - cubeRootClass Θ r θ0 m K n t z) ^ 2 ∂P
        = r n * q n * ∫ z, (m n θs z - m n θt z) ^ 2 ∂P := by
      simp_rw [hfeq, mul_pow]
      rw [integral_const_mul, hc2]
    rw [hfeq']
    have hstep : r n * q n * ∫ z, (m n θs z - m n θt z) ^ 2 ∂P ≤
        2 * C * (r n * ∫ z, |m n θs z - m n θt z| ∂P) + 4 * (r n * q n * ∫ z, ind z ∂P) := by
      have h := mul_le_mul_of_nonneg_left hI (mul_pos hrn hqn).le
      calc _ ≤ r n * q n * (2 * (C / q n) * ∫ z, |m n θs z - m n θt z| ∂P +
            4 * ∫ z, ind z ∂P) := h
        _ = _ := by field_simp
    have hδn' : 2 * C * L' * (δ n : ℝ) ≤ ε / 2 := hδn
    have hCn' : r n * q n * ∫ z, ind z ∂P ≤ ε / 8 := hCn
    nlinarith [mul_le_mul_of_nonneg_left hLip (by positivity : (0 : ℝ) ≤ 2 * C)]

end Bundle


/-! ### Lemmas A.4 and A.5 -/

section Limit

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace 𝒳] in
private theorem eventually_add_inv_smul_mem_ball {θ0 : E} {η : ℝ} (hη : 0 < η) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (s : E) : ∀ᶠ n in atTop, θ0 + (r n)⁻¹ • s ∈ ball θ0 η := by
  have h : Tendsto (fun n => ‖s‖ / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  filter_upwards [h.eventually (gt_mem_nhds hη), hr.eventually_gt_atTop 0] with n hn hrn
  rw [mem_ball_iff_norm, norm_add_sub_cancel_left]
  exact lt_of_le_of_lt ((norm_inv_smul_le_div_abs le_rfl).trans_eq (by rw [abs_of_pos hrn])) hn

/-- The localized class functions are square integrable. -/
theorem memLp_cubeRootClass (P : Measure 𝒳) {Θ : Set E} {θ0 : E} {r : ℕ → ℝ}
    {m : ℕ → E → 𝒳 → ℝ} {dbar : ℕ → ℝ → 𝒳 → ℝ} (hθ0 : θ0 ∈ Θ)
    (hm : ∀ n θ, Measurable (m n θ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {K : Set E} (hK : IsCompact K) (n : ℕ) (s : K) :
    MemLp (cubeRootClass Θ r θ0 m K n s) 2 P := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  have hKR : ∀ s ∈ K, ‖s‖ ≤ max R0 0 := fun s hs => (hR0 s hs).trans (le_max_left _ _)
  have hG : MemLp (cubeRootEnvelope r dbar (max R0 0) n) 2 P := (hd2 n _).const_mul _
  exact memLp_two_of_abs_le_envelope (W := fun y t => cubeRootClass Θ r θ0 m K n t y)
    (fun t => measurable_cubeRootClass hm n t) hG
    (fun y t => abs_cubeRootClass_le hθ0 hd (le_max_right _ _) hKR n t y) s

/-- **The covariance input of Lemma A.4** (online appendix, p. 4): if Condition CRA (iv) holds in
the form `rₙqₙ E[(mₙ(z, θ₀ + s/rₙ) − mₙ(z, θ₀))(mₙ(z, θ₀ + t/rₙ) − mₙ(z, θ₀))] → C₀(s, t)`
(`hcov`; the paper's display at `θ = θ₀`, `δₙ = 1/rₙ`, which it implies) and
`Qₙ(s) = rₙ²(Mₙ(θ₀ + s/rₙ) − Mₙ(θ₀)) = o(√n)` (`hQ`, as in Lemma A.4), then the covariances of the
localized classes `cubeRootClass` converge to `C₀`. -/
theorem tendsto_covariance_cubeRootClass (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ}
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0))
    (K : Set E) (s t : K) :
    Tendsto (fun n => ∫ z, (cubeRootClass Θ r θ0 m K n s z -
      ∫ z', cubeRootClass Θ r θ0 m K n s z' ∂P) * (cubeRootClass Θ r θ0 m K n t z -
      ∫ z', cubeRootClass Θ r θ0 m K n t z' ∂P) ∂P) atTop (𝓝 (C0 s t)) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hlim := (hcov s t).sub ((hQ s).mul (hQ t))
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hrq, eventually_add_inv_smul_mem_ball hη hr (s : E),
    eventually_add_inv_smul_mem_ball hη hr (t : E)] with n hn hrqn hs ht
  have hs' := hint hs
  have ht' := hint ht
  have hc2 : ((Real.sqrt n)⁻¹ * r n ^ 2) ^ 2 = r n * q n := sq_inv_sqrt_mul_sq hn hrqn
  have hmemA : ∀ v : E, θ0 + (r n)⁻¹ • v ∈ Θ →
      MemLp (fun z => m n (θ0 + (r n)⁻¹ • v) z - m n θ0 z) 2 P := fun v hv =>
    (hd2 n ‖θ0 + (r n)⁻¹ • v - θ0‖).of_le ((hm n _).sub (hm n θ0)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hd n _ _ hv le_rfl z).trans (le_abs_self _))
  have hf : ∀ v : K, θ0 + (r n)⁻¹ • (v : E) ∈ Θ → cubeRootClass Θ r θ0 m K n v =
      fun z => (Real.sqrt n)⁻¹ * r n ^ 2 * (m n (θ0 + (r n)⁻¹ • (v : E)) z - m n θ0 z) :=
    fun v hv => funext (cubeRootClass_of_mem hv)
  have hEa : ∀ v : E, θ0 + (r n)⁻¹ • v ∈ Θ →
      ∫ z, (Real.sqrt n)⁻¹ * r n ^ 2 * (m n (θ0 + (r n)⁻¹ • v) z - m n θ0 z) ∂P =
        localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) v / Real.sqrt n := by
    intro v hv
    rw [integral_const_mul, integral_sub (hmint n _ hv) (hmint n θ0 hθ0)]
    simp only [localize, indicator_of_mem hv]
    ring
  symm
  change ProbabilityTheory.covariance (cubeRootClass Θ r θ0 m K n s)
    (cubeRootClass Θ r θ0 m K n t) P = _
  rw [ProbabilityTheory.covariance_eq_sub (hf s hs' ▸ (hmemA s hs').const_mul _)
    (hf t ht' ▸ (hmemA t ht').const_mul _), hf s hs', hf t ht', hEa s hs', hEa t ht']
  simp only [Pi.mul_apply]
  congr 1
  rw [← hc2, ← integral_const_mul]
  congr 1
  funext z
  ring

/-- The empirical form of the localized criterion: for `n ≥ 1`,
`Ĝₙ(s) = n^{-1/2} ∑ᵢ (fₙ,ₛ(zᵢ) − P fₙ,ₛ)` with `fₙ,ₛ = cubeRootClass`. -/
theorem localize_empirical_eq (P : Measure 𝒳) {Θ : Set E} {θ0 : E} {r : ℕ → ℝ}
    {m : ℕ → E → 𝒳 → ℝ} (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P) {K : Set E}
    (hfint : ∀ n (s : K), Integrable (cubeRootClass Θ r θ0 m K n s) P) {n : ℕ} (hn : 0 < n)
    (x : Fin n → 𝒳) (s : K) :
    localize Θ (r n) θ0 ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s =
      (Real.sqrt n)⁻¹ * ∑ i, (cubeRootClass Θ r θ0 m K n s (x i) -
        ∫ z, cubeRootClass Θ r θ0 m K n s z ∂P) :=
  localCrit_empirical_eq P (a := fun k => r k ^ 2) (r := r) (θc := fun _ => θ0) (hmint n) K hn x
    s (hfint n s)

end Limit


/-! ### Lemma A.4, Lemma A.5 and their combination -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma A.4** (online appendix, p. 4): finite-dimensional convergence of the localized
process `Ĝₙ(s) = rₙ²((M̂ₙ − Mₙ)(θ₀ + s/rₙ) − (M̂ₙ − Mₙ)(θ₀))1{θ₀ + s/rₙ ∈ Θ}` to the centred
Gaussian law with covariance kernel `C₀`, for i.i.d. data `z₁, z₂, … ∼ P`,
`M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(zᵢ, θ)` and `Mₙ(θ) = E mₙ(z, θ)`: for `s₁, …, sₖ ∈ K`,
`(Ĝₙ(s₁), …, Ĝₙ(sₖ)) ⇝ N(0, (C₀(sⱼ, sₗ))ⱼₗ)`.

Hypotheses: `θ₀` interior, `rₙ → ∞`, `nqₙ = rₙ³`; square-integrable envelopes `d̄ₙ^δ` (`hd`,
`hd2`); Condition CRA (iv) as `hcov`, `hlyap`, `hd4` (see the module docstring); and
`Qₙ(s) = o(√n)` (`hQ`). `hd2` for `δ ≥ η` uses the envelope part of Condition CRA (i), and
finiteness for small `n` is implicit in the paper. The paper assumes Conditions CRA (iii)–(iv);
the moment, entropy and measurability parts of (iii) are not needed here, nor (v), nor the
positivity condition on `C₀`. `K` is a
nonempty compact set containing the points (any finite set of points will do).

The proof is the multivariate Lindeberg–Feller theorem
(`weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope`; the paper: the Cramér–Wold
device and Lyapunov's condition), with the Lindeberg condition from the fourth moments:
`P Fₙ²1{Fₙ > η√n} ≤ P Fₙ⁴/(η²n) = qₙ³rₙ⁻¹E[d̄ₙ^{R/rₙ}(z)⁴]/η²`.

Non-vacuity: `weakConv_coordVec_localize_of_CRA_example` (nondegenerate Gaussian limit). -/
theorem weakConv_coordVec_localize_of_CRA (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ}
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    (hd4 : ∀ R, 0 < R → ∀ᶠ n in atTop, Integrable (fun z => dbar n (R / r n) z ^ 4) P)
    (hlyap : ∀ R, 0 < R →
      Tendsto (fun n => q n ^ 3 / r n * ∫ z, dbar n (R / r n) z ^ 4 ∂P) atTop (𝓝 0))
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {GK : ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ n x (s : K), GK n x s = localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s)
    (k : ℕ) (c : Fin k → K) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => coordVec c (GK n x)) atTop
      (ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l))) := by
  have : Nonempty K := hKne.to_subtype
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  set R := max R0 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : ∀ s ∈ K, ‖s‖ ≤ R := fun s hs => (hR0 s hs).trans (le_max_left _ _)
  set F := cubeRootEnvelope r dbar R with hFdef
  have hfF := abs_cubeRootClass_le (r := r) (m := m) hθ0 hd hR.le hKR
  have hF2 : ∀ n, MemLp (F n) 2 P := fun n => (hd2 n _).const_mul _
  have hfint : ∀ n (s : K), Integrable (cubeRootClass Θ r θ0 m K n s) P := fun n s =>
    (memLp_cubeRootClass P hθ0 hm hd hd2 hK n s).integrable one_le_two
  set f := cubeRootClass Θ r θ0 m K with hfdef
  set X' : ∀ n, (Fin n → 𝒳) → LInf K := fun n x => if n = 0 then 0 else GK n x with hX'def
  have hX' : ∀ n x t, X' n x t = ∑ i, (changingClassArray f n i (x i) t -
      ∫ y, changingClassArray f n i y t ∂P) := by
    intro n x t
    rw [sum_changingClassArray_sub]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hX'def]
    · simp only [hX'def, hn.ne', ↓reduceIte]
      rw [hGK, localize_empirical_eq P hmint hfint hn x t]
  have hZ : ∀ n (i : Fin n) y t, |changingClassArray f n i y t| ≤ (Real.sqrt n)⁻¹ * F n y := by
    intro n i y t
    simp only [changingClassArray]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hfF n t y) (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hGL : ∀ η' > 0, Tendsto (fun n => ∑ _i : Fin n,
      ∫ y, {x : ℝ | η' < x}.indicator (fun x => x ^ 2) ((Real.sqrt n)⁻¹ * F n y) ∂P) atTop
      (𝓝 0) := by
    intro η' hη'
    have hlim := (hlyap R hR).div_const (η' ^ 2)
    rw [zero_div] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ => integral_nonneg fun y =>
        indicator_nonneg (fun x _ => sq_nonneg x) _) ?_
    filter_upwards [eventually_gt_atTop 0, hr.eventually_gt_atTop 0, hrq, hd4 R hR]
      with n hn hrn hrqn hd4n
    rw [sum_integral_indicator_changingClassArray P F hn η']
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hFeq : ∀ z, F n z = (Real.sqrt n)⁻¹ * r n ^ 2 * dbar n (R / r n) z := by
      intro z
      simp only [hFdef, cubeRootEnvelope, abs_of_pos hrn]
    have hF0 : ∀ z, 0 ≤ F n z := fun z => (abs_nonneg _).trans (hfF n ⟨hKne.some, hKne.some_mem⟩ z)
    have hpt : ∀ z, {x : ℝ | η' * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ≤
        (η' ^ 2 * n)⁻¹ * F n z ^ 4 := by
      intro z
      by_cases hx : η' * Real.sqrt n < F n z
      · rw [indicator_of_mem (show F n z ∈ {x : ℝ | η' * Real.sqrt n < x} from hx)]
        have hpos : 0 < η' * Real.sqrt n := mul_pos hη' (Real.sqrt_pos.2 hn')
        have hsq : (η' * Real.sqrt n) ^ 2 = η' ^ 2 * n := by
          rw [mul_pow, Real.sq_sqrt hn'.le]
        have h1 : η' ^ 2 * n < F n z ^ 2 := by
          rw [← hsq]; exact pow_lt_pow_left₀ hx hpos.le two_ne_zero
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (F n z)]
      · rw [indicator_of_notMem (show F n z ∉ {x : ℝ | η' * Real.sqrt n < x} from hx)]
        positivity
    have hint4 : Integrable (fun z => (η' ^ 2 * n)⁻¹ * F n z ^ 4) P := by
      refine (hd4n.const_mul ((η' ^ 2 * n)⁻¹ * ((Real.sqrt n)⁻¹ * r n ^ 2) ^ 4)).congr
        (ae_of_all _ fun z => ?_)
      simp only [hFeq]
      ring
    have hc2 := sq_inv_sqrt_mul_sq hn hrqn
    calc ∫ z, {x : ℝ | η' * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P
        ≤ ∫ z, (η' ^ 2 * n)⁻¹ * F n z ^ 4 ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun z => indicator_nonneg
            (fun x _ => sq_nonneg x) _) hint4 (ae_of_all _ hpt)
      _ = (η' ^ 2 * n)⁻¹ * (r n * q n) ^ 2 * ∫ z, dbar n (R / r n) z ^ 4 ∂P := by
          simp_rw [hFeq]
          rw [← hc2, ← integral_const_mul]
          congr 1
          funext z
          ring
      _ = (r n * q n) ^ 2 / n * (∫ z, dbar n (R / r n) z ^ 4 ∂P) / η' ^ 2 := by
          rw [mul_inv]; ring
      _ = q n ^ 3 / r n * (∫ z, dbar n (R / r n) z ^ 4 ∂P) / η' ^ 2 := by
          have key : (r n * q n) ^ 2 / n = q n ^ 3 / r n := by
            rw [div_eq_div_iff hn'.ne' hrn.ne']
            linear_combination (-(q n) ^ 2) * hrqn
          rw [key]
  have hcov' : ∀ s t : K, Tendsto (fun n => ∑ i : Fin n, ∫ y,
      (changingClassArray f n i y s - ∫ y', changingClassArray f n i y' s ∂P) *
      (changingClassArray f n i y t - ∫ y', changingClassArray f n i y' t ∂P) ∂P) atTop
      (𝓝 (C0 s t)) := by
    intro s t
    refine (tendsto_covariance_cubeRootClass P hη hint hr hrq hm hmint hd hd2 hcov hQ K s
      t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_cov_changingClassArray P f hn s t).symm
  have hw := weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope (𝒳 := fun _ => 𝒳)
    (m := fun n => n) (P := fun _ _ => P) (Z := changingClassArray f) (X := X')
    (fun n i t => (measurable_cubeRootClass hm n t).const_mul _) hX'
    (fun n _ y => (Real.sqrt n)⁻¹ * F n y) (fun n _ => (hF2 n).const_mul _) hZ hGL hcov' k c
  intro g
  refine (hw g).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [hX'def, hn.ne', ↓reduceIte]

end Main


section Main2

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma A.5** (online appendix, p. 5): stochastic equicontinuity of the localized process
`Ĝₙ` on a compact `K`, from Conditions CRA (iii) and (v): for all `ε, η > 0` there is `δ > 0`
with `limsup P*(sup_{‖s − t‖ < δ} |Ĝₙ(s) − Ĝₙ(t)| > ε) < η` (`AsymptoticallyEquicontinuous`;
the paper's form, `sup_{‖s − t‖ ≤ Δₙ} |Ĝₙ(s) − Ĝₙ(t)| → 0` in probability for every
`Δₙ → 0`, is equivalent).

Hypotheses as in `changingClassUniformEntropy_cubeRootClass`; `hd2` for `δ ≥ η` uses the
envelope part of Condition CRA (i), and finiteness for small `n` is implicit in the paper. The
proof is the asymptotic equicontinuity part of van der Vaart and Wellner (2023), Theorem 2.11.24
(p. 312), `asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy`, in place of the
paper's argument through J. Kim and D. Pollard, *Cube root asymptotics*, Ann. Statist. 18
(1990), 191–219, Lemma 4.6, and Pollard's maximal inequality.

Non-vacuity: `weakConv_localize_of_CRA_example` verifies the same hypotheses in a degenerate
model; no nondegenerate example is given (see the module docstring). -/
theorem asymptoticallyEquicontinuous_localize_of_CRA (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {K : Set E} (hK : IsCompact K)
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool, Measurable fun x =>
      indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ)
        (x, e))
    {GK : ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ n x (s : K), GK n x s = localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P) GK atTop := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hcond := changingClassUniformEntropy_cubeRootClass P hη hint hr hrq hq hm hdm hd hd2 hmom
    hJ0 hent htail hlip hK hsep hmeas
  have hfint : ∀ n (s : K), Integrable (cubeRootClass Θ r θ0 m K n s) P := fun n s =>
    (memLp_cubeRootClass P hθ0 hm hd hd2 hK n s).integrable one_le_two
  set X' : ∀ n, (Fin n → 𝒳) → LInf K := fun n x => if n = 0 then 0 else GK n x with hX'def
  have hX' : ∀ n x (s : K), X' n x s = (Real.sqrt n)⁻¹ *
      ∑ i, (cubeRootClass Θ r θ0 m K n s (x i) - ∫ z, cubeRootClass Θ r θ0 m K n s z ∂P) := by
    intro n x s
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hX'def]
    · simp only [hX'def, hn.ne', ↓reduceIte]
      rw [hGK, localize_empirical_eq P hmint hfint hn x s]
  obtain ⟨F, hFm, hfF, hFb, hLind, hJ⟩ := hcond.exists_envelope
  have heq := asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy P hcond.measurable
    hFm hfF hFb hLind hcond.L2 hJ hcond.separable hcond.measurable_signedSup hX'
  intro ε η' hε hη'
  obtain ⟨δ, hδ, hlim⟩ := heq ε η' hε hη'
  refine ⟨δ, hδ, lt_of_eq_of_lt (limsup_congr ?_) hlim⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [hX'def, hn.ne', ↓reduceIte]

/-- **Lemmas A.4 and A.5 combined** (online appendix, pp. 4–5: the two lemmas "can be used to
show that `Ĝₙ ⇝ 𝒢₀` in the topology of uniform convergence on compacta"): under Conditions
CRA (iii)–(v) and `Qₙ(s) = o(√n)`, the localized process `Ĝₙ` converges weakly in `ℓ^∞(K)`, for
a compact `K`, to the law of any process `G'` whose law on `ℓ^∞(K)` is tight with the centred
Gaussian marginals of covariance kernel `C₀`. This is the hypothesis `hconv` of
`weakConv_estimator_argmax_of_CRA`.

Hypotheses as in `changingClassUniformEntropy_cubeRootClass`, with `hcov` (Condition CRA (iv))
and `hQ`; Lyapunov's condition is not needed, since the Lindeberg condition follows from (v).
The proof is Theorem 2.11.24 (`ChangingClassUniformEntropy.exists_weakConv`) with
`tendsto_covariance_cubeRootClass`, the limit identified by Lemma 1.5.3.

Non-vacuity: `weakConv_localize_of_CRA_example` (degenerate). -/
theorem weakConv_localize_of_CRA (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K)
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool, Measurable fun x =>
      indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ)
        (x, e))
    {GK : ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ n x (s : K), GK n x s = localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : Ω' → LInf K} (hG'm : AEMeasurable G' P')
    (hG'tight : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map G' C)
    (hG'marg : ∀ k (c : Fin k → K), (P'.map G').map (coordVec c) =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l))) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) GK atTop (P'.map G') := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  rcases K.eq_empty_or_nonempty with hK0 | hne
  · -- `ℓ^∞(∅)` is a point
    subst hK0
    have hsub : ∀ z w : LInf (∅ : Set E), z = w := fun z w =>
      lp.ext (funext fun t => isEmptyElim t)
    intro g
    have h1 : ∀ n, outerExp (Measure.pi fun _ : Fin n => P) (fun x => g (GK n x)) = g 0 :=
      fun n => by
        rw [show (fun x => g (GK n x)) = fun _ => g 0 from funext fun x => by rw [hsub (GK n x) 0]]
        exact outerExp_const _
    have h2 : ∫ z, g z ∂(P'.map G') = g 0 := by
      calc ∫ z, g z ∂(P'.map G') = ∫ _z, g 0 ∂(P'.map G') :=
            integral_congr_ae (Eventually.of_forall fun z => by
              show g z = g 0
              rw [hsub z 0])
        _ = g 0 := by simp
    simp_rw [h1, h2]
    exact tendsto_const_nhds
  have : Nonempty K := hne.to_subtype
  have hT : TotallyBounded (univ : Set K) := (isCompact_iff_isCompact_univ.1 hK).totallyBounded
  have hcond := changingClassUniformEntropy_cubeRootClass P hη hint hr hrq hq hm hdm hd hd2 hmom
    hJ0 hent htail hlip hK hsep hmeas
  have hfint : ∀ n (s : K), Integrable (cubeRootClass Θ r θ0 m K n s) P := fun n s =>
    (memLp_cubeRootClass P hθ0 hm hd hd2 hK n s).integrable one_le_two
  set X' : ∀ n, (Fin n → 𝒳) → LInf K := fun n x => if n = 0 then 0 else GK n x with hX'def
  have hX' : ∀ n x (s : K), X' n x s = (Real.sqrt n)⁻¹ *
      ∑ i, (cubeRootClass Θ r θ0 m K n s (x i) - ∫ z, cubeRootClass Θ r θ0 m K n s z ∂P) := by
    intro n x s
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hX'def]
    · simp only [hX'def, hn.ne', ↓reduceIte]
      rw [hGK, localize_empirical_eq P hmint hfint hn x s]
  obtain ⟨ν, hν, hνt, hw, hνm, -⟩ := hcond.exists_weakConv hT
    (tendsto_covariance_cubeRootClass P hη hint hr hrq hm hmint hd hd2 hcov hQ K) hX'
  have hνeq : ν = P'.map G' := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hνt hG'tight fun k c => ?_
    rw [hG'marg]
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    exact hνm k c g
  rw [← hνeq]
  intro g
  refine (hw g).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [hX'def, hn.ne', ↓reduceIte]

end Main2


/-! ### Display (9) with Lemmas A.4–A.5 discharged -/

section Display9

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `uₙ/√n → 0` when `uₙ` is eventually bounded. -/
private theorem tendsto_div_sqrt_of_eventually_abs_le {u : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ n in atTop, |u n| ≤ B) : Tendsto (fun n => u n / Real.sqrt n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := B)).div_atTop hs)
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)

/-- **Theorem 1, display (9)** (p. 2210) **from Condition CRA, with Lemmas A.1–A.5 proved**, for
i.i.d. data `z₁, z₂, … ∼ P`, `M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(zᵢ, θ)`, `Mₙ(θ) = E mₙ(z, θ)`:
`rₙ(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) + Q₀(s)}`, `Q₀(s) = −½ s′H₀s`, `H₀ = −D²M₀(θ₀)`.

This is `weakConv_estimator_argmax_of_CRA` with its hypothesis `hconv` (Lemmas A.4–A.5)
discharged by `weakConv_localize_of_CRA`; `Qₙ(s) = o(√n)` follows from Lemma A.2
(`eventually_abs_localize_sub_quad_le`). The remaining hypotheses are those of
`weakConv_estimator_argmax_of_CRA`: Condition CRA (i)–(ii) (`hwsep` is the
well-separated maximum of `M₀`), the argmax conditions (`hpath`,
`hltight`), near maximization (`hnear`), and **Pollard's maximal inequality** (Pollard (1989),
*Asymptotics via empirical processes*, Statist. Sci. 4, 341–354, Theorem 4.2) for the classes
`𝓜ₙ` and `𝒟ₙ^δ` as `hmax0` and `hmax` (with `E[d̄ₙ^δ(z)²]` in the place of `eₙ(δ)`), used in
Lemmas A.1 and A.3; it holds under Condition CRA (i) and (iii) for permissible classes. The
conditions of Lemmas A.4–A.5 (Conditions CRA (iii)–(v) and the measurability conditions
`hpsep`, `hsmeas`) are as in `weakConv_localize_of_CRA`, required for every compact `K`; the
limit `G₀` is given through its restrictions `G0K` with tight laws and Gaussian marginals
(`hG0Ktight`, `hG0Kmarg`).

Non-vacuity: no example is given; a nondegenerate instance needs Lemma A.5 for a concrete model
(see the module docstring). -/
theorem weakConv_estimator_argmax_of_CRA_iid (P : Measure 𝒳) [IsProbabilityMeasure P]
    [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {q : ℕ → ℝ}
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P) {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, m n θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ (-D2M0 θ0) h h)
    {K0 A0 C A : ℝ} {e0 : ℕ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, dbar n δ z ^ 2 ∂P) / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hpsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hsmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ)
          (x, e))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (s : K), GK K n x s = localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    {θhat : ∀ n, (Fin n → 𝒳) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m n (θhat n x) (x i) + ε / r n ^ 2 < (n : ℝ)⁻¹ * ∑ i, m n θ (x i)})
      atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * (-D2M0 θ0) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * (-D2M0 θ0) s s <
        G0 ω (sl ω) + -(1 / 2) * (-D2M0 θ0) (sl ω) (sl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θhat n x - θ0)) atTop
      (P'.map sl) := by
  have hosc := exists_eventually_norm_sub_le_of_uniform hη hD2unif hD2cont
  have hH := tendsto_norm_add_neg_of_tendstoUniformly hη hD2unif
  -- `Qₙ(s) = o(√n)` from Lemma A.2
  have hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0) := by
    intro s
    refine tendsto_div_sqrt_of_eventually_abs_le (B := |-(1 / 2) * (-D2M0 θ0) s s| + 1) ?_
    filter_upwards [eventually_abs_localize_sub_quad_le hη hint hr hDM hD2M hosc hH hD1 ‖s‖
      one_pos] with n hn
    have h := hn s le_rfl
    have h2 := abs_sub_abs_le_abs_sub (localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s)
      (-(1 / 2) * (-D2M0 θ0) s s)
    linarith
  exact weakConv_estimator_argmax_of_CRA (Ω := fun n => Fin n → 𝒳)
    (μ := fun n => Measure.pi fun _ : Fin n => P) (P := P') hη hint hr hrq hq
    (M := fun n θ => ∫ z, m n θ z ∂P) hdet hwsep hDM hD2M hD2unif hD2cont hD1 hκ hcoer
    (Mhat := fun n x θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i))
    (e := fun n δ => ∫ z, dbar n δ z ^ 2 ∂P) hmax0 hmom0 hmax hmom hGK hG0K hG0Km
    (fun K hK => weakConv_localize_of_CRA P hη hint hr hrq hq hm hmint hdm hd hd2 hmom hJ0 hent
      htail hlip hcov hQ hK (hpsep K hK) (hsmeas K hK) (hGK K hK) (hG0Km K hK)
      (hG0Ktight K hK) (hG0Kmarg K hK))
    hθhatΘ hnear hslm hpath hltight

end Display9


/-! ### Non-vacuity -/

section Examples

/-- **Joint satisfiability of the hypotheses of `weakConv_localize_of_CRA`** (Lemmas A.4–A.5),
including the measurability and entropy hypotheses, in a degenerate model: `𝒳 = E = ℝ`,
`P = δ₀`, `Θ = ℝ`, `θ₀ = 0`, `rₙ = qₙ = √n`, `mₙ = 0`, `d̄ = 0`, `J₀ = 0`, `C₀ = 0`,
`K = [−1, 1]`, `G' = 0`. It is proved by applying `weakConv_localize_of_CRA`; all hypotheses
are discharged in the proof. The conclusion is the weak convergence of the zero process to `δ₀`;
this example is degenerate. A nondegenerate instance of the full theorem needs the uniform
entropy and measurability hypotheses for a class of indicator functions (as for the maximum
score estimator), which are not verified here; a nondegenerate example of Lemma A.4 is
`weakConv_coordVec_localize_of_CRA_example`. -/
theorem weakConv_localize_of_CRA_example :
    WeakConv (fun n => Measure.pi fun _ : Fin n => (Measure.dirac (0 : ℝ)))
      (fun n (_ : Fin n → ℝ) => (0 : LInf (closedBall (0 : ℝ) 1))) atTop
      ((Measure.dirac ()).map fun _ : Unit => (0 : LInf (closedBall (0 : ℝ) 1))) := by
  have hne : (closedBall (0 : ℝ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : ∀ (n : ℕ) (s : closedBall (0 : ℝ) 1),
      cubeRootClass univ (fun n : ℕ => Real.sqrt n) (0 : ℝ) (fun _ _ _ => 0 : ℕ → ℝ → ℝ → ℝ)
        (closedBall (0 : ℝ) 1) n s = fun _ => 0 := by
    intro n s
    funext z
    simp [cubeRootClass, localCritClass]
  refine weakConv_localize_of_CRA (𝒳 := ℝ) (E := ℝ) (Measure.dirac 0) (Θ := univ) (θ0 := 0)
    one_pos (subset_univ _) (r := fun n => Real.sqrt n) (q := fun n => Real.sqrt n) hsqrt
    (Eventually.of_forall fun n => ?_) ((hsqrt.eventually_gt_atTop 0))
    (m := (fun _ _ _ => 0 : ℕ → ℝ → ℝ → ℝ)) (fun _ _ => measurable_const)
    (fun _ _ _ => integrable_const _)
    (dbar := (fun _ _ _ => 0 : ℕ → ℝ → ℝ → ℝ)) (fun _ _ => measurable_const)
    (fun _ _ _ _ _ _ => by simp)
    (fun _ _ => memLp_const _) (A := 0) (Eventually.of_forall fun _ _ _ _ => by simp)
    (J0 := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun _ _ _ _ _ => by simp [uniformEntropyIntegral])
    (fun _ _ ε hε => ⟨0, Eventually.of_forall fun _ => by simp; exact hε.le⟩)
    (fun _ _ => ⟨0, Eventually.of_forall fun _ _ _ _ _ => by simp⟩) (C0 := fun _ _ => 0)
    (fun _ _ => by simp) (fun _ => by simp [localize]) (isCompact_closedBall 0 1) ?_ ?_
    (GK := fun n _ => 0) ?_
    (P' := Measure.dirac ()) (G' := fun _ => 0) aemeasurable_const ?_ ?_
  · rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt (Nat.cast_nonneg n)]
  · intro n
    refine ⟨range (cubeRootClass univ (fun n : ℕ => Real.sqrt n) (0 : ℝ)
      (fun _ _ _ => 0 : ℕ → ℝ → ℝ → ℝ)
      (closedBall (0 : ℝ) 1) n), subset_rfl, ?_, fun s => ⟨fun _ => _, fun _ => ⟨s, rfl⟩,
        fun _ => tendsto_const_nhds⟩⟩
    refine (countable_singleton (fun _ : ℝ => (0 : ℝ))).mono ?_
    rintro _ ⟨s, rfl⟩
    exact hzero n s
  · intro n δ _ e
    simp only [indepSignedSup, closePairIncr, changingClassArray, hzero, sub_self, mul_zero,
      Finset.sum_const_zero, enorm_zero]
    exact measurable_const
  · intro n x s
    simp [localize]
  · intro ε hε
    refine ⟨{0}, isCompact_singleton, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply_of_mem (mem_singleton _)]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · intro k c
    rw [Measure.map_const, measure_univ, one_smul,
      Measure.map_dirac' (continuous_coordVec c).measurable]
    have h0 : coordVec c (0 : LInf (closedBall (0 : ℝ) 1)) = 0 := by
      ext j; simp [coordVec]
    have h1 : (Matrix.of fun (j l : Fin k) => (0 : ℝ)) = 0 := by ext; simp
    rw [h0, h1, multivariateGaussian_zero_zero]

end Examples


/-! ### A nondegenerate example of Lemma A.4 -/

section ExampleA4

/-- The product of two indicator increments at a common base point `h`. -/
private theorem indicator_incr_mul_indicator_incr (h a b z : ℝ) :
    ((Iic a).indicator (fun _ => (1 : ℝ)) z - (Iic h).indicator (fun _ => (1 : ℝ)) z) *
      ((Iic b).indicator (fun _ => (1 : ℝ)) z - (Iic h).indicator (fun _ => (1 : ℝ)) z) =
    (Ioc h (min a b)).indicator (fun _ => (1 : ℝ)) z +
      (Ioc (max a b) h).indicator (fun _ => (1 : ℝ)) z := by
  by_cases ha : z ≤ a <;> by_cases hb : z ≤ b <;> by_cases hh : z ≤ h <;>
    simp only [indicator, mem_Iic, mem_Ioc, le_min_iff, lt_iff_not_ge, le_max_iff, not_or, ha, hb,
      hh, not_true, not_false_eq_true, and_true, and_false, ite_true, ite_false] <;>
    norm_num

/-- The increment of an indicator is dominated by the indicator of the window. -/
private theorem abs_indicator_incr_le {θ δ z : ℝ} (hθ : |θ - 1 / 2| ≤ δ) :
    |(Iic θ).indicator (fun _ => (1 : ℝ)) z - (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) z| ≤
      (Icc (1 / 2 - δ) (1 / 2 + δ)).indicator (fun _ => (1 : ℝ)) z := by
  obtain ⟨hl, hu⟩ := abs_le.1 hθ
  by_cases h1 : z ≤ θ <;> by_cases h2 : z ≤ 1 / 2 <;> by_cases h3 : 1 / 2 - δ ≤ z <;>
    by_cases h4 : z ≤ 1 / 2 + δ <;>
    simp only [indicator, mem_Iic, mem_Icc, h1, h2, h3, h4, and_self, and_true, and_false,
      ite_true, ite_false, sub_self, abs_zero, le_refl, sub_zero, zero_sub, abs_one, abs_neg] <;>
    (try simp only [not_le] at h1 h2 h3 h4) <;> (try norm_num) <;> linarith

private theorem uniform_real_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Ioc a b) = max (b - a) 0 := by
  rw [measureReal_restrict_apply measurableSet_Ioc]
  have : Ioc a b ∩ Icc (0 : ℝ) 1 = Ioc a b := by
    ext y
    simp only [mem_inter_iff, mem_Ioc, mem_Icc]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, by linarith [h.1], by linarith [h.2]⟩
  rw [this, Real.volume_real_Ioc]

private theorem uniform_real_Iic {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic θ) = θ := by
  rw [measureReal_restrict_apply measurableSet_Iic]
  have : Iic θ ∩ Icc (0 : ℝ) 1 = Icc 0 θ := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · intro h
      exact ⟨h.2, h.1, by linarith [h.2]⟩
  rw [this, Real.volume_real_Icc, sub_zero, max_eq_left h0]

private theorem uniform_real_Icc_le (a b : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Icc a b) ≤ max (b - a) 0 := by
  rw [measureReal_restrict_apply measurableSet_Icc, ← Real.volume_real_Icc]
  exact measureReal_mono inter_subset_left measure_Icc_lt_top.ne

private theorem mul_max_div_zero {p x : ℝ} (hp : 0 < p) : p * max (x / p) 0 = max x 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hp.le), max_eq_right h, mul_zero]
  · rw [max_eq_left (div_nonneg h hp.le), max_eq_left h]
    field_simp

/-- **Non-vacuity of Lemma A.4** (`weakConv_coordVec_localize_of_CRA`) with a nondegenerate
Gaussian limit: `z ∼ U[0, 1]`, `Θ = ℝ`, `θ₀ = 1/2`, `rₙ = qₙ = √n` (so `nqₙ = rₙ³`) and the
indicator criterion `mₙ(z, θ) = n^{-1/4} 1{z ≤ θ}`, with envelope
`d̄ₙ^δ(z) = n^{-1/4} 1{|z − 1/2| ≤ δ}`. On `K = {−1, 1}`, the localized process has
finite-dimensional limits `N(0, C₀)` with the covariance of two-sided Brownian motion,
`C₀(s, t) = (s ∧ t)⁺ + (−(s ∨ t))⁺` (`C₀(1, 1) = C₀(−1, −1) = 1`, `C₀(1, −1) = 0`). It is
proved by applying `weakConv_coordVec_localize_of_CRA`; all hypotheses are discharged in the
proof. -/
theorem weakConv_coordVec_localize_of_CRA_example (k : ℕ) (c : Fin k → ({-1, 1} : Set ℝ)) :
    ∃ GK : ∀ n, (Fin n → ℝ) → LInf ({-1, 1} : Set ℝ),
      (∀ n x s, GK n x s = localize univ (Real.sqrt n) (1 / 2)
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, (Real.sqrt (Real.sqrt n))⁻¹ *
            (Iic θ).indicator (fun _ => (1 : ℝ)) (x i)) -
          fun θ => ∫ z, (Real.sqrt (Real.sqrt n))⁻¹ * (Iic θ).indicator (fun _ => (1 : ℝ)) z
            ∂(volume.restrict (Icc (0 : ℝ) 1))) s) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))
        (fun n x => coordVec c (GK n x)) atTop
        (ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l =>
          max (min (c j : ℝ) (c l)) 0 + max (-max (c j : ℝ) (c l)) 0)) := by
  have hP : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  set P := volume.restrict (Icc (0 : ℝ) 1) with hPdef
  have hKfin : Finite ({-1, 1} : Set ℝ) := (Set.toFinite _).to_subtype
  set cc : ℕ → ℝ := fun n => (Real.sqrt (Real.sqrt n))⁻¹ with hcc
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  -- arithmetic of the scales
  have hcc0 : ∀ n, 0 ≤ cc n := fun n => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hcc2 : ∀ n : ℕ, 0 < n → Real.sqrt n * Real.sqrt n * cc n ^ 2 = Real.sqrt n := by
    intro n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    simp only [hcc, inv_pow, Real.sq_sqrt hs.le]
    field_simp
  have hcc4 : ∀ n : ℕ, 0 < n → Real.sqrt n ^ 3 / Real.sqrt n * cc n ^ 4 = 1 := by
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have h4 : cc n ^ 4 = (Real.sqrt n ^ 2)⁻¹ := by
      simp only [hcc, inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hs.le]
    rw [h4]
    field_simp
  -- small windows
  have hwin : ∀ s : ℝ, ∀ᶠ n : ℕ in atTop, |(Real.sqrt n)⁻¹ * s| ≤ 1 / 2 := by
    intro s
    have h : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * s) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsqrt).mul_const s
    filter_upwards [h.eventually (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn
    simpa [Real.dist_eq] using hn
  have hindInt : ∀ S : Set ℝ, MeasurableSet S →
      Integrable (S.indicator (fun _ => (1 : ℝ))) P := fun S hS =>
    (integrable_const (1 : ℝ)).indicator hS
  have hI : ∀ S : Set ℝ, MeasurableSet S →
      ∫ z, S.indicator (fun _ => (1 : ℝ)) z ∂P = P.real S := fun S hS => integral_indicator_one hS
  refine ⟨fun n x => ⟨fun s => localize univ (Real.sqrt n) (1 / 2)
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, cc n * (Iic θ).indicator (fun _ => (1 : ℝ)) (x i)) -
        fun θ => ∫ z, cc n * (Iic θ).indicator (fun _ => (1 : ℝ)) z ∂P) s,
      memℓp_infty (Set.finite_range _).bddAbove⟩, fun n x s => rfl, ?_⟩
  refine weakConv_coordVec_localize_of_CRA P (Θ := univ) (θ0 := 1 / 2) (η := 1 / 2)
    (by norm_num) (subset_univ _) (r := fun n => Real.sqrt n) (q := fun n => Real.sqrt n) hsqrt
    (Eventually.of_forall fun n => ?_)
    (m := fun n θ z => cc n * (Iic θ).indicator (fun _ => (1 : ℝ)) z)
    (fun n θ => measurable_const.mul
      ((measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).indicator measurableSet_Iic))
    (fun n θ _ => (hindInt _ measurableSet_Iic).const_mul _)
    (dbar := fun n δ z => cc n * (Icc (1 / 2 - δ) (1 / 2 + δ)).indicator (fun _ => (1 : ℝ)) z)
    ?_ (fun n δ => ((memLp_const (1 : ℝ)).indicator
      measurableSet_Icc.nullMeasurableSet).const_mul _) ?_ ?_
    (C0 := fun s t => max (min s t) 0 + max (-max s t) 0) ?_ ?_
    (Set.toFinite _).isCompact ⟨1, by simp⟩ (fun n x s => rfl) k c
  · -- `nqₙ = rₙ³`
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt (Nat.cast_nonneg n)]
  · -- the envelope
    intro n δ θ _ hθ z
    rw [Real.norm_eq_abs] at hθ
    rw [← mul_sub, abs_mul, abs_of_nonneg (hcc0 n)]
    exact mul_le_mul_of_nonneg_left (abs_indicator_incr_le hθ) (hcc0 n)
  · -- fourth moments
    intro R _
    refine Eventually.of_forall fun n => Integrable.of_bound
      ((measurable_const.mul ((measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).indicator
        measurableSet_Icc)).pow_const
        4).aestronglyMeasurable (cc n ^ 4) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hz : z ∈ Icc (1 / 2 - R / Real.sqrt n) (1 / 2 + R / Real.sqrt n)
    · rw [indicator_of_mem hz, mul_one]
    · rw [indicator_of_notMem hz, mul_zero, zero_pow (by norm_num)]
      positivity
  · -- Lyapunov's condition
    intro R hR
    have hlim : Tendsto (fun n : ℕ => 2 * (R / Real.sqrt n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hsqrt).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
      exact mul_nonneg (by positivity) (integral_nonneg fun z => by positivity)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
      set S := Icc (1 / 2 - R / Real.sqrt n) (1 / 2 + R / Real.sqrt n)
      have hpt : ∀ z, (cc n * S.indicator (fun _ => (1 : ℝ)) z) ^ 4 =
          cc n ^ 4 * S.indicator (fun _ => (1 : ℝ)) z := by
        intro z
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz]; ring
        · rw [indicator_of_notMem hz]; ring
      simp_rw [hpt]
      rw [integral_const_mul, hI _ measurableSet_Icc, ← mul_assoc,
        hcc4 n hn, one_mul]
      refine (uniform_real_Icc_le _ _).trans (le_of_eq ?_)
      have hRs := div_nonneg hR.le hs.le
      rw [max_eq_left (by linarith)]
      ring
  · -- Condition CRA (iv)
    intro s t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hwin s, hwin t] with n hn hsn htn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    obtain ⟨hs1, hs2⟩ := abs_le.1 hsn
    obtain ⟨ht1, ht2⟩ := abs_le.1 htn
    simp only [smul_eq_mul]
    set a := 1 / 2 + (Real.sqrt n)⁻¹ * s
    set b := 1 / 2 + (Real.sqrt n)⁻¹ * t
    have ha0 : 0 ≤ a := by simp only [a]; linarith
    have ha1 : a ≤ 1 := by simp only [a]; linarith
    have hb0 : 0 ≤ b := by simp only [b]; linarith
    have hb1 : b ≤ 1 := by simp only [b]; linarith
    have hpt : ∀ z, (cc n * (Iic a).indicator (fun _ => (1 : ℝ)) z -
        cc n * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) z) *
        (cc n * (Iic b).indicator (fun _ => (1 : ℝ)) z -
        cc n * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) z) =
        cc n ^ 2 * ((Ioc (1 / 2) (min a b)).indicator (fun _ => (1 : ℝ)) z +
          (Ioc (max a b) (1 / 2)).indicator (fun _ => (1 : ℝ)) z) := by
      intro z
      rw [← indicator_incr_mul_indicator_incr]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_add (hindInt _ measurableSet_Ioc)
      (hindInt _ measurableSet_Ioc), hI _ measurableSet_Ioc, hI _ measurableSet_Ioc,
      uniform_real_Ioc (by norm_num) (min_le_of_left_le ha1),
      uniform_real_Ioc (le_max_of_le_left ha0) (by norm_num), ← mul_assoc,
      hcc2 n hn]
    have hmin : min a b - 1 / 2 = min s t / Real.sqrt n := by
      simp only [a, b, min_add_add_left, add_sub_cancel_left, inv_mul_eq_div,
        min_div_div_right hs.le]
    have hmax : 1 / 2 - max a b = -max s t / Real.sqrt n := by
      simp only [a, b, max_add_add_left, sub_add_cancel_left, inv_mul_eq_div,
        max_div_div_right hs.le, neg_div]
    rw [hmin, hmax, mul_add, mul_max_div_zero hs, mul_max_div_zero hs]
  · -- `Qₙ(s) = o(√n)`
    intro s
    have hcc_lim : Tendsto cc atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hsqrt)
    have hlim := hcc_lim.mul_const s
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hwin s] with n hn hsn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    obtain ⟨hs1, hs2⟩ := abs_le.1 hsn
    simp only [localize, indicator_of_mem (mem_univ _), smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, hI _ measurableSet_Iic, hI _ measurableSet_Iic,
      uniform_real_Iic (by linarith) (by linarith),
      uniform_real_Iic (by norm_num) (by norm_num)]
    field_simp
    ring

end ExampleA4

end CubeRoot

end EmpiricalProcess
