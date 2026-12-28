/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.EmpiricalDonsker
import EmpiricalProcess.Bracketing.GlivenkoCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Donsker and Glivenko–Cantelli predicates

van der Vaart and Wellner (2023), §2.1, pp. 129–130: a class `𝓕` of measurable functions for
which `Pf` exists (p. 129) is `P`-Glivenko–Cantelli if `‖ℙₙ − P‖_𝓕 → 0` outer almost surely (or
in outer probability), and, under the pointwise finiteness `sup_f |f(x) − Pf| < ∞` for every
`x`, `P`-Donsker if `𝔾ₙ = √n(ℙₙ − P) ⇝ 𝔾` in `ℓ^∞(𝓕)` with `𝔾` tight and Borel measurable
(p. 130). The observations are the coordinate projections of the product space
`(𝒳^∞, 𝒜^∞, P^∞)` (p. 131), which the library writes `canonLaw P` and `canonSample`.

Probabilities of possibly non-measurable events are written `μ A` for arbitrary sets `A`; in
Mathlib this is the outer measure, i.e. the book's `P*`.

## Definitions

* `IsGlivenkoCantelli P 𝓕`: the members are `P`-integrable, and `‖ℙₙ − P‖*_𝓕 → 0` outer almost
  surely on the canonical space, in the form of Definition 1.9.1 (iii) (p. 53): there are
  measurable majorants `Δₙ` of `‖ℙₙ − P‖_𝓕` with `Δₙ → 0` almost surely. (A minimal measurable
  majorant is below every measurable majorant, so this is the book's definition.)
* `IsPointwiseCenteredBounded P 𝓕`: `sup_f |f(x) − Pf| < ∞` for every `x` (p. 130), and
  `empProcLInfOf`: under it, `𝔾ₙ` as an element of `ℓ^∞(𝓕)`.
* `IsDonsker P 𝓕`: the book's definition (p. 130): pointwise finiteness, and weak convergence
  of `𝔾ₙ` (Definition 1.3.3, with outer expectations) to a tight Borel probability measure on
  `ℓ^∞(𝓕)`.
* `IsDonskerL2 P 𝓕`: the library's working form, through the characterization on p. 139
  (Theorem 1.5.7) with the `L₂(P)` semimetric instead of `ρ_P` (Problem 2.1.2, p. 142): members
  in `L₂(P)`, total boundedness in `L₂(P)` (finite `ε`-nets inside `𝓕`), and asymptotic
  `L₂(P)`-equicontinuity in outer probability. These are the hypotheses `hf2`, `hnet`, `haec` of
  the library's Donsker theorem `exists_weakConv_empProcLInf`.

## Relation between `IsDonskerL2` and `IsDonsker`

Neither implies the other in general.
* `IsDonskerL2 ⇏ IsDonsker`: if `P{x₀} = 0` and `𝓕 = {k 1_{x₀} : k ∈ ℕ}`, every member is `0`
  in `L₂(P)`, so `IsDonskerL2` holds, but `sup_f |f(x₀) − Pf| = ∞`, so `𝔾ₙ ∉ ℓ^∞(𝓕)` on the
  event that some `Xᵢ = x₀`, and pointwise finiteness fails.
* `IsDonsker ⇏ IsDonskerL2`: for the constants `𝓕 = {c : c ∈ ℝ}`, `𝔾ₙ ≡ 0`, so `𝓕` is
  `P`-Donsker, but `𝓕` is not totally bounded in `L₂(P)`.
Problem 2.1.2 (p. 142) gives the equivalence for classes of measurable functions with
`sup_f |Pf| < ∞`. Here `IsDonskerL2.isDonsker` gives one direction, for measurable members with
an integrable envelope (Theorem 1.5.4 through `exists_weakConv_empProcLInf`); under pointwise
finiteness only, without an envelope, it is `IsDonskerL2.isDonsker_of_pointwiseCenteredBounded`
in `EmpiricalProcess.Donsker.CharacterizationSufficiency`. The converse
(Theorem 1.5.7, necessity) is `IsDonsker.isDonskerL2` in
`EmpiricalProcess.Donsker.Characterization`, for measurable `L₂(P)` members with bounded means;
`isDonsker_iff_isDonskerL2` there states the equivalence under an integrable envelope.

## Bridges to the library's theorems

* `isDonskerL2_of_l2Bracketing`, `isDonsker_of_l2Bracketing` (Theorem 2.5.6);
  `isDonskerL2_of_vc`, `isDonsker_of_vc` (Theorem 2.5.2, the `PF² < ∞` case of Theorem 2.6.8).
* `IsDonskerL2.exists_weakConv`: weak convergence of the canonical empirical process with
  Gaussian marginals.
* `isGlivenkoCantelli_of_l1Bracketing` (Theorem 2.4.1).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The law `P^∞` of the canonical i.i.d. sequence (p. 131). -/
noncomputable abbrev canonLaw (P : Measure 𝒳) [IsProbabilityMeasure P] : Measure (ℕ → 𝒳) :=
  Measure.infinitePi fun _ : ℕ => P

/-- The coordinate projections `Xᵢ(ω) = ωᵢ` of `𝒳^∞` (p. 131). -/
def canonSample : ℕ → (ℕ → 𝒳) → 𝒳 := fun i ω => ω i

theorem measurable_canonSample (i : ℕ) : Measurable (canonSample (𝒳 := 𝒳) i) :=
  measurable_pi_apply i

theorem iIndepFun_canonSample (P : Measure 𝒳) [IsProbabilityMeasure P] :
    iIndepFun (canonSample (𝒳 := 𝒳)) (canonLaw P) :=
  iIndepFun_infinitePi (P := fun _ => P) (X := fun _ x => x) fun _ => measurable_id

theorem map_canonSample (P : Measure 𝒳) [IsProbabilityMeasure P] (i : ℕ) :
    (canonLaw P).map (canonSample i) = P :=
  Measure.infinitePi_map_eval _ i

theorem identDistrib_canonSample (P : Measure 𝒳) [IsProbabilityMeasure P] (i : ℕ) :
    IdentDistrib (canonSample i) (canonSample 0) (canonLaw P) (canonLaw P) where
  aemeasurable_fst := (measurable_canonSample i).aemeasurable
  aemeasurable_snd := (measurable_canonSample 0).aemeasurable
  map_eq := by rw [map_canonSample, map_canonSample]

/-- **Glivenko–Cantelli class** (pp. 129–130, outer almost sure version, with Definition 1.9.1
(iii), p. 53): the members are `P`-integrable (`Pf` exists, p. 129), and `‖ℙₙ − P‖_𝓕` has
measurable majorants tending to `0` almost surely on `(𝒳^∞, P^∞)`. -/
def IsGlivenkoCantelli (P : Measure 𝒳) [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  (∀ f ∈ 𝓕, Integrable f P) ∧
  ∃ Δ : ℕ → (ℕ → 𝒳) → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
    (∀ n ω, (⨆ f ∈ 𝓕, ENNReal.ofReal |empDev P canonSample n f ω|) ≤ Δ n ω) ∧
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => Δ n ω) atTop (𝓝 0)

/-- Pointwise finiteness `sup_{f ∈ 𝓕} |f(x) − Pf| < ∞` for every `x` (p. 130). -/
def IsPointwiseCenteredBounded (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∀ x, BddAbove (range fun f : 𝓕 => |(f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P|)

/-- The empirical process `𝔾ₙ` at the sample `y` as an element of `ℓ^∞(𝓕)`, under pointwise
finiteness (p. 130). -/
noncomputable def empProcLInfOf (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) {n : ℕ} (y : Fin n → 𝒳) : LInf 𝓕 :=
  ⟨fun f => empProc P f y, memℓp_infty_iff.2 ⟨(Real.sqrt n)⁻¹ * ∑ i, (hB (y i)).choose, by
    rintro _ ⟨f, rfl⟩
    show ‖empProc P f y‖ ≤ _
    rw [Real.norm_eq_abs, empProc, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (hB (y i)).choose_spec (Set.mem_range_self f))⟩⟩

@[simp]
theorem empProcLInfOf_apply (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) {n : ℕ} (y : Fin n → 𝒳) (f : 𝓕) :
    empProcLInfOf P hB y f = empProc P f y := rfl

/-- **Donsker class** (p. 130): `sup_f |f(x) − Pf| < ∞` for every `x`, and `𝔾ₙ` on
`(𝒳^∞, P^∞)` converges weakly in `ℓ^∞(𝓕)` (Definition 1.3.3, outer expectations) to a tight
Borel probability measure. -/
def IsDonsker (P : Measure 𝒳) [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
    WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν

/-- **Donsker class, `L₂(P)` form** (p. 139 and Problem 2.1.2, p. 142): members in `L₂(P)`,
total boundedness in `L₂(P)`, and asymptotic `L₂(P)`-equicontinuity of `𝔾ₙ` in outer
probability on `(𝒳^∞, P^∞)`. Neither this nor `IsDonsker` implies the other in general; see the
module docstring. -/
def IsDonskerL2 (P : Measure 𝒳) [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  (∀ f ∈ 𝓕, MemLp f 2 P) ∧
  (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε) ∧
  ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- An integrable envelope gives pointwise finiteness: `|f(x) − Pf| ≤ G(x) + PG`. -/
theorem isPointwiseCenteredBounded_of_envelope {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsPointwiseCenteredBounded P 𝓕 := by
  intro x
  refine ⟨G x + ∫ z, G z ∂P, ?_⟩
  rintro _ ⟨f, rfl⟩
  have h1 : |∫ z, (f : 𝒳 → ℝ) z ∂P| ≤ ∫ z, G z ∂P := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hG f f.2 z)
  exact (abs_sub _ _).trans (add_le_add (hG f f.2 x) h1)

/-- **Bridge: `IsDonskerL2` ⇒ weak convergence** (`exists_weakConv_empProcLInf`, Theorem 1.5.4
with the hypotheses on p. 139): for a nonempty class of measurable functions with an integrable
envelope `G`, `𝔾ₙ` converges weakly in `ℓ^∞(𝓕)` to a tight Borel probability measure whose
marginals are centered Gaussian with covariance `cov(f(X₀), g(X₀))`. -/
theorem IsDonskerL2.exists_weakConv {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν =
          ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : 𝒳 → ℝ))) := by
  obtain ⟨h2, hnet, haec⟩ := hD
  have hmap := map_canonSample P 0
  have hGi' : Integrable G ((canonLaw P).map (canonSample 0)) := by rw [hmap]; exact hGi
  obtain ⟨ν, hν, htight, hw, hmarg⟩ := exists_weakConv_empProcLInf (measurable_canonSample)
    (iIndepFun_canonSample P) (identDistrib_canonSample P) hFm hGi' hG
    (fun f hf => by rw [hmap]; exact h2 f hf) (fun ε hε => by rw [hmap]; exact hnet ε hε)
    (fun x hx η hη => by rw [hmap]; exact haec x hx η hη)
  refine ⟨ν, hν, htight, ?_, hmarg⟩
  have heq : (fun n (ω : ℕ → 𝒳) => empProcLInf ((canonLaw P).map (canonSample 0)) hGi' hG
      (fun i : Fin n => canonSample i ω)) =
      fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω) := by
    funext n ω
    ext f
    simp [hmap]
  rwa [heq] at hw

/-- **`IsDonskerL2` ⇒ `IsDonsker`** (Theorem 1.5.4, one direction of Problem 2.1.2, p. 142)
for a nonempty class of measurable functions with an integrable envelope. -/
theorem IsDonskerL2.isDonsker {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) : IsDonsker P 𝓕 := by
  obtain ⟨ν, hν, htight, hw, -⟩ := hD.exists_weakConv hFm hGi hG
  have hB := isPointwiseCenteredBounded_of_envelope hGi hG
  refine ⟨hB, ν, hν, htight, ?_⟩
  have heq : (fun n (ω : ℕ → 𝒳) => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) =
      fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω) := by
    funext n ω
    ext f
    simp
  rw [heq]
  exact hw

/-- **Bridge: Theorem 2.5.6** (p. 194), `L₂(P)` form. A class of measurable functions with
finite `L₂(P)` bracketing integral satisfies `IsDonskerL2`. -/
theorem isDonskerL2_of_l2Bracketing {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) : IsDonskerL2 P 𝓕 := by
  obtain ⟨G, -, -, hG2, hG⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJ
  refine ⟨fun f hf => hG2.of_le (hFm f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _)),
    fun ε hε => exists_finite_net_of_l2BracketingIntegral_ne_top hFm hJ hε,
    fun x hx η hη => ?_⟩
  have hmap := map_canonSample P 0
  have := eventually_measure_empProc_le_of_l2Bracketing_sample (canonLaw P) canonSample
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) hFm
    (by rw [hmap]; exact hJ) hx hη
  rwa [hmap] at this

/-- **Bridge: Theorem 2.5.6** (p. 194). A nonempty class of measurable functions with finite
`L₂(P)` bracketing integral is `P`-Donsker. -/
theorem isDonsker_of_l2Bracketing {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) : IsDonsker P 𝓕 := by
  obtain ⟨G, -, -, hG2, hG⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJ
  exact (isDonskerL2_of_l2Bracketing hFm hJ).isDonsker hFm (hG2.integrable one_le_two) hG

/-- **Bridge: Theorem 2.5.2, the `PF² < ∞` case of Theorem 2.6.8** (pp. 192, 207), `L₂(P)`
form. A pointwise separable VC-subgraph class of measurable functions with a measurable
square-integrable envelope satisfies `IsDonskerL2`. -/
theorem isDonskerL2_of_vc {𝓕 : Set (𝒳 → ℝ)} (hVC : IsVCClass (subgraph '' 𝓕))
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) : IsDonskerL2 P 𝓕 := by
  have hmap := map_canonSample P 0
  refine ⟨fun f hf => hF2.of_le (h𝓕m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f hf z).trans (le_abs_self _)),
    fun ε hε => exists_finite_net_of_vc hVC h𝓕m hFm hF hF2 hε, fun x hx η hη => ?_⟩
  have := eventually_measure_empProc_le_of_vc (canonLaw P) canonSample measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) hVC h𝓕m hFm hF
    (by rw [hmap]; exact hF2) (by rw [hmap]; exact hsep) hx hη
  rwa [hmap] at this

/-- **Bridge: Theorem 2.5.2, the `PF² < ∞` case of Theorem 2.6.8** (pp. 192, 207). A nonempty
pointwise separable VC-subgraph class of measurable functions with a measurable
square-integrable envelope is `P`-Donsker. -/
theorem isDonsker_of_vc {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hVC : IsVCClass (subgraph '' 𝓕))
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) : IsDonsker P 𝓕 :=
  (isDonskerL2_of_vc hVC h𝓕m hFm hF hF2 hsep).isDonsker h𝓕m (hF2.integrable one_le_two) hF

/-- **Bridge: Theorem 2.4.1** (p. 185). A class of measurable functions with finite
`L₁(P)`-bracketing numbers is `P`-Glivenko–Cantelli (outer almost surely). Integrability of
the members follows from one bracket `l ≤ f ≤ u` with integrable endpoints. -/
theorem isGlivenkoCantelli_of_l1Bracketing {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hN : ∀ ε : ℝ, 0 < ε → l1BracketingNumber P (ENNReal.ofReal ε) 𝓕 ≠ ⊤) :
    IsGlivenkoCantelli P 𝓕 := by
  have hmap := map_canonSample P 0
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top (hN 1 one_pos)
    obtain ⟨i, hl, hu⟩ := hb.2 f hf
    obtain ⟨⟨-, -, hli, hui⟩, -, -⟩ := hb.1 i
    refine Integrable.mono' (hli.abs.add hui.abs) (hFm f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have h1 := hl z
    have h2 := hu z
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> simp only [Pi.add_apply] <;>
      linarith [neg_abs_le ((b i).1 z), le_abs_self ((b i).2 z), abs_nonneg ((b i).1 z),
        abs_nonneg ((b i).2 z)]
  have := exists_measurable_majorant_tendsto_of_l1Bracketing (canonLaw P) canonSample
    measurable_canonSample (fun i j _ => (iIndepFun_canonSample P).indepFun ‹_›)
    (identDistrib_canonSample P) hFm (by rw [hmap]; exact hN)
  rwa [hmap] at this

end EmpiricalProcess
