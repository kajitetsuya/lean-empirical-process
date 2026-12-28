/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.MultiplierCLTConverse

/-!
# Corollaries of the unconditional multiplier central limit theorem

van der Vaart and Wellner (2023), Corollaries 2.9.3 and 2.9.4 (p. 270).

## Setting

As in `EmpiricalProcess.Symmetrization.MultiplierCLT`, the pairs `(ξᵢ, Xᵢ)` are the coordinates
of `((ℝ × 𝒳)^∞, (Q ⊗ P)^∞)`: the multipliers are i.i.d. with law `Q`, independent of the i.i.d.
data with law `P`. Every process of this file is an empirical process of the pairs, indexed by a
class of functions on `ℝ × 𝒳`.

## Main results

* `IsDonskerL2.comp_measurePreserving`: the `L₂` Donsker property is transported along a
  measure-preserving map of the sample space (used for `x ↦ f(x)` read on the pairs and for the
  shift `(t, x) ↦ (t − μ, x)` of the multipliers).
* `IsDonskerL2.exists_weakConv_jointMultProcLInf`: **Corollary 2.9.3**. The pair
  `(𝔾ₙ, 𝔾'ₙ)` of the empirical and the centered multiplier process, as one element of
  `ℓ^∞(𝓕 ⊕ 𝓕)` (`jointMultProcLInf`), converges weakly to a tight Borel law whose
  finite-dimensional marginals are centered Gaussian with the block-diagonal covariance
  `jointMultCov`: `P(fg) − PfPg` on each copy of `𝓕` (times `E ξ²` on the second), and `0`
  between the copies.
* `IsDonskerL2.exists_weakConv_nonCenteredMultProcLInf`: **Corollary 2.9.4**. For multipliers
  with mean `μ` and variance `σ² > 0`, `n^{-1/2} ∑ (ξᵢ δ_{Xᵢ} − μ P)` converges weakly in
  `ℓ^∞(𝓕)` to a tight Borel law with centered Gaussian marginals of covariance
  `(σ² + μ²) P(fg) − μ² PfPg` (`E ξ² P(fg) − μ² PfPg`).

## Deviations from the book

* **Index set.** The book states Corollary 2.9.3 in `ℓ^∞(𝓕) × ℓ^∞(𝓕)`. Here the pair is one
  element of `ℓ^∞(𝓕 ⊕ 𝓕)`, which is `ℓ^∞(𝓕) × ℓ^∞(𝓕)` with the maximum norm. The product of the
  Borel σ-fields of two non-separable spaces is in general smaller than the Borel σ-field of the
  product, and the library's weak convergence is for Borel laws, so the single index set is
  used.
* **Form of the limit.** The book describes the limits as `(𝔾, 𝔾')` with `𝔾, 𝔾'` independent
  Brownian bridges (2.9.3) and as `μ𝔾 + σ𝔾' + σ Z P` (2.9.4, p. 270).
  Here the limits are given by their
  finite-dimensional marginals: centered Gaussian with the stated covariances. For a tight law
  these determine the law (Lemma 1.5.3, `measure_eq_of_map_coordVec_eq_of_isTight`); the
  vanishing cross-covariance in 2.9.3 is the book's independence at the level of marginals, and
  the covariance in 2.9.4 is the one the book states, `(σ² + μ²) P(fg) − μ² Pf Pg`, that of
  `μ𝔾 + σ𝔾' + σ Z P` with `Z` standard normal, independent of the bridges. Independence of the
  two components of the limit in 2.9.3 as Borel random elements of `ℓ^∞(𝓕)`, and the book's
  form with two copies of one Brownian bridge, are in
  `EmpiricalProcess.Symmetrization.MultiplierCorollariesIndep`
  (`IsDonskerL2.exists_weakConv_jointMultProcLInf_indepFun`,
  `IsDonskerL2.exists_weakConv_jointMultProcLInf_prod`).
* **Hypotheses.** `𝓕` Donsker is an added hypothesis in Corollary 2.9.3 (`IsDonskerL2`, for a
  nonempty pointwise measurable class with an envelope in `L₂(P)`). The book's "under the
  conditions of the preceding theorem" omits it, but Theorem 2.9.2's conditions (measurable
  members, the multiplier moments) do not give the conclusion without it: both components
  converge only if `𝓕` is Donsker. In Corollary 2.9.4 the book assumes it. The moment condition
  there is `‖ξ − μ‖_{2,1} < ∞`; the book writes `‖ξ‖_{2,1} < ∞`, and the two are finite together
  by the triangle inequality for `‖·‖_{2,1}` (up to the constant of Problem 2.9.2) with
  `‖c‖_{2,1} = |c|` for a constant. `σ² > 0` is assumed, because the proof goes through
  Theorem 2.9.2 for `ξ − μ`. The book's `‖P‖_𝓕 < ∞` is implied by the envelope. Corollary 2.9.4
  also takes the integrability of the pair envelope `(t, x) ↦ |t| G(x)` as an argument `hEi` of
  the process; it follows from the other hypotheses as `hQi.abs.mul_prod hGi`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Transport of the Donsker property -/

section Transport

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Transport of `IsDonskerL2` along a measure-preserving map**: if `T : (𝒴, R) → (𝒳, P)`
preserves measure and `𝓕` is `P`-Donsker in the `L₂` form, then `{f ∘ T : f ∈ 𝓕}` is
`R`-Donsker in the `L₂` form. The empirical process of `f ∘ T` at `Y₁, …, Yₙ` is that of `f` at
`T(Y₁), …, T(Yₙ)`, and the probability of a (possibly non-measurable) set of sequences is at most
that of its image event under the law of `(T(Yᵢ))ᵢ`, which is `P^∞`. -/
theorem IsDonskerL2.comp_measurePreserving {𝒴 : Type*} [MeasurableSpace 𝒴] {R : Measure 𝒴}
    [IsProbabilityMeasure R] {T : 𝒴 → 𝒳} (hT : MeasurePreserving T R P) {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) :
    IsDonskerL2 R ((fun f => f ∘ T) '' 𝓕) := by
  classical
  obtain ⟨h2, hnet, haec⟩ := hD
  have hnorm : ∀ f g : 𝒳 → ℝ, Measurable f → Measurable g →
      eLpNorm (f ∘ T - g ∘ T) 2 R = eLpNorm (f - g) 2 P := fun f g hf hg => by
    rw [show f ∘ T - g ∘ T = (f - g) ∘ T from rfl,
      eLpNorm_comp_measurePreserving (hf.sub hg).aestronglyMeasurable hT]
  have hint : ∀ h : 𝒳 → ℝ, Measurable h → ∫ y, h (T y) ∂R = ∫ x, h x ∂P := fun h hh => by
    rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hh.aestronglyMeasurable]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (h2 f hf).comp_measurePreserving hT
  · intro ε hε
    obtain ⟨S, hS, hSn⟩ := hnet ε hε
    refine ⟨S.image fun f => f ∘ T, ?_, ?_⟩
    · intro h hh
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hh
      exact ⟨f, hS hf, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨g, hg, hfg⟩ := hSn f hf
      exact ⟨g ∘ T, Finset.mem_image_of_mem _ hg, by rwa [hnorm f g (hFm f hf) (hFm g (hS hg))]⟩
  · intro x hx η hη
    obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
    set π : (ℕ → 𝒴) → (ℕ → 𝒳) := fun ω i => T (ω i) with hπdef
    have hπ : Measurable π :=
      measurable_pi_iff.2 fun i => hT.measurable.comp (measurable_pi_apply i)
    have hmap : (canonLaw R).map π = canonLaw P := by
      rw [hπdef, Measure.infinitePi_map_pi (fun _ => R) (fun _ => hT.measurable), hT.map_eq]
    refine (measure_mono ?_).trans
      ((Measure.le_map_apply hπ.aemeasurable _).trans (by rw [hmap]; exact hn))
    rintro ω ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, hfg, hlt⟩
    refine ⟨f, hf, g, hg, by rwa [hnorm f g (hFm f hf) (hFm g hg)] at hfg, ?_⟩
    have heq : empProc R (f ∘ T - g ∘ T) (fun i : Fin n => canonSample i ω) =
        empProc P (f - g) (fun i : Fin n => canonSample i (π ω)) := by
      simp only [empProc, canonSample, hπdef]
      rw [show (∫ y, (f ∘ T - g ∘ T) y ∂R) = ∫ y, (f - g) (T y) ∂R from rfl,
        hint (f - g) ((hFm f hf).sub (hFm g hg))]
      rfl
    rw [heq] at hlt
    exact hlt

/-- `∫ f(x) d(Q ⊗ P)(t, x) = ∫ f dP`. -/
theorem integral_prod_snd_eq (Q : Measure ℝ) [IsProbabilityMeasure Q] (f : 𝒳 → ℝ) :
    ∫ y, f y.2 ∂(Q.prod P) = ∫ x, f x ∂P := by
  have := integral_prod_mul (μ := Q) (ν := P) (fun _ : ℝ => (1 : ℝ)) f
  simpa using this

/-- The centered pair class `{(t, x) ↦ t (f(x) − Pf)}` is `L₂`-Donsker under `Q ⊗ P` whenever the
centered multiplier process converges weakly to a tight law (step 1 of the proof of
`isDonskerL2_of_weakConv_multProcCenteredLInf`). -/
theorem isDonskerL2_centeredMultClass_of_weakConv {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInf P (hG2.integrable one_le_two) hG
        (fun i : Fin n => canonSample i ω)) atTop ν) :
    IsDonskerL2 (Q.prod P) (centeredMultClass P 𝓕) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  refine (isDonsker_centeredMultClass_of_weakConv (hG2.integrable one_le_two) hG Q
    (hQ2.integrable one_le_two) htight hw).isDonskerL2 ?_ ?_ (M := 0) ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact measurable_fst.mul (((hFm f hf).sub_const _).comp measurable_snd)
  · rintro _ ⟨f, hf, rfl⟩
    exact memLp_prod_mul hQ2 ((hf2 f hf).sub (memLp_const _))
  · rintro _ ⟨f, hf, rfl⟩
    rw [integral_prod_mul_sub_integral Q f, abs_zero]

end Transport

/-! ### Corollary 2.9.3: joint convergence -/

section Joint

/-- The pair `(a, b)` of bounded functions on `S` and `T` as one bounded function on `S ⊕ T`. -/
noncomputable def lInfSum {S T : Type*} (a : LInf S) (b : LInf T) : LInf (S ⊕ T) :=
  ⟨Sum.elim a b, memℓp_infty_iff.2 ⟨‖a‖ + ‖b‖, by
    rintro _ ⟨i, rfl⟩
    rcases i with s | t
    · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero a s).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero b t).trans
        (le_add_of_nonneg_left (norm_nonneg _))⟩⟩

@[simp] theorem lInfSum_inl {S T : Type*} (a : LInf S) (b : LInf T) (s : S) :
    lInfSum a b (Sum.inl s) = a s := rfl

@[simp] theorem lInfSum_inr {S T : Type*} (a : LInf S) (b : LInf T) (t : T) :
    lInfSum a b (Sum.inr t) = b t := rfl

variable {P : Measure 𝒳}

/-- **The pair `(𝔾ₙ, 𝔾'ₙ)`** of Corollary 2.9.3 (p. 270) at the pairs `zᵢ = (ξᵢ, Xᵢ)`, as an
element of `ℓ^∞(𝓕 ⊕ 𝓕)`: the empirical process `𝔾ₙ f = n^{-1/2} ∑ (f(Xᵢ) − Pf)` on the first
copy of `𝓕` and the centered multiplier process `𝔾'ₙ f = n^{-1/2} ∑ ξᵢ (f(Xᵢ) − Pf)` on the
second. -/
noncomputable def jointMultProcLInf (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (z : Fin n → ℝ × 𝒳) :
    LInf (𝓕 ⊕ 𝓕) :=
  lInfSum (empProcLInf P hGi hG fun i => (z i).2) (multProcCenteredLInf P hGi hG z)

/-- The covariance `P((f − Pf)(g − Pg))` of the `P`-Brownian bridge. -/
noncomputable def bridgeCov (P : Measure 𝒳) (f g : 𝒳 → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂P) * (g x - ∫ y, g y ∂P) ∂P

/-- The covariance of the limit in Corollary 2.9.3: the Brownian bridge covariance on the
first copy of `𝓕`, `E ξ²` times it on the second, and `0` between the copies. -/
noncomputable def jointMultCov (P : Measure 𝒳) (Q : Measure ℝ) {𝓕 : Set (𝒳 → ℝ)} :
    𝓕 ⊕ 𝓕 → 𝓕 ⊕ 𝓕 → ℝ
  | .inl f, .inl g => bridgeCov P f g
  | .inr f, .inr g => (∫ t, t ^ 2 ∂Q) * bridgeCov P f g
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0

/-- The class on `ℝ × 𝒳` whose empirical process is the pair `(𝔾ₙ, 𝔾'ₙ)`. -/
noncomputable def jointMultClass (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Set (ℝ × 𝒳 → ℝ) :=
  (fun f => f ∘ Prod.snd) '' 𝓕 ∪ centeredMultClass P 𝓕

/-- The index map `𝓕 ⊕ 𝓕 → jointMultClass P 𝓕`. -/
noncomputable def jointMultIndex (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) : 𝓕 ⊕ 𝓕 → jointMultClass P 𝓕
  | .inl f => ⟨(f : 𝒳 → ℝ) ∘ Prod.snd, Or.inl ⟨f, f.2, rfl⟩⟩
  | .inr f => ⟨fun y => y.1 * ((f : 𝒳 → ℝ) y.2 - ∫ x, (f : 𝒳 → ℝ) x ∂P), Or.inr ⟨f, f.2, rfl⟩⟩

variable [IsProbabilityMeasure P]

/-- The covariance of the pair class at the index points is `jointMultCov`. -/
theorem covariance_jointMultIndex {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (a b : 𝓕 ⊕ 𝓕) :
    cov[(jointMultIndex P 𝓕 a : ℝ × 𝒳 → ℝ) ∘ canonSample 0,
        (jointMultIndex P 𝓕 b : ℝ × 𝒳 → ℝ) ∘ canonSample 0; canonLaw (Q.prod P)] =
      jointMultCov P Q a b := by
  have hm : ∀ f : 𝓕, Measurable (f : 𝒳 → ℝ) := fun f => hFm f f.2
  have hcen : ∀ f : 𝓕, Measurable fun x => (f : 𝒳 → ℝ) x - ∫ y, (f : 𝒳 → ℝ) y ∂P :=
    fun f => (hm f).sub_const _
  -- the inner means
  have hmean₁ : ∀ f : 𝓕, ∫ y, ((f : 𝒳 → ℝ) ∘ Prod.snd) y ∂(Q.prod P) =
      ∫ x, (f : 𝒳 → ℝ) x ∂P := fun f => integral_prod_snd_eq Q _
  have hmean₂ : ∀ f : 𝓕, ∫ y, y.1 * ((f : 𝒳 → ℝ) y.2 - ∫ x, (f : 𝒳 → ℝ) x ∂P) ∂(Q.prod P) = 0 :=
    fun f => integral_prod_mul_sub_integral Q _
  have hmul : ∀ f : 𝓕, Measurable fun y : ℝ × 𝒳 =>
      y.1 * ((f : 𝒳 → ℝ) y.2 - ∫ x, (f : 𝒳 → ℝ) x ∂P) :=
    fun f => measurable_fst.mul ((hcen f).comp measurable_snd)
  have hsnd : ∀ f : 𝓕, Measurable fun y : ℝ × 𝒳 => (f : 𝒳 → ℝ) y.2 :=
    fun f => (hm f).comp measurable_snd
  have hcross : ∀ f g : 𝓕, ∫ y, ((f : 𝒳 → ℝ) y.2 - ∫ x, (f : 𝒳 → ℝ) x ∂P) *
      (y.1 * ((g : 𝒳 → ℝ) y.2 - ∫ x, (g : 𝒳 → ℝ) x ∂P) - 0) ∂(Q.prod P) = 0 := by
    intro f g
    have := integral_prod_mul (μ := Q) (ν := P) (fun t : ℝ => t)
      (fun x => ((f : 𝒳 → ℝ) x - ∫ y, (f : 𝒳 → ℝ) y ∂P) *
        ((g : 𝒳 → ℝ) x - ∫ y, (g : 𝒳 → ℝ) y ∂P))
    rw [hQ0, zero_mul] at this
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans this
    simp only [sub_zero]
    ring
  rcases a with f | f <;> rcases b with g | g
  · simp only [jointMultIndex, jointMultCov]
    rw [covariance_canonSample_eq (f := (f : 𝒳 → ℝ) ∘ Prod.snd)
      (g := (g : 𝒳 → ℝ) ∘ Prod.snd) (hsnd f) (hsnd g)]
    simp only [Function.comp_apply]
    rw [integral_prod_snd_eq Q, integral_prod_snd_eq Q]
    exact integral_prod_snd_eq Q (fun x => ((f : 𝒳 → ℝ) x - ∫ y, (f : 𝒳 → ℝ) y ∂P) *
      ((g : 𝒳 → ℝ) x - ∫ y, (g : 𝒳 → ℝ) y ∂P))
  · simp only [jointMultIndex, jointMultCov]
    rw [covariance_canonSample_eq (f := (f : 𝒳 → ℝ) ∘ Prod.snd)
      (g := fun y : ℝ × 𝒳 => y.1 * ((g : 𝒳 → ℝ) y.2 - ∫ x, (g : 𝒳 → ℝ) x ∂P)) (hsnd f) (hmul g)]
    simp only [Function.comp_apply]
    rw [integral_prod_snd_eq Q, hmean₂ g]
    exact hcross f g
  · simp only [jointMultIndex, jointMultCov]
    rw [covariance_canonSample_eq
      (f := fun y : ℝ × 𝒳 => y.1 * ((f : 𝒳 → ℝ) y.2 - ∫ x, (f : 𝒳 → ℝ) x ∂P))
      (g := (g : 𝒳 → ℝ) ∘ Prod.snd) (hmul f) (hsnd g)]
    simp only [Function.comp_apply]
    rw [integral_prod_snd_eq Q, hmean₂ f]
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (hcross g f)
    simp only [sub_zero]
    ring
  · exact covariance_canonSample_mul (P := P)
      (f := fun x => (f : 𝒳 → ℝ) x - ∫ y, (f : 𝒳 → ℝ) y ∂P)
      (g := fun x => (g : 𝒳 → ℝ) x - ∫ y, (g : 𝒳 → ℝ) y ∂P) hQ0 (hcen f) (hcen g)

/-- **Corollary 2.9.3** (p. 270): for a Donsker class (an added hypothesis: the book's "conditions
of the preceding theorem" omit it, and without it the conclusion fails) in the library's form
(`IsDonskerL2`, pointwise measurability, an envelope in `L₂(P)`; multipliers with `E ξ = 0`,
`0 < E ξ²`, `‖ξ‖_{2,1} < ∞`, independent of the data), the pair `(𝔾ₙ, 𝔾'ₙ)` of the empirical
process and the centered multiplier process, as an element of `ℓ^∞(𝓕 ⊕ 𝓕)`, converges weakly to a
tight Borel law whose finite-dimensional marginals are centered Gaussian with covariance
`jointMultCov`: the two components are uncorrelated (hence, being jointly Gaussian, independent)
Brownian bridges, the second scaled by `(E ξ²)^{1/2}` (the book takes `E ξ² = 1`).

Proof: both components are empirical processes of the pairs `(ξᵢ, Xᵢ)`, indexed by
`x ↦ f(x)` (Donsker by `IsDonskerL2.comp_measurePreserving` along `(t, x) ↦ x`) and by
`(t, x) ↦ t (f(x) − Pf)` (Donsker by Theorem 2.9.2, `isDonskerL2_centeredMultClass_of_weakConv`);
the union of the two classes is Donsker (`IsDonskerL2.union`), and the marginal covariances are
computed directly. The book argues instead through joint asymptotic tightness of the two
coordinates and the multivariate CLT. -/
theorem IsDonskerL2.exists_weakConv_jointMultProcLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    ∃ ν : Measure (LInf (𝓕 ⊕ 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 ⊕ 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => jointMultProcLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕 ⊕ 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (Matrix.of fun j l => jointMultCov P Q (φ j) (φ l)) := by
  classical
  have hFm := hpm.1
  have hGi : Integrable G P := hG2.integrable one_le_two
  have hQm := memLp_id_two_of_lorentzNorm_ne_top Q hL
  have hQi : Integrable id Q := hQm.integrable one_le_two
  have hPf : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ ∫ x, ‖G x‖ ∂P := fun f hf => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi.norm (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  obtain ⟨ν₀, hν₀, ht₀, hw₀, -⟩ := hD.exists_weakConv_multProcCenteredLInf hpm hG2 hG Q hQ0 hL hQ2
  have hDc := isDonskerL2_centeredMultClass_of_weakConv hFm hG2 hG Q hQm ht₀ hw₀
  have hDs := hD.comp_measurePreserving (measurePreserving_snd (μ := Q) (ν := P)) hFm
  have hU : IsDonskerL2 (Q.prod P) (jointMultClass P 𝓕) := hDs.union hDc
  set E : ℝ × 𝒳 → ℝ := fun y => (1 + |y.1|) * (‖G y.2‖ + ∫ x, ‖G x‖ ∂P) with hEdef
  have hEi : Integrable E (Q.prod P) :=
    ((integrable_const 1).add hQi.abs).mul_prod (hGi.norm.add (integrable_const _))
  have hPG : 0 ≤ ∫ x, ‖G x‖ ∂P := integral_nonneg fun x => norm_nonneg _
  have hE : ∀ h ∈ jointMultClass P 𝓕, ∀ y, |h y| ≤ E y := by
    rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) y
    · simp only [hEdef, Function.comp_apply]
      have h1 : |f y.2| ≤ ‖G y.2‖ + ∫ x, ‖G x‖ ∂P :=
        ((hG f hf y.2).trans (le_abs_self _)).trans (le_add_of_nonneg_right hPG)
      have h2 : 0 ≤ ‖G y.2‖ + ∫ x, ‖G x‖ ∂P := add_nonneg (norm_nonneg _) hPG
      nlinarith [abs_nonneg y.1]
    · simp only [hEdef]
      rw [abs_mul]
      have h1 : |f y.2 - ∫ x, f x ∂P| ≤ ‖G y.2‖ + ∫ x, ‖G x‖ ∂P :=
        (abs_sub _ _).trans (add_le_add ((hG f hf y.2).trans (le_abs_self _)) (hPf f hf))
      have h2 : 0 ≤ |f y.2 - ∫ x, f x ∂P| := abs_nonneg _
      nlinarith [abs_nonneg y.1]
  have hmJ : ∀ h ∈ jointMultClass P 𝓕, Measurable h := by
    rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact (hFm f hf).comp measurable_snd
    · exact measurable_fst.mul (((hFm f hf).sub_const _).comp measurable_snd)
  obtain ⟨f₀, hf₀⟩ := (inferInstance : Nonempty 𝓕)
  have : Nonempty (jointMultClass P 𝓕) := ⟨⟨f₀ ∘ Prod.snd, Or.inl ⟨f₀, hf₀, rfl⟩⟩⟩
  obtain ⟨ν𝓙, hp, ht, hw, hm⟩ := hU.exists_weakConv hmJ hEi hE
  set Φ := lInfPrecomp (jointMultIndex P 𝓕) with hΦdef
  have hΦ : Continuous Φ := continuous_lInfPrecomp _
  have heq : ∀ n (z : Fin n → ℝ × 𝒳), Φ (empProcLInf (Q.prod P) hEi hE z) =
      jointMultProcLInf P hGi hG z := by
    intro n z
    ext i
    cases i with
    | inl f =>
      simp only [hΦdef, lInfPrecomp_apply, jointMultProcLInf, lInfSum_inl, empProcLInf_apply,
        jointMultIndex, empProc, Function.comp_apply]
      rw [integral_prod_snd_eq Q]
    | inr f =>
      simp only [hΦdef, lInfPrecomp_apply, jointMultProcLInf, lInfSum_inr, empProcLInf_apply,
        jointMultIndex, empProc, multProcCenteredLInf_apply]
      rw [integral_prod_mul_sub_integral Q]
      simp only [sub_zero]
  refine ⟨ν𝓙.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 hp,
    isTight_map_of_continuous ht hΦ, ?_, fun k φ => ?_⟩
  · have hw' := hw.map hΦ
    simp only [heq] at hw'
    exact hw'
  · rw [Measure.map_map (continuous_coordVec φ).measurable hΦ.measurable]
    have hc : coordVec φ ∘ Φ = coordVec (jointMultIndex P 𝓕 ∘ φ) := by
      funext z
      exact coordVec_lInfPrecomp _ φ z
    rw [hc, map_coordVec_eq (hm k (jointMultIndex P 𝓕 ∘ φ))]
    congr 1
    ext j l
    simp only [empiricalCovMatrix, Matrix.of_apply, Function.comp_apply]
    exact covariance_jointMultIndex hFm hQ0 (φ j) (φ l)

end Joint

/-! ### Corollary 2.9.4: multipliers with a non-zero mean -/

section NonCentred

variable {P : Measure 𝒳}

/-- The multiplier process `n^{-1/2} ∑ᵢ (ξᵢ f(Xᵢ) − μ Pf)` with `μ = E ξ` (Corollary 2.9.4,
p. 270), at the pairs `zᵢ = (ξᵢ, Xᵢ)`, as an element of `ℓ^∞(𝓕)`: the empirical process of the
pairs under `Q ⊗ P` on the class `{(t, x) ↦ t f(x)}` (`nonCenteredMultProcLInf_apply`). -/
noncomputable def nonCenteredMultProcLInf (Q : Measure ℝ) (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)}
    {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hEi : Integrable (fun y : ℝ × 𝒳 => |y.1| * G y.2) (Q.prod P)) {n : ℕ}
    (z : Fin n → ℝ × 𝒳) : LInf 𝓕 :=
  lInfPrecomp (multIndex 𝓕) (empProcLInf (Q.prod P) hEi (multClass_envelope hG) z)

theorem nonCenteredMultProcLInf_apply (Q : Measure ℝ) [SFinite Q] {𝓕 : Set (𝒳 → ℝ)}
    {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) [SFinite P]
    (hEi : Integrable (fun y : ℝ × 𝒳 => |y.1| * G y.2) (Q.prod P)) {n : ℕ}
    (z : Fin n → ℝ × 𝒳) (f : 𝓕) :
    nonCenteredMultProcLInf Q P hG hEi z f = (√(n : ℝ))⁻¹ *
      ∑ i, ((z i).1 * (f : 𝒳 → ℝ) (z i).2 - (∫ t, t ∂Q) * ∫ x, (f : 𝒳 → ℝ) x ∂P) := by
  simp only [nonCenteredMultProcLInf, lInfPrecomp_apply, empProcLInf_apply, multIndex, empProc]
  rw [integral_prod_mul (fun t : ℝ => t) (f : 𝒳 → ℝ)]

variable [IsProbabilityMeasure P]

/-- The covariance of `ξ f(X)` and `ξ g(X)` for `ξ ∼ Q` independent of `X ∼ P`:
`E ξ² P(fg) − (E ξ)² Pf Pg`. -/
theorem covariance_canonSample_mul_of_memLp {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) {f g : 𝒳 → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) :
    cov[(fun y : ℝ × 𝒳 => y.1 * f y.2) ∘ canonSample 0,
        (fun y : ℝ × 𝒳 => y.1 * g y.2) ∘ canonSample 0; canonLaw (Q.prod P)] =
      (∫ t, t ^ 2 ∂Q) * (∫ x, f x * g x ∂P) -
        (∫ t, t ∂Q) ^ 2 * ((∫ x, f x ∂P) * ∫ x, g x ∂P) := by
  have hmp : MeasurePreserving (canonSample 0) (canonLaw (Q.prod P)) (Q.prod P) :=
    ⟨measurable_canonSample 0, map_canonSample (Q.prod P) 0⟩
  have hF2 := (memLp_prod_mul (P := P) hQ2 hf2).comp_measurePreserving hmp
  have hG2 := (memLp_prod_mul (P := P) hQ2 hg2).comp_measurePreserving hmp
  have key : ∀ F : ℝ × 𝒳 → ℝ, Measurable F →
      ∫ ω, F (canonSample 0 ω) ∂canonLaw (Q.prod P) = ∫ y, F y ∂(Q.prod P) := fun F hF => by
    have hmap := map_canonSample (Q.prod P) 0
    conv_rhs => rw [← hmap]
    rw [integral_map (measurable_canonSample 0).aemeasurable hF.aestronglyMeasurable]
  rw [covariance_eq_sub hF2 hG2]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [key (fun y : ℝ × 𝒳 => y.1 * f y.2 * (y.1 * g y.2))
      ((measurable_fst.mul (hfm.comp measurable_snd)).mul
        (measurable_fst.mul (hgm.comp measurable_snd))),
    key (fun y : ℝ × 𝒳 => y.1 * f y.2) (measurable_fst.mul (hfm.comp measurable_snd)),
    key (fun y : ℝ × 𝒳 => y.1 * g y.2) (measurable_fst.mul (hgm.comp measurable_snd)),
    integral_prod_mul (fun t : ℝ => t) f, integral_prod_mul (fun t : ℝ => t) g,
    ← integral_prod_mul (fun t : ℝ => t ^ 2) (fun x => f x * g x)]
  congr 1
  · congr 1
    funext y
    ring
  · ring

/-- **Corollary 2.9.4** (p. 270) in the library's form: let `𝓕` be `IsDonskerL2`, nonempty and
pointwise measurable with an envelope `G ∈ L₂(P)`, and let the multipliers `ξᵢ ∼ Q` be i.i.d.,
independent of the data, with `E|ξ| < ∞`, mean `μ = ∫ t dQ`, `‖ξ − μ‖_{2,1} < ∞` and variance
`σ² = E(ξ − μ)² > 0`. Then `n^{-1/2} ∑ (ξᵢ δ_{Xᵢ} − μ P)` converges weakly in `ℓ^∞(𝓕)` to a tight
Borel law whose marginals are centered Gaussian with covariance `E ξ² P(fg) − μ² Pf Pg`, i.e.
`(σ² + μ²) P(fg) − μ² Pf Pg`, the covariance of the book's limit `μ𝔾 + σ𝔾' + σ Z P`. The
argument `hEi`, integrability of the pair envelope `|t| G(x)` used to define the process,
follows from the other hypotheses as `hQi.abs.mul_prod (hG2.integrable one_le_two)`.

Proof: `ξ f(X) = (ξ − μ)(f(X) − Pf) + μ f(X) + Pf · ξ − μ Pf`. The three classes
`{(t, x) ↦ (t − μ)(f(x) − Pf)}` (Theorem 2.9.2 for `ξ − μ`, transported along the shift
`(t, x) ↦ (t − μ, x)`), `{(t, x) ↦ f(x)}` and `{(t, x) ↦ t}` are Donsker under `Q ⊗ P`, so the
class `{(t, x) ↦ t f(x)}` is a bounded linear image of a Donsker class
(`IsDonsker.linearImage`), and its empirical process is the process of the corollary.

Deviations: `‖ξ − μ‖_{2,1} < ∞` in place of the book's `‖ξ‖_{2,1} < ∞`, and `σ² > 0` is assumed
(the proof uses Theorem 2.9.2 for `ξ − μ`); the limit is described by its marginals. -/
theorem IsDonskerL2.exists_weakConv_nonCenteredMultProcLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQi : Integrable id Q)
    (hL : lorentzNorm (Q.map fun t => t - ∫ s, s ∂Q) 2 ≠ ∞)
    (hσ : 0 < ∫ t, t ^ 2 ∂(Q.map fun t => t - ∫ s, s ∂Q))
    (hEi : Integrable (fun y : ℝ × 𝒳 => |y.1| * G y.2) (Q.prod P)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => nonCenteredMultProcLInf Q P hG hEi (fun i : Fin n => canonSample i ω))
        atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (Matrix.of fun j l => (∫ t, t ^ 2 ∂Q) * (∫ x, (φ j : 𝒳 → ℝ) x * (φ l : 𝒳 → ℝ) x ∂P) -
          (∫ t, t ∂Q) ^ 2 * ((∫ x, (φ j : 𝒳 → ℝ) x ∂P) * ∫ x, (φ l : 𝒳 → ℝ) x ∂P)) := by
  classical
  set μ := ∫ s, s ∂Q with hμdef
  set Q' := Q.map fun t => t - μ with hQ'def
  have hFm := hpm.1
  have hGi : Integrable G P := hG2.integrable one_le_two
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  have hPf : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ ∫ x, ‖G x‖ ∂P := fun f hf => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi.norm (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  have hPG : 0 ≤ ∫ x, ‖G x‖ ∂P := integral_nonneg fun x => norm_nonneg _
  have hshm : Measurable fun t : ℝ => t - μ := measurable_id.sub_const μ
  have : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff hshm.aemeasurable).2 inferInstance
  have hQ'0 : ∫ x, x ∂Q' = 0 := by
    have h := integral_map (μ := Q) hshm.aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
    simp only [id] at h
    rw [hQ'def, h, integral_sub (f := fun t : ℝ => t) hQi (integrable_const μ)]
    simp [hμdef]
  have hQ'2 := memLp_id_two_of_lorentzNorm_ne_top Q' hL
  have hQ2 : MemLp id 2 Q := by
    have h1 := hQ'2.comp_measurePreserving (⟨hshm, rfl⟩ : MeasurePreserving _ Q Q')
    have h3 := h1.add (memLp_const μ)
    convert h3 using 1
    funext t
    simp
  -- Step 1: the shifted centered class
  obtain ⟨ν₀, hν₀, ht₀, hw₀, -⟩ :=
    hD.exists_weakConv_multProcCenteredLInf hpm hG2 hG Q' hQ'0 hL hσ
  have hDc' := isDonskerL2_centeredMultClass_of_weakConv hFm hG2 hG Q' hQ'2 ht₀ hw₀
  have hS : MeasurePreserving (Prod.map (fun t : ℝ => t - μ) id) (Q.prod P) (Q'.prod P) :=
    MeasurePreserving.prod ⟨hshm, rfl⟩ (MeasurePreserving.id P)
  have hcm : ∀ h ∈ centeredMultClass P 𝓕, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩
    exact measurable_fst.mul (((hFm f hf).sub_const _).comp measurable_snd)
  have hA := hDc'.comp_measurePreserving hS hcm
  have hB := hD.comp_measurePreserving (measurePreserving_snd (μ := Q) (ν := P)) hFm
  set u : ℝ × 𝒳 → ℝ := fun y => y.1 with hudef
  have hu2 : MemLp u 2 (Q.prod P) := by
    have := memLp_prod_mul (P := P) hQ2 (memLp_const (1 : ℝ))
    simpa using this
  set 𝓐 := (fun h => h ∘ Prod.map (fun t : ℝ => t - μ) id) '' centeredMultClass P 𝓕 with h𝓐
  set 𝓑 := (fun f => f ∘ Prod.snd) '' 𝓕 with h𝓑
  have hU := (hA.union hB).adjoin hu2
  -- an envelope and measurability for the union
  set E : ℝ × 𝒳 → ℝ := fun y => (1 + |y.1| + |μ|) * (‖G y.2‖ + ∫ x, ‖G x‖ ∂P + 1) with hEdef
  have hEi' : Integrable E (Q.prod P) :=
    (((integrable_const 1).add hQi.abs).add (integrable_const _)).mul_prod
      ((hGi.norm.add (integrable_const _)).add (integrable_const _))
  have hE : ∀ h ∈ insert u (𝓐 ∪ 𝓑), ∀ y, |h y| ≤ E y := by
    intro h hh y
    have hc : 1 ≤ ‖G y.2‖ + ∫ x, ‖G x‖ ∂P + 1 := by linarith [norm_nonneg (G y.2)]
    have hy1 := abs_nonneg y.1
    have hμ1 := abs_nonneg μ
    rcases hh with rfl | (⟨_, ⟨f, hf, rfl⟩, rfl⟩ | ⟨f, hf, rfl⟩)
    · simp only [hudef, hEdef]
      calc |y.1| ≤ 1 + |y.1| + |μ| := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hc
    · simp only [hEdef, Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
      rw [abs_mul]
      have h1 : |y.1 - μ| ≤ 1 + |y.1| + |μ| := by
        linarith [abs_sub y.1 μ]
      have h2 : |f y.2 - ∫ x, f x ∂P| ≤ ‖G y.2‖ + ∫ x, ‖G x‖ ∂P + 1 :=
        ((abs_sub _ _).trans (add_le_add ((hG f hf y.2).trans (le_abs_self _)) (hPf f hf))).trans
          (le_add_of_nonneg_right zero_le_one)
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    · simp only [hEdef, Function.comp_apply]
      have h2 : |f y.2| ≤ ‖G y.2‖ + ∫ x, ‖G x‖ ∂P + 1 := by
        rw [Real.norm_eq_abs]
        linarith [(hG f hf y.2).trans (le_abs_self (G y.2))]
      exact h2.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hmU : ∀ h ∈ insert u (𝓐 ∪ 𝓑), Measurable h := by
    rintro h (rfl | (⟨_, ⟨f, hf, rfl⟩, rfl⟩ | ⟨f, hf, rfl⟩))
    · exact measurable_fst
    · exact (measurable_fst.mul (((hFm f hf).sub_const _).comp measurable_snd)).comp
        (hshm.prodMap measurable_id)
    · exact (hFm f hf).comp measurable_snd
  have : Nonempty (insert u (𝓐 ∪ 𝓑) : Set (ℝ × 𝒳 → ℝ)) := ⟨⟨u, mem_insert _ _⟩⟩
  have hDU : IsDonsker (Q.prod P) (insert u (𝓐 ∪ 𝓑)) := hU.isDonsker hmU hEi' hE
  -- the multiplier class as a bounded linear image
  have hrec : ∀ c ∈ multClass 𝓕, (fun x => c (1, x)) ∈ 𝓕 ∧
      ∀ y : ℝ × 𝒳, c y = y.1 * c (1, y.2) := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨by simpa using hf, fun y => by simp⟩
  set fc : multClass 𝓕 → 𝒳 → ℝ := fun c x => (c : ℝ × 𝒳 → ℝ) (1, x) with hfcdef
  have hfc : ∀ c : multClass 𝓕, fc c ∈ 𝓕 := fun c => (hrec c c.2).1
  have hDm : IsDonsker (Q.prod P) (multClass 𝓕) := by
    refine hDU.linearImage (k := 3) (fun c => ![1, μ, ∫ x, fc c x ∂P])
      (fun c => ![⟨fun y => (y.1 - μ) * (fc c y.2 - ∫ x, fc c x ∂P),
          mem_insert_of_mem _ (Or.inl ⟨_, ⟨fc c, hfc c, rfl⟩, rfl⟩)⟩,
        ⟨fun y => fc c y.2, mem_insert_of_mem _ (Or.inr ⟨fc c, hfc c, rfl⟩)⟩,
        ⟨u, mem_insert _ _⟩])
      (fun c => -(μ * ∫ x, fc c x ∂P)) (M := 1 + |μ| + ∫ x, ‖G x‖ ∂P) ?_ ?_ ?_
    · intro c j
      have h1 := hPf _ (hfc c)
      have h2 := abs_nonneg μ
      fin_cases j
      · show |(1 : ℝ)| ≤ _
        rw [abs_one]
        linarith
      · show |μ| ≤ _
        linarith
      · show |∫ x, fc c x ∂P| ≤ _
        linarith
    · intro c j
      fin_cases j
      · exact ((hEi'.mono' ((hmU _ (mem_insert_of_mem _ (Or.inl ⟨_, ⟨fc c, hfc c, rfl⟩,
          rfl⟩))).aestronglyMeasurable) (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs]
            exact hE _ (mem_insert_of_mem _ (Or.inl ⟨_, ⟨fc c, hfc c, rfl⟩, rfl⟩)) y)))
      · exact ((hEi'.mono' ((hmU _ (mem_insert_of_mem _ (Or.inr ⟨fc c, hfc c, rfl⟩))
          ).aestronglyMeasurable) (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs]
            exact hE _ (mem_insert_of_mem _ (Or.inr ⟨fc c, hfc c, rfl⟩)) y)))
      · exact hu2.integrable one_le_two
    · intro c y
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hudef, one_mul]
      rw [(hrec c c.2).2 y]
      ring
  -- the Donsker property in the `L₂` form, and weak convergence with Gaussian marginals
  have hmm : ∀ c ∈ multClass 𝓕, Measurable c := by
    rintro _ ⟨f, hf, rfl⟩
    exact measurable_fst.mul ((hFm f hf).comp measurable_snd)
  have hm2 : ∀ c ∈ multClass 𝓕, MemLp c 2 (Q.prod P) := by
    rintro _ ⟨f, hf, rfl⟩
    exact memLp_prod_mul hQ2 (hf2 f hf)
  have hDm2 : IsDonskerL2 (Q.prod P) (multClass 𝓕) :=
    hDm.isDonskerL2 hmm hm2 (M := |μ| * ∫ x, ‖G x‖ ∂P) (by
      rintro _ ⟨f, hf, rfl⟩
      rw [integral_prod_mul (fun t : ℝ => t) f, abs_mul]
      exact mul_le_mul_of_nonneg_left (hPf f hf) (abs_nonneg _))
  obtain ⟨f₀, hf₀⟩ := (inferInstance : Nonempty 𝓕)
  have : Nonempty (multClass 𝓕) := ⟨⟨fun y => y.1 * f₀ y.2, f₀, hf₀, rfl⟩⟩
  obtain ⟨ν', hp, ht, hw, hm⟩ := hDm2.exists_weakConv hmm hEi (multClass_envelope hG)
  have hΦ : Continuous (lInfPrecomp (multIndex 𝓕)) := continuous_lInfPrecomp _
  refine ⟨ν'.map (lInfPrecomp (multIndex 𝓕)),
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 hp,
    isTight_map_of_continuous ht hΦ, hw.map hΦ, fun k φ => ?_⟩
  rw [Measure.map_map (continuous_coordVec φ).measurable hΦ.measurable]
  have hc : coordVec φ ∘ lInfPrecomp (multIndex 𝓕) = coordVec (multIndex 𝓕 ∘ φ) := by
    funext z
    exact coordVec_lInfPrecomp _ φ z
  rw [hc, map_coordVec_eq (hm k (multIndex 𝓕 ∘ φ))]
  congr 1
  ext j l
  simp only [empiricalCovMatrix, Matrix.of_apply, Function.comp_apply, multIndex]
  exact covariance_canonSample_mul_of_memLp hQ2 (hFm _ (φ j).2) (hFm _ (φ l).2)
    (hf2 _ (φ j).2) (hf2 _ (φ l).2)

end NonCentred

end EmpiricalProcess
