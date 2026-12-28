/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.PreGaussianEntropy
import EmpiricalProcess.Donsker.ProductGlivenkoCantelli

/-!
# Images of pre-Gaussian classes under continuous operators on `L₂(P)`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10,
**Problem 2.10.6** (p. 295): "If `𝓕` is `P`-pre-Gaussian and `A : L₂(P) → L₂(P)` is continuous,
then the class `{A f : f ∈ 𝓕}` is `P`-pre-Gaussian."

**The statement is false as printed**, even for a continuous *linear* `A` (so under either
reading of "continuous"). Pre-Gaussianity (§2.1.2, p. 138) is governed by the centered seminorm
`ρ_P(f) = ‖f − P f‖_{P,2}`, which ignores constants, while `A` need not map constants to
constants. Take `𝓕 = {c : c ∈ ℝ}`, the constants: the Brownian bridge vanishes on `𝓕`, so `𝓕` is
pre-Gaussian (it is even Donsker). For `h ∈ L₂(P)` with `Var_P h > 0`, the rank-one operator

  `A f = (P f) h`

is continuous and linear on `L₂(P)`, and `A c = c h`. The image `{c h : c ∈ ℝ}` has
`ρ_P(c h − c' h) = |c − c'| (Var_P h)^{1/2}`, so it is not totally bounded for `ρ_P`, and a
pre-Gaussian class is totally bounded for `ρ_P` (p. 138, via Example 1.5.10).

## Main definitions

* `l2Image P A 𝓕`: the image `{A f : f ∈ 𝓕}` of a class of square-integrable functions under a
  map `A : L₂(P) → L₂(P)` of equivalence classes, each image represented by a function
  (Mathlib's representative of the class `A f`).
* `meanSmulL2 P h`: the continuous linear operator `f ↦ (P f) h` on `L₂(P)`.

## Main results

* `not_isPreGaussian_of_forall_finset`: a class that is not totally bounded for `ρ_P` is not
  pre-Gaussian.
* `not_isPreGaussian_of_ae_eq_mul`: a class consisting, up to `P`-null sets, of all multiples
  `c h` of a function `h` with `Var_P h > 0` is not pre-Gaussian.
* `isPreGaussian_const_and_not_isPreGaussian_l2Image`: **Problem 2.10.6 is false**: for every
  probability measure `P` and every `h ∈ L₂(P)` with `Var_P h > 0`, the constants are
  pre-Gaussian and their image under `f ↦ (P f) h` is not.
* `exists_continuousLinearMap_not_isPreGaussian_l2Image`: the same as an existence statement,
  under the uniform law on `Bool` with `h = 1_{true}`.

## Remarks

* A correct version (not formalized here) adds `sup_{f ∈ 𝓕} |P f| < ∞` and takes `A` bounded and
  linear: then `A f − P(A f) = Π A(f − P f) + (P f) Π A 1` with `Π g = g − P g`, and the
  pre-Gaussian property passes to images under bounded linear maps of the isonormal process
  (Dudley 1967) and to sums with a bounded segment. This uses Gaussian-process theory beyond the
  library and is not proved here. With only `A` continuous (nonlinear), the bounded-means version
  is also false in general; that counterexample is not formalized.
* The image class is a set of functions, each a representative of an element of `L₂(P)`. The
  conclusions here depend only on the `P`-equivalence classes (`centeredL2Dist_congr_ae`), so they
  hold for every choice of representatives.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### The centered distance -/

omit [IsProbabilityMeasure P] in
/-- `ρ_P(f − g)` depends only on the `P`-equivalence classes of `f` and `g`. -/
theorem centeredL2Dist_congr_ae {f f' g g' : 𝒳 → ℝ} (hf : f =ᵐ[P] f') (hg : g =ᵐ[P] g') :
    centeredL2Dist P f g = centeredL2Dist P f' g' := by
  unfold centeredL2Dist
  rw [integral_congr_ae hf, integral_congr_ae hg]
  exact eLpNorm_congr_ae ((hf.sub hg).sub (ae_eq_refl _))

omit [IsProbabilityMeasure P] in
/-- `ρ_P(a h − b h) = |a − b| ‖h − P h‖_{P,2}`. -/
theorem centeredL2Dist_mul_left (h : 𝒳 → ℝ) (a b : ℝ) :
    centeredL2Dist P (fun x => a * h x) (fun x => b * h x) =
      ‖a - b‖ₑ * eLpNorm (fun x => h x - ∫ y, h y ∂P) 2 P := by
  unfold centeredL2Dist
  rw [integral_const_mul, integral_const_mul, ← eLpNorm_const_smul]
  congr 1
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Classes that are not pre-Gaussian -/

/-- **A pre-Gaussian class is totally bounded for `ρ_P`** (p. 138, via Example 1.5.10), in
contrapositive form: if for some `δ > 0` every finite subset `N` of `𝓖` leaves a member of `𝓖`
at `ρ_P`-distance at least `δ` from all of `N`, then `𝓖` is not pre-Gaussian. -/
theorem not_isPreGaussian_of_forall_finset {𝓖 : Set (𝒳 → ℝ)} (hg2 : ∀ g ∈ 𝓖, MemLp g 2 P)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ N : Finset (𝒳 → ℝ), (N : Set (𝒳 → ℝ)) ⊆ 𝓖 →
      ∃ g ∈ 𝓖, ∀ g' ∈ N, ENNReal.ofReal δ ≤ centeredL2Dist P g g') :
    ¬ IsPreGaussian P 𝓖 := by
  intro hpg
  obtain ⟨δ₀, hδ₀, hnet⟩ := hpg.exists_centered_net hg2 one_pos
  obtain ⟨N, hN, hcov, -⟩ := hnet (min δ (δ₀ / 2)) (lt_min hδ (by positivity))
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  obtain ⟨g, hg, hfar⟩ := h N hN
  obtain ⟨g', hg', hlt⟩ := hcov g hg
  exact absurd (hlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    (not_lt.2 (hfar g' hg'))

/-- **All multiples of a non-degenerate function are not pre-Gaussian**: if `h ∈ L₂(P)` has
`‖h − P h‖_{P,2} ≠ 0` (`Var_P h > 0`) and `𝓖 ⊆ L₂(P)` consists, up to `P`-null sets, of
multiples `c h` and contains (up to `P`-null sets) every multiple `c h`, `c ∈ ℝ`, then `𝓖` is
not pre-Gaussian: `ρ_P(c h − c' h) = |c − c'| (Var_P h)^{1/2}` is unbounded. -/
theorem not_isPreGaussian_of_ae_eq_mul {h : 𝒳 → ℝ} (hh : MemLp h 2 P)
    (hσ : eLpNorm (fun x => h x - ∫ y, h y ∂P) 2 P ≠ 0) {𝓖 : Set (𝒳 → ℝ)}
    (hg2 : ∀ g ∈ 𝓖, MemLp g 2 P) (hmem : ∀ g ∈ 𝓖, ∃ c : ℝ, g =ᵐ[P] fun x => c * h x)
    (hall : ∀ c : ℝ, ∃ g ∈ 𝓖, g =ᵐ[P] fun x => c * h x) : ¬ IsPreGaussian P 𝓖 := by
  classical
  set σ := eLpNorm (fun x => h x - ∫ y, h y ∂P) 2 P with hσdef
  have hσt : σ ≠ ⊤ := (hh.sub (memLp_const (∫ y, h y ∂P))).eLpNorm_ne_top
  have hσr : 0 < σ.toReal := ENNReal.toReal_pos hσ hσt
  refine not_isPreGaussian_of_forall_finset hg2 one_pos fun N hN => ?_
  choose! coef hcoef using hmem
  set C : ℝ := ∑ g' ∈ N, |coef g'|
  set c : ℝ := C + σ.toReal⁻¹ with hcdef
  obtain ⟨g, hg, hgc⟩ := hall c
  refine ⟨g, hg, fun g' hg' => ?_⟩
  rw [centeredL2Dist_congr_ae hgc (hcoef g' (hN hg')),
    centeredL2Dist_mul_left h c (coef g'), ← hσdef]
  have hle : |coef g'| ≤ C :=
    Finset.single_le_sum (f := fun g' => |coef g'|) (fun _ _ => abs_nonneg _) hg'
  have h1 : σ.toReal⁻¹ ≤ |c - coef g'| := by
    have := le_abs_self (c - coef g')
    have := le_abs_self (coef g')
    linarith
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hσt,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = σ.toReal⁻¹ * σ.toReal := (inv_mul_cancel₀ hσr.ne').symm
    _ ≤ |c - coef g'| * σ.toReal := mul_le_mul_of_nonneg_right h1 hσr.le

/-! ### Operators on `L₂(P)` -/

variable (P) in
/-- **The image of a class under a map of `L₂(P)`** (Problem 2.10.6, p. 295): `{A f : f ∈ 𝓕}`
for the square-integrable members `f` of `𝓕`, where `A` acts on `P`-equivalence classes and each
`A f` is represented by a function (Mathlib's representative of the class). -/
def l2Image (A : Lp ℝ 2 P → Lp ℝ 2 P) (𝓕 : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  {g | ∃ f ∈ 𝓕, ∃ hf : MemLp f 2 P, g = ⇑(A (hf.toLp f))}

omit [IsProbabilityMeasure P] in
theorem memLp_of_mem_l2Image {A : Lp ℝ 2 P → Lp ℝ 2 P} {𝓕 : Set (𝒳 → ℝ)} {g : 𝒳 → ℝ}
    (hg : g ∈ l2Image P A 𝓕) : MemLp g 2 P := by
  obtain ⟨f, -, hf, rfl⟩ := hg
  exact Lp.memLp _

variable (P) in
/-- The rank-one operator `f ↦ (P f) h = ⟨1, f⟩ h` on `L₂(P)`, continuous and linear. -/
noncomputable def meanSmulL2 (h : Lp ℝ 2 P) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (innerSL ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P univ) (1 : ℝ))).smulRight h

theorem meanSmulL2_apply (h f : Lp ℝ 2 P) : meanSmulL2 P h f = (∫ x, f x ∂P) • h := by
  rw [meanSmulL2, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    L2.inner_indicatorConstLp_one, setIntegral_univ]

/-- `A c = c h` for the constant `c`, up to a `P`-null set. -/
theorem coeFn_meanSmulL2_toLp_const {h : 𝒳 → ℝ} (hh : MemLp h 2 P) (c : ℝ)
    (hc : MemLp (fun _ : 𝒳 => c) 2 P) :
    ⇑(meanSmulL2 P (hh.toLp h) (hc.toLp _)) =ᵐ[P] fun x => c * h x := by
  have hint : ∫ x, (hc.toLp (fun _ : 𝒳 => c) : 𝒳 → ℝ) x ∂P = c := by
    rw [integral_congr_ae hc.coeFn_toLp]; simp
  rw [meanSmulL2_apply, hint]
  filter_upwards [Lp.coeFn_smul c (hh.toLp h), hh.coeFn_toLp] with x hx hx'
  rw [hx, Pi.smul_apply, hx', smul_eq_mul]

/-! ### Problem 2.10.6 is false -/

/-- **Problem 2.10.6 (p. 295) is false as printed.** For every probability measure `P` and every
`h ∈ L₂(P)` with `‖h − P h‖_{P,2} ≠ 0`, the class of constants is `P`-pre-Gaussian, while its
image under the continuous linear operator `A f = (P f) h` of `L₂(P)` (`meanSmulL2`), the class
`{c h : c ∈ ℝ}`, is not `P`-pre-Gaussian (for any choice of representatives). -/
theorem isPreGaussian_const_and_not_isPreGaussian_l2Image {h : 𝒳 → ℝ} (hh : MemLp h 2 P)
    (hσ : eLpNorm (fun x => h x - ∫ y, h y ∂P) 2 P ≠ 0) :
    IsPreGaussian P (range fun c : ℝ => fun _ : 𝒳 => c) ∧
      ¬ IsPreGaussian P
        (l2Image P (meanSmulL2 P (hh.toLp h)) (range fun c : ℝ => fun _ : 𝒳 => c)) := by
  refine ⟨(isDonsker_range_const P).isPreGaussian (by rintro _ ⟨c, rfl⟩; exact measurable_const)
    (by rintro _ ⟨c, rfl⟩; exact memLp_const c), ?_⟩
  refine not_isPreGaussian_of_ae_eq_mul hh hσ (fun g hg => memLp_of_mem_l2Image hg) ?_ ?_
  · rintro g ⟨f, ⟨c, rfl⟩, hf, rfl⟩
    exact ⟨c, coeFn_meanSmulL2_toLp_const hh c hf⟩
  · intro c
    exact ⟨_, ⟨fun _ => c, ⟨c, rfl⟩, memLp_const c, rfl⟩,
      coeFn_meanSmulL2_toLp_const hh c (memLp_const c)⟩

/-- `1_{true} − 1/2` is not `boolLaw`-a.e. zero. -/
theorem eLpNorm_boolTrueIndicator_centered_ne_zero :
    eLpNorm (fun b => boolTrueIndicator b - ∫ y, boolTrueIndicator y ∂boolLaw) 2 boolLaw ≠ 0 := by
  rw [integral_boolTrueIndicator]
  intro h0
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  have hnull : boolLaw {b | boolTrueIndicator b - 2⁻¹ ≠ 0} = 0 := ae_iff.1 h0
  have htrue : boolLaw {true} = 0 :=
    measure_mono_null (fun b hb => by
      rw [mem_singleton_iff.1 hb]; simp [boolTrueIndicator]; norm_num) hnull
  simp [boolLaw] at htrue

/-- **Problem 2.10.6 is false: a concrete instance.** Under the uniform law on `Bool`, the
constants are pre-Gaussian, and their image under the continuous linear operator
`f ↦ (P f) 1_{true}` of `L₂(P)` is not pre-Gaussian. -/
theorem exists_continuousLinearMap_not_isPreGaussian_l2Image :
    ∃ A : Lp ℝ 2 boolLaw →L[ℝ] Lp ℝ 2 boolLaw,
      IsPreGaussian boolLaw (range fun c : ℝ => fun _ : Bool => c) ∧
        ¬ IsPreGaussian boolLaw (l2Image boolLaw A (range fun c : ℝ => fun _ : Bool => c)) := by
  have hh : MemLp boolTrueIndicator 2 boolLaw :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun b => by cases b <;> simp [boolTrueIndicator])
  exact ⟨_, isPreGaussian_const_and_not_isPreGaussian_l2Image hh
    eLpNorm_boolTrueIndicator_centered_ne_zero⟩

end EmpiricalProcess
