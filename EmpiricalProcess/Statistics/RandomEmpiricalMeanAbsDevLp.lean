/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalMeanAbsDev
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# The mean absolute deviation in `ℓ_p` norms

van der Vaart and Wellner (2023), §3.13, Problem 3.13.4 (iii) (p. 584), the normal limit for
the `ℓ_p` norms with `1 < p < ∞`. For i.i.d. `X₁, X₂, …` in `ℝ^d` the mean absolute deviation
is `Dₙ = n⁻¹ ∑ᵢ ‖Xᵢ − X̄ₙ‖_p`.

## Main results

* `differentiableAt_norm_piLp`: for `1 < p < ∞` the `ℓ_p` norm
  `‖x‖_p = (∑ᵢ ‖xᵢ‖^p)^{1/p}` on a finite product of real inner product spaces (in particular
  on `ℝ^d`) is differentiable at every `x ≠ 0`.
* `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_of_ne_zero`: the normal limit
  `√n (Dₙ − E‖X₁ − μ₀‖) ⇝ N(0, v)` for any finite-dimensional norm that is differentiable away
  from `0`, under `P(X₁ = μ₀) = 0` (`μ₀ = EX₁`).
* `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp`: **Problem 3.13.4 (iii), normal limit, for
  `ℓ_p`, `1 < p < ∞`**, every `d` (more generally a finite product of finite-dimensional real
  inner product spaces with the `ℓ_p` combination of the norms), under `P(X₁ = μ₀) = 0`;
  `v = Var(‖X₁ − μ₀‖_p − c(X₁ − μ₀))` with `c = E D‖·‖_p(X₁ − μ₀)`.
* `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp_gaussian`: non-vacuity, with every
  hypothesis discharged and a non-degenerate limit (`v ≠ 0`), for `Xᵢ = Zᵢ v` with `Zᵢ` i.i.d.
  standard normal and any fixed `v ≠ 0`.

## Not formalized

* The variance `v` is not computed in closed form, and the non-vacuity example lives on a line
  (the `ℓ_p` structure enters only through `‖v‖_p` and `D‖·‖_p(v)`); a law with full-dimensional
  support is not treated.
* For `p = 1` and `p = ∞` the norm is not differentiable on coordinate hyperplanes, respectively
  where the largest absolute coordinates tie; there the general theorem
  `tendstoInDistribution_sqrt_mul_meanAbsDev_sub` applies with its almost-sure differentiability
  hypothesis, which is not reduced to a condition on the law here. Without that hypothesis the
  limit is `G + ψ(Z)` for every `1 ≤ p ≤ ∞` (not normal in general, e.g. with an atom at `μ₀`
  or for `p ∈ {1, ∞}`):
  `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp_dir` in
  `EmpiricalProcess.Statistics.RandomEmpiricalMeanAbsDevDir`.
-/

namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

section PiLpNorm

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
  [∀ i, InnerProductSpace ℝ (β i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Differentiability of `ℓ_p` norms away from the origin**: for `1 < p < ∞`,
`x ↦ ‖x‖_p = (∑ᵢ ‖xᵢ‖^p)^{1/p}` on `PiLp p β` (each `β i` a real inner product space) is
differentiable at every `x ≠ 0`: each `‖·‖^p` is differentiable for `p > 1`, and `t ↦ t^{1/p}`
is differentiable at `t > 0`. -/
theorem differentiableAt_norm_piLp (hp1 : 1 < p) (hpt : p ≠ ∞) {x : PiLp p β} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun u : PiLp p β => ‖u‖) x := by
  have hq : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
    simpa using this
  have hq0 : 0 < p.toReal := by linarith
  set S : PiLp p β → ℝ := fun u => ∑ i, ‖u i‖ ^ p.toReal with hS
  have heq : (fun u : PiLp p β => ‖u‖) = fun u => S u ^ (1 / p.toReal) := by
    funext u
    exact PiLp.norm_eq_sum hq0 u
  have hSd : DifferentiableAt ℝ S x := by
    refine DifferentiableAt.fun_sum fun i _ => ?_
    exact (differentiable_norm_rpow hq).differentiableAt.comp x
      (PiLp.proj p (𝕜 := ℝ) β i).differentiableAt
  have hSx : S x ≠ 0 := by
    intro h0
    apply hx
    have h1 : ‖x‖ = 0 := by
      rw [PiLp.norm_eq_sum hq0 x]
      change S x ^ (1 / p.toReal) = 0
      rw [h0, Real.zero_rpow (by positivity)]
    exact norm_eq_zero.1 h1
  rw [heq]
  exact hSd.rpow_const (Or.inl hSx)

end PiLpNorm

section Normal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The normal limit of the mean absolute deviation for norms smooth away from `0`**: if the
norm of the finite-dimensional space `E` is differentiable at every nonzero point and
`P(X₁ = EX₁) = 0`, then `√n (Dₙ − E‖X₁ − μ₀‖) ⇝ N(0, v)`,
`v = Var(‖X₁ − μ₀‖ − c(X₁ − μ₀))`, `c = E D‖·‖(X₁ − μ₀)`. -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_of_ne_zero {X : ℕ → Ω → E}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hnd : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun u : E => ‖u‖) x)
    (hatom : μ {ω | X 0 ω = μ[X 0]} = 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 (Var[fun ω => ‖X 0 ω - μ[X 0]‖ -
      μ[fun ω => fderiv ℝ (fun u : E => ‖u‖) (X 0 ω - μ[X 0])] (X 0 ω - μ[X 0]); μ]).toNNReal)
      μ') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - μ[fun ω => ‖X 0 ω - μ[X 0]‖]))
      atTop G (fun _ => μ) μ' := by
  refine tendstoInDistribution_sqrt_mul_meanAbsDev_sub hX hX2 hind hid ?_ hG
  have : ∀ᵐ ω ∂μ, X 0 ω ≠ μ[X 0] := by
    rw [ae_iff]; simpa using hatom
  filter_upwards [this] with ω hω
  exact hnd _ (sub_ne_zero.2 hω)

end Normal

section PiLpNormal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
  [∀ i, InnerProductSpace ℝ (β i)] [∀ i, FiniteDimensional ℝ (β i)]
  [∀ i, MeasurableSpace (β i)] [∀ i, BorelSpace (β i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Problem 3.13.4 (iii), the normal limit for `ℓ_p` norms, `1 < p < ∞`** (van der Vaart and
Wellner (2023), p. 584): for i.i.d. `X₁, X₂, …` in `PiLp p β` (the book: `ℝ^d` with the `ℓ_p`
norm; here any finite product of finite-dimensional real inner product spaces) with
`E‖X₁‖² < ∞` and `P(X₁ = μ₀) = 0` (`μ₀ = EX₁`), `√n (Dₙ − E‖X₁ − μ₀‖_p) ⇝ N(0, v)` with
`v = Var(‖X₁ − μ₀‖_p − c(X₁ − μ₀))`, `c = E D‖·‖_p(X₁ − μ₀)`. The book's "appropriate
additional assumptions" reduce to the absence of an atom at the mean, since the norm is
differentiable away from `0` (`differentiableAt_norm_piLp`). The book takes `p ∈ ℕ`; here `p`
is any extended real in `(1, ∞)`. Non-vacuity:
`tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp_gaussian`. -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp (hp1 : 1 < p) (hpt : p ≠ ∞)
    {X : ℕ → Ω → PiLp p β}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hatom : μ {ω | X 0 ω = μ[X 0]} = 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 (Var[fun ω => ‖X 0 ω - μ[X 0]‖ -
      μ[fun ω => fderiv ℝ (fun u : PiLp p β => ‖u‖) (X 0 ω - μ[X 0])] (X 0 ω - μ[X 0]);
        μ]).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - μ[fun ω => ‖X 0 ω - μ[X 0]‖]))
      atTop G (fun _ => μ) μ' :=
  tendstoInDistribution_sqrt_mul_meanAbsDev_sub_of_ne_zero hX hX2 hind hid
    (fun _ hx => differentiableAt_norm_piLp hp1 hpt hx) hatom hG

end PiLpNormal

section PiLpExample

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
  [∀ i, InnerProductSpace ℝ (β i)] [∀ i, FiniteDimensional ℝ (β i)]
  [∀ i, MeasurableSpace (β i)] [∀ i, BorelSpace (β i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Non-vacuity of `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp`**: for `1 < p < ∞`,
any `v ≠ 0` in `PiLp p β` and the canonical i.i.d. standard normal sequence `Zᵢ(ω) = ωᵢ` on
`(ℝ^ℕ, N(0, 1)^∞)`, the variables `Xᵢ = Zᵢ v` satisfy every hypothesis, and the limit variance
`v' = Var(‖X₁ − μ₀‖_p − c(X₁ − μ₀))` is not `0`: here `μ₀ = 0` and the summand is
`|Z₁| ‖v‖_p − Z₁ c(v)`, which is not almost surely constant. -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp_gaussian (hp1 : 1 < p)
    (hpt : p ≠ ∞) {v : PiLp p β} (hv : v ≠ 0) :
    ∃ V : ℝ, V = Var[fun ω : ℕ → ℝ => ‖ω 0 • v -
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω : ℕ → ℝ => ω 0 • v]‖ -
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω : ℕ → ℝ =>
          fderiv ℝ (fun u : PiLp p β => ‖u‖) (ω 0 • v -
            (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω : ℕ → ℝ => ω 0 • v])]
          (ω 0 • v - (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω : ℕ → ℝ => ω 0 • v]);
        Measure.infinitePi fun _ : ℕ => gaussianReal 0 1] ∧ V ≠ 0 ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n * ((n : ℝ)⁻¹ *
          ∑ i ∈ Finset.range n, ‖ω i • v - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ω k • v‖ -
          (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω : ℕ → ℝ => ‖ω 0 • v -
            (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω : ℕ → ℝ => ω 0 • v]‖]))
        atTop id (fun _ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
        (gaussianReal 0 V.toNNReal) := by
  set P := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1 with hP
  set L := ContinuousLinearMap.toSpanSingleton ℝ v with hL
  have hLm : Measurable fun x : ℝ => x • v := L.continuous.measurable
  have hmap : ∀ i, P.map (fun ω : ℕ → ℝ => ω i) = gaussianReal 0 1 := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).map_eq
  have hZm : ∀ i, Measurable fun ω : ℕ → ℝ => ω i := fun i => measurable_pi_apply i
  have hXm : ∀ i, Measurable fun ω : ℕ → ℝ => ω i • v := fun i => hLm.comp (hZm i)
  have hZid : ∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω : ℕ → ℝ => ω 0) P P := fun i =>
    ⟨(hZm i).aemeasurable, (hZm 0).aemeasurable, by rw [hmap, hmap]⟩
  have hind : iIndepFun (fun i (ω : ℕ → ℝ) => ω i • v) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id).comp (fun _ x => x • v) fun _ => hLm
  have hZ2 : MemLp (fun ω : ℕ → ℝ => ω 0) 2 P := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hmap 0] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hZm 0).aemeasurable).1 this
  have hX2 : MemLp (fun ω : ℕ → ℝ => ω 0 • v) 2 P := L.comp_memLp' hZ2
  have hZmean : P[fun ω : ℕ → ℝ => ω 0] = 0 := by
    calc P[fun ω : ℕ → ℝ => ω 0] = ∫ x, x ∂(P.map fun ω : ℕ → ℝ => ω 0) :=
          (integral_map (hZm 0).aemeasurable aestronglyMeasurable_id).symm
      _ = 0 := by rw [hmap 0]; exact integral_id_gaussianReal
  have hmean : P[fun ω : ℕ → ℝ => ω 0 • v] = 0 := by
    rw [integral_smul_const, hZmean, zero_smul]
  have hZ0 : P {ω : ℕ → ℝ | ω 0 = 0} = 0 := by
    have h0 : gaussianReal 0 1 {(0 : ℝ)} = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
    rw [← hmap 0, Measure.map_apply (hZm 0) (measurableSet_singleton 0)] at h0
    exact h0
  have hatom : P {ω | ω 0 • v = P[fun ω : ℕ → ℝ => ω 0 • v]} = 0 := by
    rw [hmean]
    refine measure_mono_null (fun ω hω => ?_) hZ0
    simp only [mem_ofPred_eq] at hω ⊢
    exact (smul_eq_zero.1 hω).resolve_right hv
  set V := Var[fun ω : ℕ → ℝ => ‖ω 0 • v - P[fun ω : ℕ → ℝ => ω 0 • v]‖ -
      P[fun ω : ℕ → ℝ => fderiv ℝ (fun u : PiLp p β => ‖u‖) (ω 0 • v - P[fun ω : ℕ → ℝ => ω 0 • v])]
        (ω 0 • v - P[fun ω : ℕ → ℝ => ω 0 • v]); P] with hV
  refine ⟨V, rfl, ?_, tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp hp1 hpt
    (X := fun i (ω : ℕ → ℝ) => ω i • v) hXm hX2 hind
    (fun i => (hZid i).comp hLm) hatom HasLaw.id⟩
  -- non-degeneracy
  set c := P[fun ω : ℕ → ℝ => fderiv ℝ (fun u : PiLp p β => ‖u‖)
    (ω 0 • v - P[fun ω : ℕ → ℝ => ω 0 • v])] with hc
  have hY2 : MemLp (fun ω : ℕ → ℝ => ‖ω 0 • v - P[fun ω : ℕ → ℝ => ω 0 • v]‖ -
      c (ω 0 • v - P[fun ω : ℕ → ℝ => ω 0 • v])) 2 P := by
    have h1 : MemLp (fun ω : ℕ → ℝ => ω 0 • v - P[fun ω : ℕ → ℝ => ω 0 • v]) 2 P :=
      hX2.sub (memLp_const _)
    exact h1.norm.sub (c.comp_memLp' h1)
  intro hvar
  have hae := ae_eq_integral_of_variance_eq_zero hY2 hvar
  set C := P[fun ω : ℕ → ℝ => ‖ω 0 • v - P[fun ω : ℕ → ℝ => ω 0 • v]‖ -
      c (ω 0 • v - P[fun ω : ℕ → ℝ => ω 0 • v])]
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmeas : MeasurableSet {x : ℝ | |x| - c v / ‖v‖ * x = C / ‖v‖} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hg : ∀ᵐ x ∂(gaussianReal 0 1), |x| - c v / ‖v‖ * x = C / ‖v‖ := by
    rw [← hmap 0, ae_map_iff (hZm 0).aemeasurable hmeas]
    filter_upwards [hae] with ω hω
    simp only [hmean, sub_zero, norm_smul, Real.norm_eq_abs, map_smul, smul_eq_mul] at hω
    rw [← hω]
    field_simp
  exact not_ae_abs_sub_mul_eq_gaussian _ _ hg

end PiLpExample

end RandomEmpirical

end EmpiricalProcess
