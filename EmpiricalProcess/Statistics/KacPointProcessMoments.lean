/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KacDonskerConverse

/-!
# Moments of the Kac empirical point process

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.2
"Poissonization", pp. 489–490. Let `X₁, X₂, …` be i.i.d. with law `P` (the coordinates of
`(𝒳^∞, P^∞)`) and let `N ~ Po(r)` be independent of them (the second coordinate of
`(𝒳^∞, P^∞) × (ℕ, Po(r))`). The Kac empirical point process is `𝐍 = ∑_{i < N} δ_{Xᵢ}`, so
`𝐍(f) = ∑_{i < N} f(Xᵢ)` (`kacSum f`); the book takes `r = n` and writes `𝐍ₙ`. The book states
(p. 490) that `E 𝐍ₙ(f) = nPf`, `var 𝐍ₙ(f) = nPf²`, and that the Kac process
`𝐙ₙ = n^{-1/2}(𝐍ₙ − nP)` has covariance `E 𝐙ₙ(f) 𝐙ₙ(g) = Pfg` for every `n`. This file proves
these identities for every rate `r`.

## Main results

* `integral_kacSum`: `E 𝐍(f) = r Pf` for measurable `f ∈ L₁(P)`.
* `integral_kacSum_mul`: `E 𝐍(f) 𝐍(g) = r P(fg) + r² Pf Pg` for measurable `f, g ∈ L₂(P)`.
* `integral_kacSum_sub_mul_kacSum_sub`: `cov(𝐍(f), 𝐍(g)) = r P(fg)`; with `f = g`,
  `var 𝐍(f) = r Pf²`.
* `integral_kacProc_mul`: `E 𝐙(f) 𝐙(g) = P(fg)` for `𝐙(f) = r^{-1/2}(𝐍(f) − rPf)`, `r > 0`.
* Non-vacuity: `integral_kacSum_indicator_and_sq` (for `f = 1_C`, mean and variance `r P(C)`).
* Supporting: `integral_sum_range_comp_canonLaw` and
  `integral_sum_range_mul_sum_range_canonLaw` (a fixed number `k` of observations:
  `E ∑_{i<k} f(Xᵢ) = k Pf` and `E (∑ f(Xᵢ))(∑ g(Xⱼ)) = k P(fg) + (k² − k) Pf Pg`),
  `integral_poisson_sq` (`E N² = r + r²`), and the integrability lemmas `integrable_kacSum`,
  `integrable_kacSum_mul`.

## Deviations from the book

* The book's "variance function" `var 𝐍ₙ(f) = nPf²` is the case `f = g` of the covariance
  identity; the functions are assumed measurable and in `L₂(P)` (the book leaves this implicit).

## Not formalized

* The Poisson-process property stated on pp. 489–490: `𝐍ₙ(C)` is Poisson with mean `nP(C)`,
  and `𝐍ₙ(C₁), …, 𝐍ₙ(C_k)` are independent for pairwise disjoint `C_j`. Only the first two
  moments of `𝐍ₙ(C)` are derived here (`integral_kacSum_indicator_and_sq`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### A fixed number of observations -/

section FixedSize

/-- `E f(Xᵢ) = Pf` on `(𝒳^∞, P^∞)`. -/
theorem integral_comp_canonLaw {f : 𝒳 → ℝ} (hf : AEStronglyMeasurable f P) (i : ℕ) :
    ∫ x, f (x i) ∂canonLaw P = ∫ z, f z ∂P := by
  have h := integral_map (μ := canonLaw P) (measurable_canonSample i).aemeasurable (f := f)
    (by rw [map_canonSample]; exact hf)
  rw [map_canonSample] at h
  exact h.symm

/-- `f(Xᵢ)` is integrable on `(𝒳^∞, P^∞)` for `f ∈ L₁(P)`. -/
theorem integrable_comp_canonLaw {f : 𝒳 → ℝ} (hf : Integrable f P) (i : ℕ) :
    Integrable (fun x : ℕ → 𝒳 => f (x i)) (canonLaw P) :=
  (by rw [map_canonSample]; exact hf :
    Integrable f ((canonLaw P).map (canonSample i))).comp_measurable (measurable_canonSample i)

/-- `E ∑_{i<k} f(Xᵢ) = k Pf`. -/
theorem integral_sum_range_comp_canonLaw {f : 𝒳 → ℝ} (hf : Integrable f P) (k : ℕ) :
    ∫ x, ∑ i ∈ range k, f (x i) ∂canonLaw P = k * ∫ z, f z ∂P := by
  rw [integral_finsetSum _ fun i _ => integrable_comp_canonLaw hf i]
  simp_rw [integral_comp_canonLaw hf.aestronglyMeasurable]
  rw [sum_const, card_range, nsmul_eq_mul]

/-- `f(Xᵢ) g(Xⱼ)` is integrable for `f, g ∈ L₂(P)` (Hölder for `i = j`, independence
otherwise). -/
theorem integrable_comp_mul_comp_canonLaw {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) (i j : ℕ) :
    Integrable (fun x : ℕ → 𝒳 => f (x i) * g (x j)) (canonLaw P) := by
  by_cases h : i = j
  · subst h
    exact integrable_comp_canonLaw (f := fun z => f z * g z) (hf2.integrable_mul hg2) i
  · have hind : IndepFun (fun x : ℕ → 𝒳 => f (x i)) (fun x => g (x j)) (canonLaw P) :=
      ((iIndepFun_canonSample P).indepFun h).comp hf hg
    exact hind.integrable_mul (integrable_comp_canonLaw (hf2.integrable one_le_two) i)
      (integrable_comp_canonLaw (hg2.integrable one_le_two) j)

/-- `E f(Xᵢ) g(Xⱼ)` is `P(fg)` for `i = j` and `Pf Pg` otherwise. -/
theorem integral_comp_mul_comp_canonLaw {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (i j : ℕ) :
    ∫ x, f (x i) * g (x j) ∂canonLaw P =
      if i = j then ∫ z, f z * g z ∂P else (∫ z, f z ∂P) * ∫ z, g z ∂P := by
  split_ifs with h
  · subst h
    exact integral_comp_canonLaw (f := fun z => f z * g z) (hf.mul hg).aestronglyMeasurable i
  · have hind : IndepFun (fun x : ℕ → 𝒳 => f (x i)) (fun x => g (x j)) (canonLaw P) :=
      ((iIndepFun_canonSample P).indepFun h).comp hf hg
    rw [hind.integral_fun_mul_eq_mul_integral
      (hf.comp (measurable_canonSample i)).aestronglyMeasurable
      (hg.comp (measurable_canonSample j)).aestronglyMeasurable,
      integral_comp_canonLaw hf.aestronglyMeasurable,
      integral_comp_canonLaw hg.aestronglyMeasurable]

/-- `E (∑_{i<k} f(Xᵢ)) (∑_{j<k} g(Xⱼ)) = k P(fg) + (k² − k) Pf Pg`. -/
theorem integral_sum_range_mul_sum_range_canonLaw {f g : 𝒳 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) (k : ℕ) :
    ∫ x, (∑ i ∈ range k, f (x i)) * ∑ j ∈ range k, g (x j) ∂canonLaw P =
      k * ∫ z, f z * g z ∂P + ((k : ℝ) ^ 2 - k) * ((∫ z, f z ∂P) * ∫ z, g z ∂P) := by
  set a := ∫ z, f z * g z ∂P
  set b := (∫ z, f z ∂P) * ∫ z, g z ∂P
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_comp_mul_comp_canonLaw hf hg hf2 hg2 i j]
  rw [Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
    integrable_comp_mul_comp_canonLaw hf hg hf2 hg2 i j]
  simp_rw [integral_comp_mul_comp_canonLaw hf hg]
  have e : ∀ i j : ℕ, (if i = j then a else b) = b + if i = j then a - b else 0 := fun i j => by
    split_ifs <;> ring
  have hin : ∀ i ∈ range k, ∑ j ∈ range k, (if i = j then a else b) = k * b + (a - b) := by
    intro i hi
    rw [Finset.sum_congr rfl fun j _ => e i j, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, Finset.sum_ite_eq]
    simp only [hi, ↓reduceIte]
  rw [Finset.sum_congr rfl hin, sum_const, card_range, nsmul_eq_mul]
  ring

end FixedSize

/-! ### A Poisson number of observations -/

section Poisson

/-- `∫ k² dPo(r) = r + r²`. -/
theorem integral_poisson_sq (r : ℝ≥0) : ∫ k, (k : ℝ) ^ 2 ∂poissonMeasure r = r + r ^ 2 := by
  have h := variance_eq_sub (memLp_poisson_id r)
  rw [variance_poisson_id, integral_poisson_id] at h
  have e : ∫ k, (k : ℝ) ^ 2 ∂poissonMeasure r =
      (poissonMeasure r)[(fun k : ℕ => (k : ℝ)) ^ 2] := rfl
  rw [e]
  linarith

/-- `k ↦ k²` is integrable under `Po(r)`. -/
theorem integrable_poisson_sq (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ) ^ 2) (poissonMeasure r) :=
  (memLp_poisson_id r).integrable_sq

/-- `k ↦ k` is integrable under `Po(r)`. -/
theorem integrable_poisson_id (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) :=
  (memLp_poisson_id r).integrable one_le_two

/-- The Kac counts `𝐍(f) = ∑_{i < N} f(Xᵢ)`, `N ~ Po(r)` independent of the data, are
integrable for `f ∈ L₁(P)`. -/
theorem integrable_kacSum {f : 𝒳 → ℝ} (hfm : Measurable f) (hf : Integrable f P) (r : ℝ≥0) :
    Integrable (kacSum f) ((canonLaw P).prod (poissonMeasure r)) := by
  rw [integrable_prod_iff' (measurable_kacSum hfm).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun k => ?_, ?_⟩
  · show Integrable (fun x : ℕ → 𝒳 => ∑ i ∈ range k, f (x i)) _
    exact integrable_finsetSum _ fun i _ => integrable_comp_canonLaw hf i
  · refine Integrable.mono' ((integrable_poisson_id r).mul_const (∫ z, |f z| ∂P))
      (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun k => ?_)
    have hi : Integrable (fun x : ℕ → 𝒳 => ∑ i ∈ range k, |f (x i)|) (canonLaw P) :=
      integrable_finsetSum _ fun i _ => integrable_comp_canonLaw hf.abs i
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ x, ‖kacSum f (x, k)‖ ∂canonLaw P ≤ ∫ x, ∑ i ∈ range k, |f (x i)| ∂canonLaw P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi
            (Filter.Eventually.of_forall fun x => by
              simpa [kacSum, Real.norm_eq_abs] using
                Finset.abs_sum_le_sum_abs (fun i => f (x i)) (range k))
      _ = k * ∫ z, |f z| ∂P := integral_sum_range_comp_canonLaw hf.abs k

/-- **The mean of the Kac point process** (§3.6.2, p. 490): `E 𝐍(f) = r Pf` for
`𝐍(f) = ∑_{i < N} f(Xᵢ)`, `N ~ Po(r)` independent of the i.i.d. `Xᵢ ~ P` (the book: `r = n`,
`E 𝐍ₙ(f) = nPf`). -/
theorem integral_kacSum {f : 𝒳 → ℝ} (hfm : Measurable f) (hf : Integrable f P) (r : ℝ≥0) :
    ∫ p, kacSum f p ∂(canonLaw P).prod (poissonMeasure r) = r * ∫ z, f z ∂P := by
  rw [integral_prod_symm _ (integrable_kacSum hfm hf r)]
  simp_rw [kacSum, integral_sum_range_comp_canonLaw hf]
  rw [integral_mul_const, integral_poisson_id]

/-- `𝐍(f) 𝐍(g)` is integrable for measurable `f, g ∈ L₂(P)`. -/
theorem integrable_kacSum_mul {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) (r : ℝ≥0) :
    Integrable (fun p => kacSum f p * kacSum g p) ((canonLaw P).prod (poissonMeasure r)) := by
  refine (integrable_prod_iff'
    ((measurable_kacSum hf).mul (measurable_kacSum hg)).aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall fun k => ?_, ?_⟩
  · show Integrable (fun x : ℕ → 𝒳 => (∑ i ∈ range k, f (x i)) * ∑ j ∈ range k, g (x j)) _
    simp_rw [Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_comp_mul_comp_canonLaw hf hg hf2 hg2 i j
  · set A := ∫ z, |f z| * |g z| ∂P
    set B := (∫ z, |f z| ∂P) * ∫ z, |g z| ∂P
    have hbd : Integrable (fun k : ℕ => (k : ℝ) * A + ((k : ℝ) ^ 2 - k) * B)
        (poissonMeasure r) :=
      ((integrable_poisson_id r).mul_const A).add
        (((integrable_poisson_sq r).sub (integrable_poisson_id r)).mul_const B)
    refine Integrable.mono' hbd (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => ?_)
    have hfa : Measurable fun z => |f z| := continuous_abs.measurable.comp hf
    have hga : Measurable fun z => |g z| := continuous_abs.measurable.comp hg
    have hi : Integrable (fun x : ℕ → 𝒳 => (∑ i ∈ range k, |f (x i)|) *
        ∑ j ∈ range k, |g (x j)|) (canonLaw P) := by
      simp_rw [Finset.sum_mul_sum]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_comp_mul_comp_canonLaw hfa hga hf2.abs hg2.abs i j
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ x, ‖kacSum f (x, k) * kacSum g (x, k)‖ ∂canonLaw P
        ≤ ∫ x, (∑ i ∈ range k, |f (x i)|) * ∑ j ∈ range k, |g (x j)| ∂canonLaw P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi
            (Filter.Eventually.of_forall fun x => by
              simp only [kacSum, norm_mul, Real.norm_eq_abs]
              exact mul_le_mul (Finset.abs_sum_le_sum_abs _ _)
                (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
                (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      _ = k * A + ((k : ℝ) ^ 2 - k) * B :=
          integral_sum_range_mul_sum_range_canonLaw hfa hga hf2.abs hg2.abs k

/-- **The second moments of the Kac point process** (§3.6.2, p. 490):
`E 𝐍(f) 𝐍(g) = r P(fg) + r² Pf Pg` for `f, g ∈ L₂(P)`. -/
theorem integral_kacSum_mul {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) (r : ℝ≥0) :
    ∫ p, kacSum f p * kacSum g p ∂(canonLaw P).prod (poissonMeasure r) =
      r * ∫ z, f z * g z ∂P + (r : ℝ) ^ 2 * ((∫ z, f z ∂P) * ∫ z, g z ∂P) := by
  rw [integral_prod_symm _ (integrable_kacSum_mul hf hg hf2 hg2 r)]
  simp_rw [kacSum, integral_sum_range_mul_sum_range_canonLaw hf hg hf2 hg2]
  have h1 : Integrable (fun k : ℕ => (k : ℝ) * ∫ z, f z * g z ∂P) (poissonMeasure r) :=
    (integrable_poisson_id r).mul_const _
  have h2 : Integrable (fun k : ℕ => ((k : ℝ) ^ 2 - k) * ((∫ z, f z ∂P) * ∫ z, g z ∂P))
      (poissonMeasure r) :=
    ((integrable_poisson_sq r).sub (integrable_poisson_id r)).mul_const _
  rw [integral_add h1 h2, integral_mul_const, integral_mul_const,
    integral_sub (integrable_poisson_sq r) (integrable_poisson_id r), integral_poisson_sq,
    integral_poisson_id]
  ring

/-- **Covariance of the Kac point process** (§3.6.2, p. 490): `cov(𝐍(f), 𝐍(g)) = r P(fg)`;
for `f = g`, `var 𝐍(f) = r Pf²` (the book: `r = n`). -/
theorem integral_kacSum_sub_mul_kacSum_sub {f g : 𝒳 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) (r : ℝ≥0) :
    ∫ p, (kacSum f p - r * ∫ z, f z ∂P) * (kacSum g p - r * ∫ z, g z ∂P)
        ∂(canonLaw P).prod (poissonMeasure r) = r * ∫ z, f z * g z ∂P := by
  set μ := (canonLaw P).prod (poissonMeasure r)
  set a := (r : ℝ) * ∫ z, f z ∂P
  set b := (r : ℝ) * ∫ z, g z ∂P
  have hfi := integrable_kacSum hf (hf2.integrable one_le_two) r
  have hgi := integrable_kacSum hg (hg2.integrable one_le_two) r
  have hfg := integrable_kacSum_mul hf hg hf2 hg2 r
  have e : (fun p => (kacSum f p - a) * (kacSum g p - b)) =
      fun p => (kacSum f p * kacSum g p - b * kacSum f p) - (a * kacSum g p - a * b) := by
    funext p
    ring
  have h1 : Integrable (fun p => kacSum f p * kacSum g p - b * kacSum f p) μ :=
    hfg.sub (hfi.const_mul b)
  have h2 : Integrable (fun p => a * kacSum g p - a * b) μ :=
    (hgi.const_mul a).sub (integrable_const _)
  have h3 : Integrable (fun p => b * kacSum f p) μ := hfi.const_mul b
  have h4 : Integrable (fun p => a * kacSum g p) μ := hgi.const_mul a
  rw [e, integral_sub h1 h2, integral_sub hfg h3, integral_sub h4 (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, integral_kacSum_mul hf hg hf2 hg2,
    integral_kacSum hf (hf2.integrable one_le_two), integral_kacSum hg (hg2.integrable one_le_two)]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, a, b]
  ring

/-- **The Kac process has the covariance of a `P`-Brownian motion at every `n`** (§3.6.2,
p. 490): for `𝐙ₙ(f) = n^{-1/2}(𝐍ₙ(f) − nPf)` with `𝐍ₙ(f) = ∑_{i < Nₙ} f(Xᵢ)`, `Nₙ ~ Po(n)`
independent of the data, `E 𝐙ₙ(f) = 0` (`integral_kacSum`) and `E 𝐙ₙ(f) 𝐙ₙ(g) = P(fg)`, for
`f, g ∈ L₂(P)` and any rate `n > 0` (not only integers). -/
theorem integral_kacProc_mul {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) {r : ℝ≥0} (hr : 0 < r) :
    ∫ p, ((√(r : ℝ))⁻¹ * (kacSum f p - r * ∫ z, f z ∂P)) *
        ((√(r : ℝ))⁻¹ * (kacSum g p - r * ∫ z, g z ∂P))
        ∂(canonLaw P).prod (poissonMeasure r) = ∫ z, f z * g z ∂P := by
  have hr' : (0 : ℝ) < r := hr
  have e : (fun p => ((√(r : ℝ))⁻¹ * (kacSum f p - r * ∫ z, f z ∂P)) *
      ((√(r : ℝ))⁻¹ * (kacSum g p - r * ∫ z, g z ∂P))) = fun p => (r : ℝ)⁻¹ *
      ((kacSum f p - r * ∫ z, f z ∂P) * (kacSum g p - r * ∫ z, g z ∂P)) := by
    funext p
    rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hr'.le]
  rw [e, integral_const_mul, integral_kacSum_sub_mul_kacSum_sub hf hg hf2 hg2,
    ← mul_assoc, inv_mul_cancel₀ hr'.ne', one_mul]

/-- **Non-vacuity**: for a measurable set `C`, the Kac count `𝐍(C) = #{i < N : Xᵢ ∈ C}` has mean
and variance `r P(C)`, the moments of `Po(r P(C))` (§3.6.2, p. 489). -/
theorem integral_kacSum_indicator_and_sq {C : Set 𝒳} (hC : MeasurableSet C) (r : ℝ≥0) :
    ∫ p, kacSum (C.indicator 1) p ∂(canonLaw P).prod (poissonMeasure r) = r * P.real C ∧
      ∫ p, (kacSum (C.indicator 1) p - r * P.real C) ^ 2
        ∂(canonLaw P).prod (poissonMeasure r) = r * P.real C := by
  have hm : Measurable (C.indicator (1 : 𝒳 → ℝ)) := measurable_one.indicator hC
  have h2 : MemLp (C.indicator (1 : 𝒳 → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator hC.nullMeasurableSet
  have hint : ∫ z, C.indicator (1 : 𝒳 → ℝ) z ∂P = P.real C := by
    rw [integral_indicator_one hC]
  have hsq : ∫ z, C.indicator (1 : 𝒳 → ℝ) z * C.indicator 1 z ∂P = P.real C := by
    rw [← hint]
    congr 1
    funext z
    by_cases hz : z ∈ C <;> simp [hz]
  refine ⟨by rw [integral_kacSum hm (h2.integrable one_le_two), hint], ?_⟩
  have := integral_kacSum_sub_mul_kacSum_sub hm hm h2 h2 r
  rw [hint, hsq] at this
  simpa [sq] using this

end Poisson

end EmpiricalProcess
