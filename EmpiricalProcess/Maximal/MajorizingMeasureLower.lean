/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.PartitionScheme
import EmpiricalProcess.Probability.GaussianComparison
import EmpiricalProcess.Probability.GaussianConcentrationSharp

/-!
# The majorizing measure theorem: lower bound

Talagrand's majorizing measure theorem in its lower half, `γ₂(T, d) ≤ L E sup_{t ∈ T} X_t` for
a centred Gaussian process with its standard-deviation metric (M. Talagrand (1987),
Regularity of Gaussian processes, *Acta Math.* 159, 99–149; in the generic chaining form,
M. Talagrand (2014), *Upper and Lower Bounds for Stochastic Processes*, Chapter 2). This
is the lower inequality of van der Vaart and Wellner (2023), *Weak Convergence and Empirical
Processes*, 2nd ed., **Proposition 2.2.18** (p. 161), which the book cites to Talagrand (2014),
Chapter 2, without proof.

A finite index set is represented by a finite set `S ⊆ ℝ^d` with the Euclidean distance, and
the process by `X_v = ⟨v, g⟩` with `g` standard Gaussian on `ℝ^d` (`gaussPi (Fin d)`); its
standard-deviation metric is the Euclidean distance of the representing vectors. The reduction
of a general Gaussian process to this form, and the extension to arbitrary index sets, are in
`EmpiricalProcess.Maximal.MajorizingMeasureGeneral`.

## Proof

* Growth (`le_gaussSupMean_biUnion`; Talagrand (2014), Chapter 2): for
  `a`-separated points `s₁, …, s_p` and sets `Hᵢ ∋ sᵢ` of Euclidean radius `σ`,
  `E max_{⋃Hᵢ} X ≥ E maxᵢ X_{sᵢ} + minᵢ E max_{Hᵢ} X − E maxᵢ |Zᵢ|`, where
  `Zᵢ = max_{Hᵢ} (X − X_{sᵢ}) − E max_{Hᵢ} (X − X_{sᵢ})`. Sudakov's minoration (the
  library's `GaussianComparison.sudakov_minoration`) bounds the first term below by
  `((1 − e⁻¹)/√2) a √(log((p − 1)/(e √(2π))))`; Gaussian concentration for Lipschitz
  functions with the sharp constant (`GaussianConcentrationSharp`) makes each `Zᵢ`
  sub-Gaussian with variance proxy `σ²`, and the finite maximal inequality
  `integral_sup'_abs_le` gives `E maxᵢ |Zᵢ| ≤ σ √(2 log(2p))`.
* With `p = 2^{2ⁿ}`, `n ≥ 3`, and `σ = a/32` the gain is at least `2^{n/2} a / 8`
  (`gain_numeric`), which is the growth condition of
  `EmpiricalProcess.Maximal.PartitionScheme` with `r = 64`, `c = 1/8`, `n₀ = 3`.
* Every distance is at most `32 E max_S X` (`sqrt_sum_sq_sub_le_gaussSupMean`, Sudakov with
  two points). The partitioning scheme then gives the bound with the constant
  `8576 (1 + √2) ≤ 21000`.

## Main results

* `gaussSupMean`: `E max_{v ∈ A} ⟨v, g⟩` for a finite `A ⊆ ℝ^d`; monotone and nonnegative.
* `integral_sup'_abs_le`: `E maxᵢ |Zᵢ| ≤ √(2 v log(2N))` for `N` sub-Gaussian variables with
  variance proxy `v`.
* `le_gaussSupMean_biUnion`: the growth inequality above.
* `gammaFunctional_le_gaussSupMean`: **the lower bound**,
  `γ₂(S) ≤ 21000 E max_{v ∈ S} ⟨v, g⟩` for every finite `S ⊆ ℝ^d`.
* `gammaFunctional_le_of_isometry`: `γ_p` does not increase under isometric maps.
* `gammaFunctional_le_integral_iSup_abs_sub`: **Proposition 2.2.18, lower inequality**, in
  the form `γ₂(T, ρ_X) ≤ 21000 E sup_{s,t} |X_s − X_t|` for a finite pseudo-metric space `T`
  whose distance is the standard-deviation metric of a process given in the canonical
  representation `X_t = ⟨a_t, g⟩` (not for a general Gaussian process; see the deviations).

## Deviations from the book

* Finite index sets only (the book: separable processes); the process is given in its
  canonical representation `X_t = ⟨a_t, g⟩`. Gaussian processes given through Mathlib's
  `IsGaussianProcess`, on arbitrary index sets and without centring, are covered by
  `EmpiricalProcess.Maximal.MajorizingMeasureGeneral`, which reduces to this file.
* The book's universal constant `c` is explicit: `1/c = 21000`. The upper inequality of
  Proposition 2.2.18 is the generic chaining bound of Theorem 2.2.14
  (`genericChaining_psiExp_gammaFunctional`).

## Related files

* Index sets that are not finite: `EmpiricalProcess.Maximal.MajorizingMeasureGeneral`
  (`γ_p` is the supremum of `γ_p` over finite subsets).
* The equivalence of `γ_p` with the infimum of the majorizing measure integrals (§2.2.6,
  p. 165, stated there without proof), both directions:
  `EmpiricalProcess.Maximal.MajorizingMeasureGamma`.
-/

namespace EmpiricalProcess
namespace MajorizingMeasureLower

open MeasureTheory ProbabilityTheory Finset Real
open GaussianComparison GaussianConcentration GaussianConcentrationSharp GaussianApprox
open scoped ENNReal NNReal Matrix

variable {d : ℕ}

/-! ### The functional `E max_{v ∈ A} ⟨v, g⟩` -/

/-- `E max_{v ∈ A} ⟨v, g⟩` for a standard Gaussian vector `g` on `ℝ^d` and a finite set
`A ⊆ ℝ^d`; `0` for empty `A`. It agrees definitionally with `finSupMean (stdGaussianPi d)
gaussProc A` of `EmpiricalProcess.Literature.BednorzLatala` (`finSupMean_gaussProc_eq`); it is
restated here so that this file does not depend on the `Literature` layer. -/
noncomputable def gaussSupMean (A : Finset (Fin d → ℝ)) : ℝ :=
  if h : A.Nonempty then ∫ x, A.sup' h (fun v => ∑ l, v l * x l) ∂gaussPi (Fin d) else 0

lemma gaussSupMean_of_nonempty {A : Finset (Fin d → ℝ)} (h : A.Nonempty) :
    gaussSupMean A = ∫ x, A.sup' h (fun v => ∑ l, v l * x l) ∂gaussPi (Fin d) := by
  simp [gaussSupMean, h]

lemma integrable_sum_mul_coord (v : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => ∑ l, v l * x l) (gaussPi (Fin d)) :=
  integrable_finsetSum _ fun l _ => (integrable_coord l).const_mul (v l)

lemma integral_sum_mul_coord (v : Fin d → ℝ) : ∫ x, ∑ l, v l * x l ∂gaussPi (Fin d) = 0 := by
  rw [integral_finsetSum _ fun l _ => (integrable_coord l).const_mul (v l)]
  refine sum_eq_zero fun l _ => ?_
  rw [integral_const_mul]
  have := integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := l)
    (f := fun a : ℝ => a) aestronglyMeasurable_id
  rw [this, integral_id_gaussianReal, mul_zero]

lemma continuous_sum_mul_coord (v : Fin d → ℝ) : Continuous fun x : Fin d → ℝ => ∑ l, v l * x l :=
  continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)

lemma continuous_sup'_lin (A : Finset (Fin d → ℝ)) (h : A.Nonempty) :
    Continuous fun x : Fin d → ℝ => A.sup' h (fun v => ∑ l, v l * x l) :=
  Continuous.finset_sup'_apply h fun v _ => continuous_sum_mul_coord v

lemma abs_finset_sup'_le_sum_abs {ι : Type*} (A : Finset ι) (h : A.Nonempty) (f : ι → ℝ) :
    |A.sup' h f| ≤ ∑ v ∈ A, |f v| := by
  obtain ⟨v₀, hv₀⟩ := h
  rw [abs_le]
  constructor
  · have h1 : f v₀ ≤ A.sup' ⟨v₀, hv₀⟩ f := le_sup' f hv₀
    have h2 : |f v₀| ≤ ∑ v ∈ A, |f v| :=
      single_le_sum (f := fun v => |f v|) (fun v _ => abs_nonneg _) hv₀
    linarith [neg_abs_le (f v₀)]
  · refine sup'_le _ _ fun v hv => (le_abs_self _).trans ?_
    exact single_le_sum (f := fun v => |f v|) (fun v _ => abs_nonneg _) hv

lemma integrable_sup'_lin (A : Finset (Fin d → ℝ)) (h : A.Nonempty) :
    Integrable (fun x => A.sup' h (fun v => ∑ l, v l * x l)) (gaussPi (Fin d)) := by
  refine Integrable.mono' (g := fun x => ∑ v ∈ A, |∑ l, v l * x l|)
    (integrable_finsetSum _ fun v _ => (integrable_sum_mul_coord v).abs)
    (continuous_sup'_lin A h).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_finset_sup'_le_sum_abs A h _

lemma gaussSupMean_mono {A B : Finset (Fin d → ℝ)} (hA : A.Nonempty) (hAB : A ⊆ B) :
    gaussSupMean A ≤ gaussSupMean B := by
  have hB : B.Nonempty := hA.mono hAB
  rw [gaussSupMean_of_nonempty hA, gaussSupMean_of_nonempty hB]
  refine integral_mono (integrable_sup'_lin A hA) (integrable_sup'_lin B hB) fun x => ?_
  exact Finset.sup'_mono (fun v : Fin d → ℝ => ∑ l, v l * x l) hAB hA

lemma gaussSupMean_nonneg {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) : 0 ≤ gaussSupMean A := by
  obtain ⟨v, hv⟩ := hA
  have := gaussSupMean_mono ⟨v, mem_singleton_self v⟩ (singleton_subset_iff.2 hv)
  refine le_trans (le_of_eq ?_) this
  rw [gaussSupMean_of_nonempty ⟨v, mem_singleton_self v⟩]
  simp only [sup'_singleton]
  exact (integral_sum_mul_coord v).symm

/-! ### Concentration of `max_{u ∈ H} ⟨u, g⟩ − ⟨s, g⟩` -/

/-- Cauchy–Schwarz in coordinates: `|∑ aₗ bₗ| ≤ √(∑ aₗ²) √(∑ bₗ²)`; the absolute-value form
of Mathlib's `Real.sum_mul_le_sqrt_mul_sqrt`. -/
lemma abs_sum_mul_le_sqrt_mul_sqrt (a b : Fin d → ℝ) :
    |∑ l, a l * b l| ≤ √(∑ l, a l ^ 2) * √(∑ l, b l ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun l _ => sq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- `x ↦ max_{u ∈ H} ⟨u, x⟩ − ⟨s, x⟩`. -/
noncomputable def supDev (H : Finset (Fin d → ℝ)) (h : H.Nonempty) (s : Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  H.sup' h (fun u => ∑ l, u l * x l) - ∑ l, s l * x l

lemma supDev_sub_le {H : Finset (Fin d → ℝ)} (h : H.Nonempty) {s : Fin d → ℝ} {σ : ℝ}
    (hrad : ∀ u ∈ H, ∑ l, (u l - s l) ^ 2 ≤ σ ^ 2) (hσ : 0 ≤ σ) (x y : Fin d → ℝ) :
    supDev H h s x - supDev H h s y ≤ σ * √(∑ l, (x l - y l) ^ 2) := by
  obtain ⟨u, hu, hmax⟩ := exists_mem_eq_sup' h (fun u => ∑ l, u l * x l)
  have h1 : ∑ l, u l * y l ≤ H.sup' h (fun u => ∑ l, u l * y l) :=
    le_sup' (s := H) (b := u) (fun u : Fin d → ℝ => ∑ l, u l * y l) hu
  have h2 : ∑ l, u l * x l - ∑ l, s l * x l - (∑ l, u l * y l - ∑ l, s l * y l) =
      ∑ l, (u l - s l) * (x l - y l) := by
    simp only [← sum_sub_distrib]; refine sum_congr rfl fun l _ => ?_; ring
  have h3 := abs_sum_mul_le_sqrt_mul_sqrt (fun l => u l - s l) (fun l => x l - y l)
  have h4 : √(∑ l, (u l - s l) ^ 2) ≤ σ := by
    rw [show σ = √(σ ^ 2) from (Real.sqrt_sq hσ).symm]
    exact Real.sqrt_le_sqrt (hrad u hu)
  have h5 : √(∑ l, (u l - s l) ^ 2) * √(∑ l, (x l - y l) ^ 2) ≤
      σ * √(∑ l, (x l - y l) ^ 2) := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
  simp only [supDev, hmax]
  linarith only [h1, h2, h3, h5, le_abs_self (∑ l, (u l - s l) * (x l - y l))]

lemma lipschitzWith_supDev {H : Finset (Fin d → ℝ)} (h : H.Nonempty) {s : Fin d → ℝ} {σ : ℝ}
    (hrad : ∀ u ∈ H, ∑ l, (u l - s l) ^ 2 ≤ σ ^ 2) (hσ : 0 ≤ σ) :
    LipschitzWith σ.toNNReal
      (fun z : EuclideanSpace ℝ (Fin d) => supDev H h s (WithLp.ofLp z)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ hσ, EuclideanSpace.dist_eq, abs_le]
  have hzw := supDev_sub_le h hrad hσ (WithLp.ofLp z) (WithLp.ofLp w)
  have hwz := supDev_sub_le h hrad hσ (WithLp.ofLp w) (WithLp.ofLp z)
  have hsym : ∑ l, (WithLp.ofLp w l - WithLp.ofLp z l) ^ 2 =
      ∑ l, (WithLp.ofLp z l - WithLp.ofLp w l) ^ 2 :=
    sum_congr rfl fun l _ => by ring
  have hd : ∀ l, dist (z l) (w l) ^ 2 = (WithLp.ofLp z l - WithLp.ofLp w l) ^ 2 := fun l => by
    rw [Real.dist_eq, sq_abs]
  simp_rw [hd]
  rw [hsym] at hwz
  constructor <;> linarith

lemma hasSubgaussianMGF_supDev {H : Finset (Fin d → ℝ)} (h : H.Nonempty) {s : Fin d → ℝ}
    {σ : ℝ} (hrad : ∀ u ∈ H, ∑ l, (u l - s l) ^ 2 ≤ σ ^ 2) (hσ : 0 ≤ σ) :
    HasSubgaussianMGF (fun x => supDev H h s x - ∫ y, supDev H h s y ∂gaussPi (Fin d))
      ⟨σ ^ 2, sq_nonneg σ⟩ (gaussPi (Fin d)) := by
  have hcont : Continuous (supDev H h s) :=
    (continuous_sup'_lin H h).sub (continuous_sum_mul_coord s)
  refine hasSubgaussianMGF_of_lintegral_exp_le
    (hcont.measurable.sub measurable_const).aemeasurable _ fun t => ?_
  rw [lintegral_gaussPi_eq, integral_gaussPi_eq]
  have := lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp
    (lipschitzWith_supDev h hrad hσ) t
  rw [Real.coe_toNNReal _ hσ] at this
  convert this using 3
  show (σ ^ 2 : ℝ) * t ^ 2 / 2 = t ^ 2 * σ ^ 2 / 2
  ring

/-! ### Expected maximum of sub-Gaussian variables -/

/-- **Finite maximal inequality for sub-Gaussian variables.** If `Z₁, …, Z_N` (`N ≥ 1`) are
measurable with sub-Gaussian moment generating functions of variance proxy `v > 0`, then
`E maxᵢ |Zᵢ| ≤ √(2 v log(2N))`. -/
theorem integral_sup'_abs_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Finset ι) (hA : A.Nonempty) {Z : ι → Ω → ℝ}
    (hZm : ∀ i ∈ A, Measurable (Z i)) {v : ℝ≥0} (hv : 0 < v)
    (hZ : ∀ i ∈ A, HasSubgaussianMGF (Z i) v μ) :
    ∫ ω, A.sup' hA (fun i => |Z i ω|) ∂μ ≤ √(2 * v * Real.log (2 * A.card)) := by
  set L := Real.log (2 * A.card) with hL
  have hcard : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hv' : (0 : ℝ) < v := hv
  set lam := √(2 * L / v) with hlam
  have hlampos : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hlam2 : lam ^ 2 = 2 * L / v := Real.sq_sqrt (by positivity)
  set c := L + lam ^ 2 * v / 2 with hc
  set M : Ω → ℝ := fun ω => A.sup' hA (fun i => |Z i ω|) with hM
  have hMm : Measurable M := by
    have h := Finset.measurable_sup' hA fun i hi => continuous_abs.measurable.comp (hZm i hi)
    convert h using 1
    ext ω
    simp [hM, Finset.sup'_apply]
  have hint : ∀ i ∈ A, Integrable (Z i) μ := fun i hi => (hZ i hi).integrable
  have hMi : Integrable M μ := by
    refine Integrable.mono' (g := fun ω => ∑ i ∈ A, |Z i ω|)
      (integrable_finsetSum _ fun i hi => (hint i hi).abs) hMm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (le_sup'_of_le (fun i => |Z i ω|) hA.choose_spec (abs_nonneg _))]
    exact sup'_le _ _ fun i hi =>
      single_le_sum (f := fun i => |Z i ω|) (fun i _ => abs_nonneg _) hi
  set G : Ω → ℝ := fun ω => ∑ i ∈ A, (Real.exp (lam * Z i ω) + Real.exp (-lam * Z i ω))
  have hGi : Integrable G μ := integrable_finsetSum _ fun i hi =>
    ((hZ i hi).integrable_exp_mul lam).add ((hZ i hi).integrable_exp_mul (-lam))
  -- pointwise bound
  have hpt : ∀ ω, lam * M ω ≤ c - 1 + Real.exp (-c) * G ω := by
    intro ω
    obtain ⟨i, hi, hmax⟩ := exists_mem_eq_sup' hA (fun i => |Z i ω|)
    have h1 : Real.exp (lam * M ω) ≤ G ω := by
      simp only [hM, hmax]
      have hle : Real.exp (lam * |Z i ω|) ≤ Real.exp (lam * Z i ω) + Real.exp (-lam * Z i ω) := by
        rcases abs_choice (Z i ω) with h | h <;> rw [h]
        · linarith [Real.exp_pos (-lam * Z i ω)]
        · rw [show lam * -Z i ω = -lam * Z i ω by ring]; linarith [Real.exp_pos (lam * Z i ω)]
      refine hle.trans ?_
      exact single_le_sum (f := fun i => Real.exp (lam * Z i ω) + Real.exp (-lam * Z i ω))
        (fun j _ => by positivity) hi
    have h2 : lam * M ω - c + 1 ≤ Real.exp (lam * M ω - c) := by
      linarith [Real.add_one_le_exp (lam * M ω - c)]
    rw [Real.exp_sub] at h2
    have h3 : Real.exp (lam * M ω) / Real.exp c ≤ Real.exp (-c) * G ω := by
      rw [Real.exp_neg, div_eq_inv_mul]; gcongr
    linarith
  -- integrate
  have hEG : ∫ ω, G ω ∂μ ≤ 2 * A.card * Real.exp (lam ^ 2 * v / 2) := by
    show ∫ ω, ∑ i ∈ A, (Real.exp (lam * Z i ω) + Real.exp (-lam * Z i ω)) ∂μ ≤ _
    rw [integral_finsetSum A
      (f := fun i ω => Real.exp (lam * Z i ω) + Real.exp (-lam * Z i ω)) fun i hi =>
      ((hZ i hi).integrable_exp_mul lam).add ((hZ i hi).integrable_exp_mul (-lam))]
    calc ∑ i ∈ A, ∫ ω, (Real.exp (lam * Z i ω) + Real.exp (-lam * Z i ω)) ∂μ
        ≤ ∑ i ∈ A, 2 * Real.exp (lam ^ 2 * v / 2) := by
          refine sum_le_sum fun i hi => ?_
          rw [integral_add ((hZ i hi).integrable_exp_mul lam)
            ((hZ i hi).integrable_exp_mul (-lam))]
          have e1 := (hZ i hi).mgf_le lam
          have e2 := (hZ i hi).mgf_le (-lam)
          simp only [mgf] at e1 e2
          rw [neg_sq] at e2
          rw [show (v : ℝ) * lam ^ 2 / 2 = lam ^ 2 * v / 2 by ring] at e1 e2
          linarith
      _ = 2 * A.card * Real.exp (lam ^ 2 * v / 2) := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hint2 : lam * ∫ ω, M ω ∂μ ≤ c := by
    rw [← integral_const_mul]
    calc ∫ ω, lam * M ω ∂μ ≤ ∫ ω, (c - 1 + Real.exp (-c) * G ω) ∂μ :=
          integral_mono (hMi.const_mul lam) ((integrable_const _).add (hGi.const_mul _)) hpt
      _ = c - 1 + Real.exp (-c) * ∫ ω, G ω ∂μ := by
          rw [integral_add (integrable_const _) (hGi.const_mul _), integral_const_mul]
          simp
      _ ≤ c - 1 + Real.exp (-c) * (2 * A.card * Real.exp (lam ^ 2 * v / 2)) := by gcongr
      _ = c := by
          have : Real.exp (-c) * (2 * A.card * Real.exp (lam ^ 2 * v / 2)) = 1 := by
            rw [hc, neg_add, Real.exp_add, Real.exp_neg L, hL,
              Real.exp_log (by positivity)]
            rw [Real.exp_neg]
            field_simp
          linarith
  have hfinal : c / lam = √(2 * v * L) := by
    have hsq : √(2 * v * L) ^ 2 = 2 * v * L := Real.sq_sqrt (by positivity)
    have hpos : 0 < √(2 * v * L) := Real.sqrt_pos.2 (by positivity)
    rw [div_eq_iff hlampos.ne']
    have hprod : √(2 * v * L) * lam = 2 * L := by
      rw [hlam, ← Real.sqrt_mul (by positivity)]
      rw [show 2 * (v : ℝ) * L * (2 * L / v) = (2 * L) ^ 2 by field_simp]
      exact Real.sqrt_sq (by positivity)
    rw [hc, hlam2, hprod]
    field_simp
    ring
  calc ∫ ω, M ω ∂μ ≤ c / lam := by rw [le_div_iff₀ hlampos]; linarith
    _ = √(2 * v * L) := hfinal

/-! ### The growth condition for the Gaussian functional -/

lemma mulVec_apply_eq_lin {p : ℕ} (s : Fin p → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin p) :
    ((Matrix.of fun i l => s i l) *ᵥ x) i = ∑ l, s i l * x l := by
  simp [Matrix.mulVec, dotProduct]

/-- **Growth of `E max ⟨v, g⟩`** (Talagrand (2014), Chapter 2: Sudakov's
minoration plus Gaussian concentration). Let `s₁, …, s_p ∈ ℝ^d` with `‖sᵢ − sⱼ‖ ≥ a` for
`i ≠ j`, where `p ≥ e √(2π) + 1`, and let `Hᵢ ∋ sᵢ` be finite sets within Euclidean distance
`σ > 0` of `sᵢ`. Then, for every `M ≤ minᵢ E max_{Hᵢ} ⟨v, g⟩`,
`E max_{⋃ Hᵢ} ⟨v, g⟩ ≥ ((1 − e⁻¹)/√2) a √(log((p − 1)/(e √(2π)))) − σ √(2 log(2p)) + M`. -/
theorem le_gaussSupMean_biUnion {p : ℕ} (hp : Real.exp 1 * √(2 * π) + 1 ≤ p)
    {a σ M : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (s : Fin p → Fin d → ℝ)
    (H : Fin p → Finset (Fin d → ℝ))
    (hsep : ∀ i j, i ≠ j → a ^ 2 ≤ ∑ l, (s i l - s j l) ^ 2) (hmem : ∀ i, s i ∈ H i)
    (hrad : ∀ i, ∀ u ∈ H i, ∑ l, (u l - s i l) ^ 2 ≤ σ ^ 2)
    (hM : ∀ i, M ≤ gaussSupMean (H i)) :
    (1 - Real.exp (-1)) / √2 * a * √(Real.log ((p - 1) / (Real.exp 1 * √(2 * π)))) -
        σ * √(2 * Real.log (2 * p)) + M ≤ gaussSupMean (univ.biUnion H) := by
  classical
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ p := by
      have : 0 ≤ Real.exp 1 * √(2 * π) := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hk : Real.exp 1 * √(2 * π) ≤ k := by push_cast at hp; linarith
  have hHne : ∀ i, (H i).Nonempty := fun i => ⟨s i, hmem i⟩
  have hUne : (univ.biUnion H).Nonempty := ⟨s 0, mem_biUnion.2 ⟨0, mem_univ _, hmem 0⟩⟩
  set μ := gaussPi (Fin d)
  set Y : Fin (k + 1) → (Fin d → ℝ) → ℝ := fun i => supDev (H i) (hHne i) (s i)
  have hYc : ∀ i, Continuous (Y i) := fun i =>
    (continuous_sup'_lin (H i) (hHne i)).sub (continuous_sum_mul_coord (s i))
  have hYint : ∀ i, ∫ x, Y i x ∂μ = gaussSupMean (H i) := by
    intro i
    simp only [Y, supDev]
    rw [integral_sub (integrable_sup'_lin _ _) (integrable_sum_mul_coord _),
      integral_sum_mul_coord, sub_zero,
      gaussSupMean_of_nonempty (hHne i)]
  set Z : Fin (k + 1) → (Fin d → ℝ) → ℝ := fun i x => Y i x - ∫ y, Y i y ∂μ
  have hZc : ∀ i, Continuous (Z i) := fun i => (hYc i).sub continuous_const
  have hZ : ∀ i ∈ (univ : Finset (Fin (k + 1))),
      HasSubgaussianMGF (Z i) ⟨σ ^ 2, sq_nonneg σ⟩ μ :=
    fun i _ => hasSubgaussianMGF_supDev (hHne i) (hrad i) hσ.le
  set Mx : (Fin d → ℝ) → ℝ := fun x => univ.sup' univ_nonempty (fun i => |Z i x|)
  have hMx : ∫ x, Mx x ∂μ ≤ σ * √(2 * Real.log (2 * (k + 1 : ℕ))) := by
    have hv : (0 : ℝ≥0) < ⟨σ ^ 2, sq_nonneg σ⟩ := (pow_pos hσ 2 : (0 : ℝ) < σ ^ 2)
    have h := integral_sup'_abs_le (μ := μ) univ univ_nonempty (fun i _ => (hZc i).measurable)
      (v := ⟨σ ^ 2, sq_nonneg σ⟩) hv hZ
    rw [card_univ, Fintype.card_fin] at h
    refine h.trans (le_of_eq ?_)
    show √(2 * σ ^ 2 * Real.log (2 * ((k + 1 : ℕ) : ℝ))) = _
    rw [show 2 * σ ^ 2 * Real.log (2 * ((k + 1 : ℕ) : ℝ)) =
        σ ^ 2 * (2 * Real.log (2 * ((k + 1 : ℕ) : ℝ))) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hMxc : Continuous Mx := Continuous.finset_sup'_apply univ_nonempty fun i _ =>
    (hZc i).abs
  have hMxi : Integrable Mx μ := by
    refine Integrable.mono' (g := fun x => ∑ i, |Z i x|)
      (integrable_finsetSum _ fun i _ => (hZ i (mem_univ i)).integrable.abs)
      hMxc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_finset_sup'_le_sum_abs _ _ _).trans (le_of_eq (sum_congr rfl fun i _ => abs_abs _))
  set A : Matrix (Fin (k + 1)) (Fin d) ℝ := Matrix.of fun i l => s i l
  have hsud := sudakov_minoration A ha (fun i j hij => by simpa [A] using hsep i j hij) hk
  -- pointwise inequality
  have hpt : ∀ x, vmax (A *ᵥ x) + M - Mx x ≤
      (univ.biUnion H).sup' hUne (fun v => ∑ l, v l * x l) := by
    intro x
    have : vmax (A *ᵥ x) ≤ (univ.biUnion H).sup' hUne (fun v => ∑ l, v l * x l) - M + Mx x := by
      refine sup'_le _ _ fun i _ => ?_
      rw [mulVec_apply_eq_lin s x i]
      have h1 : (H i).sup' (hHne i) (fun v => ∑ l, v l * x l) ≤
          (univ.biUnion H).sup' hUne (fun v => ∑ l, v l * x l) :=
        Finset.sup'_mono (s₂ := univ.biUnion H) (fun v : Fin d → ℝ => ∑ l, v l * x l)
          (fun _ hv => mem_biUnion.2 ⟨i, mem_univ _, hv⟩) (hHne i)
      have h2 : |Z i x| ≤ Mx x := le_sup' (fun i => |Z i x|) (mem_univ i)
      have h3 : Y i x = (H i).sup' (hHne i) (fun v => ∑ l, v l * x l) - ∑ l, s i l * x l := rfl
      have h4 : Z i x = Y i x - gaussSupMean (H i) := by simp only [Z, hYint]
      have h5 := hM i
      linarith [neg_abs_le (Z i x)]
    linarith
  rw [gaussSupMean_of_nonempty hUne]
  have hint1 : Integrable (fun x => vmax (A *ᵥ x) + M - Mx x) μ :=
    ((integrable_vmax_mulVec A).add (integrable_const M)).sub hMxi
  have hmono := integral_mono hint1 (integrable_sup'_lin _ hUne) hpt
  rw [integral_sub (f := fun x => vmax (A *ᵥ x) + M) (g := Mx)
      ((integrable_vmax_mulVec A).add (integrable_const M)) hMxi,
    integral_add (f := fun x => vmax (A *ᵥ x)) (g := fun _ => M) (integrable_vmax_mulVec A)
      (integrable_const M)] at hmono
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  have hkk : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  rw [hkk]
  linarith

/-- The numerical form of the growth for `p = 2^{2ⁿ}` points, `n ≥ 3`, and `σ = a/32`:
the gain is at least `2^{n/2} a / 8`. -/
lemma gain_numeric {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    1 / 8 * √2 ^ n * a ≤
      (1 - Real.exp (-1)) / √2 * a *
          √(Real.log ((((2 ^ 2 ^ n : ℕ) : ℝ) - 1) / (Real.exp 1 * √(2 * π)))) -
        a / 32 * √(2 * Real.log (2 * ((2 ^ 2 ^ n : ℕ) : ℝ))) := by
  set N : ℝ := 2 ^ n with hNdef
  have hN8 : 8 ≤ N := by
    have : (2 : ℝ) ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at this; linarith
  have hsqN : √N = √2 ^ n := by
    rw [hNdef, show (2 : ℝ) ^ n = (√2 ^ n) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
    exact Real.sqrt_sq (by positivity)
  have hpcast : ((2 ^ 2 ^ n : ℕ) : ℝ) = 2 ^ (2 ^ n : ℕ) := by push_cast; ring
  have hlogp : Real.log (((2 ^ 2 ^ n : ℕ) : ℝ)) = N * Real.log 2 := by
    rw [hpcast, Real.log_pow]; push_cast; ring
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hp2 : (2 : ℝ) ≤ ((2 ^ 2 ^ n : ℕ) : ℝ) := by
    rw [hpcast]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ n : ℕ) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
  set P : ℝ := ((2 ^ 2 ^ n : ℕ) : ℝ) with hP
  -- the Sudakov term
  have hc0 : 0 < Real.exp 1 * √(2 * π) := by positivity
  have hsq2pi : √(2 * π) ≤ Real.exp 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hlogc : Real.log (Real.exp 1 * √(2 * π)) ≤ 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    have : Real.log (√(2 * π)) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by positivity)]; exact hsq2pi
    linarith
  have hlog1 : N / 4 ≤ Real.log ((P - 1) / (Real.exp 1 * √(2 * π))) := by
    have hP1 : P / 2 ≤ P - 1 := by linarith
    have h1 : Real.log (P / 2) ≤ Real.log (P - 1) :=
      Real.log_le_log (by linarith) hP1
    rw [Real.log_div (by linarith) hc0.ne', Real.log_div (by linarith) (by norm_num),
      hlogp] at *
    nlinarith
  have hS1 : √N / 2 ≤ √(Real.log ((P - 1) / (Real.exp 1 * √(2 * π)))) := by
    rw [Real.le_sqrt (by positivity) (by linarith), div_pow, Real.sq_sqrt (by linarith)]
    linarith
  -- the concentration term
  have hlog2 : 2 * Real.log (2 * P) ≤ 1.69 * N := by
    rw [Real.log_mul (by norm_num) (by linarith), hlogp]
    nlinarith
  have hS2 : √(2 * Real.log (2 * P)) ≤ 1.3 * √N := by
    calc √(2 * Real.log (2 * P)) ≤ √(1.69 * N) := Real.sqrt_le_sqrt hlog2
      _ = 1.3 * √N := by
          rw [Real.sqrt_mul (by norm_num), show (1.69 : ℝ) = 1.3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  -- the constant
  have hK : 0.44 ≤ (1 - Real.exp (-1)) / √2 := by
    have hei : Real.exp (-1) ≤ 0.368 := by
      rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have hs : √2 ≤ 1.4143 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 2]
  have hsN : 0 ≤ √N := Real.sqrt_nonneg N
  rw [← hsqN]
  have e1 : 0.44 * a * (√N / 2) ≤ (1 - Real.exp (-1)) / √2 * a *
      √(Real.log ((P - 1) / (Real.exp 1 * √(2 * π)))) := by
    have h0 : 0 ≤ (1 - Real.exp (-1)) / √2 := by linarith
    gcongr
  have e2 : a / 32 * √(2 * Real.log (2 * P)) ≤ a / 32 * (1.3 * √N) := by gcongr
  nlinarith

/-! ### Two points -/

/-- **Two points.** For `u, v ∈ A`, `‖u − v‖ ≤ 32 E max_{w ∈ A} ⟨w, g⟩` (from the library's
explicit Sudakov bound with two points). -/
theorem sqrt_sum_sq_sub_le_gaussSupMean {A : Finset (Fin d → ℝ)} {u v : Fin d → ℝ}
    (hu : u ∈ A) (hv : v ∈ A) : √(∑ l, (u l - v l) ^ 2) ≤ 32 * gaussSupMean A := by
  have hA : A.Nonempty := ⟨u, hu⟩
  set ε := √(∑ l, (u l - v l) ^ 2) with hε
  set s : Fin 2 → Fin d → ℝ := ![u, v]
  set B : Matrix (Fin (1 + 1)) (Fin d) ℝ := Matrix.of fun i l => s i l
  have hsep : ∀ i j, i ≠ j → ε ^ 2 ≤ ∑ l, (B i l - B j l) ^ 2 := by
    intro i j hij
    rw [hε, Real.sq_sqrt (sum_nonneg fun l _ => sq_nonneg _)]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [B, s]
    · simp only [B, s, Matrix.of_apply]
      refine le_of_eq (sum_congr rfl fun l _ => ?_)
      simp; ring
    · exact absurd rfl hij
  have hsud := sudakov_minoration_of_le B (Real.sqrt_nonneg _) zero_le_one hsep
  have hle : ∫ x, vmax (B *ᵥ x) ∂gaussPi (Fin d) ≤ gaussSupMean A := by
    rw [gaussSupMean_of_nonempty hA]
    refine integral_mono (integrable_vmax_mulVec B) (integrable_sup'_lin A hA) fun x => ?_
    refine sup'_le _ _ fun i _ => ?_
    rw [mulVec_apply_eq_lin s x i]
    fin_cases i
    · exact le_sup' (s := A) (b := u) (fun w : Fin d → ℝ => ∑ l, w l * x l) hu
    · exact le_sup' (s := A) (b := v) (fun w : Fin d → ℝ => ∑ l, w l * x l) hv
  -- numerics: `1 − exp(−φ(2)) ≥ 1/22` and `1/(22√2) ≥ 1/32`
  have hφ : 1 / 21 ≤ gaussianPDFReal 0 1 (1 + 1) := by
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have he2 : Real.exp (-(1 + 1) ^ 2 / 2) ≥ 1 / 8 := by
      rw [show -(1 + 1 : ℝ) ^ 2 / 2 = -(1 + 1) by norm_num, Real.exp_neg, Real.exp_add]
      have := Real.exp_one_lt_d9
      rw [ge_iff_le, one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      nlinarith [Real.exp_pos 1]
    have hs : √(2 * π) ≤ 2.6 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d2]
    have hs' : 1 / 2.6 ≤ (√(2 * π))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) hs
    calc (1 : ℝ) / 21 ≤ 1 / 2.6 * (1 / 8) := by norm_num
      _ ≤ (√(2 * π))⁻¹ * Real.exp (-(1 + 1) ^ 2 / 2) := by gcongr
  have hy : 1 / 22 ≤ 1 - Real.exp (-((1 : ℕ) * gaussianPDFReal 0 1 (1 + 1))) := by
    set y := gaussianPDFReal 0 1 (1 + 1)
    simp only [Nat.cast_one, one_mul]
    have h1 : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp y])
    have h2 : 1 / (1 + y) ≤ 21 / 22 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hs2 : √2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2p : 0 < √2 := by positivity
  have hεnn : 0 ≤ ε := Real.sqrt_nonneg _
  have key : ε / 32 ≤ ε / √2 * (1 * (1 - Real.exp (-((1 : ℕ) * gaussianPDFReal 0 1 (1 + 1))))) := by
    rw [one_mul]
    calc ε / 32 ≤ ε / √2 * (1 / 22) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hs2p]; nlinarith
      _ ≤ _ := by gcongr
  linarith

lemma gaussSupMean_nonneg' (A : Finset (Fin d → ℝ)) : 0 ≤ gaussSupMean A := by
  rcases A.eq_empty_or_nonempty with h | h
  · simp [gaussSupMean, h]
  · exact gaussSupMean_nonneg h

/-! ### The lower bound -/

/-- The counting condition `∏_{k<n} 2^{2ᵏ} ≤ e^{2ⁿ} − 1`. -/
lemma prod_two_pow_two_pow_le (n : ℕ) :
    ∏ k ∈ range n, (((2 ^ 2 ^ k : ℕ) : ℕ) : ℝ) ≤ Real.exp (2 ^ n) - 1 := by
  have hprod : ∀ n, (∏ k ∈ range n, (((2 ^ 2 ^ k : ℕ) : ℕ) : ℝ)) * 2 = 2 ^ (2 ^ n : ℕ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, mul_assoc, mul_comm _ (2 : ℝ), ← mul_assoc, ih]
      push_cast
      rw [← pow_add, pow_succ 2 n, mul_two]
  have h1 : (2 : ℝ) ≤ 2 ^ (2 ^ n : ℕ) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ n : ℕ) := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
  have h2 : (2 : ℝ) ^ (2 ^ n : ℕ) ≤ Real.exp (2 ^ n) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ (2 ^ n : ℕ) ≤ Real.exp 1 ^ (2 ^ n : ℕ) := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp (2 ^ n) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have := hprod n
  linarith

/-- **Talagrand's majorizing measure theorem, lower bound, finite sets** (van der Vaart and
Wellner (2023), Proposition 2.2.18, p. 161, lower inequality, in the canonical Euclidean
representation): for every finite `S ⊆ ℝ^d` with the Euclidean distance and a standard
Gaussian vector `g`, `γ₂(S) ≤ 21000 E max_{v ∈ S} ⟨v, g⟩`. -/
theorem gammaFunctional_le_gaussSupMean (S : Finset (Fin d → ℝ)) :
    gammaFunctional (WithLp.toLp 2 '' (S : Set (Fin d → ℝ)) : Set (EuclideanSpace ℝ (Fin d))) 2
      ≤ ENNReal.ofReal (21000 * gaussSupMean S) := by
  classical
  set E := EuclideanSpace ℝ (Fin d)
  set T := ↥(WithLp.toLp 2 '' (S : Set (Fin d → ℝ)) : Set E)
  have : Finite T := ((S.finite_toSet).image _).to_subtype
  let _ : Fintype T := Fintype.ofFinite T
  set φ : T → (Fin d → ℝ) := fun v => WithLp.ofLp (v : E) with hφ
  have hφS : ∀ v : T, φ v ∈ S := by
    rintro ⟨_, ⟨w, hw, rfl⟩⟩
    simpa [φ] using hw
  set Fs : Finset T → ℝ := fun A => gaussSupMean (A.image φ) with hFs
  have hdist : ∀ u v : T, dist u v = √(∑ l, (φ u l - φ v l) ^ 2) := by
    intro u v
    rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [Real.dist_eq, sq_abs]
  have hmono : ∀ A B : Finset T, A.Nonempty → A ⊆ B → Fs A ≤ Fs B := fun A B hA hAB =>
    gaussSupMean_mono (hA.image φ) (image_subset_image hAB)
  have hnn : ∀ A : Finset T, A.Nonempty → 0 ≤ Fs A := fun A _ => gaussSupMean_nonneg' _
  have hR₀ : ∀ u v : T, dist u v ≤ 32 * gaussSupMean S := by
    intro u v
    rw [hdist]
    exact sqrt_sum_sq_sub_le_gaussSupMean (hφS u) (hφS v)
  have hR₀0 : 0 ≤ 32 * gaussSupMean S := by have := gaussSupMean_nonneg' S; positivity
  have hG : PartitionScheme.FunctionalGrowth Fs 64 (1 / 8) 3 (fun n => 2 ^ 2 ^ n) := by
    intro n hn a s H M ha hsep hmem hrad hM
    have hpos : 0 < 2 ^ 2 ^ n := by positivity
    rcases ha.eq_or_lt with ha0 | ha0
    · subst ha0
      have i0 : Fin (2 ^ 2 ^ n) := ⟨0, hpos⟩
      have h1 := hM i0
      have h2 : Fs (H i0) ≤ Fs (univ.biUnion H) :=
        hmono _ _ ⟨s i0, hmem i0⟩ (subset_biUnion_of_mem H (mem_univ i0))
      simp only [mul_zero, zero_add]
      linarith
    · have hσ : 0 < a / 32 := by positivity
      have hp : Real.exp 1 * √(2 * π) + 1 ≤ ((2 ^ 2 ^ n : ℕ) : ℝ) := by
        have h8 : (256 : ℝ) ≤ ((2 ^ 2 ^ n : ℕ) : ℝ) := by
          have : 2 ^ 8 ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num)
            (by calc 8 = 2 ^ 3 := by norm_num
                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn)
          exact_mod_cast this
        have hs : √(2 * π) ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d2]
        nlinarith [Real.exp_one_lt_d9, Real.sqrt_nonneg (2 * π)]
      have key := le_gaussSupMean_biUnion hp ha0.le hσ (fun i => φ (s i))
        (fun i => (H i).image φ)
        (fun i j hij => by
          have := hsep i j hij
          rw [hdist] at this
          have h0 : 0 ≤ ∑ l, (φ (s i) l - φ (s j) l) ^ 2 := sum_nonneg fun l _ => sq_nonneg _
          calc a ^ 2 ≤ √(∑ l, (φ (s i) l - φ (s j) l) ^ 2) ^ 2 := by gcongr
            _ = _ := Real.sq_sqrt h0)
        (fun i => mem_image_of_mem φ (hmem i))
        (fun i w hw => by
          obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
          have := hrad i u hu
          rw [hdist, show 2 * a / 64 = a / 32 by ring] at this
          have h0 : 0 ≤ ∑ l, (φ u l - φ (s i) l) ^ 2 := sum_nonneg fun l _ => sq_nonneg _
          calc ∑ l, (φ u l - φ (s i) l) ^ 2 = √(∑ l, (φ u l - φ (s i) l) ^ 2) ^ 2 :=
                (Real.sq_sqrt h0).symm
            _ ≤ (a / 32) ^ 2 := by gcongr)
        hM
      have hU : (univ.biUnion H).image φ = univ.biUnion fun i => (H i).image φ :=
        biUnion_image
      have hnum := gain_numeric hn ha0.le
      show 1 / 8 * √2 ^ n * a + M ≤ gaussSupMean ((univ.biUnion H).image φ)
      rw [hU]
      linarith
  have hm : ∀ n, n + 1 ≤ 2 ^ 2 ^ n := fun n =>
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
  have hcount : ∀ n, (∏ k ∈ range n, ((2 ^ 2 ^ k : ℕ) : ℝ)) ≤ Real.exp (2 ^ n) - 1 :=
    prod_two_pow_two_pow_le
  have hmain := PartitionScheme.gammaFunctional_le_of_functionalGrowth (T := T)
    (F := Fs) (m := fun n => 2 ^ 2 ^ n) (by norm_num) (by norm_num) hR₀ hR₀0 hmono hnn hG hm
    hcount
  have huniv : Fs univ = gaussSupMean S := by
    simp only [hFs]
    congr 1
    ext w
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩; exact hφS v
    · intro hw
      exact ⟨⟨WithLp.toLp 2 w, w, hw, rfl⟩, rfl⟩
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [huniv]
  have hG0 := gaussSupMean_nonneg' S
  have hs2 : √2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsum : ∑ n ∈ range 3, √2 ^ n = 3 + √2 := by
    simp [sum_range_succ]; nlinarith
  rw [hsum]
  have e : 4 * (32 * gaussSupMean S) * (1 + √2 * (3 + √2)) +
      8 * √2 * (2 + √2) * (64 / (1 / 8)) * gaussSupMean S =
      8576 * (1 + √2) * gaussSupMean S := by
    have : √2 * (3 + √2) = 3 * √2 + 2 := by nlinarith
    rw [this]; ring_nf; nlinarith
  rw [e]
  have : 8576 * (1 + √2) ≤ 21000 := by nlinarith
  nlinarith

/-! ### Proposition 2.2.18 in the form of the book -/

/-- `γ_p` does not increase under an isometric map: `γ_p(T) ≤ γ_p(T')` if `f : T → T'` is an
isometry (pull the partitions of `T'` back along `f`). -/
theorem gammaFunctional_le_of_isometry {T T' : Type*} [PseudoEMetricSpace T]
    [PseudoEMetricSpace T'] {f : T → T'} (hf : Isometry f) (p : ℝ) :
    gammaFunctional T p ≤ gammaFunctional T' p := by
  unfold gammaFunctional
  refine le_iInf fun c ↦ le_iInf fun hnest ↦ le_iInf fun hcard ↦ ?_
  refine iInf_le_of_le (fun j t => c j (f t)) (iInf_le_of_le (fun j s t h ↦ hnest j _ _ h)
    (iInf_le_of_le (fun j ↦ le_trans ?_ (hcard j)) ?_))
  · have hr : Set.range (fun t => c j (f t)) ⊆ Set.range (c j) := by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    exact_mod_cast Set.encard_le_encard hr
  · refine iSup_le fun t ↦ le_iSup_of_le (f t) (ENNReal.tsum_le_tsum fun j ↦ ?_)
    gcongr
    rw [← hf.ediam_image]
    exact Metric.ediam_mono (by rintro _ ⟨s, hs, rfl⟩; exact hs)

/-- **Proposition 2.2.18, lower inequality** (van der Vaart and Wellner (2023), p. 161; proved
in the book only by reference to Talagrand (2014), Chapter 2), for a finite index set. Let
`X_t = ⟨a_t, g⟩`, `t ∈ T`, with `g` standard Gaussian on `ℝ^d` (for a Gaussian process given
otherwise see `MajorizingMeasureGeneral.gammaFunctional_le_lintegral_iSup_enorm_sub`). If the
distance of `T` is the standard-deviation semimetric `ρ_X(s, t) = sd(X_s − X_t) = ‖a_s − a_t‖`, then
`γ₂(T, ρ_X) ≤ 21000 E sup_{s,t ∈ T} |X_s − X_t|`.

Deviations: the book states both inequalities for separable processes on arbitrary index sets
with unspecified constants `c, C`; here `T` is finite, the process is given in its canonical
representation, and `1/c = 21000`. The upper inequality `E sup |X_s − X_t| ≤ C γ₂` is the
generic chaining bound (Theorem 2.2.14 in its `γ_p` form,
`genericChaining_psiExp_gammaFunctional`). -/
theorem gammaFunctional_le_integral_iSup_abs_sub {T : Type*} [PseudoMetricSpace T] [Finite T]
    [Nonempty T] (a : T → Fin d → ℝ) (ha : ∀ s t, dist s t = √(∑ l, (a s l - a t l) ^ 2)) :
    gammaFunctional T 2 ≤ ENNReal.ofReal (21000 *
      ∫ x, ⨆ s, ⨆ t, |∑ l, a s l * x l - ∑ l, a t l * x l| ∂gaussPi (Fin d)) := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  set S : Finset (Fin d → ℝ) := univ.image a with hS
  set E := EuclideanSpace ℝ (Fin d)
  let f : T → ↥(WithLp.toLp 2 '' (S : Set (Fin d → ℝ)) : Set E) := fun t =>
    ⟨WithLp.toLp 2 (a t), a t, by simp [hS], rfl⟩
  have hf : Isometry f := by
    refine Isometry.of_dist_eq fun s t => ?_
    rw [Subtype.dist_eq, EuclideanSpace.dist_eq, ha]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [Real.dist_eq, sq_abs]
  refine (gammaFunctional_le_of_isometry hf 2).trans
    ((gammaFunctional_le_gaussSupMean S).trans (ENNReal.ofReal_le_ofReal ?_))
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  have hSne : S.Nonempty := ⟨a t₀, mem_image_of_mem a (mem_univ t₀)⟩
  rw [gaussSupMean_of_nonempty hSne]
  set D : (Fin d → ℝ) → ℝ := fun x => ⨆ s, ⨆ t, |∑ l, a s l * x l - ∑ l, a t l * x l|
  have hbdd : ∀ (x : Fin d → ℝ) (s : T),
      BddAbove (Set.range fun t => |∑ l, a s l * x l - ∑ l, a t l * x l|) :=
    fun x s => (Set.finite_range _).bddAbove
  have hbdd' : ∀ x : Fin d → ℝ,
      BddAbove (Set.range fun s => ⨆ t, |∑ l, a s l * x l - ∑ l, a t l * x l|) :=
    fun x => (Set.finite_range _).bddAbove
  have hDle : ∀ x : Fin d → ℝ, D x ≤ ∑ s, ∑ t, |∑ l, a s l * x l - ∑ l, a t l * x l| := by
    intro x
    refine ciSup_le fun s => ciSup_le fun t => ?_
    refine le_trans ?_ (single_le_sum (f := fun s => ∑ t, |∑ l, a s l * x l - ∑ l, a t l * x l|)
      (fun s _ => sum_nonneg fun t _ => abs_nonneg _) (mem_univ s))
    exact single_le_sum (f := fun t => |∑ l, a s l * x l - ∑ l, a t l * x l|)
      (fun t _ => abs_nonneg _) (mem_univ t)
  have hD0 : ∀ x : Fin d → ℝ, 0 ≤ D x := fun x =>
    le_trans (abs_nonneg _) (le_trans (le_ciSup (hbdd x t₀) t₀) (le_ciSup (hbdd' x) t₀))
  have hDm : Measurable D :=
    Measurable.iSup fun s => Measurable.iSup fun t =>
      ((continuous_sum_mul_coord (a s)).sub (continuous_sum_mul_coord (a t))).abs.measurable
  have hDi : Integrable D (gaussPi (Fin d)) := by
    refine Integrable.mono' (g := fun x => ∑ s, ∑ t, |∑ l, a s l * x l - ∑ l, a t l * x l|)
      (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
        ((integrable_sum_mul_coord (a s)).sub (integrable_sum_mul_coord (a t))).abs)
      hDm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hD0 x)]
    exact hDle x
  have hpt : ∀ x : Fin d → ℝ, S.sup' hSne (fun v => ∑ l, v l * x l) ≤ D x + ∑ l, a t₀ l * x l := by
    intro x
    refine sup'_le _ _ fun v hv => ?_
    obtain ⟨s, -, rfl⟩ := mem_image.1 hv
    have h1 : |∑ l, a s l * x l - ∑ l, a t₀ l * x l| ≤ D x :=
      le_trans (le_ciSup (hbdd x s) t₀) (le_ciSup (hbdd' x) s)
    linarith [le_abs_self (∑ l, a s l * x l - ∑ l, a t₀ l * x l)]
  calc ∫ x, S.sup' hSne (fun v => ∑ l, v l * x l) ∂gaussPi (Fin d)
      ≤ ∫ x, (D x + ∑ l, a t₀ l * x l) ∂gaussPi (Fin d) :=
        integral_mono (integrable_sup'_lin S hSne) (hDi.add (integrable_sum_mul_coord _)) hpt
    _ = ∫ x, D x ∂gaussPi (Fin d) := by
        rw [integral_add hDi (integrable_sum_mul_coord _), integral_sum_mul_coord, add_zero]

/-- Non-vacuity of `gammaFunctional_le_integral_iSup_abs_sub`: the two-point space
`{0, 1} ⊆ ℝ` is the standard-deviation metric space of `X_t = t g₀`, so
`γ₂({0, 1}) ≤ 21000 E |g₀|`. -/
example : gammaFunctional (↥({0, 1} : Set ℝ)) 2 ≤ ENNReal.ofReal (21000 *
    ∫ x, ⨆ s : ↥({0, 1} : Set ℝ), ⨆ t : ↥({0, 1} : Set ℝ),
      |∑ l : Fin 1, (s : ℝ) * x l - ∑ l : Fin 1, (t : ℝ) * x l| ∂gaussPi (Fin 1)) := by
  have : Finite ↥({0, 1} : Set ℝ) := ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
  have : Nonempty ↥({0, 1} : Set ℝ) := ⟨⟨0, by simp⟩⟩
  refine gammaFunctional_le_integral_iSup_abs_sub
    (fun (t : ↥({0, 1} : Set ℝ)) (_ : Fin 1) => (t : ℝ)) fun s t => ?_
  simp [Subtype.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs]

end MajorizingMeasureLower
end EmpiricalProcess
