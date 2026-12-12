/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzTransform
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Donsker.LipschitzGaussianization
import EmpiricalProcess.Donsker.LipschitzDonsker
import EmpiricalProcess.Donsker.Equicontinuity
import EmpiricalProcess.Donsker.ULLN
import EmpiricalProcess.Symmetrization.Multiplier

/-!
# Theorem 2.10.8: Gaussianization, the limit argument and the transfer to `𝔾ₙ`

van der Vaart and Wellner (2023), §2.10.3, Theorem 2.10.8 (p. 284) and its proof
(pp. 287–289; printed page = PDF page − 16 here). The assembly step (total boundedness, marginal
convergence, passage to `ℓ^∞(φ∘𝓕)`) is `IsCompEquicontinuous.isDonsker` in
`EmpiricalProcess.Donsker.LipschitzTransform`, whose hypothesis `IsCompEquicontinuous P φ 𝓕`
(asymptotic equicontinuity of `f ↦ 𝔾ₙ(φ∘f)` for the product `L₂(P)` metric) was the open part
of Theorem 2.10.8. This file discharges it for countable classes from three properties of the
individual classes `𝓖ₗ`, which are the inputs the book's proof takes from Theorem 2.9.2,
Lemma 2.10.16 and Lemma 2.10.17.

## Main results

* `isCompEquicontinuous_of_gaussian`: **the asymptotic equicontinuity of `f ↦ 𝔾ₙ(φ∘f)`**
  (the conclusion of the Gaussianization part of the proof, pp. 287–289) for countable classes
  `𝓖ₗ` of measurable `L₂(P)` functions, measurable `φ` with (2.10.7) for a constant `K`, and
  `φ∘f₀ ∈ L₂(P)` for one `f₀`, provided each `𝓖ₗ` satisfies
  - `IsGaussMultEquicontinuous P 𝓖ₗ`: `lim_{δ↓0} limsup_n n^{-1/2} E_X E_ξ ‖∑ᵢ ξᵢ δ_{Xᵢ}‖_{𝓖ₗ,δ}
    = 0` (standard normal `ξᵢ`; the book: `Gₙ` asymptotically equicontinuous by Theorem 2.9.2
    and Problem 2.1.2),
  - `IsSqDevGCMean P 𝓖ₗ`: `E sup_{f,g ∈ 𝓖ₗ} |ℙₙ(f − g)² − P(f − g)²| → 0` (the book:
    Lemma 2.10.16 for `𝓖ₗ − 𝓖ₗ`, in mean), and
  - `HasSmallL2Entropy P 𝓖ₗ`: `δ √(log N(δ, 𝓖ₗ, L₂(P))) → 0` with nets inside `𝓖ₗ` (the book:
    the second assertion of Lemma 2.10.17).
* `isDonsker_compClass_of_gaussian`: **Theorem 2.10.8** in this form: with integrable envelopes
  of the `𝓖ₗ`, `φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker.
* `exists_lintegral_wSup_compCloseDiffs_le`, `exists_lintegral_wSup_compCloseDiffs_le_sqDev`:
  **the Gaussianization bound at a fixed sample** for countable classes,
  `E_ξ sup_{e_P(f,g) < δ} |Hₙ(f) − Hₙ(g)| ≤ C (√K ∑ₗ E_ξ ‖Zₙ‖_{𝓖ₗ,δ} + (1 + √(log m)) σ)`,
  `m = ∏ₗ #Nₗ` for `δ`-nets `Nₗ ⊆ 𝓖ₗ`, from (2.10.20), the Slepian step and a partition into
  the cells of the nets; this is the book's display after (2.10.20) together with the passage
  from finite to countable index sets (`lintegral_biSup_le_of_forall_finset`).
* `exists_lintegral_sup_abs_sub_center_le` ((2.10.20) with the Slepian step, function form),
  `exists_lintegral_sup_pairs_le` (pairs within `δ`, via the centres),
  `exists_lintegral_sup_abs_le` (`E maxᵢ |Xᵢ| ≤ K (1 + √(log m)) σ`),
  `measurePreserving_gaussPi_slice` (the independent blocks `ξₗ·` of `Gₙ`).
* `lintegral_empiricalSup_le_gauss`: **the transfer to `𝔾ₙ`, in mean**: for a countable class
  of measurable integrable functions, `E‖ℙₙ − P‖_𝓗 ≤ 2 (E|ξ|)⁻¹ n⁻¹ E_X E_ξ ‖∑ᵢ ξᵢ δ_{Xᵢ}‖_𝓗`
  (Lemma 2.3.1 and the left inequality of Lemma 2.9.1, `lintegral_symmetrizedSup_eq` bridging
  the two encodings of the Rademacher process).

## Deviations from the book (the library's own)

* **Route.** The book shows `Hₙ` asymptotically tight in probability through (2.10.20) on a
  partition, Theorem 1.5.6 and Theorem 2.9.2 (weak convergence of the multiplier process implies
  that of `𝔾ₙ`). Here everything is in mean: `E‖𝔾ₙ‖` over `{φ∘f − φ∘g : e_P(f, g) < δ}` is
  bounded by the conditional Gaussian process (symmetrization and Lemma 2.9.1), the latter at
  each sample by (2.10.20) and Slepian, and Markov's inequality gives the equicontinuity in
  probability directly; the partition criterion Theorem 1.5.6 is replaced by splitting each
  pair at the centres of its cells (the pairs of centres, at most `m²`, are handled by a finite
  Gaussian maximal inequality). Hence the hypotheses on the `𝓖ₗ` are mean conditions.
* **Hypotheses and scope.** The book assumes the `𝓕ₗ` Donsker with `‖P‖_{𝓕ₗ} < ∞`. Here the
  classes are countable with measurable `L₂(P)` members (in place of the book's separable
  versions and the removal of separability through Theorem 2.3.15), and the three properties
  above are assumed. They do **not** all follow from "Donsker with `‖P‖_{𝓕ₗ} < ∞`":
  `IsSqDevGCMean` (Lemma 2.10.16 in mean, which the book proves only under `P* F² < ∞`) forces
  `P sup_{g ∈ 𝓖ₗ} (g − f₀ₗ)² < ∞`, i.e. a square-integrable envelope. For example, under the
  uniform law on `(0, 1)` the class `{1_{[0,t]}/q(t)}` with `q(t) = √t · log log (1/t)` is
  Donsker with `‖P‖_𝓕 < ∞` but has `P F² = ∞`. Hence the results here cover Theorem 2.10.8 only
  for classes with square-integrable envelopes (`P Fₗ² < ∞`).
* **Constants.** `K` in (2.10.7) (the book: `K = 1`); in the proof `K` is replaced by
  `max K 0 + 1`. The universal constants `C` come from the library's Lemma 2.10.18; `E|ξ|`
  (`gaussAbsMean`) is used only through `0 < E|ξ| < ∞`. The product metric is
  `e_P(f, g) = maxₗ ‖fₗ − gₗ‖_{P,2}`. Processes at a fixed sample are unnormalized
  (the book's `Hₙ`, `Gₙ` carry `n^{-1/2}`).

## Not formalized

* Theorem 2.10.8 for Donsker classes without a square-integrable envelope is not reachable
  with `IsSqDevGCMean` (see "Hypotheses and scope"). It is proved in
  `EmpiricalProcess.Donsker.LipschitzDonskerGeneral` (`isCompEquicontinuous_of_gaussMult`,
  `isDonsker_compClass_of_isDonsker_of_countable`,
  `isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable_of_bdd`), where the squared
  deviations are replaced by the deviations of the empirical norms.
* Pointwise-separable classes with sample-dependent null sets (the separable versions of
  Theorem 2.3.15). Pointwise measurable classes with `L₂(P)` envelopes reduce to the countable
  case in `EmpiricalProcess.Donsker.LipschitzPointwise`
  (`isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable`,
  `isDonsker_compClass_of_isDonskerL2_of_dense`).

The three hypotheses are derived from "`𝓕ₗ` countable, `IsDonskerL2`, `P Fₗ² < ∞`" in
`EmpiricalProcess.Donsker.LipschitzHypotheses` (`IsDonskerL2.isGaussMultEquicontinuous`,
`IsDonskerL2.isSqDevGCMean`, the in-mean Lemma 2.10.16 for `𝓖 − 𝓖`, and
`IsDonskerL2.hasSmallL2Entropy`, the second assertion of Lemma 2.10.17), giving Theorem 2.10.8
for such classes (`isDonsker_compClass_of_isDonskerL2`). The singleton checks below are only
satisfiability checks; an infinite class satisfying all three hypotheses is
`ratHalfLineClass_hypotheses` there.
-/

namespace EmpiricalProcess
namespace LipschitzTheorem

open MeasureTheory ProbabilityTheory Set Filter Topology
open GaussianApprox GaussianComparison GaussianConcentration LipschitzGaussian
  LipschitzGaussianization
open scoped ENNReal NNReal Matrix

/-! ### Finite Gaussian maxima in function form -/

section FiniteGaussian


variable {κ : Type*} [Fintype κ]

/-- `E|∑ₖ vₖ ξₖ| ≤ σ` for a standard normal vector `ξ` when `∑ₖ vₖ² ≤ σ²`, `σ > 0`. -/
theorem lintegral_abs_sum_mul_le (v : κ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hv : ∑ k, v k ^ 2 ≤ σ ^ 2) :
    ∫⁻ ξ, ENNReal.ofReal |∑ k, v k * ξ k| ∂gaussPi κ ≤ ENNReal.ofReal σ := by
  set s : ℝ≥0 := (∑ k, v k ^ 2).toNNReal
  have hs : (s : ℝ) ≤ σ ^ 2 := by
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ => sq_nonneg _)]; exact hv
  have hmap := map_sum_mul_gaussPi v
  have hm : Measurable fun ξ : κ → ℝ => ∑ k, ξ k * v k := by fun_prop
  have heq : ∫⁻ ξ, ENNReal.ofReal |∑ k, v k * ξ k| ∂gaussPi κ =
      ∫⁻ x, ENNReal.ofReal |x| ∂(gaussPi κ).map fun ξ => ∑ k, ξ k * v k := by
    rw [lintegral_map (by fun_prop) hm]
    simp only [mul_comm]
  rw [heq, hmap]
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 s) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint : Integrable (fun x : ℝ => (x ^ 2 + σ ^ 2) / (2 * σ)) (gaussianReal 0 s) :=
    (hsq.add (integrable_const _)).div_const _
  have h2σ : 0 < 2 * σ := by positivity
  calc ∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 s
      ≤ ∫⁻ x, ENNReal.ofReal ((x ^ 2 + σ ^ 2) / (2 * σ)) ∂gaussianReal 0 s := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ h2σ]
        nlinarith [sq_nonneg (|x| - σ), sq_abs x]
    _ = ENNReal.ofReal (∫ x, (x ^ 2 + σ ^ 2) / (2 * σ) ∂gaussianReal 0 s) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => by positivity)).symm
    _ ≤ ENNReal.ofReal σ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_div, integral_add hsq (integrable_const _), integral_sq_gaussianReal,
          integral_const]
        simp only [probReal_univ, one_smul]
        rw [div_le_iff₀ h2σ]
        nlinarith

theorem vmax_two_neg (a : ℝ) : vmax ![a, -a] = |a| := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
  · fin_cases i
    · exact le_abs_self a
    · exact neg_le_abs a
  · rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]; exact le_vmax ![a, -a] 0
    · rw [abs_of_nonpos h]; exact le_vmax ![a, -a] 1

/-- **Expected maximum of finitely many Gaussian variables** (the case of single-point index
sets in Lemma 2.10.18, vdV&W (2023), p. 287): there is a universal `K` such that
`E maxᵢ |∑ₖ vᵢₖ ξₖ| ≤ K (1 + √(log m)) σ` whenever `∑ₖ vᵢₖ² ≤ σ²` for the `m` indices. -/
theorem exists_lintegral_sup_abs_le :
    ∃ K : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {ι : Type*} (I : Finset ι) (v : ι → κ → ℝ) (σ : ℝ),
      0 < σ → (∀ i ∈ I, ∑ k, v i k ^ 2 ≤ σ ^ 2) →
      ∫⁻ ξ, I.sup (fun i => ENNReal.ofReal |∑ k, v i k * ξ k|) ∂gaussPi κ ≤
        K * ((1 + ENNReal.ofReal √(Real.log I.card)) * ENNReal.ofReal σ) := by
  obtain ⟨K, hK⟩ := exists_lintegral_sup_vmax_le_of_nonneg
  refine ⟨K, fun {κ} _ {ι} I v σ hσ hv => ?_⟩
  set A : (i : ι) → Matrix (Fin 2) κ ℝ := fun i => Matrix.of ![v i, -v i]
  have hA : ∀ i ξ, vmax (A i *ᵥ ξ) = |∑ k, v i k * ξ k| := by
    intro i ξ
    have : A i *ᵥ ξ = ![∑ k, v i k * ξ k, -∑ k, v i k * ξ k] := by
      funext j
      fin_cases j <;> simp [A, Matrix.mulVec, dotProduct]
    rw [this, vmax_two_neg]
  have h := hK I (fun _ => 2) A (fun _ => σ) (fun _ _ => hσ.le) (fun i hi j => by
    fin_cases j <;> simpa [A] using hv i hi)
  simp only [hA] at h
  refine h.trans ?_
  rw [add_mul, one_mul]
  gcongr
  · exact Finset.sup_le fun i hi => lintegral_abs_sum_mul_le (v i) hσ (hv i hi)
  · exact Finset.sup_le fun _ _ => le_rfl

theorem le_vmax_equivFin {T : Type*} (B : Finset T) [NeZero B.card] (g : T → ℝ) {t : T}
    (ht : t ∈ B) : g t ≤ vmax (fun r : Fin B.card => g (B.equivFin.symm r)) := by
  have := le_vmax (fun r : Fin B.card => g (B.equivFin.symm r)) (B.equivFin ⟨t, ht⟩)
  simpa using this

theorem exists_eq_vmax_equivFin {T : Type*} (B : Finset T) [NeZero B.card] (g : T → ℝ) :
    ∃ t ∈ B, vmax (fun r : Fin B.card => g (B.equivFin.symm r)) = g t := by
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin B.card))
    (fun r : Fin B.card => g (B.equivFin.symm r))
  exact ⟨_, (B.equivFin.symm r).2, hr⟩

/-- **Inequality (2.10.20) with the Slepian step, in function form** (vdV&W (2023), p. 288):
for a finite index set `S`, a centre map `c` and Gaussian processes `Xₛ = ∑ₖ aₛₖ ξₖ`,
`Yₛ = ∑ₖ bₛₖ ηₖ` whose increments satisfy `E(Xₛ − Xₜ)² ≤ E(Yₛ − Yₜ)²` on `S ∪ c(S)`, with
`E(Xₛ − X_{c(s)})² ≤ σ²` and `E maxₛ |Yₛ − Yⱼ| ≤ W` over each block `{s ∈ S : c(s) = j}`,
`E maxₛ |Xₛ − X_{c(s)}| ≤ K (2W + √(log m) σ)`, `m = #c(S)`. The blocks are the cells `𝓗ⱼ` of
the book, the centres its `hⱼ`. -/
theorem exists_lintegral_sup_abs_sub_center_le :
    ∃ K : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {κ' : Type*} [Fintype κ'] {T : Type*} [DecidableEq T]
      (S : Finset T) (c : T → T) (a : T → κ → ℝ) (b : T → κ' → ℝ) (σ : ℝ) (W : ℝ≥0∞),
      0 ≤ σ → (∀ s ∈ S, ∑ k, (a s k - a (c s) k) ^ 2 ≤ σ ^ 2) →
      (∀ s ∈ S ∪ S.image c, ∀ t ∈ S ∪ S.image c,
        ∑ k, (a s k - a t k) ^ 2 ≤ ∑ k, (b s k - b t k) ^ 2) →
      (∀ j ∈ S.image c, ∫⁻ η, (S.filter (c · = j)).sup (fun s =>
        ENNReal.ofReal |∑ k, b s k * η k - ∑ k, b j k * η k|) ∂gaussPi κ' ≤ W) →
      ∫⁻ ξ, S.sup (fun s => ENNReal.ofReal |∑ k, a s k * ξ k - ∑ k, a (c s) k * ξ k|)
          ∂gaussPi κ ≤
        K * (2 * W + ENNReal.ofReal √(Real.log (S.image c).card) * ENNReal.ofReal σ) := by
  obtain ⟨K, hK⟩ := exists_lintegral_sup_vmax_abs_sub_le_slepian
  refine ⟨K, fun {κ} _ {κ'} _ {T} _ S c a b σ W hσ ha hab hW => ?_⟩
  set I := S.image c
  set B : T → Finset T := fun j => insert j (S.filter (c · = j))
  have hBne : ∀ j, NeZero (B j).card := fun j =>
    ⟨(Finset.card_pos.2 (Finset.insert_nonempty _ _)).ne'⟩
  have hBsub : ∀ j ∈ I, ∀ s ∈ B j, s ∈ S ∪ I := by
    intro j hj s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact Finset.mem_union_right _ hj
    · exact Finset.mem_union_left _ (Finset.mem_filter.1 hs).1
  set A : (j : T) → Matrix (Fin (B j).card) κ ℝ := fun j r k => a ((B j).equivFin.symm r) k
  set Bm : (j : T) → Matrix (Fin (B j).card) κ' ℝ := fun j r k => b ((B j).equivFin.symm r) k
  set i₀ : (j : T) → Fin (B j).card := fun j => (B j).equivFin ⟨j, Finset.mem_insert_self _ _⟩
  have hAv : ∀ j (ξ : κ → ℝ) r, (A j *ᵥ ξ) r = ∑ k, a ((B j).equivFin.symm r) k * ξ k :=
    fun j ξ r => rfl
  have hBv : ∀ j (ξ : κ' → ℝ) r, (Bm j *ᵥ ξ) r = ∑ k, b ((B j).equivFin.symm r) k * ξ k :=
    fun j ξ r => rfl
  have hi₀ : ∀ j, ((B j).equivFin.symm (i₀ j) : T) = j := fun j => by simp [i₀]
  have h := hK I (fun j => (B j).card) A Bm i₀ (fun _ => σ) (fun _ _ => hσ)
    (fun j hj r => by
      simp only [A, hi₀]
      set s := ((B j).equivFin.symm r : T)
      rcases Finset.mem_insert.1 ((B j).equivFin.symm r).2 with hs | hs
      · rw [show s = j from hs]; simp; positivity
      · obtain ⟨hsS, hcs⟩ := Finset.mem_filter.1 hs
        have := ha s hsS
        rwa [hcs] at this)
    (fun j hj r r' => hab _ (hBsub j hj _ ((B j).equivFin.symm r).2) _
      (hBsub j hj _ ((B j).equivFin.symm r').2))
  refine le_trans ?_ (h.trans ?_)
  · refine lintegral_mono fun ξ => Finset.sup_le fun s hs => ?_
    have hj : c s ∈ I := Finset.mem_image_of_mem c hs
    refine le_trans ?_ (Finset.le_sup (f := fun j => ENNReal.ofReal (vmax fun r =>
      |(A j *ᵥ ξ) r - (A j *ᵥ ξ) (i₀ j)|)) hj)
    refine ENNReal.ofReal_le_ofReal ?_
    have hsB : s ∈ B (c s) := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hs, rfl⟩)
    have := le_vmax_equivFin (B (c s))
      (fun t => |∑ k, a t k * ξ k - ∑ k, a (c s) k * ξ k|) hsB
    simp only [hAv, hi₀]
    exact this
  · gcongr
    · refine Finset.sup_le fun j hj => ?_
      have hint := integrable_vmax_abs_sub (Bm j) (i₀ j)
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun η =>
          (abs_nonneg ((Bm j *ᵥ η) (i₀ j) - (Bm j *ᵥ η) (i₀ j))).trans
            (le_vmax (fun i => |(Bm j *ᵥ η) i - (Bm j *ᵥ η) (i₀ j)|) (i₀ j)))]
      refine mul_le_mul_of_nonneg_left (le_trans (lintegral_mono fun η => ?_) (hW j hj)) zero_le
      obtain ⟨t, ht, heq⟩ := exists_eq_vmax_equivFin (B j)
        (fun t => |∑ k, b t k * η k - ∑ k, b j k * η k|)
      simp only [hBv, hi₀]
      rw [heq]
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp
      · exact Finset.le_sup (f := fun s => ENNReal.ofReal |∑ k, b s k * η k -
          ∑ k, b j k * η k|) ht
    · exact Finset.sup_le fun _ _ => le_rfl

theorem measurable_finsetSup_apply {α β : Type*} [MeasurableSpace α] (u : Finset β)
    {F : β → α → ℝ≥0∞} (hF : ∀ b, Measurable (F b)) :
    Measurable fun x => u.sup (fun b => F b x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert b u hb ih =>
    simp only [Finset.sup_insert]
    exact (hF b).max ih

/-- Monotone passage from finite to countable index sets: a bound on the integrals of the
maxima over all finite subsets of a countable set bounds the integral of the supremum. -/
theorem lintegral_biSup_le_of_forall_finset {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set β} (hs : s.Countable) (F : β → α → ℝ≥0∞) (hF : ∀ b, Measurable (F b))
    {B : ℝ≥0∞} (h : ∀ t : Finset β, ↑t ⊆ s → ∫⁻ x, t.sup (fun b => F b x) ∂μ ≤ B) :
    ∫⁻ x, ⨆ b ∈ s, F b x ∂μ ≤ B := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨e, rfl⟩ := hs.exists_eq_range hne
  set t : ℕ → Finset β := fun N => (Finset.range N).image e
  have hsup : ∀ x, ⨆ b ∈ range e, F b x = ⨆ N, (t N).sup (fun b => F b x) := by
    intro x
    refine le_antisymm (iSup₂_le ?_) (iSup_le fun N => Finset.sup_le fun b hb => ?_)
    · rintro _ ⟨m, rfl⟩
      exact le_iSup_of_le (m + 1) (Finset.le_sup (f := fun b => F b x)
        (Finset.mem_image_of_mem e (Finset.mem_range.2 m.lt_succ_self)))
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hb
      exact le_iSup₂_of_le (e m) (mem_range_self m) le_rfl
  have hmeas : ∀ u : Finset β, Measurable fun x => u.sup (fun b => F b x) :=
    fun u => measurable_finsetSup_apply u hF
  simp_rw [hsup]
  rw [lintegral_iSup (fun N => hmeas (t N)) (fun N M hNM x =>
    Finset.sup_mono (Finset.image_subset_image (Finset.range_subset_range.2 hNM)))]
  refine iSup_le fun N => h (t N) ?_
  intro b hb
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hb
  exact mem_range_self m

theorem sqrt_log_natCast_mono {a b : ℕ} (hab : a ≤ b) : √(Real.log a) ≤ √(Real.log b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  exact Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab))

/-- **The modulus of a Gaussian process over finitely many pairs, by a partition into cells**
(the step of the proof of Theorem 2.10.8 that turns (2.10.20) into asymptotic equicontinuity,
vdV&W (2023), p. 288; the book passes through the partition criterion Theorem 1.5.6 instead).
For pairs `(s, t) ∈ Π` of points of `S`, a centre map `c` with `E(Xₛ − X_{c(s)})² ≤ σ²` on `S`
and `E(X_{c(s)} − X_{c(t)})² ≤ σ²` on `Π`, the comparison of (2.10.20) on `S ∪ c(S)`, block
bounds `W` for `Y`, and `#c(S) ≤ m`:
`E max_{(s,t) ∈ Π} |Xₛ − Xₜ| ≤ C (W + (1 + √(log m)) σ)`, with a universal `C`. The proof
splits `Xₛ − Xₜ` at the centres; the pairs of centres are handled by
`exists_lintegral_sup_abs_le` (at most `m²` of them). -/
theorem exists_lintegral_sup_pairs_le :
    ∃ C : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {κ' : Type*} [Fintype κ'] {T : Type*} [DecidableEq T]
      (Pr : Finset (T × T)) (S : Finset T) (c : T → T) (a : T → κ → ℝ) (b : T → κ' → ℝ)
      (σ : ℝ) (W : ℝ≥0∞) (m : ℕ), 0 < σ → 1 ≤ m → (∀ p ∈ Pr, p.1 ∈ S ∧ p.2 ∈ S) →
      (∀ s ∈ S, ∑ k, (a s k - a (c s) k) ^ 2 ≤ σ ^ 2) →
      (∀ p ∈ Pr, ∑ k, (a (c p.1) k - a (c p.2) k) ^ 2 ≤ σ ^ 2) →
      (∀ s ∈ S ∪ S.image c, ∀ t ∈ S ∪ S.image c,
        ∑ k, (a s k - a t k) ^ 2 ≤ ∑ k, (b s k - b t k) ^ 2) →
      (∀ j ∈ S.image c, ∫⁻ η, (S.filter (c · = j)).sup (fun s =>
        ENNReal.ofReal |∑ k, b s k * η k - ∑ k, b j k * η k|) ∂gaussPi κ' ≤ W) →
      (S.image c).card ≤ m →
      ∫⁻ ξ, Pr.sup (fun p => ENNReal.ofReal |∑ k, a p.1 k * ξ k - ∑ k, a p.2 k * ξ k|)
          ∂gaussPi κ ≤ C * (W + (1 + ENNReal.ofReal √(Real.log m)) * ENNReal.ofReal σ) := by
  obtain ⟨K₁, hK₁⟩ := exists_lintegral_sup_abs_sub_center_le
  obtain ⟨K₂, hK₂⟩ := exists_lintegral_sup_abs_le
  refine ⟨4 * K₁ + 2 * K₂, fun {κ} _ {κ'} _ {T} _ Pr S c a b σ W m hσ hm hPr ha hac hab hW hcard
    => ?_⟩
  set X : T → (κ → ℝ) → ℝ := fun s ξ => ∑ k, a s k * ξ k
  set Pr' := Pr.image fun p => (c p.1, c p.2)
  set F₁ : (κ → ℝ) → ℝ≥0∞ := fun ξ => S.sup fun s => ENNReal.ofReal |X s ξ - X (c s) ξ|
  set F₂ : (κ → ℝ) → ℝ≥0∞ := fun ξ =>
    Pr'.sup fun q => ENNReal.ofReal |∑ k, (a q.1 k - a q.2 k) * ξ k|
  have hX : ∀ q : T × T, ∀ ξ, ∑ k, (a q.1 k - a q.2 k) * ξ k = X q.1 ξ - X q.2 ξ := by
    intro q ξ; simp only [X, sub_mul, Finset.sum_sub_distrib]
  have hm₁ : Measurable F₁ := measurable_finsetSup_apply S fun s => by fun_prop
  have hm₂ : Measurable F₂ := measurable_finsetSup_apply Pr' fun q => by fun_prop
  have hpt : ∀ ξ, Pr.sup (fun p => ENNReal.ofReal |X p.1 ξ - X p.2 ξ|) ≤ 2 * F₁ ξ + F₂ ξ := by
    intro ξ
    refine Finset.sup_le fun p hp => ?_
    have h1 : ENNReal.ofReal |X p.1 ξ - X (c p.1) ξ| ≤ F₁ ξ :=
      Finset.le_sup (f := fun s => ENNReal.ofReal |X s ξ - X (c s) ξ|) (hPr p hp).1
    have h2 : ENNReal.ofReal |X p.2 ξ - X (c p.2) ξ| ≤ F₁ ξ :=
      Finset.le_sup (f := fun s => ENNReal.ofReal |X s ξ - X (c s) ξ|) (hPr p hp).2
    have h3 : ENNReal.ofReal |X (c p.1) ξ - X (c p.2) ξ| ≤ F₂ ξ := by
      have := Finset.le_sup (f := fun q => ENNReal.ofReal |∑ k, (a q.1 k - a q.2 k) * ξ k|)
        (Finset.mem_image_of_mem (fun p => (c p.1, c p.2)) hp)
      rwa [hX (c p.1, c p.2)] at this
    have htri : |X p.1 ξ - X p.2 ξ| ≤ |X p.1 ξ - X (c p.1) ξ| +
        |X (c p.1) ξ - X (c p.2) ξ| + |X p.2 ξ - X (c p.2) ξ| := by
      have e : X p.1 ξ - X p.2 ξ = (X p.1 ξ - X (c p.1) ξ) + (X (c p.1) ξ - X (c p.2) ξ) -
          (X p.2 ξ - X (c p.2) ξ) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc ENNReal.ofReal |X p.1 ξ - X p.2 ξ|
        ≤ ENNReal.ofReal |X p.1 ξ - X (c p.1) ξ| + ENNReal.ofReal |X (c p.1) ξ - X (c p.2) ξ| +
          ENNReal.ofReal |X p.2 ξ - X (c p.2) ξ| := by
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal htri
      _ ≤ F₁ ξ + F₂ ξ + F₁ ξ := add_le_add (add_le_add h1 h3) h2
      _ = 2 * F₁ ξ + F₂ ξ := by ring
  set L : ℝ≥0∞ := ENNReal.ofReal √(Real.log m)
  have hL₁ : ENNReal.ofReal √(Real.log (S.image c).card) ≤ L :=
    ENNReal.ofReal_le_ofReal (sqrt_log_natCast_mono hcard)
  have hcard' : Pr'.card ≤ m * m := by
    refine (Finset.card_le_card (s := Pr') (t := S.image c ×ˢ S.image c) ?_).trans ?_
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem c (hPr p hp).1,
        Finset.mem_image_of_mem c (hPr p hp).2⟩
    · rw [Finset.card_product]; exact Nat.mul_le_mul hcard hcard
  have hL₂ : ENNReal.ofReal √(Real.log Pr'.card) ≤ 2 * L := by
    have h1 := sqrt_log_natCast_mono hcard'
    have h2 := LipschitzDonsker.sqrt_log_mul_le hm hm
    push_cast at h1
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hF₁ : ∫⁻ ξ, F₁ ξ ∂gaussPi κ ≤ K₁ * (2 * W + L * ENNReal.ofReal σ) := by
    refine (hK₁ S c a b σ W hσ.le ha hab hW).trans ?_
    gcongr
  have hF₂ : ∫⁻ ξ, F₂ ξ ∂gaussPi κ ≤ K₂ * ((1 + 2 * L) * ENNReal.ofReal σ) := by
    refine (hK₂ Pr' (fun q k => a q.1 k - a q.2 k) σ hσ fun q hq => ?_).trans ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact hac p hp
    · gcongr
  calc ∫⁻ ξ, Pr.sup (fun p => ENNReal.ofReal |∑ k, a p.1 k * ξ k - ∑ k, a p.2 k * ξ k|)
        ∂gaussPi κ
      ≤ ∫⁻ ξ, (2 * F₁ ξ + F₂ ξ) ∂gaussPi κ := lintegral_mono hpt
    _ = 2 * ∫⁻ ξ, F₁ ξ ∂gaussPi κ + ∫⁻ ξ, F₂ ξ ∂gaussPi κ := by
        rw [lintegral_add_left (hm₁.const_mul 2), lintegral_const_mul _ hm₁]
    _ ≤ 2 * (K₁ * (2 * W + L * ENNReal.ofReal σ)) + K₂ * ((1 + 2 * L) * ENNReal.ofReal σ) := by
        gcongr
    _ = 4 * K₁ * W + (K₂ * ENNReal.ofReal σ +
          (2 * K₁ + 2 * K₂) * (L * ENNReal.ofReal σ)) := by ring
    _ ≤ (4 * K₁ + 2 * K₂) * W + ((4 * K₁ + 2 * K₂) * ENNReal.ofReal σ +
          (4 * K₁ + 2 * K₂) * (L * ENNReal.ofReal σ)) := by
        have hA : (4 : ℝ≥0∞) * K₁ ≤ 4 * K₁ + 2 * K₂ := le_self_add
        have hB : (K₂ : ℝ≥0∞) ≤ 4 * K₁ + 2 * K₂ := by
          calc (K₂ : ℝ≥0∞) ≤ 2 * K₂ := le_mul_of_one_le_left' one_le_two
            _ ≤ 4 * K₁ + 2 * K₂ := le_add_self
        have hC : (2 : ℝ≥0∞) * K₁ + 2 * K₂ ≤ 4 * K₁ + 2 * K₂ := by
          gcongr
          norm_num
        gcongr
    _ = ((4 * K₁ + 2 * K₂ : ℝ≥0) : ℝ≥0∞) *
          (W + (1 + L) * ENNReal.ofReal σ) := by push_cast; ring

/-- The coordinate block `l` of a standard normal vector on `ι × κ` is standard normal on
`κ`. -/
theorem measurePreserving_gaussPi_slice {ι κ : Type*} [Fintype ι] [Fintype κ] (l : ι) :
    MeasurePreserving (fun η : ι × κ → ℝ => fun k => η (l, k)) (gaussPi (ι × κ))
      (gaussPi κ) := by
  classical
  refine ⟨by fun_prop, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun η : ι × κ → ℝ => fun k => η (l, k)) ⁻¹' Set.pi univ s =
      Set.pi univ fun q : ι × κ => if q.1 = l then s q.2 else univ := by
    ext η
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Prod.forall]
    constructor
    · intro h l' k
      split_ifs with hl
      · subst hl; exact h k
      · exact mem_univ _
    · intro h k
      simpa using h l k
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [apply_ite (gaussianReal 0 1), measure_univ]
  rw [Finset.prod_eq_single l (fun l' _ hl' => by simp [hl']) (by simp)]
  simp

end FiniteGaussian

/-! ### The conditional Gaussian process of `φ∘𝓕` at a fixed sample -/

section Conditional

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]

/-- The pairs `(f, g)` of `𝓕₁ × ⋯ × 𝓕ₖ` within `δ` for the product metric
`e_P(f, g) = maxₗ ‖fₗ − gₗ‖_{P,2}` (the book's `e_P`, p. 288). -/
def closeTuples (P : Measure 𝒳) (𝓖 : ι → Set (𝒳 → ℝ)) (δ : ℝ) :
    Set ((ι → 𝒳 → ℝ) × (ι → 𝒳 → ℝ)) :=
  {p | p.1 ∈ Set.pi univ 𝓖 ∧ p.2 ∈ Set.pi univ 𝓖 ∧
    ∀ l, eLpNorm (p.1 l - p.2 l) 2 P < ENNReal.ofReal δ}

/-- The class `{φ∘f − φ∘g : f, g ∈ 𝓕₁ × ⋯ × 𝓕ₖ, e_P(f, g) < δ}`. -/
def compCloseDiffs (P : Measure 𝒳) (φ : (ι → ℝ) → ℝ) (𝓖 : ι → Set (𝒳 → ℝ)) (δ : ℝ) :
    Set (𝒳 → ℝ) :=
  (fun p => (fun x => φ fun l => p.1 l x) - fun x => φ fun l => p.2 l x) '' closeTuples P 𝓖 δ

theorem closeTuples_countable (P : Measure 𝒳) {𝓖 : ι → Set (𝒳 → ℝ)}
    (h : ∀ l, (𝓖 l).Countable) (δ : ℝ) : (closeTuples P 𝓖 δ).Countable :=
  ((countable_univ_pi h).prod (countable_univ_pi h)).mono fun _ hp =>
    Set.mem_prod.2 ⟨hp.1, hp.2.1⟩

theorem compCloseDiffs_countable (P : Measure 𝒳) (φ : (ι → ℝ) → ℝ) {𝓖 : ι → Set (𝒳 → ℝ)}
    (h : ∀ l, (𝓖 l).Countable) (δ : ℝ) : (compCloseDiffs P φ 𝓖 δ).Countable :=
  (closeTuples_countable P h δ).image _

omit [MeasurableSpace 𝒳] in
theorem measurable_wSup_coeff {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable) {n : ℕ} (y : Fin n → 𝒳) :
    Measurable fun ξ : Fin n → ℝ => wSup 𝓗 ξ y := by
  unfold wSup
  exact Measurable.biSup _ hc fun h _ => by fun_prop

/-- **The Gaussianization bound at a fixed sample** (proof of Theorem 2.10.8, vdV&W (2023),
p. 288, inequality (2.10.20), the Slepian step and the limit argument, for countable classes).
Let `𝓖₁, …, 𝓖ₖ` be countable classes of measurable functions, `φ` satisfy (2.10.7) with
constant `K`, and `Nₗ ⊆ 𝓖ₗ` be `δ`-nets in `L₂(P)`. At a sample `y₁, …, yₙ`, let `σ > 0` be
such that `σ²` bounds `K ∑ₗ ∑ᵢ (fₗ − gₗ)²(yᵢ)` for all `f, g` with `e_P(f, g) < 3δ`. Then,
with `Hₙ(f) =
∑ᵢ ξᵢ φ∘f(yᵢ)` and standard normal `ξ`,
`E_ξ sup_{e_P(f, g) < δ} |Hₙ(f) − Hₙ(g)| ≤ C (√K ∑ₗ E_ξ sup_{𝓖ₗ, δ} |∑ᵢ ξᵢ h(yᵢ)| +
(1 + √(log ∏ₗ #Nₗ)) σ)`, with a universal `C`. The first term is the book's
`E_ξ sup_{e_P(f, h) < δ} |Gₙ(f) − Gₙ(h)|` (bounded through the independent blocks of `Gₙ`), the
second its `√(log m) sup_{e_P(f, h) < δ} ‖f − h‖ₙ`. The process is unnormalized (the book
divides by `√n`). -/
theorem exists_lintegral_wSup_compCloseDiffs_le :
    ∃ C : ℝ≥0, ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι] (P : Measure 𝒳)
      (φ : (ι → ℝ) → ℝ) (𝓖 : ι → Set (𝒳 → ℝ)) (K : ℝ), 0 ≤ K → IsLipschitzComp K φ 𝓖 →
      (∀ l, (𝓖 l).Countable) →
      ∀ (δ : ℝ) (N : ι → Finset (𝒳 → ℝ)), 0 < δ →
      (∀ l, (N l : Set (𝒳 → ℝ)) ⊆ 𝓖 l) →
      (∀ l, ∀ f ∈ 𝓖 l, ∃ g ∈ N l, eLpNorm (f - g) 2 P < ENNReal.ofReal δ) →
      ∀ {n : ℕ} (y : Fin n → 𝒳) (σ : ℝ), 0 < σ →
      (∀ f ∈ Set.pi univ 𝓖, ∀ g ∈ Set.pi univ 𝓖,
        (∀ l, eLpNorm (f l - g l) 2 P < ENNReal.ofReal (3 * δ)) →
        K * ∑ l, ∑ i, (f l (y i) - g l (y i)) ^ 2 ≤ σ ^ 2) →
      ∫⁻ ξ, wSup (compCloseDiffs P φ 𝓖 δ) ξ y ∂gaussPi (Fin n) ≤
        C * (ENNReal.ofReal √K * ∑ l, ∫⁻ ξ, wSup (closeDiffs P (𝓖 l) δ) ξ y ∂gaussPi (Fin n) +
          (1 + ENNReal.ofReal √(Real.log ((∏ l, (N l).card : ℕ) : ℝ))) *
            ENNReal.ofReal σ) := by
  obtain ⟨C, hC⟩ := exists_lintegral_sup_pairs_le
  refine ⟨C, fun {𝒳} _ {ι} _ P φ 𝓖 K hK hφ h𝓖c δ N hδ hN hNnet n y σ hσ hσy => ?_⟩
  classical
  set W : ℝ≥0∞ := ENNReal.ofReal √K *
    ∑ l, ∫⁻ ξ, wSup (closeDiffs P (𝓖 l) δ) ξ y ∂gaussPi (Fin n)
  set m : ℕ := ∏ l, (N l).card
  set a : (ι → 𝒳 → ℝ) → Fin n → ℝ := fun f i => φ fun l => f l (y i)
  set b : (ι → 𝒳 → ℝ) → ι × Fin n → ℝ := fun f q => √K * f q.1 (y q.2)
  set cl : ι → (𝒳 → ℝ) → (𝒳 → ℝ) := fun l g =>
    if h : g ∈ 𝓖 l then Classical.choose (hNnet l g h) else g
  have hcl : ∀ l, ∀ g ∈ 𝓖 l, cl l g ∈ N l ∧ eLpNorm (g - cl l g) 2 P < ENNReal.ofReal δ := by
    intro l g hg
    simp only [cl, hg, ↓reduceDIte]
    exact Classical.choose_spec (hNnet l g hg)
  set c : (ι → 𝒳 → ℝ) → (ι → 𝒳 → ℝ) := fun f l => cl l (f l)
  have hcpi : ∀ f ∈ Set.pi univ 𝓖, c f ∈ Set.pi univ 𝓖 := fun f hf l _ =>
    hN l (hcl l _ (hf l (mem_univ l))).1
  have hwSup : ∀ ξ : Fin n → ℝ, wSup (compCloseDiffs P φ 𝓖 δ) ξ y =
      ⨆ p ∈ closeTuples P 𝓖 δ, ENNReal.ofReal |∑ i, a p.1 i * ξ i - ∑ i, a p.2 i * ξ i| := by
    intro ξ
    rw [wSup, compCloseDiffs, iSup_image]
    refine iSup_congr fun p => iSup_congr fun _ => ?_
    rw [Real.enorm_eq_ofReal_abs]
    congr 2
    simp only [a, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]
  simp_rw [hwSup]
  refine lintegral_biSup_le_of_forall_finset _ (closeTuples_countable P h𝓖c δ) _
    (fun p => by fun_prop) fun Pr hPr => ?_
  rcases Pr.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hm : 1 ≤ m := by
    refine Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
    obtain ⟨g, hg, -⟩ := hNnet l _ ((hPr hp₀).1 l (mem_univ l))
    exact Finset.card_ne_zero.2 ⟨g, hg⟩
  set S : Finset (ι → 𝒳 → ℝ) := Pr.image Prod.fst ∪ Pr.image Prod.snd
  have hPrS : ∀ p ∈ Pr, p.1 ∈ S ∧ p.2 ∈ S := fun p hp =>
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  have hSpi : ∀ s ∈ S, s ∈ Set.pi univ 𝓖 := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    exacts [(hPr hp).1, (hPr hp).2.1]
  have hSc : ∀ s ∈ S ∪ S.image c, s ∈ Set.pi univ 𝓖 := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · exact hSpi s hs
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      exact hcpi t (hSpi t ht)
  have hsumLip : ∀ f ∈ Set.pi univ 𝓖, ∀ g ∈ Set.pi univ 𝓖,
      ∑ i, (a f i - a g i) ^ 2 ≤ K * ∑ l, ∑ i, (f l (y i) - g l (y i)) ^ 2 := by
    intro f hf g hg
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hφ f hf g hg (y i)
  have hδ3 : ENNReal.ofReal δ ≤ ENNReal.ofReal (3 * δ) := ENNReal.ofReal_le_ofReal (by linarith)
  have h1 : ∀ s ∈ S, ∑ i, (a s i - a (c s) i) ^ 2 ≤ σ ^ 2 := fun s hs =>
    (hsumLip s (hSpi s hs) (c s) (hcpi s (hSpi s hs))).trans (hσy s (hSpi s hs) (c s)
      (hcpi s (hSpi s hs)) fun l => (hcl l _ (hSpi s hs l (mem_univ l))).2.trans_le hδ3)

  have h2 : ∀ p ∈ Pr, ∑ i, (a (c p.1) i - a (c p.2) i) ^ 2 ≤ σ ^ 2 := by
    intro p hp
    obtain ⟨hp1, hp2, hp12⟩ := hPr hp
    refine (hsumLip _ (hcpi _ hp1) _ (hcpi _ hp2)).trans
      (hσy _ (hcpi _ hp1) _ (hcpi _ hp2) fun l => ?_)

    have e : c p.1 l - c p.2 l = (c p.1 l - p.1 l) + (p.1 l - p.2 l) + (p.2 l - c p.2 l) := by
      abel
    have hA := (hcl l _ (hp1 l (mem_univ l))).2
    have hB := (hcl l _ (hp2 l (mem_univ l))).2
    rw [eLpNorm_sub_comm] at hA
    calc eLpNorm (c p.1 l - c p.2 l) 2 P
        ≤ eLpNorm (c p.1 l - p.1 l) 2 P + eLpNorm (p.1 l - p.2 l) 2 P +
          eLpNorm (p.2 l - c p.2 l) 2 P := by
          rw [e]
          refine (eLpNorm_add_le one_le_two).trans ?_
          gcongr
          exact eLpNorm_add_le one_le_two
      _ < ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hA (hp12 l)) hB
      _ = ENNReal.ofReal (3 * δ) := by
          rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
          ring_nf
  have hbsq : ∀ s t : ι → 𝒳 → ℝ, ∑ q, (b s q - b t q) ^ 2 =
      K * ∑ l, ∑ i, (s l (y i) - t l (y i)) ^ 2 := by
    intro s t
    simp only [b, ← mul_sub, mul_pow, Real.sq_sqrt hK, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hab : ∀ s ∈ S ∪ S.image c, ∀ t ∈ S ∪ S.image c,
      ∑ i, (a s i - a t i) ^ 2 ≤ ∑ q, (b s q - b t q) ^ 2 := fun s hs t ht => by
    rw [hbsq]; exact hsumLip s (hSc s hs) t (hSc t ht)
  have hGm : ∀ l, Measurable fun ξ : Fin n → ℝ => wSup (closeDiffs P (𝓖 l) δ) ξ y := fun l =>
    measurable_wSup_coeff (closeDiffs_countable P (h𝓖c l) δ) y
  have hW : ∀ j ∈ S.image c, ∫⁻ η, (S.filter (c · = j)).sup (fun s =>
      ENNReal.ofReal |∑ q, b s q * η q - ∑ q, b j q * η q|) ∂gaussPi (ι × Fin n) ≤ W := by
    intro j hj
    have hpt : ∀ η : ι × Fin n → ℝ, (S.filter (c · = j)).sup (fun s =>
        ENNReal.ofReal |∑ q, b s q * η q - ∑ q, b j q * η q|) ≤
        ENNReal.ofReal √K * ∑ l, wSup (closeDiffs P (𝓖 l) δ) (fun i => η (l, i)) y := by
      intro η
      refine Finset.sup_le fun s hs => ?_
      obtain ⟨hsS, rfl⟩ := Finset.mem_filter.1 hs
      have hspi := hSpi s hsS
      have e : ∑ q, b s q * η q - ∑ q, b (c s) q * η q =
          √K * ∑ l, ∑ i, η (l, i) * (s l - c s l) (y i) := by
        rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [b, Pi.sub_apply]
        ring
      rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg K), ENNReal.ofReal_mul (Real.sqrt_nonneg K)]
      gcongr
      refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun l _ => abs_nonneg _]
      refine Finset.sum_le_sum fun l _ => ?_
      have hmem : s l - c s l ∈ closeDiffs P (𝓖 l) δ :=
        ⟨(s l, c s l), ⟨hspi l (mem_univ l), hcpi s hspi l (mem_univ l),
          (hcl l _ (hspi l (mem_univ l))).2⟩, rfl⟩
      refine le_trans ?_ (le_iSup₂_of_le (s l - c s l) hmem le_rfl)
      rw [Real.enorm_eq_ofReal_abs]
    calc _ ≤ ∫⁻ η, ENNReal.ofReal √K * ∑ l, wSup (closeDiffs P (𝓖 l) δ) (fun i => η (l, i)) y
          ∂gaussPi (ι × Fin n) := lintegral_mono hpt
      _ = ENNReal.ofReal √K * ∑ l, ∫⁻ η, wSup (closeDiffs P (𝓖 l) δ) (fun i => η (l, i)) y
          ∂gaussPi (ι × Fin n) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum _ fun l _ => by
              exact (hGm l).comp (measurePreserving_gaussPi_slice l).measurable]
      _ = W := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          exact (measurePreserving_gaussPi_slice l).lintegral_comp (hGm l)
  have hcard : (S.image c).card ≤ m := by
    refine (Finset.card_le_card (t := Fintype.piFinset N) ?_).trans
      (Fintype.card_piFinset N).le
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    exact Fintype.mem_piFinset.2 fun l => (hcl l _ (hSpi s hs l (mem_univ l))).1
  exact hC Pr S c a b σ W m hσ hm hPrS h1 h2 hab hW hcard

end Conditional
/-! ### From the empirical process to the Gaussian multiplier process -/

section Transfer

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓗 : Set (𝒳 → ℝ)}

/-- `E|ξ|` for a standard normal `ξ`, in `[0, ∞]` (it equals `√(2/π)`; only
`0 < E|ξ| < ∞` is used). -/
noncomputable def gaussAbsMean : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1

theorem gaussAbsMean_ne_zero : gaussAbsMean ≠ 0 := by
  intro h
  rw [gaussAbsMean] at h
  replace h := (lintegral_eq_zero_iff (f := fun x : ℝ => ‖x‖ₑ) (by fun_prop)).1 h
  have h0 : (gaussianReal 0 1) {(0 : ℝ)} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  have h1 : (gaussianReal 0 1) {(0 : ℝ)}ᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
    simpa [enorm_eq_zero] using hx
  have := measure_union_le (μ := gaussianReal 0 1) {(0 : ℝ)} {(0 : ℝ)}ᶜ
  rw [union_compl_self, measure_univ, h0, h1, add_zero] at this
  exact one_ne_zero (le_antisymm this zero_le)

theorem gaussAbsMean_ne_top : gaussAbsMean ≠ ⊤ :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).hasFiniteIntegral.ne

theorem integrable_id_gaussianReal : Integrable id (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

theorem gaussianReal_map_neg_zero : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
  simpa using gaussianReal_map_neg (μ := 0) (v := 1)

/-- The two encodings of the symmetrized empirical process agree:
`E‖ℙₙ°‖_𝓗 = n⁻¹ E‖∑ᵢ εᵢ Zᵢ‖_𝓗` (`symmetrizedSup` against `radMean`). -/
theorem lintegral_symmetrizedSup_eq (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) (n : ℕ) :
    ∫⁻ q, symmetrizedSup 𝓗 n q
        ∂((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * radMean P 𝓗 n := by
  have hpt : ∀ q : (Fin n → 𝒳) × (Fin n → Bool), symmetrizedSup 𝓗 n q =
      ENNReal.ofReal ((n : ℝ)⁻¹) * wSup 𝓗 (fun i => boolSign (q.2 i)) q.1 := by
    intro q
    rw [symmetrizedSup, wSup, ENNReal.mul_iSup]
    refine iSup_congr fun h => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ => ?_
    rw [enorm_mul, Real.enorm_of_nonneg (by positivity)]
  have hJ : Measurable fun q : (Fin n → 𝒳) × (Fin n → Bool) =>
      wSup 𝓗 (fun i => boolSign (q.2 i)) q.1 :=
    measurable_wSup hc hm (fun i => boolSign_measurable.comp
      ((measurable_pi_apply i).comp measurable_snd))
      (fun i => (measurable_pi_apply i).comp measurable_fst)
  simp_rw [hpt]
  rw [lintegral_const_mul _ hJ, lintegral_prod _ hJ.aemeasurable]
  rw [lintegral_lintegral_swap (f := fun (x : Fin n → 𝒳) (e : Fin n → Bool) =>
    wSup 𝓗 (fun i => boolSign (e i)) x) hJ.aemeasurable, radMean,
    signedMean_eq_lintegral hc hm, rademacherMeasure_eq_pi]
  simp only [one_mul]
  rfl

/-- **From the empirical process to the Gaussian multiplier process, in mean** (the transfer
step at the end of the proof of Theorem 2.10.8, vdV&W (2023), p. 289, here by symmetrization,
Lemma 2.3.1, and the left multiplier inequality of Lemma 2.9.1 with standard normal
multipliers, instead of Theorem 2.9.2): for a countable class of measurable integrable
functions, `E‖ℙₙ − P‖_𝓗 ≤ 2 (E|ξ|)⁻¹ n⁻¹ E_X E_ξ ‖∑ᵢ ξᵢ δ_{Xᵢ}‖_𝓗`. -/
theorem lintegral_empiricalSup_le_gauss (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (hi : ∀ h ∈ 𝓗, Integrable h P) (n : ℕ) :
    ∫⁻ y, empiricalSup P 𝓗 n y ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * gaussAbsMean⁻¹ * (ENNReal.ofReal ((n : ℝ)⁻¹) *
        ∫⁻ y, ∫⁻ ξ, wSup 𝓗 ξ y ∂gaussPi (Fin n) ∂(Measure.pi fun _ : Fin n => P)) := by
  set Pn := Measure.pi fun _ : Fin n => P
  have hrad : radMean P 𝓗 n ≤ gaussAbsMean⁻¹ *
      ∫⁻ ξ, weightedMean P 𝓗 ξ ∂gaussPi (Fin n) := by
    have h := lintegral_enorm_mul_radMean_le (P := P) hc hm (gaussianReal 0 1)
      integrable_id_gaussianReal n
    rw [← lintegral_weightedMean_eq hc hm gaussianReal_map_neg_zero n] at h
    calc radMean P 𝓗 n = gaussAbsMean⁻¹ * (gaussAbsMean * radMean P 𝓗 n) :=
          (ENNReal.inv_mul_cancel_left gaussAbsMean_ne_zero gaussAbsMean_ne_top).symm
      _ ≤ _ := by gcongr; exact h
  have hswap : ∫⁻ ξ, weightedMean P 𝓗 ξ ∂gaussPi (Fin n) =
      ∫⁻ y, ∫⁻ ξ, wSup 𝓗 ξ y ∂gaussPi (Fin n) ∂Pn := by
    have hW : Measurable fun q : (Fin n → ℝ) × (Fin n → 𝒳) => wSup 𝓗 q.1 q.2 :=
      measurable_wSup hc hm (fun i => (measurable_pi_apply i).comp measurable_fst)
        (fun i => (measurable_pi_apply i).comp measurable_snd)
    simp only [weightedMean]
    exact lintegral_lintegral_swap hW.aemeasurable
  calc ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn
      ≤ outerLIntegral Pn (empiricalSup P 𝓗 n) := lintegral_le_outerLIntegral _ _
    _ ≤ 2 * outerLIntegral (Pn.prod (rademacherMeasure n)) (symmetrizedSup 𝓗 n) :=
        outerLIntegral_empiricalSup_le (P := P) hm hi n
    _ = 2 * (ENNReal.ofReal ((n : ℝ)⁻¹) * radMean P 𝓗 n) := by
        rw [outerLIntegral_of_measurable (measurable_symmetrizedSup hc hm n),
          lintegral_symmetrizedSup_eq hc hm n]
    _ ≤ 2 * (ENNReal.ofReal ((n : ℝ)⁻¹) * (gaussAbsMean⁻¹ *
          ∫⁻ ξ, weightedMean P 𝓗 ξ ∂gaussPi (Fin n))) := by gcongr
    _ = _ := by rw [hswap]; ring

end Transfer

/-! ### The bound at a fixed sample in terms of the squared-difference deviations -/

section SampleBound

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
/-- `∑ᵢ (f(yᵢ) − g(yᵢ))² ≤ n t²` when the sample vectors are within `t`. -/
theorem sum_sq_le_of_edist_evalVec {n : ℕ} (y : Fin n → 𝒳) (f g : 𝒳 → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (h : edist (evalVec y f) (evalVec y g) ≤ ENNReal.ofReal t) :
    ∑ i, (f (y i) - g (y i)) ^ 2 ≤ n * t ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hd : dist (evalVec y f) (evalVec y g) ≤ t := (edist_le_ofReal ht).1 h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : dist (evalVec y f) (evalVec y g) ^ 2 = (n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalVec_apply, evalVec_apply, Real.dist_eq, sq_abs, ← mul_sub, mul_pow, inv_pow,
      Real.sq_sqrt hn'.le]
  have h2 : dist (evalVec y f) (evalVec y g) ^ 2 ≤ t ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  rw [hsq, inv_mul_le_iff₀ hn'] at h2
  exact h2

variable {ι : Type*} [Fintype ι]

/-- **The Gaussianization bound at a fixed sample, with the deviations of the squared
differences** (proof of Theorem 2.10.8, vdV&W (2023), p. 288): the bound of
`exists_lintegral_wSup_compCloseDiffs_le` with `σ` replaced by
`√n (√K ∑ₗ (3δ + (Dₗ/δ + δ)/2) + δ)`, `Dₗ = sup_{f, g ∈ 𝓖ₗ} |ℙₙ(f − g)² − P(f − g)²|`
(`sqDev`), which bounds `sup_{e_P(f, g) < 3δ} (K ∑ₗ ∑ᵢ (fₗ − gₗ)²(yᵢ))^{1/2}` since
`‖h‖ₙ ≤ ‖h‖_{P,2} + Dₗ^{1/2}` and `D^{1/2} ≤ (D/δ + δ)/2`. Here `K > 0` (replace `K` by `K + 1`
otherwise). -/
theorem exists_lintegral_wSup_compCloseDiffs_le_sqDev :
    ∃ C : ℝ≥0, ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι] (P : Measure 𝒳)
      [IsProbabilityMeasure P] (φ : (ι → ℝ) → ℝ) (𝓖 : ι → Set (𝒳 → ℝ)) (K : ℝ), 0 < K →
      IsLipschitzComp K φ 𝓖 → (∀ l, (𝓖 l).Countable) → (∀ l, ∀ f ∈ 𝓖 l, MemLp f 2 P) →
      ∀ (δ : ℝ) (N : ι → Finset (𝒳 → ℝ)), 0 < δ →
      (∀ l, (N l : Set (𝒳 → ℝ)) ⊆ 𝓖 l) →
      (∀ l, ∀ f ∈ 𝓖 l, ∃ g ∈ N l, eLpNorm (f - g) 2 P < ENNReal.ofReal δ) →
      ∀ {n : ℕ} (y : Fin n → 𝒳), 0 < n →
      ∫⁻ ξ, wSup (compCloseDiffs P φ 𝓖 δ) ξ y ∂gaussPi (Fin n) ≤
        C * (ENNReal.ofReal √K * ∑ l, ∫⁻ ξ, wSup (closeDiffs P (𝓖 l) δ) ξ y ∂gaussPi (Fin n) +
          (1 + ENNReal.ofReal √(Real.log ((∏ l, (N l).card : ℕ) : ℝ))) *
            (ENNReal.ofReal √n * (ENNReal.ofReal √K * ∑ l, (ENNReal.ofReal (3 * δ) +
              (sqDev P (𝓖 l) y / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
              ENNReal.ofReal δ))) := by
  obtain ⟨C₀, hC₀⟩ := exists_lintegral_wSup_compCloseDiffs_le
  refine ⟨C₀ + 1, fun {𝒳} _ {ι} _ P _ φ 𝓖 K hK hφ h𝓖c h2 δ N hδ hN hNnet n y hn => ?_⟩
  set L : ℝ≥0∞ := ENNReal.ofReal √(Real.log ((∏ l, (N l).card : ℕ) : ℝ))
  set W : ℝ≥0∞ := ∑ l, ∫⁻ ξ, wSup (closeDiffs P (𝓖 l) δ) ξ y ∂gaussPi (Fin n)
  set τ : ι → ℝ≥0∞ := fun l =>
    ENNReal.ofReal (3 * δ) + (sqDev P (𝓖 l) y / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2
  have hC0 : ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have hsK : ENNReal.ofReal √K ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact Real.sqrt_pos.2 hK
  have hsn : ENNReal.ofReal √n ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  by_cases hfin : ∀ l, τ l ≠ ⊤
  swap
  · simp only [not_forall, not_not] at hfin
    obtain ⟨l, hl⟩ := hfin
    have hsum : ∑ l, τ l = ⊤ := ENNReal.sum_eq_top.2 ⟨l, Finset.mem_univ l, hl⟩
    have : ENNReal.ofReal √K * ∑ l, τ l + ENNReal.ofReal δ = ⊤ := by
      rw [hsum, ENNReal.mul_top hsK, top_add]
    refine le_of_le_of_eq le_top ?_
    rw [this, ENNReal.mul_top hsn, ENNReal.mul_top (by simp), add_top, ENNReal.mul_top hC0]
  set t : ι → ℝ := fun l => (τ l).toReal
  have ht0 : ∀ l, 0 ≤ t l := fun l => ENNReal.toReal_nonneg
  have hτt : ∀ l, τ l = ENNReal.ofReal (t l) := fun l => (ENNReal.ofReal_toReal (hfin l)).symm
  set σ : ℝ := √n * (√K * ∑ l, t l + δ)
  have hσ : 0 < σ := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
    (by have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => ht0 l; positivity)
  have hσy : ∀ f ∈ Set.pi univ 𝓖, ∀ g ∈ Set.pi univ 𝓖,
      (∀ l, eLpNorm (f l - g l) 2 P < ENNReal.ofReal (3 * δ)) →
      K * ∑ l, ∑ i, (f l (y i) - g l (y i)) ^ 2 ≤ σ ^ 2 := by
    intro f hf g hg hfg
    have hl : ∀ l, ∑ i, (f l (y i) - g l (y i)) ^ 2 ≤ n * t l ^ 2 := by
      intro l
      have hfl := hf l (mem_univ l)
      have hgl := hg l (mem_univ l)
      refine sum_sq_le_of_edist_evalVec y _ _ (ht0 l) ?_
      refine (edist_evalVec_le_of_eLpNorm_lt y ((h2 l _ hfl).sub (h2 l _ hgl))
        (by positivity) (hfg l)).trans ?_
      rw [← hτt l]
      refine add_le_add le_rfl ?_
      refine (ENNReal.rpow_le_rpow ?_ (by norm_num)).trans (ennreal_rpow_half_le _ hδ)
      exact le_iSup₂_of_le (f l) hfl (le_iSup₂_of_le (g l) hgl le_rfl)
    have hS : ∑ l, t l ^ 2 ≤ (∑ l, t l) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun l _ => ht0 l
    have hT0 : 0 ≤ ∑ l, t l := Finset.sum_nonneg fun l _ => ht0 l
    calc K * ∑ l, ∑ i, (f l (y i) - g l (y i)) ^ 2 ≤ K * ∑ l, ((n : ℝ) * t l ^ 2) := by
          gcongr with l; exact hl l
      _ = n * (K * ∑ l, t l ^ 2) := by rw [← Finset.mul_sum]; ring
      _ ≤ n * (K * (∑ l, t l) ^ 2) := by gcongr
      _ ≤ n * (√K * ∑ l, t l + δ) ^ 2 := by
          gcongr
          have e : (√K * ∑ l, t l) ^ 2 = K * (∑ l, t l) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hK.le]
          nlinarith [mul_nonneg (Real.sqrt_nonneg K) hT0, e]
      _ = σ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hσe : ENNReal.ofReal σ = ENNReal.ofReal √n *
      (ENNReal.ofReal √K * ∑ l, τ l + ENNReal.ofReal δ) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_add (by positivity) hδ.le,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_sum_of_nonneg fun l _ => ht0 l]
    simp only [hτt]
  refine (hC₀ P φ 𝓖 K hK.le hφ h𝓖c δ N hδ hN hNnet y σ hσ hσy).trans ?_
  rw [hσe]
  gcongr
  exact le_self_add

end SampleBound

/-! ### Theorem 2.10.8: asymptotic equicontinuity of `f ↦ 𝔾ₙ(φ∘f)` -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]

/-- **Asymptotic equicontinuity in mean of the Gaussian multiplier process** of a class `𝓖`:
`lim_{δ ↓ 0} limsup_n n^{-1/2} E_X E_ξ sup_{f, g ∈ 𝓖, ‖f − g‖_{P,2} < δ} |∑ᵢ ξᵢ (f − g)(Xᵢ)| = 0`
(equivalently the `∀ ε ∃ δ` form below, since the quantity is monotone in `δ` by
`closeDiffs_mono`) for i.i.d. standard normal `ξᵢ` independent of the sample (the property of
the processes `Gₙ`
used in the proof of Theorem 2.10.8, vdV&W (2023), p. 288, with the uncentred multiplier
process `Zₙ = n^{-1/2} ∑ ξᵢ δ_{Xᵢ}` of p. 285; the book obtains it from Theorem 2.9.2 and
Problem 2.1.2). -/
def IsGaussMultEquicontinuous (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    (ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ ξ, weightedMean P (closeDiffs P 𝓖 δ) ξ ∂gaussPi (Fin n) ≤
      ENNReal.ofReal ε

/-- **The squared differences form a Glivenko–Cantelli class in mean**:
`E sup_{f, g ∈ 𝓖} |ℙₙ(f − g)² − P(f − g)²| → 0`. This is the conclusion of Lemma 2.10.16
(vdV&W (2023), p. 286, "in mean" under `P* F² < ∞`) for the class `𝓖 − 𝓖`, as used in the proof
of Theorem 2.10.8 (p. 288). -/
def IsSqDevGCMean (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) : Prop :=
  Tendsto (fun n : ℕ => ∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0)

/-- **Small `L₂(P)` entropy**: `δ √(log N(δ, 𝓖, L₂(P))) → 0` as `δ ↓ 0`, with nets inside `𝓖`;
the second assertion of Lemma 2.10.17 (vdV&W (2023), p. 286). -/
def HasSmallL2Entropy (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∃ N : Finset (𝒳 → ℝ), (N : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      (∀ f ∈ 𝓖, ∃ g ∈ N, eLpNorm (f - g) 2 P < ENNReal.ofReal δ) ∧
      δ * √(Real.log N.card) ≤ ε

theorem closeDiffs_mono (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) {δ δ' : ℝ} (h : δ ≤ δ') :
    closeDiffs P 𝓖 δ ⊆ closeDiffs P 𝓖 δ' :=
  image_mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans_le (ENNReal.ofReal_le_ofReal h)⟩

theorem weightedMean_mono_class (P : Measure 𝒳) {𝓗 𝓗' : Set (𝒳 → ℝ)} (h : 𝓗 ⊆ 𝓗') {n : ℕ}
    (w : Fin n → ℝ) : weightedMean P 𝓗 w ≤ weightedMean P 𝓗' w :=
  lintegral_mono fun _ => biSup_mono h

theorem exists_pos_le_forall_lt (d : ι → ℝ) (hd : ∀ l, 0 < d l) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ l, δ < d l := by
  set s : ℝ := ∑ l, 1 / d l
  have hs : 0 ≤ s := Finset.sum_nonneg fun l _ => (one_div_pos.2 (hd l)).le
  set a : ℝ := 1 / (1 + s)
  have ha : 0 < a := one_div_pos.2 (by linarith)
  have had : ∀ l, a ≤ d l := fun l => by
    have h1 : 1 / d l ≤ 1 + s := by
      have := Finset.single_le_sum (f := fun j => 1 / d j)
        (fun j _ => (one_div_pos.2 (hd j)).le) (Finset.mem_univ l)
      linarith
    exact (one_div_le (by linarith) (hd l)).2 h1
  refine ⟨min ε a / 2, by positivity, ?_, fun l => ?_⟩
  · linarith [min_le_left ε a, lt_min hε ha]
  · have := min_le_right ε a
    have := had l
    linarith [lt_min hε ha]

omit [Fintype ι] in
theorem sqrt_log_prod_le (s : Finset ι) (a : ι → ℕ) (ha : ∀ i, 1 ≤ a i) :
    √(Real.log ((∏ i ∈ s, a i : ℕ) : ℝ)) ≤ ∑ i ∈ s, √(Real.log (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_mul]
    exact (LipschitzDonsker.sqrt_log_mul_le (ha i) (Finset.one_le_prod fun j _ => ha j)).trans
      (add_le_add le_rfl ih)

omit [MeasurableSpace 𝒳] in
/-- (2.10.7) with constant `K` gives (2.10.7) with any larger constant. -/
theorem isLipschitzComp_mono {K K' : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)}
    (h : IsLipschitzComp K φ 𝓖) (hKK' : K ≤ K') : IsLipschitzComp K' φ 𝓖 :=
  fun f hf g hg x => (h f hf g hg x).trans
    (mul_le_mul_of_nonneg_right hKK' (Finset.sum_nonneg fun _ _ => sq_nonneg _))

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284), the asymptotic equicontinuity of `f ↦ 𝔾ₙ(φ∘f)`**,
in the library's general form for countable classes (proof pp. 287–289). Let `𝓖₁, …, 𝓖ₖ` be
countable classes of measurable square-integrable functions, `φ` measurable with (2.10.7) for a
constant `K`, and `φ∘f₀ ∈ L₂(P)` for one `f₀ ∈ 𝓖₁ × ⋯ × 𝓖ₖ`. Suppose that each `𝓖ₗ`
* has an asymptotically equicontinuous Gaussian multiplier process in mean
  (`IsGaussMultEquicontinuous`; the book: Theorem 2.9.2 and Problem 2.1.2),
* has squared differences that are Glivenko–Cantelli in mean (`IsSqDevGCMean`; the book:
  Lemma 2.10.16 for `𝓖ₗ − 𝓖ₗ`, via Theorem 2.10.3), and
* has small `L₂(P)` entropy (`HasSmallL2Entropy`; the book: Lemma 2.10.17).
Then `f ↦ 𝔾ₙ(φ∘f)` is asymptotically equicontinuous for the product `L₂(P)` metric
(`IsCompEquicontinuous`), so `φ∘𝓖` is Donsker by `IsCompEquicontinuous.isDonsker`.

Proof (the book's Gaussianization, in mean): symmetrization (Lemma 2.3.1) and the multiplier
inequality of Lemma 2.9.1 bound `E ‖𝔾ₙ‖` over `{φ∘f − φ∘g : e_P(f, g) < δ}` by the
conditional Gaussian process `Hₙ`; at each sample, (2.10.20), Slepian's lemma and a partition
into the cells of `δ`-nets give `exists_lintegral_wSup_compCloseDiffs_le_sqDev`; the three
hypotheses make the three resulting terms small (`n → ∞` after `δ ↓ 0`), and Markov's inequality
concludes. -/
theorem isCompEquicontinuous_of_gaussian {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)}
    (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) (h2 : ∀ l, ∀ f ∈ 𝓖 l, MemLp f 2 P)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P)
    (hA : ∀ l, IsGaussMultEquicontinuous P (𝓖 l)) (hB : ∀ l, IsSqDevGCMean P (𝓖 l))
    (hC : ∀ l, HasSmallL2Entropy P (𝓖 l)) : IsCompEquicontinuous P φ 𝓖 := by
  intro x hx η hη
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n => hηt ▸ le_top⟩
  -- a positive Lipschitz constant
  set K' : ℝ := max K 0 + 1
  have hK' : 0 < K' := by positivity
  have hφ' : IsLipschitzComp K' φ 𝓖 := isLipschitzComp_mono hφ (by linarith [le_max_left K 0])
  obtain ⟨C, hC'⟩ := exists_lintegral_wSup_compCloseDiffs_le_sqDev
  set Q : ℝ≥0∞ := (ENNReal.ofReal x)⁻¹ * (2 * gaussAbsMean⁻¹ * C)
  have hQ : Q ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx).ne')
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.inv_ne_top.2 gaussAbsMean_ne_zero)) ENNReal.coe_ne_top)
  set k : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  set sK : ℝ≥0∞ := ENNReal.ofReal √K'
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  have hofReal0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  -- the choice of `ε₁` (multiplier term) and `ε₂` (entropy term)
  have h1 : Tendsto (fun ε : ℝ => Q * (sK * (k * ENNReal.ofReal ε))) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := Q) (ENNReal.Tendsto.const_mul (a := sK)
      (ENNReal.Tendsto.const_mul (a := k) hofReal0 (Or.inr (ENNReal.natCast_ne_top _)))
      (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hQ)
    simpa using this
  obtain ⟨ε₁, hε₁η, hε₁⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h1) (η / 3) hη3).and self_mem_nhdsWithin).exists
  have hε₁0 : 0 < ε₁ := hε₁
  have h2' : Tendsto (fun ε : ℝ => Q * ((4 * k * sK + 1) * (2 * ENNReal.ofReal ε))) (𝓝[>] 0)
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := Q) (ENNReal.Tendsto.const_mul
      (a := 4 * k * sK + 1) (ENNReal.Tendsto.const_mul (a := 2) hofReal0
        (Or.inr ENNReal.ofNat_ne_top))
      (Or.inr (by finiteness))) (Or.inr hQ)
    simpa using this
  obtain ⟨ε₂, hε₂η, hε₂⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h2') (η / 3) hη3).and self_mem_nhdsWithin).exists
  have hε₂0 : 0 < ε₂ := hε₂
  -- the choice of `δ` and of the nets
  choose δA hδA hevA using fun l => hA l ε₁ hε₁0
  have hk1 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  choose δC hδC hnetC using fun l => hC l (ε₂ / (Fintype.card ι + 1)) (div_pos hε₂0 hk1)
  obtain ⟨δ, hδ, hδε₂, hδd⟩ := exists_pos_le_forall_lt (fun l => min (δA l) (δC l))
    (fun l => lt_min (hδA l) (hδC l)) hε₂0
  choose N hN hNnet hNent using fun l => hnetC l δ hδ ((hδd l).trans_le (min_le_right _ _))
  refine ⟨δ, hδ, ?_⟩
  -- notation for the bound
  set L : ℝ≥0∞ := ENNReal.ofReal √(Real.log ((∏ l, (N l).card : ℕ) : ℝ))
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (3 * δ) + ENNReal.ofReal δ / 2
  set c₁ : ℝ≥0∞ := (ENNReal.ofReal δ)⁻¹ / 2
  set ED : ι → ℕ → ℝ≥0∞ := fun l n => ∫⁻ y, sqDev P (𝓖 l) y ∂(Measure.pi fun _ : Fin n => P)
  set EW : ι → ℕ → ℝ≥0∞ := fun l n =>
    ∫⁻ ξ, weightedMean P (closeDiffs P (𝓖 l) δ) ξ ∂gaussPi (Fin n)
  have hLt : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc₁ : c₁ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.inv_ne_top.2
    (ENNReal.ofReal_pos.2 hδ).ne') two_ne_zero
  -- the third term tends to zero
  have h3 : Tendsto (fun n => Q * ((1 + L) * (sK * ∑ l, c₁ * ED l n))) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => ∑ l, c₁ * ED l n) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset ι) fun l _ =>
        ENNReal.Tendsto.const_mul (a := c₁) (hB l) (Or.inr hc₁)
      simpa using this
    have := ENNReal.Tendsto.const_mul (a := Q) (ENNReal.Tendsto.const_mul (a := 1 + L)
      (ENNReal.Tendsto.const_mul (a := sK) hs (Or.inr ENNReal.ofReal_ne_top))
      (Or.inr (by finiteness))) (Or.inr hQ)
    simpa using this
  filter_upwards [eventually_all.2 hevA, (ENNReal.tendsto_nhds_zero.1 h3) (η / 3) hη3,
    eventually_gt_atTop 0] with n hnA hn3 hn
  -- the classes and the sample space
  set Pn := Measure.pi fun _ : Fin n => P
  set 𝓗 := compCloseDiffs P φ 𝓖 δ
  have hφL2 : ∀ f ∈ Set.pi univ 𝓖, MemLp (fun x => φ fun l => f l x) 2 P := fun f hf =>
    hφ.memLp hφm hm h2 hf₀ h0 _ ⟨f, hf, rfl⟩
  have hφmeas : ∀ f ∈ Set.pi univ 𝓖, Measurable fun x => φ fun l => f l x := fun f hf =>
    hφm.comp (measurable_pi_iff.2 fun l => hm l _ (hf l (mem_univ l)))
  have h𝓗c : 𝓗.Countable := compCloseDiffs_countable P φ h𝓖c δ
  have h𝓗m : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hφmeas _ hp.1).sub (hφmeas _ hp.2.1)
  have h𝓗i : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((hφL2 _ hp.1).sub (hφL2 _ hp.2.1)).integrable one_le_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A : Set (Fin n → 𝒳) := {y | ENNReal.ofReal x < ENNReal.ofReal √n * empiricalSup P 𝓗 n y}
  -- Step 1: reduction to the product space
  have hstep1 : canonLaw P {ω | ∃ f ∈ Set.pi univ 𝓖, ∃ g ∈ Set.pi univ 𝓖,
      (∀ i, eLpNorm (f i - g i) 2 P < ENNReal.ofReal δ) ∧
      x < |empProc P (fun z => φ fun i => f i z) (fun i : Fin n => canonSample i ω) -
        empProc P (fun z => φ fun i => g i z) (fun i : Fin n => canonSample i ω)|} ≤ Pn A := by
    have hle := measure_sample_preimage_le (canonLaw P) canonSample measurable_canonSample
      (iIndepFun_canonSample P) (identDistrib_canonSample P) n A
    rw [map_canonSample P 0] at hle
    refine le_trans (measure_mono ?_) hle
    rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
    set y : Fin n → 𝒳 := fun i => canonSample i ω
    set h : 𝒳 → ℝ := (fun z => φ fun i => f i z) - fun z => φ fun i => g i z
    have hh : h ∈ 𝓗 := ⟨(f, g), ⟨hf, hg, hfg⟩, rfl⟩
    rw [← empProc_sub ((hφL2 f hf).integrable one_le_two)
      ((hφL2 g hg).integrable one_le_two)] at hlt
    show ENNReal.ofReal x < ENNReal.ofReal √n * empiricalSup P 𝓗 n y
    have heq : empProc P h y = √n * ((n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P)) := by
      rw [empProc, ← mul_assoc]
      congr 1
      rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hlt)).2 hlt) ?_
    rw [heq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.enorm_eq_ofReal_abs]
    exact mul_le_mul_of_nonneg_left (le_iSup₂_of_le h hh le_rfl) zero_le
  -- Step 2: Markov's inequality
  have hEm : Measurable (empiricalSup P 𝓗 n) := by
    refine Measurable.biSup _ h𝓗c fun h hh => ?_
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ((h𝓗m h hh).comp (measurable_pi_apply i)).sub measurable_const)).enorm
  have hstep2 : Pn A ≤ (ENNReal.ofReal x)⁻¹ *
      (ENNReal.ofReal √n * ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn) := by
    calc Pn A ≤ Pn {y | ENNReal.ofReal x ≤ ENNReal.ofReal √n * empiricalSup P 𝓗 n y} :=
          measure_mono fun y (hy : ENNReal.ofReal x < ENNReal.ofReal √n * empiricalSup P 𝓗 n y) =>
            (le_of_lt hy : ENNReal.ofReal x ≤ _)
      _ ≤ (∫⁻ y, ENNReal.ofReal √n * empiricalSup P 𝓗 n y ∂Pn) / ENNReal.ofReal x :=
          meas_ge_le_lintegral_div (hEm.const_mul _).aemeasurable
            (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
      _ = _ := by
          rw [lintegral_const_mul _ hEm, div_eq_mul_inv, mul_comm]
  -- Step 3: the per-sample Gaussian bound, integrated
  have hWm : ∀ l, Measurable fun y : Fin n → 𝒳 =>
      ∫⁻ ξ, wSup (closeDiffs P (𝓖 l) δ) ξ y ∂gaussPi (Fin n) := by
    intro l
    have hc := closeDiffs_countable P (h𝓖c l) δ
    have hcm : ∀ h ∈ closeDiffs P (𝓖 l) δ, Measurable h := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hm l _ hp.1).sub (hm l _ hp.2.1)
    exact (measurable_wSup (Ω := (Fin n → 𝒳) × (Fin n → ℝ)) hc hcm
      (fun i => (measurable_pi_apply i).comp measurable_snd)
      (fun i => (measurable_pi_apply i).comp measurable_fst)).lintegral_prod_right'
  have hEW : ∀ l, ∫⁻ y, ∫⁻ ξ, wSup (closeDiffs P (𝓖 l) δ) ξ y ∂gaussPi (Fin n) ∂Pn = EW l n := by
    intro l
    have hc := closeDiffs_countable P (h𝓖c l) δ
    have hcm : ∀ h ∈ closeDiffs P (𝓖 l) δ, Measurable h := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hm l _ hp.1).sub (hm l _ hp.2.1)
    have hW : Measurable fun q : (Fin n → ℝ) × (Fin n → 𝒳) => wSup (closeDiffs P (𝓖 l) δ) q.1 q.2 :=
      measurable_wSup hc hcm (fun i => (measurable_pi_apply i).comp measurable_fst)
        (fun i => (measurable_pi_apply i).comp measurable_snd)
    simp only [EW, weightedMean]
    exact (lintegral_lintegral_swap hW.aemeasurable).symm
  have hDm : ∀ l, Measurable fun y : Fin n → 𝒳 => sqDev P (𝓖 l) y := fun l =>
    measurable_sqDev P (h𝓖c l) (hm l) n
  have hτ : ∀ l (y : Fin n → 𝒳), ENNReal.ofReal (3 * δ) +
      (sqDev P (𝓖 l) y / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2 = c₀ + c₁ * sqDev P (𝓖 l) y := by
    intro l y
    simp only [c₀, c₁, div_eq_mul_inv]
    ring
  have hstep3 : ∫⁻ y, ∫⁻ ξ, wSup 𝓗 ξ y ∂gaussPi (Fin n) ∂Pn ≤
      C * (sK * ∑ l, EW l n + (1 + L) * (ENNReal.ofReal √n *
        (sK * ∑ l, (c₀ + c₁ * ED l n) + ENNReal.ofReal δ))) := by
    have hpt := fun y : Fin n → 𝒳 => hC' P φ 𝓖 K' hK' hφ' h𝓖c h2 δ N hδ hN hNnet y hn
    simp only [hτ] at hpt
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    congr 1
    rw [lintegral_add_left ((Finset.measurable_sum _ fun l _ => hWm l).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun l _ => hWm l]
    simp only [hEW]
    congr 1
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun l _ => by exact measurable_const.add ((hDm l).const_mul _)]
    refine congrArg (fun z => (1 + L) * (ENNReal.ofReal √n * (sK * z + ENNReal.ofReal δ)))
      (Finset.sum_congr rfl fun l _ => ?_)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ hc₁]
  -- Step 4: combination
  have hrn : ENNReal.ofReal √n * ENNReal.ofReal ((n : ℝ)⁻¹) = (ENNReal.ofReal √n)⁻¹ := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← div_eq_mul_inv, Real.sqrt_div_self',
      one_div, ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hn')]
  have hrn' : (ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal √n = 1 :=
    ENNReal.inv_mul_cancel (by rw [ENNReal.ofReal_ne_zero_iff]; exact Real.sqrt_pos.2 hn')
      ENNReal.ofReal_ne_top
  set r : ℝ≥0∞ := (ENNReal.ofReal √n)⁻¹
  -- term 1
  have hT1 : Q * (sK * ∑ l, r * EW l n) ≤ η / 3 := by
    refine le_trans ?_ hε₁η
    gcongr
    calc ∑ l, r * EW l n ≤ ∑ _l : ι, ENNReal.ofReal ε₁ := by
          refine Finset.sum_le_sum fun l _ => le_trans ?_ (hnA l)
          gcongr
          exact lintegral_mono fun ξ => weightedMean_mono_class P (closeDiffs_mono P _
            ((hδd l).le.trans (min_le_left _ _))) _
      _ = k * ENNReal.ofReal ε₁ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- term 2
  have hLδ : (1 + L) * ENNReal.ofReal δ ≤ 2 * ENNReal.ofReal ε₂ := by
    have hNc : ∀ l, 1 ≤ (N l).card := fun l => by
      obtain ⟨g, hg, -⟩ := hNnet l _ (hf₀ l (mem_univ l))
      exact Finset.card_pos.2 ⟨g, hg⟩
    have hLog : √(Real.log ((∏ l, (N l).card : ℕ) : ℝ)) * δ ≤ ε₂ := by
      calc √(Real.log ((∏ l, (N l).card : ℕ) : ℝ)) * δ
          ≤ (∑ l, √(Real.log ((N l).card : ℝ))) * δ :=
            mul_le_mul_of_nonneg_right (sqrt_log_prod_le _ _ hNc) hδ.le
        _ = ∑ l, δ * √(Real.log ((N l).card : ℝ)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        _ ≤ ∑ _l : ι, ε₂ / (Fintype.card ι + 1) := Finset.sum_le_sum fun l _ => hNent l
        _ = Fintype.card ι * (ε₂ / (Fintype.card ι + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ε₂ := by
            rw [mul_div_assoc', div_le_iff₀ hk1]
            nlinarith
    rw [add_mul, one_mul, two_mul]
    refine add_le_add (ENNReal.ofReal_le_ofReal hδε₂) ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hLog
  have hc₀ : c₀ ≤ 4 * ENNReal.ofReal δ := by
    have : ENNReal.ofReal δ / 2 ≤ ENNReal.ofReal δ := ENNReal.half_le_self
    calc c₀ ≤ ENNReal.ofReal (3 * δ) + ENNReal.ofReal δ := add_le_add le_rfl this
      _ = 4 * ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
  have hT2 : Q * ((1 + L) * (sK * ∑ _l : ι, c₀ + ENNReal.ofReal δ)) ≤ η / 3 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) hε₂η
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (1 + L) * (sK * (k * c₀) + ENNReal.ofReal δ)
        ≤ (1 + L) * (sK * (k * (4 * ENNReal.ofReal δ)) + ENNReal.ofReal δ) := by gcongr
      _ = (4 * k * sK + 1) * ((1 + L) * ENNReal.ofReal δ) := by ring
      _ ≤ (4 * k * sK + 1) * (2 * ENNReal.ofReal ε₂) := by gcongr
  -- assembling
  calc canonLaw P _ ≤ Pn A := hstep1
    _ ≤ (ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal √n * ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn) := hstep2
    _ ≤ (ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal √n * (2 * gaussAbsMean⁻¹ *
          (ENNReal.ofReal ((n : ℝ)⁻¹) * (C * (sK * ∑ l, EW l n + (1 + L) *
            (ENNReal.ofReal √n * (sK * ∑ l, (c₀ + c₁ * ED l n) + ENNReal.ofReal δ))))))) := by
        gcongr
        exact (lintegral_empiricalSup_le_gauss h𝓗c h𝓗m h𝓗i n).trans (by gcongr)
    _ = Q * (sK * ∑ l, r * EW l n) +
          Q * ((1 + L) * (sK * ∑ _l : ι, c₀ + ENNReal.ofReal δ)) +
          Q * ((1 + L) * (sK * ∑ l, c₁ * ED l n)) := by
        have e1 : ∑ l, (c₀ + c₁ * ED l n) = ∑ _l : ι, c₀ + ∑ l, c₁ * ED l n :=
          Finset.sum_add_distrib
        have e2 : ∑ l, r * EW l n = r * ∑ l, EW l n := (Finset.mul_sum _ _ _).symm
        rw [e1, e2]
        calc _ = (ENNReal.ofReal x)⁻¹ * (2 * gaussAbsMean⁻¹ * C) *
              ((ENNReal.ofReal √n * ENNReal.ofReal ((n : ℝ)⁻¹)) * (sK * ∑ l, EW l n) +
                ((ENNReal.ofReal √n * ENNReal.ofReal ((n : ℝ)⁻¹)) * ENNReal.ofReal √n) *
                  ((1 + L) * (sK * (∑ _l : ι, c₀ + ∑ l, c₁ * ED l n) + ENNReal.ofReal δ))) := by
              ring
          _ = _ := by
              rw [hrn, hrn']
              ring
    _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add hT1 hT2) hn3
    _ = η := ENNReal.add_thirds η

omit [IsProbabilityMeasure P] in
/-- Finite `L₂(P)` nets of a class with small `L₂(P)` entropy. -/
theorem HasSmallL2Entropy.exists_net {𝓖 : Set (𝒳 → ℝ)} (h : HasSmallL2Entropy P 𝓖) {ε : ℝ}
    (hε : 0 < ε) : ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε := by
  obtain ⟨δ₀, hδ₀, hN⟩ := h 1 one_pos
  obtain ⟨N, hNs, hNnet, -⟩ := hN (min ε δ₀ / 2) (by positivity)
    (by linarith [min_le_right ε δ₀, lt_min hε hδ₀])
  refine ⟨N, hNs, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hNnet f hf
  exact ⟨g, hg, hfg.trans_le (ENNReal.ofReal_le_ofReal
    (by linarith [min_le_left ε δ₀, lt_min hε hδ₀]))⟩

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284)** in the library's form for countable classes:
under the hypotheses of `isCompEquicontinuous_of_gaussian` and integrable envelopes `Fₗ` of the
`𝓖ₗ`, the class `φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker. The three hypotheses on the `𝓖ₗ` replace the
book's "`𝓖ₗ` Donsker with `‖P‖_{𝓖ₗ} < ∞`"; since `IsSqDevGCMean` forces
`P sup_{g ∈ 𝓖ₗ} (g − f₀ₗ)² < ∞`, this covers Theorem 2.10.8 only for classes with
square-integrable envelopes (`P Fₗ² < ∞`; see the module docstring). For the same reason the
envelope hypotheses `hFi`, `hF` hold `P`-almost everywhere automatically (with
`|f₀ₗ| + sup_g |g − f₀ₗ|`, measurable as the classes are countable); they are kept because the
assembly theorem `isDonsker_compClass` needs an envelope bound at every point. -/
theorem isDonsker_compClass_of_gaussian {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)}
    (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) (h2 : ∀ l, ∀ f ∈ 𝓖 l, MemLp f 2 P)
    {F : ι → 𝒳 → ℝ} (hFi : ∀ l, Integrable (F l) P) (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P)
    (hA : ∀ l, IsGaussMultEquicontinuous P (𝓖 l)) (hB : ∀ l, IsSqDevGCMean P (𝓖 l))
    (hC : ∀ l, HasSmallL2Entropy P (𝓖 l)) : IsDonsker P (compClass φ 𝓖) :=
  isDonsker_compClass h2 (fun l _ hε => (hC l).exists_net hε) hm hFi hF hφ hφm hf₀ h0
    (isCompEquicontinuous_of_gaussian hφ hφm h𝓖c hm h2 hf₀ h0 hA hB hC)

end Main

/-! ### Non-vacuity -/

section NonVacuity

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- The three hypotheses hold for a singleton class (a satisfiability check only). -/
theorem isGaussMultEquicontinuous_singleton (f : 𝒳 → ℝ) :
    IsGaussMultEquicontinuous P {f} := by
  intro ε hε
  refine ⟨1, one_pos, Eventually.of_forall fun n => le_trans ?_ zero_le⟩
  have : ∀ (ξ : Fin n → ℝ) (y : Fin n → 𝒳), wSup (closeDiffs P {f} 1) ξ y = 0 := by
    intro ξ y
    refine le_antisymm (iSup₂_le fun h hh => ?_) zero_le
    obtain ⟨p, ⟨hp1, hp2, -⟩, rfl⟩ := hh
    rw [Set.mem_singleton_iff] at hp1 hp2
    simp [hp1, hp2]
  simp [weightedMean, this]

omit [IsProbabilityMeasure P] in
theorem isSqDevGCMean_singleton (f : 𝒳 → ℝ) : IsSqDevGCMean P {f} := by
  have : ∀ n (y : Fin n → 𝒳), sqDev P {f} y = 0 := by
    intro n y
    simp [sqDev]
  simp only [IsSqDevGCMean, this, lintegral_zero]
  exact tendsto_const_nhds

omit [IsProbabilityMeasure P] in
theorem hasSmallL2Entropy_singleton (f : 𝒳 → ℝ) : HasSmallL2Entropy P {f} := by
  intro ε hε
  refine ⟨1, one_pos, fun δ hδ _ => ⟨{f}, by simp, fun g hg => ⟨f, by simp, ?_⟩, ?_⟩⟩
  · rw [Set.mem_singleton_iff.1 hg, sub_self, eLpNorm_zero]
    exact ENNReal.ofReal_pos.2 hδ
  · simp [hε.le]

/-- **Non-vacuity of `isCompEquicontinuous_of_gaussian`** for the non-affine `φ = max`: the
hypotheses are jointly satisfiable (here by singleton classes, for which the conclusion is
elementary). -/
example (f g : 𝒳 → ℝ) (hf : Measurable f) (hg : Measurable g) (hf2 : MemLp f 2 P)
    (hg2 : MemLp g 2 P) : IsCompEquicontinuous P (fun a => max (a 0) (a 1)) ![{f}, {g}] := by
  have hm : ∀ l, ∀ h ∈ (![{f}, {g}] : Fin 2 → Set (𝒳 → ℝ)) l, Measurable h := by
    intro l h hh; fin_cases l <;> simp_all
  have h2 : ∀ l, ∀ h ∈ (![{f}, {g}] : Fin 2 → Set (𝒳 → ℝ)) l, MemLp h 2 P := by
    intro l h hh; fin_cases l <;> simp_all
  refine isCompEquicontinuous_of_gaussian (isLipschitzComp_max _)
    ((measurable_pi_apply 0).max (measurable_pi_apply 1)) (fun l => ?_) hm h2
    (f₀ := ![f, g]) (fun l _ => ?_) ?_ (fun l => ?_) (fun l => ?_) (fun l => ?_)
  · fin_cases l <;> simp
  · fin_cases l <;> simp
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (hf2.norm.add hg2.norm).of_le (hf.max hg).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have ha := abs_max_le_max_abs_abs (a := f x) (b := g x)
    have h5 : max |f x| |g x| ≤ |f x| + |g x| :=
      max_le (by linarith [abs_nonneg (g x)]) (by linarith [abs_nonneg (f x)])
    exact (ha.trans h5).trans (le_abs_self _)
  all_goals fin_cases l
  all_goals first
    | exact isGaussMultEquicontinuous_singleton _
    | exact isSqDevGCMean_singleton _
    | exact hasSmallL2Entropy_singleton _

end NonVacuity
end LipschitzTheorem
end EmpiricalProcess
