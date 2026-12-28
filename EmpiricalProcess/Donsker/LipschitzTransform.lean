/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Donsker.Permanence
import EmpiricalProcess.Donsker.IndependentProcesses

/-!
# Lipschitz transformations of Donsker classes

van der Vaart and Wellner (2023), §2.10.3, pp. 284–289: Theorem 2.10.8 (permanence of the
Donsker property under Lipschitz transformations), Corollary 2.10.15 and Examples 2.10.9–2.10.12.

For classes `𝓕₁, …, 𝓕ₖ` (indexed by a finite type `ι`) and `φ : ℝ^ι → ℝ`, the class
`φ ∘ (𝓕₁, …, 𝓕ₖ)` is `compClass φ 𝓕` (`EmpiricalProcess.Donsker.Permanence`). The book's
condition (2.10.7), `|φ∘f(x) − φ∘g(x)|² ≤ ∑ₗ (fₗ(x) − gₗ(x))²` on `𝓕₁ × ⋯ × 𝓕ₖ`, is generalised
to `IsLipschitzComp K φ 𝓕`, with a constant `K` (the book: `K = 1`; any Lipschitz `φ` with
Euclidean constant `L` has `K = L²`, so no rescaling of `φ` is needed for the examples).

## Structure of the proof and what is formalized

The book's proof (pp. 287–289) has two parts.

1. *Gaussianization* (pp. 287–288): with Gaussian multipliers `ξᵢ`, the conditional Gaussian
   process `Hₙ(f) = n^{-1/2} ∑ ξᵢ φ∘f(Xᵢ)` is compared, on each cell `𝓗ⱼ` of a partition of
   `𝓕₁ × ⋯ × 𝓕ₖ` of product-`L₂(P)` diameter `< δ`, to `Gₙ(f) = ∑ₗ n^{-1/2} ∑ ξₗᵢ fₗ(Xᵢ)` by
   Slepian's lemma A.2.5; the maximum over the cells is controlled by Lemma 2.10.18 (Borell's
   inequality A.2.1), Lemma 2.10.16 (squares of Donsker classes are Glivenko–Cantelli) and
   Lemma 2.10.17 (Sudakov's inequality A.2.6); the multiplier theorems (Theorems 2.9.2, 2.9.6)
   and separable versions (Theorem 2.3.15) transfer the result to `𝔾ₙ`. The output is that `𝔾ₙ`,
   indexed by `𝓕₁ × ⋯ × 𝓕ₖ` through `f ↦ 𝔾ₙ(φ∘f)`, is asymptotically tight.
2. *Assembly* (p. 289): the index set is totally bounded for the product `L₂(P)` metric, the
   marginals converge, so `f ↦ 𝔾ₙ(φ∘f)` converges in `ℓ^∞(𝓕₁ × ⋯ × 𝓕ₖ)`, and a section
   `T : φ∘𝓕 → 𝓕` of `f ↦ φ∘f` gives the continuous map `z ↦ z ∘ T` onto `ℓ^∞(φ∘𝓕)`.

Part 2 is formalized in full here. Part 1 is formalized in
`EmpiricalProcess.Donsker.LipschitzTheorem` (`isCompEquicontinuous_of_gaussian`,
`isDonsker_compClass_of_gaussian`) for countable classes under three per-class hypotheses
(Gaussian multiplier equicontinuity in mean, Lemma 2.10.16 in mean for `𝓕ₗ − 𝓕ₗ`, and the second
assertion of Lemma 2.10.17), which require square-integrable envelopes; these are derived for
countable `IsDonskerL2` classes with `L₂(P)` envelopes in
`EmpiricalProcess.Donsker.LipschitzHypotheses` (`isDonsker_compClass_of_isDonskerL2`).
Pointwise measurable (uncountable) classes with `L₂(P)` envelopes are covered in
`EmpiricalProcess.Donsker.LipschitzPointwise`
(`isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable`,
`isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable`,
`isDonsker_compClass_of_isDonskerL2_of_dense`). Theorem 2.10.8 for Donsker classes without
square-integrable envelopes, and for pointwise-separable classes with sample-dependent null sets
(Theorem 2.3.15), is not formalized. The assembly theorems in this
file take as a hypothesis `IsCompEquicontinuous P φ 𝓕`:
asymptotic equicontinuity in outer probability of `f ↦ 𝔾ₙ(φ∘f)` over the product index, for the
product `L₂(P)` metric `max_l ‖fₗ − gₗ‖_{P,2}`. Under (2.10.7) this hypothesis is implied by
`IsDonskerL2 P (φ∘𝓕)` (`IsDonskerL2.isCompEquicontinuous`), so it is essentially the conclusion;
the theorems here supply only the assembly. Of the Gaussian ingredients of Part 1, the
finite-dimensional Sudakov–Fernique comparison, a Borell-type concentration, Lemma 2.10.18 and
the Slepian step are in `EmpiricalProcess.Donsker.LipschitzGaussian`, Lemma 2.10.17 (first
assertion) is in `EmpiricalProcess.Donsker.LipschitzDonsker`, and the combination (2.10.20)
over a partition, the passage to countable index sets and the transfer to `𝔾ₙ` are in
`EmpiricalProcess.Donsker.LipschitzTheorem`, with the per-class hypotheses derived from
`IsDonskerL2` and `L₂(P)` envelopes in `EmpiricalProcess.Donsker.LipschitzHypotheses`
(`isCompEquicontinuous_of_isDonskerL2`). In this file the hypothesis
is discharged only for affine `φ` (`isCompEquicontinuous_affine`, directly from the
coordinate equicontinuity, with no Gaussian tools) and for finite classes
(`isCompEquicontinuous_of_finite`).

## Main results

* `IsCompEquicontinuous.isDonsker` (the library's general assembly theorem): for any `φ`, if
  the `𝓕ₗ` are totally bounded in `L₂(P)` with square-integrable members, `φ∘𝓕` has measurable,
  square-integrable members and an integrable envelope, and `IsCompEquicontinuous P φ 𝓕` holds,
  then `φ∘𝓕` is `P`-Donsker (the book's predicate `IsDonsker`).
* `isDonsker_compClass`: the assembly step under (2.10.7): totally bounded classes of
  measurable `L₂(P)` functions with integrable envelopes, `φ` measurable satisfying (2.10.7)
  with constant `K`, `φ∘f₀` square integrable for one `f₀`, and `IsCompEquicontinuous`. This is
  not Theorem 2.10.8: its hypothesis is essentially its conclusion, and neither the
  equicontinuity of the `𝓕ₗ` nor (2.10.7) is used for tightness.
* `IsDonskerL2.isCompEquicontinuous`: `IsDonskerL2` of `φ∘𝓕` and (2.10.7) give
  `IsCompEquicontinuous`; `isCompEquicontinuous_of_finite` (finite classes) and
  `isCompEquicontinuous_max_of_finite` (pairwise maxima of two finite classes, a non-affine
  instance).
* `IsLipschitzComp.memLp`: the first step of the proof (p. 287), square integrability of every
  `φ∘f` from one (in `L_p(Q)` for any `p`, `Q`); `IsLipschitzComp.abs_le_envelope`: an envelope;
  `IsLipschitzComp.eLpNorm_sub_le`, `IsLipschitzComp.exists_finset_net`: `‖φ∘f − φ∘g‖_{Q,p} ≤
  √K ∑ₗ ‖fₗ − gₗ‖_{Q,p}`, hence total boundedness of `φ∘𝓕` in `L_p(Q)` with centres in `φ∘𝓕`.
* `isCompEquicontinuous_affine`, `isDonsker_compClass_affine`: for `φ(a) = κ + ∑ₗ wₗ aₗ` the
  hypothesis holds unconditionally, so affine combinations of `IsDonskerL2` classes (with
  integrable envelopes) are Donsker. `compClass_add_eq_image2`,
  `isDonsker_image2_add_of_isDonskerL2`: sums `𝓕 + 𝓖` (Example 2.10.9, sum part); this
  overlaps with `isDonsker_add_of_isDonskerL2` in `EmpiricalProcess.Donsker.Unions` (proved
  through the union `𝓕 ∪ 𝓖`, with one envelope of the union). Non-vacuity:
  `isDonsker_compClass_affine_monotone`, affine combinations of functions into `[0, 1]` that are
  each nondecreasing or nonincreasing, under any law on `ℝ`.
* (2.10.7) for the examples: `isLipschitzComp_max`, `isLipschitzComp_min` (Example 2.10.9,
  `K = 1`), `isLipschitzComp_mul` (Example 2.10.10, classes bounded by `M`, `K = 2M²`),
  `isLipschitzComp_mul_fixed` (Example 2.10.12, `𝓕 · g` with `|g| ≤ M`, `K = M²`),
  `isLipschitzComp_inv` (Example 2.10.11, `f ≥ c > 0`, `K = c⁻⁴`), `isLipschitzComp_affine`
  (`K = ∑ wₗ²`).

## Deviations and conventions (the library's own)

* The constant `K` in (2.10.7); the product metric is the maximum of the coordinate `L₂(P)`
  distances (the book: "the supremum product metric", p. 288).
* The assembly theorems assume of the `𝓕ₗ` only square-integrable measurable members, finite
  `L₂(P)` nets and integrable envelopes (the `L₂(P)`-equicontinuity part of `IsDonskerL2` is
  not used); the affine case assumes `IsDonskerL2`. The conclusion is the book's `IsDonsker`.
  The `IsDonskerL2` form of the conclusion is not obtained: `L₂(P)`-equicontinuity of `φ∘𝓕`
  in its own metric does not follow from equicontinuity in the product metric without the
  necessity part of Theorem 1.5.7.
* `φ` is assumed measurable (implicit in the book).
* In the affine case the thresholds `x / ((k + 1)(|wₗ| + 1))`, probabilities `η / (k + 1)` and
  `δ = 1 / (1 + ∑ₗ 1/δₗ)` are the library's.

## Not formalized

* Theorem 2.10.8 for Donsker classes with `‖P‖_{𝓕ₗ} < ∞` but no square-integrable envelope is
  in `EmpiricalProcess.Donsker.LipschitzDonskerGeneral` (countable and pointwise measurable
  classes); not formalized: pointwise-separable classes with sample-dependent null sets
  (Theorem 2.3.15). Part 1 is in `EmpiricalProcess.Donsker.LipschitzTheorem` and
  `EmpiricalProcess.Donsker.LipschitzHypotheses` (`isDonsker_compClass_of_isDonskerL2`, for
  countable `IsDonskerL2` classes with `L₂(P)` envelopes) and is extended to pointwise
  measurable classes in `EmpiricalProcess.Donsker.LipschitzPointwise`
  (`isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable`,
  `isDonsker_compClass_of_isDonskerL2_of_dense`). Here only condition (2.10.7) of
  Examples 2.10.9–2.10.12 is proved; their Donsker conclusions are in
  `EmpiricalProcess.Donsker.PermanenceGlivenkoCantelli`.
* Corollary 2.10.15 (weights `L_{α,l}`) and Example 2.10.13 (truncation) are not in this file:
  see `EmpiricalProcess.Donsker.PermanenceGlivenkoCantelli` (`isDonsker_compClass_of_weighted`,
  `isDonsker_truncClass`). Unions in the `L₂(P)` form (the remark after Example 2.10.9) are
  `IsDonskerL2.union`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

section Condition

variable {𝒳 : Type*} {ι : Type*} [Fintype ι]

/-- **Condition (2.10.7)** (p. 284), with a constant `K` (the library's generalisation; the book
has `K = 1`): `|φ∘f(x) − φ∘g(x)|² ≤ K ∑ₗ (fₗ(x) − gₗ(x))²` for all `f, g ∈ 𝓕₁ × ⋯ × 𝓕ₖ` and all
`x`. -/
def IsLipschitzComp (K : ℝ) (φ : (ι → ℝ) → ℝ) (𝓕 : ι → Set (𝒳 → ℝ)) : Prop :=
  ∀ f ∈ Set.pi univ 𝓕, ∀ g ∈ Set.pi univ 𝓕, ∀ x,
    (φ (fun i => f i x) - φ (fun i => g i x)) ^ 2 ≤ K * ∑ i, (f i x - g i x) ^ 2

/-- (2.10.7) in absolute values: `|φ∘f − φ∘g| ≤ √K ∑ₗ |fₗ − gₗ|` pointwise. -/
theorem IsLipschitzComp.abs_sub_le {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    (h : IsLipschitzComp K φ 𝓕) {f g : ι → 𝒳 → ℝ} (hf : f ∈ Set.pi univ 𝓕)
    (hg : g ∈ Set.pi univ 𝓕) (x : 𝒳) :
    |φ (fun i => f i x) - φ (fun i => g i x)| ≤ √K * ∑ i, |f i x - g i x| := by
  refine (Real.abs_le_sqrt (h f hf g hg x)).trans ?_
  rw [Real.sqrt_mul' _ (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hS : ∑ i, (f i x - g i x) ^ 2 ≤ (∑ i, |f i x - g i x|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => |f i x - g i x|) fun i _ => abs_nonneg _
    simpa only [sq_abs] using this
  calc √(∑ i, (f i x - g i x) ^ 2) ≤ √((∑ i, |f i x - g i x|) ^ 2) := Real.sqrt_le_sqrt hS
    _ = ∑ i, |f i x - g i x| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)

end Condition

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]
  {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- Nets of the product `𝓕₁ × ⋯ × 𝓕ₖ` from nets of the factors (with centres in the classes),
for the maximum of the coordinate `L_p(Q)` distances. -/
theorem exists_finset_net_pi {𝓕 : ι → Set (𝒳 → ℝ)} {Q : Measure 𝒳} {p : ℝ≥0∞}
    (hnet : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 i ∧
      ∀ f ∈ 𝓕 i, ∃ g ∈ S, eLpNorm (f - g) p Q < ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (ι → 𝒳 → ℝ), (N : Set (ι → 𝒳 → ℝ)) ⊆ Set.pi univ 𝓕 ∧
      ∀ f ∈ Set.pi univ 𝓕, ∃ g ∈ N, ∀ i, eLpNorm (f i - g i) p Q < ENNReal.ofReal ε := by
  classical
  choose S hS hSn using fun i => hnet i ε hε
  refine ⟨Fintype.piFinset S, fun g hg i _ => hS i (Fintype.mem_piFinset.1 hg i), fun f hf => ?_⟩
  choose g hg hfg using fun i => hSn i (f i) (hf i (mem_univ i))
  exact ⟨g, Fintype.mem_piFinset.2 hg, hfg⟩

/-- The index set `𝓕₁ × ⋯ × 𝓕ₖ` of the proof of Theorem 2.10.8 (p. 288), as a structure (so
that it carries no topology inherited from `ι → 𝒳 → ℝ`; the product `L₂(P)` pseudometric is put
on it inside the proofs). -/
structure CompIndex (𝓕 : ι → Set (𝒳 → ℝ)) where
  /-- The tuple `(f₁, …, fₖ)`. -/
  val : ι → 𝒳 → ℝ
  /-- `fₗ ∈ 𝓕ₗ` for every `l`. -/
  mem : val ∈ Set.pi univ 𝓕

/-- **The output of the Gaussianization step of the proof of Theorem 2.10.8** (pp. 287–289),
as a hypothesis: `f ↦ 𝔾ₙ(φ∘f)` on `𝓕₁ × ⋯ × 𝓕ₖ` is asymptotically equicontinuous in outer
probability on `(𝒳^∞, P^∞)` for the product metric `max_l ‖fₗ − gₗ‖_{P,2}`. Under (2.10.7) it is
implied by `IsDonskerL2 P (compClass φ 𝓕)` (`IsDonskerL2.isCompEquicontinuous`), so it is
essentially the conclusion of Theorem 2.10.8; theorems assuming it supply only the assembly.
It is derived by Gaussianization in `EmpiricalProcess.Donsker.LipschitzTheorem`
(`isCompEquicontinuous_of_gaussian`) for countable classes under three per-class hypotheses
(which need square-integrable envelopes), and from `IsDonskerL2` of countable `𝓕ₗ` with `L₂(P)`
envelopes in `EmpiricalProcess.Donsker.LipschitzHypotheses`
(`isCompEquicontinuous_of_isDonskerL2`); without square-integrable envelopes it is
`isCompEquicontinuous_of_isDonskerL2_of_integrable` in
`EmpiricalProcess.Donsker.LipschitzDonskerGeneral`. -/
def IsCompEquicontinuous (P : Measure 𝒳) [IsProbabilityMeasure P] (φ : (ι → ℝ) → ℝ)
    (𝓕 : ι → Set (𝒳 → ℝ)) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    canonLaw P {ω | ∃ f ∈ Set.pi univ 𝓕, ∃ g ∈ Set.pi univ 𝓕,
      (∀ i, eLpNorm (f i - g i) 2 P < ENNReal.ofReal δ) ∧
      x < |empProc P (fun z => φ fun i => f i z) (fun i : Fin n => canonSample i ω) -
        empProc P (fun z => φ fun i => g i z) (fun i : Fin n => canonSample i ω)|} ≤ η

/-- **Assembly step of Theorem 2.10.8** (p. 289), the library's general form. Let the
`𝓕ₗ` have square-integrable members and be totally bounded in `L₂(P)`, let `φ∘𝓕` have measurable
square-integrable members and an integrable envelope `G`, and let `𝓕₁ × ⋯ × 𝓕ₖ` be nonempty. If
`f ↦ 𝔾ₙ(φ∘f)` is asymptotically equicontinuous for the product `L₂(P)` metric
(`IsCompEquicontinuous`), then `φ∘𝓕` is `P`-Donsker. No condition on `φ` is used here: the
process converges in `ℓ^∞(𝓕₁ × ⋯ × 𝓕ₖ)` by Theorems 1.5.4 and 1.5.7
(`exists_weakConv_of_equicontinuous`), and a section of `f ↦ φ∘f` maps the limit to
`ℓ^∞(φ∘𝓕)`. -/
theorem IsCompEquicontinuous.isDonsker {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    (hAEC : IsCompEquicontinuous P φ 𝓕)
    (h2 : ∀ i, ∀ f ∈ 𝓕 i, MemLp f 2 P)
    (hnet : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 i ∧
      ∀ f ∈ 𝓕 i, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hCm : ∀ c ∈ compClass φ 𝓕, Measurable c) (hC2 : ∀ c ∈ compClass φ 𝓕, MemLp c 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ c ∈ compClass φ 𝓕, ∀ z, |c z| ≤ G z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕) : IsDonsker P (compClass φ 𝓕) := by
  classical
  let T := CompIndex 𝓕
  have hT2 : ∀ (t : T) i, MemLp (t.1 i) 2 P := fun t i => h2 i _ (t.mem i (mem_univ i))
  let e : T → (ι → Lp ℝ 2 P) := fun t i => (hT2 t i).toLp (t.1 i)
  let _ : PseudoMetricSpace T := PseudoMetricSpace.induced e inferInstance
  have hdist : ∀ (s t : T) {δ : ℝ}, 0 < δ →
      (dist s t < δ ↔ ∀ i, eLpNorm (s.1 i - t.1 i) 2 P < ENNReal.ofReal δ) := by
    intro s t δ hδ
    show dist (e s) (e t) < δ ↔ _
    rw [dist_pi_lt_iff hδ]
    refine forall_congr' fun i => ?_
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
      ← ENNReal.lt_ofReal_iff_toReal_lt ((hT2 s i).sub (hT2 t i)).eLpNorm_ne_top]
  let C := compClass φ 𝓕
  let ψ : T → C := fun t => ⟨fun x => φ fun i => t.1 i x, mem_image_of_mem _ t.mem⟩
  let X : ℕ → (ℕ → 𝒳) → LInf T := fun n ω =>
    lInfPrecomp ψ (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω))
  have : Nonempty T := ⟨⟨f₀, hf₀⟩⟩
  have hTB : TotallyBounded (univ : Set T) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨N, hNsub, hN⟩ := exists_finset_net_pi hnet hε
    have hinj : InjOn (fun t : T => t.1) ((fun t : T => t.1) ⁻¹' (N : Set _)) := by
      rintro ⟨a, ha⟩ - ⟨b, hb⟩ - rfl; rfl
    refine ⟨{t : T | t.1 ∈ N}, N.finite_toSet.preimage hinj, fun s _ => ?_⟩
    obtain ⟨g, hgN, hg⟩ := hN s.1 s.mem
    exact mem_iUnion₂.2 ⟨⟨g, hNsub hgN⟩, hgN, (hdist s _ hε).2 hg⟩
  have hAE : AsymptoticallyEquicontinuous (fun _ : ℕ => canonLaw P) X atTop := by
    intro ε η hε hη
    have hη0 : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
    obtain ⟨δ, hδ, hev⟩ := hAEC ε hε (ENNReal.ofReal η / 2)
      (ENNReal.div_pos hη0 ENNReal.ofNat_ne_top)
    refine ⟨δ, hδ, lt_of_le_of_lt (limsup_le_of_le (h := hev.mono fun n hn =>
      (measure_mono ?_).trans hn)) (ENNReal.half_lt_self hη0 ENNReal.ofReal_ne_top)⟩
    rintro ω ⟨s, t, hst, hlt⟩
    exact ⟨s.1, s.mem, t.1, t.mem, (hdist s t hδ).1 hst, hlt⟩
  have hmap := map_canonSample P 0
  have hGi' : Integrable G ((canonLaw P).map (canonSample 0)) := by rw [hmap]; exact hGi
  let Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)) := fun k c =>
    multivariateGaussian 0 (empiricalCovMatrix (canonLaw P) canonSample
      fun j => ((ψ (c j) : C) : 𝒳 → ℝ))
  have hmarg : ∀ k (c : Fin k → T), WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => coordVec c (X n ω)) atTop (Lm k c) := by
    intro k c
    have h := tendstoInDistribution_empProcLInf_marginal measurable_canonSample
      (iIndepFun_canonSample P) (identDistrib_canonSample P) hCm hGi' hG
      (fun f hf => by rw [hmap]; exact hC2 f hf) (ψ ∘ c)
    have hw := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => canonLaw P)
      (fun n => measurable_coordVec_empProcLInf measurable_canonSample hCm hGi' hG (ψ ∘ c) n)
      measurable_id).2 h
    rw [Measure.map_id] at hw
    have heq : (fun n (ω : ℕ → 𝒳) => coordVec (ψ ∘ c)
        (empProcLInf ((canonLaw P).map (canonSample 0)) hGi' hG
          (fun i : Fin n => canonSample i ω))) = fun n ω => coordVec c (X n ω) := by
      funext n ω
      simp only [coordVec, X, lInfPrecomp_apply, empProcLInf_apply, hmap, Function.comp]
    rw [heq] at hw
    exact hw
  obtain ⟨ν, hν, htν, hw, -, -⟩ := exists_weakConv_of_equicontinuous hTB hAE Lm hmarg
  have hsec : ∀ c : C, ∃ t : T, ((ψ t : C) : 𝒳 → ℝ) = c := by
    rintro ⟨_, f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  choose σ hσ using hsec
  have hB : IsPointwiseCenteredBounded P C := isPointwiseCenteredBounded_of_envelope hGi hG
  refine ⟨hB, ν.map (lInfPrecomp σ),
    (Measure.isProbabilityMeasure_map_iff (continuous_lInfPrecomp σ).aemeasurable).2 hν,
    isTight_map_of_continuous htν (continuous_lInfPrecomp σ), ?_⟩
  have hw' := hw.map (continuous_lInfPrecomp σ)
  have heq : (fun n (ω : ℕ → 𝒳) => lInfPrecomp σ (X n ω)) =
      fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω) := by
    funext n ω
    ext c
    simp only [X, lInfPrecomp_apply, empProcLInf_apply, empProcLInfOf_apply, hσ c]
  rwa [heq] at hw'

omit [Fintype ι] in
/-- Members of `φ∘𝓕` are measurable when `φ` and the members of the `𝓕ₗ` are. -/
theorem measurable_of_mem_compClass {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    (hφm : Measurable φ) (hm : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) :
    ∀ c ∈ compClass φ 𝓕, Measurable c := by
  rintro _ ⟨f, hf, rfl⟩
  exact hφm.comp (measurable_pi_iff.2 fun i => hm i (f i) (hf i (mem_univ i)))

omit [MeasurableSpace 𝒳] in
/-- `|φ∘f| ≤ |φ∘f₀| + √K ∑ₗ |fₗ − f₀ₗ|` pointwise. -/
theorem IsLipschitzComp.abs_le {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    (h : IsLipschitzComp K φ 𝓕) {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕)
    {f : ι → 𝒳 → ℝ} (hf : f ∈ Set.pi univ 𝓕) (x : 𝒳) :
    |φ (fun i => f i x)| ≤ |φ (fun i => f₀ i x)| + √K * ∑ i, |f i x - f₀ i x| := by
  have h1 := h.abs_sub_le hf hf₀ x
  have h2 := abs_sub_abs_le_abs_sub (φ fun i => f i x) (φ fun i => f₀ i x)
  linarith

/-- **The first step of the proof of Theorem 2.10.8** (p. 287): if `φ∘f₀` is in `L_p(Q)` for one
`f₀`, then so is every `φ∘f` (the book: `p = 2`, `Q = P`). -/
theorem IsLipschitzComp.memLp {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    {Q : Measure 𝒳} (h : IsLipschitzComp K φ 𝓕) (hφm : Measurable φ)
    (hm : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) {p : ℝ≥0∞} (hp : ∀ i, ∀ f ∈ 𝓕 i, MemLp f p Q)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕) (h0 : MemLp (fun x => φ fun i => f₀ i x) p Q) :
    ∀ c ∈ compClass φ 𝓕, MemLp c p Q := by
  rintro _ ⟨f, hf, rfl⟩
  have hB : MemLp (fun x => ‖φ (fun i => f₀ i x)‖ + √K * ∑ i, ‖f i x - f₀ i x‖) p Q :=
    h0.norm.add ((memLp_finsetSum _ fun i _ =>
      ((hp i _ (hf i (mem_univ i))).sub (hp i _ (hf₀ i (mem_univ i)))).norm).const_mul _)
  refine hB.of_le (measurable_of_mem_compClass hφm hm _ ⟨f, hf, rfl⟩).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 := h.abs_le hf₀ hf x
  simp only [Real.norm_eq_abs] at h1 ⊢
  refine h1.trans (le_abs_self _)

/-- `‖φ∘f − φ∘g‖_{Q,p} ≤ √K ∑ₗ ‖fₗ − gₗ‖_{Q,p}` for `p ≥ 1`. -/
theorem IsLipschitzComp.eLpNorm_sub_le {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    {Q : Measure 𝒳} (h : IsLipschitzComp K φ 𝓕) (hφm : Measurable φ)
    (hm : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ι → 𝒳 → ℝ}
    (hf : f ∈ Set.pi univ 𝓕) (hg : g ∈ Set.pi univ 𝓕) :
    eLpNorm ((fun x => φ fun i => f i x) - fun x => φ fun i => g i x) p Q ≤
      ENNReal.ofReal √K * ∑ i, eLpNorm (f i - g i) p Q := by
  calc eLpNorm ((fun x => φ fun i => f i x) - fun x => φ fun i => g i x) p Q
      ≤ eLpNorm (fun x => √K * ∑ i, ‖(f i - g i) x‖) p Q := by
        refine eLpNorm_mono_real ((measurable_of_mem_compClass hφm hm _ ⟨f, hf, rfl⟩).sub
          (measurable_of_mem_compClass hφm hm _ ⟨g, hg, rfl⟩)).aestronglyMeasurable
          fun x => ?_
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using h.abs_sub_le hf hg x
    _ = ENNReal.ofReal √K * eLpNorm (∑ i, fun x => ‖(f i - g i) x‖) p Q := by
        have hsum : (fun x => √K * ∑ i, ‖(f i - g i) x‖) =
            √K • ∑ i, fun x => ‖(f i - g i) x‖ := by
          funext x
          simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rw [hsum, eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    _ ≤ ENNReal.ofReal √K * ∑ i, eLpNorm (f i - g i) p Q := by
        gcongr
        refine (eLpNorm_sum_le hp).trans_eq ?_
        exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _ ((hm i _ (hf i (mem_univ i))).sub
          (hm i _ (hg i (mem_univ i)))).aestronglyMeasurable

/-- **Total boundedness of `φ∘𝓕`** (used implicitly on p. 288): nets of the `𝓕ₗ` in `L_p(Q)`
with centres in the classes give nets of `φ∘𝓕` with centres in `φ∘𝓕`, for `p ≥ 1`. -/
theorem IsLipschitzComp.exists_finset_net {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    {Q : Measure 𝒳} (h : IsLipschitzComp K φ 𝓕) (hφm : Measurable φ)
    (hm : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hnet : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 i ∧
      ∀ f ∈ 𝓕 i, ∃ g ∈ S, eLpNorm (f - g) p Q < ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ compClass φ 𝓕 ∧
      ∀ c ∈ compClass φ 𝓕, ∃ d ∈ S, eLpNorm (c - d) p Q < ENNReal.ofReal ε := by
  classical
  set a : ℝ := √K * Fintype.card ι + 1 with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨N, hNsub, hN⟩ := exists_finset_net_pi hnet (div_pos hε ha0)
  refine ⟨N.image fun f x => φ fun i => f i x, ?_, ?_⟩
  · intro d hd
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hd)
    exact mem_image_of_mem _ (hNsub hg)
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hgN, hfg⟩ := hN f hf
    refine ⟨_, Finset.mem_image_of_mem _ hgN, ?_⟩
    refine (h.eLpNorm_sub_le hφm hm hp hf (hNsub hgN)).trans_lt ?_
    calc ENNReal.ofReal √K * ∑ i, eLpNorm (f i - g i) p Q
        ≤ ENNReal.ofReal √K * ∑ _i : ι, ENNReal.ofReal (ε / a) := by
          gcongr with i
          exact (hfg i).le
      _ = ENNReal.ofReal (√K * (Fintype.card ι * (ε / a))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul
            (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_lt_ofReal_iff hε, ← mul_assoc, mul_div_assoc', div_lt_iff₀ ha0, ha]
          nlinarith

omit [MeasurableSpace 𝒳] in
/-- An envelope of `φ∘𝓕` from envelopes `Fₗ` of the `𝓕ₗ` and one `f₀`:
`|φ∘f| ≤ |φ∘f₀| + √K ∑ₗ (Fₗ + |f₀ₗ|)`. -/
theorem IsLipschitzComp.abs_le_envelope {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    (h : IsLipschitzComp K φ 𝓕) {F : ι → 𝒳 → ℝ} (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ z, |f z| ≤ F i z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕) :
    ∀ c ∈ compClass φ 𝓕, ∀ z,
      |c z| ≤ |φ (fun i => f₀ i z)| + √K * ∑ i, (F i z + |f₀ i z|) := by
  rintro _ ⟨f, hf, rfl⟩ z
  refine (h.abs_le hf₀ hf z).trans ?_
  gcongr with i
  exact (abs_sub _ _).trans (by gcongr; exact hF i _ (hf i (mem_univ i)) z)

/-- **Assembly step of Theorem 2.10.8** (p. 289) under (2.10.7). Let `𝓕₁, …, 𝓕ₖ` be classes of
measurable, square-integrable functions, totally bounded in `L₂(P)` (finite nets inside the
classes), with integrable envelopes `Fₗ`; let `φ` be measurable and satisfy (2.10.7) with
constant `K`, and let `φ∘f₀` be square integrable for one `f₀ ∈ 𝓕₁ × ⋯ × 𝓕ₖ`. If
`IsCompEquicontinuous P φ 𝓕` holds, then `φ∘(𝓕₁, …, 𝓕ₖ)` is `P`-Donsker.

This is **not** Theorem 2.10.8. The hypothesis `IsCompEquicontinuous` is asymptotic
equicontinuity of `f ↦ 𝔾ₙ(φ∘f)` over the product index; under (2.10.7) it is implied by
`IsDonskerL2 P (compClass φ 𝓕)` (`IsDonskerL2.isCompEquicontinuous`), so it is essentially the
conclusion. This theorem supplies only the assembly (total boundedness of the product index,
square integrability and an envelope from (2.10.7), marginal convergence, and the passage to
`ℓ^∞(φ∘𝓕)`). The Gaussianization (pp. 287–289) deriving `IsCompEquicontinuous` is in
`EmpiricalProcess.Donsker.LipschitzTheorem` (`isDonsker_compClass_of_gaussian`), for countable
classes under per-class hypotheses that need square-integrable envelopes, and Theorem 2.10.8
for countable `IsDonskerL2` classes with `L₂(P)` envelopes is
`isDonsker_compClass_of_isDonskerL2` (`EmpiricalProcess.Donsker.LipschitzHypotheses`); neither the
equicontinuity of the `𝓕ₗ` nor (2.10.7) is used for tightness here. -/
theorem isDonsker_compClass {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    (h2 : ∀ i, ∀ f ∈ 𝓕 i, MemLp f 2 P)
    (hnet : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 i ∧
      ∀ f ∈ 𝓕 i, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hm : ∀ i, ∀ f ∈ 𝓕 i, Measurable f)
    {F : ι → 𝒳 → ℝ} (hFi : ∀ i, Integrable (F i) P)
    (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ z, |f z| ≤ F i z)
    (hφ : IsLipschitzComp K φ 𝓕) (hφm : Measurable φ)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕) (h0 : MemLp (fun x => φ fun i => f₀ i x) 2 P)
    (hAEC : IsCompEquicontinuous P φ 𝓕) : IsDonsker P (compClass φ 𝓕) := by
  have hGi : Integrable (fun z => |φ (fun i => f₀ i z)| + √K * ∑ i, (F i z + |f₀ i z|)) P :=
    (h0.integrable one_le_two).abs.add ((integrable_finsetSum _ fun i _ =>
      (hFi i).add ((h2 i _ (hf₀ i (mem_univ i))).integrable one_le_two).abs).const_mul _)
  exact hAEC.isDonsker h2 hnet (measurable_of_mem_compClass hφm hm)
    (hφ.memLp hφm hm h2 hf₀ h0) hGi (hφ.abs_le_envelope hF hf₀) hf₀

/-- **`IsDonskerL2` of `φ∘𝓕` implies `IsCompEquicontinuous`** under (2.10.7): by
`IsLipschitzComp.eLpNorm_sub_le`, pairs close in the product metric have close images, and
`𝔾ₙ(φ∘f) − 𝔾ₙ(φ∘g) = 𝔾ₙ(φ∘f − φ∘g)`. Hence the hypothesis of `isDonsker_compClass` is
essentially its conclusion. The `L₂(P)`-membership of the members of `𝓕ₗ` is not needed. -/
theorem IsDonskerL2.isCompEquicontinuous {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    (hC : IsDonskerL2 P (compClass φ 𝓕)) (hφ : IsLipschitzComp K φ 𝓕) (hφm : Measurable φ)
    (hm : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) : IsCompEquicontinuous P φ 𝓕 := by
  intro x hx η hη
  obtain ⟨δ', hδ', hev⟩ := hC.2.2 x hx η hη
  set a : ℝ := √K * Fintype.card ι + 1 with ha
  have ha0 : 0 < a := by positivity
  refine ⟨δ' / a, div_pos hδ' ha0, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
  rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
  have hcf : (fun z => φ fun i => f i z) ∈ compClass φ 𝓕 := mem_image_of_mem _ hf
  have hcg : (fun z => φ fun i => g i z) ∈ compClass φ 𝓕 := mem_image_of_mem _ hg
  refine ⟨_, hcf, _, hcg, ?_, ?_⟩
  · refine (hφ.eLpNorm_sub_le hφm hm one_le_two hf hg).trans_lt ?_
    calc ENNReal.ofReal √K * ∑ i, eLpNorm (f i - g i) 2 P
        ≤ ENNReal.ofReal √K * ∑ _i : ι, ENNReal.ofReal (δ' / a) := by
          gcongr with i
          exact (hfg i).le
      _ = ENNReal.ofReal (√K * (Fintype.card ι * (δ' / a))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul
            (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal δ' := by
          rw [ENNReal.ofReal_lt_ofReal_iff hδ', ← mul_assoc, mul_div_assoc', div_lt_iff₀ ha0, ha]
          nlinarith
  · rwa [empProc_sub ((hC.1 _ hcf).integrable one_le_two) ((hC.1 _ hcg).integrable one_le_two)]

/-- **`IsCompEquicontinuous` for finite classes** (non-vacuity for non-affine `φ`): if every
`𝓕ₗ` is finite with measurable members, `φ` is measurable and satisfies (2.10.7), and the members
of `φ∘𝓕` are square integrable, then `IsCompEquicontinuous P φ 𝓕` holds (`φ∘𝓕` is finite,
hence `IsDonskerL2`). -/
theorem isCompEquicontinuous_of_finite {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)}
    (hfin : ∀ i, (𝓕 i).Finite) (hm : ∀ i, ∀ f ∈ 𝓕 i, Measurable f)
    (hφ : IsLipschitzComp K φ 𝓕) (hφm : Measurable φ)
    (hC2 : ∀ c ∈ compClass φ 𝓕, MemLp c 2 P) : IsCompEquicontinuous P φ 𝓕 :=
  (isDonskerL2_of_finite ((Set.Finite.pi hfin).image _) hC2).isCompEquicontinuous hφ hφm hm

end Main

section Affine

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]
  {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `𝔾ₙ(κ + ∑ₗ wₗ gₗ) = ∑ₗ wₗ 𝔾ₙ gₗ` for integrable `gₗ`, indexed by a finite type (the `Fin k`
case is `empProc_const_add_sum`). -/
theorem empProc_const_add_fintypeSum (κ : ℝ) (w : ι → ℝ) {g : ι → 𝒳 → ℝ}
    (hg : ∀ i, Integrable (g i) P) {n : ℕ} (y : Fin n → 𝒳) :
    empProc P (fun x => κ + ∑ i, w i * g i x) y = ∑ i, w i * empProc P (g i) y := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun x => w i * g i x) P :=
    fun i _ => (hg i).const_mul (w i)
  simp only [empProc]
  rw [integral_add (integrable_const κ) (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  calc (√(n : ℝ))⁻¹ * ∑ k, (κ + ∑ i, w i * g i (y k) - (κ + ∑ i, w i * ∫ x, g i x ∂P))
      = (√(n : ℝ))⁻¹ * ∑ k, ∑ i, w i * (g i (y k) - ∫ x, g i x ∂P) := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        simp only [mul_sub]
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        ring

/-- **The hypothesis `IsCompEquicontinuous` for affine `φ(a) = κ + ∑ₗ wₗ aₗ`**, from the
`L₂(P)`-equicontinuity of the `IsDonskerL2` classes `𝓕ₗ`: `𝔾ₙ(φ∘f) − 𝔾ₙ(φ∘g) = ∑ₗ wₗ 𝔾ₙ(fₗ − gₗ)`
and a union bound. No Gaussian tools are needed. -/
theorem isCompEquicontinuous_affine {𝓕 : ι → Set (𝒳 → ℝ)} (h𝓕 : ∀ i, IsDonskerL2 P (𝓕 i))
    (κ : ℝ) (w : ι → ℝ) : IsCompEquicontinuous P (fun a => κ + ∑ i, w i * a i) 𝓕 := by
  intro x hx η hη
  set m : ℝ := Fintype.card ι + 1 with hm
  have hm0 : 0 < m := by positivity
  set xs : ι → ℝ := fun i => x / (m * (|w i| + 1)) with hxs
  have hxs0 : ∀ i, 0 < xs i := fun i => by positivity
  have hη' : (0 : ℝ≥0∞) < η / ((Fintype.card ι : ℝ≥0∞) + 1) :=
    ENNReal.div_pos hη.ne' (by simp)
  choose δs hδs hev using fun i => (h𝓕 i).2.2 (xs i) (hxs0 i) _ hη'
  have hS0 : 0 ≤ ∑ i, 1 / δs i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hδs i)).le
  set δ : ℝ := 1 / (1 + ∑ i, 1 / δs i)
  have hδ0 : 0 < δ := one_div_pos.2 (by linarith)
  have hδle : ∀ i, δ ≤ δs i := fun i => by
    have h1 : 1 / δs i ≤ 1 + ∑ j, 1 / δs j := by
      have := Finset.single_le_sum (f := fun j => 1 / δs j)
        (fun j _ => (one_div_pos.2 (hδs j)).le) (Finset.mem_univ i)
      linarith
    exact (one_div_le (by linarith) (hδs i)).2 h1
  have hint : ∀ i, ∀ h ∈ 𝓕 i, Integrable h P := fun i h hh =>
    ((h𝓕 i).1 h hh).integrable one_le_two
  have hb : ∀ i, |w i| * xs i ≤ x / m := fun i => by
    have h1 : 0 < |w i| + 1 := by positivity
    calc |w i| * xs i ≤ (|w i| + 1) * xs i := by
          gcongr; linarith
      _ = x / m := by rw [hxs]; field_simp
  have hsum : (Fintype.card ι : ℝ) * (x / m) < x := by
    rw [← mul_div_assoc, div_lt_iff₀ hm0, hm]
    nlinarith
  refine ⟨δ, hδ0, (eventually_all.2 hev).mono fun n hn => ?_⟩
  set A : ι → Set (ℕ → 𝒳) := fun i => {ω | ∃ f ∈ 𝓕 i, ∃ g ∈ 𝓕 i,
    eLpNorm (f - g) 2 P < ENNReal.ofReal (δs i) ∧
      xs i < |empProc P (f - g) (fun k : Fin n => canonSample k ω)|}
  calc _ ≤ canonLaw P (⋃ i, A i) := measure_mono ?_
    _ ≤ ∑ i, canonLaw P (A i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, η / ((Fintype.card ι : ℝ≥0∞) + 1) := Finset.sum_le_sum fun i _ => hn i
    _ ≤ η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc (Fintype.card ι : ℝ≥0∞) * (η / ((Fintype.card ι : ℝ≥0∞) + 1))
            ≤ ((Fintype.card ι : ℝ≥0∞) + 1) * (η / ((Fintype.card ι : ℝ≥0∞) + 1)) := by
              gcongr; exact le_self_add
          _ = η := ENNReal.mul_div_cancel (by simp) (by simp)
  rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
  by_contra hno
  simp only [mem_iUnion, not_exists] at hno
  set y : Fin n → 𝒳 := fun k => canonSample k ω
  have hle : ∀ i, |empProc P (f i - g i) y| ≤ xs i := fun i => by
    by_contra h'
    exact hno i ⟨f i, hf i (mem_univ i), g i, hg i (mem_univ i),
      (hfg i).trans_le (ENNReal.ofReal_le_ofReal (hδle i)), not_le.1 h'⟩
  have hfi : ∀ i, Integrable (f i) P := fun i => hint i _ (hf i (mem_univ i))
  have hgi : ∀ i, Integrable (g i) P := fun i => hint i _ (hg i (mem_univ i))
  have hlt' : x < |∑ i, w i * empProc P (f i) y - ∑ i, w i * empProc P (g i) y| := by
    rw [← empProc_const_add_fintypeSum κ w hfi, ← empProc_const_add_fintypeSum κ w hgi]
    exact hlt
  rw [← Finset.sum_sub_distrib] at hlt'
  have : |∑ i, (w i * empProc P (f i) y - w i * empProc P (g i) y)| < x := by
    calc |∑ i, (w i * empProc P (f i) y - w i * empProc P (g i) y)|
        ≤ ∑ i, |w i * empProc P (f i) y - w i * empProc P (g i) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |w i| * |empProc P (f i - g i) y| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_sub, abs_mul, empProc_sub (hfi i) (hgi i)]
      _ ≤ ∑ i, |w i| * xs i := by
          gcongr with i
          exact hle i
      _ ≤ ∑ _i : ι, x / m := Finset.sum_le_sum fun i _ => hb i
      _ = (Fintype.card ι : ℝ) * (x / m) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < x := hsum
  linarith

omit [MeasurableSpace 𝒳] in
/-- (2.10.7) for affine `φ(a) = κ + ∑ₗ wₗ aₗ` with `K = ∑ₗ wₗ²` (Cauchy–Schwarz). -/
theorem isLipschitzComp_affine (𝓕 : ι → Set (𝒳 → ℝ)) (κ : ℝ) (w : ι → ℝ) :
    IsLipschitzComp (∑ i, w i ^ 2) (fun a => κ + ∑ i, w i * a i) 𝓕 := by
  intro f _ g _ x
  have e : κ + ∑ i, w i * f i x - (κ + ∑ i, w i * g i x) = ∑ i, w i * (f i x - g i x) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [e]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- **Theorem 2.10.8 for affine `φ`**, unconditionally: affine combinations
`κ + ∑ₗ wₗ fₗ` (`fₗ ∈ 𝓕ₗ`) of `IsDonskerL2` classes of measurable functions with integrable
envelopes form a `P`-Donsker class. With `κ = 0`, `w = 1` and `k = 2` this is the sum part of
Example 2.10.9 (p. 284). -/
theorem isDonsker_compClass_affine {𝓕 : ι → Set (𝒳 → ℝ)} (h𝓕 : ∀ i, IsDonskerL2 P (𝓕 i))
    (hm : ∀ i, ∀ f ∈ 𝓕 i, Measurable f) {F : ι → 𝒳 → ℝ} (hFi : ∀ i, Integrable (F i) P)
    (hF : ∀ i, ∀ f ∈ 𝓕 i, ∀ z, |f z| ≤ F i z) {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕)
    (κ : ℝ) (w : ι → ℝ) : IsDonsker P (compClass (fun a => κ + ∑ i, w i * a i) 𝓕) :=
  isDonsker_compClass (fun i => (h𝓕 i).1) (fun i => (h𝓕 i).2.1) hm hFi hF
    (isLipschitzComp_affine 𝓕 κ w)
    (measurable_const.add (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_pi_apply i)))
    hf₀ ((memLp_const κ).add (memLp_finsetSum _ fun i _ =>
      ((h𝓕 i).1 _ (hf₀ i (mem_univ i))).const_mul (w i)))
    (isCompEquicontinuous_affine h𝓕 κ w)

omit [MeasurableSpace 𝒳] in
/-- The sum class `𝓕 + 𝓖 = {f + g}` of Example 2.10.9 as the affine `compClass` with
`κ = 0`, `w = 1`, `k = 2`. -/
theorem compClass_add_eq_image2 (𝓕 𝓖 : Set (𝒳 → ℝ)) :
    compClass (fun a : Fin 2 → ℝ => 0 + ∑ i, (fun _ => (1 : ℝ)) i * a i) ![𝓕, 𝓖] =
      image2 (· + ·) 𝓕 𝓖 := by
  ext c
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f 0, by simpa using hf 0 (mem_univ 0), f 1, by simpa using hf 1 (mem_univ 1), ?_⟩
    funext x
    simp [Fin.sum_univ_two]
  · rintro ⟨f, hf, g, hg, rfl⟩
    refine ⟨![f, g], fun i _ => ?_, ?_⟩
    · fin_cases i
      · simpa using hf
      · simpa using hg
    · funext x
      simp [Fin.sum_univ_two]

/-- **Pairwise sums** (Example 2.10.9, p. 284, sum part), through the affine case of the assembly
theorem: for `IsDonskerL2` classes `𝓕`, `𝓖` of measurable functions with integrable envelopes
`F`, `G`, both nonempty, `𝓕 + 𝓖` is `P`-Donsker. This overlaps with
`isDonsker_add_of_isDonskerL2` (`EmpiricalProcess.Donsker.Unions`, proved through the union
`𝓕 ∪ 𝓖`), which assumes one envelope of `𝓕 ∪ 𝓖` and `𝓕 ∪ 𝓖` nonempty instead. -/
theorem isDonsker_image2_add_of_isDonskerL2 {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓕 : IsDonskerL2 P 𝓕)
    (h𝓖 : IsDonskerL2 P 𝓖) (hm𝓕 : ∀ f ∈ 𝓕, Measurable f) (hm𝓖 : ∀ g ∈ 𝓖, Measurable g)
    {F G : 𝒳 → ℝ} (hFi : Integrable F P) (hGi : Integrable G P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hG : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ G z)
    {f₀ g₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) (hg₀ : g₀ ∈ 𝓖) : IsDonsker P (image2 (· + ·) 𝓕 𝓖) := by
  rw [← compClass_add_eq_image2]
  refine isDonsker_compClass_affine (𝓕 := ![𝓕, 𝓖]) (F := ![F, G]) (f₀ := ![f₀, g₀])
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i _ => ?_) 0 fun _ => 1
  all_goals fin_cases i
  all_goals simpa

end Affine

section Examples

variable {𝒳 : Type*}

/-- (2.10.7) for pairwise maxima (Example 2.10.9, p. 284), with `K = 1`. -/
theorem isLipschitzComp_max (𝓕 : Fin 2 → Set (𝒳 → ℝ)) :
    IsLipschitzComp 1 (fun a => max (a 0) (a 1)) 𝓕 := by
  intro f _ g _ x
  simp only [Fin.sum_univ_two, one_mul]
  have h := abs_max_sub_max_le_max (f 0 x) (f 1 x) (g 0 x) (g 1 x)
  have h0 := abs_nonneg (f 0 x - g 0 x)
  have h1 := abs_nonneg (f 1 x - g 1 x)
  have h2 := abs_nonneg (max (f 0 x) (f 1 x) - max (g 0 x) (g 1 x))
  rw [← sq_abs, ← sq_abs (f 0 x - g 0 x), ← sq_abs (f 1 x - g 1 x)]
  rcases le_total |f 0 x - g 0 x| |f 1 x - g 1 x| with h' | h'
  · rw [max_eq_right h'] at h
    nlinarith
  · rw [max_eq_left h'] at h
    nlinarith

/-- (2.10.7) for pairwise minima (Example 2.10.9, p. 284), with `K = 1`. -/
theorem isLipschitzComp_min (𝓕 : Fin 2 → Set (𝒳 → ℝ)) :
    IsLipschitzComp 1 (fun a => min (a 0) (a 1)) 𝓕 := by
  intro f _ g _ x
  simp only [Fin.sum_univ_two, one_mul]
  have h := abs_min_sub_min_le_max (f 0 x) (f 1 x) (g 0 x) (g 1 x)
  have h0 := abs_nonneg (f 0 x - g 0 x)
  have h1 := abs_nonneg (f 1 x - g 1 x)
  have h2 := abs_nonneg (min (f 0 x) (f 1 x) - min (g 0 x) (g 1 x))
  rw [← sq_abs, ← sq_abs (f 0 x - g 0 x), ← sq_abs (f 1 x - g 1 x)]
  rcases le_total |f 0 x - g 0 x| |f 1 x - g 1 x| with h' | h'
  · rw [max_eq_right h'] at h
    nlinarith
  · rw [max_eq_left h'] at h
    nlinarith

/-- (2.10.7) for pairwise products of classes bounded by `M` (Example 2.10.10, p. 284), with
`K = 2M²`. -/
theorem isLipschitzComp_mul {𝓕 : Fin 2 → Set (𝒳 → ℝ)} {M : ℝ}
    (hM : ∀ i, ∀ f ∈ 𝓕 i, ∀ x, |f x| ≤ M) :
    IsLipschitzComp (2 * M ^ 2) (fun a => a 0 * a 1) 𝓕 := by
  intro f hf g hg x
  simp only [Fin.sum_univ_two]
  have e : f 0 x * f 1 x - g 0 x * g 1 x =
      f 0 x * (f 1 x - g 1 x) + g 1 x * (f 0 x - g 0 x) := by ring
  rw [e]
  have ha := abs_le.1 (hM 0 _ (hf 0 (mem_univ 0)) x)
  have hb := abs_le.1 (hM 1 _ (hg 1 (mem_univ 1)) x)
  have ha2 : f 0 x ^ 2 ≤ M ^ 2 := by nlinarith
  have hb2 : g 1 x ^ 2 ≤ M ^ 2 := by nlinarith
  nlinarith [sq_nonneg (f 0 x * (f 1 x - g 1 x) - g 1 x * (f 0 x - g 0 x)),
    mul_le_mul_of_nonneg_right ha2 (sq_nonneg (f 1 x - g 1 x)),
    mul_le_mul_of_nonneg_right hb2 (sq_nonneg (f 0 x - g 0 x))]

/-- (2.10.7) for `𝓕 · g` with a fixed `g`, `|g| ≤ M` (Example 2.10.12, p. 284), with
`K = M²`; `𝓕` need not be bounded. -/
theorem isLipschitzComp_mul_fixed (𝓕 : Set (𝒳 → ℝ)) {g : 𝒳 → ℝ} {M : ℝ}
    (hg : ∀ x, |g x| ≤ M) :
    IsLipschitzComp (M ^ 2) (fun a => a 0 * a 1) ![𝓕, {g}] := by
  intro f hf f' hf' x
  have h1 : f 1 = g := by simpa using hf 1 (mem_univ 1)
  have h1' : f' 1 = g := by simpa using hf' 1 (mem_univ 1)
  simp only [Fin.sum_univ_two, h1, h1', sub_self]
  have hb := abs_le.1 (hg x)
  have hb2 : g x ^ 2 ≤ M ^ 2 := by nlinarith
  have e : f 0 x * g x - f' 0 x * g x = g x * (f 0 x - f' 0 x) := by ring
  rw [e, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right hb2 (sq_nonneg (f 0 x - f' 0 x))]

/-- (2.10.7) for `1/𝓕` when `f ≥ c > 0` (Example 2.10.11, p. 284), with `K = c⁻⁴`. -/
theorem isLipschitzComp_inv {𝓕 : Fin 1 → Set (𝒳 → ℝ)} {c : ℝ} (hc : 0 < c)
    (hge : ∀ f ∈ 𝓕 0, ∀ x, c ≤ f x) :
    IsLipschitzComp ((c ^ 4)⁻¹) (fun a => (a 0)⁻¹) 𝓕 := by
  intro f hf g hg x
  simp only [Fin.sum_univ_one]
  have ha := hge _ (hf 0 (mem_univ 0)) x
  have hb := hge _ (hg 0 (mem_univ 0)) x
  have ha0 : 0 < f 0 x := hc.trans_le ha
  have hb0 : 0 < g 0 x := hc.trans_le hb
  have hc2 : c ^ 2 ≤ f 0 x * g 0 x := by nlinarith
  have hc4 : c ^ 4 ≤ (f 0 x * g 0 x) ^ 2 := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ ≤ (f 0 x * g 0 x) ^ 2 := by gcongr
  rw [inv_sub_inv ha0.ne' hb0.ne', div_pow, ← div_eq_inv_mul,
    show (g 0 x - f 0 x) ^ 2 = (f 0 x - g 0 x) ^ 2 by ring]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hc4

end Examples

section NonVacuity

variable {ι : Type*} [Fintype ι]

/-- **Non-vacuity of `isDonsker_compClass_affine`**: for every law `Q` on `ℝ`, affine
combinations `κ + ∑ₗ wₗ fₗ` of functions `fₗ : ℝ → [0, 1]` that are each nondecreasing or
nonincreasing (`monotoneUnitClass`) form a `Q`-Donsker class (the class is `IsDonskerL2` by
Theorem 2.5.6, p. 194, and `l2BracketingIntegral_monotoneUnitClass_ne_top`). The general
hypothesis `IsCompEquicontinuous` is discharged here only because `φ` is affine. -/
theorem isDonsker_compClass_affine_monotone (Q : Measure ℝ) [IsProbabilityMeasure Q] (κ : ℝ)
    (w : ι → ℝ) :
    IsDonsker Q (compClass (fun a => κ + ∑ i, w i * a i) fun _ : ι => monotoneUnitClass) := by
  have hm : ∀ f ∈ monotoneUnitClass, Measurable f := fun f hf =>
    measurable_of_mem_monotoneUnitClass hf
  refine isDonsker_compClass_affine
    (fun _ => isDonskerL2_of_l2Bracketing hm l2BracketingIntegral_monotoneUnitClass_ne_top)
    (fun _ => hm) (F := fun _ _ => 1) (fun _ => integrable_const 1) (fun _ f hf z => ?_)
    (f₀ := fun _ _ => 0) (fun _ _ => ⟨Or.inl monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩)
    κ w
  have := hf.2 z
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

end NonVacuity

section FiniteMax

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Non-vacuity of `IsCompEquicontinuous` for a non-affine `φ`**: pairwise maxima of two finite
classes of measurable square-integrable functions (through `isCompEquicontinuous_of_finite`). -/
theorem isCompEquicontinuous_max_of_finite {𝓕 : Fin 2 → Set (𝒳 → ℝ)}
    (hfin : ∀ i, (𝓕 i).Finite) (hm : ∀ i, ∀ f ∈ 𝓕 i, Measurable f)
    (h2 : ∀ i, ∀ f ∈ 𝓕 i, MemLp f 2 P) :
    IsCompEquicontinuous P (fun a => max (a 0) (a 1)) 𝓕 := by
  refine isCompEquicontinuous_of_finite hfin hm (isLipschitzComp_max 𝓕)
    ((measurable_pi_apply 0).max (measurable_pi_apply 1)) ?_
  rintro _ ⟨f, hf, rfl⟩
  have h0 := h2 0 _ (hf 0 (mem_univ 0))
  have h1 := h2 1 _ (hf 1 (mem_univ 1))
  refine (h0.norm.add h1.norm).of_le ((hm 0 _ (hf 0 (mem_univ 0))).max
    (hm 1 _ (hf 1 (mem_univ 1)))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have ha := abs_max_le_max_abs_abs (a := f 0 x) (b := f 1 x)
  have h3 := abs_nonneg (f 0 x)
  have h4 := abs_nonneg (f 1 x)
  have h5 : max |f 0 x| |f 1 x| ≤ |f 0 x| + |f 1 x| := max_le (by linarith) (by linarith)
  exact (ha.trans h5).trans (le_abs_self _)

end FiniteMax
end EmpiricalProcess
