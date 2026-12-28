/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Metrization
import EmpiricalProcess.Weak.MarginalLimit
import EmpiricalProcess.Weak.LInfty
import EmpiricalProcess.Weak.Marginals
import EmpiricalProcess.Donsker.Equicontinuity
import EmpiricalProcess.Maximal.UniformEntropy
import EmpiricalProcess.VC.LevelIndicator
import EmpiricalProcess.VC.HullEntropy

/-!
# Uniformity in the underlying distribution

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.8,
pp. 257–265. The underlying laws form an arbitrary family `P : ι → Measure 𝒳` (the book's
class `𝒫`); "uniformly in `P`" means "for all `i` simultaneously, eventually in `n`".

## Main results

* `outerBLDist μ X L = sup_{h ∈ BL₁} |E* h(X) − ∫ h dL|` (p. 259); "Donsker uniformly in `P`"
  is `∀ ε > 0, ∀ᶠ n, ∀ i, outerBLDist (μ n i) (X n i) (L i) ≤ ε`.
* `eventually_outerBLDist_le_of_approx`: the approximation argument of the proof of
  Theorem 2.8.2, (ii) ⇒ (i) (p. 261), for maps into an arbitrary metric space along an
  arbitrary filter, uniformly over an arbitrary index set.
* `eventually_outerBLDist_lInf_le`: **Theorem 2.8.2, (ii) ⇒ (i)**, Donsker part, in `ℓ^∞(T)`
  for arbitrary `T`, processes, Borel limits and `ρ_i : T × T → [0, ∞]`, given uniform
  convergence of the discretized processes (the book's use of Proposition A.5.2) and the
  probability form of uniform pre-Gaussianity of the limits.
* `exists_eventually_measure_lInfModulus_le`: **Theorem 2.8.2, (i) ⇒ (ii)**, equicontinuity
  part, in the same generality.
* `IsUniformlySqIntegrable` (p. 260) and its consequences `sup_P P F² < ∞`, `F ∈ L₂(P)`.
* `eventually_lintegral_sqDev_le_uniform`: the uniform law of large numbers for the squared
  differences of a VC-subgraph class (the step of the proof of Theorem 2.8.3 that uses
  Theorem 2.8.1).
* `eventually_measure_empModulus_le_of_vc_uniform`: **Theorem 2.8.3**, uniform asymptotic
  `L₂(P)`-equicontinuity, for countable VC-subgraph classes with a uniformly square integrable
  envelope; `exists_card_le_net_of_vc_uniform`: the uniform total boundedness of Theorem 2.8.3
  (nets of uniformly bounded cardinality). Together these are condition (ii) of
  Theorem 2.8.2 with `ρ_i` the `L₂(P_i)` distance. Since `ρ_P(f − g) ≤ ‖f − g‖_{P,2}`, the
  `L₂` equicontinuity is weaker than the book's `ρ_P` form (it is the form used in the book's
  own proof of Theorem 2.8.3, with `𝓕_{δ,P} = {f − g : ‖f − g‖_{P,2} < δ}`), while the `L₂`
  nets are stronger than `ρ_P` nets.
* `eventually_lintegral_empiricalSup_le_uniform`: a uniform Glivenko–Cantelli theorem in mean
  (variant of Theorem 2.8.1) under the uniform entropy condition, with the explicit rate
  `2 (1 + K J(2, 𝓕 | F)) sup_P ‖F‖_{P,2} / √n`.
* Non-vacuity: `unitLevelClass_uniform_equicontinuous`, `unitLevelClass_uniform_net`,
  `unitLevelClass_uniform_gc` for `{x ↦ q 1{x ≥ q} : q ∈ ℚ ∩ [0, 1]}` (Lemma 2.6.18's class
  with `F = id`) over an arbitrary family of probability measures on `ℝ`;
  `zero_process_hypotheses_lInf`, `zero_process_equicontinuous_lInf` for both directions of
  Theorem 2.8.2 in `ℓ^∞(T)`, in the degenerate instance `X ≡ 0`, `L_i = δ₀`. An instance through
  the empirical process (the class `{0}`) is in `Donsker/UniformEmpirical.lean`; a non-degenerate
  instance needs Brownian bridge limits in `ℓ^∞(𝓕)`, which are not constructed.

## Conventions and deviations (the library's own)

* `ρ_i` is an arbitrary `[0, ∞]`-valued function on `T × T` and the modulus
  `lInfModulus ρ δ z = sup_{ρ(s,t) < δ} |z(s) − z(t)|` is `[0, ∞]`-valued. For the empirical
  process the `L₂(P)` distance `‖f − g‖_{P,2}` replaces the book's `ρ_P(f − g)`, as in the
  library's `IsDonskerL2`. Since `ρ_P ≤ ‖·‖_{P,2}`, equicontinuity conclusions in the `L₂`
  distance are weaker, and net (total boundedness) conclusions stronger, than the `ρ_P` forms.
* `outerBLDist μ X L` is meaningful only for probability measures `μ`, `L` (otherwise the
  outer expectation, the integrals and the real supremum may take junk values).
* Uniform pre-Gaussianity enters only in its probability form
  (`sup_P P(sup_{ρ_P(f,g) < δ} |𝔾_P f − 𝔾_P g| > x) → 0`), which is weaker than the book's
  expectation form (p. 260); the bound `sup_P E ‖𝔾_P‖_𝓕 < ∞` is not used.
* The classes in the empirical-process results are countable (so all suprema are measurable)
  instead of `P`-measurable; Theorem 2.8.3 is proved for VC-subgraph classes, through the
  library's uniform entropy bounds for them (Theorem 2.6.7), not under the general uniform
  entropy condition.
* `eventually_lintegral_empiricalSup_le_uniform` uses the `L₂` uniform entropy integral and
  `sup_P ‖F‖_{P,2} < ∞` and concludes convergence in mean; Theorem 2.8.1 assumes the weaker
  `L₁` condition `log N(ε‖F‖_{Q,1}, 𝓕, L₁(Q)) = o(n)` over `𝒬ₙ` and uniform integrability and
  concludes uniform outer almost sure convergence (`sup_P P*(sup_{m ≥ n} ‖ℙ_m − P‖_𝓕 > ε) → 0`).

## Not formalized

* In this file, Theorem 2.8.1 as stated (the `L₁` entropy condition and the `sup_{m ≥ n}`
  form). It is proved, together with Proposition A.5.1, in
  `EmpiricalProcess.Statistics.UniformGlivenkoCantelliL1`
  (`eventually_measure_le_iSup_canonEmpiricalSup_of_l1Entropy`,
  `eventually_measure_le_iSup_abs_average_sub`).
* In Theorem 2.8.2: the expectation form of uniform pre-Gaussianity (Borell's inequality
  A.2.1); its probability form is derived from (ii) by the portmanteau theorem in
  `EmpiricalProcess.Statistics.UniformDonskerLimits`. "Uniform pre-Gaussianity implies
  uniform total boundedness" (Sudakov's inequality A.2.6) is
  `EmpiricalProcess.Statistics.UniformPreGaussianEntropy`
  (`exists_packingNumber_le_of_uniformPreGaussian`). In this file the uniform finite-dimensional
  convergence is the hypothesis `hfd`; for the empirical process it is derived from the
  uniform CLT (Proposition A.5.2, `Weak/UniformCLT.lean`) in `Donsker/UniformEmpirical.lean`
  (`eventually_outerBLDist_empProcLInf_le`), which also assembles the Donsker conclusion of
  Theorem 2.8.3 for VC-subgraph classes (`eventually_outerBLDist_empProcLInf_le_of_vc`), with
  the Brownian bridge limits and their uniform pre-Gaussianity as hypotheses (removed in
  `EmpiricalProcess.Statistics.UniformDonskerLimits`).
* Theorem 2.8.3 under general uniform entropy is proved in
  `EmpiricalProcess.Statistics.UniformPMeasurableDonsker`, with the ACTUAL raw-L2-localized
  difference and global squared-PAIR P-measurability hypotheses. Native inside-sup open-cover
  entropy and fixed-class library outside-sup packing entropy front-ends retain the ORIGINAL
  empirical processes and the SAME constructed tight Brownian-bridge laws, including proper
  expectation-form intrinsic pre-Gaussianity. This file retains its countable VC interfaces.
* In this file, the pre-Gaussianity conclusion of Theorems 2.8.3 and 2.8.4 and Theorem 2.8.4
  (bracketing); they are in `EmpiricalProcess.Statistics.UniformDonskerLimits` and
  `EmpiricalProcess.Statistics.UniformDonskerBracketing`. The universal-class remark
  (p. 262) is in `EmpiricalProcess.Statistics.UniversalPreGaussianDonsker`, with all-law
  Gaussian expected-norm/intrinsic-modulus bounds, standing all-law uniform square integrability,
  and actual raw-local/global squared-PAIR P-measurability. Problem 2.8.1 is in
  `EmpiricalProcess.Donsker.UniformInPSemimetric`. §2.8.3 (Lemmas 2.8.7, 2.8.8,
  Theorems 2.8.9, 2.8.10) is in `EmpiricalProcess.Donsker.UniformInP`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

/-! ### The bounded Lipschitz distance of a single map -/

section Abstract

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]

/-- `sup_{h ∈ BL₁} |E* h(X) − ∫ h dL|` for a single map `X` (§1.12, p. 72; §2.8.2, p. 259).
Meaningful only when `μ` and `L` are probability measures; otherwise the value is junk. -/
noncomputable def outerBLDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → D)
    (L : Measure D) : ℝ :=
  ⨆ f : BL1 D, |outerExp μ (fun ω => (f : D → ℝ) (X ω)) - ∫ x, (f : D → ℝ) x ∂L|

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem outerBLDist_nonneg (X : Ω → D) (L : Measure D) : 0 ≤ outerBLDist μ X L :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem abs_outerExp_sub_le_outerBLDist [IsProbabilityMeasure μ] {L : Measure D}
    [IsProbabilityMeasure L] {f : D → ℝ} (hf : f ∈ BL1 D) (X : Ω → D) :
    |outerExp μ (fun ω => f (X ω)) - ∫ x, f x ∂L| ≤ outerBLDist μ X L := by
  refine le_ciSup (f := fun f : BL1 D =>
    |outerExp μ (fun ω => (f : D → ℝ) (X ω)) - ∫ x, (f : D → ℝ) x ∂L|) ⟨2, ?_⟩ ⟨f, hf⟩
  rintro _ ⟨g, rfl⟩
  have h1 := abs_outerExp_BL1_le_one (ν := μ) g.2 X
  have h2 := abs_integral_BL1_le_one (μ := L) g.2
  calc _ ≤ |outerExp μ (fun ω => (g : D → ℝ) (X ω))| + |∫ x, (g : D → ℝ) x ∂L| := abs_sub _ _
    _ ≤ 2 := by linarith

theorem outerBLDist_le {X : Ω → D} {L : Measure D} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f ∈ BL1 D, |outerExp μ (fun ω => f (X ω)) - ∫ x, f x ∂L| ≤ c) :
    outerBLDist μ X L ≤ c :=
  Real.iSup_le (fun f => h f f.2) hc

omit [MeasurableSpace D] in
/-- The approximation step of the proof of Theorem 2.8.2 (p. 261): for `h ∈ BL₁`,
`E* h(X) ≤ E* h(Y) + η + 2 P*(d(X, Y) > η)`. -/
theorem outerExp_BL1_le_add [IsProbabilityMeasure μ] {f : D → ℝ} (hf : f ∈ BL1 D)
    (X Y : Ω → D) {η : ℝ} (hη : 0 ≤ η) :
    outerExp μ (fun ω => f (X ω)) ≤ outerExp μ (fun ω => f (Y ω)) + η +
      2 * (μ {ω | η < dist (X ω) (Y ω)}).toReal := by
  set A := {ω | η < dist (X ω) (Y ω)}
  have hbX : IsBoundedMap fun ω => f (X ω) := ⟨1, fun ω => hf.1 _⟩
  have hbY : IsBoundedMap fun ω => f (Y ω) + η := ⟨1 + |η|, fun ω =>
    (abs_add_le _ _).trans (add_le_add (hf.1 _) le_rfl)⟩
  have hpt : (fun ω => f (X ω)) ≤ fun ω => (f (Y ω) + η) + A.indicator (fun _ => (2 : ℝ)) ω := by
    intro ω
    show f (X ω) ≤ (f (Y ω) + η) + A.indicator (fun _ => (2 : ℝ)) ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have h1 := hf.1 (X ω); have h2 := hf.1 (Y ω)
      have h3 : η < dist (X ω) (Y ω) := hω
      have h4 := BL1.abs_sub_le hf (X ω) (Y ω)
      rw [abs_le] at h1 h2 h4
      nlinarith [dist_nonneg (x := X ω) (y := Y ω)]
    · rw [indicator_of_notMem hω]
      have h3 : dist (X ω) (Y ω) ≤ η := not_lt.1 hω
      have h4 := BL1.abs_sub_le hf (X ω) (Y ω)
      rw [abs_le] at h4
      linarith
  have hb2 : IsBoundedMap fun ω => (f (Y ω) + η) + A.indicator (fun _ => (2 : ℝ)) ω :=
    hbY.add ⟨2, fun ω => by by_cases h : ω ∈ A <;> simp [h]⟩
  calc outerExp μ (fun ω => f (X ω))
      ≤ outerExp μ (fun ω => (f (Y ω) + η) + A.indicator (fun _ => (2 : ℝ)) ω) :=
        outerExp_mono hbX hb2 hpt
    _ ≤ outerExp μ (fun ω => f (Y ω) + η) + 2 * (μ A).toReal :=
        outerExp_add_indicator_le hbY A zero_le_two
    _ = _ := by
        rw [outerExp_add_const (⟨1, fun ω => hf.1 _⟩ : IsBoundedMap fun ω => f (Y ω)) η]

omit [MeasurableSpace D] in
theorem abs_outerExp_BL1_sub_le [IsProbabilityMeasure μ] {f : D → ℝ} (hf : f ∈ BL1 D)
    (X Y : Ω → D) {η : ℝ} (hη : 0 ≤ η) :
    |outerExp μ (fun ω => f (X ω)) - outerExp μ (fun ω => f (Y ω))| ≤
      η + 2 * (μ {ω | η < dist (X ω) (Y ω)}).toReal := by
  have h1 := outerExp_BL1_le_add (μ := μ) hf X Y hη
  have h2 := outerExp_BL1_le_add (μ := μ) hf Y X hη
  have hs : {ω | η < dist (Y ω) (X ω)} = {ω | η < dist (X ω) (Y ω)} := by
    ext ω; simp [dist_comm]
  rw [hs] at h2
  rw [abs_le]; constructor <;> linarith

end Abstract

/-! ### The abstract uniform approximation theorem -/

section Approx

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
  {α ι : Type*} {l : Filter α} {Ω : α → ι → Type*} [∀ a i, MeasurableSpace (Ω a i)]
  {μ : ∀ a i, Measure (Ω a i)} [∀ a i, IsProbabilityMeasure (μ a i)]
  {X : ∀ a i, Ω a i → D} {L : ι → Measure D} [∀ i, IsProbabilityMeasure (L i)]

omit [∀ i, IsProbabilityMeasure (L i)] in
/-- **Uniform weak convergence by approximation** (the argument of Theorem 2.8.2, (ii) ⇒ (i),
p. 261, in abstract form). Let `X_{a,i}` be maps into a metric space `D`, indexed by `a`
(along a filter `l`, e.g. `n → ∞`) and by `i ∈ ι` (the underlying distributions), and let
`L_i` be Borel probability laws. Suppose that for every `η > 0` there are approximating maps
`Y_{a,i}` and functionals `Λ_i` on `BL₁` such that, eventually along `l` and uniformly in `i`,
`|E* h(Y_{a,i}) − Λ_i h| ≤ η`, `P*(d(X_{a,i}, Y_{a,i}) > η) ≤ η`, and `|Λ_i h − ∫ h dL_i| ≤ η`
for every `h ∈ BL₁`. Then `sup_{h ∈ BL₁} |E* h(X_{a,i}) − ∫ h dL_i| → 0` uniformly in `i`.

The book's case: `Y = 𝔾_{n,P} ∘ Π_P` and `Λ_P h = E h(𝔾_P ∘ Π_P)` for the projections `Π_P`
onto finite `δ`-nets; see `eventually_outerBLDist_lInf_le`. -/
theorem eventually_outerBLDist_le_of_approx
    (happrox : ∀ η : ℝ, 0 < η → ∃ (Y : ∀ a i, Ω a i → D) (Λ : ι → (D → ℝ) → ℝ),
      (∀ᶠ a in l, ∀ i, ∀ f ∈ BL1 D,
        |outerExp (μ a i) (fun ω => f (Y a i ω)) - Λ i f| ≤ η) ∧
      (∀ᶠ a in l, ∀ i, μ a i {ω | η < dist (X a i ω) (Y a i ω)} ≤ ENNReal.ofReal η) ∧
      (∀ i, ∀ f ∈ BL1 D, |Λ i f - ∫ x, f x ∂L i| ≤ η)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ i, outerBLDist (μ a i) (X a i) (L i) ≤ ε := by
  intro ε hε
  obtain ⟨Y, Λ, h1, h2, h3⟩ := happrox (ε / 5) (by positivity)
  filter_upwards [h1, h2] with a ha1 ha2 i
  refine outerBLDist_le hε.le fun f hf => ?_
  have hA : (μ a i {ω | ε / 5 < dist (X a i ω) (Y a i ω)}).toReal ≤ ε / 5 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (ha2 i)
  have e1 := abs_outerExp_BL1_sub_le (μ := μ a i) hf (X a i) (Y a i) (η := ε / 5) (by positivity)
  have e2 := ha1 i f hf
  have e3 := h3 i f hf
  calc |outerExp (μ a i) (fun ω => f (X a i ω)) - ∫ x, f x ∂L i|
      ≤ |outerExp (μ a i) (fun ω => f (X a i ω)) - outerExp (μ a i) (fun ω => f (Y a i ω))| +
        |outerExp (μ a i) (fun ω => f (Y a i ω)) - Λ i f| + |Λ i f - ∫ x, f x ∂L i| := by
        have := abs_sub_le (outerExp (μ a i) (fun ω => f (X a i ω)))
          (outerExp (μ a i) (fun ω => f (Y a i ω))) (Λ i f)
        have := abs_sub_le (outerExp (μ a i) (fun ω => f (X a i ω))) (Λ i f)
          (∫ x, f x ∂L i)
        linarith
    _ ≤ ε := by linarith

end Approx


/-! ### Discretization and the modulus of continuity in `ℓ^∞(T)` -/

section LInf

variable {T : Type*}

/-- The discretized element `z ∘ π` of `ℓ^∞(T)` (p. 261, `z ∘ Π_P`), for any map `π : T → T`. -/
noncomputable def lInfComp (π : T → T) (z : LInf T) : LInf T :=
  ⟨fun t => z (π t), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨t, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z (π t)⟩⟩

@[simp]
theorem lInfComp_apply (π : T → T) (z : LInf T) (t : T) : lInfComp π z t = z (π t) := rfl

theorem dist_lInfComp_le (π : T → T) (z w : LInf T) :
    dist (lInfComp π z) (lInfComp π w) ≤ dist z w := by
  rw [dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
  have := abs_apply_sub_le z w (π t)
  simpa [Real.norm_eq_abs] using this

theorem continuous_lInfComp (π : T → T) : Continuous (lInfComp π) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul]; exact dist_lInfComp_le π z w)

/-- The modulus of continuity `sup_{ρ(s,t) < δ} |z(s) − z(t)|` of `z ∈ ℓ^∞(T)` for an arbitrary
`[0, ∞]`-valued function `ρ` on `T × T` (the book's `ρ_P`, p. 259). -/
noncomputable def lInfModulus (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) (z : LInf T) : ℝ≥0∞ :=
  ⨆ (s : T) (t : T) (_ : ρ s t < δ), ENNReal.ofReal |z s - z t|

theorem lInfModulus_mono (ρ : T → T → ℝ≥0∞) {δ δ' : ℝ≥0∞} (h : δ ≤ δ') (z : LInf T) :
    lInfModulus ρ δ z ≤ lInfModulus ρ δ' z :=
  iSup₂_mono fun _ _ => iSup_mono' fun hst => ⟨hst.trans_le h, le_rfl⟩

theorem lInfModulus_le_add (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) (z w : LInf T) :
    lInfModulus ρ δ z ≤ lInfModulus ρ δ w + ENNReal.ofReal (2 * dist z w) := by
  refine iSup₂_le fun s t => iSup_le fun hst => ?_
  have h1 := abs_apply_sub_le z w s
  have h2 := abs_apply_sub_le z w t
  have h3 : |z s - z t| ≤ |w s - w t| + 2 * dist z w := by
    have := abs_sub_le (z s) (w s) (z t)
    have := abs_sub_le (w s) (w t) (z t)
    rw [abs_sub_comm (w t) (z t)] at this
    rw [dist_eq_norm]
    linarith
  calc ENNReal.ofReal |z s - z t| ≤ ENNReal.ofReal (|w s - w t| + 2 * dist z w) :=
        ENNReal.ofReal_le_ofReal h3
    _ ≤ ENNReal.ofReal |w s - w t| + ENNReal.ofReal (2 * dist z w) := ENNReal.ofReal_add_le
    _ ≤ _ := by
        have hw : ENNReal.ofReal |w s - w t| ≤ lInfModulus ρ δ w :=
          le_iSup₂_of_le (f := fun s t => ⨆ (_ : ρ s t < δ), ENNReal.ofReal |w s - w t|) s t
            (le_iSup (fun _ : ρ s t < δ => ENNReal.ofReal |w s - w t|) hst)
        exact add_le_add_left hw _

theorem isOpen_lt_lInfModulus (ρ : T → T → ℝ≥0∞) (δ a : ℝ≥0∞) :
    IsOpen {z : LInf T | a < lInfModulus ρ δ z} := by
  have : {z : LInf T | a < lInfModulus ρ δ z} =
      ⋃ s, ⋃ t, ⋃ (_ : ρ s t < δ), {z : LInf T | a < ENNReal.ofReal |z s - z t|} := by
    ext z; simp only [mem_ofPred_eq, mem_iUnion, lInfModulus, lt_iSup_iff]
  rw [this]
  refine isOpen_iUnion fun s => isOpen_iUnion fun t => isOpen_iUnion fun _ => ?_
  exact isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp
    ((continuous_apply_linf s).sub (continuous_apply_linf t)).abs)

/-- If `ρ(π t, t) < δ` for every `t`, then `‖z ∘ π − z‖ > x` forces the modulus above `x`
(p. 261: `‖𝔾_{n,P} ∘ Π_P − 𝔾_{n,P}‖_𝓕` is bounded by the modulus). -/
theorem ofReal_lt_lInfModulus_of_lt_dist {ρ : T → T → ℝ≥0∞} {δ : ℝ≥0∞} {π : T → T}
    (hπ : ∀ t, ρ (π t) t < δ) {x : ℝ} (hx : 0 ≤ x) {z : LInf T}
    (h : x < dist (lInfComp π z) z) : ENNReal.ofReal x < lInfModulus ρ δ z := by
  by_contra hc
  rw [not_lt] at hc
  have hle : ∀ t, |z (π t) - z t| ≤ x := fun t => by
    have := (le_iSup₂_of_le (π t) t (le_iSup_of_le (hπ t) le_rfl) :
      ENNReal.ofReal |z (π t) - z t| ≤ lInfModulus ρ δ z).trans hc
    exact (ENNReal.ofReal_le_ofReal_iff hx).1 this
  have : dist (lInfComp π z) z ≤ x := by
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le hx fun t => ?_
    simpa [Real.norm_eq_abs] using hle t
  linarith

/-- The truncated modulus `z ↦ (sup_{ρ(s,t) < δ} |z(s) − z(t)|) ∧ c` of the proof of
Theorem 2.8.2, (i) ⇒ (ii) (p. 260, with `c = 1` there). -/
noncomputable def lInfTruncModulus (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) (c : ℝ) (z : LInf T) : ℝ :=
  (min (lInfModulus ρ δ z) (ENNReal.ofReal c)).toReal

theorem lInfTruncModulus_nonneg (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) (c : ℝ) (z : LInf T) :
    0 ≤ lInfTruncModulus ρ δ c z := ENNReal.toReal_nonneg

theorem lInfTruncModulus_le (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c)
    (z : LInf T) : lInfTruncModulus ρ δ c z ≤ c := by
  unfold lInfTruncModulus
  calc _ ≤ (ENNReal.ofReal c).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
    _ = c := ENNReal.toReal_ofReal hc

theorem lInfTruncModulus_le_add (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) (c : ℝ) (z w : LInf T) :
    lInfTruncModulus ρ δ c z ≤ lInfTruncModulus ρ δ c w + 2 * dist z w := by
  unfold lInfTruncModulus
  set C := ENNReal.ofReal c
  set e := ENNReal.ofReal (2 * dist z w)
  have h1 : min (lInfModulus ρ δ z) C ≤ min (lInfModulus ρ δ w) C + e :=
    calc min (lInfModulus ρ δ z) C ≤ min (lInfModulus ρ δ w + e) (C + e) :=
          min_le_min (lInfModulus_le_add ρ δ z w) le_self_add
      _ = min (lInfModulus ρ δ w) C + e := min_add_add_right _ _ _
  have hfin : min (lInfModulus ρ δ w) C ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  calc _ ≤ (min (lInfModulus ρ δ w) C + e).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h1
    _ = _ := by
        rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity)]

theorem abs_lInfTruncModulus_sub_le (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) (c : ℝ) (z w : LInf T) :
    |lInfTruncModulus ρ δ c z - lInfTruncModulus ρ δ c w| ≤ 2 * dist z w := by
  have h1 := lInfTruncModulus_le_add ρ δ c z w
  have h2 := lInfTruncModulus_le_add ρ δ c w z
  rw [dist_comm] at h2
  rw [abs_le]; constructor <;> linarith

theorem continuous_lInfTruncModulus (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) (c : ℝ) :
    Continuous (lInfTruncModulus ρ δ c) :=
  LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun z w => by
    rw [Real.dist_eq]; exact_mod_cast abs_lInfTruncModulus_sub_le ρ δ c z w)

/-- Half the truncated modulus is in `BL₁` for `0 ≤ c ≤ 2` (the book: `h_P ∈ 2 BL₁`). -/
theorem half_lInfTruncModulus_mem_BL1 (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c)
    (hc2 : c ≤ 2) : (fun z => lInfTruncModulus ρ δ c z / 2) ∈ BL1 (LInf T) := by
  refine ⟨fun z => ?_, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  · rw [abs_of_nonneg (by have := lInfTruncModulus_nonneg ρ δ c z; positivity)]
    have := lInfTruncModulus_le ρ δ hc z
    linarith
  · rw [Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div, abs_two,
      div_le_iff₀ two_pos]
    linarith [abs_lInfTruncModulus_sub_le ρ δ c z w]

theorem lInfTruncModulus_eq_of_le {ρ : T → T → ℝ≥0∞} {δ : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    {z : LInf T} (h : ENNReal.ofReal c ≤ lInfModulus ρ δ z) :
    lInfTruncModulus ρ δ c z = c := by
  rw [lInfTruncModulus, min_eq_right h, ENNReal.toReal_ofReal hc]

theorem lInfTruncModulus_le_add_indicator {ρ : T → T → ℝ≥0∞} {δ : ℝ≥0∞} {c y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y) (z : LInf T) :
    lInfTruncModulus ρ δ c z ≤
      y + {z : LInf T | ENNReal.ofReal y < lInfModulus ρ δ z}.indicator (fun _ => c) z := by
  by_cases hz : ENNReal.ofReal y < lInfModulus ρ δ z
  · rw [indicator_of_mem (show z ∈ {z : LInf T | ENNReal.ofReal y < lInfModulus ρ δ z}
      from hz)]
    linarith [lInfTruncModulus_le ρ δ hc z]
  · rw [indicator_of_notMem (show z ∉ {z : LInf T | ENNReal.ofReal y < lInfModulus ρ δ z}
      from hz), add_zero]
    rw [not_lt] at hz
    unfold lInfTruncModulus
    calc _ ≤ (ENNReal.ofReal y).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans hz)
      _ = y := ENNReal.toReal_ofReal hy

/-- A bounded continuous real function on `ℓ^∞(T)` is integrable for a probability measure. -/
theorem integrable_of_continuous_of_abs_le_lInf {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    {g : LInf T → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B) : Integrable g ν :=
  (integrable_const B).mono' hg.measurable.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB z)

end LInf

/-! ### Theorem 2.8.2 in `ℓ^∞(T)` -/

section Theorem282

variable {T α ι : Type*} {l : Filter α} {Ω : α → ι → Type*} [∀ a i, MeasurableSpace (Ω a i)]
  {μ : ∀ a i, Measure (Ω a i)} [∀ a i, IsProbabilityMeasure (μ a i)]
  {X : ∀ a i, Ω a i → LInf T} {L : ι → Measure (LInf T)} [∀ i, IsProbabilityMeasure (L i)]

/-- **Theorem 2.8.2, (ii) ⇒ (i)**, Donsker part (p. 259, proof pp. 260–261), in `ℓ^∞(T)` for
an arbitrary index set `T`, arbitrary "semimetrics" `ρ_i : T × T → [0, ∞]` and arbitrary
processes `X_{a,i}` and Borel limit laws `L_i`. Assume:

* (`hfd`) for every `δ > 0` there are maps `π_i : T → T` with `ρ_i(π_i t, t) < δ` along which
  the discretized processes converge uniformly in `i`:
  `sup_{h ∈ BL₁} |E* h(X_{a,i} ∘ π_i) − ∫ h(z ∘ π_i) dL_i(z)| → 0` uniformly in `i`;
* (`haec`) asymptotic `ρ_i`-equicontinuity of `X_{a,i}`, uniformly in `i` (p. 259);
* (`hlim`) the probability form of uniform pre-Gaussianity (p. 260): for all `x, η > 0` there
  is `δ > 0` with `L_i(sup_{ρ_i(s,t) < δ} |z(s) − z(t)| > x) ≤ η` for every `i`.

Then `sup_{h ∈ BL₁} |E* h(X_{a,i}) − ∫ h dL_i| → 0` uniformly in `i`, i.e. `T` is Donsker
uniformly in `i` (p. 259).

In the book, `π_P` is the projection onto a finite `δ`-net `𝒢_P` of cardinality at most `k`
(uniform total boundedness), and for such finite-range `π_i` the hypothesis `hfd` is what the
uniform central limit theorem in `ℝ^k` (Proposition A.5.2; in qualitative d_BL form in
`Weak/UniformCLT.lean`, and discharged for the empirical process in
`eventually_outerBLDist_empProcLInf_le`) provides. The
theorem itself does not require `π_i` to have finite range (for instance `π_i = id` is allowed
when `ρ_i(t, t) = 0`, and then `hfd` is the conclusion), so it is a reduction to the
finite-dimensional uniform convergence, not a proof of it. The book derives `hlim` from
(ii) by the portmanteau theorem and the continuity of the sample paths of `𝔾_P`; that step is
not formalized in this generality. For the empirical process it is in
`EmpiricalProcess.Statistics.UniformDonskerLimits` (`exists_uniformPreGaussian_uniformDonsker`),
where the portmanteau theorem is applied in `ℓ^∞(𝓕)` directly. The book states (i) with the
expectation form of pre-Gaussianity; the
probability form used here is weaker. -/
theorem eventually_outerBLDist_lInf_le (ρ : ι → T → T → ℝ≥0∞)
    (hfd : ∀ δ : ℝ≥0∞, 0 < δ → ∃ π : ι → T → T, (∀ i t, ρ i (π i t) t < δ) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ a in l, ∀ i, ∀ f ∈ BL1 (LInf T),
        |outerExp (μ a i) (fun ω => f (lInfComp (π i) (X a i ω))) -
          ∫ z, f (lInfComp (π i) z) ∂L i| ≤ η)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ a in l, ∀ i,
      μ a i {ω | ENNReal.ofReal x < lInfModulus (ρ i) δ (X a i ω)} ≤ ENNReal.ofReal η)
    (hlim : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
      L i {z | ENNReal.ofReal x < lInfModulus (ρ i) δ z} ≤ ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ i, outerBLDist (μ a i) (X a i) (L i) ≤ ε := by
  refine eventually_outerBLDist_le_of_approx fun η hη => ?_
  obtain ⟨δ₁, hδ₁, h₁⟩ := haec η hη η hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := hlim (η / 3) (by positivity) (η / 3) (by positivity)
  obtain ⟨π, hπ, hfd'⟩ := hfd (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  refine ⟨fun a i ω => lInfComp (π i) (X a i ω), fun i f => ∫ z, f (lInfComp (π i) z) ∂L i,
    hfd' η hη, ?_, ?_⟩
  · filter_upwards [h₁] with a ha i
    refine le_trans (measure_mono ?_) (ha i)
    intro ω hω
    change η < dist (X a i ω) (lInfComp (π i) (X a i ω)) at hω
    rw [dist_comm] at hω
    exact lt_of_lt_of_le (ofReal_lt_lInfModulus_of_lt_dist (hπ i) hη.le hω)
      (lInfModulus_mono (ρ i) (min_le_left _ _) _)
  · intro i f hf
    set B := {z : LInf T | ENNReal.ofReal (η / 3) < lInfModulus (ρ i) (min δ₁ δ₂) z}
    have hB : MeasurableSet B := (isOpen_lt_lInfModulus _ _ _).measurableSet
    have hLB : (L i B).toReal ≤ η / 3 := ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono fun z (hz : z ∈ B) => lt_of_lt_of_le hz
        (lInfModulus_mono _ (min_le_right _ _) _)).trans (h₂ i))
    have hfc : Continuous f := hf.2.continuous
    have hi1 : Integrable (fun z => f (lInfComp (π i) z)) (L i) :=
      integrable_of_continuous_of_abs_le_lInf (hfc.comp (continuous_lInfComp _))
        (fun z => hf.1 _)
    have hi2 : Integrable f (L i) := integrable_of_continuous_of_abs_le_lInf hfc hf.1
    have hpt : ∀ z, |f (lInfComp (π i) z) - f z| ≤
        η / 3 + B.indicator (fun _ => (2 : ℝ)) z := by
      intro z
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]
        have h1 := hf.1 (lInfComp (π i) z); have h2 := hf.1 z
        have := abs_sub (f (lInfComp (π i) z)) (f z)
        linarith
      · rw [indicator_of_notMem hz, add_zero]
        have hd : dist (lInfComp (π i) z) z ≤ η / 3 := by
          by_contra hc
          exact hz (ofReal_lt_lInfModulus_of_lt_dist (hπ i) (by positivity) (not_le.1 hc))
        exact (BL1.abs_sub_le hf _ _).trans (by linarith)
    calc |∫ z, f (lInfComp (π i) z) ∂L i - ∫ z, f z ∂L i|
        = |∫ z, (f (lInfComp (π i) z) - f z) ∂L i| := by rw [integral_sub hi1 hi2]
      _ ≤ ∫ z, |f (lInfComp (π i) z) - f z| ∂L i := abs_integral_le_integral_abs
      _ ≤ ∫ z, (η / 3 + B.indicator (fun _ => (2 : ℝ)) z) ∂L i :=
          integral_mono (hi1.sub hi2).abs
            ((integrable_const _).add ((integrable_const _).indicator hB)) hpt
      _ = η / 3 + 2 * (L i B).toReal := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),
            integral_indicator_const _ hB]
          simp [Measure.real, mul_comm]
      _ ≤ η := by linarith

/-- **Theorem 2.8.2, (i) ⇒ (ii)**, equicontinuity part (p. 259, proof p. 260), in `ℓ^∞(T)` for
an arbitrary index set `T`, arbitrary `ρ_i : T × T → [0, ∞]`, arbitrary processes `X_{a,i}` and
Borel limit laws `L_i`: if `sup_{h ∈ BL₁} |E* h(X_{a,i}) − ∫ h dL_i| → 0` uniformly in `i`
(uniform Donsker) and the limits satisfy the probability form of uniform pre-Gaussianity
(`hlim`), then `X_{a,i}` is asymptotically `ρ_i`-equicontinuous uniformly in `i`.

As in the book, the proof applies the uniform convergence to the truncated moduli
`h_i = (sup_{ρ_i(s,t) < δ} |z(s) − z(t)|) ∧ c ∈ 2 BL₁`. The probability form of
pre-Gaussianity is weaker than the book's expectation form. The remaining assertion of (ii),
uniform total boundedness, follows from uniform pre-Gaussianity by Sudakov's inequality A.2.6:
see `exists_packingNumber_le_of_uniformPreGaussian`
(`EmpiricalProcess.Statistics.UniformPreGaussianEntropy`). -/
theorem exists_eventually_measure_lInfModulus_le (ρ : ι → T → T → ℝ≥0∞)
    (hBL : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ i, outerBLDist (μ a i) (X a i) (L i) ≤ ε)
    (hlim : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
      L i {z | ENNReal.ofReal x < lInfModulus (ρ i) δ z} ≤ ENNReal.ofReal η) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ a in l, ∀ i,
      μ a i {ω | ENNReal.ofReal x < lInfModulus (ρ i) δ (X a i ω)} ≤ ENNReal.ofReal η := by
  intro x hx η hη
  set c := min x 1 with hc_def
  have hc0 : 0 < c := lt_min hx one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcx : c ≤ x := min_le_left _ _
  obtain ⟨δ, hδ, hL⟩ := hlim (c * η / 4) (by positivity) (η / 4) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hBL (c * η / 4) (by positivity)] with a ha i
  set A := {ω | ENNReal.ofReal x < lInfModulus (ρ i) δ (X a i ω)}
  set h := fun z => lInfTruncModulus (ρ i) δ c z / 2
  have hh : h ∈ BL1 (LInf T) := half_lInfTruncModulus_mem_BL1 (ρ i) δ hc0.le (by linarith)
  have hcont : Continuous h := (continuous_lInfTruncModulus (ρ i) δ c).div_const 2
  have h1 := abs_outerExp_sub_le_outerBLDist (μ := μ a i) (L := L i) hh (X a i)
  set B := {z : LInf T | ENNReal.ofReal (c * η / 4) < lInfModulus (ρ i) δ z}
  have hB : MeasurableSet B := (isOpen_lt_lInfModulus _ _ _).measurableSet
  have hLB : (L i B).toReal ≤ η / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hL i)
  have hint : Integrable h (L i) :=
    integrable_of_continuous_of_abs_le_lInf hcont hh.1
  have h2 : ∫ z, h z ∂L i ≤ c * η / 4 := by
    have hpt : ∀ z, h z ≤ (c * η / 4 + B.indicator (fun _ => c) z) / 2 := fun z =>
      div_le_div_of_nonneg_right (lInfTruncModulus_le_add_indicator hc0.le (by positivity) z)
        zero_le_two
    calc ∫ z, h z ∂L i ≤ ∫ z, (c * η / 4 + B.indicator (fun _ => c) z) / 2 ∂L i :=
          integral_mono hint (((integrable_const _).add
            ((integrable_const _).indicator hB)).div_const 2) hpt
      _ = (c * η / 4 + c * (L i B).toReal) / 2 := by
          rw [integral_div, integral_add (integrable_const _) ((integrable_const _).indicator hB),
            integral_indicator_const _ hB]
          simp [Measure.real, mul_comm]
      _ ≤ c * η / 4 := by nlinarith
  have hbA : IsBoundedMap (A.indicator fun _ => c / 2) := ⟨c / 2, fun ω => by
    by_cases hω : ω ∈ A <;> simp [hω, abs_of_pos (half_pos hc0), (half_pos hc0).le]⟩
  have hbh : IsBoundedMap fun ω => h (X a i ω) := ⟨1, fun ω => hh.1 _⟩
  have h3 : c / 2 * (μ a i A).toReal ≤ outerExp (μ a i) fun ω => h (X a i ω) := by
    rw [← outerExp_indicator_const A (half_pos hc0).le]
    refine outerExp_mono hbA hbh fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      show c / 2 ≤ lInfTruncModulus (ρ i) δ c (X a i ω) / 2
      rw [lInfTruncModulus_eq_of_le hc0.le ((ENNReal.ofReal_le_ofReal hcx).trans hω.le)]
    · rw [indicator_of_notMem hω]
      exact div_nonneg (lInfTruncModulus_nonneg _ _ _ _) zero_le_two
  have h4 : (μ a i A).toReal ≤ η := by
    have h5 := (abs_le.1 h1).2
    have h6 := ha i
    have : c / 2 * (μ a i A).toReal ≤ c / 2 * η := by nlinarith
    exact le_of_mul_le_mul_left this (half_pos hc0)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).2 h4

end Theorem282


/-! ### Uniform square integrability of the envelope -/

section UniformEnvelope

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*}

/-- **Uniform square integrability** of an envelope `F` (p. 260):
`lim_{M → ∞} sup_{P ∈ 𝒫} P F² 1{F > M} = 0`, for a family `P : ι → Measure 𝒳`. -/
def IsUniformlySqIntegrable (P : ι → Measure 𝒳) (F : 𝒳 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ i,
    ∫⁻ z, ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z) ∂P i ≤ ENNReal.ofReal ε

omit [MeasurableSpace 𝒳] in
theorem ofReal_sqTail_eq (F : 𝒳 → ℝ) (M : ℝ) (z : 𝒳) :
    ENNReal.ofReal (sqTail F M z) =
      4 * ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z) := by
  by_cases hz : M < F z
  · rw [sqTail, indicator_of_mem (show z ∈ {z | F z ≤ M}ᶜ from not_le.2 hz),
      indicator_of_mem (show z ∈ {z | M < F z} from hz), ENNReal.ofReal_mul (by norm_num)]
    simp
  · rw [sqTail, indicator_of_notMem (show z ∉ {z | F z ≤ M}ᶜ from fun h => h (not_lt.1 hz)),
      indicator_of_notMem (show z ∉ {z | M < F z} from hz)]
    simp

omit [MeasurableSpace 𝒳] in
/-- The tail beyond a larger level is smaller. -/
theorem ofReal_indicator_sq_anti {F : 𝒳 → ℝ} {M M' : ℝ} (h : M ≤ M') (z : 𝒳) :
    ENNReal.ofReal ({z | M' < F z}.indicator (fun z => F z ^ 2) z) ≤
      ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z) := by
  by_cases hz : M' < F z
  · rw [indicator_of_mem (show z ∈ {z | M' < F z} from hz),
      indicator_of_mem (show z ∈ {z | M < F z} from h.trans_lt hz)]
  · rw [indicator_of_notMem (show z ∉ {z | M' < F z} from hz)]
    simp

omit [MeasurableSpace 𝒳] in
/-- `F² ≤ (M⁺)² + F² 1{F > M}` for `F ≥ 0`. -/
theorem sq_le_add_indicator {F : 𝒳 → ℝ} (hF0 : ∀ z, 0 ≤ F z) (M : ℝ) (z : 𝒳) :
    F z ^ 2 ≤ max M 0 ^ 2 + {z | M < F z}.indicator (fun z => F z ^ 2) z := by
  by_cases hz : M < F z
  · rw [indicator_of_mem (show z ∈ {z | M < F z} from hz)]
    nlinarith [sq_nonneg (max M 0)]
  · rw [indicator_of_notMem (show z ∉ {z | M < F z} from hz), add_zero]
    have h1 := hF0 z
    have h2 : F z ≤ max M 0 := (not_lt.1 hz).trans (le_max_left _ _)
    nlinarith

variable {P : ι → Measure 𝒳} [∀ i, IsProbabilityMeasure (P i)]

/-- Under uniform square integrability, `sup_P P F² ≤ (M⁺)² + 1` for a suitable `M` (proof of
Theorem 2.8.4, p. 263: "the first condition implies that `sup_P ‖F‖_{P,2} < ∞`"). -/
theorem IsUniformlySqIntegrable.exists_lintegral_sq_le {F : 𝒳 → ℝ}
    (hSI : IsUniformlySqIntegrable P F) (hF0 : ∀ z, 0 ≤ F z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂P i ≤ ENNReal.ofReal B := by
  obtain ⟨M, hM⟩ := hSI 1 one_pos
  refine ⟨max M 0 ^ 2 + 1, by positivity, fun i => ?_⟩
  calc ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂P i
      ≤ ∫⁻ z, (ENNReal.ofReal (max M 0 ^ 2) +
          ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z)) ∂P i :=
        lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (sq_le_add_indicator hF0 M z)).trans
          ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (max M 0 ^ 2) +
          ∫⁻ z, ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z) ∂P i := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (max M 0 ^ 2) + ENNReal.ofReal 1 := by gcongr; exact hM i
    _ = ENNReal.ofReal (max M 0 ^ 2 + 1) := (ENNReal.ofReal_add (by positivity) zero_le_one).symm

theorem memLp_two_of_lintegral_sq_ne_top {Q : Measure 𝒳} {F : 𝒳 → ℝ} (hFm : Measurable F)
    (h : ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂Q ≠ ⊤) : MemLp F 2 Q := by
  refine (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2
    ⟨(hFm.pow_const 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  exact lt_top_iff_ne_top.2 h

/-- Under uniform square integrability, `F ∈ L₂(P)` for every `P` and `sup_P P F² ≤ B`. -/
theorem IsUniformlySqIntegrable.exists_integral_sq_le {F : 𝒳 → ℝ}
    (hSI : IsUniformlySqIntegrable P F) (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, MemLp F 2 (P i) ∧ ∫ z, F z ^ 2 ∂P i ≤ B := by
  obtain ⟨B, hB0, hB⟩ := hSI.exists_lintegral_sq_le hF0
  refine ⟨B, hB0, fun i => ?_⟩
  have hfin : ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂P i ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB i)
  have hmem := memLp_two_of_lintegral_sq_ne_top hFm hfin
  refine ⟨hmem, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
    (hFm.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB0 (hB i)

/-- `sup_P P(F + 1)² < ∞` under uniform square integrability. -/
theorem IsUniformlySqIntegrable.exists_lintegral_add_one_sq_le {F : 𝒳 → ℝ}
    (hSI : IsUniformlySqIntegrable P F) (hF0 : ∀ z, 0 ≤ F z) :
    ∃ G : ℝ≥0∞, G ≠ ⊤ ∧ ∀ i, ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P i ≤ G := by
  obtain ⟨B, hB0, hB⟩ := hSI.exists_lintegral_sq_le hF0
  refine ⟨2 * ENNReal.ofReal B + ENNReal.ofReal 2,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩, fun i => ?_⟩
  calc ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P i
      ≤ ∫⁻ z, (2 * ENNReal.ofReal (F z ^ 2) + ENNReal.ofReal 2) ∂P i := by
        refine lintegral_mono fun z => ?_
        calc ENNReal.ofReal ((F z + 1) ^ 2) ≤ ENNReal.ofReal (2 * F z ^ 2 + 2) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (F z - 1)])
          _ ≤ ENNReal.ofReal (2 * F z ^ 2) + ENNReal.ofReal 2 := ENNReal.ofReal_add_le
          _ = 2 * ENNReal.ofReal (F z ^ 2) + ENNReal.ofReal 2 := by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ = 2 * ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂P i + ENNReal.ofReal 2 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 2 * ENNReal.ofReal B + ENNReal.ofReal 2 := by gcongr; exact hB i

end UniformEnvelope

/-! ### Theorem 2.8.3 for VC-subgraph classes: uniform asymptotic equicontinuity -/

section UniformVC

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} {P : ι → Measure 𝒳}
  [∀ i, IsProbabilityMeasure (P i)]

/-- **Uniform law of large numbers for squared differences** (the step of the proof of
Theorem 2.8.3, p. 262, that uses Theorem 2.8.1). For a countable VC-subgraph class with a
measurable envelope `F ≥ 0` that is square integrable uniformly in `P`,
`E_P sup_{f, g ∈ 𝓖} |(ℙₙ − P)(f − g)²| → 0` uniformly in `P`. The book obtains this from the
uniform Glivenko–Cantelli Theorem 2.8.1; here it is the uniform version of the library's
`tendsto_lintegral_sup_sq_sub`, whose bound for fixed `n` and `M` depends on `P` only through
`P(F + 1)²` and `P F² 1{F > M}`. -/
theorem eventually_lintegral_sqDev_le_uniform {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {V : ℕ}
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (h𝓖F : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hSI : IsUniformlySqIntegrable P F) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      ∫⁻ y, sqDev (P i) 𝓖 y ∂(Measure.pi fun _ : Fin n => P i) ≤ ENNReal.ofReal κ := by
  obtain ⟨M₀, hM₀⟩ := hSI (κ / 16) (by positivity)
  set M : ℝ := max M₀ 1 with hM_def
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := exists_lintegral_symmetrizedSup_sqTruncClass_le (𝒳 := 𝒳) V hM
  obtain ⟨G, hG, hGb⟩ := hSI.exists_lintegral_add_one_sq_le hF0
  obtain ⟨B, -, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  set C := C₁ + C₂ * G with hC_def
  have hCfin : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC₁, ENNReal.mul_ne_top hC₂ hG⟩
  have hrate : Tendsto (fun n : ℕ => 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ * C)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h1 (Or.inr hCfin))
      (a := 2) (Or.inr ENNReal.ofNat_ne_top)
    simpa using h2
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hrate) (ENNReal.ofReal (κ / 2))
    (ENNReal.ofReal_pos.2 (by positivity)), eventually_gt_atTop 0] with n hn1 hn i
  have htail : ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P i ≤ ENNReal.ofReal (κ / 4) := by
    simp_rw [ofReal_sqTail_eq]
    rw [lintegral_const_mul' _ _ (by norm_num)]
    calc 4 * ∫⁻ z, ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z) ∂P i
        ≤ 4 * ENNReal.ofReal (κ / 16) := by
          gcongr
          exact (lintegral_mono fun z => ofReal_indicator_sq_anti (le_max_left _ _) z).trans
            (hM₀ i)
      _ = ENNReal.ofReal (κ / 4) := by
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  calc ∫⁻ y, sqDev (P i) 𝓖 y ∂(Measure.pi fun _ : Fin n => P i)
      ≤ 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C₁ + C₂ * ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P i)) +
        2 * ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P i :=
        lintegral_sup_sq_sub_le (P i) h𝓖c h𝓖m hFm (hB i).1 h𝓖F hn
          (hC 𝓖 F hFm hF0 h𝓖m h𝓖F hV hn)
    _ ≤ 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ * C) + 2 * ENNReal.ofReal (κ / 4) := by
        have hCi : C₁ + C₂ * ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P i ≤ C := by
          rw [hC_def]; gcongr; exact hGb i
        gcongr
    _ ≤ ENNReal.ofReal (κ / 2) + 2 * ENNReal.ofReal (κ / 4) := by gcongr
    _ = ENNReal.ofReal κ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Uniform asymptotic equicontinuity from a uniform law of large numbers** (proof of
Theorem 2.8.3, p. 262; the uniform version of the library's
`eventually_measure_empModulus_le`, proof of Theorem 2.5.2, p. 193): for a countable
VC-subgraph class with envelope `F ≥ 0`, `F ∈ L₂(P)` with `sup_P P F² ≤ B`, and the uniform law
of large numbers for the squared differences, for every `x, η > 0` there is `δ > 0` such that
eventually, for every `P` in the family,
`Pⁿ(sup_{f, g ∈ 𝓖, ‖f − g‖_{P,2} < δ} |𝔾_{n,P}(f − g)| > x) ≤ η`. -/
theorem eventually_measure_empModulus_le_of_uniformULLN (V : ℕ) {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V)
    (hF2 : ∀ i, MemLp F 2 (P i)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i, ∫ z, F z ^ 2 ∂P i ≤ B)
    (hULLN : ∀ κ : ℝ, 0 < κ → ∀ᶠ n : ℕ in atTop, ∀ i,
      ∫⁻ y, sqDev (P i) 𝓖 y ∂(Measure.pi fun _ : Fin n => P i) ≤ ENNReal.ofReal κ)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ i,
      (Measure.pi fun _ : Fin n => P i) {y | ENNReal.ofReal x < empModulus (P i) 𝓖 δ y} ≤
        η := by
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n i => hηt ▸ le_top⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hper⟩ := exists_lintegral_rademacher_pairs_le (𝒳 := 𝒳) V
  have hper' : ∀ {n : ℕ} (y : Fin n → 𝒳), 0 < n → _ := fun {n} y hn =>
    hper y 𝓖 F hn hFm hF0 h𝓖m hF hV
  set ηr := η.toReal
  have hηr : 0 < ηr := ENNReal.toReal_pos hη.ne' hηt
  set ε := ηr * x with hε
  have hε0 : 0 < ε := mul_pos hηr hx
  set t := ε / (3 * (C₂ * (B + 1) + 1)) with ht
  have ht0 : 0 < t := div_pos hε0 (by positivity)
  set M₁ := C₁ + C₂ / (2 * t) + 1 with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  set δ := ε / (15 * M₁) with hδ
  have hδ0 : 0 < δ := div_pos hε0 (by positivity)
  set κ := ε * δ / (3 * M₁) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨δ, hδ0, ?_⟩
  filter_upwards [hULLN κ hκ0, eventually_gt_atTop 0] with n hn hn0 i
  set Pn := Measure.pi fun _ : Fin n => P i
  have hreal : 2 * (M₁ * (2 * δ + (κ / δ + δ) / 2) + C₂ * t / 4 * (B + 1)) ≤ ε := by
    have e1 : M₁ * δ = ε / 15 := by rw [hδ]; field_simp
    have e2 : M₁ * (κ / δ) = ε / 3 := by rw [hκ]; field_simp
    have e3 : C₂ * t * (B + 1) ≤ ε / 3 := by
      have : C₂ * t * (B + 1) ≤ (C₂ * (B + 1) + 1) * t := by nlinarith
      rw [ht] at this ⊢
      calc C₂ * (ε / (3 * (C₂ * (B + 1) + 1))) * (B + 1)
          ≤ (C₂ * (B + 1) + 1) * (ε / (3 * (C₂ * (B + 1) + 1))) := this
        _ = ε / 3 := by field_simp
    nlinarith
  have hint : ∫⁻ y, empModulus (P i) 𝓖 δ y ∂Pn ≤ ENNReal.ofReal ε := by
    refine (lintegral_empModulus_le h𝓖c h𝓖m hFm hF0 hF (hF2 i) hC₁ hC₂ hper' hδ0 ht0
      hn0).trans ?_
    calc 2 * (ENNReal.ofReal M₁ * (2 * ENNReal.ofReal δ + ((∫⁻ y, sqDev (P i) 𝓖 y ∂Pn) /
            ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
          ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal (∫ z, F z ^ 2 ∂P i) + 1))
        ≤ 2 * (ENNReal.ofReal M₁ * (2 * ENNReal.ofReal δ + (ENNReal.ofReal κ /
            ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) +
          ENNReal.ofReal (C₂ * t / 4) * (ENNReal.ofReal B + 1)) := by
          gcongr
          · exact hn i
          · exact hB i
      _ = ENNReal.ofReal (2 * (M₁ * (2 * δ + (κ / δ + δ) / 2) + C₂ * t / 4 * (B + 1))) :=
          ennreal_bound_eq_ofReal hM₁0.le hB0 (by positivity) hκ0.le hδ0
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hreal
  have hZm := measurable_empModulus (P i) h𝓖c h𝓖m δ n
  calc Pn {y | ENNReal.ofReal x < empModulus (P i) 𝓖 δ y}
      ≤ Pn {y | ENNReal.ofReal x ≤ empModulus (P i) 𝓖 δ y} :=
        measure_mono fun y (hy : ENNReal.ofReal x < empModulus (P i) 𝓖 δ y) =>
          show ENNReal.ofReal x ≤ empModulus (P i) 𝓖 δ y from hy.le
    _ ≤ (∫⁻ y, empModulus (P i) 𝓖 δ y ∂Pn) / ENNReal.ofReal x :=
        meas_ge_le_lintegral_div hZm.aemeasurable (ENNReal.ofReal_pos.2 hx).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ε / ENNReal.ofReal x := by gcongr
    _ = η := by
        rw [← ENNReal.ofReal_div_of_pos hx, hε, mul_div_cancel_right₀ _ hx.ne',
          ENNReal.ofReal_toReal hηt]

/-- **Theorem 2.8.3, asymptotic equicontinuity part, for VC-subgraph classes** (p. 262). Let
`𝓖` be a countable class of measurable functions whose subgraphs shatter no set of more than
`V` points (so that `𝓖` satisfies the uniform entropy condition, Theorem 2.6.7), with a
measurable envelope `F ≥ 0` that is square integrable uniformly in `P` over a family
`P : ι → Measure 𝒳` of probability measures. Then the empirical process is asymptotically
`L₂(P)`-equicontinuous uniformly in `P`: for every `x, η > 0` there is `δ > 0` such that
eventually, for every `i`,
`P_iⁿ(sup_{f, g ∈ 𝓖, ‖f − g‖_{P_i,2} < δ} |𝔾_{n,P_i}(f − g)| > x) ≤ η`.

Deviations: the book's class is `P`-measurable for every `P` and satisfies the general uniform
entropy condition; here it is countable and VC-subgraph (this file's Donsker theorem for
uniform entropy is proved through Theorem 2.6.7). The modulus is taken over pairs with
`‖f − g‖_{P,2} < δ`, as in the book's proof (`𝓕_{δ,P}`, p. 262); since
`ρ_P(f − g) = ‖f − g − P(f − g)‖_{P,2} ≤ ‖f − g‖_{P,2}`, this conclusion is weaker than
asymptotic equicontinuity for the book's `ρ_P` (p. 259), and it is the form that feeds
`eventually_outerBLDist_lInf_le` with `ρ_i` the `L₂(P_i)` distance. -/
theorem eventually_measure_empModulus_le_of_vc_uniform (V : ℕ) {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V)
    (hSI : IsUniformlySqIntegrable P F) {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ i,
      (Measure.pi fun _ : Fin n => P i) {y | ENNReal.ofReal x < empModulus (P i) 𝓖 δ y} ≤
        η := by
  obtain ⟨B, hB0, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  exact eventually_measure_empModulus_le_of_uniformULLN V h𝓖c h𝓖m hFm hF0 hF hV
    (fun i => (hB i).1) hB0 (fun i => (hB i).2)
    (fun κ hκ => eventually_lintegral_sqDev_le_uniform h𝓖c h𝓖m hV hFm hF0 hF hSI hκ) hx hη

end UniformVC


/-! ### Theorem 2.8.3 for VC-subgraph classes: uniform total boundedness -/


section UniformTB

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} {P : ι → Measure 𝒳}
  [∀ i, IsProbabilityMeasure (P i)]

/-- **Theorem 2.8.3, uniform total boundedness, for VC-subgraph classes** (p. 262, last
paragraph of the proof: "`sup_Q N(ε, 𝓕, ρ_Q)` is still finite if `Q` also ranges over `𝒫`").
For a class of measurable functions whose subgraphs shatter no set of more than `V` points,
with a measurable envelope `F ≥ 0` with `F ∈ L₂(P)` and `sup_P P F² ≤ B` (implied by uniform
square integrability, `IsUniformlySqIntegrable.exists_integral_sq_le`), for every `ε > 0`
there is `N` such that for every `P` in the family the class has an `ε`-net in `L₂(P)`
consisting of at most `N` of its members. Since `ρ_P ≤ ‖·‖_{P,2}`, `L₂(P)` nets are also
`ρ_P` nets, so this is stronger than the book's `sup_P N(ε, 𝓕, ρ_P) < ∞`. -/
theorem exists_card_le_net_of_vc_uniform (V : ℕ) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V)
    (hF2 : ∀ i, MemLp F 2 (P i)) {B : ℝ} (hB0 : 0 ≤ B) (hFB : ∀ i, ∫ z, F z ^ 2 ∂P i ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧ (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (P i) < ENNReal.ofReal ε := by
  have hB : ∀ i, MemLp F 2 (P i) ∧ ∫ z, F z ^ 2 ∂P i ≤ B := fun i => ⟨hF2 i, hFB i⟩
  set G : 𝒳 → ℝ := fun z => F z + 1 with hGdef
  have hGm : Measurable G := hFm.add_const 1
  have hG0 : ∀ z, 0 ≤ G z := fun z => by have := hF0 z; positivity
  have hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z := fun f hf z =>
    (hF f hf z).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨K, -, hK⟩ := exists_lpPackingNumber_le_of_vcSubgraph V one_pos (r := 2) one_le_two
  set Sb : ℝ := (2 * B + 2) ^ (1 / (2 : ℝ)) with hSb
  have hSb0 : 0 < Sb := Real.rpow_pos_of_pos (by positivity) _
  set ε' := min (1 / 2) (ε / (2 * Sb)) with hε'def
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set R : ℝ := K * (1 / ε') ^ ((2 : ℝ) * (V + 1)) with hR
  refine ⟨⌈R⌉₊, fun i => ?_⟩
  have hG2 : MemLp G 2 (P i) := (hB i).1.add (memLp_const 1)
  have hGi : Integrable (fun x => G x ^ (2 : ℝ)) (P i) := by
    simpa only [Real.rpow_two] using hG2.integrable_sq
  set I := ∫ x, G x ^ (2 : ℝ) ∂P i with hIdef
  have hI1 : 1 ≤ I := by
    have h1 : ∀ x, (1 : ℝ) ≤ G x ^ (2 : ℝ) := fun x => by
      rw [Real.rpow_two]
      have : 1 ≤ G x := le_add_of_nonneg_left (hF0 x)
      nlinarith
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂P i := by simp
      _ ≤ I := integral_mono (integrable_const 1) hGi h1
  have hIpos : 0 < I := lt_of_lt_of_le one_pos hI1
  have hIB : I ≤ 2 * B + 2 := by
    have hF2i : Integrable (fun x => F x ^ 2) (P i) := (hB i).1.integrable_sq
    calc I ≤ ∫ x, (2 * F x ^ 2 + 2) ∂P i := by
          refine integral_mono hGi ((hF2i.const_mul 2).add (integrable_const 2)) fun x => ?_
          simp only [hGdef, Real.rpow_two]
          nlinarith [sq_nonneg (F x - 1)]
      _ = 2 * ∫ x, F x ^ 2 ∂P i + 2 := by
          rw [integral_add (hF2i.const_mul 2) (integrable_const 2), integral_const_mul]
          simp
      _ ≤ 2 * B + 2 := by linarith [(hB i).2]
  set s := I ^ (1 / (2 : ℝ)) with hsdef
  have hs : 0 < s := Real.rpow_pos_of_pos hIpos _
  have hsS : s ≤ Sb := Real.rpow_le_rpow hIpos.le hIB (by norm_num)
  have hε's : ε' * s < ε := by
    have h1 : ε' * s ≤ ε / (2 * Sb) * Sb :=
      mul_le_mul (min_le_right _ _) hsS hs.le (by positivity)
    have h2 : ε / (2 * Sb) * Sb = ε / 2 := by field_simp
    linarith
  have hbound := hK (P i) 𝓕 G hGm hG0 h𝓕m hG hV hGi hIpos ε' hε'0 hε'1
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2] at hbound
  have hN : lpPackingNumber 2 (P i) (ENNReal.ofReal (ε' * s)) 𝓕 ≤ (⌈R⌉₊ : ℕ∞) := by
    refine ENat.toENNReal_le.1 ?_
    refine hbound.trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
  obtain ⟨S, hS, hcard, hnet⟩ := exists_finset_net_of_lpPackingNumber_le hN
  refine ⟨S, hcard, hS, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hnet f hf
  exact ⟨g, hg, hfg.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hε's)⟩

end UniformTB

/-! ### A uniform law of large numbers under the uniform entropy condition -/

section UniformGC

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} {P : ι → Measure 𝒳}
  [∀ i, IsProbabilityMeasure (P i)]

/-- **Uniform Glivenko–Cantelli in mean** (§2.8.1, a variant of Theorem 2.8.1, p. 258). For a
countable class of measurable functions with a measurable envelope `F`, finite uniform entropy
integral `J(2, 𝓕 | F)` (the library's form, p. 330) and `sup_P ‖F‖_{P,2} ≤ B < ∞`,
`sup_P E_P ‖ℙₙ − P‖_𝓕 → 0`; more precisely
`E_P ‖ℙₙ − P‖_𝓕 ≤ 2 (1 + K J(2, 𝓕 | F)) B / √n` for every `P`, with the universal constant
`K = rademacherConst` of Theorem 2.14.1 (`lintegral_empiricalSup_le_uniformEntropy`).

Deviations from Theorem 2.8.1: the book assumes the `L₁` entropy condition
`sup_{Q ∈ 𝒬ₙ} log N(ε ‖F‖_{Q,1}, 𝓕, L₁(Q)) = o(n)` and a uniformly integrable envelope, and
concludes uniform outer almost sure convergence (`sup_P P*(sup_{m ≥ n} ‖ℙ_m − P‖_𝓕 > ε) → 0`).
Here the stronger `L₂` uniform entropy condition and a uniformly bounded `‖F‖_{P,2}` give
uniform convergence in mean (hence in probability, by Markov's inequality), with a rate. -/
theorem eventually_lintegral_empiricalSup_le_uniform {𝓕 : Set (𝒳 → ℝ)} (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hJ : uniformEntropyIntegral 𝓕 F 2 ≠ ⊤)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hFB : ∀ i, eLpNorm F 2 (P i) ≤ B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      ∫⁻ y, empiricalSup (P i) 𝓕 n y ∂(Measure.pi fun _ : Fin n => P i) ≤ ε := by
  set C := 2 * (1 + (rademacherConst : ℝ≥0∞) * uniformEntropyIntegral 𝓕 F 2) * B with hC
  have hCfin : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hJ⟩)) hB
  have hrate : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹ * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hCfin)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hrate) ε hε, eventually_gt_atTop 0]
    with n hn hn0 i
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hK := lintegral_empiricalSup_le_uniformEntropy (P i) h𝓕c h𝓕m hFm h𝓕F hn0
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hK
  have hK' : ENNReal.ofReal (Real.sqrt n) *
      ∫⁻ y, empiricalSup (P i) 𝓕 n y ∂(Measure.pi fun _ : Fin n => P i) ≤ C :=
    hK.trans (by rw [hC]; gcongr; exact hFB i)
  calc ∫⁻ y, empiricalSup (P i) 𝓕 n y ∂(Measure.pi fun _ : Fin n => P i)
      = ENNReal.ofReal (Real.sqrt n)⁻¹ * (ENNReal.ofReal (Real.sqrt n) *
          ∫⁻ y, empiricalSup (P i) 𝓕 n y ∂(Measure.pi fun _ : Fin n => P i)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), inv_mul_cancel₀ hs.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * C := by gcongr
    _ ≤ ε := hn

end UniformGC


/-! ### Non-vacuity: a bounded VC-subgraph class, uniformly over all laws on `ℝ` -/

section Examples

/-- The countable class `{x ↦ q 1{x ≥ q} : q ∈ ℚ ∩ [0, 1]}` on `ℝ` (a subclass of the class
`{x ↦ t 1{F(x) ≥ t}}` of Lemma 2.6.18, p. 213, with `F = id`), with envelope `1`. -/
noncomputable def unitLevelClass : Set (ℝ → ℝ) :=
  (fun q : ℚ => levelIndicator id (q : ℝ)) '' {q : ℚ | 0 ≤ q ∧ q ≤ 1}

theorem unitLevelClass_countable : unitLevelClass.Countable :=
  (Set.to_countable _).image _

theorem measurable_of_mem_unitLevelClass {f : ℝ → ℝ} (hf : f ∈ unitLevelClass) :
    Measurable f := by
  obtain ⟨q, -, rfl⟩ := hf
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

theorem abs_le_one_of_mem_unitLevelClass {f : ℝ → ℝ} (hf : f ∈ unitLevelClass) (z : ℝ) :
    |f z| ≤ 1 := by
  obtain ⟨q, ⟨hq0, hq1⟩, rfl⟩ := hf
  have h0 : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have h1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  simp only [levelIndicator]
  split_ifs <;> simp [abs_of_nonneg h0, h1]

theorem card_le_two_of_shatters_unitLevelClass (s : Finset (ℝ × ℝ))
    (hs : Shatters (subgraph '' unitLevelClass) s) : s.card ≤ 2 := by
  by_contra h
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
  refine not_shatters_subgraph_levelIndicatorClass (id : ℝ → ℝ) t htc ?_
  refine (hs.mono_right hts).mono_left (image_mono ?_)
  rintro _ ⟨q, -, rfl⟩
  exact ⟨q, rfl⟩

/-- The constant envelope `1` is square integrable uniformly over every family of laws. -/
theorem isUniformlySqIntegrable_one {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*}
    (P : ι → Measure 𝒳) : IsUniformlySqIntegrable P (fun _ : 𝒳 => (1 : ℝ)) := by
  intro ε hε
  refine ⟨1, fun i => ?_⟩
  simp

variable {ι : Type*} (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]

/-- **Non-vacuity of `eventually_measure_empModulus_le_of_vc_uniform`**: the empirical process
of `unitLevelClass` is asymptotically `L₂(P)`-equicontinuous uniformly over an arbitrary family
of probability measures on `ℝ` (for instance all of them). -/
theorem unitLevelClass_uniform_equicontinuous {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ i,
      (Measure.pi fun _ : Fin n => P i)
        {y | ENNReal.ofReal x < empModulus (P i) unitLevelClass δ y} ≤ η :=
  eventually_measure_empModulus_le_of_vc_uniform 2 unitLevelClass_countable
    (fun _ hf => measurable_of_mem_unitLevelClass hf) measurable_const (fun _ => zero_le_one)
    (fun _ hf z => abs_le_one_of_mem_unitLevelClass hf z)
    card_le_two_of_shatters_unitLevelClass (isUniformlySqIntegrable_one P) hx hη

/-- **Non-vacuity of `exists_card_le_net_of_vc_uniform`**: `unitLevelClass` is totally bounded
in `L₂(P)` uniformly over an arbitrary family of probability measures on `ℝ`. -/
theorem unitLevelClass_uniform_net {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i, ∃ S : Finset (ℝ → ℝ), S.card ≤ N ∧ (S : Set (ℝ → ℝ)) ⊆ unitLevelClass ∧
      ∀ f ∈ unitLevelClass, ∃ g ∈ S, eLpNorm (f - g) 2 (P i) < ENNReal.ofReal ε :=
  exists_card_le_net_of_vc_uniform 2 (fun _ hf => measurable_of_mem_unitLevelClass hf)
    measurable_const (fun _ => zero_le_one) (fun _ hf z => abs_le_one_of_mem_unitLevelClass hf z)
    card_le_two_of_shatters_unitLevelClass (fun _ => memLp_const 1) zero_le_one
    (fun i => by simp) hε

/-- **Non-vacuity of `eventually_lintegral_empiricalSup_le_uniform`**: `unitLevelClass` is
Glivenko–Cantelli in mean uniformly over an arbitrary family of probability measures on `ℝ`. -/
theorem unitLevelClass_uniform_gc {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      ∫⁻ y, empiricalSup (P i) unitLevelClass n y ∂(Measure.pi fun _ : Fin n => P i) ≤ ε :=
  eventually_lintegral_empiricalSup_le_uniform unitLevelClass_countable
    (fun _ hf => measurable_of_mem_unitLevelClass hf) (measurable_const (a := (1 : ℝ)))
    (fun _ hf z => abs_le_one_of_mem_unitLevelClass hf z)
    (uniformEntropyIntegral_lt_top_of_vcSubgraph 2 measurable_const (fun _ => zero_le_one)
      (fun _ hf => measurable_of_mem_unitLevelClass hf)
      (fun _ hf z => abs_le_one_of_mem_unitLevelClass hf z)
      card_le_two_of_shatters_unitLevelClass 2).ne
    ENNReal.one_ne_top (fun i => by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]; simp) hε

end Examples


/-! ### Non-vacuity of the `ℓ^∞(T)` forms of Theorem 2.8.2 (degenerate instance) -/

section TrivialExample

variable {T ι : Type*}

theorem lInfModulus_zero (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞) : lInfModulus ρ δ 0 = 0 := by
  simp [lInfModulus]

/-- **Non-vacuity of `eventually_outerBLDist_lInf_le`** (degenerate instance): the zero process
on a one-point space with limits `δ₀`, for any `ρ_i` with `ρ_i(t, t) = 0` (`π_i = id`). -/
theorem zero_process_hypotheses_lInf (ρ : ι → T → T → ℝ≥0∞) (hρ : ∀ i t, ρ i t t = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ _ : ℕ in atTop, ∀ _ : ι,
      outerBLDist (Measure.dirac ()) (fun _ : Unit => (0 : LInf T))
        (Measure.dirac (0 : LInf T)) ≤ ε :=
  eventually_outerBLDist_lInf_le (l := atTop) (Ω := fun _ _ => Unit)
    (μ := fun _ _ => Measure.dirac ()) (X := fun _ _ _ => 0) (L := fun _ => Measure.dirac 0) ρ
    (fun δ hδ => ⟨fun _ => id, fun i t => by show ρ i t t < δ; rw [hρ i t]; exact hδ, fun η hη =>
      Eventually.of_forall fun _ i f hf => by
        have hc : Continuous fun z => f (lInfComp id z) := hf.2.continuous.comp
          (continuous_lInfComp id)
        rw [outerExp_const, integral_dirac' _ _ hc.stronglyMeasurable]
        simp [hη.le]⟩)
    (fun x hx η hη => ⟨1, one_pos, Eventually.of_forall fun _ i => by
      simp [lInfModulus_zero]⟩)
    (fun x hx η hη => ⟨1, one_pos, fun i => by
      rw [Measure.dirac_apply' _ (isOpen_lt_lInfModulus _ _ _).measurableSet]
      simp [lInfModulus_zero]⟩)

/-- **Non-vacuity of `exists_eventually_measure_lInfModulus_le`** (degenerate instance). -/
theorem zero_process_equicontinuous_lInf (ρ : ι → T → T → ℝ≥0∞) (hρ : ∀ i t, ρ i t t = 0) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ _ : ℕ in atTop, ∀ i : ι,
      Measure.dirac () {_u : Unit | ENNReal.ofReal x <
        lInfModulus (ρ i) δ (0 : LInf T)} ≤ ENNReal.ofReal η :=
  exists_eventually_measure_lInfModulus_le (l := atTop) (Ω := fun _ _ => Unit)
    (μ := fun _ _ => Measure.dirac ()) (X := fun _ _ _ => 0) (L := fun _ => Measure.dirac 0) ρ
    (zero_process_hypotheses_lInf ρ hρ)
    (fun x hx η hη => ⟨1, one_pos, fun i => by
      rw [Measure.dirac_apply' _ (isOpen_lt_lInfModulus _ _ _).measurableSet]
      simp [lInfModulus_zero]⟩)

end TrivialExample

end EmpiricalProcess
