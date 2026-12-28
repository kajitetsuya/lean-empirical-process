/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.StableConvergence
import EmpiricalProcess.Weak.ExtendedContinuousMapping

/-!
# The stable delta method (§3.10.4)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10.4,
Theorem 3.10.17 (p. 527): if `r_n(X_n − Θ)` converges `𝒜₀`-stably and `Θ` is
`𝒜₀`-measurable, then `r_n(φ(X_n) − φ(Θ))` converges `𝒜₀`-stably to `φ'_Θ(X)`. Stable
convergence is the library's `StableConv` (`Weak/StableConvergence.lean`, §1.15): the limit is a
measure `L` on `D × Ω` for `ℬ ⊗ 𝒜₀`, and the limit of the transformed sequence is the image of
`L` under `(h, ω) ↦ (φ'_{Θ(ω)}(h), ω)`.

## Main declarations

* `stableConv_deltaMethod`: **Theorem 3.10.17**, general form; a non-vacuity example (the
  square map with `X_n = Θ + (n + 1)⁻¹ X₀`).

## Deviations and generality

* The book takes `D_φ` a linear subspace and `r_n → ∞`. Here `D_φ` is any set, the hypothesis on
  `φ` asks for the convergence only along `θ_n ∈ D_φ`, `θ_n + r_n⁻¹ h_n ∈ D_φ`, and only
  `r_n > 0` is assumed (`r_n → ∞` enters only through the hypothesis on `φ`). `E` is any normed
  space (the book: separable); `D` is second countable, i.e. separable, as in the book. `X_n`
  need not be measurable.
* The book's statement omits that `X` takes values in `D₀`, though its proof uses it ("by
  assumption"); it is added here as `∀ᵐ (h, ω) ∂L, h ∈ D₀` (`hL₀`).
* The derivative is a map `(θ, h) ↦ φ'_θ(h)` assumed jointly Borel measurable for convenience
  (the book obtains measurability of the limit through Theorem 1.11.1).
* The book's proof shows only that `g_n(√n(X_n − Θ), Θ)` converges in distribution (through
  Theorem 1.15.5 and the extended continuous mapping theorem), whereas the theorem claims stable
  convergence. Here stable convergence is proved: for each bounded `𝒜₀`-measurable `Z`, the
  triple `(r_n(X_n − Θ), Θ, Z)` converges weakly (`StableConv.weakConv_prodMk`, Theorem 1.15.5
  (i) ⇒ (ii)), the extended continuous mapping theorem (`weakConv_extended`, Theorem 1.11.1) is
  applied to `(h, θ, z) ↦ (r_n(φ(θ + r_n⁻¹ h) − φ(θ)), z)`, and the test function
  `(y, z) ↦ f(y) · max(−B, min(B, z))` gives display (1.15.1).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

section Stable

variable {D E Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [SecondCountableTopology D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 3.10.17** (stable delta method, p. 527), general form. Let `r_n > 0` and
`r_n(φ(θ_n + r_n⁻¹ h_n) − φ(θ_n)) → φ'_θ(h)` whenever `θ_n → θ ∈ D_φ`, `h_n → h ∈ D₀`,
`θ_n, θ_n + r_n⁻¹ h_n ∈ D_φ`, with `(θ, h) ↦ φ'_θ(h)` Borel measurable. If `X_n, Θ` take values
in `D_φ`, `Θ` is `𝒜₀`-measurable, and `r_n(X_n − Θ)` converges `𝒜₀`-stably to `L` with
`L`-almost all `(h, ω)` having `h ∈ D₀` (`hL₀`: omitted from the book's statement, used in its
proof "by assumption"), then `r_n(φ(X_n) − φ(Θ))` converges `𝒜₀`-stably to the
image of `L` under `(h, ω) ↦ (φ'_{Θ(ω)}(h), ω)`, the law of `φ'_Θ(X)` jointly with `ω`. -/
theorem stableConv_deltaMethod (hm : m₀ ≤ mΩ) {φ : D → E} {Dφ D₀ : Set D} {φ' : D → D → E}
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hφ : ∀ (θs h : ℕ → D) (θ h₀ : D), θ ∈ Dφ → h₀ ∈ D₀ → (∀ n, θs n ∈ Dφ) →
      (∀ n, θs n + (r n)⁻¹ • h n ∈ Dφ) → Tendsto θs atTop (𝓝 θ) → Tendsto h atTop (𝓝 h₀) →
      Tendsto (fun n => r n • (φ (θs n + (r n)⁻¹ • h n) - φ (θs n))) atTop (𝓝 (φ' θ h₀)))
    (hφ' : Measurable fun p : D × D => φ' p.1 p.2)
    {X : ℕ → Ω → D} {Θ : Ω → D} (hX : ∀ n ω, X n ω ∈ Dφ) (hΘ : ∀ ω, Θ ω ∈ Dφ)
    (hΘm : Measurable[m₀] Θ) {L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)}
    (hL₀ : ∀ᵐ p ∂L, p.1 ∈ D₀)
    (hconv : StableConv μ m₀ (fun n ω => r n • (X n ω - Θ ω)) atTop L) :
    StableConv μ m₀ (fun n ω => r n • (φ (X n ω) - φ (Θ ω))) atTop
      (@Measure.map (D × Ω) (E × Ω) (@Prod.instMeasurableSpace D Ω _ m₀)
        (@Prod.instMeasurableSpace E Ω _ m₀) (fun p => (φ' (Θ p.2) p.1, p.2)) L) := by
  classical
  intro f Z hZ hZb
  obtain ⟨B, hB⟩ := hZb
  have hLp : IsProbabilityMeasure L := hconv.isProbabilityMeasure
  have hYm : Measurable[m₀] (fun ω => (Θ ω, Z ω)) := by
    let _ : MeasurableSpace Ω := m₀
    exact hΘm.prodMk hZ
  have h1 := hconv.weakConv_prodMk hm hYm
  let mP : MeasurableSpace (D × Ω) := @Prod.instMeasurableSpace D Ω _ m₀
  let mQ : MeasurableSpace (E × Ω) := @Prod.instMeasurableSpace E Ω _ m₀
  set ψ : D × Ω → D × (D × ℝ) := fun p => (p.1, (Θ p.2, Z p.2)) with hψdef
  have hΘs : Measurable fun p : D × Ω => Θ p.2 := by
    let _ : MeasurableSpace Ω := m₀
    exact hΘm.comp measurable_snd
  have hZs : Measurable fun p : D × Ω => Z p.2 := by
    let _ : MeasurableSpace Ω := m₀
    exact hZ.comp measurable_snd
  have hψm : Measurable ψ := measurable_fst.prodMk (hΘs.prodMk hZs)
  obtain ⟨p₀, hp₀⟩ := hL₀.exists
  set G : Set (D × Ω) := (toMeasurable L {p | p.1 ∉ D₀})ᶜ with hGdef
  have hGm : MeasurableSet G := (measurableSet_toMeasurable L _).compl
  have hGsub : ∀ p ∈ G, p.1 ∈ D₀ := fun p hp => by
    by_contra h
    exact hp (subset_toMeasurable L _ h)
  have hLG : ∀ᵐ p ∂L, p ∈ G := by
    rw [ae_iff]
    simp only [hGdef, mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable]
    exact ae_iff.1 hL₀
  set ψ' : D × Ω → D × (D × ℝ) := fun p => if p ∈ G then ψ p else (p₀.1, (Θ p.2, Z p.2))
    with hψ'def
  have hψ'm : Measurable ψ' :=
    Measurable.ite hGm hψm (measurable_const.prodMk (hΘs.prodMk hZs))
  have hψψ' : ψ' =ᵐ[L] ψ := by
    filter_upwards [hLG] with p hp
    simp [hψ'def, hp]
  set D0' : Set (D × (D × ℝ)) := {x | x.1 ∈ D₀ ∧ x.2.1 ∈ Dφ} with hD0'
  have hψ'0 : ∀ p, ψ' p ∈ D0' := by
    intro p
    by_cases hp : p ∈ G
    · simp only [hψ'def, hp, ↓reduceIte, hψdef, hD0', mem_ofPred_eq]
      exact ⟨hGsub p hp, hΘ _⟩
    · simp only [hψ'def, hp, ↓reduceIte, hD0', mem_ofPred_eq]
      exact ⟨hp₀, hΘ _⟩
  have h1' : WeakConv (fun _ : ℕ => μ) (fun n ω => (r n • (X n ω - Θ ω), (Θ ω, Z ω))) atTop
      (L.map ψ') := by
    rw [Measure.map_congr hψψ']
    exact h1
  set Dn : ℕ → Set (D × (D × ℝ)) := fun n => {x | x.2.1 ∈ Dφ ∧ x.2.1 + (r n)⁻¹ • x.1 ∈ Dφ}
    with hDn
  set gn : ℕ → D × (D × ℝ) → E × ℝ :=
    fun n x => (r n • (φ (x.2.1 + (r n)⁻¹ • x.1) - φ x.2.1), x.2.2) with hgn
  set g : D × (D × ℝ) → E × ℝ := fun x => (φ' x.2.1 x.1, x.2.2) with hg
  have hext : ExtendedContinuity Dn D0' gn g := by
    intro x x₀ hx hx₀ hlim
    have hθ : Tendsto (fun n => (x n).2.1) atTop (𝓝 x₀.2.1) :=
      ((continuous_fst.comp continuous_snd).tendsto x₀).comp hlim
    have hh : Tendsto (fun n => (x n).1) atTop (𝓝 x₀.1) := (continuous_fst.tendsto x₀).comp hlim
    have hz : Tendsto (fun n => (x n).2.2) atTop (𝓝 x₀.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto x₀).comp hlim
    exact (hφ _ _ _ _ hx₀.2 hx₀.1 (fun n => (hx n).1) (fun n => (hx n).2) hθ hh).prodMk_nhds hz
  have hXn : ∀ n ω, (r n • (X n ω - Θ ω), (Θ ω, Z ω)) ∈ Dn n := fun n ω =>
    ⟨hΘ ω, by
      show Θ ω + (r n)⁻¹ • (r n • (X n ω - Θ ω)) ∈ Dφ
      rw [inv_smul_smul₀ (hr n).ne', add_sub_cancel]; exact hX n ω⟩
  have hsep : ∃ S : Set (D × (D × ℝ)), TopologicalSpace.IsSeparable S ∧ L (ψ' ⁻¹' Sᶜ) = 0 :=
    ⟨univ, TopologicalSpace.isSeparable_univ_iff.2 inferInstance, by simp⟩
  have h2 := weakConv_extended (Ω := fun _ : ℕ => Ω) (μ := fun _ => μ) (P := L) hext hXn hψ'm
    hψ'0 hsep h1'
  -- the test function `(y, z) ↦ f(y) · clamp_B(z)`
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (nonempty_of_isProbabilityMeasure μ).some)
  let c : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => max (-B) (min B z), by fun_prop⟩ (2 * B) fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [le_max_left (-B) (min B x), le_max_left (-B) (min B y),
        max_le (by linarith : -B ≤ B) (min_le_left B x), max_le (by linarith : -B ≤ B)
          (min_le_left B y)]
  have hc : ∀ ω, c (Z ω) = Z ω := fun ω => by
    have := abs_le.1 (hB ω)
    change max (-B) (min B (Z ω)) = Z ω
    rw [min_eq_right this.2, max_eq_right this.1]
  let F : E × ℝ →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩ *
    c.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hF : ∀ y z, F (y, z) = f y * c z := fun _ _ => rfl
  have hlhs : ∀ n, (fun ω => F (gn n (r n • (X n ω - Θ ω), (Θ ω, Z ω)))) =
      fun ω => f (r n • (φ (X n ω) - φ (Θ ω))) * Z ω := by
    intro n; funext ω
    simp only [hgn, hF, hc]
    rw [inv_smul_smul₀ (hr n).ne', add_sub_cancel]
  have hgm : Measurable g :=
    (hφ'.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_snd.snd
  have hrhs : ∫ x, F x ∂(L.map fun p => g (ψ' p)) =
      ∫ q, f q.1 * Z q.2 ∂(@Measure.map (D × Ω) (E × Ω) mP mQ
        (fun p => (φ' (Θ p.2) p.1, p.2)) L) := by
    have hΨ : Measurable fun p : D × Ω => (φ' (Θ p.2) p.1, p.2) := by
      let _ : MeasurableSpace Ω := m₀
      exact (hφ'.comp ((hΘm.comp measurable_snd).prodMk measurable_fst)).prodMk measurable_snd
    have hfZ : Measurable fun q : E × Ω => f q.1 * Z q.2 := by
      let _ : MeasurableSpace Ω := m₀
      exact (f.continuous.measurable.comp measurable_fst).mul (hZ.comp measurable_snd)
    rw [integral_map (φ := fun p => g (ψ' p)) (hgm.comp hψ'm).aemeasurable
      F.continuous.aestronglyMeasurable,
      integral_map hΨ.aemeasurable hfZ.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hψψ'] with p hp
    simp only [hp, hψdef, hg, hF, hc]
  have h3 := h2 F
  rw [hrhs] at h3
  exact h3.congr fun n => by rw [hlhs n]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- Non-vacuity of `stableConv_deltaMethod`: for measurable `Θ, X₀ : Ω → ℝ`, the variables
`X_n = Θ + (n + 1)⁻¹ X₀` (so that `(n + 1)(X_n − Θ) = X₀` converges stably, trivially) and the
square map, whose derivative at `θ` is `h ↦ 2θh`; the limit is the law of `(2Θ X₀, ω)`. -/
example {Θ X₀ : Ω → ℝ} (hΘ : Measurable Θ) (hX₀ : Measurable X₀) :
    StableConv μ mΩ (fun (n : ℕ) ω => ((n : ℝ) + 1) • ((fun x : ℝ => x ^ 2)
      (Θ ω + ((n : ℝ) + 1)⁻¹ • X₀ ω) - (fun x : ℝ => x ^ 2) (Θ ω))) atTop
      ((μ.map fun ω => (X₀ ω, ω)).map fun p => (2 * Θ p.2 * p.1, p.2)) := by
  have hr : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hrt : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hconv : StableConv μ mΩ (fun (n : ℕ) ω => ((n : ℝ) + 1) •
      ((Θ ω + ((n : ℝ) + 1)⁻¹ • X₀ ω) - Θ ω)) atTop (μ.map fun ω => (X₀ ω, ω)) := by
    have e : (fun (n : ℕ) (ω : Ω) => ((n : ℝ) + 1) • ((Θ ω + ((n : ℝ) + 1)⁻¹ • X₀ ω) -
        Θ ω)) = fun _ => X₀ := by
      funext n ω
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (hr n).ne', one_smul]
    rw [e]
    exact stableConv_const le_rfl hX₀
  refine stableConv_deltaMethod (D₀ := univ) (Dφ := univ) (φ' := fun θ h => 2 * θ * h)
    (φ := fun x : ℝ => x ^ 2) (r := fun n : ℕ => (n : ℝ) + 1)
    (X := fun (n : ℕ) ω => Θ ω + ((n : ℝ) + 1)⁻¹ • X₀ ω) (Θ := Θ)
    (L := μ.map fun ω => (X₀ ω, ω)) le_rfl hr (fun θs h θ h₀ _ _ _ _ hθ hh => ?_) (by fun_prop)
    (fun _ _ => mem_univ _)
    (fun _ => mem_univ _) hΘ (Eventually.of_forall fun _ => mem_univ _) hconv
  have e : ∀ n : ℕ, ((n : ℝ) + 1) • ((θs n + ((n : ℝ) + 1)⁻¹ • h n) ^ 2 - θs n ^ 2) =
      2 * θs n * h n + h n ^ 2 * ((n : ℝ) + 1)⁻¹ := by
    intro n
    have := (hr n).ne'
    simp only [smul_eq_mul]
    field_simp
    ring
  simp only [e]
  have := ((tendsto_const_nhds (x := (2 : ℝ))).mul hθ).mul hh |>.add
    ((hh.pow 2).mul (tendsto_inv_atTop_zero.comp hrt))
  simpa using this

end Stable

end EmpiricalProcess
