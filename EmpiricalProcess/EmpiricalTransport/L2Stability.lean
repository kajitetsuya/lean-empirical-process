/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.EmpiricalTransport.Stability
import Mathlib.MeasureTheory.Function.L2Space

/-!
# del Barrio and Loubes (2019), Theorem 2.10: `L²` stability of optimal potentials

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 2.10 (p. 937): let `Q, P, Pₙ` have finite fourth moments, `Q` satisfying (3), and let
`ψ`, `ψₙ` be potentials whose gradients are the optimal maps from `Q` to `P` and to `Pₙ`. Then
`ψ, ψₙ ∈ L²(Q)`; if moreover `W₄(Pₙ, P) → 0`, the centered potentials `ψ̃ₙ = ψₙ − aₙ` of
Theorem 2.8 converge to `ψ` in `L²(Q)`.

The proof (p. 937) combines the pointwise bound (displays (4)–(6))
`|ψ(x) − ψ(x₀)| ≤ ‖x − x₀‖² + ‖∇ψ(x₀)‖²/2 + ‖∇ψ(x)‖²/2` (`Q`-a.s.), the almost sure
convergence of Theorem 2.8 and Remark 2.9, and the convergence
`∫ ‖∇ψₙ‖⁴ dQ = ∫ ‖z‖⁴ dPₙ → ∫ ‖z‖⁴ dP = ∫ ‖∇ψ‖⁴ dQ` with Scheffé's lemma.

## Main declarations

* `tendsto_integral_sq_sub_of_sq_le` — a generalized dominated convergence theorem in `L²`:
  if `fₙ → f` a.e., `fₙ² ≤ hₙ` a.e., `hₙ → h` a.e. and `∫ hₙ → ∫ h` (all integrable), then
  `∫ (fₙ − f)² → 0`. Proved through Scheffé's lemma (`tendsto_integral_abs_sub_of_tendsto`)
  and dominated convergence.
* `memLp_two_of_conjugate` — **Theorem 2.10, first assertion** (p. 937): from the conjugacy
  relations of the proof and finite fourth moments of `Q` (as `‖x − x₀‖⁴ ∈ L¹(Q)`) and of the
  image law (as `‖∇ψ‖⁴ ∈ L¹(Q)`), `ψ ∈ L²(Q)`.
* `tendsto_integral_sq_sub_of_conjugate` — **Theorem 2.10, second assertion** (p. 937): under
  the same relations for each `ψₙ`, almost sure convergence `ψₙ − aₙ → ψ` (Theorem 2.8) and at
  `x₀`, almost sure convergence of the gradients (Remark 2.9) and at `x₀`, and
  `∫ ‖∇ψₙ‖⁴ dQ → ∫ ‖∇ψ‖⁴ dQ`, `∫ (ψₙ − aₙ − ψ)² dQ → 0`.
* `tendsto_integral_sq_sub_example`, `memLp_two_example` — non-vacuity on `[0, 1]` with
  `ψₙ(x) = x²/2 + 1/(n+1)` and `ψ(x) = x²/2`.

## Deviations

* **Abstract form.** The transport inputs are hypotheses: the conjugacy relations (4)–(6)
  (`φ x₀ + ⟪G x₀, x − x₀⟫ ≤ φ x` and `φ* (G x₀) + ⟪x₀, G x − G x₀⟫ ≤ φ* (G x)` `Q`-a.e.,
  `φ x₀ + φ* (G x₀) = ⟪x₀, G x₀⟫` and `φ x + φ* (G x) = ⟪x, G x⟫` `Q`-a.e., with `G = ∇φ`); the
  almost sure convergences of Theorem 2.8 and Remark 2.9 (Theorem 2.8 is
  `EmpiricalProcess.EmpiricalTransport.exists_ae_tendsto_sub_of_tendsto_plan`, Remark 2.9 is
  `EmpiricalProcess.EmpiricalTransport.ae_tendsto_gradient_of_tendsto_plan`); and the
  moment convergence `∫ ‖∇ψₙ‖⁴ dQ → ∫ ‖∇ψ‖⁴ dQ`, which in the paper follows from
  `W₄(Pₙ, P) → 0` and `(∇ψₙ)_# Q = Pₙ`. Condition (3) enters only through these inputs.
* `E` is any real inner product space and `Q` any finite measure; the fourth moment of `Q`
  is assumed in the form `‖x − x₀‖⁴ ∈ L¹(Q)` (the paper: "`‖x − x₀‖²` is in `L₂(Q)`").
-/

namespace EmpiricalProcess.EmpiricalTransport

open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

/-! ### A generalized dominated convergence theorem -/

section Pratt

variable {α : Type*} [MeasurableSpace α] {Q : Measure α}

/-- **Scheffé's lemma**: if `hₙ ≥ 0`, `h ≥ 0` a.e., `hₙ → h` a.e. and `∫ hₙ → ∫ h`, then
`∫ |hₙ − h| → 0`. -/
theorem tendsto_integral_abs_sub_of_tendsto {h : ℕ → α → ℝ} {hL : α → ℝ}
    (hh : ∀ n, Integrable (h n) Q) (hhL : Integrable hL Q) (hpos : ∀ n, 0 ≤ᵐ[Q] h n)
    (hposL : 0 ≤ᵐ[Q] hL) (hhlim : ∀ᵐ x ∂Q, Tendsto (fun n => h n x) atTop (𝓝 (hL x)))
    (hint : Tendsto (fun n => ∫ x, h n x ∂Q) atTop (𝓝 (∫ x, hL x ∂Q))) :
    Tendsto (fun n => ∫ x, |h n x - hL x| ∂Q) atTop (𝓝 0) := by
  have hid : ∀ n, (fun x => |h n x - hL x|) =
      fun x => (h n x - hL x) + 2 * max (hL x - h n x) 0 := by
    intro n
    funext x
    rcases le_total (hL x) (h n x) with hle | hle
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  have hpart : Tendsto (fun n => ∫ x, max (hL x - h n x) 0 ∂Q) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := Q)
      (F := fun n x => max (hL x - h n x) 0) (f := fun _ => (0 : ℝ)) hL
      (fun n => ((hhL.sub (hh n)).pos_part).aestronglyMeasurable) hhL
      (fun n => by
        filter_upwards [hpos n, hposL] with x h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by simp only [Pi.zero_apply] at h1; linarith) h2)
      (by
        filter_upwards [hhlim] with x hx
        have := (tendsto_const_nhds (x := hL x)).sub hx
        rw [sub_self] at this
        simpa using this.max (tendsto_const_nhds (x := (0 : ℝ))))
    simpa using this
  have hsplit : ∀ n, ∫ x, |h n x - hL x| ∂Q =
      (∫ x, h n x ∂Q - ∫ x, hL x ∂Q) + 2 * ∫ x, max (hL x - h n x) 0 ∂Q := by
    intro n
    rw [hid n, integral_add (f := fun x => h n x - hL x)
      (g := fun x => 2 * max (hL x - h n x) 0) ((hh n).sub hhL)
      (((hhL.sub (hh n)).pos_part).const_mul 2), integral_sub (hh n) hhL, integral_const_mul]
  simp_rw [hsplit]
  have h1 : Tendsto (fun n => ∫ x, h n x ∂Q - ∫ x, hL x ∂Q) atTop (𝓝 0) := by
    have := hint.sub_const (∫ x, hL x ∂Q)
    rwa [sub_self] at this
  have := h1.add (hpart.const_mul 2)
  simpa using this

/-- **A generalized dominated convergence theorem in `L²`** (used in the proof of
Theorem 2.10, p. 937): if `fₙ → f` a.e., `fₙ² ≤ hₙ` a.e., `hₙ → h` a.e. and `∫ hₙ → ∫ h` with
`hₙ`, `h` integrable, then `∫ (fₙ − f)² → 0`. -/
theorem tendsto_integral_sq_sub_of_sq_le {f : ℕ → α → ℝ} {fL : α → ℝ} {h : ℕ → α → ℝ}
    {hL : α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) Q)
    (hlim : ∀ᵐ x ∂Q, Tendsto (fun n => f n x) atTop (𝓝 (fL x)))
    (hle : ∀ n, ∀ᵐ x ∂Q, f n x ^ 2 ≤ h n x) (hh : ∀ n, Integrable (h n) Q)
    (hhL : Integrable hL Q) (hhlim : ∀ᵐ x ∂Q, Tendsto (fun n => h n x) atTop (𝓝 (hL x)))
    (hint : Tendsto (fun n => ∫ x, h n x ∂Q) atTop (𝓝 (∫ x, hL x ∂Q))) :
    Tendsto (fun n => ∫ x, (f n x - fL x) ^ 2 ∂Q) atTop (𝓝 0) := by
  have hfL : AEStronglyMeasurable fL Q := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hleL : ∀ᵐ x ∂Q, fL x ^ 2 ≤ hL x := by
    filter_upwards [ae_all_iff.2 hle, hlim, hhlim] with x h1 h2 h3
    exact le_of_tendsto_of_tendsto' (h2.pow 2) h3 h1
  have hpos : ∀ n, 0 ≤ᵐ[Q] h n := fun n => by
    filter_upwards [hle n] with x hx
    exact (sq_nonneg _).trans hx
  have hposL : 0 ≤ᵐ[Q] hL := by
    filter_upwards [hleL] with x hx
    exact (sq_nonneg _).trans hx
  have hsch := tendsto_integral_abs_sub_of_tendsto hh hhL hpos hposL hhlim hint
  -- the truncated part
  set g : ℕ → α → ℝ := fun n x => min ((f n x - fL x) ^ 2) (4 * hL x) with hg
  have hgm : ∀ n, AEStronglyMeasurable (g n) Q := fun n =>
    (((hf n).sub hfL).pow 2).inf (hhL.aestronglyMeasurable.const_mul 4)
  have hglim : Tendsto (fun n => ∫ x, g n x ∂Q) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := Q) (F := g)
      (f := fun _ => (0 : ℝ)) (fun x => 4 * hL x) hgm (hhL.const_mul 4)
      (fun n => by
        filter_upwards [hposL] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (by
          simp only [Pi.zero_apply] at hx; linarith))]
        exact min_le_right _ _)
      (by
        filter_upwards [hlim, hposL] with x hx hx0
        have h1 : Tendsto (fun n => (f n x - fL x) ^ 2) atTop (𝓝 0) := by
          have := (hx.sub_const (fL x)).pow 2
          simpa using this
        have h2 := h1.min (tendsto_const_nhds (x := 4 * hL x))
        simp only [Pi.zero_apply] at hx0
        rwa [min_eq_left (by linarith)] at h2)
    simpa using this
  -- the domination
  have hdom : ∀ n, ∀ᵐ x ∂Q, (f n x - fL x) ^ 2 ≤ g n x + 2 * |h n x - hL x| := by
    intro n
    filter_upwards [hle n, hleL] with x h1 h2
    have key : (f n x - fL x) ^ 2 ≤ 2 * f n x ^ 2 + 2 * fL x ^ 2 := by
      nlinarith [sq_nonneg (f n x + fL x)]
    rcases le_total ((f n x - fL x) ^ 2) (4 * hL x) with hc | hc
    · simp only [hg]
      rw [min_eq_left hc]
      linarith [abs_nonneg (h n x - hL x)]
    · simp only [hg]
      rw [min_eq_right hc]
      linarith [le_abs_self (h n x - hL x)]
  have hint2 : ∀ n, Integrable (fun x => (f n x - fL x) ^ 2) Q := by
    intro n
    refine Integrable.mono' (((hh n).const_mul 2).add (hhL.const_mul 2))
      (((hf n).sub hfL).pow 2) ?_
    filter_upwards [hle n, hleL] with x h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f n x + fL x)]
  have hgi : ∀ n, Integrable (g n) Q := fun n =>
    Integrable.mono' (hhL.const_mul 4) (hgm n) (by
      filter_upwards [hposL] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (by
        simp only [Pi.zero_apply] at hx; linarith))]
      exact min_le_right _ _)
  have hupper : ∀ n, ∫ x, (f n x - fL x) ^ 2 ∂Q ≤
      ∫ x, g n x ∂Q + 2 * ∫ x, |h n x - hL x| ∂Q := by
    intro n
    have hab : Integrable (fun x => 2 * |h n x - hL x|) Q :=
      ((hh n).sub hhL).abs.const_mul 2
    rw [← integral_const_mul, ← integral_add (f := g n) (g := fun x => 2 * |h n x - hL x|)
      (hgi n) hab]
    exact integral_mono_ae (hint2 n) ((hgi n).add hab) (hdom n)
  refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) hupper ?_
  simpa using hglim.add (hsch.const_mul 2)

end Pratt

/-! ### Theorem 2.10 -/

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {Q : Measure E}

/-- The squared form of the bound of the proof of Theorem 2.10 (p. 937): if
`|t| ≤ B + d + w/2` then `t² ≤ 3B² + 3d² + (3/4)w²`; it is applied with `t = φ x − c`,
`d = ‖x − x₀‖²` and `w = ‖G x‖²`. -/
theorem sq_le_of_abs_le {t B d w : ℝ} (h : |t| ≤ B + d + w / 2) :
    t ^ 2 ≤ 3 * B ^ 2 + 3 * d ^ 2 + 3 / 4 * w ^ 2 := by
  have h1 : t ^ 2 ≤ (B + d + w / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg (B - d), sq_nonneg (B - w / 2), sq_nonneg (d - w / 2)]

/-- The pointwise bound of the proof of Theorem 2.10 (displays (4)–(6), p. 937), `Q`-a.e.:
`|φ(x) − φ(x₀)| ≤ ‖x − x₀‖² + ‖G x₀‖²/2 + ‖G x‖²/2`. -/
theorem ae_abs_sub_le_of_conjugate {φ φs : E → ℝ} {G : E → E} {x₀ : E}
    (h4 : ∀ᵐ x ∂Q, φ x₀ + ⟪G x₀, x - x₀⟫ ≤ φ x)
    (h5 : ∀ᵐ x ∂Q, φs (G x₀) + ⟪x₀, G x - G x₀⟫ ≤ φs (G x))
    (h0 : φ x₀ + φs (G x₀) = ⟪x₀, G x₀⟫) (h1 : ∀ᵐ x ∂Q, φ x + φs (G x) = ⟪x, G x⟫) :
    ∀ᵐ x ∂Q, |φ x - φ x₀| ≤ ‖x - x₀‖ ^ 2 + ‖G x₀‖ ^ 2 / 2 + ‖G x‖ ^ 2 / 2 := by
  filter_upwards [h4, h5, h1] with x a4 a5 a1
  exact abs_sub_le_of_conjugate a4 a5 h0 a1

variable [IsFiniteMeasure Q]

/-- **Theorem 2.10, first assertion** (p. 937): if `φ` and its conjugate `φs` satisfy the
relations (4)–(6) at `x₀` and `Q`-a.e. with `G = ∇φ`, `‖x − x₀‖⁴ ∈ L¹(Q)` (finite fourth moment
of `Q`) and `‖G‖⁴ ∈ L¹(Q)` (finite fourth moment of `G_# Q = P`), then `φ ∈ L²(Q)`. -/
theorem memLp_two_of_conjugate {φ φs : E → ℝ} {G : E → E} {x₀ : E}
    (hφm : AEStronglyMeasurable φ Q)
    (h4 : ∀ᵐ x ∂Q, φ x₀ + ⟪G x₀, x - x₀⟫ ≤ φ x)
    (h5 : ∀ᵐ x ∂Q, φs (G x₀) + ⟪x₀, G x - G x₀⟫ ≤ φs (G x))
    (h0 : φ x₀ + φs (G x₀) = ⟪x₀, G x₀⟫) (h1 : ∀ᵐ x ∂Q, φ x + φs (G x) = ⟪x, G x⟫)
    (h4Q : Integrable (fun x => ‖x - x₀‖ ^ 4) Q) (hG4 : Integrable (fun x => ‖G x‖ ^ 4) Q) :
    MemLp φ 2 Q := by
  rw [memLp_two_iff_integrable_sq hφm]
  set B := |φ x₀| + ‖G x₀‖ ^ 2 / 2
  have hB : 0 ≤ B := by positivity
  refine Integrable.mono' (((integrable_const (3 * B ^ 2)).add (h4Q.const_mul 3)).add
    (hG4.const_mul (3 / 4))) (hφm.pow 2) ?_
  filter_upwards [ae_abs_sub_le_of_conjugate h4 h5 h0 h1] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hab : |φ x| ≤ B + ‖x - x₀‖ ^ 2 + ‖G x‖ ^ 2 / 2 := by
    have := abs_sub_abs_le_abs_sub (φ x) (φ x₀)
    simp only [B]
    linarith
  have := sq_le_of_abs_le hab
  simp only [Pi.add_apply]
  calc φ x ^ 2 ≤ 3 * B ^ 2 + 3 * (‖x - x₀‖ ^ 2) ^ 2 + 3 / 4 * (‖G x‖ ^ 2) ^ 2 := this
    _ = 3 * B ^ 2 + 3 * ‖x - x₀‖ ^ 4 + 3 / 4 * ‖G x‖ ^ 4 := by ring

/-- **Theorem 2.10, second assertion** (p. 937), in abstract form: let `φₙ` (the paper's `ψₙ`)
with conjugates `φsₙ` and gradients `Gₙ` satisfy the relations (4)–(6) at `x₀` and `Q`-a.e.;
let `φₙ − aₙ → φ` `Q`-a.e. and at `x₀` (Theorem 2.8), `Gₙ → G` `Q`-a.e. and at `x₀`
(Remark 2.9), `‖x − x₀‖⁴, ‖Gₙ‖⁴, ‖G‖⁴ ∈ L¹(Q)` and `∫ ‖Gₙ‖⁴ dQ → ∫ ‖G‖⁴ dQ` (in the paper, from
`W₄(Pₙ, P) → 0`). Then `φₙ − aₙ → φ` in `L²(Q)`: `∫ (φₙ − aₙ − φ)² dQ → 0`. -/
theorem tendsto_integral_sq_sub_of_conjugate {φ φs : ℕ → E → ℝ} {φL : E → ℝ}
    {G : ℕ → E → E} {Glim : E → E} {x₀ : E} {a : ℕ → ℝ}
    (hφm : ∀ n, AEStronglyMeasurable (φ n) Q)
    (h4 : ∀ n, ∀ᵐ x ∂Q, φ n x₀ + ⟪G n x₀, x - x₀⟫ ≤ φ n x)
    (h5 : ∀ n, ∀ᵐ x ∂Q, φs n (G n x₀) + ⟪x₀, G n x - G n x₀⟫ ≤ φs n (G n x))
    (h0 : ∀ n, φ n x₀ + φs n (G n x₀) = ⟪x₀, G n x₀⟫)
    (h1 : ∀ n, ∀ᵐ x ∂Q, φ n x + φs n (G n x) = ⟪x, G n x⟫)
    (hlim : ∀ᵐ x ∂Q, Tendsto (fun n => φ n x - a n) atTop (𝓝 (φL x)))
    (hx₀ : Tendsto (fun n => φ n x₀ - a n) atTop (𝓝 (φL x₀)))
    (hG₀ : Tendsto (fun n => G n x₀) atTop (𝓝 (Glim x₀)))
    (hGlim : ∀ᵐ x ∂Q, Tendsto (fun n => G n x) atTop (𝓝 (Glim x)))
    (h4Q : Integrable (fun x => ‖x - x₀‖ ^ 4) Q)
    (hG4 : ∀ n, Integrable (fun x => ‖G n x‖ ^ 4) Q)
    (hG4L : Integrable (fun x => ‖Glim x‖ ^ 4) Q)
    (hG4lim : Tendsto (fun n => ∫ x, ‖G n x‖ ^ 4 ∂Q) atTop (𝓝 (∫ x, ‖Glim x‖ ^ 4 ∂Q))) :
    Tendsto (fun n => ∫ x, (φ n x - a n - φL x) ^ 2 ∂Q) atTop (𝓝 0) := by
  -- a uniform bound at `x₀`
  obtain ⟨B₀, hB₀⟩ := ((hx₀.abs.add ((hG₀.norm.pow 2).div_const 2))).bddAbove_range
  set B := |B₀| with hBdef
  have hB : 0 ≤ B := abs_nonneg _
  have hBn : ∀ n, |φ n x₀ - a n| + ‖G n x₀‖ ^ 2 / 2 ≤ B := fun n =>
    (hB₀ (mem_range_self n)).trans (le_abs_self _)
  set h : ℕ → E → ℝ := fun n x => 3 * B ^ 2 + 3 * ‖x - x₀‖ ^ 4 + 3 / 4 * ‖G n x‖ ^ 4 with hh
  set hL : E → ℝ := fun x => 3 * B ^ 2 + 3 * ‖x - x₀‖ ^ 4 + 3 / 4 * ‖Glim x‖ ^ 4 with hhL
  have hint : ∀ n, Integrable (h n) Q := fun n =>
    ((integrable_const _).add (h4Q.const_mul 3)).add ((hG4 n).const_mul _)
  have hintL : Integrable hL Q :=
    ((integrable_const _).add (h4Q.const_mul 3)).add (hG4L.const_mul _)
  refine tendsto_integral_sq_sub_of_sq_le (f := fun n x => φ n x - a n) (h := h) (hL := hL)
    (fun n => (hφm n).sub aestronglyMeasurable_const) hlim (fun n => ?_) hint hintL ?_ ?_
  · filter_upwards [ae_abs_sub_le_of_conjugate (h4 n) (h5 n) (h0 n) (h1 n)] with x hx
    have hab : |φ n x - a n| ≤ B + ‖x - x₀‖ ^ 2 + ‖G n x‖ ^ 2 / 2 := by
      have e : φ n x - a n = (φ n x₀ - a n) + (φ n x - φ n x₀) := by ring
      rw [e]
      have := abs_add_le (φ n x₀ - a n) (φ n x - φ n x₀)
      linarith [hBn n]
    have := sq_le_of_abs_le hab
    simp only [hh]
    calc (φ n x - a n) ^ 2 ≤ 3 * B ^ 2 + 3 * (‖x - x₀‖ ^ 2) ^ 2 + 3 / 4 * (‖G n x‖ ^ 2) ^ 2 :=
          this
      _ = 3 * B ^ 2 + 3 * ‖x - x₀‖ ^ 4 + 3 / 4 * ‖G n x‖ ^ 4 := by ring
  · filter_upwards [hGlim] with x hx
    exact tendsto_const_nhds.add ((hx.norm.pow 4).const_mul _)
  · have e : ∀ n, ∫ x, h n x ∂Q =
        ∫ x, (3 * B ^ 2 + 3 * ‖x - x₀‖ ^ 4) ∂Q + 3 / 4 * ∫ x, ‖G n x‖ ^ 4 ∂Q := by
      intro n
      rw [← integral_const_mul]
      exact integral_add ((integrable_const _).add (h4Q.const_mul 3)) ((hG4 n).const_mul _)
    have eL : ∫ x, hL x ∂Q =
        ∫ x, (3 * B ^ 2 + 3 * ‖x - x₀‖ ^ 4) ∂Q + 3 / 4 * ∫ x, ‖Glim x‖ ^ 4 ∂Q := by
      rw [← integral_const_mul]
      exact integral_add ((integrable_const _).add (h4Q.const_mul 3)) (hG4L.const_mul _)
    simp_rw [e, eL]
    exact tendsto_const_nhds.add (hG4lim.const_mul _)

end Theorem

/-! ### Non-vacuity -/

section Example

/-- Non-vacuity of `tendsto_integral_sq_sub_of_conjugate`: on
`[0, 1]` with the uniform law, `φₙ(x) = x²/2 + 1/(n+1)` with conjugate `z²/2 − 1/(n+1)` and
gradient `x`, `x₀ = 0`, `aₙ = 0` and `φ = x²/2` satisfy every hypothesis, and
`∫ (φₙ − φ)² = 1/(n+1)² → 0`. -/
theorem tendsto_integral_sq_sub_example :
    Tendsto (fun n : ℕ => ∫ x, ((x ^ 2 / 2 + 1 / ((n : ℝ) + 1)) - 0 - x ^ 2 / 2) ^ 2
      ∂(volume.restrict (Icc (0 : ℝ) 1))) atTop (𝓝 0) := by
  have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable f (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun f hf => hf.integrableOn_Icc
  have hinner : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by
    simp [RCLike.inner_apply, mul_comm]
  refine tendsto_integral_sq_sub_of_conjugate (Q := volume.restrict (Icc (0 : ℝ) 1))
    (φ := fun n x => x ^ 2 / 2 + 1 / ((n : ℝ) + 1))
    (φs := fun n z => z ^ 2 / 2 - 1 / ((n : ℝ) + 1)) (φL := fun x => x ^ 2 / 2)
    (G := fun _ x => x) (Glim := fun x => x) (x₀ := 0) (a := fun _ => 0)
    (fun n => (by fun_prop : Continuous fun x : ℝ => x ^ 2 / 2 + 1 / ((n : ℝ) + 1))
      |>.aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x => by simp; positivity)
    (fun n => Eventually.of_forall fun x => by simp; positivity)
    (fun n => by simp)
    (fun n => Eventually.of_forall fun x => by simp only [hinner]; ring)
    (Eventually.of_forall fun x => by
      have h : Tendsto (fun n : ℕ => x ^ 2 / 2 + 1 / ((n : ℝ) + 1)) atTop
          (𝓝 (x ^ 2 / 2 + 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_add _
      simpa using h)
    (by
      have h : Tendsto (fun n : ℕ => (0 : ℝ) ^ 2 / 2 + 1 / ((n : ℝ) + 1)) atTop
          (𝓝 ((0 : ℝ) ^ 2 / 2 + 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_add _
      simpa using h)
    tendsto_const_nhds (Eventually.of_forall fun x => tendsto_const_nhds)
    (hint _ (by fun_prop)) (fun n => hint _ (by fun_prop)) (hint _ (by fun_prop))
    tendsto_const_nhds

/-- Non-vacuity of `memLp_two_of_conjugate`: `φ(x) = x²/2` with conjugate `z²/2` and gradient
`x` on `[0, 1]` with the uniform law, `x₀ = 0`. -/
theorem memLp_two_example :
    MemLp (fun x : ℝ => x ^ 2 / 2) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable f (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun f hf => hf.integrableOn_Icc
  have hinner : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by
    simp [RCLike.inner_apply, mul_comm]
  exact memLp_two_of_conjugate (φs := fun z => z ^ 2 / 2) (G := fun x => x) (x₀ := 0)
    (by fun_prop : Continuous fun x : ℝ => x ^ 2 / 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by simp; positivity)
    (Eventually.of_forall fun x => by simp; positivity) (by simp)
    (Eventually.of_forall fun x => by simp only [hinner]; ring)
    (hint _ (by fun_prop)) (hint _ (by fun_prop))

end Example

end EmpiricalProcess.EmpiricalTransport
