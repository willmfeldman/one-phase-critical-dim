/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import OnePhaseDimension.Stability.Spherical
public import OnePhaseDimension.Statements.Level

/-!
# Spectral lower bounds on the link

For a cone `C` in `ℝⁿ` with link `D ∩ S^{n-1}`, `SpectralLowerBound C κ` is the volume-only form of
the bound `λ₁(D ∩ S^{n-1}) ≥ -κ` for the first eigenvalue of the second variation on the link:
every admissible angular test `(v, Z)` (`IsSphericalTest`) with `⟪Z, N⟫ + H v² ≥ 0` on the regular
boundary (`SphericalBoundaryCondition`) satisfies

  `∫_{D ∩ S^{n-1}} div Z dσ ≤ ∫_{D ∩ S^{n-1}} (|∇v|² + κ v²) dσ`.

This is the hypothesis of the flux and cut-off layer at a general level `κ`. The spherical
comparison (`spherical_comparison_of_three_le`) is the case of the Hardy constant
`κ = β² = ((n - 2)/2)²` of `S^{n-1}` (`spectralLowerBound_hardy`).

The first eigenvalue `firstEigenvalue C` is the supremum of the `μ` with
`SpectralLowerBound C (-μ)`, and `gammaMinus C` is the corresponding decay rate
`γ₋ = (n - 2)/2 - √(((n - 2)/2)² + λ₁)`. They are definitions only; nothing is proved about them
here.
-/

open Set Filter Topology MeasureTheory Metric Function
open scoped ContDiff Gradient RealInnerProductSpace

@[expose] public noncomputable section

namespace OnePhaseDimension

open EllipticBernoulli

variable {n : ℕ}

/-- `λ₁(D ∩ S^{n-1}) ≥ -κ`, in volume-only form: every admissible angular test `(v, Z)` with
`⟪Z, N⟫ + H v² ≥ 0` on the regular boundary satisfies
`∫_{D ∩ S^{n-1}} div Z dσ ≤ ∫_{D ∩ S^{n-1}} (|∇v|² + κ v²) dσ`. -/
def SpectralLowerBound (C : ConeData n) (κ : ℝ) : Prop :=
  ∀ (v : E n → ℝ) (Z : E n → E n) (K O : Set (E n)), IsSphericalTest C v Z K O →
    SphericalBoundaryCondition C v Z K →
    ∫ u : sphere (0 : E n) 1, C.D.indicator (divergence Z) u
        ∂(volume : Measure (E n)).toSphere ≤
      ∫ u : sphere (0 : E n) 1, C.D.indicator (fun x ↦ ‖∇ v x‖ ^ 2 + κ * v x ^ 2) u
        ∂(volume : Measure (E n)).toSphere

/-- The first eigenvalue `λ₁` of the second variation on the link `D ∩ S^{n-1}`: the supremum of
the `μ` with `SpectralLowerBound C (-μ)`. (As for every `sSup` on `ℝ`, the value is `0` when this
set is empty or unbounded above.) -/
def firstEigenvalue (C : ConeData n) : ℝ := sSup {μ : ℝ | SpectralLowerBound C (-μ)}

/-- The decay rate `γ₋ = (n - 2)/2 - √(((n - 2)/2)² + λ₁)`: the smaller root of
`γ (n - 2 - γ) = -λ₁`, with `λ₁ = firstEigenvalue C`. -/
def gammaMinus (C : ConeData n) : ℝ :=
  ((n : ℝ) - 2) / 2 - √((((n : ℝ) - 2) / 2) ^ 2 + firstEigenvalue C)

/-- The Hardy constant of `S^{n-1}` is `((n - 2)/2)²`. -/
theorem Gen.hardyConst_sub_one (hn : 1 ≤ n) :
    Gen.hardyConst (n - 1) = (((n : ℝ) - 2) / 2) ^ 2 := by
  rw [Gen.hardyConst, Nat.cast_sub hn]
  push_cast
  ring

/-- **The Hardy level.** For `n ≥ 3`, every cone in `ℝⁿ` satisfies the spectral lower bound at the
Hardy constant `β² = ((n - 2)/2)²` of `S^{n-1}`: this is the spherical comparison. -/
theorem spectralLowerBound_hardy (hn : 3 ≤ n) (C : ConeData n) :
    SpectralLowerBound C (Gen.hardyConst (n - 1)) := by
  intro v Z K O hT hbd
  rw [Gen.hardyConst_sub_one (by omega)]
  exact spherical_comparison_of_three_le hn hT hbd

end OnePhaseDimension
