/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import OnePhaseDimension.Statements.CertificateGen

/-!
# The certificate at a general level `κ`

The certificate of `OnePhaseDimension.Statements.CertificateGen` on `ℝ^m` involves the Hardy
constant `β² = ((m - 1)/2)²` of `S^m` in exactly one place: the term `−β² f` in

  `z² [m U_{jk} A_{jk} + C_{lijk}(δ_{lj} A_{ik} + δ_{lk} A_{ij}) − β² f]`

of the interior expression `𝓘`. Here `β²` is replaced by a real parameter `κ`, the *level*:

* `Coeffs.termZAt c κ` and `Coeffs.interiorExprAt c κ` are `termZ` and `interiorExpr` with `κ` in
  place of `β²`; at `κ = β²` they are the original expressions (`Coeffs.termZAt_hardyConst`,
  `Coeffs.interiorExprAt_hardyConst`).
* `CertificateBaseHolds m ε δ c` collects every property of the certificate other than the
  interior inequality: smoothness, orthogonal equivariance, evenness in `p`, `P = 0` at `g = 0`,
  the lower bound `f ≥ ε` and the boundary inequality `𝓢 ≥ δ`. None of them involves `κ`.
* `LevelCertificateHolds m κ ε δ c` adds the interior inequality `𝓘_κ ≥ ε (z² + |ℓ|²)` at level
  `κ`, and `LevelCertificateStatement m κ` asserts that it holds for some `ε, δ > 0`.

At `κ = β²` this is the certificate of `CertificateGen` (`CertificateHolds.toLevel`,
`CertificateStatement.toLevel`). The level is the constant that the spherical stability
inequality of the link has to provide: on a link with first eigenvalue `λ₁ ≥ -κ`, the flux and
cut-off layer at level `κ` excludes the cone (`SpectralLowerBound`, `Gen.false_of_levelCone`).

The flux and cut-off layer at a general level `κ` states the lemmas that use only the properties
of `CertificateBaseHolds` for them (suffix `_of_base`), and the lemmas whose statement involves
the level for `LevelCertificateHolds` (suffix `_at`).
-/

open scoped ContDiff

@[expose] public noncomputable section

namespace OnePhaseDimension.Gen

variable {m : ℕ}

namespace Coeffs

variable (c : Coeffs m)

/-- `z² [m U_{jk} A_{jk} + C_{lijk}(δ_{lj} A_{ik} + δ_{lk} A_{ij}) − κ f]`. -/
def termZAt (κ : ℝ) (A : Ten2 m) (p : Ten1 m) (g z : ℝ) : ℝ :=
  z ^ 2 * ((m : ℝ) * ∑ j, ∑ k, c.U (A, p, g) j k * A j k
    + ∑ l, ∑ i, ∑ j, ∑ k, c.C (A, p, g) l i j k * (kron l j * A i k + kron l k * A i j)
    - κ * c.f (A, p, g))

/-- The interior expression `𝓘_κ` at level `κ`: the expression `𝓘` of the certificate with the
Hardy constant replaced by `κ`. -/
def interiorExprAt (κ : ℝ) (A : Ten2 m) (X : Ten3 m) (p : Ten1 m) (g w z : ℝ) (ℓ : Ten1 m) :
    ℝ :=
  c.termZAt κ A p g z + c.termG A X p g w z + c.termM A X p g w z + c.termP A X p g w z
    + c.termF A X p g w z ℓ

/-- At the Hardy constant, `termZAt` is `termZ`. -/
theorem termZAt_hardyConst : c.termZAt (hardyConst m) = c.termZ := rfl

/-- At the Hardy constant, `interiorExprAt` is `interiorExpr`. -/
theorem interiorExprAt_hardyConst : c.interiorExprAt (hardyConst m) = c.interiorExpr := rfl

end Coeffs

variable (m) in
/-- The certificate properties other than the interior inequality, with lower bound `f ≥ ε` and
boundary constant `δ`. They do not involve the level. -/
structure CertificateBaseHolds (ε δ : ℝ) (c : Coeffs m) : Prop where
  /-- `f` is smooth. -/
  smooth_f : ContDiff ℝ ∞ c.f
  /-- `U` is smooth. -/
  smooth_U : ContDiff ℝ ∞ c.U
  /-- `K` is smooth. -/
  smooth_K : ContDiff ℝ ∞ c.K
  /-- `M` is smooth. -/
  smooth_M : ContDiff ℝ ∞ c.M
  /-- `P` is smooth. -/
  smooth_P : ContDiff ℝ ∞ c.P
  /-- `f` is orthogonally invariant. -/
  equiv_f : ∀ O, IsOrth O → ∀ A p g, c.f (act2 O A, act1 O p, g) = c.f (A, p, g)
  /-- `U` is orthogonally equivariant. -/
  equiv_U : ∀ O, IsOrth O → ∀ A p g, c.U (act2 O A, act1 O p, g) = act2 O (c.U (A, p, g))
  /-- `K` is orthogonally equivariant. -/
  equiv_K : ∀ O, IsOrth O → ∀ A p g, c.K (act2 O A, act1 O p, g) = act4 O (c.K (A, p, g))
  /-- `M` is orthogonally equivariant. -/
  equiv_M : ∀ O, IsOrth O → ∀ A p g, c.M (act2 O A, act1 O p, g) = act1 O (c.M (A, p, g))
  /-- `P` is orthogonally equivariant. -/
  equiv_P : ∀ O, IsOrth O → ∀ A p g, c.P (act2 O A, act1 O p, g) = act1 O (c.P (A, p, g))
  /-- `U` is even in `p`. -/
  even_U : ∀ A p g, c.U (A, -p, g) = c.U (A, p, g)
  /-- `K` is even in `p`. -/
  even_K : ∀ A p g, c.K (A, -p, g) = c.K (A, p, g)
  /-- `P = 0` when `g = 0`. -/
  P_g_zero : ∀ A p, c.P (A, p, 0) = 0
  /-- The lower bound `f ≥ ε`. -/
  f_ge : ∀ A p g, IsSTF2 A → sq2 A = 1 → g ^ 2 + sq1 p ≤ 1 → ε ≤ c.f (A, p, g)
  /-- The boundary inequality `𝓢 ≥ δ` for every eigenpair `Ap = λp`, `|p| = 1`, `λ < 0`. -/
  boundary : ∀ A p (lam : ℝ), IsSTF2 A → sq2 A = 1 → sq1 p = 1 →
    (∀ i, ∑ j, A i j * p j = lam * p i) → lam < 0 → δ ≤ c.boundaryExpr A p lam

variable (m) in
/-- The certificate properties at level `κ`, with interior constant `ε` and boundary constant
`δ`: the properties of `CertificateBaseHolds` and the interior inequality at level `κ`. -/
structure LevelCertificateHolds (κ ε δ : ℝ) (c : Coeffs m) : Prop
    extends CertificateBaseHolds m ε δ c where
  /-- The interior inequality at level `κ`: `𝓘_κ ≥ ε (z² + |ℓ|²)`. -/
  interior : ∀ A X p g w z ℓ, IsSTF2 A → sq2 A = 1 → IsSTF3 X → g ^ 2 + sq1 p ≤ 1 →
    ε * (z ^ 2 + sq1 ℓ) ≤ c.interiorExprAt κ A X p g w z ℓ

/-- The certificate on `ℝ^m` at level `κ`: for some `ε, δ > 0`, some smooth coefficient data
satisfy all the properties. -/
def LevelCertificateStatement (m : ℕ) (κ : ℝ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∃ c : Coeffs m, LevelCertificateHolds m κ ε δ c

variable {c : Coeffs m} {κ ε δ : ℝ}

/-- The properties of a level certificate other than the interior inequality. -/
theorem LevelCertificateHolds.toBase (hc : LevelCertificateHolds m κ ε δ c) :
    CertificateBaseHolds m ε δ c :=
  hc.toCertificateBaseHolds

/-- The properties of the certificate other than the interior inequality. -/
theorem CertificateHolds.toBase (hc : CertificateHolds m ε δ c) : CertificateBaseHolds m ε δ c :=
  ⟨hc.smooth_f, hc.smooth_U, hc.smooth_K, hc.smooth_M, hc.smooth_P, hc.equiv_f, hc.equiv_U,
    hc.equiv_K, hc.equiv_M, hc.equiv_P, hc.even_U, hc.even_K, hc.P_g_zero, hc.f_ge, hc.boundary⟩

/-- The certificate is the level certificate at the Hardy constant `β² = ((m - 1)/2)²`. -/
theorem CertificateHolds.toLevel (hc : CertificateHolds m ε δ c) :
    LevelCertificateHolds m (hardyConst m) ε δ c :=
  { hc.toBase with interior := hc.interior }

/-- A level certificate at the Hardy constant is the certificate. -/
theorem LevelCertificateHolds.toCertificateHolds
    (hc : LevelCertificateHolds m (hardyConst m) ε δ c) : CertificateHolds m ε δ c :=
  ⟨hc.smooth_f, hc.smooth_U, hc.smooth_K, hc.smooth_M, hc.smooth_P, hc.equiv_f, hc.equiv_U,
    hc.equiv_K, hc.equiv_M, hc.equiv_P, hc.even_U, hc.even_K, hc.P_g_zero, hc.interior, hc.f_ge,
    hc.boundary⟩

/-- At the Hardy constant, the level certificate is the certificate. -/
theorem levelCertificateHolds_hardyConst_iff :
    LevelCertificateHolds m (hardyConst m) ε δ c ↔ CertificateHolds m ε δ c :=
  ⟨LevelCertificateHolds.toCertificateHolds, CertificateHolds.toLevel⟩

/-- The certificate statement is the level statement at the Hardy constant. -/
theorem CertificateStatement.toLevel (h : CertificateStatement m) :
    LevelCertificateStatement m (hardyConst m) := by
  obtain ⟨ε, δ, hε, hδ, c, hc⟩ := h
  exact ⟨ε, δ, hε, hδ, c, hc.toLevel⟩

/-- At the Hardy constant, the level statement is the certificate statement. -/
theorem levelCertificateStatement_hardyConst_iff :
    LevelCertificateStatement m (hardyConst m) ↔ CertificateStatement m := by
  refine ⟨fun ⟨ε, δ, hε, hδ, c, hc⟩ ↦ ⟨ε, δ, hε, hδ, c, hc.toCertificateHolds⟩,
    CertificateStatement.toLevel⟩

end OnePhaseDimension.Gen
