/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import OnePhaseDimension.LowDim.SOS.Identity
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Tactic.IntervalCases

/-!
# The interior form is bounded below on the domain

From the kernel-checked identity `total_isNil` we deduce the lower bound

  `S · Q(y) ≥ S/50 · (y₇² + y₈² + y₉² + y₁₀²)`

for every `y` with `y₀² + y₁² + (y₀ + y₁)² = 1` and `y₂² + y₃² + y₄² + y₅² ≤ 1`, where `S · Q` is
the scaled interior form `Data.qPoly`. In the identity every Gram block contributes a
nonnegative multiple of a sum of squares (the multiplier `χ = 1 − y₂² − y₃² − y₄² − y₅²` is
nonnegative on the domain), the multiple of `h = 2y₀² + 2y₀y₁ + 2y₁² − 1` vanishes, and the
residual is bounded by `(∑ |c|) · |v|²` with `1000 ∑ |c| ≤ S`, which the term `S/1000 · |v|²`
absorbs.

## Main statements

* `LowDim.SOS.qPoly_lower_bound`.
-/

@[expose] public section

namespace OnePhaseDimension.LowDim.SOS

open Data Finset

/-! ### Values of the auxiliary polynomials -/

theorem eval_sqPoly (y : ℕ → ℝ) (c : ℤ) (js : List ℕ) :
    (sqPoly c js).eval y = c * (js.map fun j => y j ^ 2).sum := by
  rw [sqPoly, Poly.eval_mergeAll, Poly.lmap_eq, List.map_map]
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih, Poly.eval_cons,
      Poly.eval_nil, Mono.eval_mul, Mono.eval_var]
    ring

theorem eval_chiPoly (y : ℕ → ℝ) :
    chiPoly.eval y = 1 - y 2 ^ 2 - y 3 ^ 2 - y 4 ^ 2 - y 5 ^ 2 := by
  simp [chiPoly, Mono.eval, Mono.evalFrom]
  ring

theorem eval_hPoly (y : ℕ → ℝ) :
    hPoly.eval y = 2 * y 0 ^ 2 + 2 * y 0 * y 1 + 2 * y 1 ^ 2 - 1 := by
  simp [hPoly, Mono.eval, Mono.evalFrom]
  ring

theorem eval_blockPoly_nonpos (y : ℕ → ℝ) {sc : ℤ} (hsc : sc ≤ 0)
    (rows : List (ℕ × ℕ × List ℤ)) : (blockPoly sc rows).eval y ≤ 0 := by
  rw [eval_blockPoly]
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsc)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem eval_blockWithMult_nonpos {y : ℕ → ℝ} (hχ : 0 ≤ chiPoly.eval y) {sc : ℤ} (hsc : sc ≤ 0)
    (b : Bool × List (ℕ × ℕ × List ℤ)) : (blockWithMult sc b).eval y ≤ 0 := by
  obtain ⟨f, rows⟩ := b
  cases f
  · exact eval_blockPoly_nonpos y hsc rows
  · change (Poly.mul chiPoly (blockPoly sc rows)).eval y ≤ 0
    rw [Poly.eval_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hχ (eval_blockPoly_nonpos y hsc rows)

theorem eval_blocks_nonpos {y : ℕ → ℝ} (hχ : 0 ≤ chiPoly.eval y) {sc : ℤ} (hsc : sc ≤ 0)
    (l : List (Bool × List (ℕ × ℕ × List ℤ))) :
    (Poly.mergeAll (Poly.lmap (blockWithMult sc) l)).eval y ≤ 0 := by
  rw [Poly.eval_mergeAll, Poly.lmap_eq, List.map_map]
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonpos (eval_blockWithMult_nonpos hχ hsc b) ih

theorem eval_ofData_neg (y : ℕ → ℝ) (l : List (ℕ × ℤ)) :
    (ofData (-1) l).eval y = -(ofData 1 l).eval y := by
  rw [eval_ofData, eval_ofData]
  push_cast
  ring

theorem negSucc_pred (n : ℕ) (hn : 0 < n) : Int.negSucc (Nat.pred n) = -(n : ℤ) := by
  rw [Int.negSucc_eq, ← Nat.cast_succ, Nat.succ_pred_eq_of_pos hn]

/-! ### Kernel-checked facts about the data -/

theorem keysBelow_residualPoly : keysBelow residualPoly = true := by
  decide +kernel

theorem absSum_residualPoly_le : Nat.ble (1000 * absSum residualPoly) scale = true := by
  decide +kernel

theorem scale_div_fifty : ((Nat.div scale 50 : ℕ) : ℝ) = (scale : ℝ) / 50 := by
  rw [show Nat.div scale 50 = scale / 50 from rfl,
    Nat.cast_div (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by norm_num)]
  norm_num

/-- `⌊S/1000⌋ = S/1000` as a real number. -/
theorem scale_div_thousand : ((Nat.div scale 1000 : ℕ) : ℝ) = (scale : ℝ) / 1000 := by
  rw [show Nat.div scale 1000 = scale / 1000 from rfl,
    Nat.cast_div (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by norm_num)]
  norm_num

/-- The residual's coefficient sum is at most `S/1000`, as a real inequality. -/
theorem absSum_residualPoly_le_real : (1000 * absSum residualPoly : ℝ) ≤ scale := by
  exact_mod_cast Nat.le_of_ble_eq_true absSum_residualPoly_le

/-- `-[n-1+1] = -n` as a real number, for `n > 0`. -/
theorem cast_negSucc_pred (n : ℕ) (hn : 0 < n) :
    ((Int.negSucc (Nat.pred n) : ℤ) : ℝ) = -(n : ℝ) := by
  rw [negSucc_pred n hn]; push_cast; ring

/-! ### The lower bound

The identity `total = 0` is evaluated summand by summand with lemmas stated on variables, the
large terms are moved by `rw` only, and the final inequality is derived in
`lower_bound_arith`, on variables, so that a kernel replay stays cheap. -/

/-- A six-term list sum of values, unfolded. Stated for arbitrary polynomials, so that the kernel
checks it once, on variables. -/
theorem sum_map_eval_six (y : ℕ → ℝ) (P₁ P₂ P₃ P₄ P₅ P₆ : Poly) :
    ([P₁, P₂, P₃, P₄, P₅, P₆].map (Poly.eval y)).sum = Poly.eval y P₁ + (Poly.eval y P₂ +
      (Poly.eval y P₃ + (Poly.eval y P₄ + (Poly.eval y P₅ + (Poly.eval y P₆ + 0))))) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

/-- The sum of squares of `y₇, …, y₁₀`, unfolded. -/
theorem sum_sq_seven_ten (y : ℕ → ℝ) :
    ([7, 8, 9, 10].map fun j => y j ^ 2).sum = y 7 ^ 2 + y 8 ^ 2 + y 9 ^ 2 + y 10 ^ 2 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The sum of squares of `y₆, …, y₁₇` is `|v|²`. -/
theorem sum_sq_eq_vSq (y : ℕ → ℝ) :
    ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].map fun j => y j ^ 2).sum = vSq y := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vSq, sum_range_succ,
    sum_range_zero]
  ring

/-- The kernel-checked identity `total = 0`, evaluated at `y`. -/
theorem eval_total (y : ℕ → ℝ) :
    (ofData 1 qPoly).eval y + (-((scale : ℝ) / 50) * (y 7 ^ 2 + y 8 ^ 2 + y 9 ^ 2 + y 10 ^ 2) +
      (-((scale : ℝ) / 1000) * vSq y +
        ((Poly.mergeAll (Poly.lmap (blockWithMult (Int.negSucc (Nat.pred gramScale)))
            blocks)).eval y +
          (-(ofData 1 residualPoly).eval y +
            (hPoly.eval y * (ofData (-1) multPoly0).eval y + 0))))) = 0 := by
  have h := congrArg (Poly.eval y) (Poly.eq_nil_of_isNil total_isNil)
  rw [total, Poly.eval_mergeAll, sum_map_eval_six, eval_sqPoly, eval_sqPoly, Poly.eval_mul,
    eval_ofData_neg, sum_sq_seven_ten, sum_sq_eq_vSq,
    cast_negSucc_pred _ (by decide +kernel : 0 < Nat.div scale 50),
    cast_negSucc_pred _ (by decide +kernel : 0 < Nat.div scale 1000), scale_div_fifty,
    scale_div_thousand, Poly.eval_nil] at h
  exact h

/-- The final inequality, on variables. -/
theorem lower_bound_arith (q W V B R H M S a : ℝ)
    (h : q + (-(S / 50) * W + (-(S / 1000) * V + (B + (-R + (H * M + 0))))) = 0)
    (hB : B ≤ 0) (hR : -(a * V) ≤ R) (hH : H = 0) (hS : 1000 * a ≤ S) (hV : 0 ≤ V) :
    S / 50 * W ≤ q := by
  rw [hH] at h
  have hab : 0 ≤ (S / 1000 - a) * V := mul_nonneg (by linarith) hV
  linarith

/-- The scaled interior form is at least `S/50 · (y₇² + y₈² + y₉² + y₁₀²)` on the domain
`y₀² + y₁² + (y₀ + y₁)² = 1`, `y₂² + y₃² + y₄² + y₅² ≤ 1`. -/
theorem qPoly_lower_bound (y : ℕ → ℝ) (hα : y 0 ^ 2 + y 1 ^ 2 + (y 0 + y 1) ^ 2 = 1)
    (hp : y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 ≤ 1) :
    (scale : ℝ) / 50 * (y 7 ^ 2 + y 8 ^ 2 + y 9 ^ 2 + y 10 ^ 2) ≤ (ofData 1 qPoly).eval y := by
  have hy : ∀ i < 6, |y i| ≤ 1 := by
    intro i hi
    have h2 : y i ^ 2 ≤ 1 := by
      interval_cases i
      · nlinarith [sq_nonneg (y 1), sq_nonneg (y 0 + y 1)]
      · nlinarith [sq_nonneg (y 0), sq_nonneg (y 0 + y 1)]
      all_goals nlinarith [sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4), sq_nonneg (y 5)]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (y i + 1)], by nlinarith [sq_nonneg (y i - 1)]⟩
  have hχ : 0 ≤ chiPoly.eval y := by rw [eval_chiPoly]; linarith
  have hh : hPoly.eval y = 0 := by rw [eval_hPoly]; linear_combination hα
  exact lower_bound_arith _ _ _ _ _ _ _ _ _ (eval_total y)
    (eval_blocks_nonpos hχ (Int.negSucc_lt_zero _).le blocks)
    (neg_absSum_mul_le_eval_ofData hy residualPoly keysBelow_residualPoly) hh
    absSum_residualPoly_le_real (sum_nonneg fun _ _ => sq_nonneg _)

end OnePhaseDimension.LowDim.SOS
