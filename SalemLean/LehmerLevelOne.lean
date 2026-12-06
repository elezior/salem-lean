import Mathlib

/-!
# Lehmer's number is produced by Salem's construction at level 1

Lehmer's polynomial `L = X^10 + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1` has the smallest known Salem number
`1.17628...` as a root.  With `P = X^3 - X - 1`, the minimal polynomial of the smallest Pisot number, and `P*` its
reciprocal polynomial, one has

  `(X - 1) * L = X^8 * P - P*`,

so Lehmer's number is a root of a polynomial of Salem's construction with exponent `m = 8 ≥ 2` (level 1 in the
terminology of the preprint doi:10.5281/zenodo.24662277).

Author of this file: Timothy Alec Salem, with the assistance of Claude (Anthropic).
-/

namespace SalemLean

open Polynomial

/-- Lehmer's polynomial. -/
noncomputable def lehmer : ℤ[X] := X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- The minimal polynomial of the smallest Pisot number. -/
noncomputable def plastic : ℤ[X] := X ^ 3 - X - 1

/-- The reciprocal polynomial of `X^3 - X - 1` is `-X^3 - X^2 + 1`. -/
lemma plastic_reverse : plastic.reverse = -X ^ 3 - X ^ 2 + 1 := by
  have hdeg : (X ^ 3 - X - 1 : ℤ[X]).natDegree = 3 := by compute_degree!
  have h3 : reflect 3 (X ^ 3 : ℤ[X]) = 1 := by simp
  have h1 : reflect 3 (X : ℤ[X]) = X ^ 2 := by
    have h := reflect_C_mul_X_pow (R := ℤ) 3 1 (c := 1)
    rw [C_1, one_mul, one_mul, pow_one, revAt_le (by norm_num)] at h
    exact h
  have h0 : reflect 3 (1 : ℤ[X]) = X ^ 3 := by
    have h := reflect_C (R := ℤ) 1 3
    rw [C_1, one_mul] at h
    exact h
  rw [plastic, reverse, hdeg, reflect_sub, reflect_sub, h3, h1, h0]
  ring

/-- **Lehmer's number at level 1**: `(X - 1) L = X^8 P - P*` with `P = X^3 - X - 1`. -/
theorem lehmer_level_one : (X - 1) * lehmer = X ^ 8 * plastic - plastic.reverse := by
  rw [plastic_reverse]
  unfold lehmer plastic
  ring

end SalemLean
