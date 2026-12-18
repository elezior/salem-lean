import Mathlib

/-!
# The exponents one and two of a Pisot polynomial

Companion to the preprint: T. A. Salem, *Salem's construction: the exponents one and two of a Pisot
polynomial* (18 December 2026), https://github.com/elezior/salem-two-exponents.

In that preprint `S_m = x^m P + ε P*` for a Pisot polynomial `P`, and the coefficients `ψ(n)` of the second
isometry of the lattice of the pair `(P, 2)` are shown to be `1 + f_n(P, 1)`, where `1/2 + Σ f_n(P,1) x^n` is
the function `1/2 - x P / S_1` of the pair `(P, 1)`.

## What this file contains

Proved here and checked by the Lean kernel (in any commutative ring, with `Q` in the place of `ε P*`):

* `S_succ`: `x^(m+1) P + Q = x (x^m P + Q) + Q (1 - x)`, the relation between consecutive exponents.
* `psi_identity`: `(x P + Q) - x (1 - x) P = x^2 P + Q`.  Divided by `(1 - x) S_1` this is the identity
  `S_2 / ((1 - x) S_1) = x/(1 - x) + 1/2 + (1/2 - x P / S_1)` of Proposition 1(a).
* `phi_one_lt`: if `0 ≤ A ≤ 1` and `t < 3`, then `2 (1 - A) + A t < 3` (used for `|P(0)| ≤ 3`).
* `quadratic_unit_ge`: if `x ≥ 1` and `x + 1/x ≥ 3` (written `3 x ≤ x² + 1`), then `x ≥ 2.618`.

The statements of the preprint themselves are **not** formalised here.
-/

namespace SalemLean.TwoExponents

/-- Consecutive exponents: `S_(m+1) = x S_m + Q (1 - x)`. -/
theorem S_succ {R : Type*} [CommRing R] (x P Q : R) (m : ℕ) :
    x ^ (m + 1) * P + Q = x * (x ^ m * P + Q) + Q * (1 - x) := by
  ring

/-- The identity of Proposition 1(a), cleared of denominators. -/
theorem psi_identity {R : Type*} [CommRing R] (x P Q : R) :
    (x * P + Q) - x * (1 - x) * P = x ^ 2 * P + Q := by
  ring

/-- If `0 ≤ A ≤ 1` and `t < 3`, then `2 (1 - A) + A t < 3`. -/
theorem phi_one_lt (A t : ℝ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (ht : t < 3) : 2 * (1 - A) + A * t < 3 := by
  rcases eq_or_lt_of_le hA0 with h | h
  · rw [← h]; norm_num
  · have h3 : A * t < A * 3 := mul_lt_mul_of_pos_left ht h
    linarith

/-- If `x ≥ 1` and `x + 1/x ≥ 3`, then `x ≥ 2.618`. -/
theorem quadratic_unit_ge (x : ℝ) (h1 : 1 ≤ x) (h3 : 3 * x ≤ x ^ 2 + 1) : (2618 : ℝ) / 1000 ≤ x := by
  by_contra h0
  have h : x < 2618 / 1000 := not_le.mp h0
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (le_of_lt (sub_pos.mpr h))]

end SalemLean.TwoExponents
