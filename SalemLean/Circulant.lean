import Mathlib
import SalemLean.LehmerLevelOne

/-!
# Circulant polynomials for Salem's construction

Companion to the preprint: T. A. Salem, *Salem's construction, root lattices and circulant polynomials* (2026),
doi:10.5281/zenodo.25122079.

For a set `A ⊂ {1, …, q - 1}` with `q - A = A`, the preprint considers `Ψ_A = X ^ q + 1 - ∑_{a ∈ A} X ^ a` and
says that it has the *positivity property* if `Ψ_A(ω) ≥ 0` for every `q`-th root of unity `ω ≠ 1`, that is,
`∑_{a ∈ A} cos (2π k a / q) ≤ 2` for all `k` not divisible by `q`.  Theorem 17 of the preprint: if `3 ≤ |A| ≤ 8`
then `q ≤ 30` and the real root `> 1` of `Ψ_A` is at least Lehmer's number.

## What this file contains

* `CirculantStatement`: Theorem 17 of the preprint written as a proposition.  **It is a definition, not a theorem
  of this file.**  Its proof is in the preprint: a bound on `q` by Minkowski's theorem, then an exact enumeration
  of 393 polynomials by two independent programs.  It is not formalized.

* Proved here, and checked by the Lean kernel:
  - `lehmerPenta_eq`: `X ^ 12 - X ^ 7 - X ^ 6 - X ^ 5 + 1` is Lehmer's polynomial times `X ^ 2 - X + 1`
    (the circulant polynomial of Lehmer's number, `q = 12`, `A = {5, 6, 7}`);
  - `lehmerPenta_root`: hence every real root of Lehmer's polynomial is a root of it, so the bound in
    `CirculantStatement` cannot be improved (`circulant_bound_is_attained`);
  - `sum_cos_gt_one`: the analytic step of the bound on `q` (Lemma 16 of the preprint): on the ball
    `2π² ∑ xᵢ² < s - 1` one has `∑ cos (2π xᵢ) > 1`;
  - `twist_generating_function`: the scalar identity behind Lemma 12 (iv) of the preprint: if `a` is the
    generating function of an isometry `U` at a vector of norm `2`, the reflected isometry has the generating
    function `a / (a - 1)`, and `a / (a - 1) - 1 = 1 / (a - 1)`.

Author of this file: Timothy Alec Salem, with the assistance of Claude (Anthropic).
-/

namespace SalemLean

open Polynomial

/-! ## The statement -/

/-- The positivity property of the preprint for the exponent set `A` and the order `q`:
`∑_{a ∈ A} cos (2π k a / q) ≤ 2` for every `k` which is not a multiple of `q`. -/
def HasPositivityProperty (q : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k : ℕ, ¬ q ∣ k → ∑ a ∈ A, Real.cos (2 * Real.pi * k * a / q) ≤ 2

/-- **Theorem 17 of the preprint, as a proposition** (doi:10.5281/zenodo.25122079).  Let `A ⊂ {1, …, q - 1}` be
stable under `a ↦ q - a`, with `3 ≤ |A| ≤ 8` and the positivity property.  Then `q ≤ 30`, and every real root
`x > 1` of `X ^ q + 1 - ∑_{a ∈ A} X ^ a` is at least Lehmer's number (every real root of Lehmer's polynomial is
`≤ x`).

This is a definition.  The proposition is proved in the preprint; the proof is not formalized. -/
def CirculantStatement : Prop :=
  ∀ (q : ℕ) (A : Finset ℕ), 2 ≤ q → (∀ a ∈ A, 0 < a ∧ a < q ∧ q - a ∈ A) → 3 ≤ A.card → A.card ≤ 8 →
    HasPositivityProperty q A →
      q ≤ 30 ∧ ∀ x : ℝ, 1 < x → x ^ q + 1 - ∑ a ∈ A, x ^ a = 0 → ∀ r : ℝ, aeval r lehmer = 0 → r ≤ x

/-- **Question 19 of the preprint, for coefficients `0` and `-1`**: the same conclusion without the bound
`|A| ≤ 8` on the number of terms.  This is a definition.  The question was open when the preprint appeared; it is
answered positively by Theorem 1 of T. A. Salem, *Circulant polynomials without positive coefficients and
Lehmer's number* (2026), doi:10.5281/zenodo.25125829 (see `SalemLean/Unsigned.lean`).  That proof is not
formalized as a whole. -/
def CirculantQuestion : Prop :=
  ∀ (q : ℕ) (A : Finset ℕ), 2 ≤ q → (∀ a ∈ A, 0 < a ∧ a < q ∧ q - a ∈ A) → 3 ≤ A.card →
    HasPositivityProperty q A →
      ∀ x : ℝ, 1 < x → x ^ q + 1 - ∑ a ∈ A, x ^ a = 0 → ∀ r : ℝ, aeval r lehmer = 0 → r ≤ x

/-! ## Lehmer's number -/

/-- The polynomial `X ^ 12 - X ^ 7 - X ^ 6 - X ^ 5 + 1`. -/
noncomputable def lehmerPenta : ℤ[X] := X ^ 12 - X ^ 7 - X ^ 6 - X ^ 5 + 1

/-- It is Lehmer's polynomial times the cyclotomic polynomial `X ^ 2 - X + 1`. -/
theorem lehmerPenta_eq : lehmerPenta = lehmer * (X ^ 2 - X + 1) := by
  unfold lehmerPenta lehmer
  ring

/-- Every real root of Lehmer's polynomial is a root of `X ^ 12 - X ^ 7 - X ^ 6 - X ^ 5 + 1`. -/
theorem lehmerPenta_root (x : ℝ) (h : aeval x lehmer = 0) : aeval x lehmerPenta = 0 := by
  rw [lehmerPenta_eq, map_mul, h, zero_mul]

/-- The same in the form used in `CirculantStatement`, with `q = 12` and `A = {5, 6, 7}`. -/
theorem circulant_bound_is_attained (x : ℝ) (h : aeval x lehmer = 0) :
    x ^ 12 + 1 - ∑ a ∈ ({5, 6, 7} : Finset ℕ), x ^ a = 0 := by
  have h2 := lehmerPenta_root x h
  unfold lehmerPenta at h2
  simp only [map_add, map_sub, map_pow, aeval_X, map_one] at h2
  have h3 : ∑ a ∈ ({5, 6, 7} : Finset ℕ), x ^ a = x ^ 5 + x ^ 6 + x ^ 7 := by
    simp [Finset.sum_insert, add_assoc]
  rw [h3]
  linarith

/-! ## The analytic step of the bound on `q` -/

/-- On the ball `2π² ∑ xᵢ² < s - 1` of `ℝ^s` the sum of the `cos (2π xᵢ)` is larger than `1`. -/
theorem sum_cos_gt_one {s : ℕ} (x : Fin s → ℝ)
    (h : 2 * Real.pi ^ 2 * ∑ i, x i ^ 2 < (s : ℝ) - 1) :
    1 < ∑ i, Real.cos (2 * Real.pi * x i) := by
  have h2 : ∑ i : Fin s, (1 - (2 * Real.pi * x i) ^ 2 / 2) ≤ ∑ i, Real.cos (2 * Real.pi * x i) :=
    Finset.sum_le_sum fun i _ => Real.one_sub_sq_div_two_le_cos
  have h3 : ∑ i : Fin s, (1 - (2 * Real.pi * x i) ^ 2 / 2) = (s : ℝ) - 2 * Real.pi ^ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

/-! ## The scalar identity for the reflected isometry -/

/-- If `a ≠ 1`, then `a - a * (a - 2) / (a - 1) = a / (a - 1)` (Sherman–Morrison for one reflection), and
`a / (a - 1) - 1 = 1 / (a - 1)`. -/
theorem twist_generating_function {K : Type*} [Field K] (a : K) (ha : a ≠ 1) :
    a - a * (a - 2) / (a - 1) = a / (a - 1) ∧ a / (a - 1) - 1 = 1 / (a - 1) := by
  have h : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  constructor
  · field_simp
    ring
  · field_simp
    ring

end SalemLean
