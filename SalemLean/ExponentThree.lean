import Mathlib
import SalemLean.LehmerLevelOne

/-!
# Salem's construction with exponent at least three

Companion to the preprint: T. A. Salem, *Salem's construction with exponent at least three does not go below
Lehmer's number* (2026), doi:10.5281/zenodo.25092717.

Let `P` be the minimal polynomial of a Pisot number and `P*` its reciprocal polynomial (`Polynomial.reverse`).
The preprint proves that for every exponent `m ≥ 3`, every real root `> 1` of `X ^ m * P + P*` or of
`X ^ m * P - P*` is at least Lehmer's number `1.17628...`, the largest real root of Lehmer's polynomial `L`
(`SalemLean.lehmer`), and that this bound is attained for exactly three pairs `(P, m)`.

## What this file contains

* `ExponentThreeStatement`: the theorem of the preprint written as a proposition.  **It is a definition, not a
  theorem of this file.**  Its proof is in the preprint and is not formalized: it rests on the theory of Dufresnoy
  and Pisot (1955) and on lemmas of Boyd (1978), which are not in Mathlib, and on an exhaustive search in exact
  arithmetic.

* Proved here, and checked by the Lean kernel:
  - `lehmer_root_exists`: Lehmer's polynomial has a real root between `1.176` and `1.177`;
  - `lehmer_exponent_four` and `lehmer_exponent_three` (with `lehmer_level_one` of `LehmerLevelOne.lean` for the
    exponent `8`): the three pairs `(P, m)` of the preprint for which the bound is attained all give the polynomial
    `(X - 1) * L`;
  - `lehmer_number_is_attained`: hence the bound in `ExponentThreeStatement` cannot be improved;
  - `fibA_reverse`, `fib_identity`, `fib_no_real_root_gt_one`: the identity of the preprint for the polynomials
    `A = X ^ n * (X ^ 2 - X - 1) ± 1`, which are met along the expansion of `1 / (1 - X - X ^ 2)`, and its
    consequence: with the exponent `3` they produce no Salem number.

Not proved here: that the three polynomials `P` are Pisot polynomials, and the statement itself.

Author of this file: Timothy Alec Salem, with the assistance of Claude (Anthropic).
-/

namespace SalemLean

open Polynomial

/-! ## The statement -/

/-- A Pisot polynomial: the minimal polynomial of a Pisot number, that is a monic irreducible integer polynomial
with a real root `θ > 1` whose other complex roots have modulus `< 1`. -/
def IsPisotPolynomial (P : ℤ[X]) : Prop :=
  P.Monic ∧ Irreducible P ∧ ∃ (θ : ℝ) (s : Multiset ℂ),
    1 < θ ∧ (P.map (Int.castRingHom ℂ)).roots = (θ : ℂ) ::ₘ s ∧ ∀ z ∈ s, ‖z‖ < 1

/-- **The theorem of the preprint, as a proposition** (Theorem 1 of doi:10.5281/zenodo.25092717, without its
equality clause).  For a Pisot polynomial `P`, an exponent `m ≥ 3` and a real root `x > 1` of `X ^ m * P + P*` or of
`X ^ m * P - P*`: every real root of Lehmer's polynomial is `≤ x`, that is, `x` is at least Lehmer's number.

This is a definition.  The proposition is proved in the preprint; the proof is not formalized. -/
def ExponentThreeStatement : Prop :=
  ∀ P : ℤ[X], IsPisotPolynomial P → ∀ m : ℕ, 3 ≤ m → ∀ x : ℝ, 1 < x →
    (aeval x (X ^ m * P + P.reverse) = 0 ∨ aeval x (X ^ m * P - P.reverse) = 0) →
      ∀ r : ℝ, aeval r lehmer = 0 → r ≤ x

/-! ## Lehmer's number -/

/-- Lehmer's polynomial as a real function. -/
def lehmerFun (x : ℝ) : ℝ := x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1

lemma aeval_lehmer (x : ℝ) : aeval x lehmer = lehmerFun x := by
  simp [lehmer, lehmerFun]

/-- Lehmer's polynomial has a real root between `1.176` and `1.177`. -/
theorem lehmer_root_exists : ∃ r : ℝ, 1176 / 1000 < r ∧ r < 1177 / 1000 ∧ aeval r lehmer = 0 := by
  have hcont : ContinuousOn lehmerFun (Set.Icc (1176 / 1000) (1177 / 1000)) := by
    apply Continuous.continuousOn
    unfold lehmerFun
    fun_prop
  have ha : lehmerFun (1176 / 1000) < 0 := by norm_num [lehmerFun]
  have hb : 0 < lehmerFun (1177 / 1000) := by norm_num [lehmerFun]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by norm_num) hcont ⟨ha.le, hb.le⟩
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, ?_⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith
  · rw [aeval_lehmer]
    exact hr0

/-! ## The three pairs for which the bound is attained -/

/-- The reflection of a power of `X`. -/
lemma reflect_X_pow_of_le (N k : ℕ) (h : k ≤ N) : reflect N (X ^ k : ℤ[X]) = X ^ (N - k) := by
  have h' := reflect_C_mul_X_pow (R := ℤ) N k (c := 1)
  rw [C_1, one_mul, one_mul, revAt_le h] at h'
  exact h'

/-- The polynomial `X^7 - X^5 - X^4 - X^3 - X^2 - X - 1` of the preprint. -/
noncomputable def pisot7 : ℤ[X] := X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 - X ^ 2 - X - 1

/-- The polynomial `X^8 - X^6 - 2X^5 - 2X^4 - 2X^3 - 2X^2 - 2X - 1` of the preprint. -/
noncomputable def pisot8 : ℤ[X] :=
  X ^ 8 - X ^ 6 - 2 * X ^ 5 - 2 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1

lemma pisot7_reverse : pisot7.reverse = 1 - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 := by
  have hdeg : (X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]).natDegree = 7 := by compute_degree!
  have e7 : reflect 7 (X ^ 7 : ℤ[X]) = 1 := by
    have h := reflect_X_pow_of_le 7 7 le_rfl
    rwa [Nat.sub_self, pow_zero] at h
  have e5 : reflect 7 (X ^ 5 : ℤ[X]) = X ^ 2 := reflect_X_pow_of_le 7 5 (by norm_num)
  have e4 : reflect 7 (X ^ 4 : ℤ[X]) = X ^ 3 := reflect_X_pow_of_le 7 4 (by norm_num)
  have e3 : reflect 7 (X ^ 3 : ℤ[X]) = X ^ 4 := reflect_X_pow_of_le 7 3 (by norm_num)
  have e2 : reflect 7 (X ^ 2 : ℤ[X]) = X ^ 5 := reflect_X_pow_of_le 7 2 (by norm_num)
  have e1 : reflect 7 (X : ℤ[X]) = X ^ 6 := by
    have h := reflect_X_pow_of_le 7 1 (by norm_num)
    rwa [pow_one] at h
  have e0 : reflect 7 (1 : ℤ[X]) = X ^ 7 := by
    have h := reflect_X_pow_of_le 7 0 (by norm_num)
    rwa [pow_zero] at h
  rw [pisot7, reverse, hdeg]
  simp only [reflect_sub, e7, e5, e4, e3, e2, e1, e0]

lemma pisot8_reverse :
    pisot8.reverse = 1 - X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 - 2 * X ^ 7 - X ^ 8 := by
  have hdeg : (X ^ 8 - X ^ 6 - 2 * X ^ 5 - 2 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1 : ℤ[X]).natDegree = 8 := by
    compute_degree!
  have e8 : reflect 8 (X ^ 8 : ℤ[X]) = 1 := by
    have h := reflect_X_pow_of_le 8 8 le_rfl
    rwa [Nat.sub_self, pow_zero] at h
  have e6 : reflect 8 (X ^ 6 : ℤ[X]) = X ^ 2 := reflect_X_pow_of_le 8 6 (by norm_num)
  have e5 : reflect 8 (X ^ 5 : ℤ[X]) = X ^ 3 := reflect_X_pow_of_le 8 5 (by norm_num)
  have e4 : reflect 8 (X ^ 4 : ℤ[X]) = X ^ 4 := reflect_X_pow_of_le 8 4 (by norm_num)
  have e3 : reflect 8 (X ^ 3 : ℤ[X]) = X ^ 5 := reflect_X_pow_of_le 8 3 (by norm_num)
  have e2 : reflect 8 (X ^ 2 : ℤ[X]) = X ^ 6 := reflect_X_pow_of_le 8 2 (by norm_num)
  have e1 : reflect 8 (X : ℤ[X]) = X ^ 7 := by
    have h := reflect_X_pow_of_le 8 1 (by norm_num)
    rwa [pow_one] at h
  have e0 : reflect 8 (1 : ℤ[X]) = X ^ 8 := by
    have h := reflect_X_pow_of_le 8 0 (by norm_num)
    rwa [pow_zero] at h
  have key : reflect 8 (X ^ 8 - X ^ 6 - 2 * X ^ 5 - 2 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1 : ℤ[X])
      = 1 - X ^ 2 - (X ^ 3 + X ^ 3) - (X ^ 4 + X ^ 4) - (X ^ 5 + X ^ 5) - (X ^ 6 + X ^ 6) - (X ^ 7 + X ^ 7)
        - X ^ 8 := by
    simp only [two_mul, reflect_sub, reflect_add, e8, e6, e5, e4, e3, e2, e1, e0]
  rw [pisot8, reverse, hdeg, key]
  ring

/-- **Exponent 4**: `(X - 1) L = X^4 P - P*` with `P = X^7 - X^5 - X^4 - X^3 - X^2 - X - 1`. -/
theorem lehmer_exponent_four : (X - 1) * lehmer = X ^ 4 * pisot7 - pisot7.reverse := by
  rw [pisot7_reverse]
  unfold lehmer pisot7
  ring

/-- **Exponent 3**: `(X - 1) L = X^3 P - P*` with `P = X^8 - X^6 - 2X^5 - 2X^4 - 2X^3 - 2X^2 - 2X - 1`. -/
theorem lehmer_exponent_three : (X - 1) * lehmer = X ^ 3 * pisot8 - pisot8.reverse := by
  rw [pisot8_reverse]
  unfold lehmer pisot8
  ring

/-- **The bound is attained.**  There is a real number `x > 1` (Lehmer's number) which is a root of Lehmer's
polynomial and of the three polynomials `X ^ m * P - P*` with `(P, m) = (X^3 - X - 1, 8)`,
`(X^7 - X^5 - X^4 - X^3 - X^2 - X - 1, 4)` and `(X^8 - X^6 - 2X^5 - 2X^4 - 2X^3 - 2X^2 - 2X - 1, 3)`. -/
theorem lehmer_number_is_attained :
    ∃ x : ℝ, 1 < x ∧ aeval x lehmer = 0 ∧
      aeval x (X ^ 8 * plastic - plastic.reverse) = 0 ∧
      aeval x (X ^ 4 * pisot7 - pisot7.reverse) = 0 ∧
      aeval x (X ^ 3 * pisot8 - pisot8.reverse) = 0 := by
  obtain ⟨r, hr1, -, hr0⟩ := lehmer_root_exists
  refine ⟨r, by linarith, hr0, ?_, ?_, ?_⟩
  · rw [← lehmer_level_one, map_mul, hr0, mul_zero]
  · rw [← lehmer_exponent_four, map_mul, hr0, mul_zero]
  · rw [← lehmer_exponent_three, map_mul, hr0, mul_zero]

/-! ## The polynomials met along the expansion of `1 / (1 - X - X ^ 2)` -/

/-- `A = X ^ n * (X ^ 2 - X - 1) + η` (`η = ± 1` in the preprint). -/
noncomputable def fibA (n : ℕ) (η : ℤ) : ℤ[X] := X ^ n * (X ^ 2 - X - 1) + C η

/-- `1 - X - X ^ 2 + η X ^ (n + 2)`: the reciprocal polynomial of `fibA n η`, see `fibA_reverse`. -/
noncomputable def fibAstar (n : ℕ) (η : ℤ) : ℤ[X] := 1 - X - X ^ 2 + C η * X ^ (n + 2)

lemma fibA_eq (n : ℕ) (η : ℤ) : fibA n η = X ^ (n + 2) - X ^ (n + 1) - X ^ n + C η := by
  unfold fibA
  ring

lemma fibA_natDegree (n : ℕ) (η : ℤ) : (fibA n η).natDegree = n + 2 := by
  have h1 : (X ^ (n + 2) - X ^ (n + 1) : ℤ[X]).natDegree = n + 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have h2 : (X ^ (n + 2) - X ^ (n + 1) - X ^ n : ℤ[X]).natDegree = n + 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [h1]
  rw [fibA_eq, natDegree_add_C, h2]

/-- The reciprocal polynomial of `A = X ^ n * (X ^ 2 - X - 1) + η` is `1 - X - X ^ 2 + η X ^ (n + 2)`. -/
lemma fibA_reverse (n : ℕ) (η : ℤ) : (fibA n η).reverse = fibAstar n η := by
  have e2 : reflect (n + 2) (X ^ (n + 2) : ℤ[X]) = 1 := by
    rw [reflect_X_pow_of_le _ _ le_rfl, Nat.sub_self, pow_zero]
  have e1 : reflect (n + 2) (X ^ (n + 1) : ℤ[X]) = X := by
    rw [reflect_X_pow_of_le _ _ (by omega), show n + 2 - (n + 1) = 1 by omega, pow_one]
  have e0 : reflect (n + 2) (X ^ n : ℤ[X]) = X ^ 2 := by
    rw [reflect_X_pow_of_le _ _ (by omega), show n + 2 - n = 2 by omega]
  rw [reverse, fibA_natDegree, fibA_eq, reflect_add, reflect_sub, reflect_sub, e2, e1, e0, reflect_C]
  unfold fibAstar
  ring

/-- **The identity of the preprint** (Lemma 9 there): for `A = X ^ n * (X ^ 2 - X - 1) + η` and `η = ± 1`,
`X ^ 3 * A + η A* = η (1 + η X ^ (n + 2)) (X - 1) ^ 2 (X + 1)`. -/
theorem fib_identity (n : ℕ) (η : ℤ) (hη : η = 1 ∨ η = -1) :
    X ^ 3 * fibA n η + C η * fibAstar n η
      = C η * ((1 + C η * X ^ (n + 2)) * (X - 1) ^ 2 * (X + 1)) := by
  rcases hη with rfl | rfl
  · simp only [fibA, fibAstar, C_1]
    ring
  · simp only [fibA, fibAstar, C_neg, C_1]
    ring

lemma aeval_fib_rhs (n : ℕ) (η : ℤ) (x : ℝ) :
    aeval x (C η * ((1 + C η * X ^ (n + 2)) * (X - 1) ^ 2 * (X + 1)))
      = (η : ℝ) * ((1 + (η : ℝ) * x ^ (n + 2)) * (x - 1) ^ 2 * (x + 1)) := by
  simp

/-- **No Salem number from this family with the exponent 3.**  For `A = X ^ n * (X ^ 2 - X - 1) + η`, `η = ± 1`,
the polynomial `X ^ 3 * A + η A*` of Salem's construction has no real root larger than `1`: its roots are roots of
unity. -/
theorem fib_no_real_root_gt_one (n : ℕ) (η : ℤ) (hη : η = 1 ∨ η = -1) (x : ℝ) (hx : 1 < x) :
    aeval x (X ^ 3 * fibA n η + C η * (fibA n η).reverse) ≠ 0 := by
  rw [fibA_reverse, fib_identity n η hη, aeval_fib_rhs]
  have hpow : 1 < x ^ (n + 2) := one_lt_pow₀ hx (by omega)
  have hη' : (η : ℝ) = 1 ∨ (η : ℝ) = -1 := by
    rcases hη with rfl | rfl <;> simp
  have h1 : (η : ℝ) ≠ 0 := by
    rcases hη' with h | h <;> rw [h] <;> norm_num
  have h2 : 1 + (η : ℝ) * x ^ (n + 2) ≠ 0 := by
    rcases hη' with h | h <;> rw [h] <;> intro h0 <;> linarith
  have h3 : (x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hx).ne'
  have h4 : x + 1 ≠ 0 := by
    intro h0
    linarith
  exact mul_ne_zero h1 (mul_ne_zero (mul_ne_zero h2 h3) h4)

end SalemLean
