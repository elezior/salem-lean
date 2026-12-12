import Mathlib
import SalemLean.Circulant

/-!
# Circulant polynomials without positive coefficients

Companion to the preprint: T. A. Salem, *Circulant polynomials without positive coefficients and Lehmer's
number* (2026), doi:10.5281/zenodo.25125829.

Let `q ≥ 2` and `w : {1, …, q - 1} → ℕ` with `w (q - a) = w a`, `∑ w a ≥ 3` and
`∑ w a * cos (2π k a / q) ≤ 2` for all `k` not divisible by `q`.  Theorem 1 of the preprint: the real root
`x > 1` of `X ^ q + 1 - ∑ w a * X ^ a` is larger than `203 / 200`, and in fact at least Lehmer's number.

## What this file contains

* `UnsignedStatement`: Theorem 1 of the preprint written as a proposition.  **It is a definition, not a theorem
  of this file.**  Its proof is in the preprint and is not formalized as a whole.

* `CirculantQuestionGeneral`: the question which remains open (coefficients of any signs), as a definition.

* Proved here, and checked by the Lean kernel, the arithmetic steps of that proof:
  - `triangle_identity`, `triangle_inequality`, `q_bound`: Lemma 6 (the count of triangles): from the
    Cauchy–Schwarz inequality `M₂² ≤ M₁ M₃` to `q (D₂ - 4) ≤ (D₂ - 4) (4 D₂ + 10) + 36`;
  - `sum_le_sum_mul_cosh`: the inequality behind Lemma 5 (b);
  - `discriminant_of_nonneg`: the last step of the local lemma (Lemma 7);
  - `localPhi_expand`: formula (4) for the polynomial `Φ` of the local lemma;
  - `escape_small_A`, `escape_large_A`, `escape_small_B`, `escape_large_B`: Lemma 9, that is, `Φ > 0` at
    all the "escape states" for `(N, δ, K) = (33, 0, 5)` and `(58, 2, 7)`.  An escape state is
    `(s₁ + m, s₂ + m ^ 2)` with `0 ≤ s₁ ≤ s₂ ≤ K`, `m ≥ 1`, `s₂ + m ^ 2 > K`; for `m ≤ 4` it lies in the box
    treated by `escape_small_*`, and for `m ≥ 5` it is treated by `escape_large_*`;
  - `budget_two`, `budget_next`, `budget_next_B`, `eta_bound`: the numerical constants of Sections 4 and 6;
  - `case_one_impossible`, `case_two_impossible`: the two final contradictions of Section 4.

Author of this file: Timothy Alec Salem, with the assistance of Claude (Anthropic).
-/

namespace SalemLean

open Polynomial

/-! ## The statement -/

/-- The positivity property for weights: `∑_{0<a<q} w a * cos (2π k a / q) ≤ 2` for every `k` which is not a
multiple of `q`. -/
def HasWeightedPositivity (q : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ¬ q ∣ k → ∑ a ∈ Finset.Ioo 0 q, (w a : ℝ) * Real.cos (2 * Real.pi * k * a / q) ≤ 2

/-- **Theorem 1 of the preprint, as a proposition.**  Let `w` be symmetric (`w (q - a) = w a`) with
`∑ w a ≥ 3` and the positivity property.  Then every real root `x > 1` of `X ^ q + 1 - ∑ w a * X ^ a` is larger
than `203 / 200` and at least Lehmer's number (every real root of Lehmer's polynomial is `≤ x`).

This is a definition.  The proposition is proved in the preprint; the proof is not formalized as a whole. -/
def UnsignedStatement : Prop :=
  ∀ (q : ℕ) (w : ℕ → ℕ), 2 ≤ q → (∀ a, 0 < a → a < q → w (q - a) = w a) →
    3 ≤ ∑ a ∈ Finset.Ioo 0 q, w a → HasWeightedPositivity q w →
      ∀ x : ℝ, 1 < x → x ^ q + 1 - ∑ a ∈ Finset.Ioo 0 q, (w a : ℝ) * x ^ a = 0 →
        (203 / 200 : ℝ) < x ∧ ∀ r : ℝ, aeval r lehmer = 0 → r ≤ x

/-! ## The question which remains open -/

/-- The positivity property for a symmetric sequence of integers `ψ (1), …, ψ (q - 1)` of any signs, that is,
for `Ψ = 1 + ∑ ψ a * X ^ a + X ^ q`: `Ψ(ω) ≥ 0` at the `q`-th roots of unity `ω ≠ 1`, and `Ψ(1) < 0`. -/
def HasGeneralPositivity (q : ℕ) (ψ : ℕ → ℤ) : Prop :=
  (∀ k : ℕ, ¬ q ∣ k →
      0 ≤ 2 + ∑ a ∈ Finset.Ioo 0 q, (ψ a : ℝ) * Real.cos (2 * Real.pi * k * a / q)) ∧
    2 + ∑ a ∈ Finset.Ioo 0 q, ψ a < 0

/-- **Open question** (Question 19 of the preprint doi:10.5281/zenodo.25122079 in its general form; open on
12 December 2026): for every `Ψ = 1 + ∑ ψ a * X ^ a + X ^ q` with the positivity property, every real root
`x > 1` of `Ψ` is at least Lehmer's number.  This is a definition; it is not known whether the proposition
holds.  It is proved in the preprint doi:10.5281/zenodo.25125829 when no `ψ a` is positive (`UnsignedStatement`),
and it is implied by the conjecture that Lehmer's number is the smallest Salem number. -/
def CirculantQuestionGeneral : Prop :=
  ∀ (q : ℕ) (ψ : ℕ → ℤ), 2 ≤ q → (∀ a, 0 < a → a < q → ψ (q - a) = ψ a) → HasGeneralPositivity q ψ →
    ∀ x : ℝ, 1 < x → 1 + ∑ a ∈ Finset.Ioo 0 q, (ψ a : ℝ) * x ^ a + x ^ q = 0 →
      ∀ r : ℝ, aeval r lehmer = 0 → r ≤ x

/-! ## Lemma 6: the count of triangles -/

/-- With `M₁ = 2q + N`, `M₂ = q (D + 4) - N²`, `M₃ = q (6D + 8) + N³ - qT`, the difference `M₁ M₃ - M₂²` is
`q` times the difference of the two sides of Lemma 6. -/
theorem triangle_identity (q N D T : ℝ) :
    (2 * q + N) * (q * (6 * D + 8) + N ^ 3 - q * T) - (q * (D + 4) - N ^ 2) ^ 2
      = q * (2 * N * (N + 2) ^ 2 + 2 * N * (N + 3) * D - q * D * (D - 4) - (2 * q + N) * T) := by
  ring

/-- Lemma 6, first statement: Cauchy–Schwarz `M₂² ≤ M₁ M₃` gives the inequality. -/
theorem triangle_inequality (q N D T : ℝ) (hq : 0 < q)
    (hCS : (q * (D + 4) - N ^ 2) ^ 2 ≤ (2 * q + N) * (q * (6 * D + 8) + N ^ 3 - q * T)) :
    q * D * (D - 4) + (2 * q + N) * T ≤ 2 * N * (N + 2) ^ 2 + 2 * N * (N + 3) * D := by
  have h := triangle_identity q N D T
  have h3 : 0 ≤ 2 * N * (N + 2) ^ 2 + 2 * N * (N + 3) * D - q * D * (D - 4) - (2 * q + N) * T := by
    by_contra hneg
    have h4 := mul_neg_of_pos_of_neg hq (not_le.mp hneg)
    linarith
  linarith

/-- Lemma 6, second statement: if `T ≥ 0`, `0 ≤ N`, `N + 2 ≤ D` and `D > 4`, then
`q (D - 4) ≤ (D - 4)(4D + 10) + 36`, that is, `q ≤ 4D + 10 + 36 / (D - 4)`. -/
theorem q_bound (q N D T : ℝ) (hq : 0 < q) (hN : 0 ≤ N) (hND : N + 2 ≤ D) (hD : 4 < D) (hT : 0 ≤ T)
    (h : q * D * (D - 4) + (2 * q + N) * T ≤ 2 * N * (N + 2) ^ 2 + 2 * N * (N + 3) * D) :
    q * (D - 4) ≤ (D - 4) * (4 * D + 10) + 36 := by
  have a1 : N ≤ D - 2 := by linarith
  have a2 : (N + 2) ^ 2 ≤ D ^ 2 := by nlinarith
  have a3 : N * (N + 2) ^ 2 ≤ (D - 2) * D ^ 2 :=
    mul_le_mul a1 a2 (by positivity) (by linarith)
  have a4 : N * (N + 3) ≤ (D - 2) * (D + 1) :=
    mul_le_mul a1 (by linarith) (by linarith) (by linarith)
  have a5 : N * (N + 3) * D ≤ (D - 2) * (D + 1) * D :=
    mul_le_mul_of_nonneg_right a4 (by linarith)
  have h1 : 2 * N * (N + 2) ^ 2 + 2 * N * (N + 3) * D ≤ 2 * D * (D - 2) * (2 * D + 1) := by
    nlinarith [a3, a5]
  have h2 : 0 ≤ (2 * q + N) * T := mul_nonneg (by linarith) hT
  have h3 : q * D * (D - 4) ≤ 2 * D * (D - 2) * (2 * D + 1) := by linarith
  have hDpos : 0 < D := by linarith
  have h4 : q * (D - 4) ≤ 2 * (D - 2) * (2 * D + 1) := by
    by_contra hneg
    have h5 := mul_lt_mul_of_pos_left (not_le.mp hneg) hDpos
    nlinarith [h5, h3]
  have h6 : 2 * (D - 2) * (2 * D + 1) = (D - 4) * (4 * D + 10) + 36 := by ring
  linarith

/-! ## Lemma 5 (b) -/

/-- `∑ w a ≤ ∑ w a * cosh (y a)` for non-negative weights: with `y a = (q / 2 - a) l` this is
`D₁ ≤ 2 cosh (q l / 2)`. -/
theorem sum_le_sum_mul_cosh (s : Finset ℕ) (w y : ℕ → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) :
    ∑ a ∈ s, w a ≤ ∑ a ∈ s, w a * Real.cosh (y a) := by
  apply Finset.sum_le_sum
  intro a ha
  have h1 := Real.one_le_cosh (y a)
  nlinarith [hw a ha]

/-! ## Lemma 7: the local lemma -/

/-- If `a - b β + c β² ≥ 0` for all `β ≥ 0`, with `b > 0` and `c > 0`, then `b² ≤ 4 a c`. -/
theorem discriminant_of_nonneg (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ β : ℝ, 0 ≤ β → 0 ≤ a - b * β + c * β ^ 2) : b ^ 2 ≤ 4 * a * c := by
  have h1 := h (b / (2 * c)) (by positivity)
  have hc' : c ≠ 0 := ne_of_gt hc
  have key : 4 * c * (a - b * (b / (2 * c)) + c * (b / (2 * c)) ^ 2) = 4 * a * c - b ^ 2 := by
    field_simp
    ring
  have h2 : 0 ≤ 4 * c * (a - b * (b / (2 * c)) + c * (b / (2 * c)) ^ 2) :=
    mul_nonneg (by positivity) h1
  rw [key] at h2
  linarith

/-- The polynomial `Φ_{N,δ}(k₁, k₂)` of the local lemma. -/
def localPhi (N d k1 k2 : ℤ) : ℤ :=
  (2 * N * k1 + N * k2 + k1 ^ 2 + (2 - d) * k1) ^ 2 - 4 * N * (N + 1 + k1) * (k1 ^ 2 + k2 + k1 * k2)

/-- Formula (4) of the preprint. -/
theorem localPhi_expand (N d k1 k2 : ℤ) :
    localPhi N d k1 k2 = N ^ 2 * k2 * (k2 - 4)
      - N * (2 * k1 ^ 2 * k2 + 4 * k1 * k2 + 4 * k2 - 4 * k1 ^ 2 + 2 * d * k1 * (2 * k1 + k2))
      + k1 ^ 2 * (k1 + 2 - d) ^ 2 := by
  unfold localPhi
  ring

/-- A sufficient condition for `Φ > 0`, used for the escape states with `m ≥ 5`. -/
theorem localPhi_pos_of {N d k1 k2 : ℤ} (hN : 0 < N)
    (h : k2 * (2 * k1 ^ 2 + 4 * k1 + 4) + 2 * d * k1 * (2 * k1 + k2) < N * (k2 * (k2 - 4))) :
    0 < localPhi N d k1 k2 := by
  have key : localPhi N d k1 k2
      = N * (N * (k2 * (k2 - 4)) - (k2 * (2 * k1 ^ 2 + 4 * k1 + 4) + 2 * d * k1 * (2 * k1 + k2)))
        + 4 * (N * k1 ^ 2) + (k1 * (k1 + 2 - d)) ^ 2 := by
    unfold localPhi
    ring
  have h1 : 0 < N * (N * (k2 * (k2 - 4)) - (k2 * (2 * k1 ^ 2 + 4 * k1 + 4) + 2 * d * k1 * (2 * k1 + k2))) :=
    mul_pos hN (sub_pos.mpr h)
  have h2 : 0 ≤ N * k1 ^ 2 := mul_nonneg hN.le (sq_nonneg k1)
  have h3 : 0 ≤ (k1 * (k1 + 2 - d)) ^ 2 := sq_nonneg _
  rw [key]
  linarith

/-! ## Lemma 9: the escape states -/

set_option maxRecDepth 100000 in
/-- Case (a), `N = 33`, `δ = 0`, `K = 5`: `Φ > 0` on the box `6 ≤ k₂ ≤ 21`, `1 ≤ k₁ ≤ 9`, `k₁ ≤ k₂`, which
contains all escape states with `m ≤ 4`. -/
theorem escape_small_A :
    ∀ k2 ∈ Finset.range 22, ∀ k1 ∈ Finset.range 10, 6 ≤ k2 → 1 ≤ k1 → k1 ≤ k2 →
      0 < localPhi 33 0 (k1 : ℤ) (k2 : ℤ) := by
  decide

/-- Case (a), escape states with `m ≥ 5`. -/
theorem escape_large_A (s1 s2 m : ℤ) (hs1 : 0 ≤ s1) (h1 : s1 ≤ s2) (h2 : s2 ≤ 5) (hm : 5 ≤ m) :
    0 < localPhi 33 0 (s1 + m) (s2 + m ^ 2) := by
  apply localPhi_pos_of (by norm_num)
  have hs2 : 0 ≤ s2 := le_trans hs1 h1
  have hmm : 0 ≤ (m - 5) * (m - 5) := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm)
  have hk2 : 0 < s2 + m ^ 2 := by nlinarith
  have hA : (s1 + m) ^ 2 ≤ (5 + m) ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr (le_trans h1 h2)) (by linarith : (0 : ℤ) ≤ 5 + s1 + 2 * m)
    nlinarith
  have hin : 2 * (s1 + m) ^ 2 + 4 * (s1 + m) + 4 < 33 * ((s2 + m ^ 2) - 4) := by
    nlinarith
  have hfin := mul_lt_mul_of_pos_left hin hk2
  nlinarith

set_option maxRecDepth 100000 in
/-- Case (b), `N = 58`, `δ = 2`, `K = 7`: `Φ > 0` on the box `8 ≤ k₂ ≤ 23`, `1 ≤ k₁ ≤ 11`, `k₁ ≤ k₂`. -/
theorem escape_small_B :
    ∀ k2 ∈ Finset.range 24, ∀ k1 ∈ Finset.range 12, 8 ≤ k2 → 1 ≤ k1 → k1 ≤ k2 →
      0 < localPhi 58 2 (k1 : ℤ) (k2 : ℤ) := by
  decide

/-- Case (b), escape states with `m ≥ 5`. -/
theorem escape_large_B (s1 s2 m : ℤ) (hs1 : 0 ≤ s1) (h1 : s1 ≤ s2) (h2 : s2 ≤ 7) (hm : 5 ≤ m) :
    0 < localPhi 58 2 (s1 + m) (s2 + m ^ 2) := by
  apply localPhi_pos_of (by norm_num)
  have hs2 : 0 ≤ s2 := le_trans hs1 h1
  have hmm : 0 ≤ (m - 5) * (m - 5) := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm)
  have hk2 : 0 < s2 + m ^ 2 := by nlinarith
  have hA : (s1 + m) ^ 2 ≤ (7 + m) ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr (le_trans h1 h2)) (by linarith : (0 : ℤ) ≤ 7 + s1 + 2 * m)
    nlinarith
  have hB : (7 + m) ^ 2 ≤ 6 * m ^ 2 := by nlinarith
  have hC : 8 * (s1 + m) ^ 2 ≤ 48 * (s2 + m ^ 2) := by nlinarith
  have hin : 2 * (s1 + m) ^ 2 + 8 * (s1 + m) + 52 < 58 * ((s2 + m ^ 2) - 4) := by
    nlinarith
  have hfin := mul_lt_mul_of_pos_left hin hk2
  nlinarith

/-! ## The constants of Sections 4 and 6 -/

/-- `2 τ₀⁻³³ > 1.0295` for `τ₀ = 203 / 200`: the first non-zero weight is `1`. -/
theorem budget_two : (10295 / 10000 : ℚ) < 2 * (200 / 203) ^ 33 := by norm_num

/-- `τ₀⁻³³ + τ₀⁻⁵⁸ > 1.0295`: the second element of the support is at least `59`. -/
theorem budget_next : (10295 / 10000 : ℚ) < (200 / 203) ^ 33 + (200 / 203) ^ 58 := by norm_num

/-- `τ₀⁻³³ + τ₀⁻⁶³ > 1`: in the borderline case the second element of the support is at least `64`. -/
theorem budget_next_B : (1 : ℚ) < (200 / 203) ^ 33 + (200 / 203) ^ 63 := by norm_num

/-- `17 - 12 √2 < 0.0295`, in the form `(17 - 0.0295)² < 288 = (12 √2)²`. -/
theorem eta_bound : (17 - 295 / 10000 : ℚ) ^ 2 < 288 := by norm_num

/-- First case of the proof of Theorem 1: `33 D₂ ≤ 5 (q - 33)` and `q < 4 D₂ + 11.4` are incompatible. -/
theorem case_one_impossible (q D : ℝ) (hq : 0 < q) (h1 : 33 * D ≤ 5 * (q - 33)) (h2 : q < 4 * D + 57 / 5) :
    False := by
  linarith

/-- Second case: `58 (D₂ - 2) ≤ 7 (q - 58)` and `q < 4 D₂ + 11.4` are incompatible. -/
theorem case_two_impossible (q D : ℝ) (hq : 0 < q) (h1 : 58 * (D - 2) ≤ 7 * (q - 58))
    (h2 : q < 4 * D + 57 / 5) : False := by
  linarith

end SalemLean
