import Mathlib

/-!
# Salem's construction with exponent at least two: the numbers and the algebra of the two-orbit theorem

Companion to the preprint: T. A. Salem, *Salem's construction with exponent at least two does not go below
Lehmer's number* (22 December 2026), doi:10.5281/zenodo.25512688, https://github.com/elezior/salem-exponent-two.

In that preprint, Theorem 4 (two orbits) is proved by four lemmas and a discussion of cases, with the numbers
`r = 203/200` and `l₀ = log r`.  This file contains, checked by the Lean kernel, the numerical inequalities and
the algebraic steps of that proof, and a formal statement of the main theorem.

## What this file contains

* `four_sinh_sq`, `tanh_half`, `tanh_pow`: `4 sinh²(l/2) = (eˡ - 1)²/eˡ` and `tanh(l/2) = (eˡ - 1)/(eˡ + 1)`;
  so `4 sinh²(l₀/2) = 9/40600` (`four_sinh_sq_r`) and `tanh(n l₀/2) = (rⁿ - 1)/(rⁿ + 1)`.
* The numbers of Lemma 6 (twist): `pow_80_lt` (`r^80 < 3.3`), `beta_gt` (if `t ≥ 1` and
  `t + 1/t ≥ 1 + √2` then `t² > 3.5`).  (`r^64 < 2.594 < (3 + √5)/2` is in `SalemLean.Words`.)
* The numbers of Lemma 7 (structure): `structure_numbers`, and `structure_mono` (`K T/(T - 2K)` decreases).
* The first case of the proof (dense patterns): `pow_65_gt`, `pow_9_gt`, `dense_G`, `dense_ratio`,
  `dense_square`, `tanh_one`, `tanh_two`, `mobius_mono`, `dense_first`, `dense_second`.
* Lemma 10 (few points): `few_points_quad`, `few_points_algebra`, `few_points_zero`, `few_points_three`.
* Case (I): `case_one`.
* Case (II): `sum_sq`, `sum_cube`, `fejer_sum` (`Σ_{0<|k|<M} (1 - |k|/M) k² = M (M² - 1)/6`), `case_two_step`,
  `case_two_number` (`4 π √27 < 65.3`).
* The elementary bound of Section 6 (a check of the search trees in low degree): `box_identity`
  (`|y - α|² - |1 - y α|² = (y² - 1)(1 - |α|²)`), `box_bound` (`y² (θ - y) ≤ θ y - 1` gives `θ ≤ y + 1 + 1/y`),
  `box_number`.
* `MainStatement`: the statement of Theorem 1 of the preprint, as a proposition.

**Not** formalised: the theorems of the preprint.  `MainStatement` is a definition; it is not proved here.
-/

namespace SalemLean.ExponentTwo

open Finset Polynomial

/-! ## Hyperbolic functions at `l₀ = log (203/200)` -/

/-- `4 sinh²(l/2) = (eˡ - 1)²/eˡ`. -/
theorem four_sinh_sq (l : ℝ) : 4 * Real.sinh (l / 2) ^ 2 = (Real.exp l - 1) ^ 2 / Real.exp l := by
  have ht : 0 < Real.exp (l / 2) := Real.exp_pos _
  have h1 : Real.exp l = Real.exp (l / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : Real.exp (-(l / 2)) = (Real.exp (l / 2))⁻¹ := Real.exp_neg _
  rw [Real.sinh_eq, h2, h1]
  field_simp
  ring

/-- `tanh(l/2) = (eˡ - 1)/(eˡ + 1)`. -/
theorem tanh_half (l : ℝ) : Real.tanh (l / 2) = (Real.exp l - 1) / (Real.exp l + 1) := by
  have ht : 0 < Real.exp (l / 2) := Real.exp_pos _
  have h1 : Real.exp l = Real.exp (l / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : Real.exp (-(l / 2)) = (Real.exp (l / 2))⁻¹ := Real.exp_neg _
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h2, h1]
  field_simp

/-- `tanh(n l₀/2) = (rⁿ - 1)/(rⁿ + 1)` for `r = 203/200`, `l₀ = log r`. -/
theorem tanh_pow (n : ℕ) :
    Real.tanh (n * Real.log (203 / 200) / 2) = ((203 / 200 : ℝ) ^ n - 1) / ((203 / 200 : ℝ) ^ n + 1) := by
  rw [tanh_half, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- `4 sinh²(l₀/2) = 9/40600`. -/
theorem four_sinh_sq_r : 4 * Real.sinh (Real.log (203 / 200) / 2) ^ 2 = 9 / 40600 := by
  rw [four_sinh_sq, Real.exp_log (by norm_num)]
  norm_num

/-! ## Lemma 6 (twist) -/

/-- `(203/200)^80 < 3.3`. -/
theorem pow_80_lt : (203 / 200 : ℝ) ^ 80 < 33 / 10 := by norm_num

/-- `1.4142 < √2`. -/
theorem sqrt_two_gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
  rw [show (14142 / 10000 : ℝ) = Real.sqrt ((14142 / 10000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- If `t ≥ 1` and `t + 1/t ≥ 1 + √2`, then `t² > 3.5`: with `t = β^(1/2)`, `α ≥ 1 + √2` gives `β > 3.5`. -/
theorem beta_gt (t : ℝ) (ht : 1 ≤ t) (h : 1 + Real.sqrt 2 ≤ t + 1 / t) : 7 / 2 < t ^ 2 := by
  by_contra hcon
  rw [not_lt] at hcon
  have h2 := sqrt_two_gt
  have ht0 : 0 < t := by linarith
  have h3 : 24142 / 10000 < t + 1 / t := by linarith
  have h4 : 24142 / 10000 * t < t ^ 2 + 1 := by
    have h5 := mul_lt_mul_of_pos_right h3 ht0
    have h6 : (t + 1 / t) * t = t ^ 2 + 1 := by
      field_simp
    linarith
  have h7 : t ≤ 18709 / 10000 := by
    by_contra h8
    rw [not_le] at h8
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h7)]

/-! ## Lemma 7 (structure) -/

/-- The values of `K T/(T - 2K)` used in the proof. -/
theorem structure_numbers :
    (8 * 65 : ℚ) / (65 - 2 * 8) < 1062 / 100 ∧ (5 * 65 : ℚ) / (65 - 2 * 5) < 6 ∧
      (8 * 81 : ℚ) / (81 - 2 * 8) < 10 := by
  norm_num

/-- `K T/(T - 2K)` decreases when `T` grows (`T > 2K`). -/
theorem structure_mono {K T T₀ : ℝ} (hK : 0 ≤ K) (h0 : 2 * K < T₀) (h : T₀ ≤ T) :
    K * T / (T - 2 * K) ≤ K * T₀ / (T₀ - 2 * K) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hK hK) (sub_nonneg.mpr h)]

/-! ## The first case: dense patterns -/

/-- `2.63 < (203/200)^65`. -/
theorem pow_65_gt : (263 / 100 : ℝ) < (203 / 200) ^ 65 := by norm_num

/-- `1.1433 < (203/200)^9`. -/
theorem pow_9_gt : (11433 / 10000 : ℝ) < (203 / 200) ^ 9 := by norm_num

/-- `(203/3)(1 - 1/2.63) > 41.9`. -/
theorem dense_G : (419 / 10 : ℚ) < 203 / 3 * (1 - 1 / (263 / 100)) := by norm_num

/-- `10.62/41.9 < 0.254`. -/
theorem dense_ratio : (1062 / 100 : ℚ) / (419 / 10) < 254 / 1000 := by norm_num

/-- `(1 - 0.254)² > 0.556`. -/
theorem dense_square : (556 / 1000 : ℚ) < (1 - 254 / 1000) ^ 2 := by norm_num

/-- `(r - 1)/(r + 1) = 3/403`. -/
theorem tanh_one : ((203 / 200 : ℚ) - 1) / (203 / 200 + 1) = 3 / 403 := by norm_num

/-- `(r² - 1)/(r² + 1) = 1209/81209`. -/
theorem tanh_two : ((203 / 200 : ℚ) ^ 2 - 1) / ((203 / 200) ^ 2 + 1) = 1209 / 81209 := by norm_num

/-- `x ↦ (x - 1)/(x + 1)` is increasing on the positive numbers. -/
theorem mobius_mono {a x : ℝ} (ha : 0 < a) (h : a ≤ x) : (a - 1) / (a + 1) ≤ (x - 1) / (x + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Sizes `1` and at least `65`: `0.556 · (3/403) · (1.63/3.63) > 9/40600`. -/
theorem dense_first : (9 / 40600 : ℚ) < 556 / 1000 * (3 / 403 * (163 / 363)) := by norm_num

/-- Sizes at least `2` and at least `9`: `0.556 · (1209/81209) · (0.1433/2.1433) > 9/40600`. -/
theorem dense_second : (9 / 40600 : ℚ) < 556 / 1000 * (1209 / 81209 * (1433 / 21433)) := by norm_num

/-! ## Lemma 10 (few points) -/

/-- For `-S ≤ x ≤ κ`: `x² ≤ (κ - S) x + S κ`. -/
theorem few_points_quad {x S κ : ℝ} (h1 : -S ≤ x) (h2 : x ≤ κ) : x ^ 2 ≤ (κ - S) * x + S * κ := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x + S) (by linarith : (0 : ℝ) ≤ κ - x)]

/-- The last step of the proof of the lemma: division by `S`. -/
theorem few_points_algebra {N S κ : ℝ} (hS : 0 < S)
    (h : N * (S * (S - 1)) ≤ S ^ 2 * (S - 1) ^ 2 + (S - κ) * (S * (S - 1)) + S * κ * (N - 1)) :
    N * (S - 1 - κ) ≤ S * (S - 1) ^ 2 + (S - 1) * (S - κ) - κ := by
  have h' : S * (N * (S - 1 - κ)) ≤ S * (S * (S - 1) ^ 2 + (S - 1) * (S - κ) - κ) := by
    nlinarith
  exact le_of_mul_le_mul_left h' hS

/-- `κ = 0`: `N ≤ S²`. -/
theorem few_points_zero {N S : ℝ} (hS : 1 < S)
    (h : N * (S - 1 - 0) ≤ S * (S - 1) ^ 2 + (S - 1) * (S - 0) - 0) : N ≤ S ^ 2 := by
  have h1 : 0 < S - 1 := by linarith
  have h2 : (S - 1) * N ≤ (S - 1) * S ^ 2 := by nlinarith
  exact le_of_mul_le_mul_left h2 h1

/-- `S = 3`, `κ = 1`: `N ≤ 15`. -/
theorem few_points_three {N : ℝ} (h : N * (3 - 1 - 1) ≤ 3 * (3 - 1) ^ 2 + (3 - 1) * (3 - 1) - 1) : N ≤ 15 := by
  linarith

/-! ## Case (I) -/

/-- If `M (X - n₀) ≤ X²/(pq) - n₀` with `pq ≥ 1`, `n₀ ≥ 1` and `X ≥ n₀ + 1`, then `M pq ≤ X + n₀²`. -/
theorem case_one {M X n pq : ℝ} (hpq : 1 ≤ pq) (hn : 1 ≤ n) (hX : n + 1 ≤ X)
    (h : M * (X - n) ≤ X ^ 2 / pq - n) : M * pq ≤ X + n ^ 2 := by
  have hpos : 0 < X - n := by linarith
  have hpq0 : 0 < pq := by linarith
  have e : (X ^ 2 / pq - n) * pq = X ^ 2 - n * pq := by
    field_simp
  have h1 : M * pq * (X - n) ≤ X ^ 2 - n * pq := by
    have h3 := mul_le_mul_of_nonneg_right h hpq0.le
    rw [e] at h3
    linarith
  have h2 : X ^ 2 - n * pq ≤ (X + n ^ 2) * (X - n) := by
    have a1 : 0 ≤ n * ((n - 1) * (X - (n + 1))) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have a2 : 0 ≤ n * (pq - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact le_of_mul_le_mul_right (h1.trans h2) hpos

/-! ## Case (II) -/

/-- `Σ_{k < n} k² = (n - 1) n (2n - 1)/6`. -/
theorem sum_sq (n : ℕ) : ∑ k ∈ range n, (k : ℚ) ^ 2 = ((n : ℚ) - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- `Σ_{k < n} k³ = ((n - 1) n/2)²`. -/
theorem sum_cube (n : ℕ) : ∑ k ∈ range n, (k : ℚ) ^ 3 = (((n : ℚ) - 1) * n / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- `Σ_{0 < |k| < M} (1 - |k|/M) k² = M (M² - 1)/6`, written as `2 Σ_{k < M} (M - k) k² = M² (M² - 1)/6`. -/
theorem fejer_sum (M : ℕ) :
    ∑ k ∈ range M, 2 * ((M : ℚ) - k) * (k : ℚ) ^ 2 = (M : ℚ) ^ 2 * ((M : ℚ) ^ 2 - 1) / 6 := by
  have h : ∀ k ∈ range M, 2 * ((M : ℚ) - k) * (k : ℚ) ^ 2 = 2 * (M : ℚ) * (k : ℚ) ^ 2 - 2 * (k : ℚ) ^ 3 := by
    intro k _
    ring
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sq, sum_cube]
  ring

/-- From `M X/2 < 8 π² M³/(3 e'²)` to `e' < 4 π M/√(3X)`. -/
theorem case_two_step {M X e' : ℝ} (hM : 0 < M) (hX : 0 < X) (he : 0 < e')
    (h : M * X / 2 < 8 * Real.pi ^ 2 * M ^ 3 / (3 * e' ^ 2)) : e' < 4 * Real.pi * M / Real.sqrt (3 * X) := by
  have h3X : 0 < 3 * X := by linarith
  have hs : 0 < Real.sqrt (3 * X) := Real.sqrt_pos.mpr h3X
  have hsq : Real.sqrt (3 * X) ^ 2 = 3 * X := Real.sq_sqrt h3X.le
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [lt_div_iff₀ hs]
  have h1 : e' ^ 2 * (3 * X) < (4 * Real.pi * M) ^ 2 := by
    have he2 : 0 < 3 * e' ^ 2 := by positivity
    have h' := (lt_div_iff₀ he2).mp h
    have hM2 : 0 < M ^ 2 := by positivity
    nlinarith [mul_pos hM hM2]
  by_contra hc
  rw [not_lt] at hc
  have h4 : 0 ≤ 4 * Real.pi * M := by positivity
  have h5 := mul_self_le_mul_self h4 hc
  nlinarith

/-- `4 π √27 < 65.3`. -/
theorem case_two_number : 4 * Real.pi * Real.sqrt 27 < 653 / 10 := by
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hs : Real.sqrt 27 < 519616 / 100000 := by
    rw [show (519616 / 100000 : ℝ) = Real.sqrt ((519616 / 100000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 27 := Real.sqrt_nonneg _
  nlinarith

/-! ## The elementary bound of the check without the tree (Section 6 of the preprint) -/

/-- For a real `y` and a complex `α`: `|y - α|² - |1 - y α|² = (y² - 1)(1 - |α|²)`. -/
theorem box_identity (y : ℝ) (α : ℂ) :
    Complex.normSq ((y : ℂ) - α) - Complex.normSq (1 - (y : ℂ) * α) =
      (y ^ 2 - 1) * (1 - Complex.normSq α) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
  ring

/-- If `y > 1` and `y² (θ - y) ≤ θ y - 1`, then `θ ≤ y + 1 + 1/y`. -/
theorem box_bound {θ y : ℝ} (hy : 1 < y) (h : y ^ 2 * (θ - y) ≤ θ * y - 1) : θ ≤ y + 1 + 1 / y := by
  have hy0 : 0 < y := by linarith
  have h1 : (y - 1) * (θ * y) ≤ (y - 1) * (y ^ 2 + y + 1) := by nlinarith
  have h2 : θ * y ≤ y ^ 2 + y + 1 := le_of_mul_le_mul_left h1 (by linarith)
  have h3 : (y + 1 + 1 / y) * y = y ^ 2 + y + 1 := by
    field_simp
  have h4 : θ * y ≤ (y + 1 + 1 / y) * y := by
    rw [h3]
    exact h2
  exact le_of_mul_le_mul_right h4 hy0

/-- The bound for `β = 13/10`: `13/10 + 1 + 10/13 = 399/130`, and the limit value `3` is smaller. -/
theorem box_number : (13 / 10 : ℚ) + 1 + 1 / (13 / 10) = 399 / 130 ∧ (3 : ℚ) < 399 / 130 := by
  norm_num

/-! ## The statement of the main theorem -/

/-- Lehmer's polynomial `z^10 + z^9 - z^7 - z^6 - z^5 - z^4 - z^3 + z + 1`. -/
noncomputable def lehmerPoly : ℤ[X] := X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- `P` is the minimal polynomial of the Pisot number `θ`: monic, irreducible, `θ > 1` is a root and all the
other complex roots have modulus less than `1`. -/
def IsPisotPolynomial (P : ℤ[X]) (θ : ℝ) : Prop :=
  P.Monic ∧ Irreducible P ∧ 1 < θ ∧ aeval θ P = 0 ∧ ∀ z : ℂ, aeval z P = 0 → z ≠ (θ : ℂ) → ‖z‖ < 1

/-- The statement of Theorem 1 of the preprint: for a Pisot polynomial `P`, an exponent `m ≥ 2` and a sign `δ`,
every real root `σ > 1` of `z^m P + δ P^*` is at least every real root of Lehmer's polynomial (that is, at least
Lehmer's number).  Here `P^* = P.reverse`.  This is a definition: the statement is **not** proved in Lean. -/
def MainStatement : Prop :=
  ∀ (P : ℤ[X]) (θ : ℝ), IsPisotPolynomial P θ → ∀ m : ℕ, 2 ≤ m → ∀ δ : ℤ, (δ = 1 ∨ δ = -1) →
    ∀ σ : ℝ, 1 < σ → aeval σ (X ^ m * P + C δ * P.reverse) = 0 →
      ∀ lam : ℝ, aeval lam lehmerPoly = 0 → lam ≤ σ

end SalemLean.ExponentTwo
