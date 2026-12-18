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

For version 2 of the preprint (reduction to the pairs of mass at least 1/2), the second part of this file
contains the arithmetic of the local lemma for mass less than 1/2 and the constants of the proof of Theorem 4:
everse_cauchy_schwarz, q_formula, local_expand, local_step, discriminant_le, locDisc_zero,
locDisc_two, escape_small_a, escape_large_a, escape_small_b, escape_large_b, udget_first,
udget_second.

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
/-! ## Version 2 of the preprint: the local lemma for mass less than `1/2`

In Section 4 of version 2 the pair `(P, 2)` has mass `c < 1/2`, `w(n) = -ψ(n) ≥ 0`, and a window `X` of `N`
places, a place `x` outside it, the moments `k₁, k₂` of the weights between `x` and `X`, and a bound `δ` for the
weights inside `X` are given.  The local lemma says `A₂ t² - A₁ t + A₀ ≥ 0` for all `t ≥ 0`.  Here are its
arithmetic steps and the constants of the proof of Theorem 4.  The lattice and the theorem itself are not
formalised.
-/

/-- Reverse Cauchy–Schwarz inequality in coordinates: `b` has norm `B < 0`, `ξ = t b + ξ'` with `ξ'`
orthogonal to `b` of norm `a ≥ 0`; then `⟨ξ,ξ⟩ ⟨b,b⟩ ≤ ⟨ξ,b⟩²`. -/
theorem reverse_cauchy_schwarz (B a t : ℝ) (hB : B < 0) (ha : 0 ≤ a) :
    (t ^ 2 * B + a) * B ≤ (t * B) ^ 2 := by
  have h : a * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hB.le
  have e : (t ^ 2 * B + a) * B = (t * B) ^ 2 + a * B := by ring
  rw [e]
  linarith

/-- The function `q(t)` of the proof of the local lemma, with `β = (k₁ + t)/N`. -/
theorem q_formula (N d k1 k2 t : ℝ) (hN : N ≠ 0) :
    t ^ 2 + (k2 - 2 * ((k1 + t) / N) * k1 + ((k1 + t) / N) ^ 2 * N) + ((k1 + t) / N) * d * k1
        - t * (k2 - ((k1 + t) / N) * k1)
      = t ^ 2 - k2 * t + k2 + (k1 + t) * ((k1 + 1) * t - (1 - d) * k1) / N := by
  field_simp
  ring

/-- `2N(N-2) q(t) + ((k₁+2) t + δ k₁)² = A₂ t² - A₁ t + A₀`. -/
theorem local_expand (N d k1 k2 t : ℝ) (hN : N ≠ 0) :
    2 * N * (N - 2) * (t ^ 2 - k2 * t + k2 + (k1 + t) * ((k1 + 1) * t - (1 - d) * k1) / N)
        + ((k1 + 2) * t + d * k1) ^ 2
      = (2 * N * (N - 2) + 2 * (N - 2) * (k1 + 1) + (k1 + 2) ^ 2) * t ^ 2
        - (2 * N * (N - 2) * k2 - 2 * (N - 2) * k1 * (k1 + d) - 2 * d * k1 * (k1 + 2)) * t
        + (2 * N * (N - 2) * k2 - 2 * (N - 2) * (1 - d) * k1 ^ 2 + d ^ 2 * k1 ^ 2) := by
  field_simp
  ring

/-- From the Lorentzian inequality `Q ≥ -L²/(N(N-2))`, the bound `Q ≤ 2q` and `|L| ≤ M` to
`2N(N-2) q + M² ≥ 0`. -/
theorem local_step (N Q q L M : ℝ) (hN : 2 < N) (h1 : Q ≤ 2 * q) (h2 : -(L ^ 2) ≤ N * (N - 2) * Q)
    (h3 : |L| ≤ M) : 0 ≤ 2 * N * (N - 2) * q + M ^ 2 := by
  have hpos : 0 < N * (N - 2) := mul_pos (by linarith) (by linarith)
  obtain ⟨h5, h6⟩ := abs_le.mp h3
  have hL : L ^ 2 ≤ M ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h6) (by linarith : (0 : ℝ) ≤ M + L)]
  have h7 : N * (N - 2) * Q ≤ N * (N - 2) * (2 * q) := mul_le_mul_of_nonneg_left h1 hpos.le
  nlinarith

/-- If `A₂ t² - A₁ t + A₀ ≥ 0` for all `t ≥ 0`, with `A₁ > 0` and `A₂ > 0`, then `A₁² ≤ 4 A₂ A₀`. -/
theorem discriminant_le (A2 A1 A0 : ℝ) (h1 : 0 < A1) (h2 : 0 < A2)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ A2 * t ^ 2 - A1 * t + A0) : A1 ^ 2 ≤ 4 * A2 * A0 := by
  have h0 := h (A1 / (2 * A2)) (by positivity)
  have hc : A2 ≠ 0 := ne_of_gt h2
  have key : 4 * A2 * (A2 * (A1 / (2 * A2)) ^ 2 - A1 * (A1 / (2 * A2)) + A0) = 4 * A2 * A0 - A1 ^ 2 := by
    field_simp
    ring
  have h3 : 0 ≤ 4 * A2 * (A2 * (A1 / (2 * A2)) ^ 2 - A1 * (A1 / (2 * A2)) + A0) :=
    mul_nonneg (by positivity) h0
  rw [key] at h3
  linarith

/-- The coefficients `A₂`, `A₁`, `A₀` of the local lemma and the discriminant `A₁² - 4 A₂ A₀`. -/
def locA2 (N k1 : ℤ) : ℤ := 2 * N * (N - 2) + 2 * (N - 2) * (k1 + 1) + (k1 + 2) ^ 2

def locA1 (N d k1 k2 : ℤ) : ℤ :=
  2 * N * (N - 2) * k2 - 2 * (N - 2) * k1 * (k1 + d) - 2 * d * k1 * (k1 + 2)

def locA0 (N d k1 k2 : ℤ) : ℤ :=
  2 * N * (N - 2) * k2 - 2 * (N - 2) * (1 - d) * k1 ^ 2 + d ^ 2 * k1 ^ 2

def locDisc (N d k1 k2 : ℤ) : ℤ := locA1 N d k1 k2 ^ 2 - 4 * locA2 N k1 * locA0 N d k1 k2

/-- The discriminant for `δ = 0`. -/
theorem locDisc_zero (N k1 k2 : ℤ) :
    locDisc N 0 k1 k2
      = 4 * N * (N - 2) * (N * k2 - k1 ^ 2) * ((N - 2) * (k2 - 4) - (k1 + 2) ^ 2) := by
  unfold locDisc locA1 locA2 locA0
  ring

/-- The coefficient `A₁` for `δ = 0`. -/
theorem locA1_zero (N k1 k2 : ℤ) : locA1 N 0 k1 k2 = 2 * (N - 2) * (N * k2 - k1 ^ 2) := by
  unfold locA1
  ring

/-- The coefficient `A₁` for `δ = 2`. -/
theorem locA1_two (N k1 k2 : ℤ) : locA1 N 2 k1 k2 = 2 * N * ((N - 2) * k2 - k1 * (k1 + 2)) := by
  unfold locA1
  ring

/-- The discriminant for `δ = 2`. -/
theorem locDisc_two (N k1 k2 : ℤ) :
    locDisc N 2 k1 k2
      = 4 * N * (N * ((N - 2) * k2 - k1 * (k1 + 2)) ^ 2 - 2 * (locA2 N k1 * ((N - 2) * k2 + k1 ^ 2))) := by
  unfold locDisc locA1 locA2 locA0
  ring

set_option maxRecDepth 100000 in
/-- Case (a), `N = 35`, `δ = 0`, `K = 5`: `A₁ > 0` and `A₁² > 4 A₂ A₀` on the box `6 ≤ k₂ ≤ 21`,
`1 ≤ k₁ ≤ 9`, `k₁ ≤ k₂`, which contains all escape states with `m ≤ 4`. -/
theorem escape_small_a :
    ∀ k2 ∈ Finset.range 22, ∀ k1 ∈ Finset.range 10, 6 ≤ k2 → 1 ≤ k1 → k1 ≤ k2 →
      0 < locA1 35 0 (k1 : ℤ) (k2 : ℤ) ∧ 0 < locDisc 35 0 (k1 : ℤ) (k2 : ℤ) := by
  decide

/-- Case (a), escape states with `m ≥ 5`. -/
theorem escape_large_a (s1 s2 m : ℤ) (hs1 : 0 ≤ s1) (h1 : s1 ≤ s2) (h2 : s2 ≤ 5) (hm : 5 ≤ m) :
    0 < locA1 35 0 (s1 + m) (s2 + m ^ 2) ∧ 0 < locDisc 35 0 (s1 + m) (s2 + m ^ 2) := by
  have hs2 : 0 ≤ s2 := le_trans hs1 h1
  have hmm : 0 ≤ (m - 5) * (m - 5) := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm)
  have hA : (s1 + m) ^ 2 ≤ (5 + m) ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr (le_trans h1 h2)) (by linarith : (0 : ℤ) ≤ 5 + s1 + 2 * m)
    nlinarith
  have hB : (s1 + m + 2) ^ 2 ≤ (7 + m) ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr (le_trans h1 h2)) (by linarith : (0 : ℤ) ≤ 9 + s1 + 2 * m)
    nlinarith
  have hY : 0 < 35 * (s2 + m ^ 2) - (s1 + m) ^ 2 := by nlinarith
  have hZ : 0 < (35 - 2) * (s2 + m ^ 2 - 4) - (s1 + m + 2) ^ 2 := by nlinarith
  constructor
  · rw [locA1_zero]
    exact mul_pos (by norm_num) hY
  · rw [locDisc_zero]
    exact mul_pos (mul_pos (by norm_num) hY) hZ

set_option maxRecDepth 100000 in
/-- Case (b), `N = 60`, `δ = 2`, `K = 7`: `A₁ > 0` and `A₁² > 4 A₂ A₀` on the box `8 ≤ k₂ ≤ 23`,
`1 ≤ k₁ ≤ 11`, `k₁ ≤ k₂`, which contains all escape states with `m ≤ 4`. -/
theorem escape_small_b :
    ∀ k2 ∈ Finset.range 24, ∀ k1 ∈ Finset.range 12, 8 ≤ k2 → 1 ≤ k1 → k1 ≤ k2 →
      0 < locA1 60 2 (k1 : ℤ) (k2 : ℤ) ∧ 0 < locDisc 60 2 (k1 : ℤ) (k2 : ℤ) := by
  decide

/-- Case (b), escape states with `m ≥ 5`: with `a = k₁`, `b = k₂`, `m ≤ a ≤ m + 7`, `m² ≤ b ≤ m² + 7`. -/
theorem escape_large_b_aux (a b m : ℤ) (hm : 5 ≤ m) (ha0 : m ≤ a) (ha1 : a ≤ m + 7) (hb0 : m ^ 2 ≤ b)
    (hb1 : b ≤ m ^ 2 + 7) : 0 < locA1 60 2 a b ∧ 0 < locDisc 60 2 a b := by
  have hu : (0 : ℤ) ≤ m - 5 := sub_nonneg.mpr hm
  have ha : (0 : ℤ) ≤ a := by linarith
  obtain ⟨I0, hI0⟩ : ∃ I0 : ℤ, I0 = 58 * m ^ 2 - (m + 7) * (m + 9) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℤ, I = 58 * b - a * (a + 2) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = 58 * b + a ^ 2 := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℤ, F1 = 58 * (m ^ 2 + 7) + (m + 7) ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = 6960 + 116 * (a + 1) + (a + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℤ, F2 = 6960 + 116 * (m + 8) + (m + 9) ^ 2 := ⟨_, rfl⟩
  have hI0pos : 0 < I0 := by
    rw [hI0]
    nlinarith [mul_nonneg hu hu]
  have hII : I0 ≤ I := by
    rw [hI0, hI]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (by linarith : (0 : ℤ) ≤ m + 9 + a)]
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    nlinarith [sq_nonneg a, sq_nonneg m]
  have hJF : J ≤ F1 := by
    rw [hJ, hF1]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (by linarith : (0 : ℤ) ≤ m + 7 + a)]
  have hA0 : 0 ≤ A := by
    rw [hA]
    nlinarith [sq_nonneg (a + 2)]
  have hAF : A ≤ F2 := by
    rw [hA, hF2]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (by linarith : (0 : ℤ) ≤ m + 11 + a)]
  have hF1pos : 0 ≤ F1 := le_trans hJ0 hJF
  have hsq : I0 ^ 2 ≤ I ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hII) (by linarith : (0 : ℤ) ≤ I + I0)]
  have hprod : A * J ≤ F2 * F1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAF) hJ0, mul_nonneg (sub_nonneg.mpr hJF) (le_trans hA0 hAF)]
  have hD : 0 < 60 * I0 ^ 2 - 2 * (F2 * F1) := by
    have e : 60 * I0 ^ 2 - 2 * (F2 * F1) = 63955440 + 74185248 * (m - 5) + 25983536 * (m - 5) ^ 2
        + 3771160 * (m - 5) ^ 3 + 194822 * (m - 5) ^ 4 := by
      rw [hI0, hF1, hF2]
      ring
    rw [e]
    have p2 := pow_nonneg hu 2
    have p3 := pow_nonneg hu 3
    have p4 := pow_nonneg hu 4
    linarith
  have hmain : 0 < 60 * I ^ 2 - 2 * (A * J) := by linarith
  have e1 : locA1 60 2 a b = 120 * I := by
    rw [hI]
    unfold locA1
    ring
  have e2 : locDisc 60 2 a b = 240 * (60 * I ^ 2 - 2 * (A * J)) := by
    rw [hI, hA, hJ]
    unfold locDisc locA1 locA2 locA0
    ring
  constructor
  · rw [e1]
    have : 0 < I := lt_of_lt_of_le hI0pos hII
    linarith
  · rw [e2]
    linarith

/-- Case (b), escape states with `m ≥ 5`. -/
theorem escape_large_b (s1 s2 m : ℤ) (hs1 : 0 ≤ s1) (h1 : s1 ≤ s2) (h2 : s2 ≤ 7) (hm : 5 ≤ m) :
    0 < locA1 60 2 (s1 + m) (s2 + m ^ 2) ∧ 0 < locDisc 60 2 (s1 + m) (s2 + m ^ 2) :=
  escape_large_b_aux (s1 + m) (s2 + m ^ 2) m hm (by linarith) (by linarith) (by linarith)
    (by linarith)

/-- `τ₀³⁵ < 2` for `τ₀ = 203/200`: a non-zero weight at a place `≤ 35` is equal to `1`. -/
theorem budget_first : ((203 : ℚ) / 200) ^ 35 < 2 := by norm_num

/-- `τ₀⁶⁰ (1 - τ₀⁻³⁵) < 1`: the second place of the support is at least `61`. -/
theorem budget_second : ((203 : ℚ) / 200) ^ 60 * (1 - (200 / 203) ^ 35) < 1 := by norm_num

end SalemLean.TwoExponents