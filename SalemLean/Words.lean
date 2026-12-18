import Mathlib

/-!
# The equation of a word, and the constants of the reduction to two kinds of configurations

Companion to the preprint: T. A. Salem, *Salem's construction with exponent two: the equation of a word and
families of mirrors* (19 December 2026), doi:10.5281/zenodo.25390906,
https://github.com/elezior/salem-words.

In that preprint an isometry is written `g = s_ρ₁ ⋯ s_ρₖ σ`, where the `s_ρ` are reflections in vectors of
norm `2` and `σ` is an isometry, and Theorem 1 says that a number `λ` larger in modulus than the spectral
radius of `σ` is an eigenvalue of `g` if and only if `det T(1/λ) = 0`, where
`T_ij(x) = δ_ij + Σ_{n ≥ ε_ij} ⟨ρ_i, σ^n ρ_j⟩ x^n`.  With `R = (λ - σ)⁻¹` one has
`Σ_{n ≥ 1} x^n σ^n = σ R`, so `T_ji(1/λ) = δ_ji + ⟨ρ_j, σ R ρ_i⟩ + [j < i] ⟨ρ_j, ρ_i⟩`.

## What this file contains

Proved here and checked by the Lean kernel:

* `word_equation_one`: the case of one letter.  If `s_ρ σ ξ = λ ξ` and `R` inverts `λ - σ` on the left, then
  `(1 + ⟨ρ, σ R ρ⟩) · ⟨σ ξ, ρ⟩ = 0`.
* `word_equation`: the algebraic step of the proof of Theorem 1 for `k` letters, over any field: if
  `t_j = ⟨σ ξ - Σ_{i > j} t_i ρ_i, ρ_j⟩` for all `j` (this is what the successive reflections give) and
  `σ ξ - Σ_i t_i ρ_i = λ ξ`, then `Σ_i T_ji t_i = 0` for every `j`, with `T` in the resolvent form above.
* `two_orbit_equation`: for two letters with periodic sequences the determinant `T₁₁ T₂₂ - T₁₂ T₂₁` vanishes
  if and only if `Ψ₁ Ψ₂ (1 - x^e)² = V W (1 - x^d₁)(1 - x^d₂)` (equation (4) of the preprint).
* The numerical inequalities used in the proof of Theorem 6 of the preprint:
  - `pow_sixtyfour_lt` and `golden_sq_gt`: `(203/200)^64 < 2.594 < (3 + √5)/2`;
  - `pow_129_lt` and `trace_bound_gt`: `(203/200)^129 < 6.85 < (7 + 3√5)/2`;
  - `golden_sq`, `golden_add_inv`: for `s = (1 + √5)/2`, `s² = (3 + √5)/2` and `s + 1/s = √5`;
  - `alpha_two_orbits`: for integers `0 ≤ D₁, D₂ ≤ 2` and `X > (2 - D₁)(2 - D₂)` one has
    `√5 ≤ (D₁ + D₂)/2 + √((D₁ - D₂)²/4 + X)` (Lemma 11 of the preprint).

The theorems of the preprint themselves are **not** formalised here.
-/

namespace SalemLean.Words

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- One letter: if `σ ξ - ⟨σ ξ, ρ⟩ ρ = λ ξ` (that is, `s_ρ σ ξ = λ ξ`) and `R (λ v - σ v) = v` for all `v`,
then `(1 + ⟨ρ, σ R ρ⟩) ⟨σ ξ, ρ⟩ = 0`. -/
theorem word_equation_one (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ a b, B a b = B b a)
    (σ R : V →ₗ[K] V) (lam : K) (ρ ξ : V) (t : K)
    (hR : ∀ v, R (lam • v - σ v) = v)
    (ht : t = B (σ ξ) ρ)
    (hξ : σ ξ - t • ρ = lam • ξ) :
    (1 + B ρ (σ (R ρ))) * t = 0 := by
  have h1 : lam • ξ - σ ξ = -(t • ρ) := by rw [← hξ]; abel
  have h2 : ξ = -(t • R ρ) := by
    have h := hR ξ
    rw [h1] at h
    rw [← h]; simp
  have h3 : σ ξ = -(t • σ (R ρ)) := by rw [h2]; simp
  have h4 : t = -(t * B (σ (R ρ)) ρ) := by
    conv_lhs => rw [ht, h3]
    simp
  rw [hB ρ (σ (R ρ))]
  linear_combination h4

/-- The algebraic step of Theorem 1 for `k` letters.  The numbers `t j` are the coefficients of the successive
reflections: `t j = ⟨η_j, ρ_j⟩` with `η_j = σ ξ - Σ_{i > j} t_i ρ_i`. -/
theorem word_equation {k : ℕ} (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ a b, B a b = B b a)
    (σ R : V →ₗ[K] V) (lam : K) (ρ : Fin k → V) (ξ : V) (t : Fin k → K)
    (hR : ∀ v, R (lam • v - σ v) = v)
    (ht : ∀ j, t j = B (σ ξ - ∑ i ∈ univ.filter (fun i => j < i), t i • ρ i) (ρ j))
    (hξ : σ ξ - ∑ i, t i • ρ i = lam • ξ) (j : Fin k) :
    t j + ∑ i, t i * B (ρ j) (σ (R (ρ i)))
      + ∑ i ∈ univ.filter (fun i => j < i), t i * B (ρ j) (ρ i) = 0 := by
  have h1 : lam • ξ - σ ξ = -∑ i, t i • ρ i := by rw [← hξ]; abel
  have h2 : ξ = -∑ i, t i • R (ρ i) := by
    have h := hR ξ
    rw [h1] at h
    rw [← h]; simp [map_sum]
  have h3 : σ ξ = -∑ i, t i • σ (R (ρ i)) := by rw [h2]; simp [map_sum]
  have h4 := ht j
  rw [h3] at h4
  simp only [map_sub, map_neg, map_sum, map_smul, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h4
  have e1 : ∑ i, t i * B (ρ j) (σ (R (ρ i))) = ∑ i, t i * B (σ (R (ρ i))) (ρ j) :=
    Finset.sum_congr rfl (fun i _ => by rw [hB])
  have e2 : ∑ i ∈ univ.filter (fun i => j < i), t i * B (ρ j) (ρ i)
      = ∑ i ∈ univ.filter (fun i => j < i), t i * B (ρ i) (ρ j) :=
    Finset.sum_congr rfl (fun i _ => by rw [hB])
  rw [e1, e2]
  linear_combination h4

/-- Two letters with periodic sequences: the determinant of `T` vanishes if and only if equation (4) holds.
Here `P₁ = Ψ₁(x)`, `P₂ = Ψ₂(x)`, `v = V(x)`, `w = x^e V(1/x)`, `a = 1 - x^d₁`, `b = 1 - x^d₂`, `c = 1 - x^e`. -/
theorem two_orbit_equation (P₁ P₂ v w a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (P₁ / a) * (P₂ / b) - (-(v / c)) * (-(w / c)) = 0 ↔ P₁ * P₂ * c ^ 2 = v * w * (a * b) := by
  have key : (P₁ / a) * (P₂ / b) - (-(v / c)) * (-(w / c)) = (P₁ * P₂ * c ^ 2 - v * w * (a * b)) / (a * b * c ^ 2) := by
    field_simp
  rw [key, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linear_combination h
    · exact absurd h (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hc))
  · intro h
    left
    linear_combination h

/-- `2.236 < √5 < 2.2361`. -/
theorem sqrt_five_bounds : (2236 / 1000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 22361 / 10000 := by
  constructor
  · rw [show (2236 / 1000 : ℝ) = Real.sqrt ((2236 / 1000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (22361 / 10000 : ℝ) = Real.sqrt ((22361 / 10000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `(203/200)^64 < 2.594`. -/
theorem pow_sixtyfour_lt : (203 / 200 : ℝ) ^ 64 < 2594 / 1000 := by norm_num

/-- `2.594 < (3 + √5)/2`. -/
theorem golden_sq_gt : (2594 / 1000 : ℝ) < (3 + Real.sqrt 5) / 2 := by
  have h := sqrt_five_bounds.1
  linarith

/-- `(203/200)^129 < 6.85`. -/
theorem pow_129_lt : (203 / 200 : ℝ) ^ 129 < 685 / 100 := by norm_num

/-- `6.85 < (7 + 3√5)/2`. -/
theorem trace_bound_gt : (685 / 100 : ℝ) < (7 + 3 * Real.sqrt 5) / 2 := by
  have h := sqrt_five_bounds.1
  linarith

/-- The square of the golden ratio. -/
theorem golden_sq : ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h / 4

/-- For `s` the golden ratio, `s + 1/s = √5`: so `α = √5` gives `β = s²`. -/
theorem golden_add_inv : (1 + Real.sqrt 5) / 2 + 1 / ((1 + Real.sqrt 5) / 2) = Real.sqrt 5 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 1 + Real.sqrt 5 := by positivity
  field_simp
  linear_combination (-1) * h

/-- Lemma 11 of the preprint: the least value of `α` for two orbits is `√5`. -/
theorem alpha_two_orbits (D₁ D₂ X : ℕ) (h₁ : D₁ ≤ 2) (h₂ : D₂ ≤ 2) (hX : (2 - D₁) * (2 - D₂) < X) :
    Real.sqrt 5 ≤ ((D₁ : ℝ) + D₂) / 2 + Real.sqrt (((D₁ : ℝ) - D₂) ^ 2 / 4 + X) := by
  have h5 := sqrt_five_bounds.2
  have key : ∀ (a b c : ℝ), 0 ≤ c → c ^ 2 ≤ b + X → 22361 / 10000 ≤ a + c →
      Real.sqrt 5 ≤ a + Real.sqrt (b + X) := by
    intro a b c hc hsq hac
    have : c ≤ Real.sqrt (b + X) := Real.le_sqrt_of_sq_le hsq
    linarith
  interval_cases D₁ <;> interval_cases D₂ <;> simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at *
  · -- (0, 0): X ≥ 5
    have hX' : (5 : ℝ) ≤ X := by exact_mod_cast (by omega : 5 ≤ X)
    have h0 : ((0 : ℝ) - 0) ^ 2 / 4 = 0 := by norm_num
    have hs : Real.sqrt 5 ≤ Real.sqrt (((0 : ℝ) - 0) ^ 2 / 4 + X) := Real.sqrt_le_sqrt (by rw [h0]; linarith)
    linarith
  · -- (0, 1): X ≥ 3
    have hX' : (3 : ℝ) ≤ X := by exact_mod_cast (by omega : 3 ≤ X)
    exact key _ _ (17361 / 10000) (by norm_num) (by norm_num; linarith) (by norm_num)
  · -- (0, 2): X ≥ 1
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    exact key _ _ (12361 / 10000) (by norm_num) (by norm_num; linarith) (by norm_num)
  · -- (1, 0): X ≥ 3
    have hX' : (3 : ℝ) ≤ X := by exact_mod_cast (by omega : 3 ≤ X)
    exact key _ _ (17361 / 10000) (by norm_num) (by norm_num; linarith) (by norm_num)
  · -- (1, 1): X ≥ 2
    have hX' : (2 : ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
    exact key _ _ (12361 / 10000) (by norm_num) (by norm_num; linarith) (by norm_num)
  · -- (1, 2): X ≥ 1
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    exact key _ _ (7361 / 10000) (by norm_num) (by norm_num; linarith) (by norm_num)
  · -- (2, 0): X ≥ 1
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    exact key _ _ (12361 / 10000) (by norm_num) (by norm_num; linarith) (by norm_num)
  · -- (2, 1): X ≥ 1
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    exact key _ _ (7361 / 10000) (by norm_num) (by norm_num; linarith) (by norm_num)
  · -- (2, 2): X ≥ 1
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    exact key _ _ (2361 / 10000) (by norm_num) (by norm_num; linarith) (by norm_num)

end SalemLean.Words
