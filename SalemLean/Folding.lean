import Mathlib

/-!
# Folding along the axis, and the constants of the twist theorem

Companion to the preprint: T. A. Salem, *Salem's construction with exponent two: reflections and the twist of
a pair* (18 December 2026), doi:10.5281/zenodo.25377801, https://github.com/elezior/salem-twist.

In that preprint the isometry `U` of the lattice of a pair is written `s_ρ₁ ⋯ s_ρₖ σ` along its axis, where the
`s_ρ` are reflections in walls of a chamber and `σ` preserves the chamber, and it is proved that deleting
reflections never increases the spectral radius (Theorem 1), because a path from a point to its image can be
reflected in the mirrors it crosses without changing its length.

## What this file contains

Proved here and checked by the Lean kernel:

* `fold_one`: the metric form of the folding lemma for one mirror.  If an isometry `s` fixes a point `m`, then
  `s ∘ g` moves `m` exactly as far as `g` does.  (For `m` on the axis of `g` and `s` the reflection in a mirror
  through `m`, this gives: the translation length of `s ∘ g` is at most that of `g`.)
* `fold_path_one`, `fold_path_two`: the path form for a path `y → p₁ → z` and `y → p₁ → p₂ → z`: reflecting the
  end of the path in mirrors through `p₁`, `p₂` gives a path of the same length.
* The numerical inequalities used in Corollary 3 of the preprint:
  - `pow_two_lt`, `pow_ten_lt`: `(203/200)^2` and `(203/200)^10` are below `1.1762`, itself below Lehmer's
    number `1.17628…`;
  - `pow_eighteen_lt` and `plastic_gt`: `(203/200)^18 < 1.3247 <` the real root of `x³ = x + 1` (the smallest
    Pisot number);
  - `pow_thirtytwo_lt` and `golden_gt`: `(203/200)^32 < 1.6104 < (1 + √5)/2`;
  - `trace_seven`: if `x ≥ 1` and `x + 1/x ≥ 7` (written `7 x ≤ x² + 1`) then `x > 6.85`: the case of two roots
    with product at most `-3`.

The theorems of the preprint themselves are **not** formalised here.
-/

namespace SalemLean.Folding

/-- Folding at one mirror: an isometry `s` fixing `m` does not change the distance from `m` to `g m`. -/
theorem fold_one {X : Type*} [PseudoMetricSpace X] (s g : X → X) (hs : Isometry s) (m : X) (hm : s m = m) :
    dist m (s (g m)) = dist m (g m) := by
  calc dist m (s (g m)) = dist (s m) (s (g m)) := by rw [hm]
    _ = dist m (g m) := hs.dist_eq m (g m)

/-- Path form, one mirror: a path `y → p → z` folded at `p` by an isometry fixing `p`. -/
theorem fold_path_one {X : Type*} [PseudoMetricSpace X] (s : X → X) (hs : Isometry s) (y p z : X)
    (hp : s p = p) : dist y (s z) ≤ dist y p + dist p z := by
  calc dist y (s z) ≤ dist y p + dist p (s z) := dist_triangle y p (s z)
    _ = dist y p + dist (s p) (s z) := by rw [hp]
    _ = dist y p + dist p z := by rw [hs.dist_eq p z]

/-- Path form, two mirrors: a path `y → p₁ → p₂ → z` folded at `p₁` and at `p₂`.  The isometry applied to the
end point is `s₁ ∘ s₂` (the reflection met first is applied last), as in formula (2) of the preprint. -/
theorem fold_path_two {X : Type*} [PseudoMetricSpace X] (s₁ s₂ : X → X) (h₁ : Isometry s₁) (h₂ : Isometry s₂)
    (y p₁ p₂ z : X) (hp₁ : s₁ p₁ = p₁) (hp₂ : s₂ p₂ = p₂) :
    dist y (s₁ (s₂ z)) ≤ dist y p₁ + dist p₁ p₂ + dist p₂ z := by
  have h : dist p₁ (s₂ z) ≤ dist p₁ p₂ + dist p₂ z := fold_path_one s₂ h₂ p₁ p₂ z hp₂
  calc dist y (s₁ (s₂ z)) ≤ dist y p₁ + dist p₁ (s₂ z) := fold_path_one s₁ h₁ y p₁ (s₂ z) hp₁
    _ ≤ dist y p₁ + (dist p₁ p₂ + dist p₂ z) := by linarith
    _ = dist y p₁ + dist p₁ p₂ + dist p₂ z := by ring

/-- `(203/200)^2 < 1.1762`. -/
theorem pow_two_lt : ((203 : ℝ) / 200) ^ 2 < 11762 / 10000 := by norm_num

/-- `(203/200)^10 < 1.1762`. -/
theorem pow_ten_lt : ((203 : ℝ) / 200) ^ 10 < 11762 / 10000 := by norm_num

/-- `(203/200)^18 < 1.3247`. -/
theorem pow_eighteen_lt : ((203 : ℝ) / 200) ^ 18 < 13247 / 10000 := by norm_num

/-- `(203/200)^32 < 1.6104`. -/
theorem pow_thirtytwo_lt : ((203 : ℝ) / 200) ^ 32 < 16104 / 10000 := by norm_num

/-- Every real root of `x³ = x + 1` is larger than `1.3247`. -/
theorem plastic_gt (x : ℝ) (hx : x ^ 3 = x + 1) : (13247 : ℝ) / 10000 < x := by
  by_contra h0
  have h : x ≤ 13247 / 10000 := not_lt.mp h0
  have h1 : (0 : ℝ) ≤ 13247 / 10000 - x := by linarith
  have h2 : (0 : ℝ) ≤ x ^ 2 + 13247 / 10000 * x + (13247 / 10000) ^ 2 - 1 := by
    nlinarith [sq_nonneg (x + 13247 / 20000)]
  nlinarith [mul_nonneg h1 h2]

/-- `1.6104 < (1 + √5)/2`. -/
theorem golden_gt : (16104 : ℝ) / 10000 < (1 + Real.sqrt 5) / 2 := by
  have h : (22208 : ℝ) / 10000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- If `x ≥ 1` and `x + 1/x ≥ 7`, then `x > 6.85`. -/
theorem trace_seven (x : ℝ) (h1 : 1 ≤ x) (h7 : 7 * x ≤ x ^ 2 + 1) : (685 : ℝ) / 100 < x := by
  by_contra h0
  have h : x ≤ 685 / 100 := not_lt.mp h0
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]

end SalemLean.Folding
