import Mathlib
import SalemLean.ConstructionBound
import SalemLean.ExponentThree

/-!
# Salem's construction with exponent at least nine

This file proves the statement `ExponentThreeStatement` of `ExponentThree.lean` for all exponents `m ≥ 9`,
**assuming Siegel's theorem**: every Pisot number is at least `θ₀ = 1.3247...`, the real root of `X ^ 3 - X - 1`
(C. L. Siegel, *Algebraic integers whose conjugates lie in the unit circle*, Duke Math. J. 11 (1944)).  Siegel's
theorem is not in Mathlib; it appears here as the hypothesis `SiegelStatement` of the main theorem
`exponent_ge_nine_of_siegel`.

The argument is the one D. W. Boyd used for large exponents.  Let `1 < x < θ` be a root of `X ^ m * P ± P*`.  By
Boyd's inequality (`salem_construction_bound'`), `θ (x ^ m - x) ≤ x ^ (m + 1) - 1`.  If `x` were smaller than
Lehmer's number, then `x < 6/5`, and for `m ≥ 9` and `θ > 1.3247` this inequality fails.  The exponent `9` is the
least for which Siegel's theorem alone suffices: for `m = 8` the bound is attained by `X ^ 3 - X - 1`.

Everything else of `ExponentThreeStatement`, that is the exponents `3 ≤ m ≤ 8`, is not formalized.  The preprint
doi:10.5281/zenodo.25092717 treats all `m ≥ 3`; its new part is the exponent `3`.

Author of this file: Timothy Alec Salem, with the assistance of Claude (Anthropic).
-/

namespace SalemLean

open Polynomial

/-- **Siegel's theorem, as a proposition** (not proved here): a Pisot number `θ` is at least the real root of
`X ^ 3 - X - 1`, which for `θ > 1` is the inequality `θ ^ 3 - θ - 1 ≥ 0`. -/
def SiegelStatement : Prop :=
  ∀ (P : ℤ[X]) (θ : ℝ) (s : Multiset ℂ), P.Monic → Irreducible P → 1 < θ →
    (P.map (Int.castRingHom ℂ)).roots = (θ : ℂ) ::ₘ s → (∀ z ∈ s, ‖z‖ < 1) → 0 ≤ θ ^ 3 - θ - 1

/-- A real number `θ > 1` with `θ ^ 3 - θ - 1 ≥ 0` is larger than `1.3247`. -/
lemma gt_of_cubic_nonneg (θ : ℝ) (h1 : 1 < θ) (h : 0 ≤ θ ^ 3 - θ - 1) : 13247 / 10000 < θ := by
  by_contra hc
  have hc' : θ ≤ 13247 / 10000 := not_lt.mp hc
  have hq : (0 : ℝ) ≤ (13247 / 10000) ^ 2 + 13247 / 10000 * θ + θ ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : (0 : ℝ) < θ + 1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc') hq]

/-- Lehmer's polynomial is positive on `[6/5, ∞)`. -/
lemma lehmerFun_pos_of_ge (r : ℝ) (hr : 6 / 5 ≤ r) : 0 < lehmerFun r := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ r = 6 / 5 + t := ⟨r - 6 / 5, by linarith, by ring⟩
  have h : lehmerFun (6 / 5 + t) = 6762031 / 9765625 + 13228261 / 390625 * t + 3275118 / 15625 * t ^ 2
      + 8647943 / 15625 * t ^ 3 + 2660953 / 3125 * t ^ 4 + 2655907 / 3125 * t ^ 5 + 71401 / 125 * t ^ 6
      + 1291 / 5 * t ^ 7 + 378 / 5 * t ^ 8 + 13 * t ^ 9 + t ^ 10 := by
    unfold lehmerFun
    ring
  rw [h]
  linarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6,
    pow_nonneg ht 7, pow_nonneg ht 8, pow_nonneg ht 9, pow_nonneg ht 10]

/-- Every real root of Lehmer's polynomial is smaller than `6/5`. -/
lemma lehmer_root_lt (r : ℝ) (hr : aeval r lehmer = 0) : r < 6 / 5 := by
  by_contra h
  have hpos := lehmerFun_pos_of_ge r (not_lt.mp h)
  rw [aeval_lehmer] at hr
  linarith

/-- The inequality behind the exponent `9`: for `x = 1 + t` with `0 < t < 1/5` and `c = 1.3247`,
`c x - 1 < x ^ 9 (c - x)`. -/
lemma key_inequality (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 5) :
    (13247 / 10000 : ℝ) * (1 + t) - 1 < (1 + t) ^ 9 * (13247 / 10000 - (1 + t)) := by
  have hid : (1 + t) ^ 9 * (13247 / 10000 - (1 + t)) - ((13247 / 10000 : ℝ) * (1 + t) - 1)
      = t * (747 / 1250 + 6723 / 2500 * t - 21813 / 2500 * t ^ 2 - 84 * t ^ 3)
        + (3247 / 10000 - t) * (126 * t ^ 4 + 126 * t ^ 5 + 84 * t ^ 6 + 36 * t ^ 7 + 9 * t ^ 8 + t ^ 9) := by
    ring
  have h1 : 0 < 747 / 1250 + 6723 / 2500 * t - 21813 / 2500 * t ^ 2 - 84 * t ^ 3 := by
    nlinarith [mul_pos ht0 (sub_pos.mpr ht1), mul_pos (mul_pos ht0 ht0) (sub_pos.mpr ht1)]
  have h2 : 0 ≤ (3247 / 10000 - t) * (126 * t ^ 4 + 126 * t ^ 5 + 84 * t ^ 6 + 36 * t ^ 7 + 9 * t ^ 8 + t ^ 9) :=
    mul_nonneg (by linarith) (by positivity)
  have h3 := mul_pos ht0 h1
  linarith

/-- **Exponents at least nine, from Siegel's theorem.**  Assume Siegel's theorem.  Let `P` be a Pisot polynomial,
`m ≥ 9`, and `x > 1` a real root of `X ^ m * P + P*` or of `X ^ m * P - P*`.  Then every real root of Lehmer's
polynomial is `≤ x`: the number `x` is at least Lehmer's number.  This is `ExponentThreeStatement` restricted to
`m ≥ 9`. -/
theorem exponent_ge_nine_of_siegel (hSiegel : SiegelStatement) :
    ∀ P : ℤ[X], IsPisotPolynomial P → ∀ m : ℕ, 9 ≤ m → ∀ x : ℝ, 1 < x →
      (aeval x (X ^ m * P + P.reverse) = 0 ∨ aeval x (X ^ m * P - P.reverse) = 0) →
        ∀ r : ℝ, aeval r lehmer = 0 → r ≤ x := by
  rintro P ⟨hmonic, hirr, θ, s, hθ, hroots, hs⟩ m hm x hx hroot r hr
  have hθc : 13247 / 10000 < θ := gt_of_cubic_nonneg θ hθ (hSiegel P θ s hmonic hirr hθ hroots hs)
  have hr' : r < 6 / 5 := lehmer_root_lt r hr
  by_contra hrx
  have hxr : x < r := not_le.mp hrx
  have hxθ : x < θ := by linarith
  -- Boyd's inequality
  have hS : x ^ m * aeval x P = aeval x P.reverse ∨ x ^ m * aeval x P = -aeval x P.reverse := by
    rcases hroot with h | h
    · right
      have e : aeval x (X ^ m * P + P.reverse) = x ^ m * aeval x P + aeval x P.reverse := by simp
      linarith
    · left
      have e : aeval x (X ^ m * P - P.reverse) = x ^ m * aeval x P - aeval x P.reverse := by simp
      linarith
  have hb := salem_construction_bound' P hmonic θ s hroots hs m x hx hxθ hS
  have hx9 : x ^ 9 ≤ x ^ m := pow_le_pow_right₀ hx.le hm
  have hxm : x ^ 1 < x ^ m := pow_lt_pow_right₀ hx (by omega)
  rw [pow_one] at hxm
  rw [pow_succ] at hb
  -- replace `θ` by `1.3247` in Boyd's inequality
  have h2 : (13247 / 10000 : ℝ) * (x ^ m - x) < θ * (x ^ m - x) :=
    mul_lt_mul_of_pos_right hθc (by linarith)
  have h3 : x ^ m * (13247 / 10000 - x) < 13247 / 10000 * x - 1 := by linarith
  have h4 : x ^ 9 * (13247 / 10000 - x) ≤ x ^ m * (13247 / 10000 - x) :=
    mul_le_mul_of_nonneg_right hx9 (by linarith)
  have hkey := key_inequality (x - 1) (by linarith) (by linarith)
  have e1 : (1 : ℝ) + (x - 1) = x := by ring
  rw [e1] at hkey
  linarith

end SalemLean
