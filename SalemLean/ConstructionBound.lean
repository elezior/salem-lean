import Mathlib

/-!
# A necessary condition in Salem's construction

Salem's construction attaches to a Pisot polynomial `P` (monic, integer coefficients, one root `θ > 1`, the other
roots of modulus `< 1`) and to an integer `m ≥ 1` the polynomials `X ^ m * P ± P*`, where `P*` is the reciprocal
polynomial of `P` (`Polynomial.reverse`).  Their roots `τ > 1`, when there are any, are Salem numbers (or
reciprocal quadratic units).

This file proves that such a root `τ < θ` satisfies

  `τ ^ m * (θ - τ) ≤ θ * τ - 1`,   that is   `θ * (τ ^ m - τ) ≤ τ ^ (m + 1) - 1`.

For `m ≥ 2` (the pairs of level 1 of the preprint cited below) this gives `θ * τ ≤ τ ^ 2 + τ + 1`: a Salem number
`τ` close to `1` can only come from Pisot numbers `θ < τ + 1 + 1/τ`, and from boundedly many exponents `m`.

The proof is one line of mathematics: `|P*(τ) / P(τ)|` is the product of the numbers `|1 - z τ| / |τ - z|` over the
roots `z` of `P`; each factor with `|z| < 1` is at most `1`, and the factor of `θ` is `(θ τ - 1) / (θ - τ)`.

Attribution.  The inequality is due to D. W. Boyd: in the form "`θ > (x ^ (m + 1) - 1) / (x ^ m - x)` implies
`θ_m > x`" it is quoted in D. W. Boyd, *Pisot and Salem numbers in intervals of the real line*, Math. Comp. 32
(1978), p. 1255, from his *Small Salem numbers*, Duke Math. J. 44 (1977), p. 322.  This file contributes a formal
proof of it; no mathematical novelty is claimed for the inequality.

Companion preprint: T. A. Salem, *Salem's construction at a bounded level: limit points and the gap at 1* (2026),
doi:10.5281/zenodo.24662277.  Author of this file: Timothy Alec Salem, with the assistance of Claude (Anthropic).
-/

namespace SalemLean

open Polynomial

/-- For a real `τ > 1` and a complex `z` with `‖z‖ < 1`: `‖1 - z τ‖ ≤ ‖τ - z‖`. -/
lemma norm_one_sub_mul_le (τ : ℝ) (hτ : 1 < τ) (z : ℂ) (hz : ‖z‖ < 1) :
    ‖1 - z * (τ : ℂ)‖ ≤ ‖(τ : ℂ) - z‖ := by
  have h3 : z.re * z.re + z.im * z.im < 1 := by
    have h : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    exact h
  have h4 : ‖1 - z * (τ : ℂ)‖ ^ 2 ≤ ‖(τ : ℂ) - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith [mul_pos (by nlinarith : (0 : ℝ) < τ * τ - 1)
      (by linarith : (0 : ℝ) < 1 - (z.re * z.re + z.im * z.im))]
  by_contra h
  push_neg at h
  have ha := norm_nonneg ((τ : ℂ) - z)
  nlinarith [mul_pos (sub_pos.mpr h) (by linarith : (0 : ℝ) < ‖1 - z * (τ : ℂ)‖ + ‖(τ : ℂ) - z‖)]

/-- `c ^ card s * ∏ f = ∏ (c * f)` for multisets. -/
lemma pow_card_mul_prod_map (s : Multiset ℂ) (c : ℂ) (f : ℂ → ℂ) :
    c ^ Multiset.card s * (s.map f).prod = (s.map (fun a => c * f a)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
    rw [← ih]
    ring

/-- The norm of a product over a multiset. -/
lemma norm_prod_map (s : Multiset ℂ) (f : ℂ → ℂ) :
    ‖(s.map f).prod‖ = (s.map (fun a => ‖f a‖)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

/-- A product of positive numbers over a multiset is positive. -/
lemma prod_map_pos (s : Multiset ℂ) (g : ℂ → ℝ) (h : ∀ z ∈ s, 0 < g z) : 0 < (s.map g).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_pos (h a (Multiset.mem_cons_self a s)) (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)))

/-- The value of the reciprocal polynomial: `P*(x) = x ^ deg P * P(1/x)`. -/
lemma eval₂_reverse (P : ℤ[X]) (x : ℂ) (hx : x ≠ 0) :
    eval₂ (Int.castRingHom ℂ) x P.reverse = x ^ P.natDegree * eval₂ (Int.castRingHom ℂ) x⁻¹ P := by
  letI : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reverse_mul_pow (Int.castRingHom ℂ) x⁻¹ P
  rw [invOf_eq_inv, inv_inv] at h
  rw [← h, mul_comm (eval₂ (Int.castRingHom ℂ) x P.reverse), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx,
    one_pow, one_mul]

/-- **A necessary condition in Salem's construction.**  Let `P` be a monic integer polynomial whose complex roots
are a real number `θ` and numbers of modulus `< 1`, and let `1 < τ < θ` be a real root of `X ^ m * P - P*` or of
`X ^ m * P + P*`.  Then `τ ^ m * (θ - τ) ≤ θ * τ - 1`. -/
theorem salem_construction_bound (P : ℤ[X]) (hP : P.Monic) (θ : ℝ) (s : Multiset ℂ)
    (hroots : (P.map (Int.castRingHom ℂ)).roots = (θ : ℂ) ::ₘ s) (hs : ∀ z ∈ s, ‖z‖ < 1)
    (m : ℕ) (τ : ℝ) (hτ : 1 < τ) (hτθ : τ < θ)
    (hS : τ ^ m * aeval τ P = aeval τ P.reverse ∨ τ ^ m * aeval τ P = -aeval τ P.reverse) :
    τ ^ m * (θ - τ) ≤ θ * τ - 1 := by
  have hpm : (P.map (Int.castRingHom ℂ)).Monic := hP.map _
  have hsp : (P.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
  have hτ0 : (τ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : τ ≠ 0)
  have hdeg : P.natDegree = Multiset.card s + 1 := by
    rw [← hP.natDegree_map (Int.castRingHom ℂ), hsp.natDegree_eq_card_roots, hroots, Multiset.card_cons]
  -- values of `P` at a complex point
  have ev : ∀ x : ℂ, eval₂ (Int.castRingHom ℂ) x P = (x - θ) * (s.map (fun z => x - z)).prod := by
    intro x
    rw [← eval_map, hsp.eval_eq_prod_roots_of_monic hpm, hroots, Multiset.map_cons, Multiset.prod_cons]
  -- the value of `P*` at `τ`
  have e2 : eval₂ (Int.castRingHom ℂ) (τ : ℂ) P.reverse
      = (1 - (θ : ℂ) * τ) * (s.map (fun z => 1 - z * (τ : ℂ))).prod := by
    rw [eval₂_reverse P _ hτ0, ev, hdeg, pow_succ]
    have h1 : (s.map (fun z => 1 - z * (τ : ℂ))).prod
        = (τ : ℂ) ^ Multiset.card s * (s.map (fun z => (τ : ℂ)⁻¹ - z)).prod := by
      rw [pow_card_mul_prod_map]
      congr 1
      refine Multiset.map_congr rfl (fun z _ => ?_)
      field_simp
    rw [h1]
    field_simp
  -- pass to the complex numbers
  have cast : ∀ Q : ℤ[X], eval₂ (Int.castRingHom ℂ) (τ : ℂ) Q = ((aeval τ Q : ℝ) : ℂ) := by
    intro Q
    have h := aeval_algebraMap_apply ℂ τ Q
    rw [aeval_def, algebraMap_int_eq] at h
    simpa using h
  have hnorm : τ ^ m * ‖eval₂ (Int.castRingHom ℂ) (τ : ℂ) P‖
      = ‖eval₂ (Int.castRingHom ℂ) (τ : ℂ) P.reverse‖ := by
    rw [cast P, cast P.reverse, Complex.norm_real, Complex.norm_real]
    rcases hS with h | h
    · rw [← h, norm_mul, norm_pow, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ τ)]
    · have h' : aeval τ P.reverse = -(τ ^ m * aeval τ P) := by linarith
      rw [h', norm_neg, norm_mul, norm_pow, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ τ)]
  rw [ev, e2, norm_mul, norm_mul, norm_prod_map, norm_prod_map] at hnorm
  have n1 : ‖(τ : ℂ) - θ‖ = θ - τ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (by linarith)]
  have n2 : ‖1 - (θ : ℂ) * τ‖ = θ * τ - 1 := by
    have : (1 : ℂ) - (θ : ℂ) * τ = ((1 - θ * τ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (by nlinarith)]
  rw [n1, n2] at hnorm
  -- compare the two products
  have hXY : (s.map (fun z => ‖1 - z * (τ : ℂ)‖)).prod ≤ (s.map (fun z => ‖(τ : ℂ) - z‖)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun z _ => norm_nonneg _)
      (fun z hz => norm_one_sub_mul_le τ hτ z (hs z hz))
  have hY : 0 < (s.map (fun z => ‖(τ : ℂ) - z‖)).prod := by
    refine prod_map_pos s _ (fun z hz => ?_)
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have h1 := hs z hz
    rw [← h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
    linarith
  have hA : 0 < θ * τ - 1 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hXY hA.le
  have h2 : τ ^ m * (θ - τ) * (s.map (fun z => ‖(τ : ℂ) - z‖)).prod
      ≤ (θ * τ - 1) * (s.map (fun z => ‖(τ : ℂ) - z‖)).prod := by
    calc τ ^ m * (θ - τ) * (s.map (fun z => ‖(τ : ℂ) - z‖)).prod
        = τ ^ m * ((θ - τ) * (s.map (fun z => ‖(τ : ℂ) - z‖)).prod) := by ring
      _ = (θ * τ - 1) * (s.map (fun z => ‖1 - z * (τ : ℂ)‖)).prod := hnorm
      _ ≤ (θ * τ - 1) * (s.map (fun z => ‖(τ : ℂ) - z‖)).prod := h1
  exact le_of_mul_le_mul_right h2 hY

/-- The same inequality in the form `θ (τ ^ m - τ) ≤ τ ^ (m + 1) - 1`: for `m ≥ 2` it bounds `θ` by
`(τ ^ (m + 1) - 1) / (τ ^ m - τ)`. -/
theorem salem_construction_bound' (P : ℤ[X]) (hP : P.Monic) (θ : ℝ) (s : Multiset ℂ)
    (hroots : (P.map (Int.castRingHom ℂ)).roots = (θ : ℂ) ::ₘ s) (hs : ∀ z ∈ s, ‖z‖ < 1)
    (m : ℕ) (τ : ℝ) (hτ : 1 < τ) (hτθ : τ < θ)
    (hS : τ ^ m * aeval τ P = aeval τ P.reverse ∨ τ ^ m * aeval τ P = -aeval τ P.reverse) :
    θ * (τ ^ m - τ) ≤ τ ^ (m + 1) - 1 := by
  have h := salem_construction_bound P hP θ s hroots hs m τ hτ hτθ hS
  rw [pow_succ]
  linarith [h, (by ring : τ ^ m * (θ - τ) = θ * τ ^ m - τ ^ m * τ),
    (by ring : θ * (τ ^ m - τ) = θ * τ ^ m - θ * τ)]

/-- **Level 1.**  If `m ≥ 2`, then `θ τ ≤ τ ^ 2 + τ + 1`, that is `θ ≤ τ + 1 + 1/τ`: a Salem number `τ` produced
at level 1 comes from a Pisot number smaller than `τ + 1 + 1/τ`. -/
theorem salem_level_one_bound (P : ℤ[X]) (hP : P.Monic) (θ : ℝ) (s : Multiset ℂ)
    (hroots : (P.map (Int.castRingHom ℂ)).roots = (θ : ℂ) ::ₘ s) (hs : ∀ z ∈ s, ‖z‖ < 1)
    (m : ℕ) (hm : 2 ≤ m) (τ : ℝ) (hτ : 1 < τ) (hτθ : τ < θ)
    (hS : τ ^ m * aeval τ P = aeval τ P.reverse ∨ τ ^ m * aeval τ P = -aeval τ P.reverse) :
    θ * τ ≤ τ ^ 2 + τ + 1 := by
  have h := salem_construction_bound P hP θ s hroots hs m τ hτ hτθ hS
  have hpow : τ ^ 2 ≤ τ ^ m := pow_le_pow_right₀ hτ.le hm
  have h2 : τ ^ 2 * (θ - τ) ≤ θ * τ - 1 :=
    le_trans (mul_le_mul_of_nonneg_right hpow (by linarith)) h
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hτ)]

end SalemLean
