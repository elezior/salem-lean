import Mathlib

/-!
# A Salem polynomial which does not come from a Perron polynomial

MathOverflow question 140773 (Salem and Perron polynomials) asks: if `(1 - t) Q(t) = t^n P(t) - P*(t)`, where `P*`
is the reciprocal polynomial of `P`, and `Q` is a Salem polynomial, is `P` always the minimal polynomial of a Perron
number?  The answer is no.  With

  `Q = X^4 - X^3 - X^2 - X + 1`   (the Salem number `1.7220838...`),   `n = 1`,   `P = -(X^4 + 2)`,

one has `(1 - X) Q = X P - P*`, and neither `P` nor `-P` has a real root.

This file contains: the definitions of Salem and Perron polynomials used here, a proof that `Q` is a Salem
polynomial (monic, irreducible over `ℤ`, one real root `> 1`, all the other complex roots of modulus `≤ 1`, one of
modulus `1`), and the negative answer.  The counterexample was obtained on 28 November 2026 and published by
Timothy Alec Salem in a remark of the preprint doi:10.5281/zenodo.24662277 (30 November 2026).  A formal proof of
a slightly different formulation, obtained independently, was accepted on lefttosolve.com on 5 December 2026.

Author of this file: Timothy Alec Salem, with the assistance of Claude (Anthropic).
-/

namespace SalemLean.SalemNotPerron

open Polynomial

/-- `Q` is the minimal polynomial over `ℤ` of a Salem number: monic, irreducible, with a real root `τ > 1`, all
the other complex roots of modulus at most `1`, and at least one root of modulus `1`. -/
def IsSalemPoly (Q : ℤ[X]) : Prop :=
  Q.Monic ∧ Irreducible Q ∧
    ∃ τ : ℝ, 1 < τ ∧ aeval τ Q = 0 ∧
      (∀ z : ℂ, aeval z Q = 0 → z ≠ (τ : ℂ) → ‖z‖ ≤ 1) ∧
      ∃ z : ℂ, aeval z Q = 0 ∧ ‖z‖ = 1

/-- `P` is the minimal polynomial over `ℤ` of a Perron number: monic, irreducible, with a real root `θ > 1`
which is larger than the modulus of every other complex root. -/
def IsPerronPoly (P : ℤ[X]) : Prop :=
  P.Monic ∧ Irreducible P ∧
    ∃ θ : ℝ, 1 < θ ∧ aeval θ P = 0 ∧
      ∀ z : ℂ, aeval z P = 0 → z ≠ (θ : ℂ) → ‖z‖ < θ
/-- The Salem polynomial of the counterexample. -/
noncomputable def Q : ℤ[X] := X ^ 4 - X ^ 3 - X ^ 2 - X + 1

/-- The polynomial P of the counterexample (n = 1). -/
noncomputable def P : ℤ[X] := -(X ^ 4 + C 2)

lemma eval_Q_real (w : ℝ) : aeval w Q = w ^ 4 - w ^ 3 - w ^ 2 - w + 1 := by
  simp [Q]

lemma eval_Q_complex (z : ℂ) : aeval z Q = z ^ 4 - z ^ 3 - z ^ 2 - z + 1 := by
  simp [Q]

lemma eval_P (θ : ℝ) : aeval θ P = -(θ ^ 4 + 2) := by
  simp [P]
  exact map_ofNat (aeval θ) 2

lemma eval_negP (θ : ℝ) : aeval θ (-P) = θ ^ 4 + 2 := by
  simp [P]
  exact map_ofNat (aeval θ) 2

/-- With y² - y - 3 = 0: Q(z) = (z² - y z + 1)(z² - (1 - y) z + 1). -/
lemma Q_factor (y : ℝ) (hy : y ^ 2 - y - 3 = 0) (z : ℂ) :
    z ^ 4 - z ^ 3 - z ^ 2 - z + 1 = (z ^ 2 - (y : ℂ) * z + 1) * (z ^ 2 - (1 - (y : ℂ)) * z + 1) := by
  have h : (y : ℂ) ^ 2 - (y : ℂ) - 3 = 0 := by exact_mod_cast hy
  linear_combination z ^ 2 * h

/-- Roots of z² - (1 - y) z + 1 with (1 - y)² < 4 lie on the unit circle. -/
lemma norm_eq_one_of_root (y : ℝ) (hy : (1 - y) ^ 2 < 4) (z : ℂ)
    (hz : z ^ 2 - (1 - (y : ℂ)) * z + 1 = 0) : ‖z‖ = 1 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two] at hre him
  have key : z.re * z.re + z.im * z.im = 1 := by
    by_cases hb : z.im = 0
    · exfalso
      rw [hb] at hre
      nlinarith [sq_nonneg (2 * z.re - (1 - y))]
    · have h' : z.im * (2 * z.re - (1 - y)) = 0 := by linear_combination him
      rcases mul_eq_zero.mp h' with h | h
      · exact absurd h hb
      · linear_combination (-1 : ℝ) * hre + z.re * h
  have hn : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; exact key
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

lemma Q_monic : Q.Monic := by unfold Q; monicity!

lemma Q_natDegree : Q.natDegree = 4 := by unfold Q; compute_degree!

lemma monic_deg_two (f : ℤ[X]) (hf : f.Monic) (h2 : f.natDegree = 2) :
    ∃ a b : ℤ, f = X ^ 2 + C a * X + C b := by
  refine ⟨f.coeff 1, f.coeff 0, ?_⟩
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, h2]
  have : f.coeff 2 = 1 := by rw [← h2]; exact hf.coeff_natDegree
  simp [Finset.sum_range_succ, this]
  ring

lemma monic_deg_one (f : ℤ[X]) (hf : f.Monic) (h1 : f.natDegree = 1) :
    ∃ b : ℤ, f = X + C b := by
  refine ⟨f.coeff 0, ?_⟩
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, h1]
  have : f.coeff 1 = 1 := by rw [← h1]; exact hf.coeff_natDegree
  simp [Finset.sum_range_succ, this]
  ring

lemma Q_irreducible : Irreducible Q := by
  rw [Q_monic.irreducible_iff_natDegree']
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg natDegree h
    rw [Q_natDegree] at this; simp at this
  intro f g hf hg hfg hdeg
  rw [Q_natDegree] at hdeg
  simp only [Finset.mem_Ioc] at hdeg
  have hsum : f.natDegree + g.natDegree = 4 := by
    rw [← Q_natDegree, ← hfg, hf.natDegree_mul hg]
  obtain ⟨hpos, hle⟩ := hdeg
  have hcases : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hcases with h1 | h2
  · -- a factor X + b: b is a unit and -b would be an integer root of Q
    obtain ⟨b, rfl⟩ := monic_deg_one g hg h1
    have e0 := congrArg (eval 0) hfg
    have eb := congrArg (eval (-b)) hfg
    simp [Q] at e0 eb
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e0 with h | h
    · -- eval 0 f = 1, so b = 1
      have hb : b = 1 := by rw [h] at e0; linarith
      subst hb; norm_num at eb
    · have hb : b = -1 := by rw [h] at e0; linarith
      subst hb; norm_num at eb
  · -- two monic quadratic factors: impossible in integers
    have hf2 : f.natDegree = 2 := by omega
    obtain ⟨a, b, rfl⟩ := monic_deg_two g hg h2
    obtain ⟨c, d, rfl⟩ := monic_deg_two f hf hf2
    have e0 := congrArg (eval 0) hfg
    have e1 := congrArg (eval 1) hfg
    have em := congrArg (eval (-1)) hfg
    simp [Q] at e0 e1 em
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e0 with hd | hd
    · have hb : b = 1 := by rw [hd] at e0; linarith
      subst hd hb
      -- (2 + c)(2 + a) = -1 and (2 - c)(2 - a) = 3
      have hu : (2 + c) * (-(2 + a)) = 1 := by linear_combination -e1
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h
      · have hc : c = -1 := by linarith
        subst hc
        have ha : a = -3 := by linarith
        subst ha; norm_num at em
      · have hc : c = -3 := by linarith
        subst hc
        have ha : a = -1 := by linarith
        subst ha; norm_num at em
    · have hb : b = -1 := by rw [hd] at e0; linarith
      subst hd hb
      -- c a = -1 and c a = 3
      ring_nf at e1 em
      linarith

lemma Q_salem : IsSalemPoly Q := by
  -- y₁ = (1 + √13)/2, the root of y² - y - 3 in (2, 3)
  obtain ⟨y, hy, hy2⟩ : ∃ y : ℝ, y ^ 2 - y - 3 = 0 ∧ 2 < y := by
    have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have h3 : 3 < √13 := by
      rw [show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact ⟨(1 + √13) / 2, by linear_combination (1 / 4 : ℝ) * h13, by linarith⟩
  have hy3 : y < 3 := by nlinarith
  have hsmall : (1 - y) ^ 2 < 4 := by nlinarith
  -- r = √(y² - 4), τ = (y + r)/2, τ' = (y - r)/2 = 1/τ
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = y ^ 2 - 4 :=
    ⟨√(y ^ 2 - 4), Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith)⟩
  have hτ : 1 < (y + r) / 2 := by linarith
  have hq : ((y + r) / 2) ^ 2 - y * ((y + r) / 2) + 1 = 0 := by linear_combination (1 / 4 : ℝ) * hr
  have hτ'0 : 0 < (y - r) / 2 := by
    have : r < y := by nlinarith
    linarith
  have hτ'1 : (y - r) / 2 ≤ 1 := by
    have : y - 2 ≤ r := by nlinarith
    linarith
  refine ⟨Q_monic, Q_irreducible, (y + r) / 2, hτ, ?_, ?_, ?_⟩
  · rw [eval_Q_real]
    linear_combination (((y + r) / 2) ^ 2 - (1 - y) * ((y + r) / 2) + 1) * hq + ((y + r) / 2) ^ 2 * hy
  · intro z hz hne
    rw [eval_Q_complex, Q_factor y hy] at hz
    rcases mul_eq_zero.mp hz with h | h
    · -- z is τ or τ'
      have hrC : (r : ℂ) ^ 2 = (y : ℂ) ^ 2 - 4 := by exact_mod_cast hr
      have hfac : (z - (((y + r) / 2 : ℝ) : ℂ)) * (z - (((y - r) / 2 : ℝ) : ℂ)) = 0 := by
        push_cast
        linear_combination h + (-1 / 4 : ℂ) * hrC
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact absurd (sub_eq_zero.mp h1) hne
      · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ'0]
        exact hτ'1
    · exact le_of_eq (norm_eq_one_of_root y hsmall z h)
  · -- a root on the unit circle: z = (1 - y)/2 + i s with s² = 1 - (1 - y)²/4
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 1 - (1 - y) ^ 2 / 4 :=
      ⟨√(1 - (1 - y) ^ 2 / 4), Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith)⟩
    have hz : (⟨(1 - y) / 2, s⟩ : ℂ) ^ 2 - (1 - (y : ℂ)) * ⟨(1 - y) / 2, s⟩ + 1 = 0 := by
      apply Complex.ext
      · simp [pow_two]; linear_combination (-1 : ℝ) * hs
      · simp [pow_two]; ring
    refine ⟨⟨(1 - y) / 2, s⟩, ?_, norm_eq_one_of_root y hsmall _ hz⟩
    rw [eval_Q_complex, Q_factor y hy, hz, mul_zero]

lemma P_reverse : P.reverse = -(1 + C 2 * X ^ 4) := by
  have hdeg : (X ^ 4 + C 2 : ℤ[X]).natDegree = 4 := by compute_degree!
  have hX : reflect 4 (X ^ 4 : ℤ[X]) = 1 := by simp
  rw [P, reverse_neg, reverse, hdeg, reflect_add, reflect_C, hX]

lemma relation : (1 - X) * Q = X ^ 1 * P - P.reverse := by
  rw [P_reverse]
  have hC : (C 2 : ℤ[X]) = 2 := by simp
  rw [P, hC, Q]
  ring

/-- **Negative answer to MathOverflow 140773.**  The relation `(1 - X) Q = X^n P - P*` with `Q` a Salem
polynomial (up to sign) does not force `P` to be a Perron polynomial (up to sign). -/
theorem salem_does_not_force_perron :
    ¬ ∀ (P Q : ℤ[X]) (n : ℕ), (1 - X) * Q = X ^ n * P - P.reverse →
      (IsSalemPoly Q ∨ IsSalemPoly (-Q)) → (IsPerronPoly P ∨ IsPerronPoly (-P)) := by
  intro h
  rcases h P Q 1 relation (Or.inl Q_salem) with ⟨_, _, θ, _, hθ, _⟩ | ⟨_, _, θ, _, hθ, _⟩
  · rw [eval_P] at hθ; nlinarith [pow_two_nonneg (θ ^ 2)]
  · rw [eval_negP] at hθ; nlinarith [pow_two_nonneg (θ ^ 2)]

end SalemLean.SalemNotPerron
