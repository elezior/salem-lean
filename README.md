# SalemLean

Statements about Salem numbers and Salem's construction, checked by the Lean 4 proof assistant with Mathlib.

**Author: Timothy Alec Salem.** Written with the assistance of the AI system Claude (Anthropic).

Archived snapshots of 12 December 2026: commit 962015b, [doi:10.5281/zenodo.25123123](https://doi.org/10.5281/zenodo.25123123); commit 04be566 (with `Unsigned.lean`), [doi:10.5281/zenodo.25126042](https://doi.org/10.5281/zenodo.25126042). Snapshot of 18 December 2026: commit 8638d61 (with `Folding.lean`), [doi:10.5281/zenodo.25378145](https://doi.org/10.5281/zenodo.25378145).

Companion to six preprints:

1. *Salem's construction at a bounded level: limit points and the gap at 1*,
   doi:[10.5281/zenodo.24662277](https://doi.org/10.5281/zenodo.24662277);
2. *Salem's construction with exponent at least three does not go below Lehmer's number*,
   doi:[10.5281/zenodo.25092717](https://doi.org/10.5281/zenodo.25092717)
   (programs and logs: https://github.com/elezior/salem-exponent-three);
3. *Salem's construction, root lattices and circulant polynomials*,
   doi:[10.5281/zenodo.25122079](https://doi.org/10.5281/zenodo.25122079)
   (programs and logs: https://github.com/elezior/salem-root-lattices);
4. *Circulant polynomials without positive coefficients and Lehmer's number*,
   doi:[10.5281/zenodo.25125829](https://doi.org/10.5281/zenodo.25125829)
   (programs and logs: https://github.com/elezior/salem-circulant-lehmer);
5. *Salem's construction with exponent two: reflections and the twist of a pair*,
   doi:[10.5281/zenodo.25377800](https://doi.org/10.5281/zenodo.25377800)
   (programs and logs: https://github.com/elezior/salem-twist);
6. *Salem's construction: the exponents one and two of a Pisot polynomial*,
   doi:[10.5281/zenodo.25382987](https://doi.org/10.5281/zenodo.25382987)
   (programs and logs: https://github.com/elezior/salem-two-exponents; version 2 of 18 December 2026: reduction of the
   exponent 2 to the pairs of mass at least 1/2).

## What is proved

Salem's construction attaches to a Pisot polynomial `P` (monic, integer coefficients, one root `θ > 1`, the other
roots of modulus `< 1`) and to an integer `m ≥ 1` the polynomials `X^m P ± P*`, where `P*` is the reciprocal
polynomial of `P`. Their roots `τ > 1` are Salem numbers.

| File | Theorem | Statement |
|---|---|---|
| `SalemLean/ConstructionBound.lean` | `salem_construction_bound` | If `1 < τ < θ` is a root of `X^m P ± P*`, then `τ^m (θ - τ) ≤ θ τ - 1`. |
| | `salem_construction_bound'` | The same as `θ (τ^m - τ) ≤ τ^(m+1) - 1`. |
| | `salem_level_one_bound` | If moreover `m ≥ 2`, then `θ τ ≤ τ² + τ + 1`, that is `θ ≤ τ + 1 + 1/τ`. |
| `SalemLean/LehmerLevelOne.lean` | `lehmer_level_one` | `(X - 1) L = X^8 (X^3 - X - 1) - (X^3 - X - 1)*` for Lehmer's polynomial `L`. |
| `SalemLean/SalemNotPerron.lean` | `Q_salem` | `X^4 - X^3 - X^2 - X + 1` is a Salem polynomial (irreducible, one real root `> 1`, the other roots of modulus `≤ 1`, one of modulus `1`). |
| | `salem_does_not_force_perron` | Negative answer to MathOverflow question 140773. |
| `SalemLean/ExponentThree.lean` | `lehmer_root_exists` | Lehmer's polynomial `L` has a real root between `1.176` and `1.177`. |
| | `lehmer_exponent_four` | `(X - 1) L = X^4 P - P*` for `P = X^7 - X^5 - X^4 - X^3 - X^2 - X - 1`. |
| | `lehmer_exponent_three` | `(X - 1) L = X^3 P - P*` for `P = X^8 - X^6 - 2X^5 - 2X^4 - 2X^3 - 2X^2 - 2X - 1`. |
| | `lehmer_number_is_attained` | A real number `> 1` is a root of `L` and of the three polynomials `X^m P - P*` above (`m = 8, 4, 3`). |
| | `fibA_reverse`, `fib_identity` | For `A = X^n (X^2 - X - 1) + η` with `η = ±1`: `A* = 1 - X - X^2 + η X^(n+2)` and `X^3 A + η A* = η (1 + η X^(n+2)) (X - 1)^2 (X + 1)`. |
| | `fib_no_real_root_gt_one` | Hence `X^3 A + η A*` has no real root `> 1`: these polynomials give no Salem number with the exponent `3`. |
| `SalemLean/LargeExponents.lean` | `lehmer_root_lt` | Every real root of Lehmer's polynomial is smaller than `6/5`. |
| | `exponent_ge_nine_of_siegel` | **Assuming Siegel's theorem** (every Pisot number is at least `1.3247...`, the real root of `X^3 - X - 1`): for a Pisot polynomial `P`, every `m ≥ 9` and every real root `x > 1` of `X^m P ± P*`, `x` is at least Lehmer's number. |
| `SalemLean/Circulant.lean` | `lehmerPenta_eq` | `X^12 - X^7 - X^6 - X^5 + 1` is Lehmer's polynomial times `X^2 - X + 1` (the circulant polynomial of Lehmer's number). |
| | `circulant_bound_is_attained` | Every real root of Lehmer's polynomial is a root of `X^12 + 1 - (X^5 + X^6 + X^7)`. |
| | `sum_cos_gt_one` | If `2π² ∑ xᵢ² < s - 1` then `∑ cos(2π xᵢ) > 1` (the analytic step of the bound on the order `q`). |
| | `twist_generating_function` | `a - a(a - 2)/(a - 1) = a/(a - 1)` and `a/(a - 1) - 1 = 1/(a - 1)` (the generating function of the reflected isometry). |
| `SalemLean/Unsigned.lean` | `triangle_identity`, `triangle_inequality`, `q_bound` | The count of triangles (Lemma 6 of the fourth preprint): from `M₂² ≤ M₁ M₃` to `q (D - 4) ≤ (D - 4)(4D + 10) + 36`. |
| | `sum_le_sum_mul_cosh` | `∑ w a ≤ ∑ w a cosh(y a)` for non-negative weights (Lemma 5 (b)). |
| | `discriminant_of_nonneg`, `localPhi_expand` | The last step of the local lemma (Lemma 7) and formula (4) for its polynomial `Φ`. |
| | `escape_small_A`, `escape_large_A`, `escape_small_B`, `escape_large_B` | `Φ > 0` at all escape states for `(N, δ, K) = (33, 0, 5)` and `(58, 2, 7)` (Lemma 9). |
| | `budget_two`, `budget_next`, `budget_next_B`, `eta_bound` | The numerical constants of the proof, for `τ₀ = 203/200`. |
| | `case_one_impossible`, `case_two_impossible` | The two final contradictions of the proof of Theorem 1. |
| `SalemLean/Folding.lean` | `fold_one` | In a metric space, if an isometry `s` fixes `m`, then `s ∘ g` moves `m` exactly as far as `g` does (the folding lemma of the fifth preprint, for one mirror). |
| | `fold_path_one`, `fold_path_two` | The same for a path with one or two mirrors: the reflected path has the same length. |
| | `pow_two_lt`, `pow_ten_lt`, `pow_eighteen_lt`, `pow_thirtytwo_lt` | `(203/200)^2 < 1.1762`, `(203/200)^10 < 1.1762`, `(203/200)^18 < 1.3247`, `(203/200)^32 < 1.6104`. |
| | `plastic_gt`, `golden_gt`, `trace_seven` | Every real root of `x^3 = x + 1` is larger than `1.3247`; `1.6104 < (1 + √5)/2`; if `x ≥ 1` and `7x ≤ x² + 1` then `x > 6.85`. |
| `SalemLean/TwoExponents.lean` | `S_succ` | In a commutative ring: `x^(m+1) P + Q = x (x^m P + Q) + Q (1 - x)` (consecutive exponents of Salem's construction, `Q` in the place of `± P*`). |
| | `psi_identity` | `(x P + Q) - x (1 - x) P = x^2 P + Q`: the identity between the exponents 1 and 2, cleared of denominators. |
| | `phi_one_lt`, `quadratic_unit_ge` | If `0 ≤ A ≤ 1` and `t < 3` then `2 (1 - A) + A t < 3`; if `x ≥ 1` and `3 x ≤ x² + 1` then `x ≥ 2.618`. |
| | `reverse_cauchy_schwarz`, `local_step`, `discriminant_le` | Version 2 of the sixth preprint, local lemma for mass less than 1/2 (Lemma 10): from the reverse Cauchy–Schwarz inequality to `A₂ t² - A₁ t + A₀ ≥ 0` and to `A₁² ≤ 4 A₂ A₀`. |
| | `q_formula`, `local_expand`, `locDisc_zero`, `locDisc_two` | The two expressions of `q(t)`, the expansion `2N(N-2) q(t) + ((k₁+2)t + δk₁)² = A₂ t² - A₁ t + A₀`, and the discriminant for `δ = 0` and `δ = 2`. |
| | `escape_small_a`, `escape_large_a`, `escape_small_b`, `escape_large_b` | `A₁ > 0` and `A₁² > 4 A₂ A₀` at all escape states for `(N, δ, K) = (35, 0, 5)` and `(60, 2, 7)` (Lemma 12). |
| | `budget_first`, `budget_second` | `(203/200)^35 < 2` and `(203/200)^60 (1 - (200/203)^35) < 1`. |
| `SalemLean/Words.lean` | `word_equation_one` | One letter: if `s_ρ σ ξ = λ ξ` and `R` inverts `λ - σ` on the left, then `(1 + ⟨ρ, σ R ρ⟩) ⟨σ ξ, ρ⟩ = 0` (Theorem 1 of the seventh preprint for one letter, over any field). |
| | `word_equation` | The algebraic step of that theorem for `k` letters: from `t_j = ⟨σ ξ - Σ_{i>j} t_i ρ_i, ρ_j⟩` and `σ ξ - Σ t_i ρ_i = λ ξ` it follows that `Σ_i T_ji t_i = 0`, with `T_ji = δ_ji + ⟨ρ_j, σ R ρ_i⟩ + [j < i] ⟨ρ_j, ρ_i⟩`. |
| | `two_orbit_equation` | The determinant `T₁₁ T₂₂ - T₁₂ T₂₁` of two letters with periodic sequences vanishes iff `Ψ₁ Ψ₂ (1 - x^e)² = V W (1 - x^d₁)(1 - x^d₂)`. |
| | `pow_sixtyfour_lt`, `golden_sq_gt`, `pow_129_lt`, `trace_bound_gt` | `(203/200)^64 < 2.594 < (3 + √5)/2` and `(203/200)^129 < 6.85 < (7 + 3√5)/2`. |
| | `golden_sq`, `golden_add_inv`, `alpha_two_orbits` | For `s = (1 + √5)/2`: `s² = (3 + √5)/2` and `s + 1/s = √5`; for integers `0 ≤ D₁, D₂ ≤ 2` and `X > (2 - D₁)(2 - D₂)`: `√5 ≤ (D₁ + D₂)/2 + √((D₁ - D₂)²/4 + X)`. |
| `SalemLean/ExponentTwo.lean` | `four_sinh_sq`, `tanh_half`, `tanh_pow`, `four_sinh_sq_r` | `4 sinh²(l/2) = (eˡ - 1)²/eˡ`, `tanh(l/2) = (eˡ - 1)/(eˡ + 1)`; for `r = 203/200`, `l₀ = log r`: `tanh(n l₀/2) = (rⁿ - 1)/(rⁿ + 1)` and `4 sinh²(l₀/2) = 9/40600` (eighth preprint, proof of Theorem 4). |
| | `pow_80_lt`, `beta_gt` | `(203/200)^80 < 3.3`; if `t ≥ 1` and `t + 1/t ≥ 1 + √2` then `t² > 3.5` (Lemma 6: the twist is at least 81 when an orbit has `D₁ = 2`). |
| | `structure_numbers`, `structure_mono` | `K T/(T - 2K)` decreases in `T`; its values `520/49 < 10.62`, `325/55 < 6`, `648/65 < 10` (Lemma 7). |
| | `pow_65_gt`, `pow_9_gt`, `dense_G`, `dense_ratio`, `dense_square`, `tanh_one`, `tanh_two`, `mobius_mono`, `dense_first`, `dense_second` | The numbers of the dense case: `r^65 > 2.63`, `r^9 > 1.1433`, `(203/3)(1 - 1/2.63) > 41.9`, `10.62/41.9 < 0.254`, `(1 - 0.254)² > 0.556`, and `0.556 · tanh · tanh > 9/40600` in the two cases of the proof. |
| | `few_points_quad`, `few_points_algebra`, `few_points_zero`, `few_points_three` | The algebra of Lemma 10 (few points): `x² ≤ (κ - S)x + Sκ` on `[-S, κ]`, the division by `S`, and the cases `κ = 0` (`N ≤ S²`) and `S = 3, κ = 1` (`N ≤ 15`). |
| | `case_one` | Case (I): from `M (X - n₀) ≤ X²/(pq) - n₀` to `M pq ≤ X + n₀²`. |
| | `sum_sq`, `sum_cube`, `fejer_sum`, `case_two_step`, `case_two_number` | Case (II): `Σ_{0<\|k\|<M} (1 - \|k\|/M) k² = M(M² - 1)/6`; from `M X/2 < 8π²M³/(3e'²)` to `e' < 4πM/√(3X)`; `4π√27 < 65.3`. |
| | `box_identity`, `box_bound`, `box_number` | The elementary bound of Section 6 (check of the search trees in low degree, without the trees): `\|y - α\|² - \|1 - y α\|² = (y² - 1)(1 - \|α\|²)`; `y² (θ - y) ≤ θ y - 1` with `y > 1` gives `θ ≤ y + 1 + 1/y`; `13/10 + 1 + 10/13 = 399/130`. |
| `SalemLean/ExponentOne.lean` | `fam_first`, `fam_second`, `family_identity`, `family_const` | For the polynomials `P_k = zⁿ A + B` (`k = n + 10`) of Example 8 of the ninth preprint, with `P_k^* = A^* + z^(n+2) B^*`: `z P_k - P_k^* = (z^(n+1) - 1) L`, where `L` is Lehmer's polynomial (so the exponent 1 of `P_k` gives Lehmer's number); and `P_k(0) = -1`. |
| | `trace44`, `trace40`, `trace46` | The minimal polynomials of the Salem numbers `1.285199...` (degree 44), `1.292418...` (degree 40), `1.292900...` (degree 46) are `zⁿ R(z + 1/z)` for the trace polynomials `traceR44`, `traceR40`, `traceR46` (written as `Σ r_k z^(n-k) (z² + 1)^k`). |

`SalemLean/Circulant.lean` also contains `CirculantStatement`: Theorem 17 of the third preprint (circulant
polynomials with at most eight terms have `q ≤ 30` and a Salem number at least Lehmer's number) written as a
proposition. It is a definition: the proof (Minkowski's theorem and an exact enumeration of 393 polynomials) is in
the preprint and is not formalized. `CirculantQuestion` is the same statement without the bound on the number of terms; it was an open question on 12 December 2026 and is answered positively by the fourth preprint (for polynomials without positive coefficient, which is the case of `CirculantQuestion`).

`SalemLean/Unsigned.lean` contains `UnsignedStatement`: Theorem 1 of the fourth preprint (every circulant polynomial
without positive coefficient, with integer weights of any size and any number of terms, has its Salem number larger than
`203/200` and at least Lehmer's number) written as a proposition. It is a definition: the proof is in the preprint and is
not formalized as a whole. What Lean checks are the arithmetic steps listed in the table. The same file contains
`CirculantQuestionGeneral`: the question which remains open, for coefficients of any signs (some coefficient equal to
`+1`), written as a definition.

`SalemLean/Folding.lean` belongs to the fifth preprint, which writes the isometry of a pair as a word of
reflections along its axis and proves that deleting reflections never increases the Salem number; hence the Salem
number of a pair with exponent 2 is at least Lehmer's number when its "twist" is at most 32. Lean checks the
metric lemma behind the deletion of one or two reflections and the numerical inequalities; the theorems of that
preprint are not formalized.

`SalemLean/Words.lean` belongs to the seventh preprint (*Salem's construction with exponent two: the equation of a
word and families of mirrors*, 19 December 2026, [doi:10.5281/zenodo.25390906](https://doi.org/10.5281/zenodo.25390906),
https://github.com/elezior/salem-words), which gives an equation for the eigenvalues of such a word and reduces the
open question for the exponent 2 to one kind of finite configurations of roots (two orbits; version 2 of that preprint). Lean checks the algebraic step of
the equation, the form of the equation for two orbits and the numerical inequalities; the theorems of that preprint
are not formalized.

`SalemLean/ExponentTwo.lean` belongs to the eighth preprint (*Salem's construction with exponent at least two does
not go below Lehmer's number*, 22 December 2026, [doi:10.5281/zenodo.25512688](https://doi.org/10.5281/zenodo.25512688),
https://github.com/elezior/salem-exponent-two), which proves the statement on two orbits left open by the seventh
preprint and deduces that Salem's construction with an exponent at least 2 never gives a number below Lehmer's
number. (That statement was first announced by S. Chen, doi:10.5281/zenodo.25412357, by a different argument; the
eighth preprint gives an independent proof.) Lean checks the numerical inequalities and the algebraic steps of
the proof of the theorem on two orbits. The file also contains `MainStatement`: the main theorem written as a
proposition. It is a definition: neither it nor the theorem on two orbits is formalized.

`SalemLean/ExponentOne.lean` belongs to the ninth preprint (*Salem's construction with exponent one: reflections
hidden in the lattice of a pair*, 22 December 2026, [doi:10.5281/zenodo.25514173](https://doi.org/10.5281/zenodo.25514173),
https://github.com/elezior/salem-exponent-one). Lean checks the identity of the family of Example 8 of that
preprint and the relation between three Salem polynomials and their trace polynomials. The file also contains
two **open questions** written as propositions; they are definitions, neither proved nor disproved:

- `LevelTwoQuestion`: for a Pisot polynomial `P` with `P(0) = ±1`, is every real root `σ > 1` of
  `z P + P(0) P^*` at least Lehmer's number? (The exponent 1 with a unit Pisot polynomial; for the exponents at
  least 2 the answer is yes by the preprints quoted above; for the exponent 1 without restriction on `P(0)` the
  question is Lehmer's problem for Salem numbers. By `family_identity` the bound would be attained.)
- `MirrorQuestion`: does one of the three Salem numbers above carry a probability measure with integral
  moments, that is, is there a finite set `J` and a monic integer polynomial `h` of degree `deg p - 1` with
  `h(y) p'(y) > 0` at every root `y` of `p = R ∏_{j ∈ J} Ψ_j`, where `Ψ_j` is the minimal polynomial of
  `2 cos(2π/j)`? (By the preprint such a measure is the same thing as a lattice in which the axis of an isometry
  with this Salem number crosses the mirror of a root; a search with all the `Ψ_j` of degree at most 3 finds
  none.)

## The theorem on exponents at least three: stated, not proved, in Lean

The second preprint proves: *for the minimal polynomial `P` of a Pisot number and every `m ≥ 3`, every real root
`> 1` of `X^m P + P*` or of `X^m P - P*` is at least Lehmer's number `1.17628...`; the bound is attained for
exactly three pairs `(P, m)`.* This closes, for `m = 3`, the interval `(1, 1.1)` left open in D. W. Boyd's
computation of 1978.

`SalemLean/ExponentThree.lean` contains this theorem as a **formal statement**:

```lean
def ExponentThreeStatement : Prop :=
  ∀ P : ℤ[X], IsPisotPolynomial P → ∀ m : ℕ, 3 ≤ m → ∀ x : ℝ, 1 < x →
    (aeval x (X ^ m * P + P.reverse) = 0 ∨ aeval x (X ^ m * P - P.reverse) = 0) →
      ∀ r : ℝ, aeval r lehmer = 0 → r ≤ x
```

It is a definition, not a theorem of this repository: **its proof is in the preprint and is not formalized as a
whole.** What Lean checks is listed in the table:

- **Exponents `m ≥ 9`, from Siegel's theorem** (`exponent_ge_nine_of_siegel` in `LargeExponents.lean`). The
  statement above with `9 ≤ m` in place of `3 ≤ m` is proved under one hypothesis, `SiegelStatement`: every Pisot
  number is at least the real root `1.3247...` of `X^3 - X - 1` (C. L. Siegel, Duke Math. J. 11 (1944)), a
  classical theorem which is not in Mathlib. The proof combines it with Boyd's inequality
  (`salem_construction_bound'`); this is Boyd's argument for large exponents, and `9` is the least exponent for
  which Siegel's theorem alone suffices (for `m = 8` the bound is attained).
- The three pairs for which the bound is attained, so that the statement cannot be improved.
- The identity of the preprint (Lemma 9 there) for the polynomials met along the expansion of
  `1 / (1 - X - X^2)`, with its consequence.

Not formalized: the exponents `3 ≤ m ≤ 8`. The exponents `5 ≤ m ≤ 8` would follow in the same way from the
classical list of the Pisot numbers below `1.54` (Siegel; Dufresnoy and Pisot, 1955). The exponents `4` and `3`
need the theory of Dufresnoy and Pisot and the lemmas of Boyd (1978) used in the preprint, with its exhaustive
search; the exponent `3` is the new part of the preprint. Not proved in Lean either: Siegel's theorem itself, and
that the three polynomials `P` above are Pisot polynomials.

The first inequality is a necessary condition in Salem's construction: a Salem number `τ` can only be produced,
with an exponent `m ≥ 2`, from Pisot numbers `θ ≤ τ + 1 + 1/τ`, and from boundedly many exponents. A numerical
consequence, not formalized here: for `τ ≤ 1.3` it gives `m ≤ 12`, since every Pisot number is at least
`1.3247...` (Siegel) and `(τ^14 - 1) / (τ^13 - τ) < 1.3239` on `(1, 1.3]`.

This inequality is due to D. W. Boyd: it is quoted in *Pisot and Salem numbers in intervals of the real line*,
Math. Comp. 32 (1978), p. 1255, from his *Small Salem numbers*, Duke Math. J. 44 (1977), p. 322. This repository
contributes its formal proof; no mathematical novelty is claimed for the inequality.

All theorems depend only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

## How to check

```
lake exe cache get
lake build
```

The files were checked with Lean `v4.33.1` and Mathlib at commit
`0df444a360eaa60ab8c11dca51a86af692955474` (see `lean-toolchain` and `lakefile.toml`).

## Notes

- `SalemNotPerron.lean`: the counterexample was obtained on 28 November 2026 and published by Timothy Alec Salem
  in a remark of the preprint (30 November 2026). A formal proof of a slightly different formulation, obtained
  independently, was accepted on lefttosolve.com on 5 December 2026.
- These files are formalizations of elementary statements. The main theorems of the preprints (finiteness,
  gap at 1 and limit points at every level; the bound for exponents at least three) are not formalized.

## Licence

Copyright 2026 Timothy Alec Salem. Apache 2.0, as Mathlib. Citation data: `CITATION.cff` (the "Cite this
repository" button on GitHub).
