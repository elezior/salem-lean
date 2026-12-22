import Mathlib
import SalemLean.ExponentTwo

/-!
# Salem's construction with exponent one: a family, and two open questions

Companion to the preprint: T. A. Salem, *Salem's construction with exponent one: reflections hidden in the
lattice of a pair* (version 3, 22 December 2026), doi:10.5281/zenodo.25514173,
https://github.com/elezior/salem-exponent-one.

For the minimal polynomial `P` of a Pisot number and an exponent `m ≥ 2`, the real roots larger than `1` of
`z^m P ± P^*` are at least Lehmer's number (S. Chen, doi:10.5281/zenodo.25412357, 19 December 2026; an
independent proof is in doi:10.5281/zenodo.25512688; both are preprints).  For `m = 1` one gets every Salem
number, and nothing of the kind is known.

## What this file contains

* `family_identity`: for the polynomials `P_k` of Example 8 of the preprint, written `P_k = z^n A + B` with
  `k = n + 10`, one has `z P_k - P_k^* = (z^(n+1) - 1) L`, where `L` is Lehmer's polynomial.  So the exponent one
  of `P_k` gives Lehmer's number.  The reciprocal polynomial `P_k^*` is written explicitly as
  `A^* + z^(n+2) B^*` (`famAstar`, `famBstar` are `A`, `B` with their coefficients in the reverse order).
* `family_const`: the constant term of `P_k` is `-1`.
* `LevelTwoQuestion`: **an open question**, as a proposition: if `P` is a Pisot polynomial with `P(0) = ±1`,
  is every real root `σ > 1` of `z P + P(0) P^*` at least Lehmer's number?  (In the terms of the preprints these
  are the pairs `(P, 1)` of level `2`.)  By `family_identity` the bound, if true, is attained.  This is a special
  case of Lehmer's conjecture for Salem numbers.  It is **not** proved here, and I do not know how to prove it.
* `salem44`, `salem40`, `salem46`: the minimal polynomials of three known Salem numbers below `13/10`
  (`1.285199...`, `1.292418...`, `1.292900...`), their trace polynomials `traceR44`, `traceR40`, `traceR46`, and
  the kernel-checked identities `trace44`, `trace40`, `trace46` which relate them.
* `IsStrictInterlacer`, `cycTrace`, `CarriesMeasure` and `MirrorQuestion`: **a second open question**.  A monic
  integer polynomial `h` of degree `deg p - 1` is a strict interlacer of `p` when `h(y) p'(y) > 0` at every real
  root `y` of `p`; for `p = R ∏_{j ∈ J} Ψ_j` (`R` the trace polynomial of a Salem number, `Ψ_j` the minimal
  polynomial of `2 cos(2π/j)`) this is the same thing as a probability measure with integral moments carried by
  the roots of `p`, that is (Corollary 19 and Theorem 24 of the preprint; the description by interlacers is in
  S. Chen's preprint) a lattice in which the axis of an isometry with this Salem number crosses the mirror of a
  root.  `MirrorQuestion` asks whether one of the three numbers above has such an interlacer for some finite set
  `J`.  A search with all the `Ψ_j` of degree at most `3` finds none (Section 9 of the preprint).  **Not** proved
  or disproved here.

Nothing else of the preprint is formalised.
-/

namespace SalemLean.ExponentOne

open Polynomial SalemLean.ExponentTwo

/-! ## The family of Example 8 -/

/-- `A = z^10 - 2z^8 - 3z^7 - 2z^6 - z^5 + z^3 + 2z^2 + 2z + 1`. -/
noncomputable def famA : ℤ[X] := X ^ 10 - 2 * X ^ 8 - 3 * X ^ 7 - 2 * X ^ 6 - X ^ 5 + X ^ 3 + 2 * X ^ 2 + 2 * X + 1

/-- `A^*`: the coefficients of `A` in the reverse order. -/
noncomputable def famAstar : ℤ[X] :=
  X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 + X ^ 7 - X ^ 5 - 2 * X ^ 4 - 3 * X ^ 3 - 2 * X ^ 2 + 1

/-- `B = (z^5 - 1)(z + 1)(z^2 + z + 1)`. -/
noncomputable def famB : ℤ[X] := (X ^ 5 - 1) * (X + 1) * (X ^ 2 + X + 1)

/-- `B^* = -B`: the coefficients of `B` in the reverse order. -/
noncomputable def famBstar : ℤ[X] := -((X ^ 5 - 1) * (X + 1) * (X ^ 2 + X + 1))

/-- `A - z B^* = L`. -/
theorem fam_first : famA - X * famBstar = lehmerPoly := by
  unfold famA famBstar lehmerPoly
  ring

/-- `z B - A^* = -L`. -/
theorem fam_second : X * famB - famAstar = -lehmerPoly := by
  unfold famB famAstar lehmerPoly
  ring

/-- For `P = z^n A + B` (the polynomial `P_k` of Example 8, `k = n + 10`), with `P^* = A^* + z^(n+2) B^*`:
`z P - P^* = (z^(n+1) - 1) L`. -/
theorem family_identity (n : ℕ) :
    X * (X ^ n * famA + famB) - (famAstar + X ^ (n + 2) * famBstar) = (X ^ (n + 1) - 1) * lehmerPoly := by
  have h1 := fam_first
  have h2 := fam_second
  calc X * (X ^ n * famA + famB) - (famAstar + X ^ (n + 2) * famBstar)
      = X ^ (n + 1) * (famA - X * famBstar) + (X * famB - famAstar) := by ring
    _ = (X ^ (n + 1) - 1) * lehmerPoly := by rw [h1, h2]; ring

/-- The constant term of `P = z^n A + B` is `-1` when `n ≥ 1`. -/
theorem family_const (n : ℕ) (hn : 1 ≤ n) : (X ^ n * famA + famB : ℤ[X]).coeff 0 = -1 := by
  have h : n ≠ 0 := by omega
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [famA, famB, h]

/-! ## The open question at level two -/

/-- **Open question.**  For a Pisot polynomial `P` with `P(0) = ±1`, every real root `σ > 1` of
`z P + P(0) P^*` is at least every real root of Lehmer's polynomial (that is, at least Lehmer's number).
Here `P^* = P.reverse`.  This is a definition: the statement is **not** proved in Lean, and it is not known
whether it is true. -/
def LevelTwoQuestion : Prop :=
  ∀ (P : ℤ[X]) (θ : ℝ), IsPisotPolynomial P θ → (P.coeff 0 = 1 ∨ P.coeff 0 = -1) →
    ∀ σ : ℝ, 1 < σ → aeval σ (X * P + C (P.coeff 0) * P.reverse) = 0 →
      ∀ lam : ℝ, aeval lam lehmerPoly = 0 → lam ≤ σ

/-! ## Three Salem numbers and the question of the mirrors -/

/-- The minimal polynomial of the Salem number `1.28519917920...` (degree 44). -/
noncomputable def salem44 : ℤ[X] :=
    X ^ 44 - X ^ 43 - X ^ 37 - X ^ 33 + X ^ 25 + X ^ 22 + X ^ 19 - X ^ 11 - X ^ 7 - X + 1

/-- Its trace polynomial `R`: `salem44 = z^22 R(z + 1/z)` (see `trace44`). -/
noncomputable def traceR44 : ℤ[X] :=
    X ^ 22 - X ^ 21 - 22 * X ^ 20 + 21 * X ^ 19 + 209 * X ^ 18 - 189 * X ^ 17 - 1122 * X ^ 16 + 951 * X ^ 15 +
      3740 * X ^ 14 - 2925 * X ^ 13 - 8008 * X ^ 12 + 5642 * X ^ 11 + 11011 * X ^ 10 - 6721 * X ^ 9 - 9438 * X
      ^ 8 + 4654 * X ^ 7 + 4719 * X ^ 6 - 1624 * X ^ 5 - 1210 * X ^ 4 + 191 * X ^ 3 + 121 * X ^ 2 + 2 * X - 1

set_option maxHeartbeats 4000000 in
/-- `salem44 = Σ_k r_k z^(22-k) (z^2+1)^k`, where the `r_k` are the coefficients of `traceR44`: this is
`z^22 R(z + 1/z)` written without division. -/
theorem trace44 :
    salem44 =
      (X ^ 2 + 1) ^ 22 - X * (X ^ 2 + 1) ^ 21 - 22 * X ^ 2 * (X ^ 2 + 1) ^ 20 + 21 * X ^ 3 * (X ^ 2 + 1) ^ 19 +
        209 * X ^ 4 * (X ^ 2 + 1) ^ 18 - 189 * X ^ 5 * (X ^ 2 + 1) ^ 17 - 1122 * X ^ 6 * (X ^ 2 + 1) ^ 16 + 951
        * X ^ 7 * (X ^ 2 + 1) ^ 15 + 3740 * X ^ 8 * (X ^ 2 + 1) ^ 14 - 2925 * X ^ 9 * (X ^ 2 + 1) ^ 13 - 8008 *
        X ^ 10 * (X ^ 2 + 1) ^ 12 + 5642 * X ^ 11 * (X ^ 2 + 1) ^ 11 + 11011 * X ^ 12 * (X ^ 2 + 1) ^ 10 - 6721
        * X ^ 13 * (X ^ 2 + 1) ^ 9 - 9438 * X ^ 14 * (X ^ 2 + 1) ^ 8 + 4654 * X ^ 15 * (X ^ 2 + 1) ^ 7 + 4719 *
        X ^ 16 * (X ^ 2 + 1) ^ 6 - 1624 * X ^ 17 * (X ^ 2 + 1) ^ 5 - 1210 * X ^ 18 * (X ^ 2 + 1) ^ 4 + 191 * X
        ^ 19 * (X ^ 2 + 1) ^ 3 + 121 * X ^ 20 * (X ^ 2 + 1) ^ 2 + 2 * X ^ 21 * (X ^ 2 + 1) - X ^ 22 := by
  unfold salem44
  ring

/-- The minimal polynomial of the Salem number `1.29241865758...` (degree 40). -/
noncomputable def salem40 : ℤ[X] :=
    X ^ 40 - X ^ 37 - X ^ 35 - X ^ 33 - X ^ 31 - X ^ 29 + X ^ 26 + X ^ 24 + X ^ 22 + X ^ 20 + X ^ 18 + X ^ 16 +
      X ^ 14 - X ^ 11 - X ^ 9 - X ^ 7 - X ^ 5 - X ^ 3 + 1

/-- Its trace polynomial `R`: `salem40 = z^20 R(z + 1/z)` (see `trace40`). -/
noncomputable def traceR40 : ℤ[X] :=
    X ^ 20 - 20 * X ^ 18 - X ^ 17 + 170 * X ^ 16 + 16 * X ^ 15 - 800 * X ^ 14 - 105 * X ^ 13 + 2275 * X ^ 12 +
      364 * X ^ 11 - 4004 * X ^ 10 - 715 * X ^ 9 + 4290 * X ^ 8 + 793 * X ^ 7 - 2639 * X ^ 6 - 468 * X ^ 5 +
      820 * X ^ 4 + 130 * X ^ 3 - 94 * X ^ 2 - 13 * X + 1

set_option maxHeartbeats 4000000 in
/-- `salem40 = Σ_k r_k z^(20-k) (z^2+1)^k`, where the `r_k` are the coefficients of `traceR40`: this is
`z^20 R(z + 1/z)` written without division. -/
theorem trace40 :
    salem40 =
      (X ^ 2 + 1) ^ 20 - 20 * X ^ 2 * (X ^ 2 + 1) ^ 18 - X ^ 3 * (X ^ 2 + 1) ^ 17 + 170 * X ^ 4 * (X ^ 2 + 1) ^
        16 + 16 * X ^ 5 * (X ^ 2 + 1) ^ 15 - 800 * X ^ 6 * (X ^ 2 + 1) ^ 14 - 105 * X ^ 7 * (X ^ 2 + 1) ^ 13 +
        2275 * X ^ 8 * (X ^ 2 + 1) ^ 12 + 364 * X ^ 9 * (X ^ 2 + 1) ^ 11 - 4004 * X ^ 10 * (X ^ 2 + 1) ^ 10 -
        715 * X ^ 11 * (X ^ 2 + 1) ^ 9 + 4290 * X ^ 12 * (X ^ 2 + 1) ^ 8 + 793 * X ^ 13 * (X ^ 2 + 1) ^ 7 -
        2639 * X ^ 14 * (X ^ 2 + 1) ^ 6 - 468 * X ^ 15 * (X ^ 2 + 1) ^ 5 + 820 * X ^ 16 * (X ^ 2 + 1) ^ 4 + 130
        * X ^ 17 * (X ^ 2 + 1) ^ 3 - 94 * X ^ 18 * (X ^ 2 + 1) ^ 2 - 13 * X ^ 19 * (X ^ 2 + 1) + X ^ 20 := by
  unfold salem40
  ring

/-- The minimal polynomial of the Salem number `1.29290072178...` (degree 46). -/
noncomputable def salem46 : ℤ[X] :=
    X ^ 46 - X ^ 42 - X ^ 41 - X ^ 40 - X ^ 39 + X ^ 25 + X ^ 24 + X ^ 23 + X ^ 22 + X ^ 21 - X ^ 7 - X ^ 6 - X
      ^ 5 - X ^ 4 + 1

/-- Its trace polynomial `R`: `salem46 = z^23 R(z + 1/z)` (see `trace46`). -/
noncomputable def traceR46 : ℤ[X] :=
    X ^ 23 - 23 * X ^ 21 + 229 * X ^ 19 - X ^ 18 - 1293 * X ^ 17 + 17 * X ^ 16 + 4557 * X ^ 15 - 119 * X ^ 14 -
      10402 * X ^ 13 + 442 * X ^ 12 + 15457 * X ^ 11 - 935 * X ^ 10 - 14663 * X ^ 9 + 1122 * X ^ 8 + 8481 * X ^
      7 - 714 * X ^ 6 - 2749 * X ^ 5 + 204 * X ^ 4 + 425 * X ^ 3 - 16 * X ^ 2 - 20 * X - 1

set_option maxHeartbeats 4000000 in
/-- `salem46 = Σ_k r_k z^(23-k) (z^2+1)^k`, where the `r_k` are the coefficients of `traceR46`: this is
`z^23 R(z + 1/z)` written without division. -/
theorem trace46 :
    salem46 =
      (X ^ 2 + 1) ^ 23 - 23 * X ^ 2 * (X ^ 2 + 1) ^ 21 + 229 * X ^ 4 * (X ^ 2 + 1) ^ 19 - X ^ 5 * (X ^ 2 + 1) ^
        18 - 1293 * X ^ 6 * (X ^ 2 + 1) ^ 17 + 17 * X ^ 7 * (X ^ 2 + 1) ^ 16 + 4557 * X ^ 8 * (X ^ 2 + 1) ^ 15
        - 119 * X ^ 9 * (X ^ 2 + 1) ^ 14 - 10402 * X ^ 10 * (X ^ 2 + 1) ^ 13 + 442 * X ^ 11 * (X ^ 2 + 1) ^ 12
        + 15457 * X ^ 12 * (X ^ 2 + 1) ^ 11 - 935 * X ^ 13 * (X ^ 2 + 1) ^ 10 - 14663 * X ^ 14 * (X ^ 2 + 1) ^
        9 + 1122 * X ^ 15 * (X ^ 2 + 1) ^ 8 + 8481 * X ^ 16 * (X ^ 2 + 1) ^ 7 - 714 * X ^ 17 * (X ^ 2 + 1) ^ 6
        - 2749 * X ^ 18 * (X ^ 2 + 1) ^ 5 + 204 * X ^ 19 * (X ^ 2 + 1) ^ 4 + 425 * X ^ 20 * (X ^ 2 + 1) ^ 3 -
        16 * X ^ 21 * (X ^ 2 + 1) ^ 2 - 20 * X ^ 22 * (X ^ 2 + 1) - X ^ 23 := by
  unfold salem46
  ring

/-- `h` is a strict interlacer of `p`: monic, of degree `deg p - 1`, and `h(y) p'(y) > 0` at every real root `y`
of `p`.  When the roots of `p` are real and simple, this says that the roots of `h` separate those of `p`, and
that `h/p = Σ w_y/(Y - y)` with weights `w_y = h(y)/p'(y) > 0` of sum `1`. -/
def IsStrictInterlacer (h p : ℤ[X]) : Prop :=
  h.Monic ∧ h.natDegree + 1 = p.natDegree ∧
    ∀ y : ℝ, aeval y p = 0 → 0 < aeval y h * aeval y (derivative p)

/-- `Ψ_j`: the minimal polynomial over `ℤ` of `2 cos(2π/j)` (`Ψ_1 = Y - 2`, `Ψ_2 = Y + 2`, `Ψ_3 = Y + 1`, ...). -/
noncomputable def cycTrace (j : ℕ) : ℤ[X] := minpoly ℤ (2 * Real.cos (2 * Real.pi / (j : ℝ)))

/-- The polynomial `R` carries a measure: for some finite set `J` of positive integers, `R ∏_{j ∈ J} Ψ_j` has a
strict interlacer. -/
def CarriesMeasure (R : ℤ[X]) : Prop :=
  ∃ J : Finset ℕ, (∀ j ∈ J, 1 ≤ j) ∧ ∃ h : ℤ[X], IsStrictInterlacer h (R * ∏ j ∈ J, cycTrace j)

/-- **Open question.**  Does one of the three Salem numbers `1.285199...` (degree 44), `1.292418...`
(degree 40), `1.292900...` (degree 46) carry a measure?  This is a definition: the statement is **not** proved
or disproved in Lean, and it is not known whether it is true. -/
def MirrorQuestion : Prop :=
  CarriesMeasure traceR44 ∨ CarriesMeasure traceR40 ∨ CarriesMeasure traceR46

end SalemLean.ExponentOne
