# SalemLean

Statements about Salem numbers and Salem's construction, checked by the Lean 4 proof assistant with Mathlib.

Author: Timothy Alec Salem. Written with the assistance of the AI system Claude (Anthropic).
Companion to the preprint *Salem's construction at a bounded level: limit points and the gap at 1*,
doi:[10.5281/zenodo.24662277](https://doi.org/10.5281/zenodo.24662277).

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
- These files are formalizations of elementary statements. The main theorems of the preprint (finiteness, gap at 1
  and limit points at every level) are not formalized.

## Licence

Apache 2.0, as Mathlib.
