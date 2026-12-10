# palomar-abc-reductions

Two reductions of the abc inequality, proved in Lean 4 with Mathlib, for the explicit statement
`AbcInequalityRationals.Statement` of Levent Alpöge's file `AbcInequalityRationals.lean`:

> for every `n ≥ 0` and all coprime positive integers `a`, `b` with `c = a + b`,
> `c ≤ T(3, 12n + 90) · rad(abc)^(1 + 1/(n+1))`, where `T(0, x) = x`, `T(h+1, x) = 2^T(h, x)`.

The paper is `paper/abc_reductions.pdf`, doi:[10.5281/zenodo.25063551](https://doi.org/10.5281/zenodo.25063551).
The sources at tag `v1.0` are archived as doi:[10.5281/zenodo.25063877](https://doi.org/10.5281/zenodo.25063877).

## What is proved

Write `rad(m)` for the product of the primes dividing `m` and `w(c) = c / rad(c)` (the wild index).

1. **Wild index** (`WildForm.statement_iff_wild`). `AbcInequalityRationals.Statement` holds if and
   only if `w(a + b) ≤ T(3, 12n + 90) · rad(ab)^(1 + 1/(n+1)) · rad(a + b)^(1/(n+1))` for every `n`
   and all coprime positive `a`, `b`. The same equivalence holds for every exponent and constant
   (`WildForm.wildFormAt_iff`).
2. **Relation lattice** (`WildForm.wildIndex_dvd_det`). Let `c` be odd, `x_1, …, x_t ≥ 2` prime to
   `c`, and `M` an integer `t × t` matrix with `det M ≠ 0` whose rows are multiplicative relations
   up to sign among the `x_j` modulo `c`. If for every prime `p ∣ c` some `x_j` has
   `v_p(x_j^(p-1) - 1) = 1`, then `w(c)` divides `det M`.
3. **Descent** (`Descent.abc_of_descent_alone`, `Descent.abc_sqrt_of_descent_alone`). For a coprime
   triple `a + b = c` put `h = log c`, `r = log rad(abc)`. `Descent.DescentAt e` says: every coprime
   triple has a companion triple with `r' ≤ 2r - h + e` and `h' ≥ r - e`. Assuming `DescentAt e`:
   - `c ≤ e^e · e^(3en) · rad(abc)^(1 + 1/(n+1))` for every `n`;
   - `log c - log rad(abc) ≤ 2 √(3e · log rad(abc)) + e` when `e > 0`.
4. **Weak descent** (`Descent.weak_descent_induction`). For real functions `h`, `r` on a set and a
   self-map `D` with `h - r ≤ r + C`, `r ∘ D ≤ r - θ(h - r) + e` and
   `(h - r) ∘ D ≥ (h - r) - e`, where `θ > 0`: `h - r ≤ r / (1 + nθ) + C + 2en` for every `n`.

Also in `Solution.lean`: `AbcLattice.fermat_baseline`
(`v_p(g^m + 1) = v_p(g^(p-1) - 1) + v_p(m)` for an odd prime `p ∣ g^m + 1`),
`AbcLattice.dvd_rad_mul_det`, `AbcLattice.le_rad_mul_det`,
`AbcLattice.dvd_rad_mul_wieferich_mul_det`, `Descent.slope_two_of_descent`, and
`Descent.doubling` (`a² + b(2a + b) = c²` is a coprime triple with radical at most
`rad(abc)(2a + b)`).

Every theorem depends only on the axioms `propext`, `Classical.choice`, `Quot.sound`.

## What is not proved

`AbcInequalityRationals.Statement`, the wild-index bound of item 1 and `Descent.DescentAt e` are
hypotheses or sides of an equivalence here. None of them is proved in this repository.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | Definitions and the five main statements, with proof `sorry`. Statement file for the Palomar registry's Comparator. |
| `Solution.lean` | The same definitions and statements, with proofs. |
| `Verify.lean` | Prints the axioms of fifteen theorems. |
| `comparator.json` | Comparator configuration. |
| `formalization.yaml` | Metadata in the `formalization.yaml` v0.4 format. |
| `paper/` | The paper, source and PDF. |
| `computation/` | `companions.py` lists the coprime triples with `rad(abc) < c ≤ 200000` (output `hits_200000.json`); `check_paper_numbers.py` recomputes the numbers quoted in the paper. Not formalized. |
| `verification/` | Build log and axiom printout. |

The namespace `AbcInequalityRationals` in both Lean files is the text of Alpöge's file
(sha256 `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`) without its
`import Mathlib` line and without its last declaration `theorem statement : Statement := sorry`.
See `NOTICE`.

## Build

Lean `v4.35.0` and Mathlib `v4.35.0`; no other dependency.

```bash
lake exe cache get
lake build
```

## Authorship

James Campbell Ross Stuart Kerr (GitHub: QuantQJ). The Lean development and the paper were prepared
with the assistance of AI systems; every formal statement is checked by the Lean kernel.
Licence: Apache-2.0 (`LICENSE`, `NOTICE`).

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/palomar-abc-reductions/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.
