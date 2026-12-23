# catalan-digit

**The Catalan numbers as a single base $4^{n+1}$ digit** — a formula for [OEIS A000108](https://oeis.org/A000108), with a written proof and a formalization in Lean 4. The same method also gives a formula for the central binomial coefficients ([OEIS A000984](https://oeis.org/A000984)); see [Generalization](#generalization).

[日本語](README.ja.md)

```math
C_n \;=\; \left\lceil \frac{4^{(n+1)(2n+1)}\,\bigl(4^{n+1}-2\bigr)}{\bigl(4^{n+1}-1\bigr)^{n+2}} \right\rceil \bmod 4^{n+1} \qquad (n \ge 0)
```

In OEIS notation:

    a(n) = ceiling(4^((n+1)*(2*n+1)) * (4^(n+1)-2) / (4^(n+1)-1)^(n+2)) mod 4^(n+1)

Here $C_n = \binom{2n}{n}/(n+1)$. The formula uses a fixed number of elementary operations: no factorial, no sum, no recurrence.

## Why it works

Expand $(1-2x)/(1-x)^{n+2}$ as a power series. The coefficients of $x^0, \dots, x^n$ are row $n$ of Catalan's triangle ([A009766](https://oeis.org/A009766)), and the coefficient of $x^n$ is $C_n$. Substituting $x = 1/B$ with $B = 4^{n+1}$ lines these coefficients up as base $B$ digits. The next term is zero, and the terms after it are negative and add up to more than $-1$, so taking the ceiling removes them, and $C_n$ is the last digit.

Example ($n = 3$, $B = 256$): the value inside the ceiling is $16975108.9997\ldots$, and $16975109 = 1\cdot 256^3 + 3\cdot 256^2 + 5\cdot 256 + 5$. The digits $1, 3, 5, 5$ are row 3 of Catalan's triangle, and the last one is $C_3 = 5$.

## Generalization

The base $4^{n+1}$ is not special. For an integer $B \ge 3$, apart from the single case $(n, B) = (2, 3)$,

```math
C_n = \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil \bmod B \qquad\Longleftrightarrow\qquad C_n < B .
```

So the smallest base is $C_n + 1$ for $n \ge 3$, and a base $b(n) \ge 3$ given by an expression in $n$ works exactly when it is larger than $C_n$ (apart from the case above). In particular the smaller base $B = 4^n$ works for every $n \ge 1$:

    a(n) = ceiling(4^(n*(2*n+1)) * (4^n-2) / (4^n-1)^(n+2)) mod 4^n

Whenever the formula holds, all the base $B$ digits of the integer obtained by the ceiling are row $n$ of Catalan's triangle, not only the last one.

The same method, with a floor in place of the ceiling, gives a formula for the central binomial coefficients ([OEIS A000984](https://oeis.org/A000984)):

```math
\binom{2n}{n} = \left\lfloor \frac{4^{(n+1)(2n+1)}}{\bigl(4^{n+1}-1\bigr)^{n+1}} \right\rfloor \bmod 4^{n+1} \qquad (n \ge 0).
```

With a base $B \ge 2$ in place of $4^{n+1}$, this formula holds exactly when $B \ge \binom{2n+1}{n} + 2$, and then the base $B$ digits of the integer obtained by the floor are $\binom{n+k}{k}$ for $k = 0, \dots, n$.

## Contents

| | English | 日本語 |
| --- | --- | --- |
| Paper | [paper/paper.pdf](paper/paper.pdf) ([LaTeX source](paper/paper.tex)) | |
| Proof | [docs/proof.md](docs/proof.md) · [PDF](docs/proof.pdf) | [docs/proof.ja.md](docs/proof.ja.md) · [PDF](docs/proof.ja.pdf) |
| Background, theory, applications | [docs/background.md](docs/background.md) | [docs/background.ja.md](docs/background.ja.md) |
| Lean 4 formalization | [lean/CatalanDigit.lean](lean/CatalanDigit.lean) | |

- OEIS: the formula for the Catalan numbers is listed in the Formula section of [A000108](https://oeis.org/A000108) (added in December 2026).
- Every step of the written proof links to the corresponding lines of the Lean file.

## Lean

[lean/CatalanDigit.lean](lean/CatalanDigit.lean) proves the following theorems (Lean 4.36.0, Mathlib v4.36.0):

| Theorem | Statement |
| --- | --- |
| `catalan_eq_ceil_mod` | the formula at the top of this page (base $4^{n+1}$), for all $n \ge 0$ |
| `catalan_eq_ceil_mod_iff` | for $B \ge 3$ and $(n, B) \ne (2, 3)$: the formula with base $B$ holds if and only if $C_n < B$ |
| `catalan_eq_ceil_mod_four_pow` | the base $4^n$, for all $n \ge 1$ |
| `ceil_digit` | for every base $B \ge 3$ with $C_n < B$ and $(n, B) \ne (2, 3)$, all the base $B$ digits of the integer obtained by the ceiling are row $n$ of Catalan's triangle |
| `catalan_triangle_digit` | the same for the base $4^{n+1}$ |
| `centralBinom_eq_floor_mod` | the formula for $\binom{2n}{n}$ with base $4^{n+1}$, for all $n \ge 0$ |
| `centralBinom_eq_floor_mod_iff` | for $B \ge 2$: the formula for $\binom{2n}{n}$ with base $B$ holds if and only if $B \ge \binom{2n+1}{n} + 2$ |
| `floor_digit` | for every base $B \ge \binom{2n+1}{n} + 2$, the base $B$ digits of the integer obtained by the floor are $\binom{n+k}{k}$, $k = 0, \dots, n$ |

```lean
theorem catalan_eq_ceil_mod (n : ℕ) :
    (catalan n : ℤ) =
      ⌈(4 : ℝ) ^ ((n + 1) * (2 * n + 1)) * (4 ^ (n + 1) - 2) / (4 ^ (n + 1) - 1) ^ (n + 2)⌉
        % 4 ^ (n + 1)
```

`catalan` is Mathlib's definition (by the recurrence $C_{n+1} = \sum_{i=0}^{n} C_i C_{n-i}$). There is no `sorry`; the only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

To check the proof:

```bash
cd lean
```

```bash
lake exe cache get
```

```bash
lake build
```

With [mise](https://mise.jdx.dev), `mise run lean:build` does the same, `mise run pdf` rebuilds the proof PDFs (this needs Chrome or Edge), and `mise run paper` rebuilds the paper.

## License

- Lean code and scripts: [Apache License 2.0](LICENSE)
- Documents (`README.md`, `README.ja.md`, `docs/`, `paper/`): [CC BY 4.0](LICENSE-CC-BY-4.0)

© 2026 Koya Iwamura
