# A digit formula for the Catalan numbers: proof

[日本語版](proof.ja.md) · [PDF](proof.pdf) · [Background](background.md) · [Lean source](../lean/CatalanDigit.lean)

This is a written-out version of the proof formalized in Lean 4 + Mathlib ([`CatalanDigit.lean`](../lean/CatalanDigit.lean)). Each step ends with a link to the corresponding lines of the Lean file.

- [Theorem](#theorem)
- [Examples](#examples)
- [1. Coefficients](#1-coefficients)
- [2. Series expansion](#2-series-expansion)
- [3. Bounding the tail](#3-bounding-the-tail)
- [4. Ceiling and remainder](#4-ceiling-and-remainder)
- [5. The exact condition on the base](#5-the-exact-condition-on-the-base)
- [6. The bases 4ⁿ⁺¹ and 4ⁿ](#6-the-bases-4n1-and-4n)
- [7. The central binomial coefficients](#7-the-central-binomial-coefficients)
- [Correspondence with Lean](#correspondence-with-lean)

## Theorem

> **Theorem 1.** For every integer $n \ge 0$, put $B = 4^{n+1}$. Then
>
> ```math
> C_n \;=\; \left\lceil \frac{4^{(n+1)(2n+1)}\,\bigl(4^{n+1}-2\bigr)}{\bigl(4^{n+1}-1\bigr)^{n+2}} \right\rceil \bmod 4^{n+1}
> \;=\; \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil \bmod B ,
> ```
>
> where $C_n = \binom{2n}{n}/(n+1)$ is the $n$-th Catalan number ([OEIS A000108](https://oeis.org/A000108)).
>
> Lean: [`catalan_eq_ceil_mod`](../lean/CatalanDigit.lean#L381-L392)

**The idea.** Expand $(1-2x)/(1-x)^{n+2} = \sum_{k \ge 0} d_k x^k$ as a power series, substitute $x = 1/B$ and multiply by $B^n$:

```math
\frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} = \sum_{k=0}^{\infty} d_k B^{\,n-k} .
```

The terms with $k \le n$ form an integer whose last base $B$ digit is $d_n = C_n$. The coefficient $d_{n+1}$ is zero, and the remaining coefficients are negative, with absolute values that grow by a factor of at most $4$ at each step (Lemma 1.5). So the terms with $k > n$ add up to a number in $(-1, 0]$, and taking the ceiling removes them.

The base $4^{n+1}$ is not special. Sections 1–4 prove the formula for a general base $B$ under a condition on the tail, and Section 5 turns this into an exact statement:

> **Theorem 2 (exact condition on the base).** Let $n \ge 0$ and let $B \ge 3$ be an integer, with $(n, B) \ne (2, 3)$. Then
>
> ```math
> C_n = \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil \bmod B \qquad\Longleftrightarrow\qquad C_n < B .
> ```
>
> For $(n, B) = (2, 3)$ the formula fails, although $C_2 = 2 < 3$.
>
> Lean: [`catalan_eq_ceil_mod_iff`](../lean/CatalanDigit.lean#L336-L368), [`catalan_ne_ceil_mod_two_three`](../lean/CatalanDigit.lean#L370-L377)

So the smallest base is $C_n + 1$ for $n \ge 3$ (and $3, 3, 4$ for $n = 0, 1, 2$). Theorem 1 is the case $B = 4^{n+1}$, and the base $4^n$ also works for $n \ge 1$ (Corollary 3 in Section 6).

The method is not limited to the Catalan numbers. Section 7 applies it to the central binomial coefficients ([OEIS A000984](https://oeis.org/A000984)) and proves

```math
\binom{2n}{n} = \left\lfloor \frac{4^{(n+1)(2n+1)}}{\bigl(4^{n+1}-1\bigr)^{n+1}} \right\rfloor \bmod 4^{n+1} \qquad (n \ge 0),
```

again with the exact condition on the base (Theorem 4).

**How the proof is organized.**

- Section 1 collects the facts about the coefficients $d_k$ and about the Catalan numbers.
- Section 2 writes the value inside the ceiling as an integer $N$ plus a tail $T$, and Section 3 bounds the tail.
- Section 4 deduces the formula under a condition on the tail (Proposition 5).
- Section 5 proves Theorem 2, and Section 6 proves Theorem 1, Corollary 3 and the statement about all the digits (Proposition 6).
- Section 7 proves Theorem 4 and the corresponding statement about all the digits (Proposition 7).

Throughout, $n$ and $B$ are integers, and $\binom{a}{b} = 0$ when $b < 0$.

## Examples

For $n = 2$ and $B = 64$,

```math
V = \frac{64^{5}\cdot 62}{63^{4}} = 4225.99872\ldots,\qquad \lceil V\rceil = 4226 = 1\cdot 64^2 + 2\cdot 64 + \mathbf{2},
```

so $4226 \bmod 64 = 2 = C_2$. The base-64 digits 1, 2, 2 are exactly the coefficients $d_0, d_1, d_2$ defined below.

| $n$ | $B$ | $V$ | base $B$ digits of $\lceil V\rceil$ | $\lceil V\rceil \bmod B$ | $C_n$ |
| --- | --- | --- | --- | --- | --- |
| 0 | 4 | 0.888… | 1 | 1 | 1 |
| 1 | 16 | 16.9908… | 1, 1 | 1 | 1 |
| 2 | 64 | 4225.9987… | 1, 2, 2 | 2 | 2 |
| 3 | 256 | 16975108.9997… | 1, 3, 5, 5 | 5 | 5 |

## 1. Coefficients

Fix $n$ and define

```math
c_m = \binom{m+n+1}{n+1},\qquad d_0 = c_0 = 1,\qquad d_{m+1} = c_{m+1} - 2c_m .
```

Here $c_m$ is the coefficient of $x^m$ in $1/(1-x)^{n+2}$, and $d_m$ is the coefficient of $x^m$ in $(1-2x)/(1-x)^{n+2}$ (see Section 2).

For example, for $n = 3$,

```math
(c_0, c_1, c_2, \dots) = (1, 5, 15, 35, 70, 126, 210, \dots), \qquad (d_0, d_1, d_2, \dots) = (1, 3, 5, 5, 0, -14, -42, \dots).
```

Here $d_3 = 5 = C_3$, $d_4 = 0$ and $d_5 = -14 = -C_4$. The lemmas below state what this example shows. Lemmas 1.1–1.3 describe the coefficients up to $d_{n+1}$, Lemmas 1.4 and 1.5 bound the coefficients after $d_{n+1}$, and Lemmas 1.6 and 1.7 are two facts about the Catalan numbers.

Lean: [`c`](../lean/CatalanDigit.lean#L43-L44), [`d`](../lean/CatalanDigit.lean#L46-L49)

### Lemma 1.1 (difference form)

```math
d_{m+1} = \binom{m+n+1}{n} - \binom{m+n+1}{n+1}.
```

*Proof.* By Pascal's rule, $c_{m+1} = \binom{m+n+2}{n+1} = \binom{m+n+1}{n} + \binom{m+n+1}{n+1}$, and $c_m = \binom{m+n+1}{n+1}$. Subtract $2c_m$. ∎

Lean: [`d_succ`](../lean/CatalanDigit.lean#L51-L59)

By the symmetry of the binomial coefficients, Lemma 1.1 can also be written as

```math
d_k = \binom{n+k}{k} - \binom{n+k}{k-1} \qquad (k \ge 0),
```

which for $k = 0$ is $d_0 = 1$. This is the formula for the entries of Catalan's triangle ([OEIS A009766](https://oeis.org/A009766)), which are also called ballot numbers. We call it the *ballot form* of $d_k$.

### Lemma 1.2 (the coefficient after the last digit vanishes)

```math
d_{n+1} = \binom{2n+1}{n} - \binom{2n+1}{n+1} = 0 .
```

*Proof.* Lemma 1.1 with $m = n$, and the symmetry $\binom{2n+1}{n} = \binom{2n+1}{n+1}$. ∎

Lean: [`d_n_succ`](../lean/CatalanDigit.lean#L61-L64)

### Lemma 1.3 (the last digit is the Catalan number)

```math
d_n = C_n .
```

*Proof.* If $n = 0$, then $d_0 = 1 = C_0$. If $n \ge 1$, Lemma 1.1 with $m = n-1$ gives

```math
d_n = \binom{2n}{n} - \binom{2n}{n+1}.
```

Since $(n+1)\binom{2n}{n+1} = n\binom{2n}{n}$, we get $(n+1)  d_n = (n+1)\binom{2n}{n} - n\binom{2n}{n} = \binom{2n}{n}$, that is, $d_n = \binom{2n}{n}/(n+1) = C_n$. ∎

Lean: [`d_n_eq_catalan`](../lean/CatalanDigit.lean#L145-L162)

### Lemma 1.4 (the tail coefficients are not positive)

For every $j \ge 0$, $d_{j+n+2} \le 0$.

*Proof.* Put $M = j + 2n + 2$. By Lemma 1.1 with $m = j + n + 1$, $d_{j+n+2} = \binom{M}{n} - \binom{M}{n+1}$. We have

```math
\binom{M}{n+1}(n+1) = \binom{M}{n}(M-n),\qquad M - n = j + n + 2 \ge n + 1 ,
```

so $\binom{M}{n}(n+1) \le \binom{M}{n+1}(n+1)$, hence $\binom{M}{n} \le \binom{M}{n+1}$. ∎

Lean: [`d_tail_nonpos`](../lean/CatalanDigit.lean#L66-L76)

### Lemma 1.5 (lower bound for the tail coefficients)

For every $j \ge 0$,

```math
d_{j+n+2} \;\ge\; -\,4^{j}\, C_{n+1} ,
```

with equality for $j = 0$, that is, $d_{n+2} = -C_{n+1}$.

*Proof.* Put $e_j = -d_{j+n+2} \ge 0$ and $A_j = \binom{j+2n+2}{n+1}$. With $M = j + 2n + 2$ as in Lemma 1.4, $\binom{M}{n}(j+n+2) = \binom{M}{n+1}(n+1)$, so

```math
(j+n+2)\, e_j = (j+n+2)\binom{M}{n+1} - (n+1)\binom{M}{n+1} = (j+1)\, A_j . \qquad (1)
```

Lean: [`d_tail_mul`](../lean/CatalanDigit.lean#L78-L88)

For $j = 0$ this reads $(n+2)  e_0 = \binom{2n+2}{n+1} = (n+2)  C_{n+1}$, so $e_0 = C_{n+1}$.

Next, $A_{j+1}  (j+n+2) = A_j  (j+2n+3)$. Together with (1) for $j$ and for $j+1$,

```math
\begin{aligned}
(j+n+2)(j+n+3)\, e_{j+1} &= (j+2)(j+2n+3)\, A_j \\
&\le 4(j+1)(j+n+3)\, A_j = 4\,(j+n+2)(j+n+3)\, e_j ,
\end{aligned}
```

because $j + 2 \le 2(j+1)$ and $j + 2n + 3 \le 2(j+n+3)$. Hence $e_{j+1} \le 4  e_j$, and by induction $e_j \le 4^j  C_{n+1}$. ∎

Lean: [`d_tail_step`](../lean/CatalanDigit.lean#L90-L119), [`d_tail_ge`](../lean/CatalanDigit.lean#L121-L143)

### Lemma 1.6 (size of the Catalan number)

```math
(n+1)\,C_n = \binom{2n}{n} \le 2^{2n} = 4^n .
```

In particular $C_n \le 4^n < 4^{n+1}$.

*Proof.* The equality is the definition of $C_n$. The inequality holds because $\binom{2n}{n}$ is one of the terms of $\sum_{j=0}^{2n} \binom{2n}{j} = 2^{2n}$. ∎

Lean: [`succ_mul_catalan_le`](../lean/CatalanDigit.lean#L164-L168)

### Lemma 1.7 (consecutive Catalan numbers)

```math
(n+2)\, C_{n+1} = 2(2n+1)\, C_n , \qquad\text{hence}\qquad C_n \le C_{n+1} \le 4\, C_n .
```

*Proof.* The equality follows from $(n+1)  C_n = \binom{2n}{n}$ and $(n+1)\binom{2n+2}{n+1} = 2(2n+1)\binom{2n}{n}$. The inequalities follow from $n + 2 \le 2(2n+1) \le 4(n+2)$. ∎

Lean: [`succ_succ_mul_catalan_succ`](../lean/CatalanDigit.lean#L170-L179), [`catalan_succ_le`](../lean/CatalanDigit.lean#L181-L185), [`catalan_le_succ`](../lean/CatalanDigit.lean#L187-L191)

## 2. Series expansion

For $0 \le r < 1$, the negative binomial series gives

```math
\sum_{m=0}^{\infty} \binom{m+n+1}{n+1} r^m = \frac{1}{(1-r)^{n+2}} .
```

(This is Mathlib's `hasSum_choose_mul_geometric_of_norm_lt_one` with $k = n+1$.)

Lean: [`hasSum_c`](../lean/CatalanDigit.lean#L195-L198)

Multiplying by $1 - 2r$ and collecting the coefficients,

```math
\sum_{m=0}^{\infty} d_m\, r^m = \frac{1-2r}{(1-r)^{n+2}} .
```

Lean: [`hasSum_d`](../lean/CatalanDigit.lean#L200-L215)

### The value inside the ceiling as a series

In the rest of this section and in Sections 3 and 4, $B \ge 5$ is an integer and $r = 1/B$, so that $0 < r \le 1/5$. (The series converge for every $B \ge 2$. The assumption $B \ge 5$ is needed in Section 3, where a geometric series with ratio $4/B$ appears.) The value $V$ inside the ceiling is

```math
V = \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} = B^{n}\cdot\frac{1-2r}{(1-r)^{n+2}} = \sum_{k=0}^{\infty} d_k\,B^{n}r^{k} = \sum_{k=0}^{\infty} d_k\,B^{\,n-k}.
```

Lean: [`hVeq`](../lean/CatalanDigit.lean#L235-L240), [`hFsum`](../lean/CatalanDigit.lean#L242-L243)

Split the sum into three parts:

```math
V = \underbrace{\sum_{k=0}^{n} d_k\,B^{\,n-k}}_{N} \;+\; \underbrace{d_{n+1}\,B^{-1}}_{=\,0\ (\text{Lemma }1.2)} \;+\; \underbrace{\sum_{j=0}^{\infty} d_{j+n+2}\, r^{j+2}}_{T\ (\text{the tail})} .
```

$N$ is an integer. The tail terms have this form because $B^n r^{j+n+2} = r^{j+2}$ (using $Br = 1$).

Lean: [`htail`](../lean/CatalanDigit.lean#L245), [`hfin`](../lean/CatalanDigit.lean#L249-L257), [`hterm`](../lean/CatalanDigit.lean#L259-L264)

## 3. Bounding the tail

We show

```math
-\frac{C_{n+1}}{B(B-4)} \;\le\; T \;\le\; 0 .
```

### Upper bound

By Lemma 1.4 every term $d_{j+n+2}  r^{j+2}$ is $\le 0$, so $T \le 0$.

Lean: [`htail_nonpos`](../lean/CatalanDigit.lean#L266-L270)

### Lower bound

Put $K = C_{n+1}  r^2 = C_{n+1}/B^2$. By Lemma 1.5,

```math
d_{j+n+2}\, r^{j+2} \;\ge\; -4^{j}\, C_{n+1}\, r^{j+2} = -K\,(4r)^{j} .
```

Since $0 \le 4r < 1$, summing the geometric series gives

```math
T \;\ge\; -\frac{K}{1-4r} = -\frac{C_{n+1}}{B(B-4)} .
```

In particular $-1 < T$ as soon as $C_{n+1} < B(B-4)$.

Lean: [`htail_ge`](../lean/CatalanDigit.lean#L275-L291), [`hK1`](../lean/CatalanDigit.lean#L293-L307)

## 4. Ceiling and remainder

Sections 2 and 3 give the formula under a condition on the tail.

> **Proposition 5.** Let $n \ge 0$ and let $B \ge 5$ be an integer with $C_{n+1} < B(B-4)$ and $C_n < B$. Then
>
> ```math
> C_n = \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil \bmod B .
> ```
>
> Lean: [`catalan_eq_ceil_mod_of_lt`](../lean/CatalanDigit.lean#L315-L332)

*Proof.* By Section 3 and the assumption $C_{n+1} < B(B-4)$, we have $-1 < T \le 0$. Since $V = N + T$ and $N$ is an integer, $N - 1 < V \le N$, hence

```math
\lceil V \rceil = N .
```

Lean: [`hceil`](../lean/CatalanDigit.lean#L310-L312)

Separating the last term of $N$,

```math
N = B\cdot\sum_{k=0}^{n-1} d_k\,B^{\,n-1-k} \;+\; d_n ,
```

so $N \equiv d_n \pmod B$, and $d_n = C_n$ by Lemma 1.3. Since $0 \le C_n < B$ by assumption, $\lceil V \rceil \bmod B = C_n$. ∎

Lean: [`hsplit`](../lean/CatalanDigit.lean#L322-L330)

Two points of this proof are used again in Section 6.

- The equality $\lceil V \rceil = N$ needs only $B \ge 5$ and $C_{n+1} < B(B-4)$.
- The last step uses only the shape $N = B\cdot(\text{integer}) + d_n$. It does not use that the other coefficients $d_0, \dots, d_{n-1}$ are smaller than $B$, although this is true (Proposition 6 in Section 6).

## 5. The exact condition on the base

We prove Theorem 2. Let $B \ge 3$ be an integer.

**The condition is necessary.** A remainder mod $B$ is smaller than $B$. So if the formula holds, then $C_n < B$.

**Large bases, $B \ge 8$.** Assume $C_n < B$. By Lemma 1.7,

```math
C_{n+1} \le 4\, C_n \le 4(B-1) < B(B-4) ,
```

where the last step is $B^2 - 8B + 4 > 0$, which holds for $B \ge 8$. So Proposition 5 applies.

**Small bases, $3 \le B \le 7$.** Assume $C_n < B$. Since $C_4 = 14$ and the Catalan numbers do not decrease (Lemma 1.7), we have $n \le 3$. This leaves 17 pairs $(n, B)$, which are computed directly:

| $n$ | $C_n$ | $B$ | $V$ | $\lceil V \rceil$ | $\lceil V \rceil \bmod B$ | |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 3, 4, 5, 6, 7 | 3/4, 8/9, 15/16, 24/25, 35/36 | 1, 1, 1, 1, 1 | 1, 1, 1, 1, 1 | holds |
| 1 | 1 | 3, 4, 5, 6, 7 | 27/8, 128/27, 375/64, 864/125, 1715/216 | 4, 5, 6, 7, 8 | 1, 1, 1, 1, 1 | holds |
| 2 | 2 | 3 | 243/16 | 16 | 1 | **fails** |
| 2 | 2 | 4, 5, 6, 7 | 2048/81, 9375/256, 31104/625, 84035/1296 | 26, 37, 50, 65 | 2, 2, 2, 2 | holds |
| 3 | 5 | 6, 7 | 1119744/3125, 4117715/7776 | 359, 530 | 5, 5 | holds |

The last column equals $C_n$ in every row except $(n, B) = (2, 3)$, where $\lceil V \rceil \bmod 3 = 1 \ne 2$. ∎

Lean: [`catalan_eq_ceil_mod_iff`](../lean/CatalanDigit.lean#L336-L368), [`catalan_ne_ceil_mod_two_three`](../lean/CatalanDigit.lean#L370-L377)

**Remarks.**

- For $B = 2$ the value inside the ceiling is $0$, so the formula fails for every $n$. For $B = 1$ the denominator vanishes.
- For $(n, B) = (2, 3)$ the tail is $T = 243/16 - 17 = -29/16 < -1$, so the ceiling is $N - 1$ instead of $N$.
- The smallest base is $C_n + 1$ for $n \ge 3$. Using it requires knowing $C_n$, so the interest of Theorem 2 lies in bases given by a formula in $n$: a base $b(n) \ge 3$ works exactly when $b(n) > C_n$; the only exception is the case $n = 2$, $b(2) = 3$.

## 6. The bases $4^{n+1}$ and $4^n$

*Proof of Theorem 1.* Let $B = 4^{n+1}$. Then $B \ge 4$, so $(n, B) \ne (2, 3)$, and $C_n \le 4^n < B$ by Lemma 1.6. Theorem 2 applies, and $4^{(n+1)(2n+1)} = B^{2n+1}$. ∎

Lean: [`catalan_eq_ceil_mod`](../lean/CatalanDigit.lean#L381-L392)

For this base and $n \ge 1$, $C_{n+1} \le 4^{n+1} = B$ gives $T \ge -1/(B-4) \ge -1/12$. Moreover the base $B$ digits of $\lceil V \rceil$ are exactly $d_0, \dots, d_n$: row $n$ of Catalan's triangle (Proposition 6 below).

> **Corollary 3 (base $4^n$).** For every integer $n \ge 1$,
>
> ```math
> C_n \;=\; \left\lceil \frac{4^{n(2n+1)}\,\bigl(4^{n}-2\bigr)}{\bigl(4^{n}-1\bigr)^{n+2}} \right\rceil \bmod 4^{n} .
> ```
>
> (For $n = 0$ the base would be $B = 1$ and the denominator would vanish.)
>
> Lean: [`catalan_eq_ceil_mod_four_pow`](../lean/CatalanDigit.lean#L394-L404)

*Proof.* Let $B = 4^n$. Then $B \ge 4$ because $n \ge 1$. By Lemma 1.6, $(n+1) C_n \le 4^n$. Since $n + 1 \ge 2$, we get $2C_n \le 4^n$, hence $C_n < 4^n = B$. Theorem 2 applies, and $4^{n(2n+1)} = B^{2n+1}$. ∎

Examples:

| $n$ | $B$ | $V$ | base $B$ digits of $\lceil V\rceil$ | $\lceil V\rceil \bmod B$ | $C_n$ |
| --- | --- | --- | --- | --- | --- |
| 1 | 4 | 4.7407… | 1, 1 | 1 | 1 |
| 2 | 16 | 289.9765… | 1, 2, 2 | 2 | 2 |
| 3 | 64 | 274756.9964… | 1, 3, 5, 5 | 5 | 5 |
| 4 | 256 | 4362669581.9993… | 1, 4, 9, 14, 14 | 14 | 14 |

### All the digits

Whenever the formula holds, every base $B$ digit of $\lceil V \rceil$ can be read off, not only the last one.

> **Proposition 6 (all the digits).** Let $n \ge 0$ and let $B \ge 3$ be an integer with $C_n < B$ and $(n, B) \ne (2, 3)$. Then
>
> ```math
> \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil = \sum_{k=0}^{n} d_k B^{\,n-k}, \qquad 0 \le d_k < B .
> ```
>
> So for $0 \le k \le n$ the digit of $B^{n-k}$ in the base $B$ expansion is $d_k = \binom{n+k}{k} - \binom{n+k}{k-1}$ : the digits are row $n$ of Catalan's triangle. In particular this holds for $B = 4^{n+1}$ and every $n \ge 0$.
>
> Lean: [`ceil_digit`](../lean/CatalanDigit.lean#L529-L549), [`catalan_triangle_digit`](../lean/CatalanDigit.lean#L551-L565)

The condition $C_n < B$ cannot be weakened, because $d_n = C_n$ has to be a digit. So, by Theorem 2, all the digits can be read off exactly when the formula for $C_n$ holds.

*Proof.* **The digits are smaller than $B$.** We show

```math
0 \le d_0 \le d_1 \le \dots \le d_n = C_n .
```

In this step we write $d_k^{(n)}$ for $d_k$, to show the dependence on $n$. First, $d_k^{(n)} \ge 0$ for $0 \le k \le n$. This is clear for $k = 0$. For $k = m + 1 \le n$, Lemma 1.1 gives $d_{m+1}^{(n)} = \binom{m+n+1}{n} - \binom{m+n+1}{n+1}$, where $(n+1)\binom{m+n+1}{n+1} = (m+1)\binom{m+n+1}{n}$ and $m + 1 \le n + 1$, so $\binom{m+n+1}{n+1} \le \binom{m+n+1}{n}$.

Lean: [`d_digit_bounds`](../lean/CatalanDigit.lean#L411-L429)

Next, applying Pascal's rule to both terms of the ballot form of Section 1,

```math
d_k^{(n)} = d_{k-1}^{(n)} + d_k^{(n-1)} \qquad (n \ge 1,\ k \ge 1).
```

For $1 \le k \le n$ the last term is not negative: for $k \le n - 1$ by what was just shown, and for $k = n$ because $d_n^{(n-1)} = 0$ by Lemma 1.2. Hence $d_{k-1}^{(n)} \le d_k^{(n)}$, and $d_n^{(n)} = C_n$ by Lemma 1.3. So $0 \le d_k \le C_n < B$.

Lean: [`d_rec`](../lean/CatalanDigit.lean#L465-L475), [`d_le_succ`](../lean/CatalanDigit.lean#L477-L486), [`d_le_catalan`](../lean/CatalanDigit.lean#L488-L501)

**The ceiling is $N$ for $B \ge 8$.** By Lemma 1.7, $C_{n+1} \le 4 C_n \le 4(B-1) < B(B-4)$, so $\lceil V \rceil = N$ by the first point noted after Proposition 5.

Lean: [`ceil_eq_sum`](../lean/CatalanDigit.lean#L219-L313)

**The ceiling is $N$ for $3 \le B \le 7$.** As in Section 5, $n \le 3$. For $n = 0, 1, 2, 3$ the integer $N$ is

```math
1, \qquad B + 1, \qquad B^2 + 2B + 2, \qquad B^3 + 3B^2 + 5B + 5 ,
```

and this agrees with the value of $\lceil V \rceil$ in every row of the table of Section 5 except $(n, B) = (2, 3)$, where $N = 17$.

Lean: [`ceil_eq_sum_of_lt`](../lean/CatalanDigit.lean#L503-L527)

Since $0 \le d_k < B$, the equality $\lceil V \rceil = \sum_{k=0}^{n} d_k B^{n-k}$ is the base $B$ expansion of $\lceil V \rceil$.

**The base $4^{n+1}$.** Here $B \ge 4$, and $C_n \le 4^n < B$ by Lemma 1.6. ∎

## 7. The central binomial coefficients

The same method applies to the series $1/(1-x)^{n+1} = \sum_{k \ge 0} \binom{n+k}{k} x^k$. Its coefficients are all positive, so the tail is positive, and a floor is taken instead of a ceiling.

> **Theorem 4 (central binomial coefficients).** Let $n \ge 0$ and let $B \ge 2$ be an integer. Then
>
> ```math
> \binom{2n}{n} = \left\lfloor \frac{B^{2n+1}}{(B-1)^{n+1}} \right\rfloor \bmod B \qquad\Longleftrightarrow\qquad B \ge \binom{2n+1}{n} + 2 .
> ```
>
> In particular, for every $n \ge 0$,
>
> ```math
> \binom{2n}{n} = \left\lfloor \frac{4^{(n+1)(2n+1)}}{\bigl(4^{n+1}-1\bigr)^{n+1}} \right\rfloor \bmod 4^{n+1}
> ```
>
> ([OEIS A000984](https://oeis.org/A000984)).
>
> Lean: [`centralBinom_eq_floor_mod_iff`](../lean/CatalanDigit.lean#L767-L853), [`centralBinom_eq_floor_mod`](../lean/CatalanDigit.lean#L855-L868)

Unlike in Theorem 2, there is no exceptional case, and the threshold is not the number $\binom{2n}{n}$ itself but the first coefficient of the tail, $\binom{2n+1}{n}$. Theorem 4 is proved in Sections 7.1–7.4.

### 7.1 The tail

Let $B \ge 3$ and $r = 1/B$. As in Section 2,

```math
\frac{B^{2n+1}}{(B-1)^{n+1}} = \frac{B^n}{(1-r)^{n+1}} = \sum_{k=0}^{\infty} \binom{n+k}{k} B^{\,n-k} = N' + T' ,
```

where

```math
N' = \sum_{k=0}^{n} \binom{n+k}{k} B^{\,n-k}, \qquad T' = \sum_{j=0}^{\infty} a_j\, r^{j+1}, \qquad a_j = \binom{j+2n+1}{n} .
```

The last term of $N'$ is $\binom{2n}{n}$ and the other terms are multiples of $B$, so $N' \equiv \binom{2n}{n} \pmod B$.

The coefficients satisfy $(j+n+2)  a_{j+1} = (j+2n+2)  a_j < 2(j+n+2)  a_j$, so $a_{j+1} < 2 a_j$ and $a_j \le 2^j a_0$. In particular $a_1 < 2 a_0$, which is why the upper bound in (2) below is strict.

Lean: [`choose_tail_le`](../lean/CatalanDigit.lean#L572-L590), [`choose_tail_one_lt`](../lean/CatalanDigit.lean#L592-L602)

All the terms of $T'$ are positive. Keeping the first two of them for the lower bound, and comparing with a geometric series of ratio $2r < 1$ for the upper bound,

```math
\frac{a_0}{B} + \frac{a_1}{B^2} \;\le\; T' \;<\; \frac{a_0\, r}{1-2r} = \frac{a_0}{B-2} . \qquad (2)
```

Lean: [`centralBinom_split`](../lean/CatalanDigit.lean#L738-L746)

### 7.2 The condition is sufficient

Let $B \ge a_0 + 2$; then $B \ge 3$. By (2), $0 \le T' < 1$, so $\lfloor N' + T' \rfloor = N'$. Moreover $\binom{2n}{n} \le \binom{2n+1}{n} = a_0 < B$, so the remainder of $N'$ mod $B$ is $\binom{2n}{n}$.

Lean: [`centralBinom_eq_floor_mod_of_le`](../lean/CatalanDigit.lean#L748-L765)

### 7.3 The condition is necessary

Let $2 \le B \le a_0 + 1$, and suppose that the formula holds. A remainder mod $B$ is smaller than $B$, so $\binom{2n}{n} < B$. There are three cases, and each of them leads to a contradiction.

- **$n = 0$.** Then $a_0 = 1$, so $B = 2$. But $\lfloor 2/1 \rfloor \bmod 2 = 0 \ne 1$.
- **$n \ge 1$ and $B \le 3$.** Then $2 \le \binom{2n}{n} < B$, so $B = 3$ and $\binom{2n}{n} = 2$, that is, $n = 1$. But $\lfloor 27/4 \rfloor \bmod 3 = 6 \bmod 3 = 0 \ne 2$.
- **$n \ge 1$ and $B \ge 4$.** Since $(n+2) a_1 = (2n+2) a_0$ and $n \ge 1$, we have $a_1 \ge a_0 + 1 \ge B$. Together with $a_0 \ge B - 1$ this gives $a_0 B + a_1 \ge (B-1)B + B = B^2$, and $T' \ge 1$ by (2). On the other hand $(n+1) a_0 = (2n+1)\binom{2n}{n}$ gives $a_0 \le 2\binom{2n}{n} \le 2(B-1) \le B(B-2)$, so $T' < B$ by (2). Therefore $\lfloor N' + T' \rfloor = N' + t$ with $1 \le t \le B - 1$, and this is not congruent to $\binom{2n}{n}$ mod $B$.

Lean: [`choose_tail_one_gt`](../lean/CatalanDigit.lean#L604-L612), [`choose_tail_zero_le`](../lean/CatalanDigit.lean#L614-L624), [`centralBinom_eq_floor_mod_iff`](../lean/CatalanDigit.lean#L767-L853)

### 7.4 The base $4^{n+1}$

The numbers $\binom{2n+1}{n} = \binom{2n+1}{n+1}$ are two terms of a sum equal to $2^{2n+1}$, so $a_0 \le 4^n$, and $4^n + 2 \le 4^{n+1}$. ∎

Lean: [`centralBinom_eq_floor_mod`](../lean/CatalanDigit.lean#L855-L868)

### 7.5 All the digits

As for the Catalan numbers, whenever the formula holds, every base $B$ digit of the integer obtained by the floor can be read off. The digits are $\binom{n}{0}, \binom{n+1}{1}, \dots, \binom{2n}{n}$, a diagonal of Pascal's triangle.

> **Proposition 7 (all the digits, central binomial coefficients).** Let $n \ge 0$ and let $B \ge \binom{2n+1}{n} + 2$ be an integer. Then
>
> ```math
> \left\lfloor \frac{B^{2n+1}}{(B-1)^{n+1}} \right\rfloor = \sum_{k=0}^{n} \binom{n+k}{k} B^{\,n-k}, \qquad 0 \le \binom{n+k}{k} < B .
> ```
>
> So for $0 \le k \le n$ the digit of $B^{n-k}$ in the base $B$ expansion is $\binom{n+k}{k}$. In particular this holds for $B = 4^{n+1}$ and every $n \ge 0$.
>
> Lean: [`floor_digit`](../lean/CatalanDigit.lean#L886-L912), [`floor_digit_four_pow`](../lean/CatalanDigit.lean#L914-L927)

By Theorem 4, the condition on $B$ cannot be weakened.

*Proof.* By Section 7.2, $\lfloor N' + T' \rfloor = N' = \sum_{k=0}^{n} \binom{n+k}{k} B^{n-k}$. For $0 \le k \le n$,

```math
\binom{n+k}{k} = \binom{n+k}{n} \le \binom{2n}{n} \le a_0 < B ,
```

so this is the base $B$ expansion. The base $4^{n+1}$ satisfies the condition by Section 7.4. ∎

Lean: [`centralBinom_sum_add_tail`](../lean/CatalanDigit.lean#L626-L722), [`floor_eq_sum`](../lean/CatalanDigit.lean#L872-L884)

## Correspondence with Lean

All the declarations of the namespace `CatalanDigit` listed below, in particular `catalan_eq_ceil_mod`, `catalan_eq_ceil_mod_iff`, `catalan_eq_ceil_mod_four_pow`, `ceil_digit`, `centralBinom_eq_floor_mod_iff`, `centralBinom_eq_floor_mod` and `floor_digit`, are checked by `lake build` (Lean 4.36.0, Mathlib v4.36.0). There is no `sorry`, and the only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

Mathlib defines `catalan` by the recurrence $C_{n+1} = \sum_{i=0}^{n} C_i  C_{n-i}$; the binomial formula comes from Mathlib's theorem `succ_mul_catalan_eq_centralBinom`.

| This document | Lean |
| --- | --- |
| Coefficients $c_m$, $d_m$ | [`c`](../lean/CatalanDigit.lean#L43-L44), [`d`](../lean/CatalanDigit.lean#L46-L49) |
| Lemma 1.1 | [`d_succ`](../lean/CatalanDigit.lean#L51-L59) |
| Lemma 1.2 | [`d_n_succ`](../lean/CatalanDigit.lean#L61-L64) |
| Lemma 1.3 | [`d_n_eq_catalan`](../lean/CatalanDigit.lean#L145-L162) |
| Lemma 1.4 | [`d_tail_nonpos`](../lean/CatalanDigit.lean#L66-L76) |
| Lemma 1.5 | [`d_tail_mul`](../lean/CatalanDigit.lean#L78-L88), [`d_tail_step`](../lean/CatalanDigit.lean#L90-L119), [`d_tail_ge`](../lean/CatalanDigit.lean#L121-L143) |
| Lemma 1.6 | [`succ_mul_catalan_le`](../lean/CatalanDigit.lean#L164-L168) |
| Lemma 1.7 | [`succ_succ_mul_catalan_succ`](../lean/CatalanDigit.lean#L170-L179), [`catalan_succ_le`](../lean/CatalanDigit.lean#L181-L185), [`catalan_le_succ`](../lean/CatalanDigit.lean#L187-L191) |
| Series of Section 2 | [`hasSum_c`](../lean/CatalanDigit.lean#L195-L198), [`hasSum_d`](../lean/CatalanDigit.lean#L200-L215) |
| $V$ as a series, $N$, the tail terms | [`hVeq`](../lean/CatalanDigit.lean#L235-L240), [`hfin`](../lean/CatalanDigit.lean#L249-L257), [`hterm`](../lean/CatalanDigit.lean#L259-L264) |
| Section 3 | [`htail_nonpos`](../lean/CatalanDigit.lean#L266-L270), [`htail_ge`](../lean/CatalanDigit.lean#L275-L291), [`hK1`](../lean/CatalanDigit.lean#L293-L307) |
| Section 4 | [`hceil`](../lean/CatalanDigit.lean#L310-L312), [`hsplit`](../lean/CatalanDigit.lean#L322-L330) |
| Proposition 5 | [`catalan_eq_ceil_mod_of_lt`](../lean/CatalanDigit.lean#L315-L332) |
| Theorem 2 (exact condition) | [`catalan_eq_ceil_mod_iff`](../lean/CatalanDigit.lean#L336-L368), [`catalan_ne_ceil_mod_two_three`](../lean/CatalanDigit.lean#L370-L377) |
| Theorem 1 (base $4^{n+1}$) | [`catalan_eq_ceil_mod`](../lean/CatalanDigit.lean#L381-L392) |
| Proposition 6 (all the digits) | [`d_digit_bounds`](../lean/CatalanDigit.lean#L411-L429), [`d_rec`](../lean/CatalanDigit.lean#L465-L475), [`d_le_succ`](../lean/CatalanDigit.lean#L477-L486), [`d_le_catalan`](../lean/CatalanDigit.lean#L488-L501), [`ceil_eq_sum`](../lean/CatalanDigit.lean#L219-L313), [`ceil_eq_sum_of_lt`](../lean/CatalanDigit.lean#L503-L527), [`ceil_digit`](../lean/CatalanDigit.lean#L529-L549), [`catalan_triangle_digit`](../lean/CatalanDigit.lean#L551-L565) |
| Corollary 3 (base $4^n$) | [`catalan_eq_ceil_mod_four_pow`](../lean/CatalanDigit.lean#L394-L404) |
| Theorem 4 (central binomial coefficients) | [`choose_tail_le`](../lean/CatalanDigit.lean#L572-L590), [`choose_tail_one_lt`](../lean/CatalanDigit.lean#L592-L602), [`choose_tail_one_gt`](../lean/CatalanDigit.lean#L604-L612), [`choose_tail_zero_le`](../lean/CatalanDigit.lean#L614-L624), [`centralBinom_split`](../lean/CatalanDigit.lean#L738-L746), [`centralBinom_eq_floor_mod_of_le`](../lean/CatalanDigit.lean#L748-L765), [`centralBinom_eq_floor_mod_iff`](../lean/CatalanDigit.lean#L767-L853), [`centralBinom_eq_floor_mod`](../lean/CatalanDigit.lean#L855-L868) |
| Proposition 7 (all the digits, central binomial coefficients) | [`centralBinom_sum_add_tail`](../lean/CatalanDigit.lean#L626-L722), [`floor_eq_sum`](../lean/CatalanDigit.lean#L872-L884), [`floor_digit`](../lean/CatalanDigit.lean#L886-L912), [`floor_digit_four_pow`](../lean/CatalanDigit.lean#L914-L927) |

In Lean, the small bases $3 \le B \le 7$ of Sections 5 and 6 are checked by case analysis and `norm_num`.
