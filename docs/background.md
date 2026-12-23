# Reading the Catalan numbers as a digit: background, theory and applications

[日本語版](background.ja.md) · [Proof](proof.md) · [Lean source](../lean/CatalanDigit.lean)

This note is about the following formula, where $C_n$ is the $n$-th Catalan number. It holds for every integer $n \ge 0$ and is listed in OEIS A000108.

```math
C_n = \left\lceil \frac{4^{(n+1)(2n+1)}\,(4^{n+1}-2)}{(4^{n+1}-1)^{n+2}} \right\rceil \bmod 4^{n+1}
```

The proof itself is in [proof.md](proof.md) and [CatalanDigit.lean](../lean/CatalanDigit.lean). This note explains where the formula comes from, which theory it rests on, and how the same method can be used elsewhere.

---

## 1. Background

### 1.1 How it started
The formula came up while shortening a Lean program that prints the Catalan numbers, as a code golf exercise (writing a program in as few characters as possible). Along the way the following idea came up. Let $B \ge 2$ be an integer (the base). The classical trick (§1.2) writes a power of $B+1$ in base $B$ and reads binomial coefficients as its digits. The opposite move is to **divide** a power of $B$ by a power of $B-1$: the quotient expands as a power series in $1/B$, and its coefficients line up as digits.

Writing this "dividing" idea as a mathematical formula gave the formula for the central binomial coefficients (§1.3). Dividing a central binomial coefficient by $n+1$ gives a Catalan number; replacing the power series $1/(1-x)^{n+1}$ by $(1-2x)/(1-x)^{n+2}$, in order to remove this division by $n+1$, gave the formula for the Catalan numbers, which is now listed in A000108.

### 1.2 Starting point: binomial coefficients as digits
The prototype of this kind of formula is the identity

```math
\binom{n}{k} = \left\lfloor \frac{(B+1)^n}{B^k} \right\rfloor \bmod B \qquad (0 \le k \le n,\ B > 2^n) .
```

Since $(B+1)^n = \sum_k \binom{n}{k} B^k$ and every coefficient is smaller than $B$, the base $B$ digits of $(B+1)^n$ are exactly the binomial coefficients. Dividing by $B^k$, rounding down and reducing mod $B$ extracts the $k$-th digit.

According to Shunia and Sauras-Altuzarra (2025), an identity of this kind was first established by Julia Robinson (in her 1952 paper "Existential definability in arithmetic"). Reading binomial coefficients as digits later became one of the ingredients in the solution of Hilbert's tenth problem (the MRDP theorem), where one needs to know that binomial coefficients are Diophantine.

### 1.3 From the central binomial coefficients (A000984) to the Catalan numbers
Now apply the same idea to a **power series** instead of a **polynomial**, namely

```math
\frac{1}{(1-x)^{n+1}} = \sum_{k\ge 0} \binom{n+k}{k} x^k ,
```

whose coefficient of $x^n$ is $\binom{2n}{n}$. (This series is the generating function of the sequence $\binom{n+k}{k}$; see §2.1 for generating functions.) Substitute $x = 1/B$ with $B = 4^{n+1}$, multiply by $B^n$ and round down to an integer. The last base $B$ digit of that integer (the units digit) gives a formula for the central binomial coefficients:

```math
\binom{2n}{n} = \left\lfloor \frac{4^{(n+1)(2n+1)}}{(4^{n+1}-1)^{n+1}} \right\rfloor \bmod 4^{n+1} .
```

(The central binomial coefficients are OEIS A000984. The formula is proved in [proof.md](proof.md), Section 7, and in Lean as `centralBinom_eq_floor_mod`.)

A Catalan number can be written as $C_n = \binom{2n}{n} - \binom{2n}{n+1}$. Subtracting $x/(1-x)^{n+2}$ from $1/(1-x)^{n+1}$ makes the coefficient of $x^n$ exactly $C_n$ (§2.2). This gives $(1-2x)/(1-x)^{n+2}$, and the Catalan formula is the result of the same steps applied to this generating function (substitute $x = 1/B$, multiply by $B^n$, take the last digit). Because of the subtraction, the coefficients from $x^{n+2}$ on become negative, and the floor turns into a ceiling (§2.4).

### 1.4 Context: arithmetic terms and related work
This subsection places the formula in the literature. It is not needed to follow the formula or its proof.

Can a sequence be written with a **fixed number** of additions, truncated subtractions, multiplications, integer divisions (rounded down), remainders and exponentiations, with no factorials, no summation signs and no recurrences? Such an expression is called an *arithmetic term*. The name is used in recent papers of Prunescu, Sauras-Altuzarra and coauthors; the list of operations here follows Shunia and Sauras-Altuzarra (2025; arXiv:2312.00301).

All of these operations are on the non-negative integers. The *truncated subtraction* is $a \mathbin{\dot{-}} b = \max(a - b, 0)$: ordinary subtraction, except that a negative result is replaced by $0$. For example, $5 \mathbin{\dot{-}} 3 = 2$ and $3 \mathbin{\dot{-}} 5 = 0$. It is used because the result of an ordinary subtraction can leave the non-negative integers. In the formula at the top of this note the two subtractions, $4^{n+1} - 2$ and $4^{n+1} - 1$, are never negative, so there they agree with ordinary subtraction. The remainder is redundant in this list, since $a \bmod b = a \mathbin{\dot{-}} b \lfloor a/b \rfloor$.

- Mazzanti (2002) showed that every Kalmár elementary function (a very wide class of functions of at most iterated-exponential growth) can be written as an arithmetic term. More precisely, according to Prunescu, Sauras-Altuzarra and Shunia (2025), he showed that addition, truncated subtraction, multiplication, integer division and exponentiation suffice (no remainder is needed).
- More recently, Prunescu and Sauras-Altuzarra (2024) gave an arithmetic term for the factorial, and Prunescu, Sauras-Altuzarra and Shunia (2025) showed that addition, remainder and $2^x$ suffice. Shunia (2024) derives formulas for sequences satisfying linear recurrences by Kronecker substitution; his Theorem 5.1 is an arithmetic term for the central binomial coefficients, $\binom{2n}{n} = \bigl((4^n+1)^{2n} \bmod (4^{n(n+1)}+1)\bigr) \bmod (4^n-1)$ for $n \ge 1$, obtained by a computation in a quotient of a polynomial ring. It is a different formula from the one in §1.3. Shunia and Sauras-Altuzarra (2025) give arithmetic terms for sums of binomial coefficients and related quantities, starting from a theorem of the form "the coefficients of a **polynomial** can be read off as the digits of its value at a large enough base".
- These works are mostly about polynomials (digits produced by multiplication). As of 8 December 2026, I did not find, in the literature I searched or in the OEIS, the formulas for the Catalan numbers or the central binomial coefficients obtained by **dividing** by $(B-1)^m$ and expanding a power series (I may have missed something). The closest relative I know of is a formula that obtains partial sums of binomial coefficients by dividing by $2^n - 1$ (Theorem 3.2 in the paper of Shunia and Sauras-Altuzarra, who attribute it to Boardman).

The usual closed form $\binom{2n}{n}/(n+1)$ uses a binomial coefficient (that is, factorials), so it is not an arithmetic term **as written**. (Binomial coefficients themselves can be written as arithmetic terms, so it was already known that the Catalan numbers have one.)

The formula at the top of this note uses a ceiling, which is not one of the six operations listed at the beginning of this subsection. But for positive integers $P$, $Q$ we have $\lceil P/Q \rceil = \lfloor (P+Q-1)/Q \rfloor$, so it can be rewritten with a rounded-down division. With $P = 4^{(n+1)(2n+1)}(4^{n+1}-2)$ and $Q = (4^{n+1}-1)^{n+2}$,

```math
C_n = \left\lfloor \frac{4^{(n+1)(2n+1)}(4^{n+1}-2) + (4^{n+1}-1)^{n+2} - 1}{(4^{n+1}-1)^{n+2}} \right\rfloor \bmod 4^{n+1}
```

which uses only those six operations. Here too every subtraction has a positive result, so it agrees with truncated subtraction. The ceiling form is used here because it shows the mechanism (§2.4): the terms that are not read as digits add up to a negative number, and rounding up removes them.

---

## 2. The theory behind it

### 2.1 Generating functions and coefficient extraction
A generating function packs a sequence $a_0, a_1, \dots$ into a single function $f(x) = \sum a_k x^k$. If we can evaluate $f$ as a *number* and still recover $a_k$ from that number, the sequence is given by a single expression.

### 2.2 Catalan's triangle (ballot numbers) and the reflection principle
The generating function used in the Catalan formula is $(1-2x)/(1-x)^{n+2}$. Writing $1-2x = (1-x) - x$,

```math
\frac{1-2x}{(1-x)^{n+2}} = \frac{1}{(1-x)^{n+1}} - \frac{x}{(1-x)^{n+2}} ,
```

so the coefficient of $x^k$, which we call $d_k$, is

```math
d_k = \binom{n+k}{k} - \binom{n+k}{k-1} = \binom{n+k}{k}\frac{n+1-k}{n+1} .
```

For $k \le n$ these are the entries of Catalan's triangle (A009766), also called ballot numbers: the number of lattice paths with $n$ steps up and $k$ steps right that do not cross the diagonal. The difference is exactly André's **reflection principle**: count the paths that cross the diagonal by reflecting them, and subtract.

For $k = n$ we get $d_n = \binom{2n}{n} - \binom{2n}{n+1} = C_n$, the classical way of writing a Catalan number as a difference of binomial coefficients. Moreover $d_{n+1} = 0$, and $d_k < 0$ for $k \ge n+2$.

### 2.3 Kronecker substitution: put $x = 1/B$ and read digits
Substituting $x = 1/B$ in a power series $f(x) = \sum_k a_k x^k$ and multiplying by $B^{m}$ gives

```math
B^{m} f\!\left(\frac{1}{B}\right) = \sum_k a_k B^{m-k} .
```

If $0 \le a_k < B$, this is a base $B$ expansion, and each digit is a coefficient. Substituting a large number $B$ for the variable of a polynomial, so that the coefficients line up as digits, is called **Kronecker substitution**. Here the same is done with $1/B$ in a power series.

A power series has infinitely many terms, so two things are needed.

1. **No carries**: the coefficients we want must all lie between $0$ and $B - 1$.
2. **The tail can be rounded away**: the sum of the terms with negative powers of $B$ (the tail) must have a constant sign and absolute value less than $1$.

### 2.4 Floor or ceiling: decided by the sign of the tail
Let $T$ be the sum of the tail and $N$ the sum of the other terms (the integer whose digits we want), so that $B^m f(1/B) = N + T$.

- If $0 \le T < 1$, then $\lfloor N+T \rfloor = N$: use **floor** (the formula for the central binomial coefficients; the coefficients of the tail are all positive).
- If $-1 < T \le 0$, then $\lceil N+T \rceil = N$: use **ceiling** (the Catalan formula; by §2.2 the coefficients of the tail are zero or negative).

### 2.5 The choice of the base $B = 4^{n+1}$
The base has two jobs.

- **The last digit fits**: $C_n \le \binom{2n}{n} \le 4^n < B$.
- **The tail is greater than $-1$**: by the estimate below.

The first nonzero coefficient of the tail is $d_{n+2} = -C_{n+1}$, and the absolute values of the following ones grow by a factor of at most $4$ at each step. So for $B \ge 5$, comparison with a geometric series gives

```math
-\frac{C_{n+1}}{B(B-4)} \le T \le 0 .
```

For $B = 4^{n+1}$ with $n \ge 1$ we have $C_{n+1} \le 4^{n+1} = B$, hence $T \ge -1/(B-4) \ge -1/12$. For $n = 0$ the base is $4$ and the estimate does not apply; a direct computation gives $T = -1/9$.

The base $4^{n+1}$ was chosen because it works for every $n \ge 0$ (the base $4^n$, for example, cannot be used for $n = 0$) and makes the tail estimate short. Smaller bases also work (§2.6).

### 2.6 Which bases work
The two jobs of the base turn out to be one. For an integer $B \ge 3$, apart from the single case $(n, B) = (2, 3)$,

```math
C_n = \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil \bmod B \qquad\Longleftrightarrow\qquad C_n < B .
```

For $B = 2$ the value inside the ceiling is $0$, so the equality on the left fails for every $n$. These two facts show that the smallest base is $C_n + 1$ for $n \ge 3$ (and $3, 3, 4$ for $n = 0, 1, 2$).

**Why.** A remainder modulo $B$ is smaller than $B$, so $C_n < B$ is necessary. Conversely, if $C_n < B$ and $B \ge 8$, then $C_{n+1} \le 4C_n \le 4(B-1) < B(B-4)$, so $T > -1$ by the estimate of §2.5, and the ceiling removes the tail. The bases $3 \le B \le 7$ force $n \le 3$ and are checked one by one; the only failure is $(2, 3)$, where $T = -29/16$. The full proof is in [proof.md](proof.md), Sections 3–5.

**Particular bases.** For bases given by an expression in $n$, the equivalence gives the following.

| Base | Result |
| --- | --- |
| $4^{n+1}$ (the formula in A000108) | holds for all $n \ge 0$ (`catalan_eq_ceil_mod` in Lean) |
| $4^n$ | holds for all $n \ge 1$ (`catalan_eq_ceil_mod_four_pow` in Lean) |
| $2^{2n-1}$ | holds for $n \ge 2$ (from $(n+1)\,C_n \le 4^n$ we get $C_n < 2^{2n-1}$); fails for $n = 1$, where the base is $2$ |

**What this means.** The smallest base $C_n + 1$ is of no use for computing $C_n$, since it presupposes $C_n$. The point is that a base $b(n) \ge 3$ given by an expression in $n$ can be used exactly when $b(n) > C_n$; the only exception is the case $n = 2$, $b(2) = 3$.

**All the digits.** The coefficients satisfy $0 \le d_0 \le d_1 \le \dots \le d_n = C_n$. So if $C_n < B$, all of $d_0, \dots, d_n$ are smaller than $B$. Hence, for every base for which the formula holds, the base $B$ digits of the integer obtained by the ceiling are $d_0, \dots, d_n$, and the whole row of Catalan's triangle can be read off (Proposition 6 in [proof.md](proof.md); `ceil_digit` in Lean).

**The Lean proof.** [CatalanDigit.lean](../lean/CatalanDigit.lean) proves the series argument once, for a base $B \ge 5$ with $C_{n+1} < B(B-4)$ and $C_n < B$ (`catalan_eq_ceil_mod_of_lt`), and then the equivalence at the beginning of this subsection (`catalan_eq_ceil_mod_iff`).

**The central binomial coefficients.** Replacing $4^{n+1}$ in the formula of §1.3 by an integer $B \ge 2$ gives

```math
\binom{2n}{n} = \left\lfloor \frac{B^{2n+1}}{(B-1)^{n+1}} \right\rfloor \bmod B .
```

This formula holds exactly when $B \ge \binom{2n+1}{n} + 2$, with no exception (proved in [proof.md](proof.md), Section 7, and in Lean as `centralBinom_eq_floor_mod_iff`). Here the threshold is governed not by $\binom{2n}{n}$ but by the first coefficient of the tail, $\binom{2n+1}{n}$: the tail is positive and its first term is $\binom{2n+1}{n}/B$, which must be less than $1$.

---

## 3. Applications of the method

### 3.1 Other sequences
The recipe "write a polynomial or power series whose coefficients are the sequence → substitute a large base → extract a digit" is not special to the Catalan numbers. Two conditions are needed: the coefficient to be extracted lies between $0$ and $B - 1$, and the sum of the terms after it (the tail) has a constant sign and absolute value less than $1$.

- **Binomial coefficients** (§1.2): substitute $x = B$ into the polynomial $(1+x)^n$.
- **Central binomial coefficients** (§1.3, A000984): substitute $x = 1/B$ into the power series $1/(1-x)^{n+1}$. The tail is positive, so we round down.
- **Catalan numbers**: substitute $x = 1/B$ into the power series $(1-2x)/(1-x)^{n+2}$. The tail is negative, so we round up.
- **Fibonacci numbers**: substitute $x = 1/B$ into the power series $x/(1-x-x^2)$. The tail is positive, so we round down.

For the Fibonacci numbers the resulting formula is, for every $n \ge 0$,

```math
F_n = \left\lfloor \frac{2^{(n+1)^2}}{4^{n+1} - 2^{n+1} - 1} \right\rfloor \bmod 2^{n+1}
```

Proof: put $B = 2^{n+1}$. Since $1/B$ lies inside the radius of convergence of the generating function,

```math
\frac{B^{n+1}}{B^2 - B - 1} = \sum_{k \ge 0} F_k\,B^{n-k} .
```

The part with $k \le n$ is an integer, and its remainder modulo $B$ is $F_n$ because $F_n < B$. For $k \ge 2$ we have $F_k \le 2^{k-2}$, so for $n \ge 1$ the part with $k > n$ is positive and at most

```math
\sum_{j \ge 1} \frac{2^{n+j-2}}{2^{(n+1)j}} = \frac{1}{4\,(1 - 2^{-n})} \le \frac{1}{2} .
```

Hence the floor is the part with $k \le n$. For $n = 0$ we have $B = 2$, the value inside the floor is $2/(4-2-1) = 2$, and $2 \bmod 2 = 0 = F_0$.

Representing integer sequences that satisfy a linear recurrence with constant coefficients (C-recursive sequences) by arithmetic terms is treated in general by Prunescu and Sauras-Altuzarra (2025). Shunia (2024) also derives formulas for such sequences by Kronecker substitution.

### 3.2 A whole row of the triangle from one division
In the formula for the Catalan numbers, the integer before the $\bmod$ (the ceiling), written in base $B$, has not only $C_n$ as its last digit: **all** its digits are the entries $d_0, \dots, d_n$ of Catalan's triangle (§2.2). For $n = 4$ the digits are $1, 4, 9, 14, 14$, which is row 4 of A009766. So a single big-integer division yields a whole row of Catalan's triangle. This holds for every base for which the formula holds (Proposition 6 in [proof.md](proof.md)). In the same way, the digits in the formula for the central binomial coefficients are $\binom{n+k}{k}$ for $k = 0, \dots, n$, a diagonal of Pascal's triangle (Proposition 7).

### 3.3 Computer algebra: polynomial multiplication via integer multiplication
Kronecker substitution is used in practice. Polynomials are converted to integers by evaluating them at a large base, multiplied with a fast big-integer multiplication (such as GMP's), and the digits of the product are read back as coefficients. Computer algebra libraries such as FLINT have polynomial multiplication routines of this kind (see also Harvey 2009).

### 3.4 Computability: Diophantine equations
As mentioned in §1.2, reading binomial coefficients as digits is one of the ingredients of the negative solution of Hilbert's tenth problem (the MRDP theorem, due to Davis, Putnam and Robinson (1961) and Matiyasevich (1970)). Expressing "this quantity appears as a particular digit of a large number" by equations lets one describe quantities such as binomial coefficients and factorials by exponential Diophantine equations.

### 3.5 Formal proof: a template for formulas of the same type
The proof in [CatalanDigit.lean](../lean/CatalanDigit.lean) has the following steps. A formula of the same type, whose generating function has a denominator of the form $(1-x)^m$, can be proved in the same way.

1. Write the coefficients in closed form, and prove lemmas about their range and about the sign and size of the tail.
2. Express the value as a series using Mathlib's negative binomial series (`hasSum_choose_mul_geometric_of_norm_lt_one`).
3. Split the series into a finite head $N$ and a tail $T$ (`hasSum_nat_add_iff'`).
4. Bound the tail by a geometric series (`hasSum_le`).
5. Conclude $\lceil N+T \rceil = N$ with `Int.ceil_eq_iff` (or its floor counterpart), and extract the digit with $\bmod$.

---

## 4. Limits and caveats

- **It is not an efficient way to compute**: the numbers in the formula have about $4n^2$ bits ($4^{(n+1)(2n+1)}$), while $C_n$ itself has about $2n$ bits. To compute Catalan numbers, $\binom{2n}{n}/(n+1)$ or a recurrence is far faster. The value of the formula is its **form** (a fixed number of basic operations), not its speed.
- **It cannot be evaluated in floating point**: the division in the formula is a division of positive integers. With the rewriting $\lceil P/Q \rceil = \lfloor (P+Q-1)/Q \rfloor$ of §1.4 it can be evaluated exactly using integer operations only. In double-precision floating point, on the other hand, the result is correct for $n \le 4$ but is $0$ for $n = 5$, where the correct value is $C_5 = 42$ (for $n = 5$ the numerator has 144 bits, far more than the 53 bits that double precision represents exactly).

---

## 5. Summary

| Aspect | Content |
| --- | --- |
| Combinatorics | The Catalan number is the last entry of row $n$ of Catalan's triangle (a ballot number); by reflection, $\binom{2n}{n} - \binom{2n}{n+1}$ |
| Generating function | Row $n$ of Catalan's triangle is given by the coefficients of $x^0, \dots, x^n$ in $(1-2x)/(1-x)^{n+2}$ |
| Digit extraction | Kronecker substitution $x = 1/B$, $B = 4^{n+1}$ |
| The tail | The tail lies in $(-1, 0]$, hence the ceiling |
| The base | For $B \ge 3$ and $(n, B) \ne (2, 3)$, the formula holds exactly when $C_n < B$ |
| Context | Representation of sequences by arithmetic terms (Mazzanti; Prunescu, Sauras-Altuzarra, Shunia) |
| Applications | Other sequences, whole rows of the triangle, computer algebra, the MRDP theorem, a template for formal proofs |

---

## 6. References

- OEIS: [A000108](https://oeis.org/A000108) (Catalan numbers), [A000984](https://oeis.org/A000984) (central binomial coefficients), [A009766](https://oeis.org/A009766) (Catalan's triangle; its entries are also called ballot numbers).
- D. André, "Solution directe du problème résolu par M. Bertrand", *C. R. Acad. Sci. Paris* 105 (1887), 436–437. (Reflection principle.)
- L. Kronecker, "Grundzüge einer arithmetischen Theorie der algebraischen Grössen", *J. reine angew. Math.* 92 (1882), 1–122. (Usually cited as the origin of the name "Kronecker substitution".)
- J. Robinson, "Existential definability in arithmetic", *Trans. Amer. Math. Soc.* 72 (1952), 437–449.
- M. Davis, H. Putnam, J. Robinson, "The decision problem for exponential Diophantine equations", *Ann. of Math.* (2) 74 (1961), 425–436.
- Yu. V. Matiyasevich, "The Diophantineness of enumerable sets" (Russian), *Dokl. Akad. Nauk SSSR* 191 (1970), 279–282.
- S. Mazzanti, "Plain bases for classes of primitive recursive functions", *Math. Log. Q.* 48 (2002), 93–104.
- M. Boardman, "The egg-drop numbers", *Math. Mag.* 77 (2004), 368–372.
- D. Harvey, "Faster polynomial multiplication via multipoint Kronecker substitution", *J. Symbolic Comput.* 44 (2009), 1502–1510. [arXiv:0712.4046](https://arxiv.org/abs/0712.4046)
- J. M. Shunia, "Polynomial quotient rings and Kronecker substitution for deriving combinatorial identities", [arXiv:2404.00332](https://arxiv.org/abs/2404.00332) (2024).
- J. M. Shunia, L. Sauras-Altuzarra, "Arithmetic terms for multinomial coefficient sums", [arXiv:2312.00301](https://arxiv.org/abs/2312.00301) (version 12, 2025; first version 2023).
- M. Prunescu, L. Sauras-Altuzarra, "An arithmetic term for the factorial function", *Examples and Counterexamples* 5 (2024), 100136.
- M. Prunescu, L. Sauras-Altuzarra, "On the representation of C-recursive integer sequences by arithmetic terms", *J. Difference Equ. Appl.* 31 (2025), 1263–1285. [arXiv:2405.04083](https://arxiv.org/abs/2405.04083)
- M. Prunescu, L. Sauras-Altuzarra, J. M. Shunia, "A minimal substitution basis for the Kalmár elementary functions", [arXiv:2505.23787](https://arxiv.org/abs/2505.23787) (2025).

The bibliographic data was checked in December 2026 (Crossref, arXiv and Math-Net.Ru; for André only secondary sources). I have not read the following sources directly, and what is said about their content relies on secondary sources: André, Kronecker, Robinson, Davis–Putnam–Robinson, Matiyasevich, Mazzanti, Boardman. For Robinson, Mazzanti and Boardman I followed the accounts in the papers of Shunia, Sauras-Altuzarra and Prunescu listed above.
