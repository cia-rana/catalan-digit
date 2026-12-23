# カタラン数を「桁」として読み出す式の証明

[English](proof.md) · [PDF](proof.ja.pdf) · [背景](background.ja.md) · [Lean のソース](../lean/CatalanDigit.lean)

Lean 4 + Mathlib で形式化した証明（[`CatalanDigit.lean`](../lean/CatalanDigit.lean)）を，通常の数学の文章として書き直したものです．証明の各段階の終わりに，対応する Lean の行へのリンクを付けています．

- [定理](#定理)
- [例](#例)
- [1. 係数](#1-係数)
- [2. 級数展開](#2-級数展開)
- [3. 末尾の評価](#3-末尾の評価)
- [4. 切り上げと剰余](#4-切り上げと剰余)
- [5. 基数についての必要十分条件](#5-基数についての必要十分条件)
- [6. 基数 4ⁿ⁺¹ と 4ⁿ](#6-基数-4n1-と-4n)
- [7. 中心二項係数](#7-中心二項係数)
- [Lean との対応](#lean-との対応)

## 定理

> **定理 1．** すべての整数 $n \ge 0$ について， $B = 4^{n+1}$ とおくと，次が成り立ちます．
>
> ```math
> C_n \;=\; \left\lceil \frac{4^{(n+1)(2n+1)}\,\bigl(4^{n+1}-2\bigr)}{\bigl(4^{n+1}-1\bigr)^{n+2}} \right\rceil \bmod 4^{n+1}
> \;=\; \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil \bmod B .
> ```
>
> ここで $C_n = \binom{2n}{n}/(n+1)$ はカタラン数（[OEIS A000108](https://oeis.org/A000108)）です．
>
> Lean: [`catalan_eq_ceil_mod`](../lean/CatalanDigit.lean#L381-L392)

**考え方．** $(1-2x)/(1-x)^{n+2} = \sum_{k \ge 0} d_k x^k$ とべき級数に展開し， $x = 1/B$ を代入して $B^n$ を掛けます．

```math
\frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} = \sum_{k=0}^{\infty} d_k B^{\,n-k} .
```

$k \le n$ の項の和は整数で，その $B$ 進法の最後の桁は $d_n = C_n$ です．係数 $d_{n+1}$ は 0 で，それより後の係数は負ですが，その絶対値は 1 つ進むごとに高々 4 倍にしかなりません（補題 1.5）．そのため， $k > n$ の項の和は $-1$ より大きく 0 以下になり，切り上げると消えます．

基数は $4^{n+1}$ でなくてもかまいません．第 1〜4 節では，末尾についての条件のもとで，一般の基数 $B$ に対して式を証明します．第 5 節では，これを次の必要十分条件の形にします．

> **定理 2（基数についての必要十分条件）．** $n \ge 0$ とし， $B \ge 3$ を整数とします．ただし $(n, B) \ne (2, 3)$ とします．このとき
>
> ```math
> C_n = \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil \bmod B \qquad\Longleftrightarrow\qquad C_n < B .
> ```
>
> $(n, B) = (2, 3)$ では， $C_2 = 2 < 3$ ですが，式は成り立ちません．
>
> Lean: [`catalan_eq_ceil_mod_iff`](../lean/CatalanDigit.lean#L336-L368)， [`catalan_ne_ceil_mod_two_three`](../lean/CatalanDigit.lean#L370-L377)

したがって，最小の基数は $n \ge 3$ のとき $C_n + 1$ です（ $n = 0, 1, 2$ のときは $3, 3, 4$ ）．定理 1 は $B = 4^{n+1}$ の場合にあたります．基数 $4^n$ も， $n \ge 1$ であれば使えます（第 6 節の系 3）．

この方法が使えるのは，カタラン数だけではありません．第 7 節では，同じ方法を中心二項係数（[OEIS A000984](https://oeis.org/A000984)）に使って

```math
\binom{2n}{n} = \left\lfloor \frac{4^{(n+1)(2n+1)}}{\bigl(4^{n+1}-1\bigr)^{n+1}} \right\rfloor \bmod 4^{n+1} \qquad (n \ge 0)
```

を証明します．こちらについても，基数についての必要十分条件を示します（定理 4）．

**証明の構成．**

- 第 1 節で，係数 $d_k$ とカタラン数についての事実をまとめます．
- 第 2 節で，切り上げの中身を「整数 $N$ ＋末尾 $T$ 」の形に書き，第 3 節で末尾を評価します．
- 第 4 節で，末尾についての条件のもとで式を導きます（命題 5）．
- 第 5 節で定理 2 を，第 6 節で定理 1，系 3，すべての桁についての主張（命題 6）を証明します．
- 第 7 節で，定理 4 と，すべての桁についての対応する主張（命題 7）を証明します．

以下， $n$ と $B$ は整数とし， $b < 0$ のとき $\binom{a}{b} = 0$ とします．

## 例

$n = 2$ ， $B = 64$ のとき

```math
V = \frac{64^{5}\cdot 62}{63^{4}} = 4225.99872\ldots,\qquad \lceil V\rceil = 4226 = 1\cdot 64^2 + 2\cdot 64 + \mathbf{2},
```

なので， $4226 \bmod 64 = 2 = C_2$ です．64 進法の桁 1，2，2 は，このあと定義する係数 $d_0, d_1, d_2$ に一致します．

| $n$ | $B$ | $V$ | $\lceil V\rceil$ の $B$ 進法の桁 | $\lceil V\rceil \bmod B$ | $C_n$ |
| --- | --- | --- | --- | --- | --- |
| 0 | 4 | 0.888… | 1 | 1 | 1 |
| 1 | 16 | 16.9908… | 1, 1 | 1 | 1 |
| 2 | 64 | 4225.9987… | 1, 2, 2 | 2 | 2 |
| 3 | 256 | 16975108.9997… | 1, 3, 5, 5 | 5 | 5 |

## 1. 係数

$n$ を固定し，次の係数を定めます．

```math
c_m = \binom{m+n+1}{n+1},\qquad d_0 = c_0 = 1,\qquad d_{m+1} = c_{m+1} - 2c_m .
```

$c_m$ は $1/(1-x)^{n+2}$ の， $d_m$ は $(1-2x)/(1-x)^{n+2}$ の $x^m$ の係数です（第 2 節）．たとえば $n = 3$ のとき

```math
(c_0, c_1, c_2, \dots) = (1, 5, 15, 35, 70, 126, 210, \dots), \qquad (d_0, d_1, d_2, \dots) = (1, 3, 5, 5, 0, -14, -42, \dots)
```

です．ここで $d_3 = 5 = C_3$ ， $d_4 = 0$ ， $d_5 = -14 = -C_4$ となっています．以下の補題は，この例で見えていることを一般の $n$ について述べたものです．補題 1.1〜1.3 は $d_{n+1}$ までの係数を扱い，補題 1.4 と 1.5 は $d_{n+1}$ より後の係数を評価します．補題 1.6 と 1.7 は，カタラン数についての事実です．

（Lean: [`c`](../lean/CatalanDigit.lean#L43-L44)， [`d`](../lean/CatalanDigit.lean#L46-L49)）

### 補題 1.1（差の形）

```math
d_{m+1} = \binom{m+n+1}{n} - \binom{m+n+1}{n+1}.
```

*証明．* パスカルの公式により $c_{m+1} = \binom{m+n+2}{n+1} = \binom{m+n+1}{n} + \binom{m+n+1}{n+1}$ で， $c_m = \binom{m+n+1}{n+1}$ です．ここから $2c_m$ を引くと，求める式になります． ∎

（Lean: [`d_succ`](../lean/CatalanDigit.lean#L51-L59)）

二項係数の対称性により，補題 1.1 は

```math
d_k = \binom{n+k}{k} - \binom{n+k}{k-1} \qquad (k \ge 0)
```

とも書けます． $k = 0$ のときは $d_0 = 1$ です．これはカタラン三角形（[OEIS A009766](https://oeis.org/A009766)）の成分の式で，この成分は投票数とも呼ばれます．以下では，この形を $d_k$ の「投票数の形」と呼びます．

### 補題 1.2（最後の桁の次の係数は 0）

```math
d_{n+1} = \binom{2n+1}{n} - \binom{2n+1}{n+1} = 0 .
```

*証明．* 補題 1.1 で $m = n$ とし，二項係数の対称性 $\binom{2n+1}{n} = \binom{2n+1}{n+1}$ を使います． ∎

（Lean: [`d_n_succ`](../lean/CatalanDigit.lean#L61-L64)）

### 補題 1.3（最後の桁はカタラン数）

```math
d_n = C_n .
```

*証明．* $n = 0$ のときは $d_0 = 1 = C_0$ です． $n \ge 1$ のときは，補題 1.1 で $m = n-1$ とすると

```math
d_n = \binom{2n}{n} - \binom{2n}{n+1}
```

です． $(n+1)\binom{2n}{n+1} = n\binom{2n}{n}$ なので， $(n+1) d_n = (n+1)\binom{2n}{n} - n\binom{2n}{n} = \binom{2n}{n}$ ，すなわち $d_n = \binom{2n}{n}/(n+1) = C_n$ です． ∎

（Lean: [`d_n_eq_catalan`](../lean/CatalanDigit.lean#L145-L162)）

### 補題 1.4（末尾の係数は 0 以下）

すべての $j \ge 0$ について， $d_{j+n+2} \le 0$ です．

*証明．* $M = j + 2n + 2$ とおきます．補題 1.1 で $m = j + n + 1$ とすると， $d_{j+n+2} = \binom{M}{n} - \binom{M}{n+1}$ です．ここで

```math
\binom{M}{n+1}(n+1) = \binom{M}{n}(M-n),\qquad M - n = j + n + 2 \ge n + 1
```

なので， $\binom{M}{n}(n+1) \le \binom{M}{n+1}(n+1)$ ，したがって $\binom{M}{n} \le \binom{M}{n+1}$ です． ∎

（Lean: [`d_tail_nonpos`](../lean/CatalanDigit.lean#L66-L76)）

### 補題 1.5（末尾の係数の下限）

すべての $j \ge 0$ について

```math
d_{j+n+2} \;\ge\; -\,4^{j}\, C_{n+1}
```

が成り立ちます． $j = 0$ のときは等号が成り立ち， $d_{n+2} = -C_{n+1}$ です．

*証明．* $e_j = -d_{j+n+2} \ge 0$ ， $A_j = \binom{j+2n+2}{n+1}$ とおきます．補題 1.4 と同じ $M = j + 2n + 2$ について $\binom{M}{n}(j+n+2) = \binom{M}{n+1}(n+1)$ なので

```math
(j+n+2)\, e_j = (j+n+2)\binom{M}{n+1} - (n+1)\binom{M}{n+1} = (j+1)\, A_j . \qquad (1)
```

（Lean: [`d_tail_mul`](../lean/CatalanDigit.lean#L78-L88)）

$j = 0$ のとき，(1) は $(n+2) e_0 = \binom{2n+2}{n+1} = (n+2) C_{n+1}$ となるので， $e_0 = C_{n+1}$ です．

次に， $A_{j+1} (j+n+2) = A_j (j+2n+3)$ が成り立ちます．これと， $j$ および $j+1$ についての (1) から

```math
\begin{aligned}
(j+n+2)(j+n+3)\, e_{j+1} &= (j+2)(j+2n+3)\, A_j \\
&\le 4(j+1)(j+n+3)\, A_j = 4\,(j+n+2)(j+n+3)\, e_j
\end{aligned}
```

が得られます．不等号は， $j + 2 \le 2(j+1)$ と $j + 2n + 3 \le 2(j+n+3)$ から従います．よって $e_{j+1} \le 4 e_j$ で，帰納法により $e_j \le 4^j C_{n+1}$ です． ∎

（Lean: [`d_tail_step`](../lean/CatalanDigit.lean#L90-L119)， [`d_tail_ge`](../lean/CatalanDigit.lean#L121-L143)）

### 補題 1.6（カタラン数の大きさ）

```math
(n+1)\,C_n = \binom{2n}{n} \le 2^{2n} = 4^n .
```

特に $C_n \le 4^n < 4^{n+1}$ です．

*証明．* 等式は $C_n$ の定義です．不等式は， $\binom{2n}{n}$ が和 $\sum_{j=0}^{2n} \binom{2n}{j} = 2^{2n}$ の項の 1 つであることから従います． ∎

（Lean: [`succ_mul_catalan_le`](../lean/CatalanDigit.lean#L164-L168)）

### 補題 1.7（隣り合うカタラン数）

```math
(n+2)\, C_{n+1} = 2(2n+1)\, C_n , \qquad\text{よって}\qquad C_n \le C_{n+1} \le 4\, C_n .
```

*証明．* 等式は， $(n+1) C_n = \binom{2n}{n}$ と $(n+1)\binom{2n+2}{n+1} = 2(2n+1)\binom{2n}{n}$ から従います．不等式は， $n + 2 \le 2(2n+1) \le 4(n+2)$ から従います． ∎

（Lean: [`succ_succ_mul_catalan_succ`](../lean/CatalanDigit.lean#L170-L179)， [`catalan_succ_le`](../lean/CatalanDigit.lean#L181-L185)， [`catalan_le_succ`](../lean/CatalanDigit.lean#L187-L191)）

## 2. 級数展開

$0 \le r < 1$ のとき，負の二項級数の公式

```math
\sum_{m=0}^{\infty} \binom{m+n+1}{n+1} r^m = \frac{1}{(1-r)^{n+2}}
```

が成り立ちます（Mathlib の `hasSum_choose_mul_geometric_of_norm_lt_one` で $k = n+1$ ）．（Lean: [`hasSum_c`](../lean/CatalanDigit.lean#L195-L198)）

これに $1 - 2r$ を掛けて，係数をまとめると

```math
\sum_{m=0}^{\infty} d_m\, r^m = \frac{1-2r}{(1-r)^{n+2}} .
```

（Lean: [`hasSum_d`](../lean/CatalanDigit.lean#L200-L215)）

### 切り上げの中身を級数で表す

この節の残りと第 3 節，第 4 節では， $B \ge 5$ を整数とし， $r = 1/B$ とおきます．このとき $0 < r \le 1/5$ です．（級数は $B \ge 2$ であれば収束します． $B \ge 5$ という仮定が必要になるのは，公比 $4/B$ の等比級数を使う第 3 節です．）切り上げの中身 $V$ は

```math
V = \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} = B^{n}\cdot\frac{1-2r}{(1-r)^{n+2}} = \sum_{k=0}^{\infty} d_k\,B^{n}r^{k} = \sum_{k=0}^{\infty} d_k\,B^{\,n-k}
```

と書けます．（Lean: [`hVeq`](../lean/CatalanDigit.lean#L235-L240)， [`hFsum`](../lean/CatalanDigit.lean#L242-L243)）

この和を 3 つの部分に分けます．

```math
V = \underbrace{\sum_{k=0}^{n} d_k\,B^{\,n-k}}_{N} \;+\; \underbrace{d_{n+1}\,B^{-1}}_{=\,0\ (\text{補題 }1.2)} \;+\; \underbrace{\sum_{j=0}^{\infty} d_{j+n+2}\, r^{j+2}}_{T\ (\text{末尾})} .
```

$N$ は整数です．末尾の項がこの形になるのは， $Br = 1$ から $B^n r^{j+n+2} = r^{j+2}$ となるからです．（Lean: [`htail`](../lean/CatalanDigit.lean#L245)， [`hfin`](../lean/CatalanDigit.lean#L249-L257)， [`hterm`](../lean/CatalanDigit.lean#L259-L264)）

## 3. 末尾の評価

次を示します．

```math
-\frac{C_{n+1}}{B(B-4)} \;\le\; T \;\le\; 0 .
```

### 上からの評価

補題 1.4 により，各項 $d_{j+n+2} r^{j+2}$ は 0 以下なので， $T \le 0$ です．（Lean: [`htail_nonpos`](../lean/CatalanDigit.lean#L266-L270)）

### 下からの評価

$K = C_{n+1} r^2 = C_{n+1}/B^2$ とおきます．補題 1.5 により

```math
d_{j+n+2}\, r^{j+2} \;\ge\; -4^{j}\, C_{n+1}\, r^{j+2} = -K\,(4r)^{j}
```

です． $0 \le 4r < 1$ なので，等比級数の和をとると

```math
T \;\ge\; -\frac{K}{1-4r} = -\frac{C_{n+1}}{B(B-4)}
```

となります．特に， $C_{n+1} < B(B-4)$ ならば $-1 < T$ です．（Lean: [`htail_ge`](../lean/CatalanDigit.lean#L275-L291)， [`hK1`](../lean/CatalanDigit.lean#L293-L307)）

## 4. 切り上げと剰余

第 2 節と第 3 節から，末尾についての条件のもとで式が得られます．

> **命題 5．** $n \ge 0$ とし， $B \ge 5$ を整数とします． $C_{n+1} < B(B-4)$ かつ $C_n < B$ ならば
>
> ```math
> C_n = \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil \bmod B .
> ```
>
> Lean: [`catalan_eq_ceil_mod_of_lt`](../lean/CatalanDigit.lean#L315-L332)

*証明．* 第 3 節と仮定 $C_{n+1} < B(B-4)$ により， $-1 < T \le 0$ です． $V = N + T$ で $N$ は整数なので， $N - 1 < V \le N$ ，したがって

```math
\lceil V \rceil = N
```

です．（Lean: [`hceil`](../lean/CatalanDigit.lean#L310-L312)）

$N$ の最後の項を分けると

```math
N = B\cdot\sum_{k=0}^{n-1} d_k\,B^{\,n-1-k} \;+\; d_n
```

なので， $N \equiv d_n \pmod B$ です．補題 1.3 により $d_n = C_n$ です．仮定により $0 \le C_n < B$ なので， $\lceil V \rceil \bmod B = C_n$ となります． ∎

（Lean: [`hsplit`](../lean/CatalanDigit.lean#L322-L330)）

この証明のうち，次の 2 点は第 6 節で再び使います．

- 等式 $\lceil V \rceil = N$ に必要なのは， $B \ge 5$ と $C_{n+1} < B(B-4)$ だけです．
- 最後の段階で使ったのは， $N = B\cdot(\text{整数}) + d_n$ という形だけです．ほかの係数 $d_0, \dots, d_{n-1}$ が $B$ 未満であることは使っていません（実際には $B$ 未満です．第 6 節の命題 6）．

## 5. 基数についての必要十分条件

定理 2 を証明します． $B \ge 3$ を整数とします．

**必要性．** $B$ で割った余りは $B$ 未満です．したがって，式が成り立つなら $C_n < B$ です．

**十分性（ $B \ge 8$ の場合）．** $C_n < B$ と仮定します．補題 1.7 により

```math
C_{n+1} \le 4\, C_n \le 4(B-1) < B(B-4)
```

です．最後の不等号は $B^2 - 8B + 4 > 0$ と同値で， $B \ge 8$ のとき成り立ちます．よって，命題 5 を使えます．

**十分性（ $3 \le B \le 7$ の場合）．** $C_n < B$ と仮定します． $C_4 = 14$ で，カタラン数は $n$ が増えても減らない（補題 1.7）ので， $n \le 3$ です．残る $(n, B)$ は 17 組で，これらは直接計算して確かめます．

| $n$ | $C_n$ | $B$ | $V$ | $\lceil V \rceil$ | $\lceil V \rceil \bmod B$ | |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 3, 4, 5, 6, 7 | 3/4, 8/9, 15/16, 24/25, 35/36 | 1, 1, 1, 1, 1 | 1, 1, 1, 1, 1 | 成り立つ |
| 1 | 1 | 3, 4, 5, 6, 7 | 27/8, 128/27, 375/64, 864/125, 1715/216 | 4, 5, 6, 7, 8 | 1, 1, 1, 1, 1 | 成り立つ |
| 2 | 2 | 3 | 243/16 | 16 | 1 | **成り立たない** |
| 2 | 2 | 4, 5, 6, 7 | 2048/81, 9375/256, 31104/625, 84035/1296 | 26, 37, 50, 65 | 2, 2, 2, 2 | 成り立つ |
| 3 | 5 | 6, 7 | 1119744/3125, 4117715/7776 | 359, 530 | 5, 5 | 成り立つ |

$\lceil V \rceil \bmod B$ の列は， $(n, B) = (2, 3)$ の行を除いて $C_n$ に一致します． $(n, B) = (2, 3)$ では $\lceil V \rceil \bmod 3 = 1 \ne 2$ です． ∎

（Lean: [`catalan_eq_ceil_mod_iff`](../lean/CatalanDigit.lean#L336-L368)， [`catalan_ne_ceil_mod_two_three`](../lean/CatalanDigit.lean#L370-L377)）

**補足．**

- $B = 2$ のときは切り上げの中身が $0$ になるので，どの $n$ でも式は成り立ちません． $B = 1$ のときは分母が 0 になります．
- $(n, B) = (2, 3)$ のときは，末尾が $T = 243/16 - 17 = -29/16 < -1$ となります．そのため，切り上げた値は $N$ ではなく $N - 1$ です．
- 最小の基数は， $n \ge 3$ のとき $C_n + 1$ です．ただし，これを使うには $C_n$ をあらかじめ知っている必要があります．定理 2 が役に立つのは， $n$ の式で与えた基数 $b(n) \ge 3$ に対してです．このような基数は，例外 $(n, b(n)) = (2, 3)$ を除いて， $b(n) > C_n$ のとき，かつそのときに限って使えます．

## 6. 基数 $4^{n+1}$ と $4^n$

*定理 1 の証明．* $B = 4^{n+1}$ とします． $B \ge 4$ なので $(n, B) \ne (2, 3)$ で，補題 1.6 により $C_n \le 4^n < B$ です．したがって定理 2 を使えます．また， $4^{(n+1)(2n+1)} = B^{2n+1}$ です． ∎

（Lean: [`catalan_eq_ceil_mod`](../lean/CatalanDigit.lean#L381-L392)）

この基数では， $n \ge 1$ のとき， $C_{n+1} \le 4^{n+1} = B$ から $T \ge -1/(B-4) \ge -1/12$ となります．さらに， $\lceil V \rceil$ の $B$ 進法の桁は $d_0, \dots, d_n$ ，つまりカタラン三角形の第 $n$ 行に一致します（後の命題 6）．

> **系 3（基数 $4^n$ ）．** すべての整数 $n \ge 1$ について
>
> ```math
> C_n \;=\; \left\lceil \frac{4^{n(2n+1)}\,\bigl(4^{n}-2\bigr)}{\bigl(4^{n}-1\bigr)^{n+2}} \right\rceil \bmod 4^{n} .
> ```
>
> （ $n = 0$ のときは基数が $B = 1$ となり，分母が 0 になります．）
>
> Lean: [`catalan_eq_ceil_mod_four_pow`](../lean/CatalanDigit.lean#L394-L404)

*証明．* $B = 4^n$ とします． $n \ge 1$ なので $B \ge 4$ です．補題 1.6 により $(n+1) C_n \le 4^n$ です． $n + 1 \ge 2$ なので $2C_n \le 4^n$ ，したがって $C_n < 4^n = B$ です．よって定理 2 を使えます．また， $4^{n(2n+1)} = B^{2n+1}$ です． ∎

例：

| $n$ | $B$ | $V$ | $\lceil V\rceil$ の $B$ 進法の桁 | $\lceil V\rceil \bmod B$ | $C_n$ |
| --- | --- | --- | --- | --- | --- |
| 1 | 4 | 4.7407… | 1, 1 | 1 | 1 |
| 2 | 16 | 289.9765… | 1, 2, 2 | 2 | 2 |
| 3 | 64 | 274756.9964… | 1, 3, 5, 5 | 5 | 5 |
| 4 | 256 | 4362669581.9993… | 1, 4, 9, 14, 14 | 14 | 14 |

### すべての桁

式が成り立つときは，最後の桁だけでなく， $\lceil V \rceil$ の $B$ 進法の桁をすべて読み取れます．

> **命題 6（すべての桁）．** $n \ge 0$ とし， $B \ge 3$ を $C_n < B$ を満たす整数とします．ただし $(n, B) \ne (2, 3)$ とします．このとき
>
> ```math
> \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil = \sum_{k=0}^{n} d_k B^{\,n-k}, \qquad 0 \le d_k < B
> ```
>
> が成り立ちます．つまり， $0 \le k \le n$ について， $B$ 進法での $B^{n-k}$ の位の桁は $d_k = \binom{n+k}{k} - \binom{n+k}{k-1}$ です．これらの桁は，カタラン三角形の第 $n$ 行をなします．特に， $B = 4^{n+1}$ のときは，すべての $n \ge 0$ でこれが成り立ちます．
>
> Lean: [`ceil_digit`](../lean/CatalanDigit.lean#L529-L549)， [`catalan_triangle_digit`](../lean/CatalanDigit.lean#L551-L565)

条件 $C_n < B$ は，これ以上弱められません． $d_n = C_n$ が桁でなければならないからです．したがって，定理 2 と合わせると，すべての桁を読み取れるのは， $C_n$ の式が成り立つとき，かつそのときに限ります．

*証明．* **桁が $B$ 未満であること．** 次を示します．

```math
0 \le d_0 \le d_1 \le \dots \le d_n = C_n .
```

この段階では， $n$ への依存を明示するために， $d_k$ を $d_k^{(n)}$ と書きます．まず， $0 \le k \le n$ のとき $d_k^{(n)} \ge 0$ です． $k = 0$ のときは明らかです． $k = m + 1 \le n$ のとき，補題 1.1 により $d_{m+1}^{(n)} = \binom{m+n+1}{n} - \binom{m+n+1}{n+1}$ です．ここで $(n+1)\binom{m+n+1}{n+1} = (m+1)\binom{m+n+1}{n}$ で， $m + 1 \le n + 1$ なので， $\binom{m+n+1}{n+1} \le \binom{m+n+1}{n}$ です．（Lean: [`d_digit_bounds`](../lean/CatalanDigit.lean#L411-L429)）

次に，第 1 節の「投票数の形」の 2 つの項にそれぞれパスカルの公式を使うと

```math
d_k^{(n)} = d_{k-1}^{(n)} + d_k^{(n-1)} \qquad (n \ge 1,\ k \ge 1)
```

が得られます． $1 \le k \le n$ のとき，右辺の第 2 項は 0 以上です． $k \le n - 1$ のときは上で示したとおりで， $k = n$ のときは補題 1.2 により $d_n^{(n-1)} = 0$ だからです．よって $d_{k-1}^{(n)} \le d_k^{(n)}$ です．補題 1.3 により $d_n^{(n)} = C_n$ なので， $0 \le d_k \le C_n < B$ です．（Lean: [`d_rec`](../lean/CatalanDigit.lean#L465-L475)， [`d_le_succ`](../lean/CatalanDigit.lean#L477-L486)， [`d_le_catalan`](../lean/CatalanDigit.lean#L488-L501)）

**$B \ge 8$ のとき，切り上げた値が $N$ であること．** 補題 1.7 により $C_{n+1} \le 4 C_n \le 4(B-1) < B(B-4)$ です．したがって，命題 5 の後に述べた 1 点目により， $\lceil V \rceil = N$ です．（Lean: [`ceil_eq_sum`](../lean/CatalanDigit.lean#L219-L313)）

**$3 \le B \le 7$ のとき，切り上げた値が $N$ であること．** 第 5 節と同じく， $n \le 3$ です． $n = 0, 1, 2, 3$ のとき，整数 $N$ はそれぞれ

```math
1, \qquad B + 1, \qquad B^2 + 2B + 2, \qquad B^3 + 3B^2 + 5B + 5
```

です．これは，第 5 節の表にある $\lceil V \rceil$ の値と， $(n, B) = (2, 3)$ の行を除いて一致します． $(n, B) = (2, 3)$ では $N = 17$ です．（Lean: [`ceil_eq_sum_of_lt`](../lean/CatalanDigit.lean#L503-L527)）

$0 \le d_k < B$ なので，等式 $\lceil V \rceil = \sum_{k=0}^{n} d_k B^{n-k}$ は， $\lceil V \rceil$ の $B$ 進法での表示になっています．

**基数 $4^{n+1}$ の場合．** このとき $B \ge 4$ で，補題 1.6 により $C_n \le 4^n < B$ です． ∎

## 7. 中心二項係数

同じ方法は，級数 $1/(1-x)^{n+1} = \sum_{k \ge 0} \binom{n+k}{k} x^k$ にも使えます．この級数の係数はすべて正なので，末尾も正になります．そのため，切り上げの代わりに切り捨てを使います．

> **定理 4（中心二項係数）．** $n \ge 0$ とし， $B \ge 2$ を整数とします．このとき
>
> ```math
> \binom{2n}{n} = \left\lfloor \frac{B^{2n+1}}{(B-1)^{n+1}} \right\rfloor \bmod B \qquad\Longleftrightarrow\qquad B \ge \binom{2n+1}{n} + 2 .
> ```
>
> 特に，すべての $n \ge 0$ について
>
> ```math
> \binom{2n}{n} = \left\lfloor \frac{4^{(n+1)(2n+1)}}{\bigl(4^{n+1}-1\bigr)^{n+1}} \right\rfloor \bmod 4^{n+1}
> ```
>
> が成り立ちます（[OEIS A000984](https://oeis.org/A000984)）．
>
> Lean: [`centralBinom_eq_floor_mod_iff`](../lean/CatalanDigit.lean#L767-L853)， [`centralBinom_eq_floor_mod`](../lean/CatalanDigit.lean#L855-L868)

定理 2 と違って，例外はありません．また，条件の境目を決めるのは $\binom{2n}{n}$ そのものではなく，末尾の最初の係数 $\binom{2n+1}{n}$ です．定理 4 は，7.1〜7.4 節で証明します．

### 7.1 末尾

$B \ge 3$ とし， $r = 1/B$ とおきます．第 2 節と同じように

```math
\frac{B^{2n+1}}{(B-1)^{n+1}} = \frac{B^n}{(1-r)^{n+1}} = \sum_{k=0}^{\infty} \binom{n+k}{k} B^{\,n-k} = N' + T'
```

と書けます．ここで

```math
N' = \sum_{k=0}^{n} \binom{n+k}{k} B^{\,n-k}, \qquad T' = \sum_{j=0}^{\infty} a_j\, r^{j+1}, \qquad a_j = \binom{j+2n+1}{n}
```

です． $N'$ の最後の項は $\binom{2n}{n}$ で，ほかの項は $B$ の倍数なので， $N' \equiv \binom{2n}{n} \pmod B$ です．

係数は $(j+n+2) a_{j+1} = (j+2n+2) a_j < 2(j+n+2) a_j$ を満たします．したがって $a_{j+1} < 2 a_j$ で， $a_j \le 2^j a_0$ が成り立ちます．特に $a_1 < 2 a_0$ です（下の (2) で，上からの評価に等号が付かないのは，このためです）．（Lean: [`choose_tail_le`](../lean/CatalanDigit.lean#L572-L590)， [`choose_tail_one_lt`](../lean/CatalanDigit.lean#L592-L602)）

$T'$ の項はすべて正です．下からの評価には最初の 2 項だけを使い，上からの評価には公比 $2r < 1$ の等比級数との比較を使うと

```math
\frac{a_0}{B} + \frac{a_1}{B^2} \;\le\; T' \;<\; \frac{a_0\, r}{1-2r} = \frac{a_0}{B-2} \qquad (2)
```

となります．（Lean: [`centralBinom_split`](../lean/CatalanDigit.lean#L738-L746)）

### 7.2 十分性

$B \ge a_0 + 2$ とします．このとき $B \ge 3$ です．(2) により $0 \le T' < 1$ なので， $\lfloor N' + T' \rfloor = N'$ です．さらに $\binom{2n}{n} \le \binom{2n+1}{n} = a_0 < B$ なので， $N'$ を $B$ で割った余りは $\binom{2n}{n}$ です．（Lean: [`centralBinom_eq_floor_mod_of_le`](../lean/CatalanDigit.lean#L748-L765)）

### 7.3 必要性

$2 \le B \le a_0 + 1$ とし，式が成り立つと仮定します． $B$ で割った余りは $B$ 未満なので， $\binom{2n}{n} < B$ です．次の 3 つの場合に分けると，どの場合も矛盾が生じます．

- **$n = 0$ のとき．** $a_0 = 1$ なので $B = 2$ です．しかし $\lfloor 2/1 \rfloor \bmod 2 = 0 \ne 1$ です．
- **$n \ge 1$ ， $B \le 3$ のとき．** $2 \le \binom{2n}{n} < B$ なので， $B = 3$ で $\binom{2n}{n} = 2$ ，つまり $n = 1$ です．しかし $\lfloor 27/4 \rfloor \bmod 3 = 6 \bmod 3 = 0 \ne 2$ です．
- **$n \ge 1$ ， $B \ge 4$ のとき．** $(n+2) a_1 = (2n+2) a_0$ と $n \ge 1$ から $a_1 \ge a_0 + 1 \ge B$ です．これと $a_0 \ge B - 1$ から $a_0 B + a_1 \ge (B-1)B + B = B^2$ となり，(2) により $T' \ge 1$ です．一方， $(n+1) a_0 = (2n+1)\binom{2n}{n}$ から $a_0 \le 2\binom{2n}{n} \le 2(B-1) \le B(B-2)$ なので，(2) により $T' < B$ です．したがって $\lfloor N' + T' \rfloor = N' + t$ （ $1 \le t \le B - 1$ ）となり，これは $B$ を法として $\binom{2n}{n}$ と合同になりません．

（Lean: [`choose_tail_one_gt`](../lean/CatalanDigit.lean#L604-L612)， [`choose_tail_zero_le`](../lean/CatalanDigit.lean#L614-L624)， [`centralBinom_eq_floor_mod_iff`](../lean/CatalanDigit.lean#L767-L853)）

### 7.4 基数 $4^{n+1}$

$\binom{2n+1}{n}$ と $\binom{2n+1}{n+1}$ は等しく，どちらも和 $\sum_{j} \binom{2n+1}{j} = 2^{2n+1}$ の項です．したがって $2a_0 \le 2^{2n+1}$ ，すなわち $a_0 \le 4^n$ です．また $4^n + 2 \le 4^{n+1}$ なので， $B = 4^{n+1}$ は条件を満たします． ∎

（Lean: [`centralBinom_eq_floor_mod`](../lean/CatalanDigit.lean#L855-L868)）

### 7.5 すべての桁

カタラン数の場合と同じく，式が成り立つときは，切り捨てた整数の $B$ 進法の桁をすべて読み取れます．桁は $\binom{n}{0}, \binom{n+1}{1}, \dots, \binom{2n}{n}$ で，パスカルの三角形を斜めにたどった列になります．

> **命題 7（すべての桁，中心二項係数）．** $n \ge 0$ とし， $B \ge \binom{2n+1}{n} + 2$ を整数とします．このとき
>
> ```math
> \left\lfloor \frac{B^{2n+1}}{(B-1)^{n+1}} \right\rfloor = \sum_{k=0}^{n} \binom{n+k}{k} B^{\,n-k}, \qquad 0 \le \binom{n+k}{k} < B
> ```
>
> が成り立ちます．つまり， $0 \le k \le n$ について， $B$ 進法での $B^{n-k}$ の位の桁は $\binom{n+k}{k}$ です．特に， $B = 4^{n+1}$ のときは，すべての $n \ge 0$ でこれが成り立ちます．
>
> Lean: [`floor_digit`](../lean/CatalanDigit.lean#L886-L912)， [`floor_digit_four_pow`](../lean/CatalanDigit.lean#L914-L927)

定理 4 により， $B$ についての条件は，これ以上弱められません．

*証明．* 7.2 節により， $\lfloor N' + T' \rfloor = N' = \sum_{k=0}^{n} \binom{n+k}{k} B^{n-k}$ です． $0 \le k \le n$ のとき

```math
\binom{n+k}{k} = \binom{n+k}{n} \le \binom{2n}{n} \le a_0 < B
```

なので，これが $B$ 進法での表示になっています．基数 $4^{n+1}$ が条件を満たすことは，7.4 節で示しました． ∎

（Lean: [`centralBinom_sum_add_tail`](../lean/CatalanDigit.lean#L626-L722)， [`floor_eq_sum`](../lean/CatalanDigit.lean#L872-L884)）

## Lean との対応

下の表にある名前空間 `CatalanDigit` の宣言は，すべて `lake build` で検証しています（Lean 4.36.0，Mathlib v4.36.0）．主なものは `catalan_eq_ceil_mod`，`catalan_eq_ceil_mod_iff`，`catalan_eq_ceil_mod_four_pow`，`ceil_digit`，`centralBinom_eq_floor_mod_iff`，`centralBinom_eq_floor_mod`，`floor_digit` です．`sorry` はなく，使っている公理は `propext`，`Classical.choice`，`Quot.sound` だけです．

Mathlib の `catalan` は，漸化式 $C_{n+1} = \sum_{i=0}^{n} C_i C_{n-i}$ で定義されています．二項係数を使った表示 $(n+1) C_n = \binom{2n}{n}$ には，Mathlib の定理 `succ_mul_catalan_eq_centralBinom` を使っています．

| この文書 | Lean |
| --- | --- |
| 係数 $c_m$ ， $d_m$ | [`c`](../lean/CatalanDigit.lean#L43-L44)， [`d`](../lean/CatalanDigit.lean#L46-L49) |
| 補題 1.1 | [`d_succ`](../lean/CatalanDigit.lean#L51-L59) |
| 補題 1.2 | [`d_n_succ`](../lean/CatalanDigit.lean#L61-L64) |
| 補題 1.3 | [`d_n_eq_catalan`](../lean/CatalanDigit.lean#L145-L162) |
| 補題 1.4 | [`d_tail_nonpos`](../lean/CatalanDigit.lean#L66-L76) |
| 補題 1.5 | [`d_tail_mul`](../lean/CatalanDigit.lean#L78-L88)， [`d_tail_step`](../lean/CatalanDigit.lean#L90-L119)， [`d_tail_ge`](../lean/CatalanDigit.lean#L121-L143) |
| 補題 1.6 | [`succ_mul_catalan_le`](../lean/CatalanDigit.lean#L164-L168) |
| 補題 1.7 | [`succ_succ_mul_catalan_succ`](../lean/CatalanDigit.lean#L170-L179)， [`catalan_succ_le`](../lean/CatalanDigit.lean#L181-L185)， [`catalan_le_succ`](../lean/CatalanDigit.lean#L187-L191) |
| 第 2 節の級数 | [`hasSum_c`](../lean/CatalanDigit.lean#L195-L198)， [`hasSum_d`](../lean/CatalanDigit.lean#L200-L215) |
| $V$ の級数， $N$ ，末尾の項 | [`hVeq`](../lean/CatalanDigit.lean#L235-L240)， [`hfin`](../lean/CatalanDigit.lean#L249-L257)， [`hterm`](../lean/CatalanDigit.lean#L259-L264) |
| 第 3 節 | [`htail_nonpos`](../lean/CatalanDigit.lean#L266-L270)， [`htail_ge`](../lean/CatalanDigit.lean#L275-L291)， [`hK1`](../lean/CatalanDigit.lean#L293-L307) |
| 第 4 節 | [`hceil`](../lean/CatalanDigit.lean#L310-L312)， [`hsplit`](../lean/CatalanDigit.lean#L322-L330) |
| 命題 5 | [`catalan_eq_ceil_mod_of_lt`](../lean/CatalanDigit.lean#L315-L332) |
| 定理 2（必要十分条件） | [`catalan_eq_ceil_mod_iff`](../lean/CatalanDigit.lean#L336-L368)， [`catalan_ne_ceil_mod_two_three`](../lean/CatalanDigit.lean#L370-L377) |
| 定理 1（基数 $4^{n+1}$ ） | [`catalan_eq_ceil_mod`](../lean/CatalanDigit.lean#L381-L392) |
| 命題 6（すべての桁） | [`d_digit_bounds`](../lean/CatalanDigit.lean#L411-L429)， [`d_rec`](../lean/CatalanDigit.lean#L465-L475)， [`d_le_succ`](../lean/CatalanDigit.lean#L477-L486)， [`d_le_catalan`](../lean/CatalanDigit.lean#L488-L501)， [`ceil_eq_sum`](../lean/CatalanDigit.lean#L219-L313)， [`ceil_eq_sum_of_lt`](../lean/CatalanDigit.lean#L503-L527)， [`ceil_digit`](../lean/CatalanDigit.lean#L529-L549)， [`catalan_triangle_digit`](../lean/CatalanDigit.lean#L551-L565) |
| 系 3（基数 $4^n$ ） | [`catalan_eq_ceil_mod_four_pow`](../lean/CatalanDigit.lean#L394-L404) |
| 定理 4（中心二項係数） | [`choose_tail_le`](../lean/CatalanDigit.lean#L572-L590)， [`choose_tail_one_lt`](../lean/CatalanDigit.lean#L592-L602)， [`choose_tail_one_gt`](../lean/CatalanDigit.lean#L604-L612)， [`choose_tail_zero_le`](../lean/CatalanDigit.lean#L614-L624)， [`centralBinom_split`](../lean/CatalanDigit.lean#L738-L746)， [`centralBinom_eq_floor_mod_of_le`](../lean/CatalanDigit.lean#L748-L765)， [`centralBinom_eq_floor_mod_iff`](../lean/CatalanDigit.lean#L767-L853)， [`centralBinom_eq_floor_mod`](../lean/CatalanDigit.lean#L855-L868) |
| 命題 7（すべての桁，中心二項係数） | [`centralBinom_sum_add_tail`](../lean/CatalanDigit.lean#L626-L722)， [`floor_eq_sum`](../lean/CatalanDigit.lean#L872-L884)， [`floor_digit`](../lean/CatalanDigit.lean#L886-L912)， [`floor_digit_four_pow`](../lean/CatalanDigit.lean#L914-L927) |

Lean では，第 5 節と第 6 節の小さい基数（ $3 \le B \le 7$ ）の場合を，場合分けと `norm_num` による計算で確かめています．
