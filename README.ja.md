# catalan-digit

**カタラン数を， $4^{n+1}$ 進法の 1 つの桁として表す式**です．[OEIS A000108](https://oeis.org/A000108) の式で，文章による証明と，Lean 4 による形式証明を載せています．同じ方法で得られる，中心二項係数（[OEIS A000984](https://oeis.org/A000984)）の式も載せています（[一般化](#一般化)）．

[English](README.md)

```math
C_n \;=\; \left\lceil \frac{4^{(n+1)(2n+1)}\,\bigl(4^{n+1}-2\bigr)}{\bigl(4^{n+1}-1\bigr)^{n+2}} \right\rceil \bmod 4^{n+1} \qquad (n \ge 0)
```

OEIS の記法では，次のとおりです．

    a(n) = ceiling(4^((n+1)*(2*n+1)) * (4^(n+1)-2) / (4^(n+1)-1)^(n+2)) mod 4^(n+1)

ここで $C_n = \binom{2n}{n}/(n+1)$ です．階乗も和も漸化式も使わず，決まった回数の基本的な演算だけで書けます．

## 仕組み

$(1-2x)/(1-x)^{n+2}$ をべき級数に展開すると， $x^0, \dots, x^n$ の係数はカタラン三角形（[A009766](https://oeis.org/A009766)）の第 $n$ 行になり， $x^n$ の係数が $C_n$ です． $B = 4^{n+1}$ として $x = 1/B$ を代入すると，これらの係数が $B$ 進法の桁として並びます．その次の項は 0 で，それより後の項は負です．負の項の和は $-1$ より大きいので，切り上げると消えます．こうして， $C_n$ が最後の桁として得られます．

例（ $n = 3$ ， $B = 256$ ）：切り上げの中身は $16975108.9997\ldots$ で， $16975109 = 1\cdot 256^3 + 3\cdot 256^2 + 5\cdot 256 + 5$ です．桁 $1, 3, 5, 5$ はカタラン三角形の第 3 行で，最後の桁が $C_3 = 5$ です．

## 一般化

基数は $4^{n+1}$ でなくてもかまいません．整数 $B \ge 3$ について， $(n, B) = (2, 3)$ の 1 つを除けば

```math
C_n = \left\lceil \frac{B^{2n+1}(B-2)}{(B-1)^{n+2}} \right\rceil \bmod B \qquad\Longleftrightarrow\qquad C_n < B
```

が成り立ちます．したがって，最小の基数は $n \ge 3$ のとき $C_n + 1$ です． $n$ の式で与えた 3 以上の基数は，上の例外を除いて，それが $C_n$ より大きいとき，かつそのときに限って使えます．とくに，より小さい基数 $B = 4^n$ でも，すべての $n \ge 1$ で成り立ちます．

    a(n) = ceiling(4^(n*(2*n+1)) * (4^n-2) / (4^n-1)^(n+2)) mod 4^n

また，式が成り立つときは，最後の桁だけでなく，切り上げた整数の $B$ 進法の桁がすべてカタラン三角形の第 $n$ 行になります．

同じ方法で，切り上げの代わりに切り捨てを使うと，中心二項係数（[OEIS A000984](https://oeis.org/A000984)）の式も得られます．

```math
\binom{2n}{n} = \left\lfloor \frac{4^{(n+1)(2n+1)}}{\bigl(4^{n+1}-1\bigr)^{n+1}} \right\rfloor \bmod 4^{n+1} \qquad (n \ge 0)
```

$4^{n+1}$ を一般の基数 $B \ge 2$ に置き換えると，この式が成り立つのは $B \ge \binom{2n+1}{n} + 2$ のとき，かつそのときに限ります．そのとき，切り捨てた整数の $B$ 進法の桁は $\binom{n+k}{k}$ （ $k = 0, \dots, n$ ）です．

## 内容

| | English | 日本語 |
| --- | --- | --- |
| 論文 | [paper/paper.pdf](paper/paper.pdf)（[LaTeX のソース](paper/paper.tex)） | |
| 証明 | [docs/proof.md](docs/proof.md) · [PDF](docs/proof.pdf) | [docs/proof.ja.md](docs/proof.ja.md) · [PDF](docs/proof.ja.pdf) |
| 背景・理論・応用 | [docs/background.md](docs/background.md) | [docs/background.ja.md](docs/background.ja.md) |
| Lean 4 による形式化 | [lean/CatalanDigit.lean](lean/CatalanDigit.lean) | |

- OEIS：カタラン数の式は，[A000108](https://oeis.org/A000108) の Formula の欄に載っています（2026 年 12 月に追加）．
- 証明の文書では，証明の各段階に，対応する Lean の行へのリンクを付けています．

## Lean

[lean/CatalanDigit.lean](lean/CatalanDigit.lean) では，次の定理を証明しています（Lean 4.36.0，Mathlib v4.36.0）．

| 定理 | 内容 |
| --- | --- |
| `catalan_eq_ceil_mod` | このページの冒頭の式（基数 $4^{n+1}$ ，すべての $n \ge 0$ ） |
| `catalan_eq_ceil_mod_iff` | $B \ge 3$ ， $(n, B) \ne (2, 3)$ のとき，基数 $B$ の式が成り立つことと $C_n < B$ は同値 |
| `catalan_eq_ceil_mod_four_pow` | 基数 $4^n$ の式（すべての $n \ge 1$ ） |
| `ceil_digit` | $B \ge 3$ ， $C_n < B$ ， $(n, B) \ne (2, 3)$ のとき，切り上げた整数の $B$ 進法の桁はすべてカタラン三角形の第 $n$ 行 |
| `catalan_triangle_digit` | 同じことを基数 $4^{n+1}$ について述べたもの |
| `centralBinom_eq_floor_mod` | 基数 $4^{n+1}$ での $\binom{2n}{n}$ の式（すべての $n \ge 0$ ） |
| `centralBinom_eq_floor_mod_iff` | $B \ge 2$ のとき，基数 $B$ での $\binom{2n}{n}$ の式が成り立つことと $B \ge \binom{2n+1}{n} + 2$ は同値 |
| `floor_digit` | $B \ge \binom{2n+1}{n} + 2$ のとき，切り捨てた整数の $B$ 進法の桁は $\binom{n+k}{k}$ （ $k = 0, \dots, n$ ） |

```lean
theorem catalan_eq_ceil_mod (n : ℕ) :
    (catalan n : ℤ) =
      ⌈(4 : ℝ) ^ ((n + 1) * (2 * n + 1)) * (4 ^ (n + 1) - 2) / (4 ^ (n + 1) - 1) ^ (n + 2)⌉
        % 4 ^ (n + 1)
```

`catalan` は Mathlib の定義です（漸化式 $C_{n+1} = \sum_{i=0}^{n} C_i C_{n-i}$ による）．`sorry` はなく，使っている公理は `propext`，`Classical.choice`，`Quot.sound` だけです．

証明を確かめるには，次のコマンドを順に実行します．

```bash
cd lean
```

```bash
lake exe cache get
```

```bash
lake build
```

[mise](https://mise.jdx.dev) を使う場合は，`mise run lean:build` で同じことができます．`mise run pdf` で証明の PDF を（Chrome か Edge が必要です），`mise run paper` で論文を作り直せます．

## ライセンス

- Lean のコードとスクリプト：[Apache License 2.0](LICENSE)
- 文書（`README.md`，`README.ja.md`，`docs/`，`paper/`）：[CC BY 4.0](LICENSE-CC-BY-4.0)

© 2026 Koya Iwamura
