/-
Copyright (c) 2026 Koya Iwamura. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
A formula for the Catalan numbers (OEIS A000108) as a base-4^(n+1) digit:

  a(n) = ceiling(4^((n+1)*(2*n+1)) * (4^(n+1)-2) / (4^(n+1)-1)^(n+2)) mod 4^(n+1).

Proof outline (B the base, r = 1/B):
* (1-2x)/(1-x)^(n+2) = Σ d(k) x^k, where d(0) = 1 and
  d(m+1) = binomial(m+n+1, n) - binomial(m+n+1, n+1).
* The value inside the ceiling is B^n * (1-2r)/(1-r)^(n+2) = Σ B^n d(k) r^k.
* The terms k ≤ n give the integer N = Σ_{k ≤ n} d(k) B^(n-k); the term k = n+1 is 0.
* The tail coefficients satisfy -4^j * catalan (n+1) ≤ d(j+n+2) ≤ 0, so the tail
  lies in [-K/(1-4r), 0] with K = catalan (n+1) / B^2.  It is greater than -1,
  and the ceiling is N, as long as catalan (n+1) < B (B - 4).
* N mod B = d(n) = catalan n, as long as catalan n < B.

For B ≥ 8 the condition on the tail follows from catalan n < B, and the bases
3 ≤ B ≤ 7 are checked directly.  The result (`catalan_eq_ceil_mod_iff`) is that,
for B ≥ 3 and (n, B) ≠ (2, 3), the formula holds if and only if catalan n < B.
The base B = 4^(n+1) (`catalan_eq_ceil_mod`) and, for n ≥ 1, the base B = 4^n
(`catalan_eq_ceil_mod_four_pow`) are special cases.
Under the same condition, all the base-B digits of the ceiling are the
coefficients d(0), …, d(n), that is, row n of Catalan's triangle (`ceil_digit`).
The last section applies the same method to 1/(1-x)^(n+1) and proves the formula

  binomial(2n, n) = floor(4^((n+1)*(2*n+1)) / (4^(n+1)-1)^(n+1)) mod 4^(n+1)

for the central binomial coefficients (OEIS A000984) (`centralBinom_eq_floor_mod`).
For a base B ≥ 2 in place of 4^(n+1), that formula holds if and only if
binomial(2n+1, n) + 2 ≤ B (`centralBinom_eq_floor_mod_iff`), and then the base-B
digits of the floor are binomial(n+k, k), k = 0, …, n (`floor_digit`).
-/
import Mathlib

open Finset

namespace CatalanDigit

/-- Coefficient of `x^m` in `1/(1-x)^(n+2)`. -/
def c (n m : ℕ) : ℕ := (m + (n + 1)).choose (n + 1)

/-- Coefficient of `x^m` in `(1-2x)/(1-x)^(n+2)`. -/
def d (n : ℕ) : ℕ → ℤ
  | 0 => c n 0
  | m + 1 => (c n (m + 1) : ℤ) - 2 * c n m

lemma d_succ (n m : ℕ) :
    d n (m + 1) = ((m + n + 1).choose n : ℤ) - (m + n + 1).choose (n + 1) := by
  have h : c n (m + 1) = (m + n + 1).choose n + (m + n + 1).choose (n + 1) := by
    rw [c, show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, Nat.choose_succ_succ]
  have h' : c n m = (m + n + 1).choose (n + 1) := by
    rw [c, show m + (n + 1) = m + n + 1 by omega]
  simp only [d, h, h']
  push_cast
  ring

/-- The coefficient `d(n+1)` vanishes. -/
lemma d_n_succ (n : ℕ) : d n (n + 1) = 0 := by
  rw [d_succ, show n + n + 1 = 2 * n + 1 by omega, Nat.choose_symm_half]
  simp

/-- The tail coefficients `d(k)`, `k ≥ n+2`, are not positive. -/
lemma d_tail_nonpos (n j : ℕ) : d n (j + (n + 2)) ≤ 0 := by
  rw [show j + (n + 2) = (j + n + 1) + 1 by omega, d_succ]
  set M := j + n + 1 + n + 1
  -- `C(M, n+1) * (n+1) = C(M, n) * (M-n)` and `n+1 ≤ M-n`
  have hrel := Nat.choose_succ_right_eq M n
  have hle : M.choose n ≤ M.choose (n + 1) :=
    Nat.le_of_mul_le_mul_right (c := n + 1)
      (by rw [hrel]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.succ_pos n)
  have : ((M.choose n : ℕ) : ℤ) ≤ (M.choose (n + 1) : ℕ) := by exact_mod_cast hle
  linarith

/-- Closed form of the tail coefficients:
`(j+n+2) * |d(j+n+2)| = (j+1) * C(j+2n+2, n+1)`. -/
lemma d_tail_mul (n j : ℕ) :
    ((j : ℤ) + n + 2) * -(d n (j + (n + 2))) = (j + 1) * ((j + 2 * n + 2).choose (n + 1) : ℤ) := by
  rw [show j + (n + 2) = (j + n + 1) + 1 by omega, d_succ,
    show j + n + 1 + n + 1 = j + 2 * n + 2 by omega]
  have hrel := Nat.choose_succ_right_eq (j + 2 * n + 2) n
  rw [show j + 2 * n + 2 - n = j + n + 2 by omega] at hrel
  have hrel' : ((j + 2 * n + 2).choose (n + 1) : ℤ) * (n + 1) =
      (j + 2 * n + 2).choose n * (j + n + 2) := by exact_mod_cast hrel
  linear_combination hrel'

/-- Consecutive tail coefficients grow by a factor of at most 4. -/
lemma d_tail_step (n j : ℕ) : -(d n (j + 1 + (n + 2))) ≤ 4 * -(d n (j + (n + 2))) := by
  have h1 := d_tail_mul n j
  have h2 := d_tail_mul n (j + 1)
  have h3 : ((j + 1 + 2 * n + 2).choose (n + 1) : ℤ) * (j + n + 2) =
      (j + 2 * n + 2).choose (n + 1) * (j + 2 * n + 3) := by
    have := Nat.choose_mul_succ_eq (j + 2 * n + 2) (n + 1)
    rw [show j + 2 * n + 2 + 1 - (n + 1) = j + n + 2 by omega] at this
    rw [show j + 1 + 2 * n + 2 = j + 2 * n + 2 + 1 by omega]
    have h : ((j + 2 * n + 2).choose (n + 1) : ℤ) * (j + 2 * n + 2 + 1) =
        (j + 2 * n + 2 + 1).choose (n + 1) * (j + n + 2) := by exact_mod_cast this
    linear_combination -h
  push_cast at h2
  set x := -(d n (j + (n + 2)))
  set y := -(d n (j + 1 + (n + 2)))
  set A := ((j + 2 * n + 2).choose (n + 1) : ℤ)
  set A' := ((j + 1 + 2 * n + 2).choose (n + 1) : ℤ)
  have hA : 0 ≤ A := by positivity
  have key : ((j : ℤ) + n + 2) * ((j + n + 3) * (4 * x - y)) =
      A * (4 * (j + 1) * (j + n + 3) - (j + 2) * (j + 2 * n + 3)) := by
    linear_combination 4 * ((j : ℤ) + n + 3) * h1 - ((j : ℤ) + n + 2) * h2 - ((j : ℤ) + 2) * h3
  have hpos : 0 ≤ A * (4 * ((j : ℤ) + 1) * (j + n + 3) - (j + 2) * (j + 2 * n + 3)) := by
    apply mul_nonneg hA
    have hj : (0 : ℤ) ≤ j := by positivity
    have hn : (0 : ℤ) ≤ n := by positivity
    nlinarith [mul_nonneg hj hj, mul_nonneg hj hn]
  rw [← key] at hpos
  have h4 := nonneg_of_mul_nonneg_right hpos (by positivity : (0 : ℤ) < (j : ℤ) + n + 2)
  have h5 := nonneg_of_mul_nonneg_right h4 (by positivity : (0 : ℤ) < (j : ℤ) + n + 3)
  linarith

/-- Lower bound for the tail coefficients: `|d(j+n+2)| ≤ 4^j * catalan (n+1)`,
with equality for `j = 0`. -/
lemma d_tail_ge (n j : ℕ) : -((4 : ℤ) ^ j * catalan (n + 1)) ≤ d n (j + (n + 2)) := by
  suffices h : -(d n (j + (n + 2))) ≤ (4 : ℤ) ^ j * catalan (n + 1) by linarith
  induction j with
  | zero =>
    have h1 := d_tail_mul n 0
    have hc := succ_mul_catalan_eq_centralBinom (n + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at hc
    have hc' : ((n : ℤ) + 1 + 1) * catalan (n + 1) = ((2 * (n + 1)).choose (n + 1) : ℕ) := by
      exact_mod_cast hc
    rw [show 0 + 2 * n + 2 = 2 * (n + 1) by omega] at h1
    push_cast at h1 hc'
    have hpos : (0 : ℤ) < (n : ℤ) + 2 := by positivity
    have : ((n : ℤ) + 2) * -(d n (0 + (n + 2))) = (n + 2) * catalan (n + 1) := by
      linear_combination h1 - hc'
    have := mul_left_cancel₀ hpos.ne' this
    rw [pow_zero, one_mul]
    exact this.le
  | succ j ih =>
    have := d_tail_step n j
    rw [pow_succ]
    linarith

lemma d_n_eq_catalan (n : ℕ) : d n n = catalan n := by
  cases n with
  | zero => simp [d, c]
  | succ m =>
    rw [d_succ, show m + (m + 1) + 1 = 2 * (m + 1) by omega]
    have hc := succ_mul_catalan_eq_centralBinom (m + 1)
    have hrel := Nat.choose_succ_right_eq (2 * (m + 1)) (m + 1)
    rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at hrel
    rw [Nat.centralBinom_eq_two_mul_choose] at hc
    have hne : ((m + 1 + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    have hc' : ((m + 1 + 1 : ℕ) : ℤ) * catalan (m + 1) = ((2 * (m + 1)).choose (m + 1) : ℕ) := by
      exact_mod_cast hc
    have hrel' : (((2 * (m + 1)).choose (m + 1 + 1) : ℕ) : ℤ) * (m + 1 + 1) =
        ((2 * (m + 1)).choose (m + 1) : ℕ) * (m + 1) := by exact_mod_cast hrel
    rw [hc']
    push_cast at hrel' ⊢
    linear_combination (-1 : ℤ) * hrel'

/-- `(n+1) * catalan n = C(2n, n) ≤ 4^n`. -/
lemma succ_mul_catalan_le (n : ℕ) : (n + 1) * catalan n ≤ 4 ^ n := by
  rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  calc (2 * n).choose n ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
    _ = 4 ^ n := by rw [pow_mul]; norm_num

/-- `(n+2) * catalan (n+1) = 2 * (2n+1) * catalan n`. -/
lemma succ_succ_mul_catalan_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h0 := succ_mul_catalan_eq_centralBinom n
  have h2 := Nat.succ_mul_centralBinom_succ n
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  calc (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (n + 1).centralBinom := by rw [← h1]
    _ = 2 * (2 * n + 1) * n.centralBinom := h2
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by rw [← h0]; ring

lemma catalan_succ_le (n : ℕ) : catalan (n + 1) ≤ 4 * catalan n := by
  have h := succ_succ_mul_catalan_succ n
  have : (n + 2) * catalan (n + 1) ≤ (n + 2) * (4 * catalan n) := by
    rw [h]; nlinarith [Nat.zero_le (catalan n)]
  exact Nat.le_of_mul_le_mul_left this (by omega)

lemma catalan_le_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  have h := succ_succ_mul_catalan_succ n
  have : (n + 2) * catalan n ≤ (n + 2) * catalan (n + 1) := by
    rw [h]; nlinarith [Nat.zero_le (catalan n)]
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-! ### The series -/

lemma hasSum_c (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m => (c n m : ℝ) * r ^ m) (1 / (1 - r) ^ (n + 2)) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  simpa [c] using hasSum_choose_mul_geometric_of_norm_lt_one (n + 1) hr

lemma hasSum_d (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m => (d n m : ℝ) * r ^ m) ((1 - 2 * r) / (1 - r) ^ (n + 2)) := by
  set S := 1 / (1 - r) ^ (n + 2) with hS
  have hc := hasSum_c n hr0 hr1
  have hc1 : HasSum (fun m => (c n (m + 1) : ℝ) * r ^ (m + 1)) (S - c n 0) := by
    have := (hasSum_nat_add_iff' (f := fun m => (c n m : ℝ) * r ^ m) 1).mpr hc
    convert this using 1
    simp [hS]
  have hc2 : HasSum (fun m => 2 * r * ((c n m : ℝ) * r ^ m)) (2 * r * S) := hc.mul_left _
  have hsub := hc1.sub hc2
  have key : HasSum (fun m => (d n (m + 1) : ℝ) * r ^ (m + 1))
      ((1 - 2 * r) / (1 - r) ^ (n + 2) - ∑ i ∈ range 1, (d n i : ℝ) * r ^ i) := by
    convert hsub using 1
    · ext m; simp only [d]; push_cast; ring
    · simp [d, hS]; ring
  exact (hasSum_nat_add_iff' 1).mp key

/-! ### The formula for a general base -/

/-- For a base `b ≥ 5` with `catalan (n+1) < b * (b - 4)`, the ceiling is the integer
`Σ_{k ≤ n} d(k) b^(n-k)`. -/
lemma ceil_eq_sum (n b : ℕ) (hb5 : 5 ≤ b) (hbig : catalan (n + 1) + 4 * b < b * b) :
    ⌈(b : ℝ) ^ (2 * n + 1) * (b - 2) / (b - 1) ^ (n + 2)⌉ =
      ∑ i ∈ range (n + 1), d n i * (b : ℤ) ^ (n - i) := by
  set B : ℝ := (b : ℝ) with hB
  have hB5 : 5 ≤ B := by rw [hB]; exact_mod_cast hb5
  have hB0 : B ≠ 0 := by positivity
  have hB1 : B - 1 ≠ 0 := by linarith
  set r : ℝ := 1 / B with hr
  have hr0 : 0 ≤ r := by positivity
  have hr5 : r ≤ 1 / 5 := by rw [hr, one_div_le_one_div (by positivity) (by norm_num)]; exact hB5
  have hr1 : r < 1 := by linarith
  have hBr : B * r = 1 := by rw [hr]; field_simp
  -- the value inside the ceiling
  set V : ℝ := B ^ (2 * n + 1) * (B - 2) / (B - 1) ^ (n + 2) with hV
  have hVeq : V = B ^ n * ((1 - 2 * r) / (1 - r) ^ (n + 2)) := by
    have h1 : 1 - 2 * r = (B - 2) / B := by rw [hr]; field_simp
    have h2 : 1 - r = (B - 1) / B := by rw [hr]; field_simp
    rw [h1, h2, div_pow, hV]
    field_simp
    ring
  set F : ℕ → ℝ := fun m => B ^ n * ((d n m : ℝ) * r ^ m) with hF
  have hFsum : HasSum F V := by
    rw [hVeq]; exact (hasSum_d n hr0 hr1).mul_left _
  -- split off the first n+2 terms
  have htail := (hasSum_nat_add_iff' (f := F) (n + 2)).mpr hFsum
  set tail := V - ∑ i ∈ range (n + 2), F i with htail_def
  -- the finite part is an integer
  set N : ℤ := ∑ i ∈ range (n + 1), d n i * (b : ℤ) ^ (n - i) with hN
  have hfin : ∑ i ∈ range (n + 2), F i = (N : ℝ) := by
    rw [sum_range_succ, hF]
    simp only [d_n_succ, Int.cast_zero, zero_mul, mul_zero, add_zero]
    rw [hN]; push_cast
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hr, one_div_pow, ← hB, pow_sub₀ _ hB0 hi']
    field_simp
  -- each tail term: `F (j+n+2) = d(j+n+2) * r^(j+2)`, using `B r = 1`
  have hterm : ∀ j, F (j + (n + 2)) = d n (j + (n + 2)) * r ^ (j + 2) := by
    intro j
    have hBrn : B ^ n * r ^ n = 1 := by rw [← mul_pow, hBr, one_pow]
    have : r ^ (j + (n + 2)) = r ^ (j + 2) * r ^ n := by rw [← pow_add]; congr 1; omega
    simp only [hF, this]
    linear_combination (d n (j + (n + 2)) * r ^ (j + 2) : ℝ) * hBrn
  -- the tail is at most 0
  have htail_nonpos : tail ≤ 0 := by
    refine hasSum_le (fun j => ?_) htail hasSum_zero
    show F (j + (n + 2)) ≤ 0
    rw [hterm]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast d_tail_nonpos n j) (pow_nonneg hr0 _)
  -- the tail is at least -K/(1-4r), K = catalan (n+1) r^2: each term is at least -K (4r)^j
  set K : ℝ := (catalan (n + 1) : ℝ) * r ^ 2 with hK
  have hq0 : 0 ≤ 4 * r := by positivity
  have hq1 : 4 * r < 1 := by linarith
  have htail_ge : -(K * (1 - 4 * r)⁻¹) ≤ tail := by
    have hg : HasSum (fun j : ℕ => -K * (4 * r) ^ j) (-K * (1 - 4 * r)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
    have := hasSum_le (fun j => ?_) hg htail
    · linarith
    show -K * (4 * r) ^ j ≤ F (j + (n + 2))
    rw [hterm]
    have hd : -((4 : ℝ) ^ j * catalan (n + 1)) ≤ d n (j + (n + 2)) := by
      exact_mod_cast d_tail_ge n j
    have h1 := mul_le_mul_of_nonneg_right hd (pow_nonneg hr0 (j + 2))
    -- `4^j catalan(n+1) r^(j+2) = K (4r)^j`
    have h3 : (4 : ℝ) ^ j * catalan (n + 1) * r ^ (j + 2) = K * (4 * r) ^ j := by
      -- stated for plain variables so that `ring` does not unfold `r`
      have key : ∀ y z : ℝ, (4 : ℝ) ^ j * z * y ^ (j + 2) = z * y ^ 2 * (4 * y) ^ j := by
        intro y z; ring
      rw [hK]; exact key r _
    linarith
  -- `K < 1 - 4r` because `catalan (n+1) + 4 B < B^2` and `B r = 1`
  have hK1 : K * (1 - 4 * r)⁻¹ < 1 := by
    have hbig' : (catalan (n + 1) : ℝ) + 4 * B < B * B := by rw [hB]; exact_mod_cast hbig
    have hBr2 : B * B * r ^ 2 = 1 := by
      calc B * B * r ^ 2 = (B * r) ^ 2 := by ring
        _ = 1 := by rw [hBr, one_pow]
    have hBr1 : B * r ^ 2 = r := by
      calc B * r ^ 2 = B * r * r := by ring
        _ = r := by rw [hBr, one_mul]
    have hr2 : (0 : ℝ) < r ^ 2 := by rw [hr]; positivity
    have := mul_lt_mul_of_pos_right hbig' hr2
    have hlt : K < 1 - 4 * r := by rw [hK]; nlinarith
    have hpos : (0 : ℝ) < 1 - 4 * r := by linarith
    calc K * (1 - 4 * r)⁻¹ < (1 - 4 * r) * (1 - 4 * r)⁻¹ :=
          mul_lt_mul_of_pos_right hlt (inv_pos.mpr hpos)
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  -- the ceiling is N
  have hVN : V = N + tail := by rw [htail_def, hfin]; ring
  have hceil : ⌈V⌉ = N := by
    rw [Int.ceil_eq_iff]
    constructor <;> linarith
  exact hceil

/-- The digit formula holds for every base `b ≥ 5` with `catalan (n+1) < b * (b - 4)` and
`catalan n < b`. -/
theorem catalan_eq_ceil_mod_of_lt (n b : ℕ) (hb5 : 5 ≤ b)
    (hbig : catalan (n + 1) + 4 * b < b * b) (hcat : catalan n < b) :
    (catalan n : ℤ) = ⌈(b : ℝ) ^ (2 * n + 1) * (b - 2) / (b - 1) ^ (n + 2)⌉ % b := by
  rw [ceil_eq_sum n b hb5 hbig]
  -- N mod b = d(n) = catalan n
  have hsplit : ∑ i ∈ range (n + 1), d n i * (b : ℤ) ^ (n - i) =
      (b : ℤ) * (∑ i ∈ range n, d n i * (b : ℤ) ^ (n - 1 - i)) + d n n := by
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hi' : i < n := mem_range.mp hi
    rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ]
    ring
  rw [hsplit, d_n_eq_catalan, add_comm, Int.add_mul_emod_self_left]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hcat)]

/-! ### The exact condition on the base -/

/-- For a base `b ≥ 3`, apart from the single case `n = 2`, `b = 3`, the digit formula
holds if and only if `catalan n < b`. -/
theorem catalan_eq_ceil_mod_iff (n b : ℕ) (hb : 3 ≤ b) (hne : ¬(n = 2 ∧ b = 3)) :
    (catalan n : ℤ) = ⌈(b : ℝ) ^ (2 * n + 1) * (b - 2) / (b - 1) ^ (n + 2)⌉ % b ↔
      catalan n < b := by
  constructor
  · -- a remainder mod `b` is smaller than `b`
    intro h
    have hlt := Int.emod_lt_of_pos ⌈(b : ℝ) ^ (2 * n + 1) * (b - 2) / (b - 1) ^ (n + 2)⌉
      (by exact_mod_cast (by omega : 0 < b) : (0 : ℤ) < (b : ℤ))
    rw [← h] at hlt
    exact_mod_cast hlt
  · intro hcat
    rcases Nat.lt_or_ge b 8 with h8 | h8
    · -- small bases: then `n ≤ 3`, and each case is computed directly
      have hn : n ≤ 3 := by
        by_contra hn
        have h4 : catalan 4 ≤ catalan n :=
          monotone_nat_of_le_succ catalan_le_succ (by omega : 4 ≤ n)
        have h14 : catalan 4 = 14 := by
          have : (3 + 2) * catalan 4 = 2 * (2 * 3 + 1) * catalan 3 :=
            succ_succ_mul_catalan_succ 3
          rw [catalan_three] at this
          omega
        omega
      interval_cases n <;> interval_cases b <;>
        simp only [catalan_zero, catalan_one, catalan_two, catalan_three] at hcat ⊢ <;>
        first
          | omega -- `catalan n < b` fails, or `(n, b) = (2, 3)`
          | (norm_num [Int.ceil_eq_iff])
    · -- large bases: `catalan (n+1) ≤ 4 catalan n ≤ 4 (b - 1) < b (b - 4)`
      have h := catalan_succ_le n
      exact catalan_eq_ceil_mod_of_lt n b (by omega) (by nlinarith) hcat

/-- The excluded case: for `n = 2` and `b = 3` the formula fails, although `catalan 2 < 3`
(`⌈243/16⌉ = 16` and `16 % 3 = 1`). -/
theorem catalan_ne_ceil_mod_two_three :
    (catalan 2 : ℤ) ≠ ⌈((3 : ℕ) : ℝ) ^ (2 * 2 + 1) * ((3 : ℕ) - 2) / ((3 : ℕ) - 1) ^ (2 + 2)⌉
      % (3 : ℕ) := by
  have : ⌈((3 : ℕ) : ℝ) ^ (2 * 2 + 1) * ((3 : ℕ) - 2) / ((3 : ℕ) - 1) ^ (2 + 2)⌉ = 16 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [this, catalan_two]; decide

/-! ### The two bases -/

/-- The formula with base `4^(n+1)` (the one proposed for OEIS A000108). -/
theorem catalan_eq_ceil_mod (n : ℕ) :
    (catalan n : ℤ) =
      ⌈(4 : ℝ) ^ ((n + 1) * (2 * n + 1)) * (4 ^ (n + 1) - 2) / (4 ^ (n + 1) - 1) ^ (n + 2)⌉
        % 4 ^ (n + 1) := by
  have h4 : 4 ≤ 4 ^ (n + 1) := Nat.le_self_pow (by omega) 4
  have h := (catalan_eq_ceil_mod_iff n (4 ^ (n + 1)) (by omega) (by omega)).mpr
    (by have := succ_mul_catalan_le n
        have : 4 ^ n < 4 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        nlinarith)
  push_cast at h
  rw [pow_mul]; exact h

/-- The formula also holds with the smaller base `4^n`, for `n ≥ 1`. -/
theorem catalan_eq_ceil_mod_four_pow (n : ℕ) (hn : 1 ≤ n) :
    (catalan n : ℤ) =
      ⌈(4 : ℝ) ^ (n * (2 * n + 1)) * (4 ^ n - 2) / (4 ^ n - 1) ^ (n + 2)⌉ % 4 ^ n := by
  have h4 : 4 ≤ 4 ^ n := Nat.le_self_pow (by omega) 4
  have h := (catalan_eq_ceil_mod_iff n (4 ^ n) (by omega) (by omega)).mpr
    (by have := succ_mul_catalan_le n
        have : 2 * catalan n ≤ (n + 1) * catalan n := Nat.mul_le_mul_right _ (by omega)
        omega)
  push_cast at h
  rw [pow_mul]; exact h

/-! ### All the digits

Whenever the formula holds, every base-`b` digit of the ceiling is one of the coefficients
`d(k)`: the digits are row `n` of Catalan's triangle. -/

/-- The coefficients `d(k)`, `k ≤ n`, lie between `0` and `C(2n, n)`. -/
lemma d_digit_bounds (n i : ℕ) (hi : i ≤ n) : 0 ≤ d n i ∧ d n i ≤ n.centralBinom := by
  cases i with
  | zero =>
    have h1 : (1 : ℤ) ≤ n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
    simp [d, c, h1]
  | succ m =>
    rw [d_succ]
    have hrel := Nat.choose_succ_right_eq (m + n + 1) n
    have h1 : (m + n + 1).choose (n + 1) ≤ (m + n + 1).choose n :=
      Nat.le_of_mul_le_mul_right (c := n + 1)
        (by rw [hrel]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.succ_pos n)
    have h2 : (m + n + 1).choose n ≤ n.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.choose_le_choose n (by omega)
    have h1' : ((m + n + 1).choose (n + 1) : ℤ) ≤ (m + n + 1).choose n := by exact_mod_cast h1
    have h2' : ((m + n + 1).choose n : ℤ) ≤ n.centralBinom := by exact_mod_cast h2
    have h3 : (0 : ℤ) ≤ (m + n + 1).choose (n + 1) := by positivity
    constructor <;> linarith

/-- One step of Horner's rule. -/
lemma sum_succ_eq (f : ℕ → ℤ) (b : ℤ) (m : ℕ) :
    ∑ i ∈ range (m + 2), f i * b ^ (m + 1 - i) =
      b * ∑ i ∈ range (m + 1), f i * b ^ (m - i) + f (m + 1) := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' : i < m + 1 := mem_range.mp hi
  rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]
  ring

/-- Dropping the last `t` base-`b` digits of `Σ_{i ≤ k+t} f(i) b^(k+t-i)`. -/
lemma sum_ediv_pow (f : ℕ → ℤ) (b : ℤ) (hb : 0 < b) (k t : ℕ)
    (hf : ∀ i, k < i → i ≤ k + t → 0 ≤ f i ∧ f i < b) :
    (∑ i ∈ range (k + t + 1), f i * b ^ (k + t - i)) / b ^ t =
      ∑ i ∈ range (k + 1), f i * b ^ (k - i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih (fun i h1 h2 => hf i h1 (by omega))
    obtain ⟨h0, h1⟩ := hf (k + t + 1) (by omega) (by omega)
    have hstep := sum_succ_eq f b (k + t)
    rw [show k + (t + 1) + 1 = k + t + 2 by omega, show k + (t + 1) = k + t + 1 by omega, hstep,
      pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, add_comm,
      Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
    exact ih'

/-- `d(m) = C(m+n, n) - C(m+n, n+1)`, also for `m = 0`. -/
lemma d_eq (n m : ℕ) : d n m = ((m + n).choose n : ℤ) - (m + n).choose (n + 1) := by
  cases m with
  | zero => simp [d, c]
  | succ m => rw [d_succ, show m + 1 + n = m + n + 1 by omega]

/-- The recurrence of Catalan's triangle. -/
lemma d_rec (n m : ℕ) : d (n + 1) (m + 1) = d n (m + 1) + d (n + 1) m := by
  have h1 : (m + 1 + (n + 1)).choose (n + 1) =
      (m + 1 + n).choose n + (m + 1 + n).choose (n + 1) := by
    rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega, Nat.choose_succ_succ]
  have h2 : (m + 1 + (n + 1)).choose (n + 1 + 1) =
      (m + 1 + n).choose (n + 1) + (m + 1 + n).choose (n + 1 + 1) := by
    rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega, Nat.choose_succ_succ]
  rw [d_eq, d_eq, d_eq, h1, h2, show m + (n + 1) = m + 1 + n by omega]
  push_cast
  ring

/-- The coefficients `d(0), …, d(n)` do not decrease. -/
lemma d_le_succ (n k : ℕ) (hk : k + 1 ≤ n) : d n k ≤ d n (k + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h0 : 0 ≤ d n (k + 1) := by
    rcases Nat.lt_or_ge k n with h | h
    · exact (d_digit_bounds n (k + 1) (by omega)).1
    · obtain rfl : k = n := by omega
      rw [d_n_succ]
  rw [d_rec]
  linarith

/-- The coefficients `d(0), …, d(n)` are at most `d(n) = catalan n`. -/
lemma d_le_catalan (n k : ℕ) (hk : k ≤ n) : d n k ≤ catalan n := by
  have key : ∀ t, t ≤ n → d n (n - t) ≤ d n n := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h := d_le_succ n (n - (t + 1)) (by omega)
      rw [show n - (t + 1) + 1 = n - t by omega] at h
      exact h.trans (ih (by omega))
  have h := key (n - k) (by omega)
  rw [show n - (n - k) = k by omega, d_n_eq_catalan] at h
  exact h

/-- For every base `b ≥ 3` with `catalan n < b`, except `(n, b) = (2, 3)`, the ceiling is the
integer `Σ_{k ≤ n} d(k) b^(n-k)`. -/
theorem ceil_eq_sum_of_lt (n b : ℕ) (hb : 3 ≤ b) (hne : ¬(n = 2 ∧ b = 3))
    (hcat : catalan n < b) :
    ⌈(b : ℝ) ^ (2 * n + 1) * (b - 2) / (b - 1) ^ (n + 2)⌉ =
      ∑ i ∈ range (n + 1), d n i * (b : ℤ) ^ (n - i) := by
  rcases Nat.lt_or_ge b 8 with h8 | h8
  · -- small bases: then `n ≤ 3`, and each case is computed directly
    have hn : n ≤ 3 := by
      by_contra hn
      have h4 : catalan 4 ≤ catalan n :=
        monotone_nat_of_le_succ catalan_le_succ (by omega : 4 ≤ n)
      have h14 : catalan 4 = 14 := by
        have : (3 + 2) * catalan 4 = 2 * (2 * 3 + 1) * catalan 3 :=
          succ_succ_mul_catalan_succ 3
        rw [catalan_three] at this
        omega
      omega
    interval_cases n <;> interval_cases b <;>
      simp only [catalan_zero, catalan_one, catalan_two, catalan_three] at hcat <;>
      first
        | omega -- `catalan n < b` fails, or `(n, b) = (2, 3)`
        | (norm_num [Int.ceil_eq_iff, Finset.sum_range_succ, d, c, Nat.choose])
  · have h := catalan_succ_le n
    exact ceil_eq_sum n b (by omega) (by nlinarith)

/-- For every base `b ≥ 3` with `catalan n < b`, except `(n, b) = (2, 3)`, the base-`b` digits
of the ceiling are the coefficients `d(0), …, d(n)`: row `n` of Catalan's triangle. -/
theorem ceil_digit (n b k : ℕ) (hb : 3 ≤ b) (hne : ¬(n = 2 ∧ b = 3)) (hcat : catalan n < b)
    (hk : k ≤ n) :
    ⌈(b : ℝ) ^ (2 * n + 1) * (b - 2) / (b - 1) ^ (n + 2)⌉ / (b : ℤ) ^ (n - k) % b = d n k := by
  have hbpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  have hlt : ∀ i, i ≤ n → 0 ≤ d n i ∧ d n i < (b : ℤ) := by
    intro i hi
    have h1 := d_le_catalan n i hi
    have : (catalan n : ℤ) < b := by exact_mod_cast hcat
    exact ⟨(d_digit_bounds n i hi).1, by linarith⟩
  rw [ceil_eq_sum_of_lt n b hb hne hcat]
  obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
  rw [show k + t - k = t by omega,
    sum_ediv_pow (d (k + t)) b hbpos k t (fun i _ h2 => hlt i h2)]
  obtain ⟨h0, h1⟩ := hlt k (by omega)
  cases k with
  | zero => simpa using Int.emod_eq_of_lt h0 h1
  | succ m =>
    rw [sum_succ_eq, add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt h0 h1

/-- With the base `4^(n+1)`, the base-`4^(n+1)` digits of the ceiling are `d(0), …, d(n)`,
that is, row `n` of Catalan's triangle. -/
theorem catalan_triangle_digit (n k : ℕ) (hk : k ≤ n) :
    ⌈(4 : ℝ) ^ ((n + 1) * (2 * n + 1)) * (4 ^ (n + 1) - 2) / (4 ^ (n + 1) - 1) ^ (n + 2)⌉
      / (4 ^ (n + 1)) ^ (n - k) % 4 ^ (n + 1) = d n k := by
  have h4 : 4 ≤ 4 ^ (n + 1) := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcat : catalan n < 4 ^ (n + 1) := by
    have h1 := succ_mul_catalan_le n
    have h2 : 4 ^ n < 4 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    nlinarith
  have h := ceil_digit n (4 ^ (n + 1)) k (by omega) (by omega) hcat hk
  push_cast at h
  rw [pow_mul]; exact h

/-! ### The central binomial coefficients

The same method applied to `1/(1-x)^(n+1) = Σ C(n+k, k) x^k`.  All coefficients are
positive, so the tail is positive and a floor is taken instead of a ceiling. -/

/-- The tail coefficients `C(j+2n+1, n)` grow by a factor of at most 2. -/
lemma choose_tail_le (n j : ℕ) :
    (j + (2 * n + 1)).choose n ≤ 2 ^ j * (2 * n + 1).choose n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.choose_mul_succ_eq (j + (2 * n + 1)) n
    rw [show j + (2 * n + 1) + 1 - n = j + n + 2 by omega] at h
    have h2 : (j + 1 + (2 * n + 1)).choose n * (j + n + 2) ≤
        2 * (j + (2 * n + 1)).choose n * (j + n + 2) := by
      rw [show j + 1 + (2 * n + 1) = j + (2 * n + 1) + 1 by omega, ← h]
      calc (j + (2 * n + 1)).choose n * (j + (2 * n + 1) + 1)
          ≤ (j + (2 * n + 1)).choose n * (2 * (j + n + 2)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (j + (2 * n + 1)).choose n * (j + n + 2) := by ring
    have h3 := Nat.le_of_mul_le_mul_right h2 (by omega)
    calc (j + 1 + (2 * n + 1)).choose n ≤ 2 * (j + (2 * n + 1)).choose n := h3
      _ ≤ 2 * (2 ^ j * (2 * n + 1).choose n) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (j + 1) * (2 * n + 1).choose n := by ring

/-- The second tail coefficient is smaller than twice the first: `C(2n+2, n) < 2 C(2n+1, n)`. -/
lemma choose_tail_one_lt (n : ℕ) : (2 * n + 2).choose n < 2 * (2 * n + 1).choose n := by
  have h := Nat.choose_mul_succ_eq (2 * n + 1) n
  rw [show 2 * n + 1 + 1 - n = n + 2 by omega] at h
  have ha : 0 < (2 * n + 1).choose n := Nat.choose_pos (by omega)
  have h2 : (2 * n + 2).choose n * (n + 2) < 2 * (2 * n + 1).choose n * (n + 2) := by
    rw [← h]
    calc (2 * n + 1).choose n * (2 * n + 1 + 1)
        < (2 * n + 1).choose n * (2 * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by omega) ha
      _ = 2 * (2 * n + 1).choose n * (n + 2) := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

/-- For `n ≥ 1` the second tail coefficient is larger than the first. -/
lemma choose_tail_one_gt (n : ℕ) (hn : 1 ≤ n) : (2 * n + 1).choose n < (2 * n + 2).choose n := by
  have h := Nat.choose_mul_succ_eq (2 * n + 1) n
  rw [show 2 * n + 1 + 1 - n = n + 2 by omega] at h
  have ha : 0 < (2 * n + 1).choose n := Nat.choose_pos (by omega)
  have h2 : (2 * n + 1).choose n * (n + 2) < (2 * n + 2).choose n * (n + 2) := by
    rw [← h]
    exact Nat.mul_lt_mul_of_pos_left (by omega) ha
  exact Nat.lt_of_mul_lt_mul_right h2

/-- `C(2n+1, n) ≤ 2 C(2n, n)`. -/
lemma choose_tail_zero_le (n : ℕ) : (2 * n + 1).choose n ≤ 2 * n.centralBinom := by
  -- `C(2n+1, n) * (n+1) = C(2n, n) * (2n+1)`
  have h := Nat.choose_mul_succ_eq (2 * n) n
  rw [show 2 * n + 1 - n = n + 1 by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have h2 : (2 * n + 1).choose n * (n + 1) ≤ 2 * n.centralBinom * (n + 1) := by
    rw [← h]
    calc n.centralBinom * (2 * n + 1) ≤ n.centralBinom * (2 * (n + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * n.centralBinom * (n + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

/-- The value inside the floor is the integer `Σ_{k ≤ n} C(n+k, n) b^(n-k)` plus a tail, and
the tail lies between `C(2n+1, n)/b + C(2n+2, n)/b^2` and `C(2n+1, n)/(b - 2)` (not included). -/
lemma centralBinom_sum_add_tail (n b : ℕ) (hb : 3 ≤ b) :
    ∃ tail : ℝ,
      (b : ℝ) ^ (2 * n + 1) / (b - 1) ^ (n + 1) =
        ((∑ i ∈ range (n + 1), ((i + n).choose n : ℤ) * (b : ℤ) ^ (n - i) : ℤ) : ℝ) + tail ∧
      ((2 * n + 1).choose n : ℝ) / b + ((2 * n + 2).choose n : ℝ) / (b : ℝ) ^ 2 ≤ tail ∧
      tail * ((b : ℝ) - 2) < (2 * n + 1).choose n := by
  set B : ℝ := (b : ℝ) with hB
  have hB3 : 3 ≤ B := by rw [hB]; exact_mod_cast hb
  have hBpos : 0 < B := by linarith
  have hB0 : B ≠ 0 := hBpos.ne'
  have hB1 : B - 1 ≠ 0 := by intro h; linarith
  set r : ℝ := 1 / B with hr
  have hr0 : 0 ≤ r := by positivity
  have hrpos : 0 < r := by rw [hr]; positivity
  have hr3 : r ≤ 1 / 3 := by rw [hr, one_div_le_one_div hBpos (by norm_num)]; exact hB3
  have hr1 : r < 1 := by linarith
  have hBr : B * r = 1 := by rw [hr]; field_simp
  -- the value inside the floor
  set V : ℝ := B ^ (2 * n + 1) / (B - 1) ^ (n + 1) with hV
  have hVeq : V = B ^ n * (1 / (1 - r) ^ (n + 1)) := by
    have h2 : 1 - r = (B - 1) / B := by rw [hr]; field_simp
    rw [h2, div_pow, hV]
    field_simp
    ring
  set F : ℕ → ℝ := fun m => B ^ n * (((m + n).choose n : ℝ) * r ^ m) with hF
  have hFsum : HasSum F V := by
    rw [hVeq]
    have hr' : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact (hasSum_choose_mul_geometric_of_norm_lt_one n hr').mul_left _
  -- split off the first n+1 terms
  have htail := (hasSum_nat_add_iff' (f := F) (n + 1)).mpr hFsum
  set tail := V - ∑ i ∈ range (n + 1), F i with htail_def
  -- the finite part is an integer
  set N : ℤ := ∑ i ∈ range (n + 1), ((i + n).choose n : ℤ) * (b : ℤ) ^ (n - i) with hN
  have hfin : ∑ i ∈ range (n + 1), F i = (N : ℝ) := by
    rw [hN, hF]; push_cast
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hr, one_div_pow, ← hB, pow_sub₀ _ hB0 hi']
    field_simp
  -- each tail term: `F (j+n+1) = C(j+2n+1, n) * r^(j+1)`, using `B r = 1`
  have hterm : ∀ j, F (j + (n + 1)) = ((j + (2 * n + 1)).choose n : ℝ) * r ^ (j + 1) := by
    intro j
    have hBrn : B ^ n * r ^ n = 1 := by rw [← mul_pow, hBr, one_pow]
    have : r ^ (j + (n + 1)) = r ^ (j + 1) * r ^ n := by rw [← pow_add]; congr 1; omega
    have hidx : j + (n + 1) + n = j + (2 * n + 1) := by omega
    simp only [hF, this, hidx]
    linear_combination (((j + (2 * n + 1)).choose n : ℝ) * r ^ (j + 1)) * hBrn
  have hterm_nonneg : ∀ j, 0 ≤ F (j + (n + 1)) := by
    intro j; rw [hterm]; exact mul_nonneg (by positivity) (pow_nonneg hr0 _)
  -- lower bound: the first two terms of the tail
  have htail_ge : ((2 * n + 1).choose n : ℝ) / B + ((2 * n + 2).choose n : ℝ) / B ^ 2 ≤ tail := by
    have h := sum_le_hasSum (range 2) (fun j _ => hterm_nonneg j) htail
    rw [sum_range_succ, sum_range_one, hterm, hterm] at h
    have e : ((2 * n + 1).choose n : ℝ) / B + ((2 * n + 2).choose n : ℝ) / B ^ 2 =
        ((0 + (2 * n + 1)).choose n : ℝ) * r ^ (0 + 1) +
          ((1 + (2 * n + 1)).choose n : ℝ) * r ^ (1 + 1) := by
      rw [hr, show 0 + (2 * n + 1) = 2 * n + 1 by omega, show 1 + (2 * n + 1) = 2 * n + 2 by omega]
      ring
    rw [e]; exact h
  -- upper bound: each term is at most K (2r)^j, K = C(2n+1, n) r, strictly for j = 1
  set K : ℝ := ((2 * n + 1).choose n : ℝ) * r with hK
  have hq0 : 0 ≤ 2 * r := by positivity
  have hq1 : 2 * r < 1 := by linarith
  have h3 : ∀ j : ℕ, (2 : ℝ) ^ j * (2 * n + 1).choose n * r ^ (j + 1) = K * (2 * r) ^ j := by
    intro j
    have key : ∀ y z : ℝ, (2 : ℝ) ^ j * z * y ^ (j + 1) = z * y * (2 * y) ^ j := by
      intro y z; ring
    rw [hK]; exact key r _
  have htail_lt : tail < K * (1 - 2 * r)⁻¹ := by
    have hg : HasSum (fun j : ℕ => K * (2 * r) ^ j) (K * (1 - 2 * r)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
    refine hasSum_lt (fun j => ?_) (?_ : F (1 + (n + 1)) < K * (2 * r) ^ 1) htail hg
    · show F (j + (n + 1)) ≤ K * (2 * r) ^ j
      rw [hterm, ← h3]
      have hd : ((j + (2 * n + 1)).choose n : ℝ) ≤ 2 ^ j * (2 * n + 1).choose n := by
        exact_mod_cast choose_tail_le n j
      exact mul_le_mul_of_nonneg_right hd (pow_nonneg hr0 (j + 1))
    · rw [hterm, ← h3, show 1 + (2 * n + 1) = 2 * n + 2 by omega]
      have hd : ((2 * n + 2).choose n : ℝ) < 2 ^ 1 * (2 * n + 1).choose n := by
        exact_mod_cast (by simpa using choose_tail_one_lt n :
          (2 * n + 2).choose n < 2 ^ 1 * (2 * n + 1).choose n)
      exact mul_lt_mul_of_pos_right hd (pow_pos hrpos _)
  have hup : tail * (B - 2) < (2 * n + 1).choose n := by
    have hpos : (0 : ℝ) < 1 - 2 * r := by linarith
    have h1 : tail * (1 - 2 * r) < K := (lt_mul_inv_iff₀ hpos).mp htail_lt
    have h2 := mul_lt_mul_of_pos_left h1 hBpos
    have e1 : B * (tail * (1 - 2 * r)) = tail * (B - 2) := by
      linear_combination (-2 * tail) * hBr
    have e2 : B * K = (2 * n + 1).choose n := by
      rw [hK]; linear_combination ((2 * n + 1).choose n : ℝ) * hBr
    rw [e1, e2] at h2; exact h2
  refine ⟨tail, ?_, htail_ge, hup⟩
  rw [htail_def, hfin]; ring

/-- The integer part is `b q + C(2n, n)`. -/
lemma centralBinom_sum_eq (n : ℕ) (b : ℤ) :
    ∑ i ∈ range (n + 1), ((i + n).choose n : ℤ) * b ^ (n - i) =
      b * (∑ i ∈ range n, ((i + n).choose n : ℤ) * b ^ (n - 1 - i)) + n.centralBinom := by
  have hcb : (n + n).choose n = n.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum, hcb]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' : i < n := mem_range.mp hi
  rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ]
  ring

/-- The value inside the floor is an integer `b q + C(2n, n)` plus a tail, with the same
bounds for the tail. -/
lemma centralBinom_split (n b : ℕ) (hb : 3 ≤ b) :
    ∃ (q : ℤ) (tail : ℝ),
      (b : ℝ) ^ (2 * n + 1) / (b - 1) ^ (n + 1) = ((b * q + n.centralBinom : ℤ) : ℝ) + tail ∧
      ((2 * n + 1).choose n : ℝ) / b + ((2 * n + 2).choose n : ℝ) / (b : ℝ) ^ 2 ≤ tail ∧
      tail * ((b : ℝ) - 2) < (2 * n + 1).choose n := by
  obtain ⟨tail, hV, h1, h2⟩ := centralBinom_sum_add_tail n b hb
  exact ⟨_, tail, by rw [hV, centralBinom_sum_eq n (b : ℤ)], h1, h2⟩

/-- The digit formula for the central binomial coefficients holds for every base `b`
with `C(2n+1, n) + 2 ≤ b`. -/
theorem centralBinom_eq_floor_mod_of_le (n b : ℕ) (hb : (2 * n + 1).choose n + 2 ≤ b) :
    (n.centralBinom : ℤ) = ⌊(b : ℝ) ^ (2 * n + 1) / (b - 1) ^ (n + 1)⌋ % b := by
  have ha1 : 1 ≤ (2 * n + 1).choose n := Nat.choose_pos (by omega)
  obtain ⟨q, tail, hV, hlow, hup⟩ := centralBinom_split n b (by omega)
  have hB : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
  have hb' : ((2 * n + 1).choose n : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hb
  have h0 : 0 ≤ tail := le_trans (by positivity) hlow
  have h1 : tail < 1 := by nlinarith
  have hfloor : ⌊(b : ℝ) ^ (2 * n + 1) / (b - 1) ^ (n + 1)⌋ = b * q + n.centralBinom := by
    rw [Int.floor_eq_iff, hV]
    constructor <;> linarith
  have hlt : n.centralBinom < b := by
    have : (2 * n).choose n ≤ (2 * n + 1).choose n := Nat.choose_le_succ _ _
    rw [Nat.centralBinom_eq_two_mul_choose]; omega
  rw [hfloor, add_comm, Int.add_mul_emod_self_left]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]

/-- For a base `b ≥ 2`, the digit formula for the central binomial coefficients holds
if and only if `C(2n+1, n) + 2 ≤ b`. -/
theorem centralBinom_eq_floor_mod_iff (n b : ℕ) (hb : 2 ≤ b) :
    (n.centralBinom : ℤ) = ⌊(b : ℝ) ^ (2 * n + 1) / (b - 1) ^ (n + 1)⌋ % b ↔
      (2 * n + 1).choose n + 2 ≤ b := by
  refine ⟨fun h => ?_, centralBinom_eq_floor_mod_of_le n b⟩
  by_contra hcon
  have hle : b ≤ (2 * n + 1).choose n + 1 := by omega
  -- a remainder mod `b` is smaller than `b`
  have hcb : n.centralBinom < b := by
    have hlt := Int.emod_lt_of_pos ⌊(b : ℝ) ^ (2 * n + 1) / (b - 1) ^ (n + 1)⌋
      (by exact_mod_cast (by omega : 0 < b) : (0 : ℤ) < (b : ℤ))
    rw [← h] at hlt
    exact_mod_cast hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- n = 0: then b = 2, and ⌊2/1⌋ % 2 = 0
    obtain rfl : b = 2 := by simp at hle; omega
    norm_num at h
  have h2 : 2 ≤ n.centralBinom := Nat.two_le_centralBinom n hn
  rcases Nat.lt_or_ge b 4 with hb4 | hb4
  · -- b = 3: then C(2n, n) = 2, so n = 1, and ⌊27/4⌋ % 3 = 0
    obtain rfl : b = 3 := by omega
    obtain rfl : n = 1 := by
      by_contra hn1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hs := Nat.succ_mul_centralBinom_succ (m + 1)
      have h2' : 2 ≤ (m + 1).centralBinom := Nat.two_le_centralBinom _ (by omega)
      have : (m + 1 + 1) * 4 ≤ (m + 1 + 1) * (m + 1 + 1).centralBinom := by
        rw [hs]; nlinarith
      have h4 : 4 ≤ (m + 1 + 1).centralBinom := Nat.le_of_mul_le_mul_left this (by omega)
      rw [show m + 1 + 1 = m + 2 from rfl] at h4
      omega
    have : ⌊((3 : ℕ) : ℝ) ^ (2 * 1 + 1) / (((3 : ℕ) : ℝ) - 1) ^ (1 + 1)⌋ = 6 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [this] at h
    norm_num [Nat.centralBinom] at h
  · -- b ≥ 4: the tail lies in [1, b), so the floor is not congruent to C(2n, n)
    obtain ⟨q, tail, hV, hlow, hup⟩ := centralBinom_split n b (by omega)
    have hB4 : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb4
    have hBpos : (0 : ℝ) < (b : ℝ) := by linarith
    -- tail ≥ 1
    have h1 : 1 ≤ tail := by
      have hgt := choose_tail_one_gt n hn
      have hnat : b * b ≤ (2 * n + 1).choose n * b + (2 * n + 2).choose n := by nlinarith
      have hreal : (b : ℝ) * b ≤ ((2 * n + 1).choose n : ℝ) * b + (2 * n + 2).choose n := by
        exact_mod_cast hnat
      have e : ((2 * n + 1).choose n : ℝ) / b + ((2 * n + 2).choose n : ℝ) / (b : ℝ) ^ 2 =
          (((2 * n + 1).choose n : ℝ) * b + (2 * n + 2).choose n) / (b : ℝ) ^ 2 := by
        field_simp
      rw [e] at hlow
      refine le_trans ?_ hlow
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    -- tail < b
    have h3 : tail < b := by
      have hz := choose_tail_zero_le n
      have hnat : (2 * n + 1).choose n ≤ b * (b - 2) := by
        have : 2 * n.centralBinom ≤ 2 * (b - 1) := by omega
        have h4 : 2 * (b - 1) ≤ b * (b - 2) := by
          obtain ⟨c, rfl⟩ : ∃ c, b = c + 4 := ⟨b - 4, by omega⟩
          rw [show c + 4 - 2 = c + 2 by omega, show c + 4 - 1 = c + 3 by omega]
          nlinarith
        omega
      have hreal : ((2 * n + 1).choose n : ℝ) ≤ (b : ℝ) * ((b : ℝ) - 2) := by
        have : ((2 * n + 1).choose n : ℝ) ≤ ((b * (b - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
        exact_mod_cast this
      have hpos : (0 : ℝ) < (b : ℝ) - 2 := by linarith
      by_contra hge
      have : (b : ℝ) * ((b : ℝ) - 2) ≤ tail * ((b : ℝ) - 2) :=
        mul_le_mul_of_nonneg_right (not_lt.mp hge) hpos.le
      linarith
    -- the floor is `b q + C(2n, n) + t` with `1 ≤ t < b`
    set m := ⌊(b : ℝ) ^ (2 * n + 1) / (b - 1) ^ (n + 1)⌋ with hm
    have hm1 : b * q + n.centralBinom + 1 ≤ m := by
      rw [hm, Int.le_floor, hV]; push_cast; linarith
    have hm2 : m < b * q + n.centralBinom + b := by
      rw [hm, Int.floor_lt, hV]; push_cast; linarith
    have hcb' : (n.centralBinom : ℤ) % b = n.centralBinom :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hcb)
    have hdvd : (b : ℤ) ∣ m - n.centralBinom := by
      apply Int.dvd_of_emod_eq_zero
      rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, hcb']
      exact h.symm
    have hdvd' : (b : ℤ) ∣ m - n.centralBinom - b * q := Dvd.dvd.sub hdvd (dvd_mul_right _ _)
    have := Int.le_of_dvd (by linarith) hdvd'
    linarith

/-- The formula for the central binomial coefficients with base `4^(n+1)`
(the one proposed for OEIS A000984). -/
theorem centralBinom_eq_floor_mod (n : ℕ) :
    (n.centralBinom : ℤ) =
      ⌊(4 : ℝ) ^ ((n + 1) * (2 * n + 1)) / (4 ^ (n + 1) - 1) ^ (n + 1)⌋ % 4 ^ (n + 1) := by
  have hlt : (2 * n + 1).choose n + 2 ≤ 4 ^ (n + 1) := by
    have h1 : (2 * n + 1).choose n ≤ 2 ^ (2 * n + 1) := Nat.choose_le_two_pow _ _
    have h2 : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, pow_mul]; norm_num; ring
    have h3 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h := centralBinom_eq_floor_mod_of_le n (4 ^ (n + 1)) hlt
  push_cast at h
  rw [pow_mul]; exact h

/-! ### All the digits, for the central binomial coefficients -/

/-- For every base `b` with `C(2n+1, n) + 2 ≤ b`, the floor is the integer
`Σ_{k ≤ n} C(n+k, n) b^(n-k)`. -/
theorem floor_eq_sum (n b : ℕ) (hb : (2 * n + 1).choose n + 2 ≤ b) :
    ⌊(b : ℝ) ^ (2 * n + 1) / (b - 1) ^ (n + 1)⌋ =
      ∑ i ∈ range (n + 1), ((i + n).choose n : ℤ) * (b : ℤ) ^ (n - i) := by
  have ha1 : 1 ≤ (2 * n + 1).choose n := Nat.choose_pos (by omega)
  obtain ⟨tail, hV, hlow, hup⟩ := centralBinom_sum_add_tail n b (by omega)
  have hB : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
  have hb' : ((2 * n + 1).choose n : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hb
  have h0 : 0 ≤ tail := le_trans (by positivity) hlow
  have h1 : tail < 1 := by nlinarith
  rw [Int.floor_eq_iff, hV]
  constructor <;> linarith

/-- For every base `b` with `C(2n+1, n) + 2 ≤ b`, the base-`b` digits of the floor are the
binomial coefficients `C(n+k, n)`, `k = 0, …, n`. -/
theorem floor_digit (n b k : ℕ) (hb : (2 * n + 1).choose n + 2 ≤ b) (hk : k ≤ n) :
    ⌊(b : ℝ) ^ (2 * n + 1) / (b - 1) ^ (n + 1)⌋ / (b : ℤ) ^ (n - k) % b =
      ((k + n).choose n : ℤ) := by
  have hbpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  have hcb : n.centralBinom < b := by
    have : (2 * n).choose n ≤ (2 * n + 1).choose n := Nat.choose_le_succ _ _
    rw [Nat.centralBinom_eq_two_mul_choose]; omega
  have hlt : ∀ i, i ≤ n → 0 ≤ ((i + n).choose n : ℤ) ∧ ((i + n).choose n : ℤ) < b := by
    intro i hi
    have h1 : (i + n).choose n ≤ n.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.choose_le_choose n (by omega)
    exact ⟨by positivity, by exact_mod_cast (by omega : (i + n).choose n < b)⟩
  rw [floor_eq_sum n b hb]
  obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
  have h := sum_ediv_pow (fun i : ℕ => ((i + (k + t)).choose (k + t) : ℤ)) (b : ℤ) hbpos k t
    (fun i _ h2 => hlt i h2)
  rw [show k + t - k = t by omega, h]
  obtain ⟨h0, h1⟩ := hlt k (by omega)
  cases k with
  | zero => simpa using Int.emod_eq_of_lt h0 h1
  | succ m =>
    have h' := sum_succ_eq (fun i : ℕ => ((i + (m + 1 + t)).choose (m + 1 + t) : ℤ)) (b : ℤ) m
    rw [h', add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt h0 h1

/-- With the base `4^(n+1)`, the base-`4^(n+1)` digits of the floor are `C(n+k, n)`,
`k = 0, …, n`. -/
theorem floor_digit_four_pow (n k : ℕ) (hk : k ≤ n) :
    ⌊(4 : ℝ) ^ ((n + 1) * (2 * n + 1)) / (4 ^ (n + 1) - 1) ^ (n + 1)⌋
      / (4 ^ (n + 1)) ^ (n - k) % 4 ^ (n + 1) = ((k + n).choose n : ℤ) := by
  have hlt : (2 * n + 1).choose n + 2 ≤ 4 ^ (n + 1) := by
    have h1 : (2 * n + 1).choose n ≤ 2 ^ (2 * n + 1) := Nat.choose_le_two_pow _ _
    have h2 : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, pow_mul]; norm_num; ring
    have h3 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h := floor_digit n (4 ^ (n + 1)) k hlt hk
  push_cast at h
  rw [pow_mul]; exact h

end CatalanDigit
