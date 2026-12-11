/-
Zarankiewicz50.Core
Pure Lean 4.36.0 (Init-only, zero Mathlib, zero Classical.choice)
universal combinatorial & quadratic-barrier identities for Breakthrough #50.
-/

namespace Zarankiewicz50

/-- Floor-product Zarankiewicz crossing count Z(m, n). -/
def Z (m n : Nat) : Nat :=
  (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)

/-- Twice the pair-count of two balanced layers of sizes floor(m/2) and ceil(m/2). -/
theorem zarankiewicz_layer_split_double (m : Nat) :
    (m / 2) * (m / 2 - 1) + ((m + 1) / 2) * ((m + 1) / 2 - 1) =
      2 * ((m / 2) * ((m - 1) / 2)) := by
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hm1 : m / 2 = (m + 1) / 2 := by omega
    have hm2 : (m - 1) / 2 = m / 2 - 1 := by omega
    rw [← hm1, hm2]
    omega
  · have hm1 : (m + 1) / 2 = m / 2 + 1 := by omega
    have hm2 : (m - 1) / 2 = m / 2 := by omega
    rw [hm1, hm2]
    have hsub : m / 2 + 1 - 1 = m / 2 := by omega
    rw [hsub]
    have hmul : (m / 2) * (m / 2 - 1) + (m / 2 + 1) * (m / 2) = 2 * ((m / 2) * (m / 2)) := by
      cases hm : m / 2 with
      | zero => simp
      | succ k =>
        have hs : k + 1 - 1 = k := by omega
        rw [hs]
        simp only [Nat.mul_add, Nat.add_mul]
        omega
    exact hmul

/-- Symmetry Z(m, n) = Z(n, m). -/
theorem zarankiewicz_symm (m n : Nat) : Z m n = Z n m := by
  unfold Z
  calc
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)
        = ((m / 2) * ((m - 1) / 2)) * ((n / 2) * ((n - 1) / 2)) := by
          rw [Nat.mul_assoc]
    _ = ((n / 2) * ((n - 1) / 2)) * ((m / 2) * ((m - 1) / 2)) := by
          rw [Nat.mul_comm]
    _ = (n / 2) * ((n - 1) / 2) * (m / 2) * ((m - 1) / 2) := by
          rw [← Nat.mul_assoc]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total a 0 with
  | inl h =>
    have h1 : 0 ≤ -a := Int.neg_nonneg.mpr h
    have h2 : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [h2]
    exact Int.mul_nonneg h1 h1
  | inr h =>
    exact Int.mul_nonneg h h

theorem two_mul_add_sq_sub (a b : Int) :
    2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have hcomm : b * a = a * b := Int.mul_comm b a
  omega

/-- Exact 5-fold Cauchy-Schwarz sum-of-squares defect over Z for (x1..x5). -/
def sum5 (x1 x2 x3 x4 x5 : Int) : Int :=
  x1 + x2 + x3 + x4 + x5

def sumSq5 (x1 x2 x3 x4 x5 : Int) : Int :=
  x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5

private theorem sq_diff_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hba : b * a = a * b := Int.mul_comm b a
  omega

private theorem sum5_sq_expand (x1 x2 x3 x4 x5 : Int) :
    (x1 + x2 + x3 + x4 + x5) * (x1 + x2 + x3 + x4 + x5) =
      x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 +
      2 * (x1 * x2 + x1 * x3 + x1 * x4 + x1 * x5 +
           x2 * x3 + x2 * x4 + x2 * x5 +
           x3 * x4 + x3 * x5 + x4 * x5) := by
  simp only [Int.add_mul, Int.mul_add]
  have c21 : x2 * x1 = x1 * x2 := Int.mul_comm x2 x1
  have c31 : x3 * x1 = x1 * x3 := Int.mul_comm x3 x1
  have c41 : x4 * x1 = x1 * x4 := Int.mul_comm x4 x1
  have c51 : x5 * x1 = x1 * x5 := Int.mul_comm x5 x1
  have c32 : x3 * x2 = x2 * x3 := Int.mul_comm x3 x2
  have c42 : x4 * x2 = x2 * x4 := Int.mul_comm x4 x2
  have c52 : x5 * x2 = x2 * x5 := Int.mul_comm x5 x2
  have c43 : x4 * x3 = x3 * x4 := Int.mul_comm x4 x3
  have c53 : x5 * x3 = x3 * x5 := Int.mul_comm x5 x3
  have c54 : x5 * x4 = x4 * x5 := Int.mul_comm x5 x4
  omega

/-- Lagrange / Cauchy-Schwarz nonnegativity: 5 * (sum x_i^2) - (sum x_i)^2 >= 0. -/
theorem cauchy_schwarz_5 (x1 x2 x3 x4 x5 : Int) :
    0 ≤ 5 * sumSq5 x1 x2 x3 x4 x5 - (sum5 x1 x2 x3 x4 x5) * (sum5 x1 x2 x3 x4 x5) := by
  unfold sumSq5 sum5
  have hd :
      5 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5) -
        (x1 + x2 + x3 + x4 + x5) * (x1 + x2 + x3 + x4 + x5) =
      (x1 - x2) * (x1 - x2) + (x1 - x3) * (x1 - x3) + (x1 - x4) * (x1 - x4) +
      (x1 - x5) * (x1 - x5) + (x2 - x3) * (x2 - x3) + (x2 - x4) * (x2 - x4) +
      (x2 - x5) * (x2 - x5) + (x3 - x4) * (x3 - x4) + (x3 - x5) * (x3 - x5) +
      (x4 - x5) * (x4 - x5) := by
    rw [sum5_sq_expand]
    simp only [sq_diff_expand]
    omega
  rw [hd]
  have h12 := int_sq_nonneg (x1 - x2)
  have h13 := int_sq_nonneg (x1 - x3)
  have h14 := int_sq_nonneg (x1 - x4)
  have h15 := int_sq_nonneg (x1 - x5)
  have h23 := int_sq_nonneg (x2 - x3)
  have h24 := int_sq_nonneg (x2 - x4)
  have h25 := int_sq_nonneg (x2 - x5)
  have h34 := int_sq_nonneg (x3 - x4)
  have h35 := int_sq_nonneg (x3 - x5)
  have h45 := int_sq_nonneg (x4 - x5)
  omega

/-- Exact 43/22 minimum quadratic form on Q_6 = {id} U N_1(rev(id)) at m=5:
    Q_6(x0, x1..x5) = 4 x0^2 + 2 x0 s + 2 s^2 + 2 sum_{i=1}^5 x_i^2.
    For ALL integers (hence all rationals after homogenization), 110 * Q_6 >= 215 * (x0 + s)^2. -/
def Q6Form (x0 x1 x2 x3 x4 x5 : Int) : Int :=
  let s := sum5 x1 x2 x3 x4 x5
  4 * (x0 * x0) + 2 * (x0 * s) + 2 * (s * s) + 2 * sumSq5 x1 x2 x3 x4 x5

theorem q6_43_22_universal (x0 x1 x2 x3 x4 x5 : Int) :
    215 * ((x0 + sum5 x1 x2 x3 x4 x5) * (x0 + sum5 x1 x2 x3 x4 x5)) ≤
      110 * Q6Form x0 x1 x2 x3 x4 x5 := by
  unfold Q6Form
  dsimp only
  have hcs := cauchy_schwarz_5 x1 x2 x3 x4 x5
  have hsq := int_sq_nonneg (15 * x0 - 7 * sum5 x1 x2 x3 x4 x5)
  have hexp1 : (x0 + sum5 x1 x2 x3 x4 x5) * (x0 + sum5 x1 x2 x3 x4 x5) =
      x0 * x0 + 2 * (x0 * sum5 x1 x2 x3 x4 x5) + sum5 x1 x2 x3 x4 x5 * sum5 x1 x2 x3 x4 x5 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : sum5 x1 x2 x3 x4 x5 * x0 = x0 * sum5 x1 x2 x3 x4 x5 :=
      Int.mul_comm (sum5 x1 x2 x3 x4 x5) x0
    omega
  have hexp2 : (15 * x0 - 7 * sum5 x1 x2 x3 x4 x5) * (15 * x0 - 7 * sum5 x1 x2 x3 x4 x5) =
      225 * (x0 * x0) - 210 * (x0 * sum5 x1 x2 x3 x4 x5) +
      49 * (sum5 x1 x2 x3 x4 x5 * sum5 x1 x2 x3 x4 x5) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : (15 * x0) * (15 * x0) = 225 * (x0 * x0) := by
      calc (15 * x0) * (15 * x0) = 15 * (x0 * (15 * x0)) := Int.mul_assoc 15 x0 (15 * x0)
      _ = 15 * (15 * (x0 * x0)) := by rw [Int.mul_left_comm x0 15 x0]
      _ = (15 * 15) * (x0 * x0) := (Int.mul_assoc 15 15 (x0 * x0)).symm
    have h2 : (15 * x0) * (7 * sum5 x1 x2 x3 x4 x5) = 105 * (x0 * sum5 x1 x2 x3 x4 x5) := by
      calc (15 * x0) * (7 * sum5 x1 x2 x3 x4 x5) = 15 * (x0 * (7 * sum5 x1 x2 x3 x4 x5)) :=
            Int.mul_assoc 15 x0 (7 * sum5 x1 x2 x3 x4 x5)
      _ = 15 * (7 * (x0 * sum5 x1 x2 x3 x4 x5)) := by rw [Int.mul_left_comm x0 7 (sum5 x1 x2 x3 x4 x5)]
      _ = (15 * 7) * (x0 * sum5 x1 x2 x3 x4 x5) :=
            (Int.mul_assoc 15 7 (x0 * sum5 x1 x2 x3 x4 x5)).symm
    have h3 : (7 * sum5 x1 x2 x3 x4 x5) * (15 * x0) = 105 * (x0 * sum5 x1 x2 x3 x4 x5) := by
      calc (7 * sum5 x1 x2 x3 x4 x5) * (15 * x0) = (15 * x0) * (7 * sum5 x1 x2 x3 x4 x5) :=
            Int.mul_comm (7 * sum5 x1 x2 x3 x4 x5) (15 * x0)
      _ = 105 * (x0 * sum5 x1 x2 x3 x4 x5) := h2
    have h4 : (7 * sum5 x1 x2 x3 x4 x5) * (7 * sum5 x1 x2 x3 x4 x5) =
        49 * (sum5 x1 x2 x3 x4 x5 * sum5 x1 x2 x3 x4 x5) := by
      calc (7 * sum5 x1 x2 x3 x4 x5) * (7 * sum5 x1 x2 x3 x4 x5) =
            7 * (sum5 x1 x2 x3 x4 x5 * (7 * sum5 x1 x2 x3 x4 x5)) :=
            Int.mul_assoc 7 (sum5 x1 x2 x3 x4 x5) (7 * sum5 x1 x2 x3 x4 x5)
      _ = 7 * (7 * (sum5 x1 x2 x3 x4 x5 * sum5 x1 x2 x3 x4 x5)) := by
            rw [Int.mul_left_comm (sum5 x1 x2 x3 x4 x5) 7 (sum5 x1 x2 x3 x4 x5)]
      _ = (7 * 7) * (sum5 x1 x2 x3 x4 x5 * sum5 x1 x2 x3 x4 x5) :=
            (Int.mul_assoc 7 7 (sum5 x1 x2 x3 x4 x5 * sum5 x1 x2 x3 x4 x5)).symm
    rw [h1, h2, h3, h4]
    omega
  rw [hexp1]
  rw [hexp2] at hsq
  omega

/-- Exact (15 + 2*sqrt(5))/10 minimal polynomial certificate: (10x - 15)^2 = 20 <=> 20 x^2 - 60 x + 41 = 0. -/
theorem m5_dnn_minimal_poly (num den : Int)
    (hlo : (10 * num - 15 * den) * (10 * num - 15 * den) ≥ 20 * (den * den)) :
    20 * (num * num) - 60 * (num * den) + 41 * (den * den) ≥ 0 := by
  have hid : (10 * num - 15 * den) * (10 * num - 15 * den) =
      100 * (num * num) - 300 * (num * den) + 225 * (den * den) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : (10 * num) * (10 * num) = 100 * (num * num) := by
      calc (10 * num) * (10 * num) = 10 * (num * (10 * num)) := Int.mul_assoc 10 num (10 * num)
      _ = 10 * (10 * (num * num)) := by rw [Int.mul_left_comm num 10 num]
      _ = (10 * 10) * (num * num) := (Int.mul_assoc 10 10 (num * num)).symm
    have h2 : (10 * num) * (15 * den) = 150 * (num * den) := by
      calc (10 * num) * (15 * den) = 10 * (num * (15 * den)) := Int.mul_assoc 10 num (15 * den)
      _ = 10 * (15 * (num * den)) := by rw [Int.mul_left_comm num 15 den]
      _ = (10 * 15) * (num * den) := (Int.mul_assoc 10 15 (num * den)).symm
    have h3 : (15 * den) * (10 * num) = 150 * (num * den) := by
      calc (15 * den) * (10 * num) = (10 * num) * (15 * den) := Int.mul_comm (15 * den) (10 * num)
      _ = 150 * (num * den) := h2
    have h4 : (15 * den) * (15 * den) = 225 * (den * den) := by
      calc (15 * den) * (15 * den) = 15 * (den * (15 * den)) := Int.mul_assoc 15 den (15 * den)
      _ = 15 * (15 * (den * den)) := by rw [Int.mul_left_comm den 15 den]
      _ = (15 * 15) * (den * den) := (Int.mul_assoc 15 15 (den * den)).symm
    rw [h1, h2, h3, h4]
    omega
  omega

/-- Exact 6-fold Cauchy-Schwarz sum-of-squares defect over Z for (x1..x6). -/
def sum6 (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 + x2 + x3 + x4 + x5 + x6

def sumSq6 (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6

private theorem sum6_sq_expand (x1 x2 x3 x4 x5 x6 : Int) :
    (x1 + x2 + x3 + x4 + x5 + x6) * (x1 + x2 + x3 + x4 + x5 + x6) =
      x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6 +
      2 * (x1 * x2 + x1 * x3 + x1 * x4 + x1 * x5 + x1 * x6 +
           x2 * x3 + x2 * x4 + x2 * x5 + x2 * x6 +
           x3 * x4 + x3 * x5 + x3 * x6 +
           x4 * x5 + x4 * x6 +
           x5 * x6) := by
  simp only [Int.add_mul, Int.mul_add]
  have c21 : x2 * x1 = x1 * x2 := Int.mul_comm x2 x1
  have c31 : x3 * x1 = x1 * x3 := Int.mul_comm x3 x1
  have c41 : x4 * x1 = x1 * x4 := Int.mul_comm x4 x1
  have c51 : x5 * x1 = x1 * x5 := Int.mul_comm x5 x1
  have c61 : x6 * x1 = x1 * x6 := Int.mul_comm x6 x1
  have c32 : x3 * x2 = x2 * x3 := Int.mul_comm x3 x2
  have c42 : x4 * x2 = x2 * x4 := Int.mul_comm x4 x2
  have c52 : x5 * x2 = x2 * x5 := Int.mul_comm x5 x2
  have c62 : x6 * x2 = x2 * x6 := Int.mul_comm x6 x2
  have c43 : x4 * x3 = x3 * x4 := Int.mul_comm x4 x3
  have c53 : x5 * x3 = x3 * x5 := Int.mul_comm x5 x3
  have c63 : x6 * x3 = x3 * x6 := Int.mul_comm x6 x3
  have c54 : x5 * x4 = x4 * x5 := Int.mul_comm x5 x4
  have c64 : x6 * x4 = x4 * x6 := Int.mul_comm x6 x4
  have c65 : x6 * x5 = x5 * x6 := Int.mul_comm x6 x5
  omega

theorem cauchy_schwarz_6 (x1 x2 x3 x4 x5 x6 : Int) :
    0 ≤ 6 * sumSq6 x1 x2 x3 x4 x5 x6 -
      (sum6 x1 x2 x3 x4 x5 x6) * (sum6 x1 x2 x3 x4 x5 x6) := by
  unfold sumSq6 sum6
  have hd :
      6 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6) -
        (x1 + x2 + x3 + x4 + x5 + x6) * (x1 + x2 + x3 + x4 + x5 + x6) =
      (x1 - x2) * (x1 - x2) + (x1 - x3) * (x1 - x3) + (x1 - x4) * (x1 - x4) +
      (x1 - x5) * (x1 - x5) + (x1 - x6) * (x1 - x6) +
      (x2 - x3) * (x2 - x3) + (x2 - x4) * (x2 - x4) + (x2 - x5) * (x2 - x5) +
      (x2 - x6) * (x2 - x6) +
      (x3 - x4) * (x3 - x4) + (x3 - x5) * (x3 - x5) + (x3 - x6) * (x3 - x6) +
      (x4 - x5) * (x4 - x5) + (x4 - x6) * (x4 - x6) +
      (x5 - x6) * (x5 - x6) := by
    rw [sum6_sq_expand]
    simp only [sq_diff_expand]
    omega
  rw [hd]
  have h12 := int_sq_nonneg (x1 - x2)
  have h13 := int_sq_nonneg (x1 - x3)
  have h14 := int_sq_nonneg (x1 - x4)
  have h15 := int_sq_nonneg (x1 - x5)
  have h16 := int_sq_nonneg (x1 - x6)
  have h23 := int_sq_nonneg (x2 - x3)
  have h24 := int_sq_nonneg (x2 - x4)
  have h25 := int_sq_nonneg (x2 - x5)
  have h26 := int_sq_nonneg (x2 - x6)
  have h34 := int_sq_nonneg (x3 - x4)
  have h35 := int_sq_nonneg (x3 - x5)
  have h36 := int_sq_nonneg (x3 - x6)
  have h45 := int_sq_nonneg (x4 - x5)
  have h46 := int_sq_nonneg (x4 - x6)
  have h56 := int_sq_nonneg (x5 - x6)
  omega

/-- Exact 3.0 upper-witness quadratic form on Q_7 = {id} U N_1(rev(id)) at m=6:
    Q_7(x0, x1..x6) = 6 x0^2 + 2 x0 s + 4 s^2 + 2 sum_{i=1}^6 x_i^2.
    For ALL integers: 3 * (x0 + s)^2 <= Q_7(x0, x1..x6) (via 3 * Q_7 - 9*(x0+s)^2 = (3x0 - 2s)^2 + (6 sumSq6 - s^2)). -/
def Q7Form (x0 x1 x2 x3 x4 x5 x6 : Int) : Int :=
  let s := sum6 x1 x2 x3 x4 x5 x6
  6 * (x0 * x0) + 2 * (x0 * s) + 4 * (s * s) + 2 * sumSq6 x1 x2 x3 x4 x5 x6

theorem q7_3_universal (x0 x1 x2 x3 x4 x5 x6 : Int) :
    3 * ((x0 + sum6 x1 x2 x3 x4 x5 x6) * (x0 + sum6 x1 x2 x3 x4 x5 x6)) ≤
      Q7Form x0 x1 x2 x3 x4 x5 x6 := by
  unfold Q7Form
  dsimp only
  have hcs := cauchy_schwarz_6 x1 x2 x3 x4 x5 x6
  have hsq := int_sq_nonneg (3 * x0 - 2 * sum6 x1 x2 x3 x4 x5 x6)
  have hexp1 : (x0 + sum6 x1 x2 x3 x4 x5 x6) * (x0 + sum6 x1 x2 x3 x4 x5 x6) =
      x0 * x0 + 2 * (x0 * sum6 x1 x2 x3 x4 x5 x6) + sum6 x1 x2 x3 x4 x5 x6 * sum6 x1 x2 x3 x4 x5 x6 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : sum6 x1 x2 x3 x4 x5 x6 * x0 = x0 * sum6 x1 x2 x3 x4 x5 x6 :=
      Int.mul_comm (sum6 x1 x2 x3 x4 x5 x6) x0
    omega
  have hexp2 : (3 * x0 - 2 * sum6 x1 x2 x3 x4 x5 x6) * (3 * x0 - 2 * sum6 x1 x2 x3 x4 x5 x6) =
      9 * (x0 * x0) - 12 * (x0 * sum6 x1 x2 x3 x4 x5 x6) +
      4 * (sum6 x1 x2 x3 x4 x5 x6 * sum6 x1 x2 x3 x4 x5 x6) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : (3 * x0) * (3 * x0) = 9 * (x0 * x0) := by
      calc (3 * x0) * (3 * x0) = 3 * (x0 * (3 * x0)) := Int.mul_assoc 3 x0 (3 * x0)
      _ = 3 * (3 * (x0 * x0)) := by rw [Int.mul_left_comm x0 3 x0]
      _ = (3 * 3) * (x0 * x0) := (Int.mul_assoc 3 3 (x0 * x0)).symm
    have h2 : (3 * x0) * (2 * sum6 x1 x2 x3 x4 x5 x6) = 6 * (x0 * sum6 x1 x2 x3 x4 x5 x6) := by
      calc (3 * x0) * (2 * sum6 x1 x2 x3 x4 x5 x6) = 3 * (x0 * (2 * sum6 x1 x2 x3 x4 x5 x6)) :=
            Int.mul_assoc 3 x0 (2 * sum6 x1 x2 x3 x4 x5 x6)
      _ = 3 * (2 * (x0 * sum6 x1 x2 x3 x4 x5 x6)) := by rw [Int.mul_left_comm x0 2 (sum6 x1 x2 x3 x4 x5 x6)]
      _ = (3 * 2) * (x0 * sum6 x1 x2 x3 x4 x5 x6) :=
            (Int.mul_assoc 3 2 (x0 * sum6 x1 x2 x3 x4 x5 x6)).symm
    have h3 : (2 * sum6 x1 x2 x3 x4 x5 x6) * (3 * x0) = 6 * (x0 * sum6 x1 x2 x3 x4 x5 x6) := by
      calc (2 * sum6 x1 x2 x3 x4 x5 x6) * (3 * x0) = (3 * x0) * (2 * sum6 x1 x2 x3 x4 x5 x6) :=
            Int.mul_comm (2 * sum6 x1 x2 x3 x4 x5 x6) (3 * x0)
      _ = 6 * (x0 * sum6 x1 x2 x3 x4 x5 x6) := h2
    have h4 : (2 * sum6 x1 x2 x3 x4 x5 x6) * (2 * sum6 x1 x2 x3 x4 x5 x6) =
        4 * (sum6 x1 x2 x3 x4 x5 x6 * sum6 x1 x2 x3 x4 x5 x6) := by
      calc (2 * sum6 x1 x2 x3 x4 x5 x6) * (2 * sum6 x1 x2 x3 x4 x5 x6) =
            2 * (sum6 x1 x2 x3 x4 x5 x6 * (2 * sum6 x1 x2 x3 x4 x5 x6)) :=
            Int.mul_assoc 2 (sum6 x1 x2 x3 x4 x5 x6) (2 * sum6 x1 x2 x3 x4 x5 x6)
      _ = 2 * (2 * (sum6 x1 x2 x3 x4 x5 x6 * sum6 x1 x2 x3 x4 x5 x6)) := by
            rw [Int.mul_left_comm (sum6 x1 x2 x3 x4 x5 x6) 2 (sum6 x1 x2 x3 x4 x5 x6)]
      _ = (2 * 2) * (sum6 x1 x2 x3 x4 x5 x6 * sum6 x1 x2 x3 x4 x5 x6) :=
            (Int.mul_assoc 2 2 (sum6 x1 x2 x3 x4 x5 x6 * sum6 x1 x2 x3 x4 x5 x6)).symm
    rw [h1, h2, h3, h4]
    omega
  rw [hexp1]
  rw [hexp2] at hsq
  omega

end Zarankiewicz50
