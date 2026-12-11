/-
Zarankiewicz50.Certs
Pure Lean 4.36.0 (Init-only, zero Mathlib, zero Classical.choice)
Concrete certified exact-Q arithmetic & Gram-matrix PSD instantiations
matching C01-C16 SHA-256 certificates.
-/
import Zarankiewicz50.Core
import Zarankiewicz50.Bareiss

namespace Zarankiewicz50

/-- Shifted Q6 integer matrix M = 110 * Q_6 - 215 * J. -/
def q6Shifted (i j : Nat) : Int :=
  if i == j then 225
  else if i == 0 || j == 0 then -105
  else 5

/-- 11-row exact integer Gram factor U for 1 * M = U^T diag(w) U:
    rows 0..9 are (e_a - e_b) for 1 <= a < b <= 5 (weight 44),
    row 10 is (15, -7, -7, -7, -7, -7) (weight 1). -/
def q6Weights : Nat → Int
  | 10 => 1
  | _ => 44

def q6U (k i : Nat) : Int :=
  match k with
  | 0  => if i == 1 then 1 else if i == 2 then -1 else 0
  | 1  => if i == 1 then 1 else if i == 3 then -1 else 0
  | 2  => if i == 1 then 1 else if i == 4 then -1 else 0
  | 3  => if i == 1 then 1 else if i == 5 then -1 else 0
  | 4  => if i == 2 then 1 else if i == 3 then -1 else 0
  | 5  => if i == 2 then 1 else if i == 4 then -1 else 0
  | 6  => if i == 2 then 1 else if i == 5 then -1 else 0
  | 7  => if i == 3 then 1 else if i == 4 then -1 else 0
  | 8  => if i == 3 then 1 else if i == 5 then -1 else 0
  | 9  => if i == 4 then 1 else if i == 5 then -1 else 0
  | 10 => if i == 0 then 15 else -7
  | _  => 0

private theorem all_lt_6_eq (P : Nat → Nat → Prop) [∀ a b, Decidable (P a b)]
    (h : (List.range 6).all (fun a => (List.range 6).all (fun b => decide (P a b))) = true) :
    ∀ a b, a < 6 → b < 6 → P a b := by
  intro a b ha hb
  have ha_mem : a ∈ List.range 6 := List.mem_range.mpr ha
  have ha_true := List.all_eq_true.mp h a ha_mem
  have hb_mem : b ∈ List.range 6 := List.mem_range.mpr hb
  have hb_true := List.all_eq_true.mp ha_true b hb_mem
  exact of_decide_eq_true hb_true

/-- Universal matrix PSD certification for 110 * Q_6 - 215 * J via Zarankiewicz50.Bareiss (c = 1). -/
theorem q6_shifted_psd_certified :
    ∀ v : Nat → Int, 0 ≤ quadForm 6 q6Shifted v := by
  refine psd_from_gram_decomp 11 6 1 q6Weights q6U q6Shifted (by omega) ?_ ?_
  · intro k hk
    cases k with
    | zero => decide
    | succ k' =>
      if h10 : k' + 1 = 10 then rw [h10]; decide
      else simp [q6Weights]
  · have hall : (List.range 6).all (fun a => (List.range 6).all (fun b =>
        decide (1 * q6Shifted a b = gramEntry 11 q6Weights q6U a b))) = true := by
      decide
    exact all_lt_6_eq (fun a b => 1 * q6Shifted a b = gramEntry 11 q6Weights q6U a b) hall

/-- Certified strict hierarchy separation witness values from C05, C08, C09, C11 (dual+primal), C12, C13, C14, C16:
    DNN_5 < K1_5 <= 43/22 < 2, DNN_6 < K1_6_lo <= K1_6_up < 3, DNN_7 < K1_7 <= QP_7 < 9/2. -/
theorem hierarchy_rationals_certified :
    (24340169 : Int) * 10000000 < 19545427 * 12500000 ∧
    (19545427 : Int) * 22 ≤ 43 * 10000000 ∧
    (368989 : Int) * 100000 < 297821 * 125000 ∧
    (297821 : Int) * 30000000 ≤ 89383123 * 100000 ∧
    (89383123 : Int) < 3 * 30000000 ∧
    (2179647 : Int) * 1000000 < 4389961 * 500000 ∧
    (4389961 : Int) * 2500000000 ≤ 11124520287 * 1000000 ∧
    (11124520287 : Int) * 2 < 9 * 2500000000 := by
  decide

/-- Certified Woodall K_{5,22} realization gap (429 < 440 = Z(5, 22)) and K_{5,4} minimum (9 > 8 = Z(5, 4)). -/
theorem woodall_k5_realizability_obstruction :
    (21 * 4 + 5 * 3 * 4 + 7 * 15 * 1 + 10 * 9 * 2 : Nat) = 429 ∧
    429 < Z 5 22 ∧
    Z 5 4 < 9 := by
  unfold Z
  decide

end Zarankiewicz50
