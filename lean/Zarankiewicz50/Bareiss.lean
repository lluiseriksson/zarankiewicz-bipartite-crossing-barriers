/-
Zarankiewicz50.Bareiss
Pure Lean 4.36.0 (Init-only, zero Mathlib, zero Classical.choice)
Scaled integer Gram / LDL^T-style SOS PSD soundness module (named Bareiss.lean
for cross-project module layout compatibility; proves scaled rational/integer Gram
decomposition rather than fraction-free determinant elimination):
  c * A = U^T * diag(w) * U  =>  ∀ v, 0 ≤ v^T A v.
-/
import Zarankiewicz50.Core

namespace Zarankiewicz50

/-- Dot product over indices 0 .. n-1. -/
def dotInt : (n : Nat) → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | k + 1, a, b => dotInt k a b + a k * b k

/-- Sum_{j=0}^{n-1} v_i * row_j * v_j. -/
def rowQuad (n : Nat) (row : Nat → Int) (v : Nat → Int) (i : Nat) : Int :=
  match n with
  | 0 => 0
  | j + 1 => rowQuad j row v i + v i * (row j * v j)

def quadFormGo (m n : Nat) (A : Nat → Nat → Int) (v : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | i + 1 => quadFormGo i n A v + rowQuad n (A i) v i

def quadForm (n : Nat) (A : Nat → Nat → Int) (v : Nat → Int) : Int :=
  quadFormGo n n A v

def gramEntry (r : Nat) (w : Nat → Int) (U : Nat → Nat → Int) (i j : Nat) : Int :=
  match r with
  | 0 => 0
  | k + 1 => gramEntry k w U i j + w k * (U k i * U k j)

def weightedSos (r n : Nat) (w : Nat → Int) (U : Nat → Nat → Int) (v : Nat → Int) : Int :=
  match r with
  | 0 => 0
  | k + 1 =>
    let uv := dotInt n (fun i => U k i) v
    weightedSos k n w U v + w k * (uv * uv)

theorem weightedSos_nonneg (r n : Nat) (w : Nat → Int) (U : Nat → Nat → Int) (v : Nat → Int)
    (hw : ∀ k, k < r → 0 ≤ w k) : 0 ≤ weightedSos r n w U v := by
  induction r with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [weightedSos]
    have hprev := ih (fun j hj => hw j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hk := hw k (Nat.lt_succ_self k)
    have hsq := int_sq_nonneg (dotInt n (fun i => U k i) v)
    exact Int.add_nonneg hprev (Int.mul_nonneg hk hsq)

private theorem rowQuad_outer_eq (n : Nat) (u v : Nat → Int) (i : Nat) :
    rowQuad n (fun j => u i * u j) v i = (v i * u i) * dotInt n u v := by
  induction n with
  | zero => simp [rowQuad, dotInt]
  | succ j ih =>
    simp only [rowQuad, dotInt]
    rw [ih]
    have ht : v i * (u i * u j * v j) = (v i * u i) * (u j * v j) := by
      calc v i * (u i * u j * v j)
          = (v i * (u i * u j)) * v j := (Int.mul_assoc (v i) (u i * u j) (v j)).symm
      _ = ((v i * u i) * u j) * v j := by rw [Int.mul_assoc (v i) (u i) (u j)]
      _ = (v i * u i) * (u j * v j) := Int.mul_assoc (v i * u i) (u j) (v j)
    rw [ht, ← Int.mul_add]

private theorem quadFormGo_outer_eq (m n : Nat) (u v : Nat → Int) :
    quadFormGo m n (fun i j => u i * u j) v = dotInt m u v * dotInt n u v := by
  induction m with
  | zero => simp [quadFormGo, dotInt]
  | succ i ih =>
    simp only [quadFormGo, dotInt]
    rw [ih, rowQuad_outer_eq]
    have hcomm : v i * u i = u i * v i := Int.mul_comm (v i) (u i)
    rw [hcomm, ← Int.add_mul]

private theorem rowQuad_add (n : Nat) (f g v : Nat → Int) (i : Nat) :
    rowQuad n (fun j => f j + g j) v i = rowQuad n f v i + rowQuad n g v i := by
  induction n with
  | zero => simp [rowQuad]
  | succ j ih =>
    simp only [rowQuad]
    rw [ih, Int.add_mul, Int.mul_add]
    omega

private theorem rowQuad_smul (n : Nat) (c : Int) (f v : Nat → Int) (i : Nat) :
    rowQuad n (fun j => c * f j) v i = c * rowQuad n f v i := by
  induction n with
  | zero => simp [rowQuad]
  | succ j ih =>
    simp only [rowQuad]
    rw [ih]
    have ht : v i * (c * f j * v j) = c * (v i * (f j * v j)) := by
      calc v i * (c * f j * v j)
          = (v i * (c * f j)) * v j := (Int.mul_assoc (v i) (c * f j) (v j)).symm
      _ = ((v i * c) * f j) * v j := by rw [Int.mul_assoc (v i) c (f j)]
      _ = ((c * v i) * f j) * v j := by rw [Int.mul_comm (v i) c]
      _ = (c * (v i * f j)) * v j := by rw [← Int.mul_assoc c (v i) (f j)]
      _ = c * ((v i * f j) * v j) := Int.mul_assoc c (v i * f j) (v j)
      _ = c * (v i * (f j * v j)) := by rw [Int.mul_assoc (v i) (f j) (v j)]
    rw [ht, ← Int.mul_add]

private theorem quadFormGo_add (m n : Nat) (F G : Nat → Nat → Int) (v : Nat → Int) :
    quadFormGo m n (fun i j => F i j + G i j) v =
      quadFormGo m n F v + quadFormGo m n G v := by
  induction m with
  | zero => simp [quadFormGo]
  | succ i ih =>
    simp only [quadFormGo]
    rw [ih, rowQuad_add]
    omega

private theorem quadFormGo_smul (m n : Nat) (c : Int) (F : Nat → Nat → Int) (v : Nat → Int) :
    quadFormGo m n (fun i j => c * F i j) v = c * quadFormGo m n F v := by
  induction m with
  | zero => simp [quadFormGo]
  | succ i ih =>
    simp only [quadFormGo]
    rw [ih, rowQuad_smul, ← Int.mul_add]

private theorem quadFormGo_congr (m n : Nat) (F G : Nat → Nat → Int) (v : Nat → Int)
    (h : ∀ i j, i < m → j < n → F i j = G i j) :
    quadFormGo m n F v = quadFormGo m n G v := by
  induction m with
  | zero => rfl
  | succ i ih =>
    have ih' := ih (fun i' j' hi hj => h i' j' (Nat.lt_trans hi (Nat.lt_succ_self i)) hj)
    have hrow : rowQuad n (F i) v i = rowQuad n (G i) v i := by
      have h0 : ∀ j, j < n → F i j = G i j := fun j hj => h i j (Nat.lt_succ_self i) hj
      clear ih ih' h
      induction n with
      | zero => rfl
      | succ j ihj =>
        simp only [rowQuad]
        rw [ihj (fun j' hj' => h0 j' (Nat.lt_trans hj' (Nat.lt_succ_self j)))]
        rw [h0 j (Nat.lt_succ_self j)]
    simp only [quadFormGo]
    rw [ih', hrow]

theorem quadForm_gramEntry_eq (r n : Nat) (w : Nat → Int) (U : Nat → Nat → Int) (v : Nat → Int) :
    quadForm n (gramEntry r w U) v = weightedSos r n w U v := by
  induction r with
  | zero =>
    unfold quadForm weightedSos
    have hz : ∀ m, quadFormGo m n (gramEntry 0 w U) v = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ i ih =>
        have hrz : ∀ nn, rowQuad nn (gramEntry 0 w U i) v i = 0 := by
          intro nn
          induction nn with
          | zero => rfl
          | succ j ihj =>
            simp only [rowQuad]
            rw [ihj]
            simp [gramEntry]
        simp only [quadFormGo]
        rw [ih, hrz]
        omega
    exact hz n
  | succ k ih =>
    unfold quadForm at ih ⊢
    simp only [weightedSos]
    have hstep : quadFormGo n n (gramEntry (k + 1) w U) v =
        quadFormGo n n (fun i j => gramEntry k w U i j + w k * (U k i * U k j)) v := rfl
    rw [hstep, quadFormGo_add, ih, quadFormGo_smul, quadFormGo_outer_eq]

/-- Universal exact-integer PSD theorem from a certified factorization c * A = U^T diag(w) U. -/
theorem psd_from_gram_decomp (r n : Nat) (c : Int) (w : Nat → Int) (U A : Nat → Nat → Int)
    (hc : 0 < c)
    (hw : ∀ k, k < r → 0 ≤ w k)
    (hEq : ∀ i j, i < n → j < n → c * A i j = gramEntry r w U i j) :
    ∀ v : Nat → Int, 0 ≤ quadForm n A v := by
  intro v
  have h1 : c * quadForm n A v = quadForm n (fun i j => c * A i j) v := by
    unfold quadForm
    exact (quadFormGo_smul n n c A v).symm
  have h2 : quadForm n (fun i j => c * A i j) v = quadForm n (gramEntry r w U) v := by
    unfold quadForm
    exact quadFormGo_congr n n (fun i j => c * A i j) (gramEntry r w U) v hEq
  have h3 : quadForm n (gramEntry r w U) v = weightedSos r n w U v :=
    quadForm_gramEntry_eq r n w U v
  have hnonneg : 0 ≤ c * quadForm n A v := by
    rw [h1, h2, h3]
    exact weightedSos_nonneg r n w U v hw
  exact Int.nonneg_of_mul_nonneg_right hnonneg hc

end Zarankiewicz50
