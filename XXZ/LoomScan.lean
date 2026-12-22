module

public import XXZ.LoomFork

/-!
# Indexing the complete table of high parts for every pair of low words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

set_option exponentiation.threshold 1024

def scan {α : Type} (n : ℕ) (T : ℕ → α) (P : α → α → High → Bool) (i : ℕ) :=
  P (T (i / 13 / n)) (T (i / 13 % n)) (highAt i)

theorem scan_ok {α : Type} {T : ℕ → α} {P : α → α → High → Bool}
    (ht : Piece (scan n T P) 0 (n*n*13)) (i j : Fin n) (h : High) :
    P (T i) (T j) h := by
  have h₁ : i.val*n + j.val < n*n := by
    calc
      _ < (i.val+1)*n := by rw [Nat.succ_mul]; omega
      _ ≤ n*n := Nat.mul_le_mul_right _ i.isLt
  have h₂ : (i.val*n+j.val)*13+h.val < n*n*13 := by omega
  have he := ht _ (Nat.zero_le _) h₂
  have hq : (i.val*n+j.val) / n = i.val := by
    rw [Nat.mul_comm i.val, Nat.mul_add_div (by omega : 0 < n),Nat.div_eq_of_lt j.isLt,add_zero]
  have hr : (i.val*n+j.val) % n = j.val := by
    rw [Nat.mul_comm i.val,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  have hh : highAt ((i.val*n+j.val)*13+h.val) = h := by
    apply Fin.ext
    change _ % 13 = _
    omega
  rw [scan,hh,show ((i.val*n+j.val)*13+h.val)/13 = i.val*n+j.val by omega,hq,hr] at he
  exact he

def smallAt (i : ℕ) : Small := Fin.ofNat 8 i

def rootTest (k : ℕ) (u : ℤ) (f : Chart) (R : Roots) :=
  scan 8 smallAt fun x y i => both 146 (p.roots k u f x y i) (R x y i)

variable (h : ∀ i : Site, p.Suitable i)

theorem all_roots {u : ℤ} {f : Chart} {R : Roots}
    (he : Piece (p.rootTest k u f R) 0 (8*8*13)) :
    ∀ x y i, p.Rooted h k u f R x y i := by
  have ht (i : Small) : smallAt i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  intro x y i
  apply p.root_checked h
  simpa only [ht] using scan_ok he x y i

def forkTest (n : ℕ) (T : ℕ → Tail) (f : Chart) (R : Roots) (F : Forks) :=
  scan n T fun x y i => both 242 (p.forks f R x y i) (F x y i)

theorem all_forks {u : ℤ} {T : ℕ → Tail} {f : Chart} {R : Roots} {F : Forks}
    (hr : ∀ x y i, p.Rooted h k u f R x y i)
    (he : Piece (p.forkTest n T f R F) 0 (n*n*13)) :
    ∀ x y : Fin n, ∀ i, p.Forked h k u f F (T x) (T y) i :=
  fun x y i => p.fork_checked h (hr _ _) (scan_ok he x y i)

end Board

end XY.Square.Weld.Loom
