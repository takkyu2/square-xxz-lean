module

public import XXZ.AtlasPatch

/-!
# Independent linear tests packed in adjacent signed digits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Cohort

open Atlas Finset

variable {n m d i j k : ℕ} {a b : Report} {x y : ℝ} {w : World} {D : Index}

def pick (n i : ℕ) (q : ℕ → ℝ) (j : ℕ) := if j % n = i then q (j/n) else 0

def up (t : ℕ) := Int.ofNat (Nat.shiftLeft 1 (Nat.mul 128 t))

def stamp (n j : ℕ) (r : Report) : Report :=
  ⟨r.ok,r.out * (up (Nat.mul n j)),r.cost⟩

def Owns (n i : ℕ) (r : Report) (x : ℝ) :=
  ∀ q j, Means (pick n i q) (stamp n j r) (x*q j)

theorem up_eq (t) : up t = radix ^ t := by
  simp [up,Nat.shiftLeft_eq,Nat.cast_pow,pow_mul,radix]

theorem own_nil : Owns n i blank 0 := by
  intro q j
  rw [show stamp n j blank = blank by simp [stamp,blank],zero_mul]
  exact means_blank

theorem Owns.add (ha : Owns n i a x) (hb : Owns n i b y) :
    Owns n i (sumR a b) (x+y) := by
  intro q j
  rw [show stamp n j (sumR a b) = sumR (stamp n j a) (stamp n j b) by
    simp [stamp,sumR,add_mul],add_mul]
  exact (ha q j).add (hb q j)

theorem Owns.mul (ha : Owns n i a x) (c : ℤ) :
    Owns n i (mulR c a) ((c:ℝ)*x) := by
  intro q j
  rw [show stamp n j (mulR c a) = mulR c (stamp n j a) by
    simp [stamp,mulR,mul_assoc],mul_assoc]
  exact (ha q j).mul _

theorem own_digit (hk : k < n) (i) (c : ℤ) :
    Owns n i (monomial k c) (if k=i then (c:ℝ) else 0) := by
  intro q j
  have hn : 0 < n := by omega
  have he : stamp n j (monomial k c) = monomial (k+n*j) c := by
    change (⟨true,c*up k*up (n*j),c.natAbs⟩:Report) = ⟨true,c*up (k+n*j),c.natAbs⟩
    rw [up_eq,up_eq,up_eq,pow_add,mul_assoc]
  have hv := means_mono (q:=pick n i q) (k+n*j) c
  rw [he]
  simpa only [pick,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt hk,zero_add,mul_ite,ite_mul,mul_zero,zero_mul] using hv

end XY.Square.Dots.Cohort
