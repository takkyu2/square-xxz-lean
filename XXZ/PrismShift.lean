module

public import XXZ.PrismColumn

/-!
# Exact shifts of bit strings on a finite window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

set_option exponentiation.threshold 2048

theorem extend (w p a n r) (hx : x < 2^n) :
    ribbon w p (n+r) a x = ribbon w p n a x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hh : x.testBit (n+r) = false :=
      Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [← Nat.add_assoc,ribbon_next,hh,ih]
    exact Matrix.one_mul _

theorem slide (w : World) (a : Dye) (r x n : ℕ) (p q : ℕ → Cell)
    (he : ∀ i, x.testBit i = true → p (r+i) = q i) :
    ribbon w p (r+n) a (x <<< r) = ribbon w q n a x := by
  induction n with
  | zero =>
    exact ribbons w p r a (fun i hi => by simp [Nat.testBit_shiftLeft,hi.not_ge])
  | succ n ih =>
    rw [← Nat.add_assoc,ribbon_next,ribbon_next,ih,Nat.testBit_shiftLeft,
      decide_eq_true (Nat.le_add_right _ _),Bool.true_and,Nat.add_sub_cancel_left]
    cases ht : x.testBit n
    · rfl
    simp only [tooth,he n ht]

def slideBits (r : ℕ) (u : Mask) : Mask :=
  (Nat.shiftLeft u.1 r,Nat.shiftLeft u.2 r)

def enclosed (r : ℕ) (u : Mask) :=
  let v := slideBits r u
  Nat.blt v.1 (Nat.shiftLeft 1 1024) && Nat.blt v.2 (Nat.shiftLeft 1 1024)

theorem enclosed_iff {r : ℕ} {u : Mask} :
    enclosed r u = true ↔ basis (slideBits r u) := by
  have he : Nat.shiftLeft 1 1024 = (2:ℕ)^1024 := by
    change (1:ℕ) <<< 1024 = _; rw [Nat.shiftLeft_eq,one_mul]
  simp only [enclosed,basis,Bool.and_eq_true,Nat.blt_eq,he]

def soundShift (s : List ℕ) (r : ℕ) (z : Cell) :=
  s.all (fun i => pixel (Nat.add r i) == z+pixel i)

theorem slide_ribbon {s : List ℕ} {r : ℕ} {z : Cell} (hs : soundShift s r z)
    (hx : contains s x) (hb : x <<< r < 2^1024) (w : World) (t a) :
    ribbon w (locate t) 1024 a (x <<< r) = ribbon w (locate (t+z)) 1024 a x := by
  have he (i : ℕ) (h : x.testBit i = true) : locate t (r+i) = locate (t+z) i := by
    have hj := congrArg (fun y => Nat.testBit y i) (show marks s &&& x = x from Nat.beq_eq.mp hx)
    simp only [Nat.testBit_and,h,Bool.and_true,marks_bit] at hj
    have hh : pixel (r+i) = z+pixel i := beq_iff_eq.mp (List.all_eq_true.mp hs i hj)
    simp only [locate,Function.comp_apply,plus,hh,add_assoc]
  rw [← extend w _ a _ r hb,Nat.add_comm 1024]
  exact slide w a r x 1024 _ _ he

theorem slide_string {s : List ℕ} {u : Mask} {r : ℕ} {z : Cell} (hs : soundShift s r z)
    (hu : holds s u) (hb : basis (slideBits r u)) (w : World) (t) :
    string w (locate t) (slideBits r u) = string w (locate (t+z)) u := by
  rw [holds,Bool.and_eq_true] at hu
  exact congrArg₂ (· * ·) (slide_ribbon hs hu.1 hb.1 w t .x)
    (slide_ribbon hs hu.2 hb.2 w t .z)

end XY.Square.Dots.Prism
