module

public import XXZ.DotsReport

/-!
# Certified lookup and contraction of a single Gram entry
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

def Template.sized (T : Template) (n : ℕ) : Bool :=
  short n T.left && short n T.right && T.rhs.all (fun x => small n x.1)

structure Rule where
  T : Template
  n : ℕ
  valid : T.check
  bound : T.sized n

abbrev Library := ℕ → Rule

def applyKey (d : Names) (k y : ℕ) (c : ℤ) :=
  let v := d.key y
  testR (Nat.ble (Nat.succ y) d.size && Nat.beq (source v) k) (monomial (address v) c)

theorem key_ok (d : Names) (k y : ℕ) (c : ℤ) :
    Comes d.D (applyKey d k y c) (fun w => (c:ℝ)*moment w (unpack k)) := by
  apply Comes.test
  intro h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  filter_upwards [Names.eq (d:=d) h.1] with w hw
  rw [← h.2,hw]
  exact means_mono _ _

def collectKeys (d : Names) (p : ℕ) : Lin (Pairs ℕ) → ℕ → Report
  | [], _ => blank
  | a::l, k => sumR (applyKey d (matchKey p a.1) (Nat.land k 65535) a.2)
      (collectKeys d p l (Nat.shiftRight k 16))

theorem collect_ok (d : Names) (p n : ℕ) (l : Lin (Pairs ℕ)) (k)
    (h : l.all fun x => small n x.1) :
    Comes d.D (collectKeys d p l k) (fun w => val (fun u => moment w (carry (picture p n) u)) l) := by
  induction l generalizing k with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have he := key_ok d (matchKey p a.1) (Nat.land k 65535) a.2
    rw [match_eq _ h.1] at he
    exact he.add (ih _ h.2)

def entry (d : Names) (r : Rule) (p X Y : ℕ) : Report :=
  testR (Nat.beq (tileKey p r.T.left) X && Nat.beq (tileKey p r.T.right) Y &&
    imageOk p r.n 0) (collectKeys d p r.T.rhs (Nat.shiftRight p (Nat.mul 10 r.n)))

theorem entry_ok (d : Names) (r : Rule) (p X Y) :
    Comes d.D (entry d r p X Y) (fun w => full w (tile X) (tile Y)) := by
  apply Comes.test
  intro hh
  have hs := r.bound
  simp only [Template.sized,Bool.and_eq_true] at hs
  simp only [Bool.and_eq_true,Nat.beq_eq] at hh
  filter_upwards [Template.apply r.valid (picture_inj hh.2),
    collect_ok d p r.n _ (Nat.shiftRight p (Nat.mul 10 r.n)) hs.2] with w hw h'
  rw [← hh.1.1,← hh.1.2,tile_eq _ hs.1.1,tile_eq _ hs.1.2,hw]
  exact h'

def useRule (d : Names) (R : Library) (X Y a : ℕ) : Report :=
  entry d (R (Nat.land a 511)) (Nat.shiftRight a 9) X Y

theorem use_ok (d : Names) (R X Y a) :
    Comes d.D (useRule d R X Y a) (fun w => full w (tile X) (tile Y)) := entry_ok ..

end XY.Square.Dots
