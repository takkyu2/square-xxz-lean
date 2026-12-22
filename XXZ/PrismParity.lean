module

public import XXZ.PrismOrbit

/-!
# Binary character of a mask and a logarithmic parity test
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

def foldBits : ℕ → ℕ → Bool
  | 0,x => x.testBit 0
  | d+1,x => foldBits d (Nat.xor x (Nat.shiftRight x (Nat.shiftLeft 1 d)))

def char (n x : ℕ) := ∏ i ∈ range n, sgn (x.testBit i)

theorem sgn_sum (x y : Bool) : sgn (x ^^ y) = sgn x * sgn y := by
  cases x <;> cases y <;> simp [sgn]

theorem char_add (n x y) : char n (x ^^^ y) = char n x * char n y := by
  simp only [char,Nat.testBit_xor,sgn_sum,prod_mul_distrib]

theorem char_next (n x) : char (n+1) x = char n x * sgn (x.testBit n) :=
  prod_range_succ ..

theorem char_double (n x) : char (2*n) x = char n (x ^^^ (x >>> n)) := by
  rw [two_mul,char_add,char,prod_range_add]
  simp only [char,Nat.testBit_shiftRight]

theorem fold_eq (d x) : sgn (foldBits d x) = char (2^d) x := by
  induction d generalizing x with
  | zero => simp [char,foldBits]
  | succ n ih =>
    rw [foldBits,ih,pow_succ',char_double]
    rw [show Nat.shiftLeft 1 n = 2^n by
      change (1:ℕ) <<< n = _
      rw [Nat.shiftLeft_eq,one_mul]]
    rfl

def sign (x : ℕ) : ℤ := bif foldBits 10 x then -1 else 1

theorem sign_eq (x) : (sign x:ℂ) = char 1024 x := by
  rw [show (1024:ℕ) = 2^10 by decide]
  rw [← fold_eq,sign]
  cases foldBits 10 x <;> simp [sgn]

def slots (a : Dye) (x : ℕ) : ℕ → Trace
  | 0 => []
  | n+1 => bif x.testBit n then (n,a)::slots a x n else slots a x n

theorem slot_lt {a : Dye} {i : Mark} (h : i ∈ slots a x n) : i.1 < n := by
  induction n with
  | zero => simp [slots] at h
  | succ n ih =>
    rw [slots,cond_eq_ite] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|hm
      · exact lt_add_one _
      · exact Nat.lt_succ_of_lt (ih hm)
    exact Nat.lt_succ_of_lt (ih h)

def ribbon (w : World) (p : ℕ → Cell) (n : ℕ) (a : Dye) (x : ℕ) :=
  run w (place p (slots a x n))

def tooth (w : World) (p : ℕ → Cell) (n : ℕ) (a : Dye) (b : Bool) :=
  bif b then ink w (p n) a else 1

theorem ribbon_next (w p n a x) : ribbon w p (n+1) a x =
    tooth w p n a (x.testBit n) * ribbon w p n a x := by
  simp only [ribbon,slots,tooth]
  cases x.testBit n <;> simp [place,run]

theorem miss (hp : Function.Injective p) (n : ℕ) (a b : Dye) (x : ℕ) (z : Bool) :
    ∀ᶠ w in large, Commute (tooth w p n a z) (ribbon w p n b x) := by
  cases z
  · exact Eventually.of_forall fun _ => Commute.one_left _
  apply run_off
  intro h
  obtain ⟨k,hk,he⟩ := List.mem_map.mp h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
  exact (slot_lt hl).ne (hp he)

end XY.Square.Dots.Prism
