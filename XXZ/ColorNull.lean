module

public import XXZ.ColorDerive

/-!
# Checking every coefficient of the localized zero rows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D : Index} {x y : ℕ} {v : List ℕ} {s : Plan} {l r : Terms}

def unpackRow : ℕ → ℕ → Terms
  | 0,_ => []
  | n+1,z => (Nat.land z 2097151,bif z.testBit 21 then -2 else 2) ::
     unpackRow n (Nat.shiftRight z 22)

def zeroItems (z : ℕ) := unpackRow (Nat.land z 127) (Nat.shiftRight z 7)

def Cancels (D : Index) (l : Terms) :=
  ∀ᶠ w in large, suma l (mon D w (ratio w)) = 0

def approved (τ : Tickets D) (f : Index) (r : Command) (z : ℕ) :=
  r.legal && confirms (line τ (0,1) f r.terms r.head) (zeroItems z)

theorem approved_ok {τ : Tickets D} {f r z} (h : approved τ f r z) :
    Cancels D (zeroItems z) := by
  simp only [approved,Bool.and_eq_true,confirms,beq_iff_eq] at h
  filter_upwards [line_ok τ (0,1) f r.terms r.head h.2.1,Command.zero h.1] with w hw ht
  rw [← h.2.2,hw,nil_score,ht,Complex.zero_re]

def batch (τ : Tickets D) (f a : Index) : List Command → ℕ → Bool
  | [],_ => true
  | r::l,i => approved τ f r (a i) && batch τ f a l (Nat.succ i)

def Zeros (D : Index) (a : Index) (i n : ℕ) :=
  ∀ k, i ≤ k → k < i+n → Cancels D (zeroItems (a k))

theorem batch_ok {τ : Tickets D} {f a l i} (h : batch τ f a l i) :
    Zeros D a i l.length := by
  induction l generalizing i with
  | nil => intro k hk hl; simp only [List.length_nil] at hl; omega
  | cons r l ih =>
    simp only [batch,Bool.and_eq_true] at h
    intro k ha hb
    by_cases he : k=i
    · subst k; exact approved_ok h.1
    rw [List.length_cons] at hb
    exact ih h.2 k (by omega) (by omega)

theorem Zeros.add {a i} (h : Zeros D a i n) (g : Zeros D a (i+n) m) :
    Zeros D a i (n+m) := by
  intro k hk hl
  by_cases he : k < i+n
  · exact h _ hk he
  exact g _ (by omega) (by omega)

def offsetting (a : Index) (weight : ℕ → ℤ) : ℕ → Terms
  | 0 => []
  | n+1 => prod (weight n) (zeroItems (a n)) ++ offsetting a weight n

theorem Zeros.sum {a : Index} (h : Zeros D a 0 n) (weight) :
    Cancels D (offsetting a weight n) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [h n (Nat.zero_le n) (by omega),ih (fun k hk hl => h k hk (by omega))]
      with w hw ht
    rw [offsetting,plus_sum,prod_sum,hw,ht,mul_zero,add_zero]

end XY.Square.Dots.Prism
