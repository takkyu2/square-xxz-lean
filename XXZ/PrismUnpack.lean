module

public import XXZ.PrismColumn

/-!
# Seven by seven stencils for up to three commutators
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

def spreadBits : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,v => Nat.lor (Nat.land v 127) (Nat.shiftLeft (spreadBits n (Nat.shiftRight v 7)) 32)

def unpacked (v : ℕ) := Nat.shiftLeft (spreadBits 7 v) 231

def entry (v : ℕ) : ℕ × ℤ :=
  let x := unpacked v
  let z := unpacked (Nat.shiftRight v 49)
  let k := Nat.land (Nat.shiftRight v 98) 3
  (unitKey k (x,z),Int.sub (Int.ofNat (Nat.land (Nat.shiftRight v 100) 4095)) 2048)

def records : ℕ → ℕ → Spins.Terms
  | 0, _ => []
  | n+1, v => entry v :: records n (Nat.shiftRight v 112)

theorem certified {s : Plan} {a : Bool} {l r : Spins.Terms} (ht : Column x a n l)
    (hs : valid s) (hl : fits s l) (hr : (Spins.clean (advance s l) == r) = true) :
    Column x a (n+1) r := ht.next hs hl (beq_iff_eq.mp hr)

set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

def plan0 : Plan :=
  ⟨[330],[(330,false),(329,false),(330,true),(298,true)]⟩

theorem valid0 : valid plan0 := by decide +kernel

def plan1 : Plan :=
  ⟨[329,298,330,362,331],[(329,false),(328,false),(329,true),(297,true),(298,false),(297,false),(298,true),(266,true),(330,false),(330,true),(362,false),(361,false),(362,true),(331,false),(331,true),(299,true)]⟩

theorem valid1 : valid plan1 := by decide +kernel

def plan2 : Plan :=
  ⟨[328,297,329,361,266,298,330,362,394,299,331,363,332],[(328,false),(327,false),(328,true),(296,true),(297,false),(296,false),(297,true),(265,true),(329,false),(329,true),(361,false),(360,false),(361,true),(266,false),(265,false),(266,true),(234,true),(298,false),(298,true),(330,false),(330,true),(362,false),(362,true),(394,false),(393,false),(394,true),(299,false),(299,true),(267,true),(331,false),(331,true),(363,false),(363,true),(332,false),(332,true),(300,true)]⟩

theorem valid2 : valid plan2 := by decide +kernel

end XY.Square.Dots.Prism
