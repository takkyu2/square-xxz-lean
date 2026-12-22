module

public import XXZ.TraceBonds
public import XXZ.TraceRules

/-!
# Placing the local rules and checking a complete bond list for each input
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

def tensor (w : World) (p : Cell) (c : Dye) (k : ℕ) :=
  part w (push (plus p) (tile k)) c

structure Hit where
  index : ℕ
  cells : ℕ
  vertical : Bool

namespace Hit

def src (a : Hit) := (rules a.index).s
def e (a : Hit) : Dots.Edge := (pixel (Dots.slot a.cells 0),a.vertical)
def ready (a : Hit) (k : ℕ) : Bool :=
  imageOk a.cells a.src.size 0 && Nat.beq (tileKey a.cells a.src.input) k &&
    (pixel (Dots.slot a.cells 1) == a.e.1+step a.e.2)

def action (a : Hit) : Lin ℕ := a.src.output.map (fun b => (tileKey a.cells b.1,b.2))

theorem applied {a : Hit} {k} (ha : a.ready k) (p : Cell) (c : Dye) :
    ∀ᶠ w in large, localStep w (p+a.e.1) (p+a.e.1+step a.e.2) (tensor w p c k) =
      lin a.action (tensor w p c) := by
  have hs : valid a.src := (rules a.index).ok
  simp only [ready,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at ha
  simp only [valid,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hs
  let f := picture a.cells a.src.size
  have hi : Function.Injective (plus p ∘ f) :=
    (show Function.Injective (plus p) from fun i j h => add_left_cancel h).comp (picture_inj ha.1.1)
  have h0 : f 0 = a.e.1 := by simp [f,picture,e,show 0 < a.src.size by have := hs.1.1.1; omega]
  have h1 : f 1 = a.e.1+step a.e.2 := by
    simpa [f,picture,show 1 < a.src.size by have := hs.1.1.1; omega] using ha.2
  filter_upwards [apply_step (hs.2 c (by cases c <;> simp)) hi] with w hw
  have ho : lin a.action (tensor w p c) =
      lin a.src.output (fun A => part w (push (plus p ∘ f) A) c) := by
    simp only [action,lin,total_map]
    apply total_eq
    intro b hb
    rw [tensor,tile_eq _ (hs.1.2 _ hb),push_comp]
  rw [ho,← hw,Function.comp_apply,Function.comp_apply,h0,h1,← ha.1.2,tensor,tile_eq _ hs.1.1.2,
    push_comp,plus,plus,add_assoc]

end Hit

def planned (k : ℕ) (l : List Hit) : Bool :=
  (l.all fun a => a.ready k) && decide (l.map Hit.e).Nodup &&
    covers (tile k).2 (l.map Hit.e)

theorem hits {k : ℕ} {l : List Hit} (h : planned k l) (p : Cell) (c : Dye) :
    ∀ᶠ w in large, deriv w (tensor w p c k) = lin (l.flatMap Hit.action) (tensor w p c) := by
  simp only [planned,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  filter_upwards [exhaust (B:=push (plus p) (tile k)) (h.1.2.map (offset_inj p))
    (shift_cover p h.2) c,all_in (fun a ha => Hit.applied (h.1.1 a ha) p c)] with w hw h'
  rw [tensor,hw,total_map,total_map,lin,total_flat]
  exact total_eq fun a ha => h' a ha

end XY.Square.Bands.Spins
