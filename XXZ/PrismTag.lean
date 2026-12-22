module

public import XXZ.PrismLetters

/-!
# Transporting a coloured word to its representative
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

def tone (x : ℕ) : Dye :=
  bif Nat.beq x 0 then .x else bif Nat.beq x 1 then .y else .z

def parse : ℕ → ℕ → Trace
  | 0, _ => []
  | n+1,x => (Nat.land x 1023,tone (Nat.land (Nat.shiftRight x 10) 3))::
      parse n (Nat.shiftRight x 12)

def label (x : ℕ) := parse (Nat.land x 15) (Nat.shiftRight x 4)
def face (D : Index) (w : World) (i : ℕ) := read home w (label (D i))

theorem face_bound (D w i) : |face D w i| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (run_norm _ _)

def motion (x : ℕ) : Cell → Cell :=
  plus ((x/8%64:ℕ)-32,(x/512%64:ℕ)-32) ∘ toggle flipX (x.testBit 0) ∘
    toggle flipY (x.testBit 1) ∘ toggle diag (x.testBit 2)

theorem move (w x) : Motion w (motion x) :=
  (Motion.translate w _).comp ((toggled (Motion.horizontal w) _).comp
    ((toggled (Motion.vertical w) _).comp (toggled (Motion.diagonal w) _)))

def turned (b : Bool) (v : Trace) := bif b then swapXY v else v
def balanced (v : Trace) :=
  !(charge (v.map Prod.snd)) && Nat.beq (Nat.mod (countY v) 2) 0

theorem quarter (w p) {v : Trace} (hv : balanced v) (b : Bool) :
    ev w.ψ (run w (place p (turned b v))) = ev w.ψ (run w (place p v)) := by
  have he : countY v % 2 = 0 := Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hv).2
  cases b
  · rfl
  have h := rot_letters w p v
  rw [(even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero he)).neg_one_pow,one_mul] at h
  exact h.symm

def copied : ℕ → Trace → Trace
  | _,[] => []
  | x,a::l => (Nat.land x 1023,a.2)::copied (Nat.shiftRight x 10) l

def agrees (f : Cell → Cell) : ℕ → Trace → Bool
  | _,[] => true
  | x,a::l => (home (Nat.land x 1023) == f (home a.1)) &&
      agrees f (Nat.shiftRight x 10) l

theorem copy_letters {f : Cell → Cell} {v : Trace} (h : agrees f x v) :
    place home (copied x v) = place (f ∘ home) v := by
  induction v generalizing x with
  | nil => rfl
  | cons a v ih =>
    simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h
    rw [copied,place,place,List.map_cons,List.map_cons]
    exact congrArg₂ List.cons (Prod.ext h.1 rfl) (ih h.2)

theorem image_letters {v : Trace} {f : Cell → Cell} {b : Bool}
    (hf : Motion w f) (hv : balanced v) (h : agrees f x (turned b v)) :
    ev w.ψ (run w (place home (copied x (turned b v)))) =
      ev w.ψ (run w (place home v)) := by
  have hc : charge (v.map Prod.snd) = false :=
    by simpa using (Bool.and_eq_true _ _ |>.mp hv).1
  rw [copy_letters h,quarter w _ hv,spatial_letters _ _ _ hf hc]

end XY.Square.Dots.Prism
