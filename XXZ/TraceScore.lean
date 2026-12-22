module

public import XXZ.TraceWalk

/-!
# Iterated vector forms and bilinear evaluation of every moment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

def ColumnFor (n : ℕ) (u : Terms) :=
  ∀ p c, ∀ᶠ w in large, wave w p c n = lin u (tensor w p c)

def initial : Terms := [(67593,1)]

theorem initial_ok : ColumnFor 0 initial := by
  have he : tile 67593 = (1,[0]) := by decide +kernel
  intro p c
  apply Eventually.of_forall
  intro w
  have ht : Dots.twist 1 = Complex.I := by simp [Dots.twist]
  simp [wave,initial,lin,tensor,he,push,plus,part,art,Dots.row,fill,tops,draw,sgn,run,ht]

variable {l r : Terms} {v : List (List Hit)}

def nextOK (l : Terms) (v : List (List Hit)) (r : Terms) :=
  walkOK l v && clean (work l v) == r

theorem ColumnFor.next (h : ColumnFor n l) (h' : nextOK l v r) : ColumnFor (n+1) r := by
  simp only [nextOK,Bool.and_eq_true,beq_iff_eq] at h'
  intro p c
  filter_upwards [h p c,propagation h'.1 p c] with w hw hw'
  rw [wave,hw,hw',← h'.2,clean_eq (w:=w)]

def shapeAt (p : Cell) (i : ℕ) := push (plus p) (tile i)

theorem piece_eq (hl : ColumnFor n l) (hr : ColumnFor m r) (p : Cell) (c : Dye) :
    ∀ᶠ w in large, pieceCost w p n m c =
      bil l r (fun i j => Dots.gram w (tile i) (shapeAt p j) c) := by
  filter_upwards [hl 0 c,hr p c] with w h1 h2
  rw [pieceCost,h1,h2,lin_adj,lin_left,bil]
  apply total_eq
  intro a _
  rw [lin_right,← total_mul]
  apply total_eq
  intro b _
  have he : plus 0 = id := funext fun x => zero_add x
  simp only [Dots.gram,tensor,he,push_id,shapeAt,mul_assoc]

def contraction (w : World) (l r : Terms) (p : Cell) :=
  bil l r (fun i j => full w (tile i) (shapeAt p j))

theorem moment_eq (hl : ColumnFor n l) (hr : ColumnFor m r) (p : Cell) :
    ∀ᶠ w in large, contraction w l r p = score w p n m := by
  filter_upwards [piece_eq hl hr p .x,piece_eq hl hr p .y,piece_eq hl hr p .z] with w hx hy hz
  rw [score,hx,hy,hz]
  simp only [contraction,full,bil_add]

end XY.Square.Bands.Spins
