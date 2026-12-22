module

public import XXZ.ColorKeep

/-!
# Spin and spatial projections for site and plaquette centres
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

structure Sector where
  mode : Mode
  excited : Bool
  charged : Bool
  turn : Bool
  center : ℤ

def Sector.style (b : Sector) : Style :=
  ⟨if b.mode.rp then .mirror else if b.excited then .gap else .direct,b.charged⟩

def Sector.start (b : Sector) : KernelOn :=
  if b.charged then Q b.style else foldQ (Q b.style) quarter (Dots.sign b.turn)

def reflX (c : ℤ) (x : Cell) := (c-x.1,x.2)
def reflY (c : ℤ) (x : Cell) := (x.1,c-x.2)
abbrev X (b : Sector) := shift (reflX b.center)
abbrev Y (b : Sector) := shift (reflY b.center)
abbrev Z := shift diag

variable {b : Sector}

theorem start_rule (b : Sector) : Rule b.style b.start := by
  rw [Sector.start]
  cases h : b.charged
  · exact (initial _).fold (turned (p:=b.style) h) (sign_sq b.turn)
  exact initial _

theorem start_sym {f : Cell → Cell} (h : Symmetry b.style (Q b.style) (shift f)) :
    Symmetry b.style b.start (shift f) := by
  rw [Sector.start]
  cases hc : b.charged
  · exact h.fold (turned (p:=b.style) hc) (shift_quarter _) _
  exact h

theorem keepX (hm : b.mode.rp = false) : Symmetry b.style b.start (X b) := by
  apply start_sym
  apply shifted (by intro x; simp [reflX])
  · rw [show reflX b.center = plus (b.center,0) ∘ flipX by
      funext x; simp [reflX,plus,flipX,sub_eq_add_neg]]
    exact (rigid_shift _).comp rigid_horizontal
  · cases he : b.excited <;> simp [Sector.style,hm,he]
  · cases he : b.excited <;> simp [Sector.style,hm,he]

theorem keepY (b : Sector) : Symmetry b.style b.start (Y b) := by
  apply start_sym
  apply shifted (by intro x; simp [reflY])
  · rw [show reflY b.center = plus (0,b.center) ∘ flipY by
      funext x; simp [reflY,plus,flipY,sub_eq_add_neg]]
    exact (rigid_shift _).comp rigid_vertical
  · exact fun _ _ => rfl
  · exact fun _ _ h => h

theorem keepZ (hm : b.mode.rp = false) : Symmetry b.style b.start Z := by
  apply start_sym
  exact shifted (by intro x; rfl) rigid_diag (by cases he : b.excited <;> simp [Sector.style,hm,he]) (by cases he : b.excited <;> simp [Sector.style,hm,he])

theorem commuteYX (b) : Function.Commute (Y b) (X b) := by
  intro A
  rw [X,Y,shift_shift,shift_shift]; rfl

def projected (b : Sector) (s t : ℤ) :=
  foldQ (foldQ b.start (X b) s) (Y b) t

theorem paired {s t : ℤ} (hm : b.mode.rp = false) (hs : s*s=1) (ht : t*t=1) :
    Rule b.style (projected b s t) :=
  ((start_rule _).fold (keepX hm) hs).fold ((keepY b).fold (keepX hm) (commuteYX b) _) ht

end XY.Square.Dots.SpinForm
