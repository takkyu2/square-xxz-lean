module

public import XXZ.ColorSector

/-!
# Diagonal characters and the full symmetry reduced kernel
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

variable {b : Sector}

theorem keepDiag (hm : b.mode.rp = false) (s : ℤ) :
    Symmetry b.style (projected b s s) Z := by
  have hd := keepZ hm
  have hx := keepX hm
  have hy := keepY b
  refine ⟨hd.sq,hd.ok,?_⟩
  intro w A B ha hb
  have h₁ (u) : X b (Z u) = Z (Y b u) := by
    rw [X,Y,Z,shift_shift,shift_shift]; rfl
  have h₂ (u) : Y b (Z u) = Z (X b u) := by
    rw [X,Y,Z,shift_shift,shift_shift]; rfl
  simp only [projected,foldQ,h₁,h₂,commuteYX b B,hd.both w ha hb,hd.both w ha (hx.ok hb),
    hd.both w ha (hy.ok hb),hd.both w ha (hx.ok (hy.ok hb))]
  ring

def reduced (b : Sector) : KernelOn :=
  match b.mode with
  | .half y => foldQ b.start (Y b) (Dots.sign y)
  | .skew => projected b (-1) 1
  | .both x d => foldQ (projected b (Dots.sign x) (Dots.sign x)) Z (Dots.sign d)

theorem reduced_rule (b : Sector) : Rule b.style (reduced b) := by
  rw [reduced]
  cases h : b.mode with
  | half y => exact (start_rule b).fold (keepY b) (sign_sq y)
  | skew => exact paired (by rw [h]; rfl) (by decide) (by decide)
  | both x d =>
    have hm : b.mode.rp = false := by rw [h]; rfl
    exact (paired hm (sign_sq x) (sign_sq x)).fold (keepDiag hm _) (sign_sq d)

def preimage (b : Sector) (A : Atom) : List (Atom × ℤ) :=
  match b.mode with
  | .half y => twice [(A,1)] (Y b) (Dots.sign y)
  | .skew => twice (twice [(A,1)] (Y b) 1) (X b) (-1)
  | .both x d =>
    twice (twice (twice [(A,1)] Z (Dots.sign d)) (Y b) (Dots.sign x)) (X b) (Dots.sign x)

def images (b : Sector) (A : Atom) : List (Atom × ℤ) :=
  if b.charged then preimage b A else twice (preimage b A) quarter (Dots.sign b.turn)

def acted (l : List (Atom × ℤ)) (F : Atom → ℝ) := Dots.total l fun a => (a.2:ℝ) * F a.1

theorem acted_twice (f s l F) :
    acted (twice l f s) F = acted l (fun x => F x + (s:ℝ) * F (f x)) := by
  simp only [acted,twice,total_append,total_map,Int.cast_mul,mul_add,total_add]
  congr 1
  exact total_eq fun a _ => by ring

theorem acted_self (A F) : acted [(A,1)] F = F A := by simp [acted]

theorem projected_expansion (b : Sector) (w A B) :
    reduced b w A B = acted (images b B) (Q b.style w A) := by
  rw [images,preimage,reduced]
  cases b.mode <;> cases h : b.charged <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,acted_twice,acted_self,foldQ,projected,
      Sector.start,h]

end XY.Square.Dots.SpinForm
