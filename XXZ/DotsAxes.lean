module

public import XXZ.DotsFold

/-!
# Dihedral projections for ordinary and reflected spin blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

theorem keepX : Preserves false (base false) flipX :=
  keep (fun x => by simp [flipX]) Motion.horizontal

theorem keepY : Preserves false (base false) flipY :=
  keep (fun x => by simp [flipY]) Motion.vertical

theorem keepD : Preserves false (base false) diag :=
  keep (fun x => by simp [diag]) Motion.diagonal

theorem keepWall : Preserves true (base true) flipY := by
  refine ⟨keepY.sq,?_,?_⟩
  · intro A ha
    refine ⟨ha.1.push_ok keepY.sq.injective,fun _ x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ha.2 rfl y hy
  intro w A B ha hb
  have he : push wall (push flipY B) = push flipY (push wall B) := by
    rw [push_comp,push_comp]; rfl
  simp only [base,ite_true,he,(Motion.vertical w).full_move ha.1 (hb.1.push_ok inj_wall)]
  simp [code,odd,push]

def axes (s t : ℤ) := projectQ (projectQ (base false) flipX s) flipY t

theorem axes_law {s t : ℤ} (hs : s*s = 1) (ht : t*t = 1) : Law false (axes s t) :=
  ((base_law _).fold keepX hs).fold (keepY.fold keepX (fun _ => rfl) _) ht

theorem keepDiag (s : ℤ) : Preserves false (axes s s) diag := by
  refine ⟨keepD.sq,keepD.ok,?_⟩
  intro w A B ha hb
  have hx (u) : push flipX (push diag u) = push diag (push flipY u) := by
    rw [push_comp,push_comp]; rfl
  have hy (u) : push flipY (push diag u) = push diag (push flipX u) := by
    rw [push_comp,push_comp]; rfl
  have hxy (u) : push flipY (push flipX u) = push flipX (push flipY u) := by
    rw [push_comp,push_comp]; rfl
  simp only [axes,projectQ,hx,hy,hxy,keepD.both w ha hb,keepD.both w ha (keepX.ok hb),
    keepD.both w ha (keepY.ok hb),keepD.both w ha (keepX.ok (keepY.ok hb))]
  ring

inductive Mode where
  | half (y : Bool)
  | skew
  | both (x d : Bool)
  deriving DecidableEq, Repr

def sign (b : Bool) : ℤ := if b then -1 else 1
theorem sign_sq (b) : sign b * sign b = 1 := by cases b <;> rfl

def Mode.rp : Mode → Bool
  | .half _ => true
  | _ => false

def form : Mode → Kernel
  | .half b => projectQ (base true) flipY (sign b)
  | .skew => axes (-1) 1
  | .both b d => projectQ (axes (sign b) (sign b)) diag (sign d)

theorem proj_law (p : Mode) : Law p.rp (form p) := by
  cases p with
  | half b => exact (base_law _).fold keepWall (sign_sq b)
  | skew => exact axes_law (by decide) (by decide)
  | both b d =>
    exact (axes_law (sign_sq b) (sign_sq b)).fold (keepDiag _) (sign_sq d)

end XY.Square.Dots
