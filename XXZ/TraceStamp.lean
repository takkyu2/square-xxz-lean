module

public import XXZ.TraceMove

/-!
# Certification of a single moment in a radial list
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {l r a b : Terms} {u v : ℕ} {D : Dots.Index}
  {hrep : Report}

theorem stamp (d : Names) (R : Library) (f : Dots.Index) (starts : List ℕ)
    (hl : ColumnFor n l) (hr : ColumnFor m r) (h₁ : Good l) (h₂ : Good r)
    (z : Cell) (h : moveTest z l a) (h' : moveTest (z+((u:ℤ),(v:ℤ))) r b)
    (he : confirms (outer d R f b a starts) hrep)
    (hm : n = (n+m)/2 ∧ m = (n+m+1)/2 := by decide) (huv : v ≤ u := by decide) :
    Comes d.D (mulR ((-1:ℤ)^(u+v)) hrep) (label (n+m) (u,v)) :=
  measured hl hr h₁ h₂ z h h' (replace (outer_ok d R f (move_ok h₁ h) (move_ok h₂ h') starts) he) hm huv

def certified (D : Dots.Index) (n u v : ℕ) (r : Report) :=
  Comes D r (label n (u,v))

abbrev Term := ℕ × ℕ × ℕ × Report
def Covers (D : Dots.Index) (l : List Term) :=
  ∀ a ∈ l, certified D a.1 a.2.1 a.2.2.1 a.2.2.2

theorem Covers.cons {l : List Term} {hrep : Report}
    (h : certified D n u v hrep) (hl : Covers D l) :
    Covers D ((n,u,v,hrep)::l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|he
  · exact h
  exact hl a he

theorem Covers.nil (D) : Covers D [] := by simp [Covers]

theorem Covers.join {l r : List Term} (hl : Covers D l) (hr : Covers D r) :
    Covers D (l++r) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

end XY.Square.Bands.Spins
