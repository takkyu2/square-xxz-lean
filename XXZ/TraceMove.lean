module

public import XXZ.TraceTable
public import XXZ.TraceVectors

/-!
# Transporting both spin columns to the common lattice window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {l r a b : Terms} {p : Cell} {u v : ℕ} {D : Dots.Index} {hrep : Report}

def checked (l : Terms) : Bool := l.all fun t => validTile (tile t.1)
theorem checked_good (h : checked l) : Good l :=
  fun a ha => valid_tile (List.all_eq_true.mp h a ha)

def moveTest (p : Cell) (l a : Terms) : Bool :=
  (l.map fun i => (shapeAt p i.1,i.2)) == (a.map fun i => (tile i.1,i.2))

theorem move_ok (hl : Good l) (h : moveTest p l a) : Good a := by
  intro i hi
  have he := eq_of_beq h
  have hm : (tile i.1,i.2) ∈ l.map (fun j => (shapeAt p j.1,j.2)) := by
    rw [he]; exact List.mem_map_of_mem hi
  obtain ⟨j,hj,hh⟩ := List.mem_map.mp hm
  rw [← (Prod.mk.inj hh).1]
  exact (hl j hj).push_ok (show Function.Injective (plus p) from fun _ _ h' => add_left_cancel h')

theorem bil_map (w) (p q : Cell) (h : moveTest p l a) (h' : moveTest q r b) :
    paired w a b = bil l r (fun i j => full w (shapeAt p i) (shapeAt q j)) := by
  have h1 := eq_of_beq h
  have h2 := eq_of_beq h'
  have he := congrArg₂ (fun x y => bil x y (full w)) h1 h2
  simp only [bil,total_map] at he
  exact he.symm

theorem contraction_eq (hl : Good l) (hr : Good r) (p z : Cell)
    (h : moveTest z l a) (h' : moveTest (z+p) r b) (w) :
    paired w a b = contraction w l r p := by
  rw [bil_map w _ _ h h',contraction,bil,bil]
  apply total_eq
  intro i hi
  apply total_eq
  intro j hj
  have hf : Fit (shapeAt p j.1) :=
    (hr j hj).push_ok (show Function.Injective (plus p) from fun _ _ h' => add_left_cancel h')
  have he := (Motion.translate w z).full_move (hl i hi) hf
  rw [shapeAt,push_comp,show plus z ∘ plus p = plus (z+p) by funext x; simp [plus,add_assoc]] at he
  exact congrArg (fun t => (i.2:ℝ) * j.2 * t) he

def label (n : ℕ) (p : Cell) (w : World) :=
  stagger (rep p) * score w (rep p) (n/2) ((n+1)/2)

theorem measured (hl : ColumnFor n l) (hr : ColumnFor m r) (h₁ : Good l) (h₂ : Good r)
    (z : Cell) (h : moveTest z l a) (h' : moveTest (z+((u:ℤ),(v:ℤ))) r b)
    (hc : Comes D hrep (fun w => paired w a b)) (hm : n = (n+m)/2 ∧ m = (n+m+1)/2) (huv : v ≤ u) :
    Comes D (mulR ((-1:ℤ)^(u+v)) hrep) (label (n+m) (u,v)) := by
  filter_upwards [hc.mul ((-1:ℤ)^(u+v)),moment_eq hl hr ((u:ℤ),(v:ℤ))] with w hw he
  have hp : (((-1:ℤ)^(u+v):ℤ):ℝ) = stagger (u,v) := by
    change _ = (-1:ℝ)^((u:ℤ)+(v:ℤ))
    rw [← Nat.cast_add,zpow_natCast,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [hp,contraction_eq h₁ h₂ _ _ h h'] at hw
  have hv : rep ((u:ℤ), (v:ℤ)) = ((u:ℤ),(v:ℤ)) := by
    have hle : (v:ℤ) ≤ (u:ℤ) := by exact_mod_cast huv
    simp only [rep,Int.abs_natCast,max_eq_left hle,min_eq_right hle]
  rw [label,hv,← hm.1,← hm.2,← he]
  exact hw

theorem good0 : Good vec0 := checked_good (by decide +kernel)
theorem good1 : Good vec1 := checked_good (by decide +kernel)
theorem good2 : Good vec2 := checked_good (by decide +kernel)
theorem good3 : Good vec3 := checked_good (by decide +kernel)

end XY.Square.Bands.Spins
