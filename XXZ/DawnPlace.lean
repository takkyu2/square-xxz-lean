module

public import XXZ.DawnBranch

/-!
# A finite set of offsets covers the choices for a child cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

abbrev Box := Dir × Dir × Dir

def unit {k : ℕ} [NeZero k] : Dir → Fin k
  | none => 0
  | some true => 1
  | some false => -1

def delta (p : Layout L N) (b : Box) : p.Blocks := (unit b.1,unit b.2.1,unit b.2.2)

theorem move_one {k : ℕ} [NeZero k] {i j : Fin k} (h : Region.near i j) :
    ∃ b, i + unit b = j := by
  rcases h with rfl|h|h
  · exact ⟨none,add_zero _⟩
  · exact ⟨some true,h⟩
  exact ⟨some false,by rw [← h]; exact add_neg_cancel_right _ _⟩

theorem move_box {i j : p.Blocks} (h : Close p i j) : ∃ b, i + delta p b = j := by
  obtain ⟨x,hx⟩ := move_one h.1
  obtain ⟨y,hy⟩ := move_one h.2.1
  obtain ⟨z,hz⟩ := move_one h.2.2
  exact ⟨(x,y,z),Prod.ext hx (Prod.ext hy hz)⟩

abbrev Place := Box × Bit × Bit

def offset (h : Split p q) (d : Split q r) (i : r.Blocks) (b : Place) :=
  h.down (d.down (i + delta r b.1) b.2.1) b.2.2

theorem Inside.place {h : Split p q} {d : Split q r} {i : p.Blocks} {j : r.Blocks}
    (hi : Inside h d i j) : ∃ b, offset h d j b = i := by
  obtain ⟨b,hb⟩ := move_box hi.center
  obtain ⟨c,hc⟩ := d.all_down (h.up i)
  obtain ⟨e,he⟩ := h.all_down i
  exact ⟨(b,c,e),by simp only [offset,hb,hc,he]⟩

end XY.Square.Dawn
