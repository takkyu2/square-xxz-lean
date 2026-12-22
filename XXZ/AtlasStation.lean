module

public import XXZ.AtlasPatch

/-!
# Stationarity on each finite support in the spatial certificate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}
  {F : Family} {p q : Region} {x y : World → ℝ}

def contact (B : Book) (D : Index) (s : Script) (k : ℕ) (c : Contact) :=
  testR (tile (edgeKey c) == fromEdge c.edge) (query B D s (edgeKey c) k c.hint)

def line (B : Book) (D : Index) (s : Script) (k : ℕ) : List Contact → Report
  | [] => blank
  | c::l => sumR (contact B D s k c) (line B D s k l)

def equation (B : Book) (D : Index) (s : Script) (e : Equation) :=
  testR (focus (tile e.center) (e.terms.map Contact.edge))
    (mulR e.scale (line B D s e.center e.terms))

def equations (B : Book) (D : Index) (s : Script) : List Equation → Report
  | [] => blank
  | e::l => sumR (equation B D s e) (equations B D s l)

theorem contact_ok (B : Book) (D s k c) :
    Comes D (contact B D s k c) (fun w => full w (fromEdge c.edge) (tile k)) := by
  apply Comes.test
  intro hc
  have he := query_ok B D s (edgeKey c) k c.hint
  rw [eq_of_beq hc] at he
  exact he

theorem line_ok (B : Book) (D s k l) :
    Comes D (line B D s k l)
      (fun w => total (l.map Contact.edge) fun e => full w (fromEdge e) (tile k)) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a l ih => exact (contact_ok B D s k a).add ih

def charges (v : List Equation) (w : World) := total v fun e => e.value w

theorem station_lines (B D s l) :
    Comes D (equations B D s l) (charges l) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons e l ih =>
    exact (eqn_value (e:=e) (line_ok B D s e.center e.terms)).add ih

theorem charges_zero (v) : ∀ᶠ w in large, w.Iso → charges v w = 0 := by
  induction v with
  | nil => exact Eventually.of_forall fun _ _ => rfl
  | cons e l ih =>
    filter_upwards [e.zero,ih] with w hw h' hi
    change e.value w + charges l w = 0
    rw [hw hi,h' hi,add_zero]

def testStation (D : Index) (n : ℕ) (B : Book) (v : List Equation)
    (s : Script) (l : Slice) :=
  agrees D n l none (equations B (D ∘ l.labels) s v)

theorem station_done {B v s l} (h : testStation D n B v s l) : Earns D n (spread l) := by
  filter_upwards [relocate (E:=none) (station_lines B (D ∘ l.labels) s v) h,charges_zero v] with w hw hz hi
  rw [hz hi] at hw
  exact ⟨0,hw,le_rfl⟩

end XY.Square.Dots.Atlas
