module

public import XXZ.DotsStation

/-!
# Exhaustion of all incident edges in the stationarity constraints
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

abbrev Edge := Cell × Bool

def fromEdge (e : Edge) : Tile := (0,[e.1,e.1+step e.2])
def sendEdge (w : World) (e : Edge) : Site w.L × Bool := (point w e.1,e.2)

def covers (u : List Cell) (l : List Edge) : Bool :=
  u.all fun x => [false,true].all fun b => l.contains (x,b) && l.contains (x-step b,b)

theorem sends {l : List Edge} (h : l.Nodup) :
    ∀ᶠ w in large, (l.map (sendEdge w)).Nodup := by
  have hi : ∀ᶠ w in large, ∀ a ∈ l, ∀ b ∈ l, point w a.1 = point w b.1 → a.1 = b.1 :=
    all_in fun a _ => all_in fun b _ =>
      (show Tendsto World.L large atTop from tendsto_comap).eventually (project_eventually_eq _ _)
  filter_upwards [hi] with w hw
  exact h.map_on fun a ha b hb he =>
    Prod.ext (hw a ha b hb (congrArg Prod.fst he)) (congrArg (fun z : Site w.L × Bool => z.2) he)

theorem missing {l : List Edge} {u : List Cell} {e : Site w.L × Bool}
    (h : covers u l) (he : e ∉ l.map (sendEdge w)) (x) (hx : x ∈ u) :
    e.1 ≠ point w x ∧ e.1 + project w.L (step e.2) ≠ point w x := by
  have hu := List.all_eq_true.mp (List.all_eq_true.mp h x hx) e.2 (by cases e.2 <;> simp)
  simp only [Bool.and_eq_true,List.contains_iff_mem] at hu
  constructor
  · intro h'
    exact he (List.mem_map.mpr ⟨_,hu.1,Prod.ext h'.symm rfl⟩)
  intro h'
  refine he (List.mem_map.mpr ⟨_,hu.2,Prod.ext ?_ rfl⟩)
  change project w.L (x-step e.2) = e.1
  suffices project w.L (x-step e.2) + project w.L (step e.2) = e.1 + project w.L (step e.2) from add_right_cancel this
  rw [← project_add,sub_add_cancel,h']

theorem station {l : List Edge} {B : Tile}
    (hf : Fit B) (ho : odd B) (hn : l.Nodup) (hc : covers B.2 l) :
    ∀ᶠ w in large, w.Iso → total l (fun e => full w (fromEdge e) B) = 0 := by
  filter_upwards [sends hn,part_adjoint hf .z] with w hw h'
  intro hi
  rw [ite_eq_left ho] at h'
  let q := fun e : Site w.L × Bool =>
    (ev w.ψ (Instrument.indexed w.L pair e * part w B .z)).re
  have he : total l (fun e => full w (fromEdge e) B) = total (l.map (sendEdge w)) q := by
    rw [total_map]
    apply total_eq
    intro e _
    have hd : point w e.1 ≠ point w (e.1+step e.2) := by
      unfold point
      rw [project_add]
      exact neighbor_ne _ _ _
    simp only [fromEdge,bond_column w _ _ hd,q,Instrument.indexed,sendEdge,link,point,project_add]
  rw [he,total,← List.sum_toFinset _ hw,Finset.sum_subset (Finset.subset_univ _)]
  · exact stationary hi h'
  intro e _ hn'
  have hd := missing hc (mt List.mem_toFinset.mpr hn')
  exact outside (neighbor_ne _ _ _) (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) h'

end XY.Square.Dots
