module

public import XXZ.DotsAxes

/-!
# Reduction of repeated spin labels to a single ordered Pauli string
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

abbrev Mark := ℕ × Dye
abbrev Trace := Stroke ℕ
abbrev Product := ℕ × Trace

def insertMark (a : Mark) : Trace → Product
  | [] => (0,[a])
  | b :: u =>
    bif Nat.beq a.1 b.1 then
      if a.2 == b.2 then (0,u)
      else (if direct a.2 b.2 then 1 else 3,(a.1,third a.2 b.2)::u)
    else bif Nat.ble a.1 b.1 then (0,a::b::u)
    else let z := insertMark a u; (z.1,b::z.2)

def normal : Trace → Product
  | [] => (0,[])
  | a :: u =>
    let v := normal u
    let z := insertMark a v.2
    (Nat.add v.1 z.1,z.2)

def Rising (u : Trace) : Prop := u.Pairwise (fun a b => a.1 < b.1)

theorem mark_src (a : Mark) (u : Trace) (x : Mark) (h : x ∈ (insertMark a u).2) :
    x.1 = a.1 ∨ ∃ y ∈ u, x.1 = y.1 := by
  induction u with
  | nil => simp [insertMark] at h; exact Or.inl (h ▸ rfl)
  | cons b l ih =>
    simp only [insertMark,cond_eq_ite] at h
    split at h
    · split at h
      · exact .inr ⟨x,List.mem_cons_of_mem _ h,rfl⟩
      · rcases List.mem_cons.mp h with rfl|hh
        · exact .inl rfl
        · exact .inr ⟨x,List.mem_cons_of_mem _ hh,rfl⟩
    split at h
    · rcases List.mem_cons.mp h with rfl|hh
      · exact .inl rfl
      · exact .inr ⟨x,hh,rfl⟩
    rcases List.mem_cons.mp h with rfl|hh
    · exact .inr ⟨_,List.mem_cons_self,rfl⟩
    rcases ih hh with h'|⟨y,hy,he⟩
    · exact .inl h'
    · exact .inr ⟨y,List.mem_cons_of_mem _ hy,he⟩

theorem mark_sorted (a : Mark) (u : Trace) (h : Rising u) : Rising (insertMark a u).2 := by
  induction u with
  | nil => simp [Rising,insertMark]
  | cons b l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    simp only [insertMark,Nat.beq_eq,Nat.ble_eq,cond_eq_ite]
    split
    · rename_i he
      split
      · exact h₂
      exact List.pairwise_cons.mpr ⟨by simpa [he] using h₁,h₂⟩
    rename_i he
    split
    · rename_i hh
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hu
      · omega
      · exact lt_of_le_of_lt hh (h₁ x hu)
    rename_i hh
    refine List.pairwise_cons.mpr ⟨?_,ih h₂⟩
    intro x hx
    rcases mark_src a l x hx with h'|⟨y,hy,he⟩
    · omega
    · rw [he]; exact h₁ _ hy

theorem normal_sorted (u : Trace) : Rising (normal u).2 := by
  induction u with
  | nil => exact List.Pairwise.nil
  | cons a l ih => exact mark_sorted a _ ih

def place (p : ℕ → Cell) (u : Trace) := u.map (Prod.map p id)

theorem place_distinct {p : ℕ → Cell} (hp : Function.Injective p) {u : Trace}
    (h : Rising u) : ((place p u).map Prod.fst).Nodup := by
  rw [place,List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact h.imp (fun h₁ => fun he => h₁.ne (hp he))

end XY.Square.Dots
