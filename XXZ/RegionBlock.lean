module

public import XXZ.TrailMass

/-!
# Block indices advance by at most one on a cyclic axis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

def index (q : Facet.Partition N) (i : Fin N) := ((slot q.size).symm i).1

omit [NeZero N] in
theorem index_eq (q : Facet.Partition N) (i : Fin q.count) (j : Fin q.width) :
    index q (slot q.size (i,j)) = i := by simp [index]

theorem slot_step (q : Facet.Partition N) (i : Fin q.count) (j : Fin q.width)
    (h : j.val+1 < q.width) :
    slot q.size (i,⟨j.val+1,h⟩) = slot q.size (i,j)+1 := by
  have he := (slot q.size (i,⟨j.val+1,h⟩)).isLt
  simp only [slot_val] at he
  apply Fin.ext
  rw [Fin.val_add,slot_val,slot_val,Fin.val_mk,Facet.next_val q.even_N,Nat.mod_eq_of_lt (by omega)]
  omega

theorem slot_end (q : Facet.Partition N) (i : Fin q.count) (j : Fin q.width)
    (h : j.val+1 = q.width) :
    slot q.size (i,j)+1 = slot q.size (i+1,0) := by
  rw [← slot_add,← slot_offset q.size i j,pin_one]
  rw [add_assoc,← succ_nsmul,h]

theorem index_step (q : Facet.Partition N) (i : Fin N) :
    index q (i+1) = index q i ∨ index q (i+1) = index q i + 1 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (slot q.size).surjective i
  by_cases h : b.val+1 < q.width
  · exact Or.inl (by rw [← slot_step q a b h,index_eq,index_eq])
  exact Or.inr (by rw [slot_end q a b (by omega),index_eq,index_eq])

end XY.Square.Region
