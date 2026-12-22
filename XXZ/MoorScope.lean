module

public import XXZ.SparFinish

/-!
# Observing all records with origin in a neighboring cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

def near (p : Layout L N) (j : p.Blocks) (i : Fin N) :=
  univ.filter (fun m : Record L => Region.Close p j (zone p i m.1.1))

def watch (p : Layout L N) (j : p.Blocks) (T : Times N) : MeshSet L N :=
  fun i => if i ∈ T then near p j i else ∅

theorem watch_mem :
    m ∈ watch p j T i ↔ i ∈ T ∧ Region.Close p j (zone p i m.1.1) := by
  by_cases h : i ∈ T <;> simp [watch,near,h]

theorem near_card (hp : Sleet.Fits p n B) (j : p.Blocks) (i : Fin N) :
    (near p j i).card ≤ 216*B^2 := by
  have he : near p j i ⊆ (Dike.around p {j}).biUnion (Gale.incident p) := by
    intro m hm
    have ht : zone p i m.1.1 ∈ Dike.around p {j} := Raft.within (mem_filter.mp hm).2
    refine mem_biUnion.mpr ⟨_,ht,incident_mem.mpr (.inl ?_)⟩
    exact (zone_eq (p:=p) (i:=i) (x:=m.1.1) (j:=zone p i m.1.1) |>.mp rfl).2
  refine ((card_le_card he).trans card_biUnion_le).trans ?_
  refine (sum_le_sum (fun j _ => Gale.incident_card hp j)).trans ?_
  rw [sum_const,smul_eq_mul]
  have hh : (Dike.around p {j}).card ≤ 27 := by simpa using Dike.around_size p {j}
  exact le_trans (Nat.mul_le_mul_right _ hh) (le_of_eq (by ring))

end XY.Square.Moor
