module

public import XXZ.PierSum

/-!
# Counting active vertices and their adjacent bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

def tally {X : Type} [Fintype X] (P : X → Prop) : ℕ :=
  (univ.filter P).card

theorem tally_eq {X : Type} [Fintype X] (P : X → Prop) :
    tally P = ∑ x, if P x then 1 else 0 := by
  simp [tally]

omit [NeZero N] in
theorem by_time {X : Type} [Fintype X] (P : Fin N × X → Prop) :
    tally P = ∑ i, tally (fun x => P (i,x)) := by
  simp only [tally_eq,Fintype.sum_prod_type]

variable (A : Mark L N → Prop)

def support (i : Fin N) :=
  (univ.filter fun x => A (i,x)).biUnion Walls.starAt

omit [NeZero N] in
theorem active (h : A (i,x)) (he : incident e x) :
    e ∈ support A i :=
  mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,star_mem he⟩

omit [NeZero N] in
theorem active_le : Pier.total (support A) ≤ 4 * tally A := by
  rw [by_time A,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine card_biUnion_le.trans ?_
  exact (sum_le_sum (fun x _ => star_bound x)).trans_eq
    (by simp [tally,mul_comm])

end XY.Square.Brook
