module

public import XXZ.TideShift

/-!
# One-cell shifts and boundary coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem slide_slot (p : Facet.Partition N) (i : Fin p.count) (j : Fin p.width) :
    slide (slot p.size (i,0)) j.val = slot p.size (i,j) := by
  rw [slide,natCast_zsmul]
  exact slot_offset ..

theorem slide_pin (p : Facet.Partition N) (i : Fin p.count) :
    slide (slot p.size (i,0)) p.width = slot p.size (i+1,0) := by
  rw [slide,natCast_zsmul,← Ice.pin_one,slot_add]

theorem same_window {p : Facet.Partition N} {x y : Fin N}
    (h : index p x = index p y) : ∃ b : ℤ, |b| < p.width ∧ slide x b = y := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (slot p.size).surjective x
  obtain ⟨⟨l,k⟩,rfl⟩ := (slot p.size).surjective y
  rw [index_eq,index_eq] at h
  subst l
  refine ⟨(k.val:ℤ)-j.val,by rw [abs_lt]; omega,?_⟩
  rw [← slide_slot p i j,slide_add,show (j.val:ℤ)+(k.val-j.val) = k.val by omega,slide_slot]

end XY.Square.Tide
