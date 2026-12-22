module

public import XXZ.GaleAlarm

/-!
# Time bands of equal length within a rectangular cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {z d : ℕ}

def beat (h : p.t.width = z*d) (j : p.Blocks) (w : Fin z) (i : Fin d) :=
  tickAt p j (slot h (w,i))

def run (h : p.t.width = z*d) (j : p.Blocks) (w : Fin z) :=
  univ.image (beat h j w)

variable {h : p.t.width = z*d} {j : p.Blocks} {k w : Fin z} {x y : Fin d}

omit [NeZero N] in
theorem beat_eq (he : beat h j w x = beat h j k y) : w = k ∧ x = y :=
  Prod.mk.inj ((slot h).injective (tick_inj _ _ he))

omit [NeZero N] in
theorem beat_mem (h : p.t.width = z*d) (j : p.Blocks) (w : Fin z) (x : Fin d) :
    beat h j w x ∈ run h j w :=
  mem_image.mpr ⟨_,mem_univ x,rfl⟩

omit [NeZero N] in
theorem run_card (h : p.t.width = z*d) (j : p.Blocks) (w : Fin z) :
    (run h j w).card = d := by
  rw [run,card_image_of_injective _ (show Function.Injective (beat h j w)
    from fun _ _ he => (beat_eq he).2),card_univ,Fintype.card_fin]

omit [NeZero N] in
theorem run_inside (h : p.t.width = z*d) (j : p.Blocks) (w : Fin z) :
    inside p j (run h j w) := by
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  exact index_eq ..

omit [NeZero N] in
theorem run_unique (hi : i ∈ run h j w) (hj : i ∈ run h j k) : w = k := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,he⟩ := mem_image.mp hj
  exact (beat_eq he.symm).1

end XY.Square.Gale
