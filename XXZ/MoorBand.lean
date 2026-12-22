module

public import XXZ.MoorGap

/-!
# A visible record is followed by another band in the same cell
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

variable [NeZero z] [NeZero H] {h : p.t.width=z*H} {w k : Fin z} {x : Site L} {e : Edge L}

omit [NeZero N] [NeZero z] [NeZero H] in
theorem band (ht : p.t.width=z*H) (hi : index p.t i = j.1) :
    ∃ w b, beat ht j w b = i := by
  obtain ⟨a,rfl⟩ := tick_iff.mp hi
  obtain ⟨⟨w,b⟩,rfl⟩ := (slot ht).surjective a
  exact ⟨w,b,rfl⟩

theorem clear.room (hc : clear h j u) (hi : i ∈ run h j w) (ha : active p j u i) :
    w.val+1 < z := by
  have hn : w ≠ Gale.last z := fun he => hc.free (mem_union_right _ (he ▸ hi)) ha
  have hu := last_end z
  have hv : w.val ≠ (Gale.last z).val := fun he => hn (Fin.ext he)
  omega

theorem clear.same (hc : clear h j u) (hi : index p.t i = j.1) (ha : active p j u i) :
    index p.t (i+1) = j.1 := by
  obtain ⟨w,b,hb⟩ := band h hi
  have hw := hc.room (hb ▸ beat_mem h j w b) ha
  rw [← hb]
  by_cases ha' : b.val+1 < H
  · rw [← beat_succ h j w (y:=⟨_,ha'⟩) rfl]
    exact index_eq ..
  rw [← beat_next h j (k:=⟨_,hw⟩) rfl (show b.val+1=H by omega)]
  exact index_eq ..

end XY.Square.Moor
