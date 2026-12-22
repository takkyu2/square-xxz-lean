module

public import XXZ.GaleBand

/-!
# The time step at and between band boundaries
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

section
variable {z d : ℕ} {h : p.t.width = z*d} {j : p.Blocks}
  {w k : Fin z} {x y : Fin d}

theorem tick_succ {i a : Fin p.t.width} (j : p.Blocks) (hh : a.val=i.val+1) :
    tickAt p j a = tickAt p j i + 1 := by
  rw [tickAt,tickAt,← slot_step p.t _ _ (show i.val+1 < p.t.width by omega)]
  exact congrArg (slot p.t.size) (Prod.ext rfl (Fin.ext hh))

theorem beat_succ (h : p.t.width = z*d) (j : p.Blocks) (w : Fin z) (hh : y.val=x.val+1) :
    beat h j w y = beat h j w x + 1 := by
  apply tick_succ
  simp only [slot_val]
  omega

theorem beat_next [NeZero d] (h : p.t.width = z*d) (j : p.Blocks)
    (hw : k.val = w.val+1) (hx : x.val+1=d) :
    beat h j k 0 = beat h j w x + 1 := by
  apply tick_succ
  simp only [slot_val,hw,Fin.val_zero,mul_add,mul_one]
  omega

end

def last (d : ℕ) [NeZero d] : Fin d := ⟨d-1,Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩

theorem last_end (d : ℕ) [NeZero d] : (last d).val+1 = d := by
  have := NeZero.pos d
  simp only [last]
  omega

end XY.Square.Gale
