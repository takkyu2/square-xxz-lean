module

public import XXZ.ReefStride

/-!
# Exactly half of the children touch each directed face
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reef

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N} {h : Split p q}

def bit (b : Bit) : Dir → Fin 2
  | none => b.1
  | some false => b.2.1
  | some true => b.2.2

theorem narrow_next {x y : Facet.Partition N} (g : narrow x y) (i : Fin y.count)
    (j : Fin 2) : g.up (g.down i j + 1) = if j = 1 then i+1 else i := by
  fin_cases j
  · have he : g.down i 1 = g.down i 0 + 1 := slot_step g.tray i 0 (Nat.lt_succ_self 1)
    change g.up (g.down i 0 + 1) = if (0:Fin 2) = 1 then i+1 else i
    simp [← he,narrow.up_down]
  have he : g.down i 1 + 1 = g.down (i+1) 0 := slot_end g.tray i 1 rfl
  change g.up (g.down i 1 + 1) = if (1:Fin 2) = 1 then i+1 else i
  simp [he,narrow.up_down]

theorem at_face (h : Split p q) (i : q.Blocks) (b : Bit) (d : Dir) :
    h.up (h.down i b + arrow p d) = if bit b d = 1 then i + arrow q d else i := by
  rcases i with ⟨t,x,y⟩
  rcases d with _|(_|_) <;> simp only [bit,arrow,Split.up,Split.down,Prod.fst_add,
    Prod.snd_add,add_zero,narrow.up_down,narrow_next] <;>
      split <;> simp_all

end XY.Square.Reef
