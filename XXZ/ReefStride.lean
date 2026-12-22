module

public import XXZ.ReefChild

/-!
# Moving a fixed child by a parent stride in any of the three directions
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

theorem narrow_stride {x y : Facet.Partition N} (h : narrow x y) (i : Fin y.count)
    (b : Fin 2) : h.down (i+1) b = h.down i b + 1 + 1 := by
  have hz : slot h.count (1,0) = 1+1 := (pin_one h.tray).trans (two_nsmul _)
  rw [narrow.down,add_comm i,← slot_add,narrow.down,hz,add_comm (1+1),add_assoc]

theorem stride (h : Split p q) (i : q.Blocks) (b : Bit) (d : Dir) :
    h.down (i+arrow q d) b = h.down i b + arrow p d + arrow p d := by
  rcases d with _|(_|_) <;> apply Prod.ext <;>
    simp [Split.down,arrow,narrow_stride]

theorem up_stride (h : Split p q) (i : p.Blocks) (d : Dir) :
    h.up (i+arrow p d) = h.up i ∨ h.up (i+arrow p d) = h.up i + arrow q d := by
  have hx {M : ℕ} [NeZero M] {x y : Facet.Partition M} (g : narrow x y) (k : Fin x.count) :
      g.up (k+1) = g.up k ∨ g.up (k+1) = g.up k+1 := index_step g.tray k
  rcases d with _|(_|_)
  · simpa [Split.up,arrow] using hx h.t i.1
  · simpa [Split.up,arrow] using hx h.x i.2.1
  simpa [Split.up,arrow] using hx h.y i.2.2

end XY.Square.Reef
