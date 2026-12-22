module

public import XXZ.KiteOctant

/-!
# Reading all children as shifts of the first
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {h : Split p q} {v : Film L N} {j : q.Blocks}

theorem at_corner (hp : Sleet.Fits p n B) (h : Split p q) (j : q.Blocks) (b : Bit) :
    pin p (h.down j b) = pin q j + Sleet.corner L N (n*B) B b := by
  rw [pin,← h.pos,← pin_add]
  congr 1
  change Sleet.span L N (slot h.t (b.1,0),slot h.x (b.2.1,0),slot h.y (b.2.2,0)) =
    Sleet.corner L N (n*B) B b
  unfold Sleet.span Sleet.corner
  rw [slot_val h.t,slot_val h.x,slot_val h.y]
  simp only [Fin.val_zero,zero_add,hp.time,hp.x,hp.y]

theorem first (hp : Sleet.Fits p n B) (h : Split p q) (j : q.Blocks) :
    pin p (h.down j 0) = pin q j := by simp [at_corner hp h,Sleet.corner,Sleet.offset]

theorem child_view (h : Split p q) (j : q.Blocks) (v : Film L N) (b : Bit) :
    q.view j v ∘ octant h b = p.view (h.down j b) v := by
  funext x
  simp only [Function.comp_apply,Layout.view,octant,h.pos]

def swing (p : Layout L N) (n B : ℕ) (b : Bit) (v : Film L N) :=
  changeAt p.parity (n*B) B (pin p) 0 (Sleet.corner L N (n*B) B b) v

theorem test (hp : Sleet.Fits p n B) (h : Split p q)
    (j : q.Blocks) (v : Film L N) (b : Bit) :
    swing p n B b v (h.down j 0) =
      magnet (p.view (h.down j 0) v) - magnet (p.view (h.down j b) v) := by
  rw [swing,changeAt,add_zero,first hp h,← at_corner hp h,← first hp h,
    mild_mag p hp.time hp.x hp.y,mild_mag p hp.time hp.x hp.y]

end XY.Square.Kite
