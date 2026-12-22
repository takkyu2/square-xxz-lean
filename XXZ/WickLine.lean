module

public import XXZ.RackFixed

/-!
# Constancy of an original strand in an interval avoiding the turn
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Knot

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

namespace Batch
variable (pack : Batch B h M u A w P F) (hf : Fill u (A.biUnion F) v)
variable {r l : ℕ}
variable {φ ψ : Film L N} {i₀ : ℕ}
include pack

theorem vacant (hj : j ∈ A) (hr : r < 2*(G*D))
    (hn : (pack.pass j hj).job.tick ≠ Reel.clock h j w r)
    (hφ : Crown.Valid (Region.turns u) φ) (hx : x ∈ Loft.area p j B) :
    φ (Reel.clock h j w r) x = φ (Reel.clock h j w (r+1)) x := by
  have he : part (Loft.area p j B) u (Reel.clock h j w) r = none := by
    cases ht : part (Loft.area p j B) u (Reel.clock h j w) r with
    | none => rfl
    | some m => exact (hn (pack.old hj hr ht).1).elim
  have hh := Reel.record (pack.old_closed hj) (clock_succ h j w) hφ r hr
  rw [he] at hh
  have hs : frames (Loft.area p j B) (Reel.clock h j w) φ r =
      frames (Loft.area p j B) (Reel.clock h j w) φ (r+1) := hh
  exact (Reel.clipped hx).symm.trans ((congrFun hs x).trans (Reel.clipped hx))

theorem straight (hj : j ∈ A) (hr : r ≤ l) (hl : l ≤ 2*(G*D))
    (hn : ∀ a, r ≤ a → a < l → (pack.pass j hj).job.tick ≠ Reel.clock h j w a)
    (hφ : Crown.Valid (Region.turns u) φ) (hx : x ∈ Loft.area p j B) :
    φ (Reel.clock h j w r) x = φ (Reel.clock h j w l) x := by
  induction l,hr using Nat.le_induction with
  | base => rfl
  | succ l hrl ih =>
    exact (ih (by omega) (fun a h₁ h₂ => hn a h₁ (by omega))).trans
      (pack.vacant hj hl (hn l hrl (by omega)) hφ hx)

end Batch

end XY.Square.Spool
