module

public import XXZ.WickGrid

/-!
# Only marks in two bands can lose their identity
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

theorem two (k : p.Blocks) (q : Fin z) (b : Fin (G*D)) (x : Site L)
    (ha : ¬relation B h A w u v (beat h k q b,x) (beat h k q b,x)) :
    q=w ∨ q=Gale.next w := by
  obtain ⟨j,hj,r,_,hr,he,_⟩ := not_not.mp (fun h₀ => ha (Knot.fixed h₀))
  have ht := clock_in (h:=h) (j:=j) (pack.room hj) hr
  rw [he] at ht
  exact (mem_union.mp ht).imp band_of band_of

theorem fraction (k : p.Blocks) :
    Facet.share (fun i => ¬relation B h A w u v (p.pos k i) (p.pos k i)) ≤ 2/(z:ℝ) := by
  refine le_trans ?_ (pair_bound w)
  rw [share_eq,share_eq,Sleet.take_product,Sleet.via (slot h)]
  apply uniform_le
  intro a
  refine (uniform_le ?_).trans_eq (uniform_const _)
  intro b
  refine (uniform_le ?_).trans_eq (uniform_const _)
  intro x
  split
  · rename_i hn
    rw [ite_eq_left (pack.two (v:=v) k a b (land p k x) hn)]
  split <;> norm_num

end Batch

end XY.Square.Spool
