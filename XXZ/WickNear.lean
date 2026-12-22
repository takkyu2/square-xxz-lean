module

public import XXZ.WickSide

/-!
# Boundary representatives remain nearby on the larger grid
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

theorem nearby (hj : j ∈ A) (hr : r < 2*(G*D)) (hl : l ≤ 2*(G*D)) (x : Site L) :
    Region.Close p (loc p (Reel.clock h j w r,x)) (loc p (Reel.clock h j w l,x)) := by
  refine ⟨?_,.inl rfl,.inl rfl⟩
  change Region.near (index p.t _) (index p.t _)
  rw [clock_index (pack.room hj) hr]
  rcases hl.eq_or_lt with he|ht
  · have : 0 < G*D := NeZero.pos _
    rw [show l=l-1+1 by omega,clock_succ]
    have ha := index_step p.t (Reel.clock h j w (l-1))
    rw [clock_index (pack.room hj) (show l-1 < 2*(G*D) by omega)] at ha
    exact ha.elim (fun h => .inl h.symm) (fun h => .inr (.inl h.symm))
  exact .inl (clock_index (pack.room hj) ht).symm

include hf in
theorem find (t : Tower n p M.p) (a : Mark L N) :
    ∃ b, relation B h A w u v a b ∧ Region.Close M.q (loc M.q a) (loc M.q b) := by
  obtain ⟨i,x⟩ := a
  by_cases ha : Knot.interior B h A w i x
  · obtain ⟨j,hj,r,_,hr,rfl,hx⟩ := ha
    obtain ⟨l,hl,he⟩ := pack.side hj hr hx
    refine ⟨(Reel.clock h j w l,x),?_,?_⟩
    · intro φ ψ hφ _ ht
      apply (he φ hφ).trans
      apply ht
      rcases hl with rfl|rfl
      · exact (pack.patch hf).start hj hx
      exact (pack.patch hf).final hj hx
    · have hh := (Shore.join t M.s).close (pack.nearby hj hr (l:=l) (by omega) x)
      rwa [Tower.at_mark,Tower.at_mark] at hh
  exact ⟨_,Knot.fixed ha,Dawn.self ..⟩

end Batch

end XY.Square.Spool
