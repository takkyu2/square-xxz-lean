module

public import XXZ.CordKeep

/-!
# The relation of the strands before and after the local operations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cord

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)} {T' : Finset (Brook.Loop v)}
  {a b x y : Mark L N} {e : Edge L} {f g : Film L N}
  {R : Mark L N → Mark L N → Prop}

def lift (u v : Story L N) (R : Mark L N → Mark L N → Prop) :=
  ∀ f, Crown.Valid (Region.turns u) f → ∃ g, Crown.Valid (Region.turns v) g ∧
    ∀ x y, R x y → f x.1 x.2 = g y.1 y.2

structure Trace (M : Board L N) (u v : Story L N) (R : Mark L N → Mark L N → Prop) : Prop where
  out : lift u v R
  back : lift v u (flip R)
  find : ∀ x, ∃ y, R x y ∧ Region.Close M.q (loc M.q x) (loc M.q y)
  zero : ∀ x, R (0,x) (0,x)
  fixed : ∀ i e, link u i e → R (i,e.1) (i,e.1) ∧ R (i,tip e) (i,tip e)
  keep : ∀ i e, link u i e → link v i e
  small : ∀ j, Facet.share (fun i => ¬R (M.p.pos j i) (M.p.pos j i)) ≤ M.e

theorem lift.equal (h : lift u v R) (hx : R x a) (hy : R y b)
    (he : loopAt v a = loopAt v b) : loopAt u x = loopAt u y := by
  refine (nodes _).mpr fun f hf => ?_
  obtain ⟨g,hg,ht⟩ := h f hf
  exact (ht _ _ hx).trans (((nodes _).mp he g hg).trans (ht _ _ hy).symm)

theorem Trace.same_loop (h : Trace M u v R) (hx : R x a) (hy : R y b) :
    loopAt u x = loopAt u y ↔ loopAt v a = loopAt v b :=
  ⟨h.back.equal hx hy,h.out.equal hx hy⟩

end XY.Square.Cord
