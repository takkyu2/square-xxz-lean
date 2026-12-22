module

public import XXZ.CrewFinish

/-!
# Connectivity after removing all joining bonds incident on the marked loops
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

def link (u : Story L N) (i : Fin N) (e : Edge L) := u i = some (e,false)

def touches (u : Story L N) (T : Finset (Brook.Loop u)) (i : Fin N) (e : Edge L) :=
  loopAt u (i,e.1) ∈ T ∨ loopAt u (i,tip e) ∈ T

def loose (u : Story L N) (T : Finset (Brook.Loop u)) (f : Film L N) :=
  Crown.Valid (Region.turns u) f ∧ ∀ i e, link u i e → ¬touches u T i e →
    f i e.1 = f i (tip e)

def same (u : Story L N) (T : Finset (Brook.Loop u)) (x y : Mark L N) :=
  ∀ f, loose u T f → f x.1 x.2 = f y.1 y.2

theorem valid (h : Crown.Valid (Region.turns u) f)
    (he : ∀ i e, link u i e → f i e.1 = f i (tip e)) :
    Crown.Valid u f := by
  intro i
  have hi := h i
  rw [Region.turns,Function.comp_apply] at hi
  cases hu : u i with
  | none => rw [hu] at hi; exact hi
  | some m =>
    rcases m with ⟨e,_|_⟩ <;> rw [hu] at hi
    · have ht := he i e hu
      have hv : f i = f (i+1) := hi
      exact ⟨ht,by rw [← hv,ht],hv⟩
    exact hi

theorem links (h : link u i e) :
    node u i e.1 = node u i (tip e) := by
  refine (nodes u).mpr fun f hf => ?_
  have hi := hf i
  rw [show u i = _ from h] at hi
  exact hi.1

end XY.Square.Cord
