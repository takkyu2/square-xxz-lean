module

public import XXZ.RegionPower

/-!
# The subgraph obtained by retaining only paired turns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

def plain (l : Letter L) : Letter L :=
  l.bind fun m => if m.2 then some m else none

def turns (u : Story L N) : Story L N := plain ∘ u

theorem forget (hv : Crown.Valid u v) : Crown.Valid (turns u) v := by
  intro i
  have hi := hv i
  cases h : u i with
  | none => simpa [turns,h,plain] using (show Paired none (v i) (v (i+1)) by rwa [← h])
  | some m =>
    rcases m with ⟨e,b⟩
    rw [h,Paired] at hi
    rw [turns,Function.comp_apply,h]
    cases b
    · exact hi.2.2
    exact hi

def loopAt (u : Story L N) (z : Mark L N) := atMark (turns u) z

theorem same_record {x y : Mark L N} (he : loopAt u x = loopAt u y) :
    atMark u x = atMark u y :=
  (nodes u).mpr fun v hv => (nodes (turns u)).mp he v (forget hv)

def parent (u : Story L N) : Component (turns u) → Component u :=
  Quotient.lift (atMark u) (fun _ _ h => same_record (Quotient.sound h))

theorem parent_at (u : Story L N) (z : Mark L N) :
    parent u (loopAt u z) = atMark u z := rfl

theorem inheritance (u : Story L N) (f : Component u → Bool) :
    color (turns u) (f ∘ parent u) = color u f := rfl

end XY.Square.Region
