module

public import XXZ.SparMove

/-!
# A preserved strand until a place for insertion is found
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spar

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Tide Sail Keel Walls Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {j k l : ℕ} {a b c w : Site L} {f : Edge L} {r : Fin N}


theorem near.beside (h : near x y) (p : Layout L N) : beside p x y := by
  rcases h with rfl|⟨e,hx,hy⟩
  · exact Spar.beside.refl p _
  exact common p hx hy

def holds (u : Story L N) (x : Site L) (z : Mark L N) :=
  near z.2 x ∧ loopAt u (z.1,x) = loopAt u z

theorem blocks (hn : ¬place u z) (hz : z.1 = i ∨ z.1 = i+1)
    (he : u i = some (e,true)) (hx : holds u x z) (hy : touches z.2 e) :
    incident e x := by
  by_contra hh
  refine hn ⟨i,e,x,hz,he,hy,hx.1,hh,Eq.trans ?_ hx.2⟩
  rcases hz with h|h
  · rw [h]
  rw [h]; exact free he hh

end XY.Square.Spar
