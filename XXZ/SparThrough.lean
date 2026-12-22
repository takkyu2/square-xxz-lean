module

public import XXZ.SparHold

/-!
# The starting strand stays within one edge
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

theorem straight_loop (h : ∀ e, u i = some (e,true) → ¬incident e x) :
    loopAt u (i,x) = loopAt u (i+1,x) := by
  apply (nodes _).mpr
  intro v hv
  have he := hv i
  rw [Region.turns,Function.comp_apply] at he
  cases hm : u i with
  | none => rw [hm] at he; exact congrFun he x
  | some m =>
    rcases m with ⟨e,_|_⟩
    · rw [hm] at he; exact congrFun he x
    exact (nodes _).mp (free hm (h e hm)) _ hv

theorem endpoint (h : vertical i z.1 z'.1) : z.1=i ∨ z.1=i+1 :=
  h.imp And.left And.left

theorem quiet (hn : ¬place u z) (hi : z.1=i ∨ z.1=i+1)
    (hs : ∀ e, u i = some (e,true) → ¬incident e z.2)
    (h : near z.2 x) : ∀ e, u i=some (e,true) → ¬incident e x := by
  intro e he hx
  exact hs e he (blocks hn hi he ⟨.inl rfl,rfl⟩ ⟨x,h,hx⟩)

theorem preserved (hn : ¬place u z) (h : path u z z')
    (hl : loopAt u z = loopAt u z') (hx : holds u x z) : holds u x z' := by
  rcases h with ⟨i,hi,he,hs⟩|⟨i,e,hi,he,hu,hz,hz'⟩
  · refine ⟨by rw [he]; exact hx.1,Eq.trans ?_ (hx.2.trans hl)⟩
    have ht := straight_loop (quiet hn (hi.imp And.left And.left) hs hx.1)
    rcases hi with h|h <;> rw [h.1,h.2]
    · exact ht.symm
    exact ht
  exact ⟨.inr ⟨e,hz',blocks hn hi hu hx ⟨_,.inl rfl,hz⟩⟩,by rw [he,hx.2,hl]⟩

end XY.Square.Spar
