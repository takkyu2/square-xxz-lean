module

public import XXZ.SparWay

/-!
# Projection of one oriented step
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

theorem move (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) :
    path u z (Coil.forward ho u z) := by
  obtain ⟨⟨i,x⟩,rfl⟩ := (Coil.input L N ho).surjective z
  change path u (enter ho i x) (Coil.forward ho u (enter ho i x))
  rw [forward_at]
  have hs : (enter ho i x).1=i ∨ (enter ho i x).1=i+1 :=
    (enter_time ho i x).imp And.left And.left
  by_cases h : ∃ e, u i=some (e,true) ∧ incident e x
  · obtain ⟨e,he,hx⟩ := h
    rw [he,Coil.across]
    refine .inr ⟨i,e,hs,?_,he,hx,?_⟩
    · rcases hx with rfl|rfl
      · rw [Equiv.swap_apply_left]; exact (cross_time ho i e).1
      rw [Equiv.swap_apply_right]; exact (cross_time ho i e).2
    rcases hx with rfl|rfl
    · rw [Equiv.swap_apply_left]; exact .inr rfl
    rw [Equiv.swap_apply_right]; exact .inl rfl
  have hf : Coil.across (u i) x = x := by
    cases he : u i with
    | none => rfl
    | some m =>
      rcases m with ⟨e,_|_⟩
      · rfl
      exact Equiv.swap_apply_of_ne_of_ne (fun h₀ => h ⟨e,he,.inl h₀⟩) (fun h₀ => h ⟨e,he,.inr h₀⟩)
  rw [hf]
  exact .inl ⟨i,enter_time ho i x,rfl,fun e he hx => h ⟨e,he,hx⟩⟩

end XY.Square.Spar
