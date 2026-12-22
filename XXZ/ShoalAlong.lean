module

public import XXZ.ShoalIndex

/-!
# Face conditions for the history of the last hit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shoal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Canal
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) (u : Story L N) (T : Mark L N → Option Bool)

theorem unturned {l : Letter L} (h : ¬Turn l x) : across l x = x := by
  cases l with
  | none => rfl
  | some m =>
    rcases m with ⟨e,_|_⟩
    · rfl
    exact Equiv.swap_apply_of_ne_of_ne (fun he => h ⟨e,rfl,.inl he⟩)
      (fun he => h ⟨e,rfl,.inr he⟩)

theorem along (hx : ¬Turn (u i) x) (h : T (i,x) = T (i+1,x)) :
    guide ho u T i x = guide ho u T (i+1) x := by
  apply (straight ho _ i x).mp
  have hh : Coil.forward ho u (enter ho i x) = leave ho i x := by
    rw [forward_at,unturned hx]
  rw [← hh]
  apply agree
  rw [hh]
  by_cases he : shade ho x = 0 <;> simp only [enter,leave,he,ite_false,ite_true,h]

theorem across_pair (hi : u i = some (e,true))
    (ha : T (i,e.1) = T (i,tip e)) (hb : T (i+1,e.1) = T (i+1,tip e)) :
    guide ho u T i e.1 = guide ho u T i (tip e) ∧
    guide ho u T (i+1) e.1 = guide ho u T (i+1) (tip e) := by
  have ht : shade ho (tip e) = 0 ↔ shade ho e.1 ≠ 0 := by
    rw [shade_tip]; exact (show ∀ z : ZMod 2, z+1=0 ↔ z≠0 by decide) _
  have h₁ := agree ho u T (enter ho i e.1)
  have h₂ := agree ho u T (enter ho i (tip e))
  rw [forward_at,hi,across,Equiv.swap_apply_left] at h₁
  rw [forward_at,hi,across,Equiv.swap_apply_right] at h₂
  apply (bent ho _ i e).mp
  constructor
  · apply h₁
    by_cases he : shade ho e.1 = 0 <;> simp [enter,leave,he,ht,ha,hb]
  apply h₂
  by_cases he : shade ho e.1 = 0 <;> simp [enter,leave,he,ht,ha,hb]

end XY.Square.Shoal
