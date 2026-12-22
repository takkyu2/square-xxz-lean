module

public import XXZ.ShoalReach

/-!
# Constant temporal probes on a collection of space-time cells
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

variable (ho : 2 ∣ L+3) (u : Story L N)

structure Band (D : Fin N → Gate L) (Q : Fin N → Site L → ℝ) : Prop where
  time : ∀ i x, x ∉ (D i).slots → Q i x = Q (i+1) x
  base : ∀ i x, x ∉ (D i).slots → i.val+1 < N
  turn : ∀ i e, (e,true) ∉ (D i).cut →
    Q i e.1 = Q i (tip e) ∧ Q (i+1) e.1 = Q (i+1) (tip e)
  seam : ∀ i e, (e,false) ∉ (D i).cut → Q i e.1 = 0 ∧ Q i (tip e) = 0

theorem band_balance (h : Band D Q) (hl : ∀ i, Linear (D i) ho (Q i) 0) :
    Balanced ho D δ u := by
  let A (i : Fin N) (x : Site L) := -i.val * (δ * Q i x)
  let B (i : Fin N) (x : Site L) := -((i.val:ℝ)+1) * (δ * Q i x)
  refine balance ho (H:=0) hl A B (fun i x => by unfold A B; ring) ?_ ?_ u
  · intro i x hx
    have hh := h.base i x hx
    have hi : (i+1).val = i.val+1 := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < N),Nat.mod_eq_of_lt hh]
    simp only [A,B,hi,Nat.cast_add,Nat.cast_one,h.time _ _ hx]
  intro i e he
  simp only [B,(h.turn i e he).1,sub_self,Pi.zero_apply]

def masked (Q : Fin N → Site L → ℝ) (v : Film L N) : Film L N :=
  fun i x => if Q i x = 0 then false else v i x

theorem straight_film (ho : 2 ∣ L+3) {v : Film L N} (hv : Crown.Valid (Region.turns u) v)
    (hx : ¬Turn (u i) x) : v i x = v (i+1) x := by
  have hh := (film_iff ho _ v).mp hv (enter ho i x)
  rwa [forward_at,unturned hx,straight] at hh

end XY.Square.Shoal
