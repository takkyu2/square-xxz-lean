module

public import XXZ.ShoalBend

/-!
# Horizontal part of the discrete line integral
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

variable (ho : 2 ∣ L+3) (P : Fin N → Site L → ℝ)

def Pairs (P : Fin N → Site L → ℝ) (u : Story L N) (v : Film L N) :=
  ∀ i e, u i = some (e,true) → P (i+1) e.1 ≠ P (i+1) (tip e) →
    v i e.1 = v i (tip e) ∧ v (i+1) e.1 = v (i+1) (tip e)

theorem horizontal
    (hh : ∀ i e, H i e = P (i+1) e.1 - P (i+1) (tip e))
    (u : Story L N) (v : Film L N) (he : Pairs P u v) :
    ∑ i, passage ho (H i) (u i) (v i) (v (i+1)) =
      ∑ z, value v z * (finish ho P z - start ho P (Coil.forward ho u z)) := by
  rw [← Equiv.sum_comp (input L N ho),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [input,Equiv.coe_fn_mk,finish_enter,forward_at,start_leave]
  cases h : u i with
  | none => simp [passage,across]
  | some m =>
    rcases m with ⟨e,_|_⟩
    · simp [passage,across]
    rw [passage,hh]
    exact (at_turn ho (A:=P (i+1)) e v i (he i e h)).symm

theorem integral (hq : ∀ i x, δ * Q i x = P i x - P (i+1) x)
    (hh : ∀ i e, H i e = P (i+1) e.1 - P (i+1) (tip e))
    (u : Story L N) (v : Film L N) (he : Pairs P u v) :
    score ho Q H δ u v =
      ∑ z, value v z * (start ho P z - start ho P (Coil.forward ho u z)) := by
  rw [score,sum_add_distrib,vertical ho P hq,horizontal ho P hh u v he,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by ring

end XY.Square.Shoal
