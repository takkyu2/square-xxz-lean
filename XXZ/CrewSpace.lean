module

public import XXZ.CrewProfit

/-!
# Keeping half of every subinterval free
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crew

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {V : Story L N} {i r : Fin N} {m : Record L}

variable {J : Finset (Ticket L N)} {a b : Ticket L N}

variable [NeZero B] [NeZero G]

theorem capacity (k : Bench M B G D) (hp : Sleet.Fits p M.n B)
    (hl : light M.mesh (Moor.room B G) u)
    (hn : J.card ≤ G*A.card) :
    2*(work u + J.card) ≤ D := by
  have hδ : 0 < M.mesh := Frost.dtpos M.scene.hb N
  have hG := NeZero.pos G
  have hB := NeZero.pos B
  have hv := Kite.identity k.scale.toLab
  have hh : (A.card:ℝ) ≤ M.β*volume L :=
    le_trans (Nat.cast_le.mpr (card_le_univ A))
      (Region.size_cost hp ⟨hv.ge,by linarith [Nat.cast_nonneg (α:=ℝ) N]⟩)
  have hx : (J.card:ℝ) ≤ extra B G M.β L := by
    refine le_trans (Nat.cast_le.mpr hn) ?_
    rw [Nat.cast_mul,extra]
    exact mul_le_mul (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (Nat.one_le_of_lt (by positivity : 0 < B^16*B)))) hh
        (by positivity) (by positivity)
  have hu : M.mesh*(J.card:ℝ) ≤ Moor.room B G :=
    (mul_le_mul_of_nonneg_left hx hδ.le).trans k.slack
  have he : M.mesh*D = 4*Moor.room B G := by
    have hs := k.cost
    rw [Nat.cast_mul] at hs
    unfold Moor.room
    field_simp
    linarith
  have hr : (2:ℝ)*((work u:ℝ)+J.card) ≤ D := by
    apply le_of_mul_le_mul_left _ hδ
    unfold light at hl
    linarith only [hl,hu,he]
  exact_mod_cast hr

end XY.Square.Crew
