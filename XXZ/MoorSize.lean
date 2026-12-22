module

public import XXZ.MoorSeat

/-!
# All eligible visits for one band lie on two slices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable [NeZero H] [NeZero z] {h : p.t.width=z*H} {w : Fin z}
  {P : Mark L N → Prop} {v : Mark L N}

theorem chair_size (hp : Sleet.Fits p M.n B) (h : p.t.width=z*H)
    (u : Story L N) (P : Mark L N → Prop) (x : Seats p z) :
    (chair h M u P x).card ≤ 2*B^2 := by
  unfold chair
  split
  · rw [card_product,ground_card hp]
    exact Nat.mul_le_mul_right _ ((card_insert_le ..).trans (by simp))
  simp

theorem take_seat (hp : Sleet.Fits p M.n B) (hb : 2 ≤ B)
    (hv : earned h M u P v) :
    v ∈ (seats h M u P).biUnion (chair h M u P) := by
  obtain ⟨w,D,hD⟩ := hv
  have h₁ : Nonempty (Job h M u (loc p v) w P) := ⟨D⟩
  refine mem_biUnion.mpr ⟨(loc p v,w),mem_filter.mpr ⟨mem_univ _,h₁⟩,?_⟩
  rw [chair,dite_eq_left h₁]
  have he := D.same (Classical.choice h₁) hp hb
  have ht := D.timing
  rw [hD,he] at ht
  exact mem_product.mpr ⟨by simpa only [mem_insert,mem_singleton] using ht,
    (loc_eq (p:=p) (z:=v) (j:=loc p v) |>.mp rfl).2⟩

end XY.Square.Moor
