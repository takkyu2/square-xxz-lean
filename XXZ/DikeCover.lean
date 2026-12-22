module

public import XXZ.DikeRamp

/-!
# The size of a neighborhood and the changes at its boundary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (p : Layout L N) (S : Finset p.Blocks)

def around := univ.filter (thick p S)

theorem around_mem {i : p.Blocks} : i ∈ around p S ↔ thick p S i := by simp [around]

theorem inside : S ⊆ around p S :=
  fun i hi => (around_mem p S).mpr ⟨i,hi,Dawn.self ..⟩

theorem around_size : (around p S).card ≤ 27*S.card := by
  let b := fun z : p.Blocks × Dawn.Box => z.1 + Dawn.delta p z.2
  have he : around p S ⊆ (S ×ˢ univ).image b := by
    intro i hi
    obtain ⟨j,hj,hc⟩ := (around_mem p S).mp hi
    obtain ⟨k,hk⟩ := Dawn.move_box hc.swap
    exact mem_image.mpr ⟨(j,k),mem_product.mpr ⟨hj,mem_univ _⟩,hk⟩
  refine (card_le_card he).trans (card_image_le.trans_eq ?_)
  rw [card_product,card_univ,mul_comm]
  norm_num [Dawn.Box,Ice.Dir]

theorem jump_out {f : p.Blocks → α} {y : α} (hf : ∀ i, i ∉ S → f i = y)
    (d : Ice.Dir) : Brook.tally (Brook.jump p f d) ≤ 2*S.card := by
  let e := Equiv.addRight (arrow p d)
  have he : univ.filter (Brook.jump p f d) ⊆ S ∪ S.image e.symm := by
    intro i hi
    by_cases hx : i ∈ S
    · exact mem_union_left _ hx
    have hy : e i ∈ S := by
      by_contra hn
      exact (mem_filter.mp hi).2 ((hf i hx).trans (hf (e i) hn).symm)
    exact mem_union_right _ (mem_image.mpr ⟨e i,hy,e.symm_apply_apply i⟩)
  refine (card_le_card he).trans ((card_union_le ..).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add le_rfl card_image_le

end XY.Square.Dike
