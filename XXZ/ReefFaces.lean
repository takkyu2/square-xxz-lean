module

public import XXZ.ReefRound

/-!
# Counting the left and right endpoints of internal jumps
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reef

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable (p : Layout L N) (A : p.Blocks → Prop) (f : p.Blocks → α)

def faces := univ.filter fun z : Dir × p.Blocks => Cross A f z.2 (z.2 + arrow p z.1)

def border :=
  (faces p A f).image Prod.snd ∪ (faces p A f).image (fun z => z.2 + arrow p z.1)

theorem face_size : (faces p A f).card = area p A f := by
  have he : (faces p A f).card =
      Brook.tally (fun z : Dir × p.Blocks => Cross A f z.2 (z.2 + arrow p z.1)) := rfl
  rw [he,Brook.tally_eq,Fintype.sum_prod_type]
  rfl

theorem border_size : (border p A f).card ≤ 2 * area p A f := by
  rw [two_mul,← face_size]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

theorem in_border (i : p.Blocks) (d : Dir) (h : Cross A f i (i+arrow p d)) :
    i ∈ border p A f ∧ i+arrow p d ∈ border p A f := by
  have he : (d,i) ∈ faces p A f := mem_filter.mpr ⟨mem_univ _,h⟩
  exact ⟨mem_union_left _ (mem_image.mpr ⟨(d,i),he,rfl⟩),
    mem_union_right _ (mem_image.mpr ⟨(d,i),he,rfl⟩)⟩

theorem to_inside : ∀ i ∈ border p A f, A i := by
  intro i hi
  rcases mem_union.mp hi with hi|hi <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  · exact (mem_filter.mp hx).2.1
  exact (mem_filter.mp hx).2.2.1

end XY.Square.Reef
