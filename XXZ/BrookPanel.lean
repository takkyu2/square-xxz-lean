module

public import XXZ.BrookCharge

/-!
# Counting label changes through the outer face of each panel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (p : Layout L N)

omit [NeZero N] in
theorem locate (i : p.Blocks) (j : p.Inner) : loc p (p.pos i j) = i := zone_pos p i j

omit [NeZero N] in
theorem lift_card {P : Mark L N → Prop} {U : p.Blocks → Prop} {V : p.Inner → Prop}
    (h : ∀ i j, P (p.pos i j) → U i ∧ V j) :
    tally P ≤ tally U * tally V := by
  let E := Sleet.panel p.t.size p.x.size p.y.size
  have he : univ.filter P ⊆ ((univ.filter U) ×ˢ (univ.filter V)).image E := by
    intro z hz
    obtain ⟨⟨i,j⟩,rfl⟩ := E.surjective z
    obtain ⟨hu,hv⟩ := h i j (mem_filter.mp hz).2
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,
      mem_filter.mpr ⟨mem_univ _,hv⟩⟩,rfl⟩
  exact (card_le_card he).trans (card_image_le.trans_eq (card_product _ _))

omit [NeZero N] in
theorem active_count (A : p.Blocks → Prop) :
    tally (A ∘ loc p) ≤ tally A * Fintype.card p.Inner := by
  refine le_trans (lift_card p (U:=A) (V:=fun _ => True) ?_) ?_
  · intro i j h
    exact ⟨by simpa only [Function.comp_apply,locate] using h,trivial⟩
  simp [tally]

def jump (f : p.Blocks → α) (d : Ice.Dir) (i : p.Blocks) :=
  f i ≠ f (i + Ice.arrow p d)

end XY.Square.Brook
