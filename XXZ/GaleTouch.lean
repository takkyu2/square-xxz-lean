module

public import XXZ.GaleZone

/-!
# The record alphabet incident on a given spatial square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def incident (p : Layout L N) (j : p.Blocks) :=
  univ.filter (fun m : Record L => m.1.1 ∈ ground p j ∨ tip m.1 ∈ ground p j)

omit [NeZero N] in
theorem incident_mem {j : p.Blocks} {m : Record L} :
    m ∈ incident p j ↔ m.1.1 ∈ ground p j ∨ tip m.1 ∈ ground p j := by
  simp [incident]

omit [NeZero N] in
theorem incident_card (hp : Sleet.Fits p n B) (j : p.Blocks) :
    (incident p j).card ≤ 8*B^2 := by
  let f : Site L × Bool × Bool × Bool → Record L :=
    fun z => ((if z.2.1 then z.1 else z.1 - project L (step z.2.2.1),z.2.2.1),z.2.2.2)
  have hh : incident p j ⊆ ((ground p j) ×ˢ univ).image f := by
    rintro ⟨⟨x,b⟩,a⟩ hm
    rcases incident_mem.mp hm with hx|hx
    · exact mem_image.mpr ⟨(x,true,b,a),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩
    exact mem_image.mpr ⟨(tip (x,b),false,b,a),mem_product.mpr ⟨hx,mem_univ _⟩,
      by simp [f,tip]⟩
  refine ((card_le_card hh).trans card_image_le).trans ?_
  rw [card_product,ground_card hp]
  simp [mul_comm]

end XY.Square.Gale
