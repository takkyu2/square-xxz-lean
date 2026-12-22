module

public import XXZ.GaleLand

/-!
# Recognition of the temporal and spatial parts of a cell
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

variable {j : p.Blocks} {x : Site L}

omit [NeZero N] in
theorem zone_eq : zone p i x = j ↔ index p.t i = j.1 ∧ x ∈ ground p j := by
  simp only [zone,Prod.ext_iff,landed]

omit [NeZero N] in
theorem loc_eq {z : Mark L N} : loc p z = j ↔ index p.t z.1 = j.1 ∧ z.2 ∈ ground p j :=
  zone_eq

omit [NeZero N] in
theorem tick_iff : index p.t i = j.1 ↔ ∃ k, tickAt p j k = i := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (slot p.t.size).surjective i
  simp [tickAt,index_eq,eq_comm]

omit [NeZero N] in
theorem land_inj (p : Layout L N) (j : p.Blocks) : Function.Injective (land p j) := by
  intro x y h
  exact Prod.ext (Prod.mk.inj ((slot p.x.size).injective (congrArg Prod.fst h))).2
    (Prod.mk.inj ((slot p.y.size).injective (congrArg Prod.snd h))).2

omit [NeZero N] in
theorem ground_card (hp : Sleet.Fits p n B) (j : p.Blocks) :
    (ground p j).card = B^2 := by
  rw [ground,card_image_of_injective _ (land_inj ..),card_univ]
  simp [Plot,hp.x,hp.y,pow_two]

omit [NeZero N] in
theorem tick_inj (p : Layout L N) (j : p.Blocks) : Function.Injective (tickAt p j) := by
  intro x y h
  simpa [tickAt] using h

end XY.Square.Gale
