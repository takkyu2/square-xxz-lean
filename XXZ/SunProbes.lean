module

public import XXZ.GaleMake

/-!
# A list of candidate marks independent of the sampling resolution
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def allTimes (p : Layout L N) (j : p.Blocks) : Times N := univ.image (tickAt p j)

def window (p : Layout L N) (j : p.Blocks) := watch p j (allTimes p j)

def count (p : Layout L N) (j : p.Blocks) (u : Story L N) :=
  (marks (window p j) u).card

def stopsAt (p : Layout L N) (j : p.Blocks) (u : Story L N) :=
  insert (tickAt p j 0) ((marks (window p j) u).image (·+1))

def probes (p : Layout L N) (j : p.Blocks) (u : Story L N) :=
  stopsAt p j u ×ˢ ground p j

omit [NeZero N] in
theorem all_inside (p : Layout L N) (j : p.Blocks) : inside p j (allTimes p j) := by
  intro i hi
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  exact index_eq ..

omit [NeZero N] in
theorem all_size (hp : Sleet.Fits p n B) (j : p.Blocks) :
    (allTimes p j).card = n*B := by
  rw [allTimes,card_image_of_injective _ (tick_inj p j),card_univ,Fintype.card_fin,hp.time]

theorem probes_size (hp : Sleet.Fits p n B) (j : p.Blocks) (u : Story L N) :
    (probes p j u).card ≤ (count p j u+1)*B^2 := by
  rw [probes,card_product,ground_card hp]
  exact Nat.mul_le_mul_right _ ((card_insert_le ..).trans (Nat.succ_le_succ card_image_le))

end XY.Square.Sun
