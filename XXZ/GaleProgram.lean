module

public import XXZ.GaleFill

/-!
# One disjoint time window per outgoing bond in each band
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

variable {z Q H : ℕ}

abbrev Scheme (p : Layout L N) (Q : ℕ) := Directions p ↪ Fin Q

def slotOf (h : p.t.width=z*(Q*H)) (f : Scheme p Q) (j : p.Blocks)
    (k : Fin z × Directions p) (a : Fin H) :=
  beat h j k.1 (finProdFinEquiv (f k.2,a))

def wish (h : p.t.width=z*(Q*H)) (f : Scheme p Q) (j : p.Blocks)
    (k : Fin z × Directions p) : Wish L N :=
  (univ.image (slotOf h f j k),label p j k.2)

def program (h : p.t.width=z*(Q*H)) (f : Scheme p Q) (j : p.Blocks) : ListOf L N :=
  univ.image (wish h f j)

variable {h : p.t.width=z*(Q*H)} {f : Scheme p Q} {j : p.Blocks}
  {k r' : Fin z × Directions p} {d : Wish L N}

omit [NeZero N] in
theorem slotOf_inj {x y : Fin H} (he : slotOf h f j k x = slotOf h f j r' y) :
    k = r' ∧ x = y := by
  obtain ⟨ha,hb⟩ := beat_eq he
  obtain ⟨hc,hd⟩ := Prod.mk.inj (finProdFinEquiv.injective hb)
  exact ⟨Prod.ext ha (f.injective hc),hd⟩

omit [NeZero N] in
theorem within (h : p.t.width=z*(Q*H)) (f : Scheme p Q) (j : p.Blocks)
    (k : Fin z × Directions p) : (wish h f j k).1 ⊆ run h j k.1 := by
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  exact beat_mem ..

omit [NeZero N] in
theorem length (hd : d ∈ program h f j) : d.1.card=H := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hd
  rw [wish,card_image_of_injective _ (show Function.Injective (slotOf h f j k) from
    fun _ _ he => (slotOf_inj he).2),card_univ,Fintype.card_fin]

end XY.Square.Gale
