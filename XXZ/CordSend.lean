module

public import XXZ.CordMatch

/-!
# Transporting the marked loops and their time-zero positions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cord

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)} {T' : Finset (Brook.Loop v)}
  {a b x y : Mark L N} {e : Edge L} {f g : Film L N}
  {R : Mark L N → Mark L N → Prop}

theorem Trace.send (h : Trace M u v R) (T : Finset (Brook.Loop u)) :
    ∃ T', Possible M u T v T' ∧ ∀ x y, R x y →
      (loopAt v y ∈ T' ↔ loopAt u x ∈ T) := by
  have he (l : Brook.Loop u) : ∃ x, loopAt u x = l := Quotient.exists_rep l
  choose src hs using he
  choose target ht hc using h.find
  let f := fun l => loopAt v (target (src l))
  have hv (x y) (l) (hx : R x y) (hl : loopAt u x=l) : loopAt v y=f l :=
    (h.same_loop hx (ht (src l))).mp (hl.trans (hs l).symm)
  refine ⟨T.image f,⟨card_image_le,?_⟩,?_⟩
  · intro l hl
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
    exact ⟨a,ha,fun x hx => ⟨_,hv _ _ _ (ht x) hx,hc _⟩,
      fun x hx => hv _ _ _ (h.zero x) hx⟩
  intro x y hx
  constructor
  · intro hi
    obtain ⟨l,hl,he⟩ := mem_image.mp hi
    have he' := (h.same_loop hx (ht (src l))).mpr he.symm
    rwa [he',hs l]
  exact fun hl => mem_image.mpr ⟨_,hl,(hv x y _ hx rfl).symm⟩

end XY.Square.Cord
