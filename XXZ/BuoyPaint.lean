module

public import XXZ.MoorFinish

/-!
# A fixed partition into classes with disjoint neighborhoods
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Buoy

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

abbrev Hue := Fin 730

def proper (p : Layout L N) (S : Finset p.Blocks) (f : p.Blocks → Hue) :=
  ∀ i ∈ S, ∀ j ∈ S, meet p i j → f i = f j → i=j

theorem local_size (p : Layout L N) (j : p.Blocks) :
    (Dike.around p (Dike.around p {j})).card ≤ 729 := by
  have h := Dike.around_size p {j}
  rw [card_singleton] at h
  have := Dike.around_size p (Dike.around p {j})
  omega

theorem paint (p : Layout L N) (S : Finset p.Blocks) : ∃ f, proper p S f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [proper]⟩
  | @insert j S hj ih =>
    obtain ⟨f,hf⟩ := ih
    let T := Dike.around p (Dike.around p {j})
    have hh : (T.image f).card < (univ : Finset Hue).card :=
      lt_of_le_of_lt (card_image_le.trans (local_size p j)) (by simp [Hue])
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hh
    let g := Function.update f j c
    have hn (i) (hi : i ∈ S) : g i = f i :=
      Function.update_of_ne (show i ≠ j from fun he => hj (he ▸ hi)) _ _
    have ha (i) (hi : i ∈ S) (hm : meet p j i) : g j ≠ g i := by
      obtain ⟨x,hx,hy⟩ := hm
      rw [hn i hi,show g j = c from Function.update_self ..]
      exact fun he => hc (mem_image.mpr ⟨i,(Dike.around_mem ..).mpr
        ⟨x,Raft.within hx,hy⟩,he.symm⟩)
    refine ⟨g,?_⟩
    intro i hi' k hk' hm he
    rcases mem_insert.mp hi' with rfl|hi <;> rcases mem_insert.mp hk' with rfl|hk
    · rfl
    · exact (ha _ hk hm he).elim
    · exact (ha _ hi hm.symm he.symm).elim
    exact hf i hi k hk hm (by rwa [hn i hi,hn k hk] at he)

end XY.Square.Buoy
