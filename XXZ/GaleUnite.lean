module

public import XXZ.GaleAdvance

/-!
# Connection of a whole cell by filling the bands without turns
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

variable {z d : ℕ} [NeZero z] [NeZero d] {h : p.t.width=z*d} {j : p.Blocks}
  {D : Mask L N}

theorem unite (hp : Sleet.Fits p n B) (hb : 2 ≤ B) (hc : clear h j (rub D u))
    (hd : weak D) (hf : Filled h j u) : together p u j := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (ground p j).card by rw [ground_card hp]; positivity)
  let r := node u (timeAt h j 0 0) x
  have hh (w : Fin z) : ∀ y ∈ ground p j, node u (timeAt h j w 0) y = r :=
    iterate (P:=fun w => ∀ y ∈ ground p j, node u (timeAt h j w 0) y = r)
      (fun y hy => hf _ (hc.edges hd).1 _ hy _ hx)
      (fun _ _ hk => advance hp hb hc hd hf hk) w
  have ht (w : Fin z) (y : Site L) (hy : y ∈ ground p j) :
      node u (timeAt h j w 0) y = node u (timeAt h j w d) y := by
    by_cases hw : w.val+1 < z
    · rw [time_next h j (k:=⟨w.val+1,hw⟩) (w:=w) rfl,hh _ _ hy,hh _ _ hy]
    have hl := last_end z
    have hw' : w = last z := Fin.ext (by omega)
    subst w
    exact time_all (fun i hi => steady hy ((hc.edges hd).2 i hi)) le_rfl
  have equal (x : Mark L N) (hx : loc p x = j) : atMark u x = r := by
    rcases x with ⟨i,y⟩
    obtain ⟨hi,hy⟩ := loc_eq.mp hx
    obtain ⟨k,hk⟩ := tick_iff.mp hi
    change tickAt p j k = i at hk
    subst i
    obtain ⟨⟨w,f⟩,rfl⟩ := (slot h).surjective k
    exact ((hc.one hd w).wire hy (ht w y hy) f).symm.trans (hh w y hy)
  exact fun i k hi hk => (equal i hi).trans (equal k hk).symm

end XY.Square.Gale
