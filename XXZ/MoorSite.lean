module

public import XXZ.MoorAt

/-!
# Finding a member of the chosen component away from three specified sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable {e : Edge L} {x : Site L} {r : Component u}

theorem outside (hp : Sleet.Fits p n B) (j : p.Blocks) (k : Fin p.t.width)
    (he : 3 < Kite.slice p u r j k * B^2) (e : Edge L) (x : Site L) :
    ∃ y ∈ ground p j, ¬Walls.incident e y ∧ y ≠ x ∧ node u (tickAt p j k) y = r := by
  let V := univ.filter (fun a => (p.assignment u j ∘ Kite.sheet p k) a = r)
  have hh : (V.card:ℝ) = Kite.slice p u r j k * B^2 := by
    have hv : (Fintype.card (Plot p):ℝ) = (B:ℝ)^2 := by simp [Plot,hp.x,hp.y,pow_two]
    rw [Kite.slice,Facet.fraction,Facet.share,← sum_boole,← hv,
      div_mul_cancel₀ _ (by positivity)]
    refine sum_congr rfl fun a _ => ?_
    by_cases hm : (p.assignment u j ∘ Kite.sheet p k) a = r <;> simp only [hm,ite_true,ite_false]
  have hs : ({e.1,tip e,x} : Finset (Site L)).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  have ht : 3 < (V.image (land p j)).card := by
    rw [card_image_of_injective _ (land_inj ..)]
    exact_mod_cast he.trans_eq hh.symm
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_lt ht)
  have h : ¬Walls.incident e y ∧ y ≠ x := by
    simp only [mem_insert,mem_singleton] at hn
    unfold Walls.incident; tauto
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact ⟨_,mem_image.mpr ⟨a,mem_univ _,rfl⟩,h.1,h.2,(mem_filter.mp ha).2⟩

end XY.Square.Moor
