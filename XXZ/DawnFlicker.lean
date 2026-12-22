module

public import XXZ.DawnFault

/-!
# A joint estimate for disagreement over two levels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

variable {A : Tags p} {D : Tags q} {F : Tags r}
  {W : Story L N → ℝ} {m e : ℝ} {h : Split p q} {d : Split q r}

theorem same_tag (hm : 9*e < m) {i : p.Blocks} {j : r.Blocks} (hi : Inside h d i j)
    (hn : ¬flicker h d m e A D F j u) : A u i = F u j := by
  obtain ⟨b,rfl⟩ := hi.place
  simp only [flicker,not_exists,not_or,fault,not_not] at hn
  obtain ⟨ha,hd,hf,hj⟩ := hn b
  have hx := hi.center
  simp only [offset,h.up_down,d.up_down] at hx
  apply Eq.trans _ (hj.onward _ hx).symm
  refine (ha.up (D:=D) h hm ?_).trans ?_
  · simpa only [offset,h.up_down] using hd
  simp only [offset,h.up_down]
  simpa only [d.up_down] using Shines.up (D:=F) d hm hd (by rwa [d.up_down])

theorem flicker_rare (h : Split p q) (d : Split q r)
    (hw : ∀ x, 0 ≤ W x) (hz : 0 ≤ Z) (hs : 1 ≤ s)
    (ha : Rare W Z (32768*s) (fault m e A))
    (hb : Rare W Z (32768*s) (fault m e D))
    (hc : Rare W Z (32768*s) (fault m e F)) :
    Rare W Z s (flicker h d m e A D F) := by
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  let E := fun (b : Place) (j : r.Blocks) (u : Story L N) =>
    fault m e A (offset h d j b) u ∨ fault m e D (d.down (j+delta r b.1) b.2.1) u ∨
    fault m e F (j + delta r b.1) u ∨ fault m e F j u
  have he (b : Place) : Rare W Z (4096*s) (E b) := by
    have hi := (Equiv.addRight (delta r b.1)).injective
    have hj := (d.inj b.2.1).comp hi
    have hk := (h.inj b.2.2).comp hj
    have hp := (Region.rename hw ha hk).either (Region.rename hw hb hj) hw hz (by linarith)
    have hq := (Region.rename hw hc hi).either hc hw hz (by linarith)
    apply (hp.either hq hw hz (by linarith)).restrict hw hz (by linarith)
    intro i u hu
    exact or_assoc.mpr hu
  refine (cover (H:=flicker h d m e A D F) hw hz (by linarith) he
    (fun _ _ hu => hu)).restrict hw hz ?_ (fun _ _ hu => hu)
  have hh : (Fintype.card Place:ℝ) = 1728 := by norm_num [Place,Bit,Facet.Grid,Box,Dir]
  rw [hh]
  linarith

end XY.Square.Dawn
