module

public import XXZ.DawnStars

/-!
# Local comparison failures and their translations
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

variable {W : Story L N → ℝ} {m e : ℝ}

theorem fault_rare {n B : ℕ} [NeZero n] [NeZero B] (hp : Fits p n B)
    (hw : ∀ x, 0 ≤ W x) (hz : 0 ≤ Z) (hs : 0 ≤ s)
    (ht : Rare W Z s (trouble n B m e p)) :
    Rare W Z (s/27-Real.log 2) (fault m e (p:=p) (Ice.chosen n B e p)) := by
  let E : Box → p.Blocks → Story L N → Prop :=
    fun b i => trouble n B m e p (i+delta p b)
  have he (b : Box) : Rare W Z s (E b) :=
    Region.rename hw ht (Equiv.addRight (delta p b)).injective
  have hb : (Fintype.card Box:ℝ) = 27 := by norm_num [Box,Dir]
  rw [← hb]
  apply cover hw hz hs he
  intro i u hu
  by_contra! hn
  apply hu
  apply neighbors hp
  intro j hj
  obtain ⟨b,rfl⟩ := move_box hj
  exact hn b

theorem Split.inj (h : Split p q) (b : Bit) : Function.Injective fun i => h.down i b :=
  Function.LeftInverse.injective (fun i => h.up_down i b : Function.LeftInverse h.up _)

variable {A : Tags p} {D : Tags q} {F : Tags r}

def flicker (h : Split p q) (d : Split q r) (m e : ℝ) (A : Tags p) (D : Tags q)
    (F : Tags r) (j : r.Blocks) (u : Story L N) :=
  ∃ b : Place, fault m e A (offset h d j b) u ∨
    fault m e D (d.down (j + delta r b.1) b.2.1) u ∨
    fault m e F (j + delta r b.1) u ∨ fault m e F j u

end XY.Square.Dawn
