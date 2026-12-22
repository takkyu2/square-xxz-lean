module

public import XXZ.DawnGrow

/-!
# Counting all possible lists of inspection cells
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

variable {b : Layout L N} {W : Story L N → ℝ} {R : b.Blocks → Story L N → Prop}
  {A : Tags p} {D : Tags q} {F : Tags r} {l : ℕ} {m e : ℝ}

def Collection (R : b.Blocks → Story L N → Prop) (W : Story L N → ℝ) (Z a : ℝ)
    (l : ℕ) (A : Tags p) :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (B : Chart b p J),
    Real.log (Fintype.card J) ≤ 4096*((l:ℝ)-1) ∧ Samples B l ∧ Test R W Z a B l A

theorem entropy [Nonempty J] (hk : Real.log (Fintype.card J) ≤ 4096*((l:ℝ)-1)) :
    Real.log (Fintype.card (Bool → Place × J)) ≤ 4096*(((2*l:ℕ):ℝ)-1) := by
  have hh : (Fintype.card Place:ℝ) = 1728 := by norm_num [Place,Bit,Facet.Grid,Box,Dir]
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Nat.cast_pow,Nat.cast_mul,
    Real.log_pow,hh,Real.log_mul (by norm_num) (by positivity)]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1728)]

theorem Collection.grow {h : Split p q} {d : Split q r}
    (hw : ∀ x, 0 ≤ W x) (hz : 0 ≤ Z) (ha : 1 ≤ a)
    (hl : 1 ≤ l) (hm : 9*e < m) (hc : Collection R W Z a l A)
    (hf : Rare W Z (a*(2*l)^2) (flicker h d m e A D F)) :
    Collection R W Z a (2*l) F := by
  obtain ⟨J,hJ,hn,B,hb,hs,ht⟩ := hc
  exact ⟨Bool → Place × J,inferInstance,inferInstance,B.grow h d,entropy hb,hs.grow h d,
    Test.grow hw hz ha hl hm hs ht hf⟩

end XY.Square.Dawn
