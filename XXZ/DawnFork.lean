module

public import XXZ.DawnSub

/-!
# Comparison of losses in one fork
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

variable {b : Layout L N} {B : Chart b p J} {l : ℕ} {h : Split p q} {d : Split q r}
  {A : Tags p} {D : Tags q} {F : Tags r} {m e : ℝ}

omit [Fintype J] in
theorem fork_loss (R : b.Blocks → Story L N → Prop) (hs : Samples B l)
    (hm : 9*e < m) {j : r.Blocks} {k : Bool → Place × J} (hk : (B.grow h d).ok j k)
    (u : Story L N) :
    losses b R u (F u j) ((B.grow h d).cells j k) ≤
    (∑ z, losses b R u (A u (face h d j k z)) (B.cells (face h d j k z) (k z).2)) +
      2*l*(if flicker h d m e A D F j u then 1 else 0) := by
  by_cases hz : flicker h d m e A D F j u
  · refine (losses_le ..).trans ?_
    rw [(hs.grow h d).card hk,Nat.cast_mul,Nat.cast_ofNat,ite_eq_left hz,mul_one]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => losses_nn ..)
  have he (z : Bool) := same_tag hm ((hk.1 z).1) hz
  have hu := hs.apart ((hk.1 false).2) ((hk.1 true).2) hk.2
  simp only [losses,Chart.grow,sum_union hu,he,ite_eq_right hz,mul_zero,add_zero,
    Fintype.sum_bool]
  exact le_of_eq (add_comm ..)

end XY.Square.Dawn
