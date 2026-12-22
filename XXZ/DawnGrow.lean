module

public import XXZ.DawnFork

/-!
# An exponential bound uniform in the height of the inspection tree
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
  {W : Story L N → ℝ} {R : b.Blocks → Story L N → Prop}

omit [Fintype J] in
theorem Test.grow (hw : ∀ x, 0 ≤ W x) (hz : 0 ≤ Z) (ha : 1 ≤ a)
    (hl : 1 ≤ l) (hm : 9*e < m) (hs : Samples B l)
    (ht : Test R W Z a B l A)
    (hf : Rare W Z (a*(2*l)^2) (flicker h d m e A D F)) :
    Test R W Z a (B.grow h d) (2*l) F := by
  intro I _ v hv k hk
  have hp : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hh := ht (I × Bool) (sub h d v k) (sub_sep hv hk)
    (fun i => (k i.1 i.2).2) (fun i => ((hk i.1).1 i.2).2)
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at hh
  have he := count_cost hz (by positivity) (Region.rename hw hf hv.inj)
  have hq : (Fintype.card I:ℝ) ≤ (Fintype.card I:ℝ)*(2*l) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (double hw hp hh (he.raise hz hq)).le hw fun u =>
    mul_le_mul_of_nonneg_left ?_ ((show 0 ≤ a/2 by linarith).trans
      (slope_lower (by linarith) (by linarith)))
  rw [Fintype.sum_prod_type,num,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => fork_loss R hs hm (hk i) u

end XY.Square.Dawn
