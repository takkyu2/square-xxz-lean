module

public import XXZ.RidgeCharge

/-!
# The largest winding charge of a fixed uncolored history
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ridge

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Sun

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {r : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def extreme (ho : 2 ∣ L+3) (u : Story L N) :=
  univ.sup' univ_nonempty fun f : Component u → Bool => |particle (dye ho (color u f 0))|

theorem realizes (ho : 2 ∣ L+3) (u : Story L N) :
    ∃ f : Component u → Bool, extreme ho u = |particle (dye ho (color u f 0))| := by
  obtain ⟨f,_,hf⟩ := exists_mem_eq_sup' univ_nonempty
    (fun f : Component u → Bool => |particle (dye ho (color u f 0))|)
  exact ⟨f,hf⟩

theorem extreme_nn (ho : 2 ∣ L+3) (u : Story L N) : 0 ≤ extreme ho u := by
  obtain ⟨f,hf⟩ := realizes ho u
  rw [hf]; exact abs_nonneg _

theorem twisted {h : ℝ} (ho : 2 ∣ L+3) (hb : 0 < β) (hh : |h| ≤ a) (u : Story L N) :
    Crown.twist ho (β*h/2) u ≤ Real.exp (β*a*extreme ho u) := by
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^pieces u by positivity)
  rw [← ink_twist,ink_sum ho]
  have hc (f : Component u → Bool) :
      gift h β (paint ho (color u f)) ≤ Real.exp (β*a*extreme ho u) := by
    apply Real.exp_le_exp.mpr
    change β*h*particle (dye ho (color u f 0)) ≤ _
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hb]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hh hb.le)
      (le_sup' (fun g : Component u → Bool => |particle (dye ho (color u g 0))|) (mem_univ f)) (abs_nonneg _) (mul_nonneg hb.le ((abs_nonneg _).trans hh))
  simpa [sum_const,card_univ,nsmul_eq_mul,pieces,Nat.card_eq_fintype_card] using
    sum_le_sum (s:=univ) fun f _ => hc f

end XY.Square.Ridge
