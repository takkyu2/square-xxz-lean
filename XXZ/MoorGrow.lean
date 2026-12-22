module

public import XXZ.MoorLead

/-!
# Choosing the fixed microscopic size before the anisotropy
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

theorem grow {e : ℝ} (he : 0 < e) :
    ∀ᶠ l : ℕ in atTop, Size (2^l) e ∧ Wake.big l e := by
  have hv := lead (e:=e^2/10^10) (by positivity) (fee exponent) 17
  have hu := lead (e:=1/16) (by norm_num) (4*(fee exponent+Real.log 2)) 2
  have hw := lead (e:=e^2) (by positivity) (10^12 + 10^14*(Wake.rank 0)^2) 0
  have hd := top.eventually (eventually_ge_atTop (729*(2*fee exponent+4)+1))
  filter_upwards [eventually_ge_atTop 6,hv,hu,hw,hd,lead he 4 0] with l hl hv hu hw hd h₀
  have hx : 64 ≤ 2^l := Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) hl
  have hp : 1 ≤ ((2^l:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2^l)
  have ht := Real.log_nonneg hp
  have hf := fee_nn exp_pos.le
  have hr := mul_le_mul_of_nonneg_left (le_self_pow₀ hp (by decide : (2:ℕ)≠0)) he.le
  refine ⟨⟨hx,by linarith,by linarith,?_,?_,?_,?_⟩,?_⟩
  · rw [Real.log_pow];push_cast at *;linarith
  · unfold Kite.rate;linarith
  · unfold Kite.rate;linarith
  · linarith [sq_nonneg (Wake.rank 0)]
  change 10^14*Wake.rank 0 ^ 2 ≤ e^2*((2^l:ℕ):ℝ)
  linarith

end XY.Square.Moor
