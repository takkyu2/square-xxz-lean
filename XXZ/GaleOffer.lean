module

public import XXZ.GaleFee

/-!
# Empty positions in a window with a uniform lower bound on duration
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

variable {d : Wish L N} {z Q H : ℕ}

omit [NeZero N] in
theorem occupied (v : Story L N) (d : Wish L N) :
    d.1.card ≤ (spare v d).card + work v := by
  have hh : d.1 ⊆ spare v d ∪ (univ.filter fun i => v i ≠ none) := by
    intro i hi
    by_cases hv : v i=none <;> simp [spare,hv,hi]
  exact (card_le_card hh).trans (card_union_le ..)

omit [NeZero N] in
theorem ready (hk : 2*t < K) (hd : 0 < δ) (hu : 2*c ≤ H*δ) (hv : light δ c v)
    {h : p.t.width=z*(Q*H)} {j : p.Blocks} {f : Scheme p Q} (hh : d ∈ program h f j) :
    enough t K δ (c*((K/2-t)/4)) v d := by
  have he : (H:ℝ) ≤ (spare v d).card + (work v:ℝ) := by
    have hj := occupied v d
    rw [length hh] at hj
    exact_mod_cast hj
  unfold light at hv
  have hl : c ≤ (spare v d).card * δ := by linarith [mul_le_mul_of_nonneg_right he hd.le]
  unfold enough
  rw [Crown.rate,(wish_info hh).1,ite_eq_right (by decide : false ≠ true)]
  linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ K/2-t by linarith)]

end XY.Square.Gale
