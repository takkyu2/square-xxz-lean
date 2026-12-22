module

public import XXZ.MoorAlarm

/-!
# A polynomial subdivision leaves a bounded exponential cost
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

theorem small (hb : 64 ≤ (B:ℝ)) (hk : K ≤ 2) (hd : 0 < δ)
    (ht : (B:ℝ)^16*H*δ=1) (hc : 0 ≤ C) (hr : C ≤ (2*H:ℝ)*(216*(B:ℝ)^2)*(δ*K)) :
    2*(Real.exp (12*Real.log B)-1)*C ≤ 1 := by
  have hp : 0 < (B:ℝ) := by linarith
  have hh : Real.exp (12*Real.log B) = (B:ℝ)^12 := by
    simpa [Real.exp_log hp] using Real.exp_nat_mul (Real.log B) 12
  rw [hh]
  have hu : C ≤ (2*H:ℝ)*(216*(B:ℝ)^2)*(δ*2) := hr.trans (by gcongr)
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 2*((B:ℝ)^12-1) ≤ 2*(B:ℝ)^12 by linarith) hc) ?_
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  have hv : 1728 ≤ (B:ℝ)^2 := by nlinarith
  linarith only [ht,mul_le_mul_of_nonneg_right hv (show 0 ≤ (B:ℝ)^14*H*δ by positivity)]

theorem price (hp : Sleet.Fits p n B) (hb : 64 ≤ B)
    (ht : 0 < t) (hk : 2*t < K) (hK : K ≤ 2) (hd : 0 < δ)
    (hc : (B:ℝ)^16*H*δ=1) (j : p.Blocks) (T : Times N) (hh : T.card ≤ 2*H) :
    2*(Real.exp (12*Real.log B)-1)*intensity t K δ (watch p j T) ≤ 1 := by
  have h := Gale.intensity_bound (D:=watch p j T) (T:=T) (J:=216*B^2) ht hk hd
    (fun i hi => by simp [watch,hi]) (fun i hi => by simpa [watch,hi] using near_card hp j i)
  have hK' : 0 < K := by linarith
  apply small (by exact_mod_cast hb) hK hd hc
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (mul_pos hd (rate_pos ht hk _)).le
  have hx : (T.card:ℝ) ≤ 2*H := by exact_mod_cast hh
  push_cast at h
  exact h.trans (by gcongr)

end XY.Square.Moor
