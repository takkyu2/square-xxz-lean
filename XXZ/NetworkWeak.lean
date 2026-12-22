module

public import XXZ.NetworkGain

/-!
# A small two-pin gain bounds the voltage drop of every potential
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

structure Test (p : Parameters) (r c : ℝ) : Prop where
  pos : 0 < r
  small : r < 1/2
  gap : 0 < c
  upper : c ≤ 1/16
  remainder : 8 * error p * r ≤ c

def dip (a : ℝ) : Bool → ℝ := fun b => if b then a else -a

def signal (d : Regime U p) (J : Marks d Bool) (r a : ℝ) :=
  gain d J (fun _ => a) (r • dip a)

theorem dip_cone (ha : 0 < a) : Cone (fun _ => a) (dip a) := by
  intro i
  cases i <;> simp [dip,abs_of_pos ha]

theorem form_scale (d : Regime U p) (J : Marks d κ) (hX : Interior X)
    (Y : κ → ℝ) (x : ℝ) : form d J hX (x • Y) = x^2 * form d J hX Y := by
  simp only [form,map_smul,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Test.weak_form (ht : Test p r c) (h : Prepared d) (hm : 0 < magnetization p)
    (J : Marks d Bool) (ha : 0 < a) (hl : signal d J r a ≤ a*c*r^2) :
    form d J (uniform ha) (dip a) ≤ a := by
  have hh := gain_lower h hm J (uniform ha) (dip_cone ha)
    (show 0 < r/2 by linarith [ht.pos]) (by linarith [ht.small])
  rw [show 2*(r/2) = r by ring,Fintype.sum_bool] at hh
  rw [show dip a true = a by simp [dip],show dip a false = -a by simp [dip],
    abs_neg,abs_of_pos ha] at hh
  unfold signal at hl
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by have := ht.pos; positivity)
  have he : error p*r ≤ 1/16 := by linarith [ht.remainder,ht.upper]
  linarith only [hh,hl,mul_le_mul_of_nonneg_right he (show 0 ≤ a*r^2 by positivity),
    mul_le_mul_of_nonneg_right ht.upper (show 0 ≤ a*r^2 by positivity),
    show 0 ≤ a*r^2 by positivity]

theorem Test.weak_drop (ht : Test p r c) (h : Prepared d) (hm : 0 < magnetization p)
    (J : Marks d Bool) (ha : 0 < a) (hl : signal d J r a ≤ a*c*r^2)
    {V : Bool → ℝ} (hv : Bounded d J V C) :
    a * (V true - V false)^2 ≤ 4 * C := by
  let x := (V true - V false)/2
  have hh := hv.shift h hm ((V true + V false)/2) (uniform ha) (x • dip a)
  rw [form_scale,reward,Fintype.sum_bool] at hh
  have hu := mul_le_mul_of_nonneg_left (ht.weak_form h hm J ha hl) (sq_nonneg x)
  simp only [Pi.smul_apply,smul_eq_mul] at hh
  rw [show dip a true = a by simp [dip],show dip a false = -a by simp [dip]] at hh
  unfold x at hh hu
  linarith only [hh,hu]

end XY.Square.Network
