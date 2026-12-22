module

public import XXZ.SleetAxis

/-!
# A simultaneous spatial moment estimate for every bounded integer displacement
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

def price (β : ℝ) (L : ℕ) (C c : ℝ) := volume L + β * volume L * (C*c^2)

def Once (t K β : ℝ) (ho : 2 ∣ L+3) (N R : ℕ) [NeZero N] (y C : ℝ) :=
  ∀ k : ℕ, k ≤ R → ∀ b d,
    Cost (Frost.law t K β N) (Crown.moment t K 0 β L) (price β L C (y*R))
      (fun v => β * volume L * (y*k) * signed d (diff ho (east L N b) v))

theorem once (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (hy : 0 < y)
    (hr : 0 < R) (hc : 4/K ≤ C) (ho : 2 ∣ L+3) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Once t K β ho n R y C := by
  let I := Fin (R+1) × Bool × (Site L → Bool)
  let V (u : I) := force ho (axis (y*u.1.val) u.2.1 u.2.2)
  let p := 2/K * (volume L * (y*R)^2)
  have hp := volume_pos L
  have hK : 0 < K := by linarith
  have ha : 0 < p := by unfold p; positivity
  have hv (i : I) : Cap t K (V i) 0 p := by
    intro v hv
    refine (spatial ho ht.le hK (axis (y*i.1.val) i.2.1 i.2.2) v hv).trans (by
      apply add_le_add_right
      rw [axis_norm]
      unfold p
      gcongr
      exact Nat.lt_succ_iff.mp i.1.isLt)
  filter_upwards [Frost.joint ht hk hb ha V (fun _ => p) hv] with n hn
  intro _ k hkr b d
  have hu := hn (fun i => (⟨k,Nat.lt_succ_of_le hkr⟩,b,fun x => d (i,x)))
  have he : dt n * β * (n*p) = β*p := by rw [← mul_assoc,mul_comm _ (n:ℝ),time_total]
  simp only [V,axis_pair,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he] at hu
  have hz : 0 ≤ Crown.moment t K 0 β L := by
    rw [← zero_sum ht hk hb L n]
    exact sum_nonneg fun v _ => cycle_nn ht hk (dtpos hb n).le v
  refine hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hz)
  unfold price p
  linear_combination (β*volume L * (y*R)^2) * hc

end XY.Square.Sleet
