module

public import XXZ.GaleJoin

/-!
# Intensity of the observations incident on a spatial cell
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

omit [NeZero N] in
theorem rate_upper (ht : 0 < t) (hk : 2*t < K) (m : Record L) :
    rate t K m ≤ K := by unfold Crown.rate; split <;> linarith

omit [NeZero N] in
theorem intensity_bound {D : MeshSet L N} {T : Times N} {J : ℕ}
    (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hh : ∀ i ∉ T, D i = ∅)
    (hc : ∀ i ∈ T, (D i).card ≤ J) :
    intensity t K δ D ≤ (T.card:ℝ)*J*(δ*K) := by
  have hK := lt_trans (by positivity : 0 < 2*t) hk
  rw [intensity,← sum_subset (subset_univ T) (fun i _ hi => by rw [hh i hi,sum_empty])]
  refine le_trans (b:=∑ _ ∈ T, J*(δ*K)) (sum_le_sum fun i hi => ?_) (by simp [mul_assoc])
  refine (sum_le_sum (g:=fun _ => δ*K) fun m _ =>
    mul_le_mul_of_nonneg_left (rate_upper ht hk m) hd.le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc i hi)) (by positivity)

omit [NeZero N] in
theorem price (hp : Sleet.Fits p n B) (j : p.Blocks) (T : Times N)
    (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) :
    intensity t K δ (watch p j T) ≤ (T.card:ℝ)*(8*B^2)*(δ*K) := by
  have hh := intensity_bound (D:=watch p j T) (T:=T) (J:=8*B^2) ht hk hd
    (fun i hi => by simp [watch,hi]) (fun i hi => by simpa [watch,hi] using incident_card hp j)
  push_cast at hh
  exact hh

end XY.Square.Gale
