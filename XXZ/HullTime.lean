module

public import XXZ.HullGrid

/-!
# Integer inverse temperatures giving exactly normalized time steps
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Hull

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail Mast
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {m e x y : ℝ} {g T : ℕ}

variable [NeZero n] [NeZero R]

omit [NeZero N] [NeZero R] in
theorem grid_size (hh : N = T*n) (hp : Sleet.Fits p n R) :
    T = p.t.count * R := by
  apply mul_right_cancel₀ (NeZero.ne n)
  refine hh.symm.trans (p.t.size.trans ?_)
  rw [hp.time]
  ring

theorem timing (hh : N = T*n) (hp : Sleet.Fits p n R) (hw : 4*R ≤ L+3)
    (ht : 4*R ≤ T) (hv : (volume L+1)*R ≤ (T:ℝ)) :
    Wide L N n R ∧ 4 ≤ p.t.count ∧ volume L+1 ≤ p.t.count ∧ dt N*(T:ℝ)*n = 1 := by
  have he := grid_size hh hp
  have hr : 0 < R := NeZero.pos _
  refine ⟨⟨?_,hw⟩,?_,?_,?_⟩
  · rw [hh,mul_comm n R,← mul_assoc]; exact Nat.mul_le_mul_right _ ht
  · rw [he] at ht
    exact Nat.le_of_mul_le_mul_right ht hr
  · rw [he,Nat.cast_mul] at hv
    exact le_of_mul_le_mul_right hv (by positivity)
  rw [dt,mul_assoc,← Nat.cast_mul,← hh,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

theorem big_time (R L : ℕ) [NeZero R] :
    ∃ᶠ β : ℝ in atTop, ∃ T : ℕ, β = (T:ℝ) ∧ 0 < T ∧ 2*R ∣ T ∧
      4*R ≤ T ∧ (volume L+1)*R ≤ (T:ℝ) := by
  refine frequently_atTop.mpr fun b => ?_
  obtain ⟨n,hn⟩ := exists_nat_ge (max b ((volume L+1)*R))
  have ht : (n:ℝ) ≤ ((2*R*(n+2):ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2*R*(n+2) by nlinarith [NeZero.pos R])
  have hR := NeZero.pos R
  have he := le_trans hn ht
  exact ⟨_,(le_max_left ..).trans he,2*R*(n+2),rfl,by positivity,dvd_mul_right ..,
    by nlinarith,(le_max_right ..).trans he⟩

end XY.Square.Hull
