module

public import XXZ.FlakeGain

/-!
# Number and physical duration of boxes for a fine time discretization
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

variable {n : ℕ}

structure Tempo (β : ℝ) (N n : ℕ) : Prop where
  low : (N:ℝ) ≤ β*n
  high : β*n ≤ 2*N

theorem Tempo.duration (h : Tempo β N n) (R : ℕ) :
    dt N*β*(n*R:ℕ) ≤ 2*(R:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [Nat.cast_mul,dt,mul_assoc,inv_mul_le_iff₀ hn]
  linear_combination (R:ℝ)*h.high

theorem Tempo.count (h : Tempo β N n) {o : I → Mark L N}
    (hp : Tiling (n*R) R o) [NeZero n] :
    (Fintype.card I:ℝ)*(R:ℝ)^3 ≤ β*volume L := by
  have he : (Fintype.card I:ℝ) * (n * R * (R*R)) = N*volume L := by
    have hv := congrArg (fun i : ℕ => (i:ℝ)) (Fintype.card_congr (hp.perm 0))
    simp only [Facet.Grid,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,volume,Mark] at hv ⊢
    exact hv
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hv := volume_pos L
  apply le_of_mul_le_mul_right _ hn
  linear_combination he + volume L*h.low

end XY.Square.Sleet
