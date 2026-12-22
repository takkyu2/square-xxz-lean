module

public import XXZ.MoorOdds

/-!
# Scale and mesh requirements at the initial width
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

def exponent := Wake.rank 0

theorem exp_pos : 0 < exponent := Wake.rpos _

structure Size (B : ℕ) (e : ℝ) : Prop where
  wide : 64 ≤ B
  reserve : 3 < e*B^2
  ticks : 729*(2*fee exponent+4)+1 ≤ 7*Real.log B
  cost : 4*(fee exponent+Real.log 2)+Real.log ((B:ℝ)^2) ≤ B/16
  rate : fee exponent ≤ Kite.rate B e
  samples : 17*Real.log B ≤ Kite.rate B e
  large : 10^12 ≤ e^2*B

structure Kit (M : Board L N) (B H : ℕ) (c : ℝ) : Prop where
  size : Size B M.e
  amount : 100*M.e < M.m
  axis : M.d ≤ 1
  fine : Fine (1/2) (1+M.d) M.mesh L
  scale : Kite.Scale L N M.n B M.β M.d M.e
  wide : Tide.Wide L N M.n B
  timing : M.n = B^16*H
  even : Even (M.n*B)
  idle : M.mesh*(Sun.budget (1/2) (1+M.d) M.β L+fee exponent*(M.β*volume L)) ≤ c

theorem Kit.cost (h : Kit M B H c) : (B:ℝ)^16*H*M.mesh = 1 := by
  have he : M.mesh*M.n = 1 := h.scale.exactTime
  rw [h.timing,Nat.cast_mul,Nat.cast_pow,mul_comm] at he
  exact he

theorem Kit.frame (h : Kit M B H c) (hp : Sleet.Fits p M.n B) :
    p.t.width = B^16*B*H := by rw [hp.time,h.timing];ring

end XY.Square.Moor
