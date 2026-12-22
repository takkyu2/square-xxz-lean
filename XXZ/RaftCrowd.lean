module

public import XXZ.RaftCount

/-!
# Moment bound for crowded parent cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Raft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {H G A b : ℝ} {o : ℕ} {D : Tower k p q}

theorem crowd (D : Tower k p q) (h : Rare M.weight M.norm H P)
    (hc : 16*(8:ℝ)^k ≤ H) (ho : c+1 ≤ H/2*o) :
    Rare M.weight M.norm c (many D P o) := by
  have hh : 0 ≤ H := (show (0:ℝ) ≤ 16*8^k by positivity).trans hc
  have hx := route_fee hc
  have hr := Dock.price (by positivity) hx (m:=H/2-1) (by linarith)
  intro S
  have hm := Dock.moment M.hw M.hz h (Bay.domain D S) (H/2)
  refine (hm.tail M.hw _ (s:=H/2*((S.card:ℝ)*o)) ?_).trans ?_
  · exact fun u hu => mul_le_mul_of_nonneg_left (by exact_mod_cast ample hu) (by positivity)
  apply mul_le_mul_of_nonneg_left _ M.hz
  rw [Bay.domain_size]
  push_cast
  apply Real.exp_le_exp.mpr
  have ht : Real.exp (H/2-H)*8^k+c ≤ H/2*o := by linarith
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) S.card)]

end XY.Square.Raft
