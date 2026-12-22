module

public import XXZ.PortUnion

/-!
# Summing the field estimates over all layers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Port

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

structure Feasible (M : Board L N) (a b c C : ℝ) : Prop where
  large : 2^30 ≤ M.B
  defects : frequent M c
  loops : Supply M b C
  budget : Board.unit ≤ C
  pos : 0 ≤ b
  small : b ≤ 1
  low : 0 ≤ a
  high : a ≤ 1
  trade : a*(C+c) ≤ c/2
  slots : 8*Real.exp (-(c*M.B/2))*8^(M.j+M.k) ≤ 1

theorem layer_sum {b : ℝ} (h : Feasible M a b c C) (hw : volume L+1 ≤ W.card) :
    Ridge.Limit M.weight M.norm (fun u => W = M.main u)
      (fun u => field M (a*b) u - (2*C+2)*W.card) := by
  apply Ridge.shift.mpr
  have hh (u : Story L N) := mul_nonneg (M.hw u) (Real.exp_pos (field M (a*b) u)).le
  refine (layers _ hh W).trans ?_
  rw [add_mul,Real.exp_add,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Bay.sum_bound (Shore.join M.s M.a) W h.slots)
    (mul_nonneg M.hz (Real.exp_pos _).le))
  simp only [Finset.mul_sum]
  refine sum_le_sum fun H hH => sum_le_sum fun f hf => ?_
  exact by_layer h.large h.defects h.loops h.budget h.pos h.small h.low h.high h.trade hw ⟨hH,hf⟩

end XY.Square.Port
