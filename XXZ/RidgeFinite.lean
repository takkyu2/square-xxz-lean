module

public import XXZ.RidgeExtreme

/-!
# A finite mesh estimate that charges the field against large pieces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ridge

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Sun

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {r : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {h : ℝ} [NeZero B] [NeZero n]

def Works (t K β a : ℝ) (p : Layout L N) :=
  let W := Crown.weight t K (Disk.dt N*β) (L:=L) (n:=N)
  let Z := Crown.moment t K 0 β L
  ∃ (s : ℝ) (D : Story L N → Finset p.Blocks),
    Rare W Z (dues Region.Move s) (fun i u => i ∈ D u) ∧
    Control W Z s (Region.move p) p.t.count D (fun u => β*a*extreme p.parity u)

theorem finite (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (hp : Sleet.Fits p n B) (hr : Tempo β N n) (hh : |h| ≤ a) (hs : Works t K β a p) :
    Crown.tiled t K h β L N ≤ Crown.moment t K 0 β L * Real.exp (correction β L B) := by
  unfold Works at hs
  dsimp only at hs
  obtain ⟨s,D,hd,hc⟩ := hs
  have hw (u : Story L N) := (Crown.weight_pos ht hk (Frost.dtpos hb N) u).le
  have hz := (Crown.moment_pos t K 0 β L).le
  rw [tiled_twist p.parity]
  refine le_trans (b:=Crown.moment t K 0 β L *
    Real.exp (Fintype.card p.Blocks * (2*Real.exp (-(p.t.count:ℝ))))) ?_ ?_
  · refine Ridge.charge (σ:=Region.move p) (D:=D) (m:=p.t.count) (a:=s)
      (f:=fun u => β*a*extreme p.parity u) hw hz (Region.move_sym p) hd hc ?_
    exact fun u => mul_le_mul_of_nonneg_left (twisted p.parity hb hh u) (hw u)
  unfold correction
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hz
  have hu := Region.size_cost hp hr
  exact mul_le_mul hu (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (Region.slices hp hr))) (by norm_num)) (by positivity)
    ((Nat.cast_nonneg _).trans hu)

end XY.Square.Ridge
