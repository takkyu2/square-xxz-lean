module

public import XXZ.KiteField

/-!
# A single exponential bound for any fixed choice of slices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Sleet Frost Disk Walls
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {D : ℕ} {o : I → Mark L N} [NeZero D]

theorem varied_cost (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (hc : 128*t ≤ C) (hy : 0 < y) (he : 3*y * R ≤ 1/8)
    (hd : dt N*β*D ≤ 2*R) (h : Tiling D R o) (z : Mark L N) (k : I → Fin D) :
    Cost (Frost.law t K β N) (Crown.moment t K 0 β L) (Sleet.price β L C (3*y*R) + Fintype.card I)
      (fun v => β*volume L*y * spread (changeOn ho R o z k v)) := by
  apply spread_bound (fun v => cycle_nn ht hk (dtpos hb N).le v) (normal ht hk hb N L)
  intro d
  have hp : 0 ≤ dt N*β*D*y := mul_nonneg
    (mul_nonneg (dtpos hb N).le (by positivity)) hy.le
  have hf (m : Mark L N) : |dt N*β*D*y * fieldAt h z k d m| ≤ 2*(3*y*R) := by
    have hs : |fieldAt h z k d m| ≤ 1 := by
      unfold fieldAt Facet.val
      split_ifs <;> norm_num
    rw [abs_mul,abs_of_nonneg hp]
    refine (mul_le_of_le_one_right hp hs).trans ?_
    have hr : 0 ≤ y*R := by positivity
    linear_combination y*hd + 4*hr
  have hu := time_cost ht hk hb hc he ho _ hf
  unfold Cost at hu
  simp only [field_flux] at hu
  exact hu

end XY.Square.Kite
