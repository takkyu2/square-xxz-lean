module

public import XXZ.ShoreFoot

/-!
# Exact cancellation of staggered fields on the fine grid
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

omit [NeZero N] in
theorem subtract (ho : 2 ∣ L+3) (h : Even p.x.width) (F : p.Blocks → ℝ) (i : Fin N) :
    ∑ x, F (zone p i x)*(Crown.sign ho x:ℝ) = 0 := by
  have hv := sector_sum ho p (fun _ _ => true) i F
  simpa only [Region.sector,Region.point,Crown.spin,ite_true,Int.cast_one,mul_one,slot_sign ho p.x h,
    mul_zero,sum_const_zero] using hv

def inside (a : Tower j q r) (W : Finset r.Blocks) (i : q.Blocks) := a.up i ∈ W

theorem inner_at (s : Tower k p q) (a : Tower j q r) (W : Finset r.Blocks) (z : Mark L N) :
    (inside a W ∘ s.up) (loc p z) ↔ loc r z ∈ W := by
  rw [Function.comp_apply,s.at_mark,inside,a.at_mark]

theorem val_eq (x : Bool) : Facet.val x = (Crown.spin x:ℝ) := by
  cases x <;> norm_num [Facet.val,Crown.spin]

end XY.Square.Shore
