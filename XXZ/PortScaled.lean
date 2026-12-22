module

public import XXZ.PortPrice

/-!
# Estimates at the exact order d with fixed numerical loss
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

theorem inventory (h : 2^30 ≤ M.B) (hc : M.legal W H f) :
    Sleet.Cost M.weight M.norm (Board.unit*M.cost H)
      (fun u => ((M.inventory W f u).card:ℝ)) := by
  refine thin M.hw M.total (offers_cost hc) M.discount_nn (M.discount_le h)
    (fun u => ?_) (M.bill_le H h)
  have hb : 0 < (M.B:ℝ) := by exact_mod_cast M.scene.pos
  apply le_of_eq
  unfold Board.discount
  field_simp

theorem scaled (h : 2^30 ≤ M.B) {F : Story L N → ℝ} (hc : M.pay H F) (hn : ∀ u, 0 ≤ F u) :
    Sleet.Cost M.weight M.norm (Board.unit*M.cost H) (fun u => M.d*F u) := by
  refine thin M.hw M.total hc M.discount_nn (M.discount_le h)
    (fun u => ?_) (M.bill_le H h)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right M.amp_le (hn u)

theorem test_nn (M : Board L N) (F : Mark L N → ℝ) (u : Story L N) :
    0 ≤ M.test F u :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem load_nn (M : Board L N) (W : Finset M.r.Blocks) (f : M.p.Blocks → Bool)
    (u : Story L N) : 0 ≤ M.load W f u :=
  sum_nonneg fun _ _ => abs_nonneg _

end XY.Square.Port
