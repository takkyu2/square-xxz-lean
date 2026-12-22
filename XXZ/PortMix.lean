module

public import XXZ.PortScaled

/-!
# A common conditional exponential budget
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

namespace Board
variable (M : Board L N) (W : Finset M.r.Blocks) (H : Finset M.p.Blocks)
  (f : M.p.Blocks → Bool)

def fee (C : ℝ) := C*(M.cost H+W.card)
def testOn (C : ℝ) (F : Story L N → ℝ) :=
  Ridge.Limit M.weight M.norm (M.layer W H f) (fun u => F u-M.fee W H C)

theorem fee_nn (hc : 0 ≤ C) : 0 ≤ M.fee W H C :=
  mul_nonneg hc (add_nonneg (M.cost_nn H) (Nat.cast_nonneg _))

theorem fee_le (hc : Board.unit ≤ C) : Board.unit*M.cost H ≤ M.fee W H C :=
  mul_le_mul hc (le_add_of_nonneg_right (Nat.cast_nonneg _)) (M.cost_nn H)
    ((by unfold Board.unit; norm_num : 0 ≤ Board.unit).trans hc)

end Board

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {F G K : Story L N → ℝ}

theorem mix (h : M.testOn W H f C F) (h' : M.testOn W H f C G)
    (hk : ∀ u, M.layer W H f u → 2*K u ≤ F u + G u) :
    M.testOn W H f C K :=
  half M.hw h h' (fun u hu => by linarith [hk u hu])

theorem valid_test (h : 2^30 ≤ M.B) (hc : M.pay H F) (hn : ∀ u, 0 ≤ F u)
    (hC : Board.unit ≤ C) (ha : a ≤ 1) : M.testOn W H f C (fun u => a*M.d*F u) := by
  refine (Ridge.off M.hw (scaled h hc hn) (M.layer W H f)).le M.hw (fun _ h => h)
    (fun u _ => sub_le_sub ?_ (M.fee_le W H hC))
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left M.scene.hd.le ha) (hn u)

end XY.Square.Port
