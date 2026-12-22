module

public import XXZ.TowerSimul
public import XXZ.SwapFlow

/-!
# The absolute excess as a positive quadratic form
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}

def free (p : Parameters) (L : ℕ) := gapOp p.1 p.2.1 p.2.2 0 (bottom p L) L

def cost (p : Parameters) (u : Wave (Site L)) := (ev u (free p L)).re

theorem free_h (p : Parameters) (L : ℕ) : (free p L).IsHermitian := gap_hermitian ..

theorem cost_nn (p : Parameters) (u : Wave (Site L)) : 0 ≤ cost p u :=
  (ground p L).toField.lower _

theorem cost_eq (p : Parameters) (u : Wave (Site L)) :
    cost p u = energy p.1 p.2.1 p.2.2 L u - bottom p L * mass u := by
  rw [cost,free,gap_zero_field,ev_shifted]

theorem cost_mod (ht : 0 ≤ p.1) (u : Wave (Site L)) :
    cost p (modulus u) ≤ cost p u := by
  rw [cost_eq,cost_eq,mass_modulus]
  exact sub_le_sub (energy_modulus ht _ _ _ _) le_rfl

theorem cost_scale (p : Parameters) (z : ℂ) (u : Wave (Site L)) :
    cost p (z • u) = ‖z‖^2 * cost p u := by
  rw [cost,ev_scale,Complex.smul_re,smul_eq_mul,cost]

theorem parallelogram (u v : Wave X) (A : Op X) :
    ev (u+v) A + ev (u-v) A = 2*(ev u A + ev v A) := by
  simp only [← br_ev,mulVec_add,mulVec_sub,add_br,sub_br,br_add,br_sub]
  ring

theorem cost_add (p : Parameters) (u v : Wave (Site L)) :
    cost p (u+v) ≤ 2*(cost p u + cost p v) := by
  have hh := congrArg Complex.re (parallelogram u v (free p L))
  rw [Complex.add_re,two_mul,Complex.add_re,Complex.add_re] at hh
  unfold cost
  linarith only [hh,show 0 ≤ (ev (u-v) (free p L)).re from cost_nn _ _]

theorem cost_sub (p : Parameters) (u v : Wave (Site L)) :
    cost p (u-v) ≤ 2*(cost p u + cost p v) := by
  simpa [sub_eq_add_neg] using cost_add p u ((-1:ℂ) • v) |>.trans_eq
    (by rw [cost_scale]; simp : _ = 2*(cost p u + cost p v))

theorem free_delta (p : Parameters) (L : ℕ) (P : Op (Site L)) :
    adOp P (free p L) = adOp P (fieldOp p.1 p.2.1 p.2.2 0 L) := by
  rw [free,gapOp,ad_sub,ad_smul,show adOp P 1 = 0 by simp [adOp],smul_zero,sub_zero]

theorem mag_bound (hp : Zone p.1 p.2.1) (hs : 0 < s)
    (hb : rate (gen p L) (W 0) s ≤ a) (x : Site L) (u : Wave (Site L)) :
    2 * (ev u (ladder x false)).re ≤ a * mass u + cost p u / s :=
  Tower.site_bound hp hs (ground p L) hb x u

end XY.Square.Faint
