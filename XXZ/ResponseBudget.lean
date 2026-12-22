module

public import XXZ.ResponseTube
public import XXZ.ResponseLinked

/-!
# Word bounds on the Perron state independent of the number of spins
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Response

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a c d C D E ε β u : ℝ} {b : Bool} {n k L : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}
variable {J : ℂ → Op X} {i j : X}
open Perron Tether
variable {M N R : Rop L} {v w₁ : SwapTail.Test (Site L)} {p : Parameters}
variable {H D₁ : Op (Site L)}

def augmented (d : Word (Site L)) : Rop L := (d.map fun i => 1 + atom i.1 i.2).prod

theorem augmented_embed (d : Word (Site L)) : embed (augmented d) = raw d := by
  induction d with
  | nil => simp [augmented,raw]
  | cons i d ih =>
    change embed ((1 + atom i.1 i.2) * augmented d) = (1 + ladder i.1 i.2) * raw d
    rw [map_mul,ih,map_add,map_one,embed_atom]

theorem augmented_ge (d : Word (Site L)) (hw : 0 ≤ w₁) :
    word d *ᵥ w₁ ≤ augmented d *ᵥ w₁ := by
  induction d with
  | nil => exact le_rfl
  | cons i d ih =>
    change (atom i.1 i.2 * word d) *ᵥ w₁ ≤ ((1 + atom i.1 i.2) * augmented d) *ᵥ w₁
    rw [← mulVec_mulVec,← mulVec_mulVec,add_mulVec,one_mulVec]
    exact le_add_of_nonneg_of_le ((col_nn (word_nn d) hw).trans ih) (col_le (atom_nn _ _) ih)

theorem Tube.budget (h : Tube H D₁) (hz : z ∈ small)
    (he : Ribbon.beam H D₁ z = embed M) (hr : Leader M x v w₁) (n : ℕ) :
    Budget v w₁ n (6^n) := by
  intro d hd
  have hh : ‖(Perron.avg v w₁ (augmented d):ℂ)‖ ≤ 6^d.length := by
    apply le_of_tendsto (hr.traces (augmented d)).norm
    filter_upwards with k
    rw [augmented_embed,← he]
    exact h.trace_bound hz d k
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  exact (dot_incr hr.left.nn (augmented_ge d hr.right.nn)).trans
    ((le_abs_self _).trans (hh.trans (pow_le_pow_right₀ (by norm_num) hd)))

theorem leader_trace (hr : Leader M x v w₁) :
    ∀ᶠ n : ℕ in atTop, (exp (embed M) ^ n).trace ≠ 0 := by
  have hh := hr.traces 1
  rw [map_one,show Perron.avg v w₁ 1 = 1 by rw [Perron.avg,one_mulVec,hr.unit],
    Complex.ofReal_one] at hh
  filter_upwards [hh.eventually (eventually_ne_nhds one_ne_zero)] with n hn
  intro h
  exact hn (by simp [traceRatio,h])

end XY.Square.Response
