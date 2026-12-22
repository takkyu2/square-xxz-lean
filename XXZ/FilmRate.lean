module

public import XXZ.FilmWeight
public import XXZ.FilmPackage

/-!
# Exact change of units for the projected matrix products
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


set_option exponentiation.threshold 1024

theorem inner_charge {x c zs : Rows} (hm : m ≤ 128) (hz : zs.length = m)
    (hx : x.length = m) (hc : c.length = m) :
    (charge m zs x c : ℝ) = Strip.Transfer.inner (liftInt (matrix m m 208 zs))
      (liftInt (matrix m m 52 x) * liftInt (matrix m m 58 c) * (liftInt (matrix m m 52 x))ᴴ) := by
  rw [charge_eq hm hz hx hc,← liftInt_transpose,← liftInt_mul,← liftInt_mul,inner_eq]
  generalize matrix m m 52 x * matrix m m 58 c * (matrix m m 52 x)ᵀ = B
  simp [Matrix.trace,Matrix.mul_apply,liftInt]

theorem rate {x c zs : Rows} (hm : squareSize k ≤ 128) (hz : zs.length = squareSize k)
    (hx : x.length = squareSize k) (hc : c.length = squareSize k) (S : ℕ) :
    Strip.Transfer.inner (decoded k zs)
      (applyRows (boundaryCode k) x (realRect (squareSize k) (squareSize k) 58 S c)) =
      (charge (squareSize k) zs x c : ℝ) / (2^268*S) := by
  rw [inner_charge hm hz hx hc, inner_eq, inner_eq]
  conv_rhs => arg 1; rw [← (boundaryCode k).sum_comp]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => arg 1; rw [← (boundaryCode k).sum_comp]
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [decoded,Matrix.of_apply,applyRows,projectRows,realRect,Matrix.mul_apply,
    Matrix.submatrix_apply,conjTranspose_apply,star_trivial,Matrix.smul_apply,
    liftInt,id_eq,smul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [Finset.sum_mul,Finset.mul_sum,sum_div]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

variable {w : ℕ} [NeZero w] {W : Bool → Col w → Mat (Fin r)}
  {ρ : Bool → Mat (Fin r)} {s b : Bool} {a : Axis}

theorem boundary_gain {x c z ys zs : Rows} {i j : ℤ} {v : ℝ}
    (hs : (ρ s).PosSemidef) (hk : k ≤ 3) (hm : squareSize k ≤ 128)
    (h : Accurate k ys (viewMat W ρ s b (centerBit k) (some a)))
    (g : Accurate k zs (viewMat W ρ s b (centerBit k) none))
    (hx : x.length = squareSize k) (hc : c.length = squareSize k)
    (hz : z.length = squareSize k)
    (P : Package (k+1+k))
    (hp : P.attach = applyRows (boundaryCode k) x (small (squareSize k) c))
    (he : P.approximate = applyRows (boundaryCode k) x (floorBlock (squareSize k) z))
    (hi : charge (squareSize k) ys x c = i) (hj : charge (squareSize k) zs x z = j)
    (hv : v ≤ (i:ℝ)/(2^268*(2*2^50:ℕ)) - (j:ℝ)/(2^268*(2^50:ℕ)) - 2/10^12) :
    v ≤ -raw W ρ s (actual w (centerBit k) b a P.approximate P.attach) := by
  have h₁ := h.close hk (fun i j => (P.valid.entry i j).1)
  have h₂ := g.close hk (fun i j => (P.valid.entry i j).2)
  rw [out_raw s b hs]
  have hu : Strip.Transfer.inner (decoded k ys) P.attach = (i:ℝ)/(2^268*(2*2^50:ℕ)) := by
    rw [hp,small,rate hm h.1 hx hc,hi]
  have ht : Strip.Transfer.inner (decoded k zs) P.approximate = (j:ℝ)/(2^268*(2^50:ℕ)) := by
    rw [he,floorBlock,rate hm g.1 hx hz,hj]
  rw [hu,abs_le] at h₁
  rw [ht,abs_le] at h₂
  linarith only [hv,h₁,h₂]

end SquareBand.Film
