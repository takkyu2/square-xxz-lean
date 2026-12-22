module

public import XXZ.WeldGroup

/-!
# The two diagonal weights in a fixed boundary cylinder
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real
open scoped MatrixOrder

variable {I J C X : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype C] [AddCommGroup X]

def priceDiag (v : I → Bool) (t : ℝ) : Matrix I I ℝ :=
  diagonal fun i => if v i then t/2 else t⁻¹/2

def priceInv (v : I → Bool) (t : ℝ) : Matrix I I ℝ :=
  diagonal fun i => if v i then 2*t⁻¹ else 2*t

variable {t : ℝ}

omit [Fintype I] in
theorem diag_pos (v : I → Bool) (ht : 0 < t) : (priceDiag v t).PosSemidef := by
  apply PosSemidef.diagonal
  intro i; simp only [Pi.zero_apply]; split <;> positivity

omit [Fintype I] in
theorem inv_pos (v : I → Bool) (ht : 0 < t) : (priceInv v t).PosSemidef := by
  apply PosSemidef.diagonal
  intro i; simp only [Pi.zero_apply]; split <;> positivity

theorem diag_inv (v : I → Bool) (ht : 0 < t) : priceInv v t * priceDiag v t = 1 := by
  rw [priceInv,priceDiag,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  split <;> field_simp

theorem diag_trace (H : Matrix I I ℝ) (v : I → Bool) (t : ℝ) :
    trace (H * priceDiag v t) =
      weigh t (∑ i with v i = true, H i i) (∑ i with v i = false, H i i) := by
  simp only [Matrix.trace,diag_apply,priceDiag,Matrix.mul_diagonal,weigh,sum_filter,
    mul_sum,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases he : v i <;> simp <;> ring

namespace Ensemble

variable (p : Ensemble J X) (a : C × I → J)

omit [Fintype C] in
theorem compress_price (ha : Function.Injective a) {z : Finset C} {v : I → Bool}
    {h} {x y : X} (ht : 0 < t)
    (hs : ∀ c ∈ z, ∀ i : I, p.out (a (c,i)) h = if v i then x else y) :
    trace (p.compress a z * priceDiag v t) ≤ weigh t (p.trial.row h x) (p.trial.row h y) := by
  rw [diag_trace]
  exact weigh_mono ht (p.compress_diag a ha fun c hc i hi => by rw [hs _ hc,(mem_filter.mp hi).2]; rfl)
    (p.compress_diag a ha fun c hc i hi => by rw [hs _ hc,(mem_filter.mp hi).2]; rfl)

def cell (r : C → X) (x : X) := p.compress a (univ.filter fun c => r c = x)

omit [Fintype I] [DecidableEq I] in
theorem cell_sum {r : C → X} {U : Finset X} (hr : ∀ c, r c ∈ U) :
    ∑ x ∈ U, p.cell a r x = p.compress a univ :=
  sum_fiberwise_of_maps_to (g := r) (fun c _ => hr c)
    (fun c => p.law.submatrix (fun i => a (c,i)) (fun i => a (c,i)))

end Ensemble

end XY.Square.Weld
