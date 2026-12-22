module

public import XXZ.FilmLimit
public import XXZ.FilmAssembly

/-!
# Pressure from stationary columns and certified auxiliary matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open XY XY.Square

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {L : ℕ} {t K : ℝ}


variable {d U : Type} [Fintype d] [Fintype U] [DecidableEq d]
  {w : ℕ} [NeZero w] {T : Bool → U → Col w → Mat d} {ρ : Bool → Mat d}
  {q : U} {a : ℝ}

def average (T : Bool → U → Col w → Mat d) (ρ : Bool → Mat d)
    (A : Bool → Mat (Board w n)) :=
  ((Strip.block T ρ false n * A false).trace + (Strip.block T ρ true n * A true).trace)/2

def cost (T : Bool → U → Col w → Mat d) (ρ : Bool → Mat d) (z : Fin n) (j : Weights)
    (D A : Data n) :=
  average T ρ (fun _ => interior w j) + average T ρ (fun _ => neighbor w j) +
    average T ρ (rim w z j D A)

theorem consistent (h : Strip.March T ρ q a) (z : Fin n) (j : Weights) (D A : Data n) :
    Tendsto (fun m : ℕ => (Strip.block T ρ false m * test w m z j D A).trace / m) atTop
      (𝓝 (cost T ρ z j D A)) := by
  simp only [test,Matrix.mul_add,trace_add,add_div]
  exact ((h.mean (fun _ => interior w j)).add (h.mean (fun _ => neighbor w j))).add
    (h.mean (rim w z j D A))

theorem variational (ht : 0 ≤ t) (hk : 0 ≤ K) (h : Strip.March T ρ q a) (z : Fin n)
    {D A : Data n} (hA : Tested D A) :
    -4*(pressure t K (2*K) - K/2)*w ≤ cost T ρ z (coef t K) D A := by
  refine pressure_limit ?_ (consistent h z _ _ _)
  intro k
  let L := large w k
  have hj := coef_nonneg ht hk
  have hh := comparison ht hk (large_even (w := w) k) (large_eq k)
    (control hA z false hj _) (control hA z true hj _)
  rw [← test_strip _ _ _ hj,move_rayleigh] at hh
  have hv := hh.density (h.positive false (L+3))
  rw [h.normal,mul_one,Matrix.trace_mul_comm] at hv
  exact hv

end SquareBand.Film
