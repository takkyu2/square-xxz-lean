module

public import XXZ.FilmBox

/-!
# Comparison with an arbitrary pair of controlled auxiliary systems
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


theorem root_sum {j : Weights} (hj : ∀ a, 0 ≤ j a) (m : ℕ) :
    (∑ i : Slots m, root j i ^ 2) = m * ∑ a, j a := by
  simp only [Fintype.sum_prod_type,root,Real.sq_sqrt (hj _),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def budget (n L : ℕ) (t K : ℝ) :=
  -4*(boxPressure t K (2*K) L - K/2)*(L+3)*n - 136*n*(∑ a, coef t K a)

theorem bulk_cost [NeZero n] (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hl : Even (L+3)) (he : n * 2^k = L+3) :
    Rayleigh (grow (line (coef t K) (L+3)) (n*2^k)).core
      (2^k*budget n L t K+134 * ∑ i : Slots (L+3), root (coef t K) i ^ 2) := by
  have hj := coef_nonneg ht hk
  apply resize he.symm
  apply (cut_square hj (closed_bound ht hk hl)).mono
  rw [budget,root_sum hj,volume_eq]
  have h : (n:ℝ) * 2^k = (L:ℝ)+3 := by exact_mod_cast he
  push_cast
  apply le_of_eq
  linear_combination (-4*(boxPressure t K (2*K) L - K/2)*(L+3) - 136*(∑ a, coef t K a))*h

theorem comparison [NeZero n] (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hl : Even (L+3)) (he : n * 2^k = L+3)
    {A B : Half (Slots (L+3)) Y}
    (ha : Controlled (root (coef t K)) A) (hb : Controlled (root (coef t K)) B) :
    Rayleigh ((grow (line (coef t K) (L+3)) n).strip A B) (budget n L t K) :=
  iterate (k := k) (line_norm _) ha hb (bulk_cost ht hk hl he)

end SquareBand.Film
