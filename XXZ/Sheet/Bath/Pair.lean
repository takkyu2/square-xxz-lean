module

public import XXZ.Sheet.Bath.Passage

/-!
# Lifting one auxiliary pair to the full side

Separating the two spectators is an exact reindexing of the positive
pair tensored with identity. Different windows may overlap arbitrarily.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix Reflection
open scoped Kronecker

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq A] [DecidableEq B]

theorem one_entry (e : X ≃ A × B) (x y : X) :
    (1 : Mat X) x y = (1 : Mat A) (e x).1 (e y).1 * (1 : Mat B) (e x).2 (e y).2 := by
  rw [← insert_apply e, map_one]

theorem insert_pair (e : X ≃ A × B) (K C : Mat A) :
    pair (insert e K) (insert e C) =
      (pair K C ⊗ₖ (1 : Mat (B × B))).submatrix
        (fun z : X × X => (((e z.1).1,(e z.2).1), (e z.1).2,(e z.2).2))
        (fun z : X × X => (((e z.1).1,(e z.2).1), (e z.1).2,(e z.2).2)) := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  simp only [pair, Matrix.add_apply,Matrix.sub_apply,Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, insert_apply, one_entry e, Slab.id_pair]
  ring

/-- The pair condition for a single auxiliary term and its mirror. -/
def PairValid (K C : Mat X) : Prop := K.IsHermitian ∧ (pair K C).PosSemidef

namespace PairValid

variable {K C : Mat A}

omit [Fintype A] in
theorem zero (A : Type) [DecidableEq A] : PairValid (0 : Mat A) 0 := by
  refine ⟨PosSemidef.zero.isHermitian,?_⟩
  simp only [pair, zero_kronecker, kronecker_zero, add_zero, sub_zero]
  exact PosSemidef.zero

omit [Fintype A] in
theorem scale (h : PairValid K C) {t : ℝ} (ht : 0 ≤ t) :
    PairValid (t • K) (Real.sqrt t • C) := by
  refine ⟨h.1.smul (star_trivial _),?_⟩
  have he : pair (t • K) (Real.sqrt t • C) = t • pair K C := by
    rw [pair, pair, smul_kronecker, kronecker_smul, smul_kronecker,
      kronecker_smul, smul_smul, Real.mul_self_sqrt ht, smul_sub, smul_add]
  rw [he]
  exact h.2.smul ht

theorem lift (h : PairValid K C) (e : X ≃ A × B) :
    PairValid (insert e K) (insert e C) := by
  constructor
  · have hk : (K ⊗ₖ (1 : Mat B)).IsHermitian := by
      rw [IsHermitian, conjTranspose_kronecker, h.1.eq, conjTranspose_one]
    exact hk.submatrix e
  · rw [insert_pair]
    exact (h.2.kronecker PosSemidef.one).submatrix _

end PairValid

end SquareBand.Bath
