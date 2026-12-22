module

public import XXZ.Sheet.Bath.Rayleigh

/-!
# Algebra of tensor insertions and reindexing

Reindexing a local term preserves products, scalar coefficients and finite
sums. An interval insertion is a tensor with identity on both spectators.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix
open scoped Kronecker

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

abbrev move (e : X ≃ Y) : Mat X ≃ₐ[ℝ] Mat Y := Matrix.reindexAlgEquiv ℝ ℝ e

theorem move_apply (e : X ≃ Y) (M : Mat X) (x y : Y) :
    move e M x y = M (e.symm x) (e.symm y) := rfl

theorem move_rayleigh (e : X ≃ Y) (M : Mat X) (c : ℝ) :
    Rayleigh (move e M) c ↔ Rayleigh M c := rayleigh_iff _ _ _

theorem move_kronecker (e : X ≃ A) (f : Y ≃ B) (M : Mat X) (N : Mat Y) :
    move (Equiv.prodCongr e f) (M ⊗ₖ N) = (move e M) ⊗ₖ (move f N) := rfl

theorem move_refl (M : Mat X) : move (Equiv.refl X) M = M := rfl

def onLeft (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    Mat X →ₐ[ℝ] Mat (X × Y) where
  toFun M := M ⊗ₖ (1 : Mat Y)
  map_add' _ _ := add_kronecker _ _ _
  map_zero' := by ext; simp
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_kronecker, one_kronecker_one]

def onRight (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    Mat Y →ₐ[ℝ] Mat (X × Y) where
  toFun M := (1 : Mat X) ⊗ₖ M
  map_add' _ _ := kronecker_add _ _ _
  map_zero' := by ext; simp
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    kronecker_smul, one_kronecker_one]

theorem onLeft_eq (M : Mat X) : onLeft X Y M = M ⊗ₖ (1 : Mat Y) := rfl

theorem onRight_eq (M : Mat Y) : onRight X Y M = (1 : Mat X) ⊗ₖ M := rfl

theorem tensor_lr (M : Mat X) (N : Mat Y) :
    onLeft X Y M * onRight X Y N = M ⊗ₖ N := by
  rw [onLeft_eq, onRight_eq, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem tensor_rl (M : Mat X) (N : Mat Y) :
    onRight X Y N * onLeft X Y M = M ⊗ₖ N := by
  rw [onLeft_eq, onRight_eq, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

omit [Fintype A] [DecidableEq A] in
theorem move_view (e : X ≃ Y) {s : View X A} {t : View Y A}
    (hr : ∀ x, t.read (e x) = s.read x)
    (he : ∀ x y, t.same (e x) (e y) ↔ s.same x y) (M : Mat A) :
    move e (s.op M) = t.op M := by
  ext x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  simp only [move_apply, Equiv.symm_apply_apply, View.op_apply, hr, he]

def insert (e : X ≃ A × B) : Mat A →ₐ[ℝ] Mat X :=
  (move e.symm).toAlgHom.comp (onLeft A B)

theorem insert_apply (e : X ≃ A × B) (M : Mat A) (x y : X) :
    insert e M x y = M (e x).1 (e y).1 * (1 : Mat B) (e x).2 (e y).2 := rfl

theorem insert_interval {L k : ℕ} (i : Starts L k) (M : Mat (Fin k → X)) :
    insert (segment X i) M = (View.interval X i).op M := by
  ext x y
  rw [insert_apply, Matrix.one_apply, View.op_apply, View.interval_same]
  simp only [mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

end SquareBand.Bath
