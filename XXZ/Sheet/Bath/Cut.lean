module

public import XXZ.Sheet.Bath.Rayleigh

/-!
# Zero-temperature gluing across a cut

The two families of boundary ports are indexed alike. The reflected copy
is placed first, so that the seam joins the two former left boundaries.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix Reflection
open scoped Kronecker

variable {ι X Y S T : Type} [Fintype ι] [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
  [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq T]

def join (F : Half ι X) (G : Half ι Y) : Mat (X × Y) :=
  F.core ⊗ₖ (1 : Mat Y) + (1 : Mat X) ⊗ₖ G.core - ∑ i, F.port i ⊗ₖ G.port i

theorem join_rayleigh (F : Half ι X) (G : Half ι Y) (e : ℝ) :
    Rayleigh (join F G) e ↔ Lower F G e := by
  have he (M : Matrix X Y ℝ) :
      pack M ⬝ᵥ (join F G *ᵥ pack M) = value F G M := by
    simp only [join, sub_mulVec, add_mulVec, Matrix.sum_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_sum, pack_left, pack_right, value]
    simp only [pack_bilinear]
  constructor
  · intro h M
    have hh := h (pack M)
    rwa [pack_inner,he] at hh
  · intro h u
    obtain ⟨M,rfl⟩ := pack_surjective _ _ u
    rw [pack_inner,he]
    exact h M

/-- A physical block and the two families of boundary spin operators. -/
structure Slab (ι X : Type) where
  core : Mat X
  port : Bool → ι → Mat X

namespace Slab

def half (F : Slab ι X) (b : Bool) : Half ι X := ⟨F.core, F.port b⟩

def cap (F : Slab ι X) (R : Half ι T) : Half ι (X × T) :=
  ⟨join (F.half true) R, fun i => F.port false i ⊗ₖ (1 : Mat T)⟩

def strip (F : Slab ι X) (L : Half ι S) (R : Half ι T) : Mat (S × (X × T)) :=
  join L (F.cap R)

/-- The left ends face each other. Both exposed ends were right ends. -/
def doubled (F : Slab ι X) : Slab ι (X × X) :=
  ⟨join (F.half false) (F.half false), fun b i =>
    if b then (1 : Mat X) ⊗ₖ F.port true i else F.port true i ⊗ₖ (1 : Mat X)⟩

def regroup (X T : Type) : ((X × T) × (X × T)) ≃ T × (X × X) × T where
  toFun z := (z.1.2, (z.1.1,z.2.1), z.2.2)
  invFun z := ((z.2.1.1,z.1), (z.2.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem id_pair {A B : Type} [DecidableEq A] [DecidableEq B] (x y : A × B) :
    (1 : Mat (A × B)) x y = (1 : Mat A) x.1 y.1 * (1 : Mat B) x.2 y.2 := by
  rw [← Matrix.one_kronecker_one]
  rfl

omit [Fintype X] [Fintype T] in
theorem join_doubled (F : Slab ι X) (R : Half ι T) :
    Matrix.reindex (regroup X T) (regroup X T) (join (F.cap R) (F.cap R)) =
      F.doubled.strip R R := by
  ext ⟨a,⟨x,y⟩,b⟩ ⟨a',⟨x',y'⟩,b'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, regroup, Equiv.coe_fn_symm_mk,
    strip, cap, join, half, doubled, Bool.false_eq_true, ite_true, ite_false, Matrix.add_apply,
    Matrix.sub_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, id_pair,
    add_mul, mul_add, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_assoc,mul_comm,mul_left_comm]
  ring_nf

theorem comparison (F : Slab ι X) (L : Half ι S) (R : Half ι T)
    (hL : Lower L L 0) {c : ℝ} (hd : Rayleigh (F.doubled.strip R R) (2*c)) :
    Rayleigh (F.strip L R) c := by
  rw [← join_doubled F, rayleigh_iff, join_rayleigh] at hd
  rw [strip, join_rayleigh]
  simpa only [zero_add, mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using
    lower_cut hL hd

end Slab

end SquareBand.Bath
