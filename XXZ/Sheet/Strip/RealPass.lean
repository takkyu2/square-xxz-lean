module

public import XXZ.Sheet.Strip.Origin
public import XXZ.Sheet.Strip.Norm
public import XXZ.Sheet.Strip.Table

/-!
# Errors in the real matrices of a strip transfer

The physical coefficients have denominator 2^50. One rounding is
performed after both multiplications and the sum over the entire
observed alphabet. All environment entries have denominator 2^84.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset Transfer

def environment (r n : ℕ) (p : Rows) (a : Fin n) :=
  ((2:ℝ)^84)⁻¹ • overReal (plane r n 96 p a)

def symbolMap (r k : ℕ) (ts : Slices) := column r 52 k (2^50) ts

def stepError : ℝ := 1 / 2^84

theorem round_scalar (x y : ℤ) (h : y = x / 2^100) :
    |((2:ℝ)^84)⁻¹ * y - (2^184)⁻¹ * x| ≤ stepError := by
  have he : x = y * 2^100 + x % 2^100 := by rw [h];exact (Int.ediv_mul_add_emod _ _).symm
  have hl : (0:ℝ) ≤ (↑(x % 2^100 : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg x (by positivity : (2:ℤ)^100 ≠ 0)
  have hu : (↑(x % 2^100 : ℤ) : ℝ) < 2^100 := by
    exact_mod_cast Int.emod_lt_of_pos x (by positivity : (0:ℤ) < 2^100)
  have hc := congrArg (Int.cast (R := ℝ)) he
  norm_num at hu hc
  norm_num only [Nat.reducePow,Int.reducePow] at hl
  rw [abs_le,stepError]
  constructor <;> norm_num <;> linarith

variable {r n k : ℕ} {p q : Rows} {ts us : Slices}

theorem receive_eq (ts us : Slices) (p : Rows) (a : Fin n) :
    receive (symbolMap r k ts) (symbolMap r k us) (environment r n p a) =
      ((2:ℝ)^184)⁻¹ • overReal (propagate r n k p ts us a) := by
  rw [receive, propagate, overReal_sum, Finset.smul_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [environment,symbolMap,column,atSlice,tapped,overReal_mul,overReal_tr,
    conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num

theorem Pass.close (h : Pass r n k p ts us q) (a : Fin n) (i j : Fin r) :
    |(environment r n q a -
      receive (symbolMap r k ts) (symbolMap r k us) (environment r n p a)) i j| ≤ stepError := by
  rw [receive_eq, Matrix.sub_apply,environment, Matrix.smul_apply,Matrix.smul_apply]
  exact round_scalar _ _ (h.entry a i j)

theorem Pass.right (h : Pass r n k p ts us q) (a : Fin n) :
    Tests (environment r n q a -
      receive (symbolMap r k ts) (symbolMap r k us) (environment r n p a))
      (r * stepError) := by
  simpa only [Fintype.card_fin] using Tests.of_entry (δ:=stepError) (by unfold stepError;positivity) (h.close a)

theorem Pass.left (h : Pass r n k p ts us q) (a : Fin n) :
    Prices (environment r n q a -
      send (fun i => (symbolMap r k ts i)ᴴ) (fun i => (symbolMap r k us i)ᴴ)
        (environment r n p a)) ((r:ℝ)^2 * stepError) := by
  simpa only [Fintype.card_fin, send, receive, conjTranspose_conjTranspose] using
    Prices.of_entry (δ:=stepError) (by unfold stepError; positivity) (h.close a)

end Strip.Lanes

end SquareBand
