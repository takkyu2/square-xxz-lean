module

public import XXZ.LoomBlock

/-!
# A diagonal margin for a rational Gram approximation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

abbrev Entries := ℕ → ℕ → ℤ

def showsAt (r : ℕ) (f : Entries) (A : ZM r) :=
  ∀ i j : Fin r, f i j = A i j

def table (r : ℕ) (f : Entries) : ZM r := Matrix.of fun i j => f i j

theorem table_eq (r : ℕ) (f : Entries) : showsAt r f (table r f) := fun _ _ => rfl

def close (r p e : ℕ) (f g : Entries) :=
  Test.each r fun i => Test.each r fun j =>
    let v := (if i == j then (e:ℤ) else 0) + g i j - (p:ℤ) * f i j
    Nat.ble (Nat.mul r v.natAbs) e

theorem close_ok {p e : ℕ} {f g : Entries} {A B : ZM r}
    (ha : showsAt r f A) (hb : showsAt r g B) (hc : close r p e f g) (i j : Fin r) :
    (r:ℝ) * |((e:ℝ) • (1 : RM r) + liftInt B - (p:ℝ) • liftInt A) i j| ≤ e := by
  have h := Test.each_iff.mp (Test.each_iff.mp hc i) j
  have hz : (r:ℤ) * |(if i = j then (e:ℤ) else 0) + B i j - p * A i j| ≤ e := by
    rw [← ha,← hb]
    have hh := Int.ofNat_le.mpr (Nat.ble_eq.mp h)
    simpa only [Nat.mul_eq,Int.ofNat_eq_natCast,
      Int.natCast_mul,Int.natCast_natAbs,beq_iff_eq,Fin.val_inj] using hh
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    liftInt,Matrix.of_apply,mul_ite,mul_one,mul_zero]
  exact_mod_cast hz

theorem psd {p e : ℕ} {f g : Entries} {A B : ZM r} (hp : 0 < p)
    (ha : showsAt r f A) (hb : showsAt r g B) (hc : close r p e f g)
    (hs : Aᵀ = A) (hg : (liftInt B).PosSemidef) :
    (liftInt A).PosSemidef := by
  let T := (e:ℝ) • (1 : RM r) + liftInt B - (p:ℝ) • liftInt A
  have ht : T.IsHermitian := by
    rw [IsHermitian]
    simp only [T,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,star_trivial,
      conjTranspose_one,hg.isHermitian.eq,(lift_symm hs).eq]
  have hh (i : Fin r) : ∑ j, |T i j| ≤ e := by
    have he := sum_le_sum (s:=univ) (fun j _ => close_ok ha hb hc i j)
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    exact le_of_mul_le_mul_left he (by exact_mod_cast (Fin.pos i))
  have hz := (SquareBand.Reflection.row_upper ht hh).add hg
  rw [show (e:ℝ) • (1 : RM r) - T + liftInt B = (p:ℝ) • liftInt A by
    unfold T; abel] at hz
  have h := hz.smul (show 0 ≤ (p:ℝ)⁻¹ by positivity)
  rwa [smul_smul,inv_mul_cancel₀ (by positivity : (p:ℝ) ≠ 0),one_smul] at h

end XY.Square.Weld.Loom
