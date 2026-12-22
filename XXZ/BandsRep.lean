module

public import XXZ.Sheet.Strip.Resize

/-!
# A polynomial certificate evaluated at one integer radix and one real argument
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Factor

open Finset SquareBand SquareBand.Gram SquareBand.Strip.Lanes
open Polynomial

variable {w m n k : ℕ} {a b x y : ℤ} {u v t r s : ℝ}

def plug (u : ℝ) : ℕ[X] →+* ℝ := eval₂RingHom (Nat.castRingHom ℝ) u

theorem plug_const (u : ℝ) (k : ℕ) : plug u (C k) = (k:ℝ) := by
  change eval₂ (Nat.castRingHom ℝ) u (C k) = _
  rw [eval₂_C]
  rfl

theorem plug_pos (hu : 0 ≤ u) (p : ℕ[X]) : 0 ≤ plug u p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_nonneg hp hq
  | monomial n a =>
    change 0 ≤ eval₂ (Nat.castRingHom ℝ) u ((monomial n) a)
    rw [eval₂_monomial]
    exact mul_nonneg (Nat.cast_nonneg a) (pow_nonneg hu _)

theorem coeff_le (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [coeff_add,eval_add]; exact Nat.add_le_add hp hq
  | monomial n a =>
    rw [coeff_monomial,eval_monomial,one_pow,mul_one]
    simp only [Finsupp.single_apply]
    split <;> simp

def Rep (w : ℕ) (u : ℝ) (x : ℤ) (v : ℝ) (m : ℕ) :=
  ∃ p q : ℕ[X], x = ((p.eval (2^w) : ℕ) : ℤ) - (q.eval (2^w):ℕ) ∧
    v = plug u p - plug u q ∧ p.eval 1 + q.eval 1 ≤ m

theorem Rep.relax (h : Rep w u x v m) (hm : m ≤ n) : Rep w u x v n := by
  obtain ⟨p,q,hx,hv,h⟩ := h
  exact ⟨p,q,hx,hv,h.trans hm⟩

theorem Rep.var (w : ℕ) (u : ℝ) : Rep w u (2^w) u 1 := by
  refine ⟨X,0,by simp,?_,by simp⟩
  rw [map_zero,sub_zero]
  exact (eval₂_X (f:=Nat.castRingHom ℝ) (x:=u)).symm

theorem Rep.value (w : ℕ) (u : ℝ) (x : ℤ) : Rep w u x (x:ℝ) x.natAbs := by
  refine ⟨C x.toNat,C (-x).toNat,?_,?_,?_⟩
  · rw [eval_C,eval_C,Int.toNat_sub_toNat_neg]
  · rw [plug_const,plug_const]
    exact_mod_cast (Int.toNat_sub_toNat_neg x).symm
  rw [eval_C,eval_C]
  omega

theorem Rep.nat (w : ℕ) (u : ℝ) (n : ℕ) : Rep w u n n n := by
  simpa only [Int.natAbs_natCast,Int.cast_natCast] using Rep.value w u n

theorem Rep.add (h₁ : Rep w u x v m) (h₂ : Rep w u y t n) : Rep w u (x+y) (v+t) (m+n) := by
  obtain ⟨p,q,rfl,rfl,h⟩ := h₁
  obtain ⟨a,b,rfl,rfl,e⟩ := h₂
  refine ⟨p+a,q+b,?_,?_,?_⟩
  · simp only [eval_add,Nat.cast_add]; ring
  · rw [map_add,map_add]; ring
  rw [eval_add,eval_add]; omega

theorem Rep.neg (h : Rep w u x v m) : Rep w u (-x) (-v) m := by
  obtain ⟨p,q,rfl,rfl,h⟩ := h
  exact ⟨q,p,neg_sub ..,neg_sub ..,by omega⟩

theorem Rep.sub (h₁ : Rep w u x v m) (h₂ : Rep w u y t n) : Rep w u (x-y) (v-t) (m+n) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h₁.add h₂.neg

end XY.Square.Bands.Factor
