module

public import XXZ.BandsRep

/-!
# Products, uniqueness and the carry bound for signed polynomial codes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Factor

open Finset SquareBand SquareBand.Gram SquareBand.Strip.Lanes
open Polynomial

variable {w m n k : ℕ} {a b x y : ℤ} {u v t r s : ℝ}

theorem Rep.mul (h₁ : Rep w u x v m) (h₂ : Rep w u y t n) : Rep w u (x*y) (v*t) (m*n) := by
  obtain ⟨p,q,rfl,rfl,h⟩ := h₁
  obtain ⟨a,b,rfl,rfl,e⟩ := h₂
  refine ⟨p*a+q*b,p*b+q*a,?_,?_,?_⟩
  · simp only [eval_add,eval_mul,Nat.cast_add,Nat.cast_mul]; ring
  · simp only [map_add,map_mul]; ring
  simp only [eval_add,eval_mul]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul h e)

theorem Rep.pow (h : Rep w u x v m) (k : ℕ) : Rep w u (x^k) (v^k) (m^k) := by
  induction k with
  | zero => simpa using Rep.nat w u 1
  | succ k ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact ih.mul h

theorem Rep.sum {ι : Type} {s : Finset ι} {f : ι → ℤ} {g : ι → ℝ} (h : ∀ i ∈ s, Rep w u (f i) (g i) m) :
    Rep w u (∑ i ∈ s, f i) (∑ i ∈ s, g i) (s.card*m) := by
  induction s using Finset.induction_on with
  | empty => simpa using Rep.nat w u 0
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm (s.card*m)]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Rep.zero (h : Rep w u x v m) (hx : x = 0) (hm : m < 2^w) : v = 0 := by
  obtain ⟨p,q,rfl,rfl,h⟩ := h
  rw [sub_eq_zero,Int.ofNat_inj] at hx
  have hp (d) := Gram.recover (2^w) (by positivity) p
    (fun i => (coeff_le p i).trans_lt (by omega)) d
  have hq (d) := Gram.recover (2^w) (by positivity) q
    (fun i => (coeff_le q i).trans_lt (by omega)) d
  have he : p = q := by
    ext d
    rw [← hp,← hq,hx]
  rw [he,sub_self]

theorem Rep.unique (h₁ : Rep w u x v m) (h₂ : Rep w u x t n) (hm : m+n < 2^w) : v = t :=
  sub_eq_zero.mp <| (h₁.sub h₂).zero (sub_self _) hm

end XY.Square.Bands.Factor
