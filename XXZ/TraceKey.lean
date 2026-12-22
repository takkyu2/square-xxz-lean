module

public import XXZ.DotsSparse

/-!
# An exact operator test for integer relations among Pauli monomials
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

def key (a : Dots.Product) : Dots.Product × ℤ :=
  let b := normal a.2
  let k := Nat.add a.1 b.1
  ((k%2,b.2),bif Nat.ble (k%4) 1 then 1 else -1)

theorem unit_reduce (k : ℕ) :
    Complex.I^k = ((bif Nat.ble (k%4) 1 then 1 else -1 : ℤ):ℂ) * Complex.I^(k%2) := by
  have hu : Complex.I ^ 4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num
  have he : Complex.I^k = Complex.I^(k%4) := by
    conv_lhs => rw [← Nat.mod_add_div k 4,pow_add,pow_mul,hu,one_pow,mul_one]
  rw [he,show k%2 = (k%4)%2 by omega]
  have h : k % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases k % 4 <;> norm_num [pow_succ,cond_eq_ite]

variable {p : ℕ → Cell} {α : Type}

theorem key_reduce (hp : Function.Injective p) (a : Dots.Product) :
    ∀ᶠ w in large, unitOp w p a = ((key a).2:ℂ) • unitOp w p (key a).1 := by
  filter_upwards [Dots.normalize hp a.2] with w hw
  simp only [key,unitOp,Nat.add_eq,hw,smul_smul,← pow_add]
  rw [unit_reduce]

theorem lin_combine [BEq α] [LawfulBEq α] (l : Lin α) (a : α × ℤ) (f : α → Op (Site w.L)) :
    lin (combine a l) f = (a.2:ℂ) • f a.1 + lin l f := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [combine,cond_eq_ite,beq_iff_eq]
    split
    · rename_i h
      simp only [lin,total_cons,h,Int.cast_add,add_smul,add_assoc]
    · simp only [lin,total_cons] at ih ⊢; rw [ih,add_left_comm]

def addTerms (k : ℤ) : Poly → Lin Dots.Product → Lin Dots.Product
  | [], l => l
  | a::u, l => let z := key a; combine (z.1,k*z.2) (addTerms k u l)

theorem terms_eq (hp : Function.Injective p) (k : ℤ) (u l) :
    ∀ᶠ w in large, lin (addTerms k u l) (unitOp w p) =
      (k:ℂ) • evaluate w p u + lin l (unitOp w p) := by
  induction u with
  | nil => simp [addTerms,evaluate]
  | cons a u ih =>
    filter_upwards [ih,key_reduce hp a] with w hw h'
    rw [addTerms,lin_combine (w:=w),hw,evaluate,evaluate,total_cons,h',smul_add,smul_smul,
      Int.cast_mul,add_assoc]

def contract : Lin Poly → Lin Dots.Product
  | [] => []
  | a::l => addTerms a.2 a.1 (contract l)

theorem contract_eq (hp : Function.Injective p) (l) :
    ∀ᶠ w in large, lin (contract l) (unitOp w p) = lin l (evaluate w p) := by
  induction l with
  | nil => simp [contract,lin]
  | cons a l ih =>
    filter_upwards [ih,terms_eq hp a.2 a.1 (contract l)] with w hw h'
    rw [contract,h',hw]
    rfl

def vanishes (l : Lin Poly) := (contract l).all fun a => a.2 == 0

theorem zero_test {l} (hv : vanishes l) (hp : Function.Injective p) :
    ∀ᶠ w in large, lin l (evaluate w p) = 0 := by
  filter_upwards [contract_eq hp l] with w hw
  rw [← hw]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  rw [eq_of_beq (List.all_eq_true.mp hv _ ha),Int.cast_zero,zero_smul]

end XY.Square.Bands.Spins
