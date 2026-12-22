module

public import XXZ.PrismSupport

/-!
# Univariate Pauli monomials and a lossless binary key
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

def basis (u : Mask) := u.1 < 2^1024 ∧ u.2 < 2^1024

theorem basis_product {u v : Mask} (hu : basis u) (hv : basis v) : basis (product u v) :=
  ⟨Nat.xor_lt_two_pow hu.1 hv.1,Nat.xor_lt_two_pow hu.2 hv.2⟩

theorem single_basis (hi : x < 1024) (a) : basis (singleBit x a) := by
  have he : Nat.shiftLeft 1 x = 2^x := by change (1:ℕ) <<< x = _; rw [Nat.shiftLeft_eq,one_mul]
  have hh : 2^x < (2:ℕ)^1024 := Nat.pow_lt_pow_right (by decide) hi
  cases a <;> simp only [basis,singleBit,he,hh,true_and,and_true] <;> decide

def unitKey (k : ℕ) (u : Mask) :=
  Nat.add u.1 (Nat.shiftLeft (Nat.add u.2 (Nat.shiftLeft k 1024)) 1024)

def both (x : ℕ) : Mask := (Nat.land x (2^1024-1),Nat.land (Nat.shiftRight x 1024) (2^1024-1))
def degree (x : ℕ) := Nat.shiftRight x 2048

theorem both_basis (x) : basis (both x) := by
  have he (x : ℕ) : Nat.land x (2^1024-1) < 2^1024 :=
    Nat.and_le_right.trans_lt (by decide)
  exact ⟨he _,he _⟩

theorem key_left {a b : ℕ} (ha : a < 2^1024) :
    (a + (b <<< 1024)) &&& (2^1024-1) = a ∧
    (a + (b <<< 1024)) >>> 1024 = b := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_right _ _ (show 0 < (2:ℕ)^1024 by decide),Nat.div_eq_of_lt ha,zero_add]
  exact ⟨rfl,rfl⟩

theorem key_left' {u : Mask} (hu : basis u) (k : ℕ) :
    both (unitKey k u) = u ∧ degree (unitKey k u) = k := by
  let v := u.2 + (k <<< 1024)
  have ht := key_left (b:=v) hu.1
  have hh := key_left (b:=k) hu.2
  constructor
  · refine Prod.ext ht.1 ?_
    change ((u.1 + (v <<< 1024)) >>> 1024) &&& (2^1024-1) = _
    rw [ht.2]
    exact hh.1
  change (u.1 + (v <<< 1024)) >>> (1024+1024) = _
  rw [Nat.shiftRight_add,ht.2]
  exact hh.2

def elem (w : World) (p : ℕ → Cell) (d : ℝ) (k : ℕ) :=
  (d:ℂ)^degree k • string w p (both k)

theorem elem_value (w p d k) {u} (hu : basis u) :
    elem w p d (unitKey k u) = (d:ℂ)^k • string w p u := by
  rw [elem,(key_left' hu k).1,(key_left' hu k).2]

def rowOp (w p d) (v : Spins.Terms) := lin v (elem w p d)

theorem row_append (w p d) (a b) :
    rowOp w p d (a++b) = rowOp w p d a + rowOp w p d b := total_append ..

theorem clean (w p d) (v) : rowOp w p d (Spins.clean v) = rowOp w p d v :=
  Spins.clean_eq _ _

end XY.Square.Dots.Prism
