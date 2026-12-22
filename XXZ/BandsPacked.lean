module

public import XXZ.BandsCarry

/-!
# Real interpretations of packed signed coefficients and an unsigned remainder
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Factor

open Finset SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {w m n k : ℕ} {a b x y : ℤ} {u v t r s : ℝ}

def unpackAt (w n a z : ℕ) (u : ℝ) :=
  ∑ i ∈ range n, (scalar w a z i:ℝ)*u^i

theorem rep_packed {d z l : ℕ} (hw : 0 < w) (hz : z < 2^(w*n))
    (ha : l ≤ 2^d) (hd : ∀ i < n, digit w z i < 2^d) (u : ℝ) :
    Rep w u (linear w n l z) (unpackAt w n l z u) (n*2^d) := by
  rw [encode hw hz,form,unpackAt]
  have hm (i : ℕ) (hi : i ∈ range n) :
      Rep w u (scalar w l z i * 2^(w*i)) ((scalar w l z i:ℝ)*u^i) (2^d) := by
    have hh := hd i (mem_range.mp hi)
    rw [pow_mul]
    apply ((Rep.value w u _).mul ((Rep.var w u).pow i)).relax
    rw [one_pow,mul_one]
    unfold scalar
    omega
  simpa only [card_range] using Rep.sum hm

def factor (z : ℕ) := linear 208 8 (2^95) (enlarge 96 208 8 3 z)

theorem rep_factor (z : ℕ) (u : ℝ) :
    ∃ v, Rep 208 u (factor z) v (8*2^96) := by
  unfold factor
  refine ⟨_,rep_packed (by decide) (enlarge_bound ..) (by decide : 2^95 ≤ 2^96) ?_ u⟩
  intro i hi
  rw [enlarge_digit (by decide) (by decide) hi,digit]
  exact Nat.mod_lt _ (by positivity)

def clip (d w n z : ℕ) := (packedLanes d w n 0 z).forward
def noBorrow (d w n : ℕ) (x : ℤ) : Bool := (clip d w n x.toNat:ℤ) == x

theorem Rep.positive {d : ℕ} (h : Rep w u x v m) (hu : 0 ≤ u) (hw : 0 < w) (hd : d ≤ w)
    (hm : m+n*2^d < 2^w) (hx : noBorrow d w n x) : 0 ≤ v := by
  have hh : clip d w n x.toNat < 2^(w*n) := by
    simp only [clip,packedLanes,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (by positivity)
  have ht := rep_packed hw hh (Nat.zero_le (2^d)) (fun i hi => fwd_bound hd hi 0 x.toNat) u
  simp only [linear,Nat.cast_zero,zero_mul,sub_zero] at ht
  rw [show (clip d w n x.toNat:ℤ) = x from eq_of_beq hx] at ht
  rw [h.unique ht hm,unpackAt]
  refine sum_nonneg fun i _ => mul_nonneg ?_ (pow_nonneg hu _)
  simp only [scalar,Nat.cast_zero,sub_zero,Int.cast_natCast]
  positivity

end XY.Square.Bands.Factor
