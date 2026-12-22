module

public import XXZ.ColorValues

/-!
# Using both entries of every Gram coefficient in the residual polynomial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D E : Index} {c e : ℤ} {A : Test} {l r z : Terms} {q : Bool} {k : ℕ}

open Atlas hiding Terms

variable {P Q : Pages} {s : Slice} {f : ℕ → ℝ}

def columns (g : ℕ → ℤ) : Sheet := fun i j => g (Nat.add (Nat.mul 2 i) j)

theorem account_series (a b : ℕ) (h : 512*a=2*b) (g : ℕ → ℤ) (f : ℕ → ℝ) :
    suma (SpinForm.account g a) f = series (columns g) b 2 f := by
  let v := fun i => (g i:ℝ) * f (SpinForm.slot i)
  calc
    _ = ∑ i ∈ range (512*a), v i := by
      rw [repeated,suma,SpinForm.account,total_flat,total_range]
      refine sum_congr rfl fun k _ => ?_
      rw [SpinForm.subaccount,total_map,total_range]
    _ = _ := by
      rw [h,repeated,series]
      refine sum_congr rfl fun u _ => sum_congr rfl fun j hj => ?_
      have hs : SpinForm.slot (2*u+j) = idx j u := by
        change idx ((2*u+j) &&& (2^1-1)) ((2*u+j) >>> 1) = _
        rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
        have := mem_range.mp hj
        norm_num
        congr 1 <;> omega
      rw [show v (2*u+j) = (g (2*u+j):ℝ)*f (SpinForm.slot (2*u+j)) from rfl,hs]
      rfl

theorem gram_normalized (g) (h : 512*n=2*(64*m)) :
    normalized m (SpinForm.account g n) (sections (columns g) 2) := by
  intro f
  rw [account_series n (64*m) h]
  exact read_sections _ m _ _ (by decide)

def transposed (P Q R : Pages) :=
  Atlas.join (Atlas.times (-3375) P)
    (Atlas.join (Atlas.times (-3375 * 2^50) Q) (Atlas.times (-3375 * 2^52) R))

theorem discount_ok {cs : List Comparison} {R}
    (hg : normalized m l P) (hb : normalized m z Q) (hc : normalized m (chargesAt q cs) R) :
    normalized m (discount q cs l z) (transposed P Q R) :=
  (hg.mul _).add ((hb.mul _).add (hc.mul _))

def charged (P Q R : Pages) :=
  Atlas.join (Atlas.times 72 P) (Atlas.join (Atlas.times 1000 Q) R)

theorem debited_ok {j : List Item} {R}
    (h : normalized m (A.directed j) P) (u : normalized m l Q) (v : normalized m r R) :
    normalized m (debited j A l r) (charged P Q R) :=
  (h.mul _).add ((u.mul _).add v)

end XY.Square.Dots.Prism
