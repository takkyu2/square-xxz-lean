module

public import XXZ.ColorOrder

/-!
# Linear corrections in the anisotropy and the longitudinal energy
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

variable {D : Index} {x y : ℕ} {v : List ℕ} {s : Plan} {l r : Terms}

def chargesAt (q : Bool) (cs : List Comparison) : Terms :=
  cs.flatMap fun c => c.part q

theorem chargesAt_ok {q : Bool} {cs : List Comparison}
    (h : cs.all fun c => c.obeys D) (hq : mainAxis q w.t w.K) (d) :
    0 ≤ suma (chargesAt q cs) (mon D w d) := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [chargesAt,List.flatMap_cons,plus_sum]
    exact add_nonneg (Comparison.good h.1 hq d) (ih h.2)

def elevate (v : Terms) := v.map fun c => (Nat.add c.1 1048576,c.2)

theorem raise_key (D w d j) :
    mon D w d (Nat.add j 1048576) = d * mon D w d j := by
  have h : idOf (Nat.add j 1048576) = idOf j := by
    change (j+2^20) &&& (2^20-1) = j &&& (2^20-1)
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod_right]
  have e : exponent (Nat.add j 1048576) = exponent j + 1 := by
    change ((j+2^20) >>> 20) = j >>> 20 + 1
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.add_div_right _ (by decide)]
  rw [mon,mon,h,e,pow_succ']
  ring

theorem elevate_sum (D w d v) :
    suma (elevate v) (mon D w d) = d * suma v (mon D w d) := by
  rw [suma,suma,elevate,total_map,← total_mul]
  exact total_eq fun a _ => by dsimp; rw [raise_key]; ring

def bend (v : Terms) := v ++ prod (-1) (elevate v)

theorem bend_sum (D w d l) :
    suma (bend l) (mon D w d) = (1-d)*suma l (mon D w d) := by
  rw [bend,plus_sum,prod_sum,elevate_sum]
  push_cast
  ring

def first (D : Index) (x : ℕ) :=
  decide (place home (label (D (idOf x))) = [(0,.z),(step false,.z)] ∨
    place home (label (D (idOf x))) = [(0,.z),(step true,.z)])

theorem first_value (h : first D x) (w : World) :
    face D w (idOf x) = -4*zBond w := by
  rw [face,read]
  have he (b) : (ev w.ψ (run w [(0,.z),(step b,.z)])).re = -4*zBond w := by
    simpa only [run,mul_one,ink,point,project_zero,zero_add,zz] using nearest_z w 0 b
  rcases of_decide_eq_true h with h|h
  · rw [h,he]
  rw [h,he]

def firstTerm (x : ℕ) (e : ℤ) : Terms := [(idx 0 (idOf x),-e)]

theorem firstTerm_ok (h : first D x) (e w d) :
    suma (firstTerm x e) (mon D w d) = 4*e*zBond w := by
  simp only [firstTerm,suma,total_cons,total_nil,add_zero,at_idx,first_value h,Int.cast_neg,pow_zero]
  ring

end XY.Square.Dots.Prism
