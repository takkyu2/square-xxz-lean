module

public import XXZ.PrismSegments

/-!
# Grouping all pieces of the polynomial in a spatial moment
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

open Spins

def tidy (l : Terms) :=
  ((arrange 16 l).foldr splice []).filter (fun a => a.2 != 0)

theorem tidy_eq (l : Terms) (f : ℕ → ℝ) : suma (tidy l) f = suma l f := by
  have hf (r : Terms) : suma (r.filter fun a => a.2 != 0) f = suma r f := by
    induction r with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a.2 = 0
      · simp only [List.filter_cons,h,bne_self_eq_false,Bool.false_eq_true,ite_false,ih]
        simp [suma,h]
      · simp only [List.filter_cons,bne_iff_ne,ite_eq_left h,suma,total_cons] at ih ⊢
        rw [ih]
  have hs (a : ℕ × ℤ) (r : Terms) :
      suma (splice a r) f = (a.2:ℝ) * f a.1 + suma r f := by
    cases r with
    | nil => rfl
    | cons b r =>
      simp only [splice,cond_eq_ite,Nat.beq_eq]
      split
      · rename_i h; simp only [suma,total_cons,h,Int.cast_add,add_mul,add_assoc]
      · rfl
  have hm (r : Terms) : suma (r.foldr splice []) f = suma r f := by
    induction r with
    | nil => rfl
    | cons a r ih => rw [List.foldr_cons,hs,ih]; rfl
  rw [tidy,hf,hm]
  exact ((arrange_perm 16 l).map _).sum_eq



theorem Compiled.group {D : Index} {l r z z' : Terms} (a : Compiled D l r z)
    (h : (tidy z == z') = true) : Compiled D l r z' := by
  filter_upwards [a] with w hw d
  rw [← beq_iff_eq.mp h,tidy_eq,hw]

def MBound (l : Terms) : Prop :=
  ∀ x ∈ l, exponent x.1 ≤ 5

theorem check_bound (l : Terms) (h : l.all fun x => Nat.ble (exponent x.1) 5) :
    MBound l := by simpa only [MBound,List.all_eq_true,Nat.ble_eq] using h

end XY.Square.Dots.Prism
