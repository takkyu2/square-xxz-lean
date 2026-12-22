module

public import XXZ.FrostTemporal

/-!
# Degree-four bound for a time difference of a staggered field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

def reading (ho : 2 ∣ L+3) (x : Site L) (σ : Config (Site L)) :=
  Facet.val (Crown.dye ho σ x)

def field (ho : 2 ∣ L+3) (b : Site L → ℝ) : Field (Site L) :=
  fun σ => ∑ x, b x * reading ho x σ

def charge (b : Site L → ℝ) (e : Edge L) := 2*|b e.1| + 2*|b (tip e)|

theorem read_abs (ho : 2 ∣ L+3) (x : Site L) (σ : Config (Site L)) : |reading ho x σ| = 1 := by
  unfold reading Facet.val
  split <;> simp

theorem field_change (ho : 2 ∣ L+3) (b : Site L → ℝ) (e : Edge L) (σ : Config (Site L))
    (h : e ∉ walls σ) :
    |field ho b σ - field ho b (switch e σ)| ≤ charge b e := by
  let f (x : Site L) := b x * reading ho x σ - b x * reading ho x (switch e σ)
  have hb (x : Site L) : |f x| ≤ 2*|b x| := by
    unfold f
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,read_abs,read_abs]
    linarith
  have hn : e.1 ≠ tip e := neighbor_ne _ _ _
  have he : field ho b σ - field ho b (switch e σ) = f e.1 + f (tip e) := by
    rw [field,field,← sum_sub_distrib]
    have hu : ∑ x, f x = ∑ x ∈ ({e.1,tip e} : Finset (Site L)), f x := by
      symm
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      have hne : ¬incident e x := by simpa [incident] using hx
      simp only [f,reading,Crown.dye,switch_at h,ite_eq_right hne,sub_self]
    rw [sum_insert (by simp [hn]),sum_singleton] at hu
    exact hu
  rw [he]
  exact (abs_add_le ..).trans (add_le_add (hb _) (hb _))

theorem cost_sum (b : Site L → ℝ) :
    ∑ e, charge b e ^ 2 ≤ 32 * ∑ x, (b x)^2 := by
  calc
    _ ≤ ∑ e : Edge L, (8*(b e.1)^2 + 8*(b (tip e))^2) := by
      refine sum_le_sum fun e _ => ?_
      unfold charge
      nlinarith [sq_nonneg (|b e.1|-|b (tip e)|),sq_abs (b e.1),sq_abs (b (tip e))]
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      have he (d : Bool) :
          ∑ x : Site L, (8*(b x)^2 + 8*(b (tip (x,d)))^2) = 16 * ∑ x, (b x)^2 := by
        have hh := Equiv.sum_comp (Equiv.addRight (project L (step d))) (fun x => b x^2)
        rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        change 8 * _ + 8 * (∑ x : Site L, b (x + project L (step d))^2) = _
        rw [show ∑ x : Site L, b (x + project L (step d))^2 = _ from hh]
        ring
      simp only [he,Fintype.sum_bool]
      ring

end XY.Square.Frost
