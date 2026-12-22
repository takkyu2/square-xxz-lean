module

public import XXZ.CutFlux

/-!
# Summation by parts and the projected cost identity for a uniform vector potential
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cut

open Finset XY.Square.Tile SwapTail

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}

theorem parts (n : ℕ) (a f : ℕ → ℝ) :
    ∑ x ∈ range (n+1), f x*(a (x+1)-a x) =
      (∑ x ∈ range n, a (x+1)*(f x-f (x+1))) + a (n+1)*f n - a 0*f 0 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ _ n]
    ring

variable {B₀ : ℝ}

def alongX (P : Point → Prop) (j : ℕ) (B₀ : ℝ) (f : Point → ℝ) (x y : ℕ) :=
  east P j (x+1) y*(B₀ + f (x,y) - f (x+1,y))

def alongY (P : Point → Prop) (j : ℕ) (f : Point → ℝ) (x y : ℕ) :=
  north P j x (y+1)*(f (x,y) - f (x,y+1))

theorem balance (h : OpenCut P j) (he : len j = n+1) (B₀ : ℝ) (f : Point → ℝ) :
    (∑ y ∈ range (n+1), ((∑ x ∈ range n, alongX P j B₀ f x y) +
      east P j (n+1) y*f (n,y) - east P j 0 y*f (0,y))) +
      (∑ x ∈ range (n+1), ∑ y ∈ range n, alongY P j f x y) =
    (n:ℝ)*quota j*B₀ := by
  have hx (y : ℕ) :
      (∑ x ∈ range n, alongX P j B₀ f x y) +
        east P j (n+1) y*f (n,y) - east P j 0 y*f (0,y) =
      (∑ x ∈ range n, east P j (x+1) y*B₀) +
        ∑ x ∈ range (n+1), f (x,y)*(east P j (x+1) y - east P j x y) := by
    rw [parts n (fun x => east P j x y) (fun x => f (x,y))]
    simp only [alongX,add_sub_assoc,mul_add,sum_add_distrib,add_assoc]
  have hy (x : ℕ) (hx : x ∈ range (n+1)) :
      (∑ y ∈ range n, alongY P j f x y) =
        ∑ y ∈ range (n+1), f (x,y)*(north P j x (y+1)-north P j x y) := by
    have hs := sides h (show x < len j by rw [he]; exact mem_range.mp hx)
    rw [he] at hs
    rw [parts n (north P j x) (fun y => f (x,y)),hs.1,hs.2,zero_mul,zero_mul,add_zero,sub_zero]
    rfl
  rw [sum_congr rfl (fun y _ => hx y),sum_add_distrib,sum_congr rfl hy,add_assoc]
  have hu : (∑ y ∈ range (n+1), ∑ x ∈ range n, east P j (x+1) y*B₀) =
      (n:ℝ)*quota j*B₀ := by
    rw [sum_comm]
    have hc (x : ℕ) (hx : x ∈ range n) : ∑ y ∈ range (n+1), east P j (x+1) y*B₀ =
        (quota j:ℝ)*B₀ := by
      rw [← sum_mul,← he,column h (by rw [he]; have := mem_range.mp hx; omega)]
    rw [sum_congr rfl hc,sum_const,card_range,nsmul_eq_mul,mul_assoc]
  rw [hu,add_eq_left,sum_comm]
  simp only [← sum_add_distrib,← mul_add,divergence,mul_zero,sum_const_zero]

end XY.Square.Cut
