module

public import XXZ.AimLight

/-!
# Positive summable pins and componentwise deficits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}

structure Marks (X : Type) where
  left : X
  right : X
  point : ℕ → X
  n : ℕ

def weight (k : ℕ) := ((1:ℝ)/2)^k

theorem weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity

def totalWeight (n : ℕ) := 2 + ∑ k ∈ range n, weight k

theorem total_mem (n : ℕ) : totalWeight n ∈ Set.Icc 0 4 := by
  have h₁ : 0 ≤ ∑ k ∈ range n, weight k := sum_nonneg fun _ _ => (weight_pos _).le
  have h₂ : (∑ k ∈ range n, weight k) * ((1:ℝ)/2-1) = weight n - 1 := geom_sum_mul _ _
  unfold totalWeight
  constructor <;> linarith [weight_pos n]

def Marks.stack (P : Marks X) (u : X → ℝ) :=
  (∑ k ∈ range P.n, weight k * u (P.point k)) + (u P.left + u P.right)

variable {P : Marks X} {w₁ w₂ : X → ℝ}

omit [Fintype X] in
theorem Marks.comp (P : Marks X) (h : ∀ x, w₁ x ≤ w₂ x) :
    P.stack w₁ + ((w₂ P.left-w₁ P.left) + (w₂ P.right-w₁ P.right)) ≤ P.stack w₂ := by
  have he := sum_le_sum (s:=range P.n) fun k _ =>
    mul_le_mul_of_nonneg_left (h (P.point k)) (weight_pos k).le
  unfold stack
  linarith

omit [Fintype X] in
theorem Marks.upper (P : Marks X) (h : ∀ x, w₁ x ≤ a) :
    P.stack w₁ ≤ totalWeight P.n * a := by
  have hh := P.comp (w₂:=fun _ => a) h
  unfold stack at hh ⊢
  unfold totalWeight
  rw [add_mul,sum_mul]
  linarith [h P.left,h P.right]

omit [Fintype X] in
theorem Marks.lower (P : Marks X) (hl : a ≤ w₁ P.left) (hr : a ≤ w₁ P.right)
    (h : ∀ k < P.n, a ≤ w₁ (P.point k)) :
    totalWeight P.n * a ≤ P.stack w₁ := by
  have he := sum_le_sum (s:=range P.n) fun k hk =>
    mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) (weight_pos k).le
  unfold totalWeight stack
  rw [add_mul,sum_mul]
  linarith

omit [Fintype X] in
theorem Marks.deficit (P : Marks X) (h : ∀ x, w₁ x ≤ a) (hk : k < P.n) :
    weight k * (a - w₁ (P.point k)) ≤ totalWeight P.n * a - P.stack w₁ := by
  have he := single_le_sum (f:=fun j => weight j * (a-w₁ (P.point j)))
    (fun j _ => mul_nonneg (weight_pos j).le (sub_nonneg.mpr (h _))) (mem_range.mpr hk)
  simp only [mul_sub,sum_sub_distrib] at he
  unfold totalWeight stack
  rw [add_mul,sum_mul]
  linarith [h P.left,h P.right]

end XY.Square.Aim
