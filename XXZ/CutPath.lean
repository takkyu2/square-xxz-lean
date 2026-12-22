module

public import XXZ.TileLong

/-!
# Radial splitting of arbitrary discrete paths in the dual square lattice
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

def radius (x y : Point) :=
  max (max (x.1-y.1) (y.1-x.1)) (max (x.2-y.2) (y.2-x.2))

theorem radius_le (x y : Point) (n : ℕ) : radius x y ≤ n ↔
    (x.1 ≤ n + y.1 ∧ y.1 ≤ n + x.1) ∧ (x.2 ≤ n+y.2 ∧ y.2 ≤ n+x.2) := by
  simp only [radius,max_le_iff,tsub_le_iff_right]

theorem tri (x y z : Point) : radius x z ≤ radius x y + radius y z := by
  have := (radius_le x y _).mp le_rfl
  have := (radius_le y z _).mp le_rfl
  rw [radius_le]
  omega

@[simp] theorem diagonal (x : Point) : radius x x = 0 := by simp [radius]

theorem flip (x y : Point) : radius x y = radius y x := by simp only [radius,max_comm (x.1-y.1),max_comm (x.2-y.2)]

def around (u : Point) (n : ℕ) :=
  (Icc (u.1-n) (u.1+n)) ×ˢ (Icc (u.2-n) (u.2+n))

theorem inside : x ∈ around u n ↔ radius u x ≤ n := by
  simp only [around,mem_product,mem_Icc,radius_le]
  omega

theorem size (u : Point) (n : ℕ) : (around u n).card ≤ (2*n+1)^2 := by
  rw [around,card_product,Nat.card_Icc,Nat.card_Icc,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

def toll (P : Point → Prop) (x : Point) : ℕ :=
  if ∀ i ∈ around x 1, P i then 1 else 0

theorem max_toll (P : Point → Prop) (x : Point) : toll P x ≤ 1 := by
  unfold toll; split <;> omega

inductive Travel (P : Point → Prop) : Point → Point → ℕ → Prop
  | rest (x : Point) : Travel P x x 0
  | move {x y z : Point} {n : ℕ} :
    radius x y ≤ 1 → Travel P y z n → Travel P x z (toll P x + n)

theorem Travel.add (h : Travel P x y n) (g : Travel P y z m) : Travel P x z (n+m) := by
  induction h with
  | rest => simpa using g
  | move h _ ih => rw [Nat.add_assoc]; exact .move h (ih g)

theorem Travel.cut (h : Travel P x y n) (hx : radius o x ≤ m) (hy : m ≤ radius o y) :
    ∃ z a b, radius o z = m ∧ Travel P x z a ∧ Travel P z y b ∧ a+b = n := by
  induction h with
  | rest x => exact ⟨x,0,0,by omega,.rest _,.rest _,rfl⟩
  | @move x y z n he hh ih =>
    by_cases ht : radius o x = m
    · exact ⟨x,0,_,ht,.rest _,.move he hh,by omega⟩
    obtain ⟨w,a,b,h₁,h₂,h₃,h₄⟩ := ih (by have := tri o x y; omega) hy
    exact ⟨w,_,_,h₁,.move he h₂,h₃,by omega⟩

theorem Travel.rings {f : ℕ → ℕ} (h : Travel P o y n) (hy : k*m ≤ radius o y)
    (hl : ∀ i < k, ∀ u v a, radius o u = i*m → m ≤ radius u v → Travel P u v a → f i ≤ a) :
    ∑ i ∈ range k, f i ≤ n := by
  induction k generalizing n y with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at hy
    obtain ⟨w,a,b,hw,h₁,h₂,h₃⟩ := h.cut (o:=o) (m:=k*m) (by simp) (by omega)
    rw [sum_range_succ,← h₃]
    exact Nat.add_le_add (ih h₁ hw.ge (fun i hi => hl i (by omega)))
      (hl k (by omega) w y b hw (by have := tri o w y; omega) h₂)

end XY.Square.Cut
