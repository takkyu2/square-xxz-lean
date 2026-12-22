module

public import XXZ.TetherSize

/-!
# Majorants for real products and commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}
variable {i j v w : Site L} {σ τ : Config (Site L)} {z : Parameters}
variable {A B D E F G : Rop L}

def Bound (A : Rop L) (n : ℕ) (a : ℝ) := ∃ B, Size B n a ∧ ∀ i j, |A i j| ≤ B i j

theorem Size.abs (h : Size A n a) : Bound A n a :=
  ⟨A,h,fun i j => (abs_of_nonneg (h.nn i j)).le⟩

theorem Bound.upper (h : Bound A n a) : ∃ B, Size B n a ∧ Below A B := by
  obtain ⟨B,hb,he⟩ := h
  exact ⟨B,hb,fun i j => (le_abs_self _).trans (he i j)⟩

theorem Bound.mono (h : Bound A n a) (hm : n ≤ m) (hx : a ≤ x) : Bound A m x := by
  obtain ⟨B,hb,he⟩ := h
  exact ⟨B,hb.mono hm hx,he⟩

theorem Bound.add (h : Bound A n a) (g : Bound B n b) : Bound (A+B) n (a+b) := by
  obtain ⟨D,hd,h₁⟩ := h
  obtain ⟨E,he,h₂⟩ := g
  exact ⟨D+E,hd.add he,fun i j => (abs_add_le ..).trans (add_le_add (h₁ i j) (h₂ i j))⟩

theorem Bound.neg (h : Bound A n a) : Bound (-A) n a := by
  obtain ⟨B,hb,he⟩ := h
  exact ⟨B,hb,fun i j => by rw [Matrix.neg_apply,abs_neg]; exact he i j⟩

theorem Bound.scale (h : Bound A n a) (x : ℝ) : Bound (x • A) n (|x| * a) := by
  obtain ⟨B,hb,he⟩ := h
  refine ⟨_,hb.smul (abs_nonneg x),fun i j => ?_⟩
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (he i j) (abs_nonneg x)

theorem Bound.mul (h : Bound A n a) (g : Bound B m b) : Bound (A*B) (n+m) (a*b) := by
  obtain ⟨D,hd,h₁⟩ := h
  obtain ⟨E,he,h₂⟩ := g
  refine ⟨_,hd.mul he,fun i j => ?_⟩
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h₁ i k) (h₂ k j) (abs_nonneg _) (hd.nn i k)

theorem Bound.comm (h : Bound A n a) (g : Bound B m b) :
    Bound (Perron.bracket A B) (n+m) (2*a*b) := by
  rw [Perron.bracket,sub_eq_add_neg,show 2*a*b=a*b+b*a by ring]
  apply (h.mul g).add
  rw [add_comm n m]
  exact (g.mul h).neg

theorem size_zero (L n : ℕ) : Size (0 : Rop L) n 0 := by
  refine ⟨le_rfl,fun _ _ => le_rfl,fun hl hr hh => ?_⟩
  simp [avg]

theorem bound_sum {I : Type} (S : Finset I) (f : I → Rop L) (h : ∀ i, Bound (f i) n a) :
    Bound (∑ i ∈ S, f i) n (S.card*a) := by
  induction S using Finset.induction_on with
  | empty => simpa using (size_zero L n).abs
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm _ a]
    exact (h i).add ih

end XY.Square.Tether
