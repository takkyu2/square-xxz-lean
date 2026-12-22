module

public import XXZ.TileStripe

/-!
# Coordinates for nested blocks in a square grid
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}

def loc (o : Point) (n : ℕ) (i : Point) : Point := (o.1+n*i.1,o.2+n*i.2)

def Inside (n : ℕ) (o i : Point) :=
  o.1 ≤ i.1 ∧ i.1 < o.1+n ∧ o.2 ≤ i.2 ∧ i.2 < o.2+n

theorem inside_zero : Inside n 0 i ↔ Grid n i := by simp [Inside,Grid]

theorem Inside.lift (h : Inside n (loc o n i) x) (hi : Grid m i) :
    Inside (n*m) o x := by
  have ha := Nat.mul_le_mul_left n hi.1
  have hb := Nat.mul_le_mul_left n hi.2
  rw [Nat.mul_succ] at ha hb
  simp only [Inside, loc] at *
  omega

theorem Inside.sub (h : Inside (n*m) o x) (hn : 0 < n) :
    ∃ i, Grid m i ∧ Inside n (loc o n i) x := by
  have coord (u v : ℕ) (hu : u ≤ v) (hv : v < u+n*m) :
      ∃ a, a < m ∧ u+n*a ≤ v ∧ v < u+n*a+n := by
    let a := (v-u)/n
    have h₀ : a < m := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.mul_comm]; omega)
    have h₁ := Nat.mod_add_div (v-u) n
    have h₂ := Nat.mod_lt (v-u) hn
    exact ⟨a,h₀,by unfold a; omega,by unfold a; omega⟩
  obtain ⟨a,ha,h₁,h₂⟩ := coord o.1 x.1 h.1 h.2.1
  obtain ⟨c,hc,h₃,h₄⟩ := coord o.2 x.2 h.2.2.1 h.2.2.2
  exact ⟨(a,c),⟨ha,hc⟩,h₁,h₂,h₃,h₄⟩

def Far (n : ℕ) (x y : Point) :=
  x.1+n < y.1 ∨ y.1+n < x.1 ∨ x.2+n < y.2 ∨ y.2+n < x.2

theorem Far.symm (h : Far n x y) : Far n y x := by unfold Far at *; tauto

theorem split_far (h : ¬Near u v) (hx : Inside n (loc o n u) x)
    (hy : Inside n (loc o n v) y) : Far n x y := by
  unfold Near at h
  simp only [Inside,loc] at hx hy
  have gap (a d : ℕ) (hl : a+1 < d) : n*a+n+n ≤ n*d := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left n hl
  unfold Far
  by_contra! hn
  exact h ⟨le_of_not_gt fun he => by have := gap _ _ he; omega,
    le_of_not_gt fun he => by have := gap _ _ he; omega,
    le_of_not_gt fun he => by have := gap _ _ he; omega,
    le_of_not_gt fun he => by have := gap _ _ he; omega⟩

theorem loc_adj (h : Adj 1 u v) (o : Point) (n : ℕ) : Adj n (loc o n u) (loc o n v) := by
  simp only [Adj,loc] at *
  rcases h with ⟨g,h|h|h⟩|⟨g,h|h|h⟩ <;> simp [g,← h,Nat.mul_add,Nat.add_assoc]

theorem align (h : Adj (n*m) u v) (hm : 0 < m) (a d : ℕ) (ha : a < m) (hd : d < m) :
    ∃ i j, Grid m i ∧ Grid m j ∧ (i.1 = a ∨ i.2 = d) ∧ (j.1 = a ∨ j.2 = d) ∧
      Adj n (loc u n i) (loc v n j) := by
  have hm' : m-1 < m := by omega
  have he : n*(m-1)+n = n*m := by rw [← Nat.mul_succ,show (m-1).succ = m by omega]
  rcases h with ⟨g,h|h|h⟩|⟨g,h|h|h⟩
  · exact ⟨(a,d),(a,d),⟨ha,hd⟩,⟨ha,hd⟩,Or.inl rfl,Or.inl rfl,by simp [Adj,loc,h,g]⟩
  · refine ⟨(a,m-1),(a,0),⟨ha,hm'⟩,⟨ha,hm⟩,Or.inl rfl,Or.inl rfl,Or.inl ⟨?_,Or.inr (Or.inl ?_)⟩⟩ <;> simp [loc] <;> omega
  · refine ⟨(a,0),(a,m-1),⟨ha,hm⟩,⟨ha,hm'⟩,Or.inl rfl,Or.inl rfl,Or.inl ⟨?_,Or.inr (Or.inr ?_)⟩⟩ <;> simp [loc] <;> omega
  · exact ⟨(a,d),(a,d),⟨ha,hd⟩,⟨ha,hd⟩,Or.inl rfl,Or.inl rfl,by simp [Adj,loc,h,g]⟩
  · refine ⟨(m-1,d),(0,d),⟨hm',hd⟩,⟨hm,hd⟩,Or.inr rfl,Or.inr rfl,Or.inr ⟨?_,Or.inr (Or.inl ?_)⟩⟩ <;> simp [loc] <;> omega
  · refine ⟨(0,d),(m-1,d),⟨hm,hd⟩,⟨hm',hd⟩,Or.inr rfl,Or.inr rfl,Or.inr ⟨?_,Or.inr (Or.inr ?_)⟩⟩ <;> simp [loc] <;> omega

end XY.Square.Tile
