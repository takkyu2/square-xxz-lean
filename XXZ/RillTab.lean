module

public import XXZ.RillEdge

/-!
# Summation of coarse transport over the square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

theorem tab_bound (hh : 0 < d₀) (hc : Transport ψ δ A (4*(d₀*n)) g b)
    (hp : Fits A d₀ n (m+1) k) :
    Cut.mean ψ (fun σ => Whirl.tab m (Pass.ok ψ δ d₀ n (m+1) σ)
      (readout ψ δ d₀ n A g σ) (Whirl.shape k (↑(d₀*n:ℕ)))) ≤
    (m+1:ℝ)*(m*((n:ℝ)^2*b)) + (m+1:ℝ)*(m*((n:ℝ)^2*b)) := by
  unfold Whirl.tab
  rw [Pass.mean_add,← Nat.cast_add_one]
  apply add_le_add
  · apply sum_mean
    intro y hy
    apply sum_mean
    intro x hx
    have he := edge_cost (u₀:=(x,y)) (v₀:=(x+1,y)) hh (R:=m+1) ⟨by dsimp; omega,hy⟩
      ⟨by dsimp; omega,hy⟩ (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩) hc hp
    rwa [show Pass.bias (d₀*n) (x,y) (x+1,y)*Whirl.shape k 1 (x+1,y).2 =
      Whirl.shape k (↑(d₀*n:ℕ)) y by simp only [Pass.bias,Whirl.shape,Nat.cast_add_one]; ring] at he
  apply sum_mean
  intro x hx
  apply sum_mean
  intro y hy
  have he := edge_cost (u₀:=(x,y)) (v₀:=(x,y+1)) hh (R:=m+1) ⟨hx,by dsimp; omega⟩
    ⟨hx,by dsimp; omega⟩ (Or.inl ⟨rfl,Or.inr (Or.inl rfl)⟩) hc hp
  rwa [show Pass.bias (d₀*n) (x,y) (x,y+1) = 0 by simp [Pass.bias],zero_mul] at he

def floor (C : ℝ) (n : ℕ) := 1/(576*(n:ℝ)^2*C)

theorem floor_pos (hc : 0 < C) (hn : 0 < n) : 0 < floor C n := by unfold floor; positivity

theorem algebra (hc : 0 < C) (hn : 0 < n) (ha : 0 ≤ a) (he : Whirl.rim k = m+1)
    (hl : (Cut.len k:ℝ)^2 ≤ 32*
      ((m+1:ℝ)*(m*((n:ℝ)^2*(C*a))) + (m+1:ℝ)*(m*((n:ℝ)^2*(C*a))))) :
    floor C n ≤ a := by
  have hr : 3*(Cut.len k:ℝ) = m+1 := by unfold Whirl.rim at he; exact_mod_cast he
  have hv : 0 < (Cut.len k:ℝ) := by exact_mod_cast Whirl.len_pos k
  rw [floor,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  rw [← hr] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left
    (show (m:ℝ) ≤ 3*(Cut.len k:ℝ) by linarith)
    (show 0 ≤ (Cut.len k:ℝ)*((n:ℝ)^2*(C*a)) by positivity)]

end XY.Square.Rill
