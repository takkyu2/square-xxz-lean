module

public import XXZ.PassEdge

/-!
# An expectation bound for the full discrete flux test, including its two ends
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder
open XY.Square.Tile

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}

theorem mean_add (u : Wave X) (f g : Config X → ℝ) :
    Cut.mean u (fun σ => f σ + g σ) = Cut.mean u f + Cut.mean u g := by
  simp only [Cut.mean,mul_add,sum_add_distrib]

theorem mean_sum {I : Type} (u : Wave X) (U : Finset I) (f : Config X → I → ℝ) :
    Cut.mean u (fun σ => ∑ x ∈ U, f σ x) = ∑ x ∈ U, Cut.mean u (fun σ => f σ x) := by
  simp only [Cut.mean,mul_sum]
  rw [sum_comm]

theorem sum_mean (f : Config X → ℕ → ℝ)
    (h : ∀ i, i < m → Cut.mean u (fun σ => f σ i) ≤ a) :
    Cut.mean u (fun σ => ∑ i ∈ range m, f σ i) ≤ m*a := by
  rw [mean_sum]
  apply (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]

theorem bill_bound (hd : 0 < δ) (ha : 0 ≤ a) (hu : mass ψ = 1) (hh : 0 < d₀)
    (hf : ∀ x, debit ψ g (flipPerm x) ≤ a^2)
    (hc : LocalCost ψ δ (4*(d₀*n)) g b) (m : ℕ) :
    Cut.mean ψ (fun σ => Cut.bill m (ok ψ δ d₀ n (m+1) σ)
      (probe ψ δ d₀ n g σ) (d₀*n:ℕ)) ≤
    (m+1:ℝ)*(m*((n:ℝ)^2*b)+n*(Real.sqrt δ⁻¹*a+↑(d₀*n:ℕ))+n*(Real.sqrt δ⁻¹*a+↑(d₀*n:ℕ))) +
      (m+1:ℝ)*(m*((n:ℝ)^2*b)) := by
  unfold Cut.bill
  rw [mean_add,← Nat.cast_add_one]
  apply add_le_add
  · apply sum_mean
    intro y hy
    rw [mean_add,mean_add]
    refine add_le_add (add_le_add (sum_mean _ ?_) (end_cost hd ha hu hf ⟨by omega,hy⟩ _ _))
      (end_cost hd ha hu hf ⟨by omega,hy⟩ _ _)
    intro x hx
    have he := edge_cost (u₀:=(x,y)) (v₀:=(x+1,y)) hh (R:=m+1) ⟨by dsimp; omega,hy⟩
      ⟨by dsimp; omega,hy⟩ (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩) hc
    rwa [show bias (d₀*n) (x,y) (x+1,y) = ↑(d₀*n:ℕ) by simp [bias]; ring] at he
  apply sum_mean
  intro x hx
  apply sum_mean
  intro y hy
  have he := edge_cost (u₀:=(x,y)) (v₀:=(x,y+1)) hh (R:=m+1) ⟨hx,by dsimp; omega⟩
    ⟨hx,by dsimp; omega⟩ (Or.inl ⟨rfl,Or.inr (Or.inl rfl)⟩) hc
  rwa [show bias (d₀*n) (x,y) (x,y+1) = 0 by simp [bias]] at he

end XY.Square.Pass
