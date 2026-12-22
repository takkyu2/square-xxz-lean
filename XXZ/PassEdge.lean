module

public import XXZ.PassMean

/-!
# From microscopic tests to the unweighted nearest-neighbor costs on the coarse grid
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

def bias (B : ℕ) (u v : Point) : ℝ := (B:ℝ)*v.1 - (B:ℝ)*u.1

theorem offset {l : ℕ} (hd : 0 < d₀) (hk : k < n) (hl : l < n) (hv : Adj 1 u₀ v₀) :
    count (cell (tap d₀ n v₀ l) - cell (tap d₀ n u₀ k)) ≤ 4*(d₀*n) := by
  have h₁ := tap_inside (i:=u₀) hd hk
  have h₂ := tap_inside (i:=v₀) hd hl
  simp only [Inside,loc,Prod.fst_zero,Prod.snd_zero,zero_add] at h₁ h₂
  simp only [count,cell,Prod.fst_sub,Prod.snd_sub]
  rcases hv with ⟨h,h'|h'|h'⟩|⟨h,h'|h'|h'⟩ <;>
    simp only [← h,← h',Nat.mul_add,Nat.mul_one] at h₁ h₂ <;> omega

theorem edge_cost (hd : 0 < d₀) (hi : Tile.Grid R u₀) (hj : Tile.Grid R v₀)
    (hv : Adj 1 u₀ v₀) (hc : LocalCost ψ δ (4*(d₀*n)) g b) :
    Cut.mean ψ (fun σ => Cut.edge (ok ψ δ d₀ n R σ) (probe ψ δ d₀ n g σ)
      (bias (d₀*n) u₀ v₀) u₀ v₀) ≤ (n:ℝ)^2*b := by
  let F := range n ×ˢ range n
  let P := fun σ => ok ψ δ d₀ n R σ u₀ ∧ ok ψ δ d₀ n R σ v₀
  let J := fun σ => (select ψ δ d₀ n σ u₀,select ψ δ d₀ n σ v₀)
  have he : (F.card:ℝ) = (n:ℝ)^2 := by rw [card_product,card_range,Nat.cast_mul,sq]
  rw [← he]
  apply partition F J P
  · exact fun _ h => mem_product.mpr
      ⟨mem_range.mpr (picked hi h.1).1,mem_range.mpr (picked hj h.2).1⟩
  · exact fun _ h => ite_eq_right h
  rintro ⟨k,l⟩ hkl T hT
  obtain ⟨hk,hl⟩ := mem_product.mp hkl
  let w := cell (tap d₀ n v₀ l) - cell (tap d₀ n u₀ k)
  let x := site L d₀ n u₀ k
  have hy : x+project L w = site L d₀ n v₀ l := by
    unfold x site atSite w
    rw [← project_add,add_sub_cancel]
  have hu (σ) (hσ : σ ∈ T) : select ψ δ d₀ n σ u₀ = k ∧ select ψ δ d₀ n σ v₀ = l :=
    Prod.mk.inj (hT σ hσ).2
  apply le_trans _ (hc x w (offset hd (mem_range.mp hk) (mem_range.mp hl) hv) T (by
    intro σ hσ
    have hf := (picked hi (hT σ hσ).1.1).2
    have hh := (picked hj (hT σ hσ).1.2).2
    rw [(hu σ hσ).1] at hf
    rw [(hu σ hσ).2] at hh
    rw [hy]
    exact ⟨hf,hh⟩))
  apply le_of_eq
  apply sum_congr rfl
  intro σ hσ
  rw [Cut.edge,ite_eq_left (hT _ hσ).1,probe,probe,(hu σ hσ).1,(hu σ hσ).2,hy]
  simp only [w,x,bias,cell,tap,Prod.fst_sub]
  push_cast
  congr 2
  ring

end XY.Square.Pass
