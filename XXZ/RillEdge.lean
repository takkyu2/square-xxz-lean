module

public import XXZ.RillTransport

/-!
# Coarse bond costs at a prescribed shear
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

def Fits (A : Site L → ℝ) (d n R k : ℕ) :=
  ∀ i, Tile.Grid R i → ∀ l < n, A (Pass.site L d n i l) = Whirl.shape k 1 i.2

def readout (ψ : Wave (Site L)) (δ : ℝ) (d n : ℕ) (A : Site L → ℝ)
    (g : SwapTail.Test (Site L)) (σ : Config (Site L)) (i : Point) :=
  let l := Pass.select ψ δ d n σ i
  Pass.change g (Pass.site L d n i l) σ - ↑(d*l:ℕ)*A (Pass.site L d n i l)

theorem edge_cost (hd : 0 < d₀) (hi : Tile.Grid R u₀) (hj : Tile.Grid R v₀)
    (hv : Adj 1 u₀ v₀) (hc : Transport ψ δ A (4*(d₀*n)) g b)
    (hp : Fits A d₀ n R k) :
    Cut.mean ψ (fun σ => Cut.edge (ok ψ δ d₀ n R σ) (readout ψ δ d₀ n A g σ)
      (Pass.bias (d₀*n) u₀ v₀ * Whirl.shape k 1 v₀.2) u₀ v₀) ≤ (n:ℝ)^2*b := by
  let F := range n ×ˢ range n
  let P := fun σ => ok ψ δ d₀ n R σ u₀ ∧ ok ψ δ d₀ n R σ v₀
  let J := fun σ => (select ψ δ d₀ n σ u₀,select ψ δ d₀ n σ v₀)
  have he : (F.card:ℝ) = (n:ℝ)^2 := by rw [card_product,card_range,Nat.cast_mul,sq]
  rw [← he]
  apply Pass.partition F J P
  · exact fun _ h => mem_product.mpr
      ⟨mem_range.mpr (picked hi h.1).1,mem_range.mpr (picked hj h.2).1⟩
  · exact fun _ h => ite_eq_right h
  rintro ⟨l₁,l⟩ hkl T hT
  obtain ⟨hk,hl⟩ := mem_product.mp hkl
  let w := cell (tap d₀ n v₀ l) - cell (tap d₀ n u₀ l₁)
  let x := Pass.site L d₀ n u₀ l₁
  have hy : x+project L w = Pass.site L d₀ n v₀ l := by
    unfold x Pass.site atSite w
    rw [← project_add,add_sub_cancel]
  have hu (σ) (hσ : σ ∈ T) : select ψ δ d₀ n σ u₀ = l₁ ∧ select ψ δ d₀ n σ v₀ = l :=
    Prod.mk.inj (hT σ hσ).2
  apply le_trans _ (hc x w (↑(d₀*l₁:ℕ)) (by
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ ↑(d₀*l₁:ℕ))]
    exact Nat.cast_le.mpr ((Nat.mul_le_mul_left _ (mem_range.mp hk).le).trans (by omega))) (Pass.offset hd (mem_range.mp hk) (mem_range.mp hl) hv) T (by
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
  rw [Cut.edge,ite_eq_left (hT _ hσ).1,readout,readout,(hu σ hσ).1,(hu σ hσ).2,hy]
  unfold x
  rw [hp _ hi _ (mem_range.mp hk),hp _ hj _ (mem_range.mp hl)]
  simp only [w,Pass.bias,cell,tap,Prod.fst_sub]
  push_cast
  congr 2
  ring

end XY.Square.Rill
