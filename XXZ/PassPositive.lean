module

public import XXZ.PassBill

/-!
# A size-independent lower bound on the uniform strain of any scalar corrector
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

def floor (δ C : ℝ) (n : ℕ) := 1/(32*((n:ℝ)^2*C + n*Real.sqrt δ⁻¹+1))

theorem floor_pos (hc : 0 ≤ C) (δ : ℝ) (n : ℕ) : 0 < floor δ C n := by unfold floor; positivity

theorem algebra (hc : 0 ≤ C) (ha : 0 ≤ a) (hr : 32*n*(d₀*n:ℕ) ≤ m+1)
    (he : (m+1:ℝ)^2 ≤ 8 * (
      (m+1:ℝ)*(m*((n:ℝ)^2*(C*a))+n*(Real.sqrt δ⁻¹*((m+1:ℝ)*a)+↑(d₀*n:ℕ))+
        n*(Real.sqrt δ⁻¹*((m+1:ℝ)*a)+↑(d₀*n:ℕ))) + (m+1:ℝ)*(m*((n:ℝ)^2*(C*a))))) :
    floor δ C n ≤ a := by
  have hh : 32*(n:ℝ)*↑(d₀*n:ℕ) ≤ m+1 := by exact_mod_cast hr
  rw [floor,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (m+1:ℝ)^2)
  linarith only [he,mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ m+1),
    show (0:ℝ) ≤ (m+1:ℝ)*((n:ℝ)^2*(C*a)) by positivity,
    show (0:ℝ) ≤ (m+1:ℝ)^2*a by positivity]

theorem positive (ht : 0 < t) (hk : |K| ≤ 2*t) (μ : ℝ) (hd : 0 < δ)
    (hn : 5001 ≤ (8*δ)^2/24*n) (hn' : 0 < n) (hd₀ : 0 < d₀) :
    ∃ b : ℝ, 0 < b ∧ ∀ {L h E} {ψ : Wave (Site L)} {g : SwapTail.Test (Site L)}
      {k : ℕ} {a : ℝ}, 0 < h → h ≤ 1 → FieldGround t K μ h E L ψ →
      32*n*(d₀*n) ≤ Cut.len k → 8*(d₀*n) ≤ L →
      (∃ r c, Plan ψ δ (cloud L d₀ n) (Tile.Grid (Cut.len k)) n fan k r c) →
      0 ≤ a → (∀ i, strain ψ g i ≤ a^2) →
      (∀ x, debit ψ g (flipPerm x) ≤ ((Cut.len k:ℝ)*a)^2) → b ≤ a := by
  obtain ⟨C,hC,hc⟩ := move_cost ht K μ hd (4*(d₀*n))
  refine ⟨_,floor_pos hC.le δ n,?_⟩
  rintro L h E ψ g k a hh hh' hg hl hL ⟨r,c,H⟩ ha hs hf
  have hu := hc (by omega : 2*(4*(d₀*n)) ≤ L) hh hh' hg ha hs
  have h₁ := Cut.chance H ht hk hh hg hd hn
  have hj : 1 < Cut.len k := by
    have hp : 0 < n*(d₀*n) := by positivity
    rw [mul_assoc 32] at hl
    omega
  let m := Cut.len k - 1
  have he : Cut.len k = m+1 := by unfold m; omega
  have h₃ := Cut.cost hg.unit h₁ he (by unfold m; omega) (probe ψ δ d₀ n g)
    (ha:=show (1:ℝ) ≤ ↑(d₀*n:ℕ) by exact_mod_cast (Nat.mul_pos hd₀ hn' : 1 ≤ d₀*n))
  change (Cut.len k:ℝ)^2 ≤ 8*Cut.mean ψ (fun σ =>
    Cut.bill m (ok ψ δ d₀ n (Cut.len k) σ) (probe ψ δ d₀ n g σ) (d₀*n:ℕ)) at h₃
  rw [he] at h₃ hl hf
  simp only [Nat.cast_add_one] at h₃ hf
  exact algebra hC.le ha hl (h₃.trans (mul_le_mul_of_nonneg_left
    (bill_bound hd (by positivity) hg.unit hd₀ hf hu m) (by norm_num)))

end XY.Square.Pass
