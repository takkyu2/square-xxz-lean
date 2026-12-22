module

public import XXZ.RillProfile

/-!
# Translating configuration correctors together with the driving field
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

def reposition (y : Site L) (i : Edge L) : Edge L := (y+i.1,i.2)

theorem travel (y : Site L) (i : Edge L) (σ) :
    stepAt (reposition y i) (Pass.shift (-y) σ) = Pass.shift (-y) (stepAt i σ) := by
  have he (j : Site L) (τ : Config (Site L)) :
      Pass.shift (y+j) (Pass.shift (-y) τ) = Pass.shift j τ := by
    funext z
    simp only [Pass.shift_apply]
    group
  apply (Pass.shift (y+i.1)).injective
  rcases i with ⟨x,k⟩
  change Pass.shift (y+x) (stepAt (y+x,k) (Pass.shift (-y) σ)) =
    Pass.shift (y+x) (Pass.shift (-y) (stepAt (x,k) σ))
  rw [← shift_step,he,he,shift_step]

theorem send (y : Site L) (i : Edge L) (σ) :
    Pass.drive (reposition y i) (Pass.shift (-y) σ) = Pass.drive i σ := by
  simp only [Pass.drive,XY.bit,tip,reposition,Pass.shift_apply]
  simp only [add_assoc,neg_add_cancel_left]
  rfl

def moved (g : SwapTail.Test (Site L)) (y : Site L) (σ) := g (Pass.shift (-y) σ)

theorem cost_moved (hi : UniformWave ψ) (g : SwapTail.Test (Site L)) (y : Site L)
    (a : ℝ) (i : Edge L) :
    cost ψ (moved g y) a i = cost ψ g a (reposition y i) := by
  have hp (σ) : ψ (Pass.shift (-y) σ) = ψ σ := congrFun (hi (-y)) σ
  unfold cost
  conv_rhs => rw [← Equiv.sum_comp (Pass.shift (-y))]
  exact sum_congr rfl fun σ _ => by rw [travel,hp,hp,send]; rfl

theorem mean_square (G : Finset (Site L)) (f : Site L → ℝ) :
    (G.card:ℝ)*((∑ y ∈ G, f y) / G.card)^2 ≤ ∑ y ∈ G, (f y)^2 := by
  by_cases h : G.card = 0
  · rw [h,Nat.cast_zero,zero_mul]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have hp : 0 < (G.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hh := sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  field_simp
  linarith only [hh]

end XY.Square.Rill
