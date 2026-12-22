module

public import XXZ.ShoreCancel

/-!
# Subtracting the background without changing the footprint charge
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

theorem local_err (s : Tower k p q) (a : Tower j q r) (W : Finset r.Blocks)
    (f : p.Blocks → Bool) (u : Story L N) (b : Brook.Loop u → Bool)
    (ho : 2 ∣ L+3) (δ : ℝ) (z : Mark L N) :
    δ * (Crown.sign ho z.2:ℝ) * err p (inside a W ∘ s.up) f (b (loopAt u z)) z =
    δ * (Region.take W (loc r z)*point ho (color (Region.turns u) b) z.1 z.2 -
      (if (inside a W ∘ s.up) (loc p z) then Facet.val (f (loc p z)) else 0) *
      (Crown.sign ho z.2:ℝ)) := by
  rw [err,Region.take,point]
  simp only [inner_at]
  simp only [loc,loopAt,atMark,color,val_eq]
  by_cases hx : zone r z.1 z.2 ∈ W <;> simp only [hx, ite_true,ite_false] <;> ring

theorem err_identity (he : Even p.x.width) (s : Tower k p q) (a : Tower j q r)
    (W : Finset r.Blocks) (f : p.Blocks → Bool) (b : Brook.Loop u → Bool)
    (ho : 2 ∣ L+3) (δ : ℝ) :
    ∑ l, Brook.flux ho u δ l (err p (inside a W ∘ s.up) f (b l)) =
      δ * ∑ i ∈ W, parcel ho r (color (Region.turns u) b) i := by
  unfold Brook.flux
  rw [Brook.sum_orbit u (fun z l =>
    δ * (Crown.sign ho z.2:ℝ) * err p (inside a W ∘ s.up) f (b l) z)]
  simp only [local_err,← Finset.mul_sum,sum_sub_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,parcel_sum]
  have hh := subtract ho he (fun i => if (inside a W ∘ s.up) i then Facet.val (f i) else 0)
  simp only [loc]
  congr 1
  exact sub_eq_self.mpr (sum_eq_zero (fun i _ => hh i))

end XY.Square.Shore
