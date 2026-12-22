module

public import XXZ.LoftNear

/-!
# Routing inside a uniformly padded microscopic cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Loft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Helm

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {j : p.Blocks} {G D z H : ℕ} [NeZero z] [NeZero H]
  {h : p.t.width=z*H} {w : Fin z} {P : Mark L N → Prop}

def limit (B : ℕ) := Helm.budget (6*(B+7)) (6*(B+7))

theorem anchor (hp : Sleet.Fits p n B) (d : Moor.Job h M u j w P) :
    Helm.inside (area p j B) d.edge := by
  obtain ⟨x,hx,he⟩ := d.follows
  have hv := pad M.r.parity (origin hp (Gale.loc_eq.mp d.home).2) hx
  have ht (y) (hy : Walls.incident d.edge y) : y ∈ area p j B :=
    widen (pad M.r.parity hv (.inr ⟨_,he,hy⟩)) (Nat.zero_le _) (by omega)
  exact ⟨ht _ (.inl rfl),ht _ (.inr rfl)⟩

theorem ready (hp : Sleet.Fits p n B) (hb : 64 ≤ B) (hl : 10*B ≤ L+3)
    (d : Moor.Job h M u j w P) :
    Helm.can (area p j B) d.edge d.moving d.fixed (limit B) := by
  have hf : d.fixed ∈ inner (org p j) (B+7) :=
    widen (origin hp d.keeps) (by decide) (by omega)
  have hx : d.moving ∈ inner (org p j) (B+7) :=
    widen (pad M.r.parity (origin hp (Gale.loc_eq.mp d.home).2) d.nextTo) (by decide) (by omega)
  have ht := map (org p j) (n:=B+7) (by omega)
  exact ht.forward hf (anchor hp d) d.free d.safe d.diff (ht.path _ hx _ hf)

end XY.Square.Loft
