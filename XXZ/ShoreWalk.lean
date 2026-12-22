module

public import XXZ.ShoreSum

/-!
# Closing under diagonal neighbors with one layer of padding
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

theorem close_route {x y : r.Blocks} (h : Region.Close r x y) :
    ∃ a b, Link r x a ∧ Link r a b ∧ Link r b y ∧
      Region.Close r x a ∧ Region.Close r x b := by
  rcases x with ⟨x,i,v⟩
  rcases y with ⟨y,j,w⟩
  rcases h with ⟨ht,hx,hy⟩
  change Region.near x y at ht
  change Region.near i j at hx
  change Region.near v w at hy
  refine ⟨(y,i,v),(y,j,v),?_,?_,?_,⟨ht,.inl rfl,.inl rfl⟩,ht,hx,.inl rfl⟩
  · rcases ht with rfl|ht|ht
    · exact .inl rfl
    · exact .inr (.inl ⟨none,by simp [arrow,ht]⟩)
    exact .inr (.inr ⟨none,by simp [arrow,ht]⟩)
  · rcases hx with rfl|hx|hx
    · exact .inl rfl
    · exact .inr (.inl ⟨some false,by simp [arrow,hx]⟩)
    exact .inr (.inr ⟨some false,by simp [arrow,hx]⟩)
  rcases hy with rfl|hy|hy
  · exact .inl rfl
  · exact .inr (.inl ⟨some true,by simp [arrow,hy]⟩)
  exact .inr (.inr ⟨some true,by simp [arrow,hy]⟩)

theorem next_out {A : Finset r.Blocks} {x y : r.Blocks} (hw : W = bulk r (Dike.around r A))
    (hx : x ∈ W) (hy : y ∉ W) (h : Region.Close r x y) : x ∉ A := by
  intro ha
  subst W
  have hb (j) (hj : Region.Close r x j) : j ∈ Dike.around r A :=
    (Dike.around_mem ..).mpr ⟨x,ha,hj.swap⟩
  obtain ⟨a,b,ha',hb',hy',ca,cb⟩ := close_route h
  exact hy (bulk_close (bulk_close (bulk_close hx (hb _ ca) ha') (hb _ cb) hb') (hb _ h) hy')

end XY.Square.Shore
