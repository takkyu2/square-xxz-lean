module

public import XXZ.ShoreAlign

/-!
# Concrete coarse marks giving the exterior hypotheses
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

variable [NeZero n] [NeZero B] {m e : ℝ}

def stains (s : Tower k p q) (a : Tower j q r) (H : p.Blocks → Prop) :=
  (univ.filter H).image (join s a).up

def alerts (s : Tower k p q) (a : Tower j q r) (n B : ℕ) [NeZero n] [NeZero B]
    (m e : ℝ) (u : Story L N) (G : r.Blocks → Component u) :=
  rawSet r u G ∪ (univ.filter (fun i =>
    ¬∀ l ≠ G i, Facet.fraction (r.assignment u i) l ≤ e)) ∪
    stains s a (fun i => Ice.trouble n B m e p i u)

theorem ground (s : Tower k p q) (a : Tower j q r) (hp : Sleet.Fits p n B) (hm : 2*e < m)
    (u : Story L N) (G : r.Blocks → Component u) :
    Ground s a (alerts s a n B m e u G) u G (Ice.chosen n B e p u) := by
  have hs : rawSet r u G ⊆ alerts s a n B m e u G :=
    fun _ h => mem_union_left _ (mem_union_left _ h)
  refine ⟨⟨fun i hi => raw_out.cap i (fun h => hi (hs h)),
    fun i j hi => raw_out.agree i j (fun h => hi (hs h))⟩,?_⟩
  intro i hi
  have hh := (not_or.mp (mt mem_union.mpr hi))
  have hl := not_or.mp (mt mem_union.mpr hh.1)
  have he := not_not.mp (fun h => hl.2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact agree_large (join s a) hp hm _ _ he (fun y hy hu => hh.2
    (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hu⟩,hy⟩)) i (join_up s a i)

end XY.Square.Shore
