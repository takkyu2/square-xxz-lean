module

public import XXZ.MastChoose

/-!
# Escape witnesses in regular outer neighborhoods
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

def dim (M : Board L N) (u : Story L N) :=
  (univ.filter fun i => Dawn.fault M.m M.e M.G i u) ∪ Shore.stains M.s M.a (M.trouble u)

def bright (M : Board L N) (i : M.r.Blocks) (u : Story L N) :=
  i ∉ Dike.around M.r (dim M u)

def lost (M : Board L N) (i : M.r.Blocks) (u : Story L N) :=
  bright M i u ∧ ¬ Captured M.r u i (M.G u i)

def field (M : Board L N) (A : Finset M.r.Blocks) := M.cells (Dike.around M.r A)

theorem good {i j : M.r.Blocks} (h : bright M i u) (hj : Region.Close M.r i j) :
    Shines M.m M.e M.G j u ∧ ∀ k, (Shore.join M.s M.a).up k = j → ¬ M.trouble u k := by
  have hn : j ∉ dim M u := fun he => h ((Dike.around_mem ..).mpr ⟨j,he,hj⟩)
  constructor
  · by_contra he
    exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  intro k hk hh
  exact hn (mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hh⟩,hk⟩))

theorem resident (h : ∀ i ∈ A, bright M i u) {k : M.p.Blocks} (hk : k ∈ field M A) :
    ¬ M.trouble u k ∧ ∃ i ∈ A, M.owner u k = M.G u i := by
  let t := Shore.join M.s M.a
  obtain ⟨i,hi,hj⟩ := (Dike.around_mem M.r A (i:=t.up k)).mp (mem_filter.mp hk).2
  obtain ⟨hs,hh⟩ := good (h i hi) hj.swap
  refine ⟨hh _ rfl,i,hi,?_⟩
  rw [(good (h i hi) (Dawn.self ..)).1.onward _ hj.swap]
  exact Shore.agree_large t M.scene.fine M.hm _ _ hs.minor hh k rfl

end XY.Square.Mast
