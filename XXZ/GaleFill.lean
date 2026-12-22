module

public import XXZ.GaleGrid

/-!
# One reserved insertion for every direction and starting point suffices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {z d : ℕ} [NeZero d] {h : p.t.width=z*d} {j : p.Blocks} {w : Fin z}

theorem at_edge (hu : u i = some m) : node u i m.1.1 = node u i (tip m.1) := by
  apply (nodes u).mpr
  intro v hv
  have hh := hv i
  rw [hu,Paired] at hh
  exact hh.1

theorem merge (hf : flat p j u (run h j w)) {x y : Site L}
    (hx : x ∈ ground p j) (hy : y ∈ ground p j) (hi : i ∈ run h j w)
    (he : node u i x = node u i y) :
    node u (timeAt h j w 0) x = node u (timeAt h j w 0) y := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  exact (hf.wire hx k).trans (he.trans (hf.wire hy k).symm)

theorem filled (hh : ∀ w : Fin z, ∀ a : Directions p,
    ∃ i ∈ run h j w, u i = some (label p j a)) : Filled h j u := by
  intro w hf
  let F := fun b : Plot p => node u (timeAt h j w 0) (land p j b)
  have hx (b : Plot p) : land p j b ∈ ground p j := mem_image.mpr ⟨b,mem_univ _,rfl⟩
  have he (b c : Plot p) (a : Bool) (hg : land p j c = tip (label p j (b,a)).1) :
      F b = F c := by
    obtain ⟨i,hi,hu⟩ := hh w (b,a)
    apply merge hf (hx b) (hx c) hi
    rw [hg]
    exact at_edge hu
  have same (b : Plot p) : F (0,0) = F b := by
    refine Eq.trans (fin_from (fun x => F (x,0))
      (fun x y h => he (x,0) (y,0) false (right _ _ h)) b.1) ?_
    exact fin_from (fun y => F (b.1,y))
      (fun x y h => he (b.1,x) (b.1,y) true (above _ _ h)) b.2
  intro x hx y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  exact (same a).symm.trans (same b)

end XY.Square.Gale
