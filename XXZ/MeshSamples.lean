module

public import XXZ.MeshMean
public import XXZ.NetworkMirror
public import XXZ.NetworkExtension

/-!
# Sampling global potentials with arbitrary lattice strides
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset Sources Network

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}
variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p : Parameters} {d : Sources.Regime U p} {J : Sources.Marks d κ} {V W : κ → ℝ}
variable {F G : Network.Point d → ℝ} {q : ι → ℕ}

theorem moved (hf : Potential d F C) (h : Prepared d) (hm : 0 < magnetization p)
    (e : ∀ i, Equiv.Perm (Site (d.road.L i))) (he : ∀ i, Network.Sym (e i)) :
    Potential d (fun x => F (fun i => e i (x i))) C := by
  intro κ _ J
  exact (hf (fun i => e i ∘ J i)).congr h hm (fun X Y => (sym_price d J e he X Y).symm)

theorem mean (h : Prepared d) (hm : 0 < magnetization p)
    (H : ℕ → Network.Point d → ℝ) (hn : 0 < n)
    (hh : ∀ i, Potential d (H i) C) :
    Potential d (fun x => avg n (fun i => H i x)) C := by
  intro κ _ J
  have hu := Network.Bounded.average (d:=d) (J:=J) (C:=C) h hm (range n)
    (by simpa using hn) (fun i j => H i (fun l => J l j)) fun i _ => hh i J
  simpa only [card_range,avg] using hu

theorem mid (hf : Potential d F C) (hg : Potential d G C)
    (h : Prepared d) (hm : 0 < magnetization p) :
    Potential d (fun x => (F x + G x)/2) C := by
  intro κ _ J
  let H := fun (b : Bool) => if b then F else G
  have hh (b : Bool) : Potential d (H b) C := by cases b; exact hg; exact hf
  have hu := Network.Bounded.average (d:=d) (J:=J) (C:=C) h hm (univ : Finset Bool)
    (by simp) (fun b j => H b (fun l => J l j)) fun b _ => hh b J
  simpa [Fintype.sum_bool,H] using hu

def point (d : Regime U p) (q : ι → ℕ) (x y : ℤ) : Network.Point d :=
  fun i => project _ (q i*x,q i*y)

def grid (d : Regime U p) (q : ι → ℕ) (N : ℕ) : Marks d (Grid N) :=
  fun i j => point d q j.1.val j.2.val i

def read (q : ι → ℕ) (F : Network.Point d → ℝ) := fun x y => F (point d q x y)

theorem point_add (d : Regime U p) (q : ι → ℕ) (x y s t : ℤ) :
    point d q (x+s) (y+t) = point d q s t + point d q x y := by
  funext i
  unfold point
  rw [Pi.add_apply,← project_add]
  simp only [Prod.mk_add_mk,mul_add,add_comm]

theorem point_reflect (d : Regime U p) (q : ι → ℕ) (x y : ℤ) (i : ι) :
    point d q x (-y) i = Network.reflect _ (point d q x y i) := by
  simp [point,Network.reflect_point,project]

end XY.Square.Mesh
