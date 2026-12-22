module

public import XXZ.MeshSamples
public import XXZ.MeshSlope

/-!
# Energy of the reflected, averaged and axis-exchanged samples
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

def averageField (q : ι → ℕ) (n m : ℕ) (F : Network.Point d → ℝ) (x : Network.Point d) :=
  avg n fun a => avg m fun b => F (point d q a b + x)

theorem average_field (hf : Potential d F C) (h : Prepared d) (hm : 0 < magnetization p)
    (q : ι → ℕ) (hn : 0 < n) (hm' : 0 < m) : Potential d (averageField q n m F) C := by
  apply mean h hm (fun a x => avg m fun b => F (point d q a b + x)) hn
  intro a
  apply mean h hm (fun b x => F (point d q a b + x)) hm'
  intro b
  exact moved hf h hm (fun i => Equiv.addLeft (point d q a b i)) (fun _ => shift_sym _)

def samples (n m : ℕ) (q : ι → ℕ) (F : Network.Point d → ℝ) (N : ℕ) :=
  fun i : Grid N => field n m (read q F) i.1 i.2

def symmetrize (H : Network.Point d → ℝ) (x : Network.Point d) :=
  (H x + H (fun i => Network.reflect _ (x i)))/2

theorem symmetrize_energy (hf : Potential d F C) (h : Prepared d) (hm : 0 < magnetization p) :
    Potential d (symmetrize F) C := by
  have hu : Potential d (fun x => F (fun i => Network.reflect _ (x i))) C :=
    moved hf h hm (fun _ => Network.reflect _) (fun _ => reflect_sym _)
  intro κ _ J
  exact mid (F:=F) (G:=fun x => F (fun i => Network.reflect _ (x i))) hf hu h hm J

theorem box_value (q : ι → ℕ) (F : Network.Point d → ℝ) (x y : ℤ) :
    box n m (read q F) x y = averageField q n m F (point d q x y) := by
  unfold averageField box read
  simp_rw [point_add]

theorem symmetrize_value (q : ι → ℕ) (F : Network.Point d → ℝ) (x y : ℤ) :
    evenBox n m (read q F) x y = symmetrize (averageField q n m F) (point d q x y) := by
  have hr : point d q x (-y) = fun i => Network.reflect _ (point d q x y i) :=
    funext (point_reflect d q x y)
  rw [evenBox,box_value,box_value,hr]
  rfl

theorem samples_eq (q : ι → ℕ) (F : Network.Point d → ℝ) (n m N : ℕ) :
    samples n m q F N = fun j : Grid N =>
      symmetrize (averageField q n m F) (fun i => grid d q N i j) :=
  funext fun j => symmetrize_value q F (j.1.val:ℤ) (j.2.val:ℤ)

theorem samples_energy (hf : Potential d F C) (h : Prepared d) (hm : 0 < magnetization p)
    (q : ι → ℕ) (hn : 0 < n) (hm' : 0 < m) (N : ℕ) :
    Network.Bounded d (grid d q N) (samples n m q F N) C := by
  rw [samples_eq]
  exact symmetrize_energy (average_field hf h hm q hn hm') h hm (grid d q N)

theorem swap_energy {v : Grid N → ℝ} (hv : Network.Bounded d (grid d q N) v C)
    (h : Prepared d) (hm : 0 < magnetization p) :
    Network.Bounded d (grid d q N) (v ∘ Prod.swap) C := by
  let e := fun i => exchangeAxes (d.road.L i)
  have he (X Y) := sym_price d (grid d q N) e (fun _ => exchange_sym _) X Y
  exact (hv.pull h hm Prod.swap).congr h hm fun X Y => (he X Y).symm

end XY.Square.Mesh
