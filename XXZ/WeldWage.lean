module

public import XXZ.WeldCollect

/-!
# Window estimates for the internal bonds, independent of the strip length
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Bundle

variable (p : Bundle α I)

open XY.Square.Weld.Frame

variable (b : α → ℕ → ℤ) {m : ℕ}

/-- The two projections of the selected pairs may each occur only once. -/
def Bond (u : Tape (Bar (n+1))) (r : ℝ) : Prop :=
  ∃ z : Finset (Rail α n × Rail α n), Set.InjOn Prod.fst (z : Set (Rail α n × Rail α n)) ∧
    Set.InjOn Prod.snd (z : Set (Rail α n × Rail α n)) ∧
    (∀ i ∈ z, i.1 0 = i.2 0 ∧ i.1 (Fin.last n) = i.2 (Fin.last n)) ∧
    (∀ i ∈ z, showRow b i.2 = showRow b i.1 + u) ∧
    r ≤ 2 * ∑ i ∈ z, p.localForm i.1 i.2

theorem of_pairs {C : Type} {z : Finset C} {a d : C → Rail α n}
    {u : Tape (Bar (n+1))} {r : ℝ}
    (ha : Set.InjOn a z) (hd : Set.InjOn d z)
    (ends : ∀ i ∈ z, a i 0 = d i 0 ∧ a i (Fin.last n) = d i (Fin.last n))
    (move : ∀ i ∈ z, showRow b (d i) = showRow b (a i) + u)
    (hv : r ≤ 2 * ∑ i ∈ z, p.localForm (a i) (d i)) : p.Bond b u r := by
  let f : C → Rail α n × Rail α n := fun i => (a i,d i)
  have hf : Set.InjOn f z := fun _ h _ h' e => ha h h' (congrArg Prod.fst e)
  refine ⟨z.image f,?_,?_,?_,?_,?_⟩
  · intro i hi j hj e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact congrArg f (ha hx hy e)
  · intro i hi j hj e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact congrArg f (hd hx hy e)
  · exact forall_mem_image.mpr ends
  · exact forall_mem_image.mpr move
  rw [sum_image hf]
  exact hv

theorem earn_bond (g : p.Ready) {N l : ℕ} (hl : l+n ≤ N)
    {u : Tape (Bar (n+1))} {U : Tape (Bar (N+1))} {r : ℝ}
    (h : p.Bond b u r) (hu : Translates l u U) :
    r ≤ p.Z * (2 * (p.strip g b N).jump U) := by
  obtain ⟨F⟩ := exists_frame (p.repaired g) hl
  obtain ⟨z,ha,hd,he,hv,hr⟩ := h
  rw [mul_left_comm]
  exact hr.trans (mul_le_mul_of_nonneg_left (p.ordinary b g F hu ha hd he hv) (by norm_num))

def bulkH (k : ℕ) := mark k (right (1:Fin 3).castSucc)
def bulkV (k : ℕ) := send k (k+1) (dot (1:Fin (2+1)).castSucc)

theorem earn_horizontal (g : p.Ready) {r : ℝ} {k} (h : p.Bond (n := 3) b (bulkH k) r) (i : Fin m) :
    r ≤ p.Z * (2 * (p.strip g b (m+7)).jump (mark k (right (offset i)))) :=
  p.earn_bond b g (l := i.val+2) (by omega) h
    (mark_shift (right_lies (i := 1) (j := ⟨i.val+3,by omega⟩) rfl) k)

theorem earn_vertical (g : p.Ready) {r : ℝ} {k} (h : p.Bond (n := 2) b (bulkV k) r) (i : Fin m) :
    r ≤ p.Z * (2 * (p.strip g b (m+7)).jump (send k (k+1) (dot (offset i).castSucc))) :=
  p.earn_bond b g (l := i.val+2) (by omega) h
    (send_shift (dot_lies (i := 1) (j := offset i) rfl) k (k+1))

end Bundle

end XY.Square.Weld
