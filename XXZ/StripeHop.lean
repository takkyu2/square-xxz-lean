module

public import XXZ.Walks
public import XXZ.StripeTrial

/-!
# Each nonzero determinant move exchanges two horizontal neighbours
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Stripe

open Blocks Finset

variable {m : ℕ}
abbrev Link (m : ℕ) := Fin (W m - 1) × Fin (H m)

def tail (a : Link m) : Panel m := (⟨a.1.val,by omega⟩,a.2)
def head (a : Link m) : Panel m := (⟨a.1.val+1,by omega⟩,a.2)
def swap (a : Link m) := Equiv.swap (tail a) (head a)

theorem different (a : Link m) : tail a ≠ head a := by
  intro h
  have he := congrArg (fun z : Panel m => z.1.val) h
  dsimp [tail,head] at he
  omega

theorem tail_inj : Function.Injective (tail (m := m)) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg (fun p : Panel m => p.1.val) h)) (congrArg (fun p : Panel m => p.2) h)

theorem height_move (p q : Bridge m) (i : Fin m) (he : q.val i = p.val i + 1)
    (hc : ∀ j, j ≠ i → p.val j = q.val j) (y : ℕ) :
    height p.val y = height q.val y + if y=p.val i then 2 else 0 := by
  have ht : (∑ j ∈ univ.erase i, if p.val j ≤ y then 1 else 0 : ℕ) =
      ∑ j ∈ univ.erase i, if q.val j ≤ y then 1 else 0 :=
    sum_congr rfl fun j hj => by rw [hc j (mem_erase.mp hj).1]
  unfold height visits
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => if q.val j ≤ y then 1 else 0)
    (mem_univ i),ht,he]
  split_ifs <;> omega

theorem paired (p q : Bridge m) (i : Fin m) (he : q.val i = p.val i + 1)
    (hc : ∀ j, j ≠ i → p.val j = q.val j) :
    ∃ a : Link m, drawing p (tail a) ≠ drawing p (head a) ∧
      drawing p ∘ swap a = drawing q := by
  let y : Fin (H m) := ⟨p.val i,by have := (q.property.2 i).2; omega⟩
  let s := height q.val y.val
  have hs : s+2 < W m := height_bound _ _
  let a : Link m := (⟨s+1,by omega⟩,y)
  have htop : height p.val y.val = s+2 := by
    rw [height_move p q i he hc]; simp [s,y]
  have hl : drawing p (tail a) = true := by
    change bit (height p.val y.val) (s+1) = true
    rw [htop,bit,decide_eq_true_eq]; omega
  have hr : drawing p (head a) = false := by
    change bit (height p.val y.val) (s+1+1) = false
    rw [htop,bit,decide_eq_false_iff_not]; omega
  refine ⟨a,by simp [hl,hr],?_⟩
  funext z
  by_cases h : z = tail a
  · subst z
    rw [Function.comp_apply,swap,Equiv.swap_apply_left,hr]
    change false = bit s (s+1)
    symm; rw [bit,decide_eq_false_iff_not]; omega
  by_cases h' : z = head a
  · subst z
    rw [Function.comp_apply,swap,Equiv.swap_apply_right,hl]
    change true = bit s (s+1+1)
    symm; rw [bit,decide_eq_true_eq]; omega
  rw [Function.comp_apply,swap,Equiv.swap_apply_of_ne_of_ne h h']
  by_cases hz : z.2=y
  · have ho : z.1.val ≠ s+1 := fun e => h (Prod.ext (Fin.ext e) hz)
    have hu : z.1.val ≠ s+1+1 := fun e => h' (Prod.ext (Fin.ext e) hz)
    rw [drawing,drawing,hz,htop]
    change bit (s+2) z.1.val = bit s z.1.val
    simp only [bit,decide_eq_decide]
    omega
  have hu : z.2.val ≠ p.val i := fun h => hz (Fin.ext h)
  rw [drawing,drawing,height_move p q i he hc,ite_eq_right hu,add_zero]

theorem exchange (p q : Bridge m) (r : Step m) (he : q.val = edit p.val r) :
    ∃ a : Link m, drawing p (tail a) ≠ drawing p (head a) ∧
      drawing p ∘ swap a = drawing q := by
  have hc (j) (hj : j ≠ r.1) : p.val j = q.val j := by rw [he,edit_ne _ _ hj]
  have hx := congrFun he r.1
  rw [edit_self] at hx
  split at hx
  · exact paired p q _ hx hc
  have hi : p.val r.1 = q.val r.1 + 1 := by have := (p.property.2 r.1).1; omega
  obtain ⟨a,ha,hb⟩ := paired q p r.1 hi (fun j hj => (hc _ hj).symm)
  refine ⟨a,?_,?_⟩
  · rw [← hb,Function.comp_apply,Function.comp_apply,swap,Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact ha.symm
  rw [← hb]
  funext x
  simp [swap]

end XY.Square.Stripe
