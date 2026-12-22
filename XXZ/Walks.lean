module

public import XXZ.SineChain

/-!
# Nearest-neighbour moves of the open exclusion chain
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Stripe

open Finset
variable {m : ℕ}

abbrev Step (m : ℕ) := Fin m × Bool

def edit (p : Fin m → ℕ) (s : Step m) :=
  Function.update p s.1 (if s.2 then p s.1 + 1 else p s.1 - 1)

@[simp] theorem edit_self (p : Fin m → ℕ) (s : Step m) :
    edit p s s.1 = if s.2 then p s.1+1 else p s.1-1 := by simp [edit]

theorem edit_ne (p : Fin m → ℕ) (s : Step m) {j} (h : j ≠ s.1) :
    edit p s j = p j := Function.update_of_ne h _ _

def product (p : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :=
  ∏ j, signal (p (σ j)) j

theorem product_edit (p : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) (b : Bool) :
    product (edit p (σ i,b)) σ =
    signal (if b then p (σ i)+1 else p (σ i)-1) i *
      ∏ j ∈ univ.erase i, signal (p (σ j)) j := by
  rw [product,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [edit]
  exact prod_congr rfl fun j hj => by simp [edit,(mem_erase.mp hj).1]

theorem product_sum (p : Bridge m) (σ : Equiv.Perm (Fin m)) :
    ∑ s : Step m, product (edit p.val s) σ =
      (∑ j : Fin m, cost j) * product p.val σ := by
  rw [Fintype.sum_prod_type,← Equiv.sum_comp σ,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,product_edit,product_edit,← add_mul,add_comm (signal _ _)]
  have h := (p.property.2 (σ i)).1
  have e := signal_step (p.val (σ i) - 1) i
  rw [show p.val (σ i)-1+2 = p.val (σ i)+1 by omega,Nat.sub_add_cancel h] at e
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [e,product,← mul_prod_erase _ _ (mem_univ i)]
  ring

def chainEnergy (m : ℕ) := ∑ i : Fin m, cost i

theorem slater_sum (p : Bridge m) :
    ∑ s : Step m, slater (edit p.val s) = chainEnergy m * slater p.val := by
  have he (v : Fin m → ℕ) :
      slater v = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ):ℝ) * product v σ := by
    rw [slater,Matrix.det_apply']; rfl
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_sum,product_sum,chainEnergy]; ring

theorem edited_legal (p : Bridge m) (s : Step m) (h : slater (edit p.val s) ≠ 0) :
    legal (edit p.val s) := by
  let q := edit p.val s
  have hi : Function.Injective q := by
    intro i j e
    by_contra hn
    exact h (Matrix.det_zero_of_row_eq (M := oscillation q) hn (by
      funext k
      simp [oscillation,e]))
  constructor
  · intro i j hij
    have hm := p.property.1 hij
    have hn := hi.ne hij.ne
    change edit p.val s i ≠ edit p.val s j at hn
    unfold edit at hn ⊢
    simp only [Function.update_apply] at hn ⊢
    split_ifs at hn ⊢ <;> subst_vars <;> omega
  intro i
  by_cases he : i=s.1
  · subst i
    have hl : q s.1 ≠ 0 := fun e => h (Matrix.det_eq_zero_of_row_eq_zero
      (A := oscillation q) s.1 (by simp [oscillation,e]))
    have hr : q s.1 ≠ H m+1 := fun e => h (Matrix.det_eq_zero_of_row_eq_zero
      (A := oscillation q) s.1 (by simp [oscillation,e]))
    have hb := p.property.2 s.1
    unfold q at hl hr
    rw [edit_self] at hl hr ⊢
    split_ifs at * <;> omega
  rw [edit_ne _ _ he]
  exact p.property.2 _

theorem edit_injective (p : Bridge m) : Function.Injective (edit p.val) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hv := congrFun he i
  have hi := p.property.2 i
  by_cases h : i=j
  · subst j
    cases a <;> cases b <;> simp [edit] at hv ⊢; omega
  simp [edit,h] at hv
  split at hv <;> omega

end XY.Square.Stripe
