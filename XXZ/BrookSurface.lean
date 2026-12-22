module

public import XXZ.BrookActive

/-!
# Cut counts controlled by individual label changes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (f : Mark L N → α)

def time (z : Mark L N) := (z.1+1,z.2)
def space (b : Bool) (z : Mark L N) : Mark L N := (z.1,tip (z.2,b))

def tv := tally (fun z => f z ≠ f (time z))
def sv (b : Bool) := tally (fun z => f z ≠ f (space b z))

def breaks (i : Fin N) :=
  univ.filter fun e : Edge L => f (i,e.1) ≠ f (i,tip e)

def joins (i : Fin N) := breaks f i ∪ breaks f (i+1)

def seam (i : Fin N) := univ.filter fun x => f (i,x) ≠ f (i+1,x) ∨ i.val+1 = N

omit [NeZero N] in
theorem breaks_total : Pier.total (breaks f) = sv f true + sv f false := by
  simp only [sv,Pier.total,breaks,by_time]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [tally_eq,Finset.card_filter,Fintype.sum_prod_type,Fintype.sum_bool,space,sum_add_distrib]
  congr 1 <;> refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_ <;>
    split <;> simp_all

theorem joins_total : Pier.total (joins f) ≤ 2*(sv f true + sv f false) := by
  refine (sum_le_sum (fun i _ => card_union_le (breaks f i) (breaks f (i+1)))).trans_eq ?_
  have h : ∑ i, (breaks f (i+1)).card = Pier.total (breaks f) :=
    Equiv.sum_comp (Equiv.addRight (1:Fin N)) (fun i => (breaks f i).card)
  rw [sum_add_distrib,h,← breaks_total,two_mul]
  rfl

end XY.Square.Brook
