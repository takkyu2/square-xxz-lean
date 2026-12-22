module

public import XXZ.DotsPairs

/-!
# A checked cancellation test for weighted Pauli expansions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

abbrev Lin (α : Type) := List (α × ℤ)

def val {α : Type} (q : α → ℝ) (l : Lin α) : ℝ :=
  total l fun a => (a.2:ℝ) * q a.1

def combine {α : Type} [BEq α] (a : α × ℤ) : Lin α → Lin α
  | [] => [a]
  | b::l =>
    bif a.1 == b.1 then (b.1,a.2+b.2)::l else b :: combine a l

variable {α : Type} [BEq α] [LawfulBEq α]

theorem combine_val (q : α → ℝ) (a : α × ℤ) (l : Lin α) :
    val q (combine a l) = (a.2:ℝ)*q a.1 + val q l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [combine,cond_eq_ite,beq_iff_eq]
    split
    · rename_i h
      simp only [val,total_cons,h,Int.cast_add]; ring
    · simp only [val,total_cons] at ih ⊢; rw [ih]; ring

def pushTerm (z : Product) (k : ℤ) (l : Lin Trace) : Lin Trace :=
  let t := normal z.2
  let x := coeff (Nat.add z.1 t.1)
  bif x == 0 then l else combine (t.2,k*x) l

def extend (k : ℤ) : Poly → Lin Trace → Lin Trace
  | [], l => l
  | z::v, l => pushTerm z k (extend k v l)

def residual : Lin (Pairs ℕ) → Lin Trace
  | [] => []
  | a::l => extend (-a.2) (pairsPoly a.1) (residual l)

variable {p : ℕ → Cell}

theorem push_val (hp : Function.Injective p) (z) (k : ℤ) (l) :
    ∀ᶠ w in large, val (read p w) (pushTerm z k l) =
      (k:ℝ) * (ev w.ψ (unitOp w p z)).re + val (read p w) l := by
  filter_upwards [normal_real hp z.1 z.2] with w hw
  rw [unitOp,hw]
  simp only [pushTerm,Nat.add_eq,cond_eq_ite,beq_iff_eq]
  split
  · rename_i h; rw [h]; simp
  · rw [combine_val,Int.cast_mul,mul_assoc]

theorem extend_val (hp : Function.Injective p) (k : ℤ) (v l) :
    ∀ᶠ w in large, val (read p w) (extend k v l) =
      (k:ℝ) * (ev w.ψ (evaluate w p v)).re + val (read p w) l := by
  induction v with
  | nil => simp [extend,evaluate]
  | cons z v ih =>
    filter_upwards [ih,push_val hp z k (extend k v l)] with w hw h'
    rw [extend,h',hw,evaluate,evaluate,total_cons,ev_add,Complex.add_re,mul_add,add_assoc]

theorem residual_val (hp : Function.Injective p) (l) :
    ∀ᶠ w in large, val (read p w) (residual l) = -val (fun u => moment w (carry p u)) l := by
  induction l with
  | nil => simp [residual,val]
  | cons a l ih =>
    filter_upwards [ih,extend_val hp (-a.2) (pairsPoly a.1) (residual l)] with w hw h'
    rw [residual,h',hw,pairs_eval,Int.cast_neg,neg_mul,← neg_add]
    rfl

structure Template where
  left : Label
  right : Label
  rhs : Lin (Pairs ℕ)

def Template.check (T : Template) : Bool :=
  (extend 1 (product T.left T.right) (residual T.rhs)).all fun a => a.2 == 0

theorem Template.apply {T : Template} (h : T.check) (hp : Function.Injective p) :
    ∀ᶠ w in large, full w (push p T.left) (push p T.right) =
      val (fun u => moment w (carry p u)) T.rhs := by
  filter_upwards [extend_val hp 1 (product T.left T.right) (residual T.rhs),
    residual_val hp T.rhs] with w hw h'
  have he : val (read p w) (extend 1 (product T.left T.right) (residual T.rhs)) = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    rw [eq_of_beq (List.all_eq_true.mp h _ ha),Int.cast_zero,zero_mul]
  rw [hw,h',product_eval,Int.cast_one,one_mul,← sub_eq_add_neg,sub_eq_zero] at he
  exact he

end XY.Square.Dots
