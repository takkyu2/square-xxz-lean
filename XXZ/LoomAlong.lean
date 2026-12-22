module

public import XXZ.LoomDouble

/-!
# Payment for one horizontal cylinder
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable (b : α → ℕ → ℤ) (k : ℕ)

variable {A : Type} {l r : Wing ℤ} {b k} {f g : A → α}


variable [Fintype A]

def along (f g : A → α) (b : α → ℕ → ℤ) (k : ℕ) (l r : Wing ℤ) (t a : ℝ) :=
  2*a * movement p (b:=b) (k:=k) f g l r -
    a^2 * weigh t (massH p b k l r 1 0 + 8*p.m) (massH p b k l r 0 1 + 8*p.m) / 2

set_option maxHeartbeats 600000 in
theorem along_ok (h : p.Ready) (hf : Lower b k f g) (c : Context A b k l r)
    {a t e : ℝ} (ht : 0 < t) (ha : e ≤ along p f g b k l r t a) :
    p.Cell b k (hop k) (hop k) (rowH l r 1 0) e := by
  let B := centerH (b:=b) (k:=k) (l:=l) (r:=r) f g
  refine ⟨Context A b k l r,Bool,inferInstance,inferInstance,inferInstance,
    B,id,B (c,true),rowH l r 0 1,flip,flip,t,1,a,0,hf.center_inj,?_,
    hf.localH c,hf.localH c,hf.source c,horizontal_bit k l r,ht,one_pos,by simp,?_⟩
  · intro i j z; exact ⟨rfl,rfl⟩
  refine ha.trans_eq ?_
  rw [fee,upperH,upperH]
  change _ = a * (1 * _ + _ / 1) - (a^2 * _ + _) / 2
  have h₀ : adjust 1 flip.op flip.op 0 = 0 := by simp [adjust]
  rw [h₀,conjTranspose_zero,zero_mul,zero_mul,mul_zero,trace_zero]
  rw [show (p.localSum B * flip.op).trace = _ from payment p (b:=b) (k:=k)
    (f:=f) (g:=g) l r h]
  unfold along
  ring

end XY.Square.Weld.Loom
